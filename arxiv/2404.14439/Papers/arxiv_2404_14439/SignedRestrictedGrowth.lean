module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amrita Acharyya,
   "Type B Set partitions, an analogue of restricted growth functions",
   arXiv:2404.14439 (v1), https://arxiv.org/abs/2404.14439v1.
   Original paper copyright (c) 2024 Amrita Acharyya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied.
   See README.md. -/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2404_14439.TypeBPartition

/-!
# Signed Restricted Growth Functions and Bijection with Standard Signed Partitions

This module formalizes Signed Restricted Growth Functions ($SR_n$ and $SR_{n,k}$), their
structural bounds and prefix range properties, and the canonical bijections
$S_B(\langle n \rangle, k) \simeq SR_{n,k}$ and $\Sigma_k S_B(\langle n \rangle, k) \simeq SR_n$
from Section 3 of Amrita Acharyya, *"Type B Set partitions, an analogue of restricted growth
functions"* (`arXiv:2404.14439v1`, lines 389--413), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2404_14439.SignedRestrictedGrowthWord.IsSRGF`, `IsLiteralSRGF`:
  SRGF predicate and literal transcription of condition (3) at $i \ge 1$.
- `SignedRestrictedGrowthWord` ($SR_n$), `SignedRestrictedGrowthWordBlock` ($SR_{n,k}$):
  SRGF types with `pairVal`, `pairStar`, `maxLetter`, `equivBoundedWord`, and `Fintype` instances.
- `toSRGF`, `ofSRGF`, `equivSignedRestrictedGrowthWordBlock`,
  `sigmaEquivSignedRestrictedGrowthWord`: bijections between standard signed partitions and SRGFs.

## Source correspondence

Source file: `main.tex` (`arXiv:2404.14439v1`, lines 389--413):
- Definition 21 (SRGF, lines 391--401): `SignedRestrictedGrowthWord.IsSRGF`, `IsLiteralSRGF`,
  `SignedRestrictedGrowthWord`, `SignedRestrictedGrowthWordBlock`.
- Bijection $S_B(\langle n \rangle, k) \simeq SR_{n,k}$ and $\Sigma_k S_B(\langle n \rangle, k)
  \simeq SR_n$ (lines 402--409): `toSRGF`, `ofSRGF`, `equivSignedRestrictedGrowthWordBlock`,
  `sigmaEquivSignedRestrictedGrowthWord`.
- Example 22 (lines 410--413): `examplePartition1_toSRGF`, `exampleSRGF2_ofSRGF`.

## Formalization notes

- **Definition 21 (line 398, `IsSRGF` condition 3)**: The source states $|a_{i+1}| \le 1 +
  \max\{|a_0|, \dots, |a_i|\}$ for $i \ge 1$ rather than $i \ge 0$, leaving $a_1$ unbounded. At
  $n = 2$, `![0, -2, 2, -1, 1]` satisfies `IsLiteralSRGF` yet fails `IsSRGF` (since $|-2| = 2 > 1$)
  and corresponds to the non-standard partition `0 / -2 / 2 / -1 / 1` with $m_2 = 2 > 1 = m_4$.
-/

@[expose] public section

namespace Papers.arxiv_2404_14439

open scoped Finset

/-! ### 1. Signed Restricted Growth Function Predicate and Prefix Properties -/

namespace SignedRestrictedGrowthWord

/-- Predicate characterizing signed restricted growth functions (SRGFs) of length `2 * n + 1`:
$a_0 = 0$, $a_{i+1}^* = -a_{i+1}$, $|a_{i+1}| \le 1 + \max_{r < i} |a_{r+1}|$, and every
positive $a_{i+1} = j > 0$ is preceded by $-j$ at some $r < i$. -/
def IsSRGF {n : ℕ} (w : Fin (2 * n + 1) → ℤ) : Prop :=
  w 0 = 0 ∧ (∀ i : Fin n, w ⟨2 * i.1 + 2, by omega⟩ = -w ⟨2 * i.1 + 1, by omega⟩) ∧
    (∀ i : Fin n, (w ⟨2 * i.1 + 1, by omega⟩).natAbs ≤
      1 + (Finset.Iio i).sup fun r : Fin n ↦ (w ⟨2 * r.1 + 1, by omega⟩).natAbs) ∧
    (∀ (i : Fin n) (j : ℕ), 0 < j → w ⟨2 * i.1 + 1, by omega⟩ = (j : ℤ) →
      ∃ r : Fin n, r < i ∧ w ⟨2 * r.1 + 1, by omega⟩ = -(j : ℤ))

lemma isSRGF_def {n : ℕ} (w : Fin (2 * n + 1) → ℤ) :
    IsSRGF w ↔ w 0 = 0 ∧
      (∀ i : Fin n, w ⟨2 * i.1 + 2, by omega⟩ = -w ⟨2 * i.1 + 1, by omega⟩) ∧
      (∀ i : Fin n, (w ⟨2 * i.1 + 1, by omega⟩).natAbs ≤
        1 + (Finset.Iio i).sup fun r : Fin n ↦ (w ⟨2 * r.1 + 1, by omega⟩).natAbs) ∧
      (∀ (i : Fin n) (j : ℕ), 0 < j → w ⟨2 * i.1 + 1, by omega⟩ = (j : ℤ) →
        ∃ r : Fin n, r < i ∧ w ⟨2 * r.1 + 1, by omega⟩ = -(j : ℤ)) := Iff.rfl

@[simp, grind =]
lemma isSRGF_iff {n : ℕ} (w : Fin (2 * n + 1) → ℤ) :
    IsSRGF w ↔ w 0 = 0 ∧
      (∀ i : Fin n, w ⟨2 * i.1 + 2, by omega⟩ = -w ⟨2 * i.1 + 1, by omega⟩) ∧
      (∀ i : Fin n, (w ⟨2 * i.1 + 1, by omega⟩).natAbs ≤
        1 + (Finset.Iio i).sup fun r : Fin n ↦ (w ⟨2 * r.1 + 1, by omega⟩).natAbs) ∧
      (∀ (i : Fin n) (j : ℕ), 0 < j → w ⟨2 * i.1 + 1, by omega⟩ = (j : ℤ) →
        ∃ r : Fin n, r < i ∧ w ⟨2 * r.1 + 1, by omega⟩ = -(j : ℤ)) := Iff.rfl

lemma forall_pos_preceded_iff {n : ℕ} (w : Fin (2 * n + 1) → ℤ) :
    (∀ (i : Fin n) (j : ℕ), 0 < j → w ⟨2 * i.1 + 1, by omega⟩ = (j : ℤ) →
      ∃ r : Fin n, r < i ∧ w ⟨2 * r.1 + 1, by omega⟩ = -(j : ℤ)) ↔
    (∀ i : Fin n, 0 < w ⟨2 * i.1 + 1, by omega⟩ →
      ∃ r : Fin n, r < i ∧ w ⟨2 * r.1 + 1, by omega⟩ = -w ⟨2 * i.1 + 1, by omega⟩) := by
  refine ⟨fun h i hpos ↦ ?_, fun h i j hj hwi ↦ ?_⟩
  · obtain ⟨r, hr, hwr⟩ := h i (w ⟨2 * i.1 + 1, by omega⟩).natAbs (by omega) (by omega)
    exact ⟨r, hr, by omega⟩
  · obtain ⟨r, hr, hwr⟩ := h i (by omega); exact ⟨r, hr, by omega⟩

/-- Computable decidability of `SignedRestrictedGrowthWord.IsSRGF`. -/
instance instDecidablePredIsSRGF {n : ℕ} : DecidablePred (@IsSRGF n) := fun w ↦ by
  rw [isSRGF_def]
  have : Decidable (∀ (i : Fin n) (j : ℕ), 0 < j → w ⟨2 * i.1 + 1, by omega⟩ = (j : ℤ) →
      ∃ r : Fin n, r < i ∧ w ⟨2 * r.1 + 1, by omega⟩ = -(j : ℤ)) :=
    decidable_of_iff _ (forall_pos_preceded_iff w).symm
  exact inferInstance

/-- Literal transcription of the SRGF condition restricting condition (3) to indices $1 \le i$
in `Fin n` (so $a_1$ is unconstrained). -/
def IsLiteralSRGF {n : ℕ} (w : Fin (2 * n + 1) → ℤ) : Prop :=
  w 0 = 0 ∧ (∀ i : Fin n, w ⟨2 * i.1 + 2, by omega⟩ = -w ⟨2 * i.1 + 1, by omega⟩) ∧
    (∀ i : Fin n, 1 ≤ i.1 → (w ⟨2 * i.1 + 1, by omega⟩).natAbs ≤
      1 + (Finset.Iio i).sup fun r : Fin n ↦ (w ⟨2 * r.1 + 1, by omega⟩).natAbs) ∧
    (∀ (i : Fin n) (j : ℕ), 0 < j → w ⟨2 * i.1 + 1, by omega⟩ = (j : ℤ) →
      ∃ r : Fin n, r < i ∧ w ⟨2 * r.1 + 1, by omega⟩ = -(j : ℤ))

lemma isLiteralSRGF_def {n : ℕ} (w : Fin (2 * n + 1) → ℤ) :
    IsLiteralSRGF w ↔ w 0 = 0 ∧
      (∀ i : Fin n, w ⟨2 * i.1 + 2, by omega⟩ = -w ⟨2 * i.1 + 1, by omega⟩) ∧
      (∀ i : Fin n, 1 ≤ i.1 → (w ⟨2 * i.1 + 1, by omega⟩).natAbs ≤
        1 + (Finset.Iio i).sup fun r : Fin n ↦ (w ⟨2 * r.1 + 1, by omega⟩).natAbs) ∧
      (∀ (i : Fin n) (j : ℕ), 0 < j → w ⟨2 * i.1 + 1, by omega⟩ = (j : ℤ) →
        ∃ r : Fin n, r < i ∧ w ⟨2 * r.1 + 1, by omega⟩ = -(j : ℤ)) := Iff.rfl

@[simp, grind =]
lemma isLiteralSRGF_iff {n : ℕ} (w : Fin (2 * n + 1) → ℤ) :
    IsLiteralSRGF w ↔ w 0 = 0 ∧
      (∀ i : Fin n, w ⟨2 * i.1 + 2, by omega⟩ = -w ⟨2 * i.1 + 1, by omega⟩) ∧
      (∀ i : Fin n, 1 ≤ i.1 → (w ⟨2 * i.1 + 1, by omega⟩).natAbs ≤
        1 + (Finset.Iio i).sup fun r : Fin n ↦ (w ⟨2 * r.1 + 1, by omega⟩).natAbs) ∧
      (∀ (i : Fin n) (j : ℕ), 0 < j → w ⟨2 * i.1 + 1, by omega⟩ = (j : ℤ) →
        ∃ r : Fin n, r < i ∧ w ⟨2 * r.1 + 1, by omega⟩ = -(j : ℤ)) := Iff.rfl

/-- Computable decidability of `SignedRestrictedGrowthWord.IsLiteralSRGF`. -/
instance instDecidablePredIsLiteralSRGF {n : ℕ} : DecidablePred (@IsLiteralSRGF n) := fun w ↦ by
  rw [isLiteralSRGF_def]
  have : Decidable (∀ (i : Fin n) (j : ℕ), 0 < j → w ⟨2 * i.1 + 1, by omega⟩ = (j : ℤ) →
      ∃ r : Fin n, r < i ∧ w ⟨2 * r.1 + 1, by omega⟩ = -(j : ℤ)) :=
    decidable_of_iff _ (forall_pos_preceded_iff w).symm
  exact inferInstance

lemma IsSRGF.isLiteralSRGF {n : ℕ} {w : Fin (2 * n + 1) → ℤ} (hw : IsSRGF w) :
    IsLiteralSRGF w := ⟨hw.1, hw.2.1, fun i _ ↦ hw.2.2.1 i, hw.2.2.2⟩

namespace IsSRGF

lemma apply_zero {n : ℕ} {w : Fin (2 * n + 1) → ℤ} (hw : IsSRGF w) : w 0 = 0 := hw.1
lemma pair_neg {n : ℕ} {w : Fin (2 * n + 1) → ℤ} (hw : IsSRGF w) (i : Fin n) :
    w ⟨2 * i.1 + 2, by omega⟩ = -w ⟨2 * i.1 + 1, by omega⟩ := hw.2.1 i
lemma natAbs_le_one_add_sup {n : ℕ} {w : Fin (2 * n + 1) → ℤ} (hw : IsSRGF w) (i : Fin n) :
    (w ⟨2 * i.1 + 1, by omega⟩).natAbs ≤
      1 + (Finset.Iio i).sup fun r : Fin n ↦ (w ⟨2 * r.1 + 1, by omega⟩).natAbs := hw.2.2.1 i
lemma exists_neg_lt_of_pos {n : ℕ} {w : Fin (2 * n + 1) → ℤ} (hw : IsSRGF w)
    {i : Fin n} {j : ℕ} (hj : 0 < j) (hwi : w ⟨2 * i.1 + 1, by omega⟩ = (j : ℤ)) :
    ∃ r : Fin n, r < i ∧ w ⟨2 * r.1 + 1, by omega⟩ = -(j : ℤ) := hw.2.2.2 i j hj hwi

/-- Every pair entry $a_{i+1}$ of an SRGF satisfies $|a_{i+1}| \le i + 1$. -/
lemma natAbs_le_val_add_one {n : ℕ} {w : Fin (2 * n + 1) → ℤ} (hw : IsSRGF w) (i : Fin n) :
    (w ⟨2 * i.1 + 1, by omega⟩).natAbs ≤ i.1 + 1 := by
  obtain ⟨m, hm⟩ := i
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hstep := hw.natAbs_le_one_add_sup ⟨m, hm⟩; dsimp only at hstep
    have hsup : (Finset.Iio (⟨m, hm⟩ : Fin n)).sup
        (fun r : Fin n ↦ (w ⟨2 * r.1 + 1, by omega⟩).natAbs) ≤ m :=
      Finset.sup_le fun r hr ↦ by
        have hrm : r.1 < m := Fin.lt_def.mp (Finset.mem_Iio.mp hr)
        have hih := ih r.1 hrm r.2; dsimp only at hih
        exact hih.trans (by omega)
    dsimp only; omega

/-- Every pair entry $a_{i+1}$ of an SRGF of length `2 * n + 1` satisfies $|a_{i+1}| \le n$. -/
lemma natAbs_le_length {n : ℕ} {w : Fin (2 * n + 1) → ℤ} (hw : IsSRGF w) (i : Fin n) :
    (w ⟨2 * i.1 + 1, by omega⟩).natAbs ≤ n := (hw.natAbs_le_val_add_one i).trans i.2

/-- Every entry `w p` of an SRGF of length `2 * n + 1` satisfies $|w_p| \le n$. -/
lemma natAbs_all_le_length {n : ℕ} {w : Fin (2 * n + 1) → ℤ} (hw : IsSRGF w)
    (p : Fin (2 * n + 1)) : (w p).natAbs ≤ n := by
  rcases Nat.eq_zero_or_pos p.1 with hp0 | hppos
  · have hp : p = 0 := Fin.ext hp0; simp [hp, hw.apply_zero]
  · let i : Fin n := ⟨(p.1 - 1) / 2, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one p.1 with hmod | hmod
    · rw [show p = ⟨2 * i.1 + 2, by omega⟩ from Fin.ext (by dsimp [i]; omega),
        hw.pair_neg i, Int.natAbs_neg]; exact hw.natAbs_le_length i
    · rw [show p = ⟨2 * i.1 + 1, by omega⟩ from Fin.ext (by dsimp [i]; omega)]
      exact hw.natAbs_le_length i

private lemma insert_zero_image_prefix_eq_Icc {n : ℕ} {w : Fin (2 * n + 1) → ℤ} (hw : IsSRGF w) :
    ∀ t ≤ n,
      insert 0 ((Finset.univ.filter fun r : Fin n ↦ r.1 < t).image
          fun r : Fin n ↦ (w ⟨2 * r.1 + 1, by omega⟩).natAbs) =
        Finset.Icc 0 ((Finset.univ.filter fun r : Fin n ↦ r.1 < t).sup
          fun r : Fin n ↦ (w ⟨2 * r.1 + 1, by omega⟩).natAbs) := by
  intro t ht; induction t with
  | zero => simp
  | succ t ih =>
    let i : Fin n := ⟨t, ht⟩
    let S : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ r.1 < t
    have hfilter : (Finset.univ.filter fun r : Fin n ↦ r.1 < t + 1) = insert i S := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S, i,
        Fin.ext_iff]; omega
    have hIio : S = Finset.Iio i := by ext r; simp [S, i]; rfl
    rw [hfilter, Finset.image_insert, Finset.sup_insert, Finset.insert_comm, ih (Nat.le_of_lt ht)]
    have hbd := hIio ▸ hw.natAbs_le_one_add_sup i; dsimp only [S] at hbd ⊢
    rcases le_or_gt (w ⟨2 * i.1 + 1, by omega⟩).natAbs
        ((Finset.univ.filter fun r : Fin n ↦ r.1 < t).sup
          fun r : Fin n ↦ (w ⟨2 * r.1 + 1, by omega⟩).natAbs) with hle | hgt
    · rw [sup_eq_right.mpr hle,
        Finset.insert_eq_of_mem (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hle⟩)]
    · have heq : (w ⟨2 * i.1 + 1, by omega⟩).natAbs =
          ((Finset.univ.filter fun r : Fin n ↦ r.1 < t).sup
            fun r : Fin n ↦ (w ⟨2 * r.1 + 1, by omega⟩).natAbs) + 1 := by omega
      rw [heq, sup_eq_left.mpr (Nat.le_succ _)]
      ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega

/-- Inserting `0` into the image of `|a_{r+1}|` over `r < i` yields `Finset.Icc 0 (sup ...)`. -/
lemma insert_zero_image_Iio_eq_Icc {n : ℕ} {w : Fin (2 * n + 1) → ℤ} (hw : IsSRGF w)
    (i : Fin n) :
    insert 0 ((Finset.Iio i).image fun r : Fin n ↦ (w ⟨2 * r.1 + 1, by omega⟩).natAbs) =
      Finset.Icc 0 ((Finset.Iio i).sup fun r : Fin n ↦ (w ⟨2 * r.1 + 1, by omega⟩).natAbs) := by
  have heq : Finset.Iio i = Finset.univ.filter fun r : Fin n ↦ r.1 < i.1 := by ext r; simp
  rw [heq]; exact hw.insert_zero_image_prefix_eq_Icc i.1 (Nat.le_of_lt i.2)

/-- Every `m` up to the maximal absolute pair letter is achieved as `|w p|`. -/
lemma nonneg_mem_range {n : ℕ} {w : Fin (2 * n + 1) → ℤ} (hw : IsSRGF w) {m : ℕ}
    (hm : m ≤ Finset.univ.sup fun r : Fin n ↦ (w ⟨2 * r.1 + 1, by omega⟩).natAbs) :
    ∃ p : Fin (2 * n + 1), (w p).natAbs = m := by
  have huniv : (Finset.univ : Finset (Fin n)) = Finset.univ.filter fun r : Fin n ↦ r.1 < n := by
    ext r; simp
  have hmem : m ∈ insert 0 ((Finset.univ.filter fun r : Fin n ↦ r.1 < n).image
      fun r : Fin n ↦ (w ⟨2 * r.1 + 1, by omega⟩).natAbs) := by
    rw [hw.insert_zero_image_prefix_eq_Icc n le_rfl, ← huniv, Finset.mem_Icc]
    exact ⟨Nat.zero_le _, hm⟩
  rcases Finset.mem_insert.mp hmem with rfl | himg
  · exact ⟨0, by simp [hw.apply_zero]⟩
  · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp himg; exact ⟨⟨2 * r.1 + 1, by omega⟩, hr⟩

private lemma exists_neg_prefix_of_pos_le_sup {n : ℕ} {w : Fin (2 * n + 1) → ℤ} (hw : IsSRGF w)
    {t m : ℕ} (ht : t ≤ n) (hmpos : 0 < m)
    (hm : m ≤ (Finset.univ.filter fun r : Fin n ↦ r.1 < t).sup
      fun r : Fin n ↦ (w ⟨2 * r.1 + 1, by omega⟩).natAbs) :
    ∃ r : Fin n, r.1 < t ∧ w ⟨2 * r.1 + 1, by omega⟩ = -(m : ℤ) := by
  have hmem : m ∈ insert 0 ((Finset.univ.filter fun r : Fin n ↦ r.1 < t).image
      fun r : Fin n ↦ (w ⟨2 * r.1 + 1, by omega⟩).natAbs) := by
    rw [hw.insert_zero_image_prefix_eq_Icc t ht, Finset.mem_Icc]; exact ⟨Nat.zero_le _, hm⟩
  rcases Finset.mem_insert.mp hmem with h0 | himg
  · omega
  · obtain ⟨r, hr, hrm⟩ := Finset.mem_image.mp himg
    have hrt : r.1 < t := (Finset.mem_filter.mp hr).2
    rcases Int.natAbs_eq (w ⟨2 * r.1 + 1, by omega⟩) with hpos | hneg
    · obtain ⟨r', hr', hwr'⟩ := hw.exists_neg_lt_of_pos (i := r) (j := m) hmpos (by omega)
      exact ⟨r', (Fin.lt_def.mp hr').trans hrt, hwr'⟩
    · exact ⟨r, hrt, by omega⟩

/-- Every positive integer at most $\max_{r < i} |a_{r+1}|$ occurs negatively before `i`. -/
lemma exists_neg_lt_of_pos_le_sup {n : ℕ} {w : Fin (2 * n + 1) → ℤ} (hw : IsSRGF w)
    {i : Fin n} {m : ℕ} (hmpos : 0 < m)
    (hm : m ≤ (Finset.Iio i).sup fun r : Fin n ↦ (w ⟨2 * r.1 + 1, by omega⟩).natAbs) :
    ∃ r : Fin n, r < i ∧ w ⟨2 * r.1 + 1, by omega⟩ = -(m : ℤ) := by
  have heq : Finset.Iio i = Finset.univ.filter fun r : Fin n ↦ r.1 < i.1 := by ext r; simp
  obtain ⟨r, hrt, hwr⟩ := hw.exists_neg_prefix_of_pos_le_sup (Nat.le_of_lt i.2) hmpos (heq ▸ hm)
  exact ⟨r, Fin.lt_def.mpr hrt, hwr⟩

/-- Every positive integer up to the maximal absolute pair letter occurs negatively in `pairVal`. -/
lemma exists_neg_of_pos_le_sup {n : ℕ} {w : Fin (2 * n + 1) → ℤ} (hw : IsSRGF w)
    {m : ℕ} (hmpos : 0 < m)
    (hm : m ≤ Finset.univ.sup fun r : Fin n ↦ (w ⟨2 * r.1 + 1, by omega⟩).natAbs) :
    ∃ r : Fin n, w ⟨2 * r.1 + 1, by omega⟩ = -(m : ℤ) := by
  have huniv : (Finset.univ : Finset (Fin n)) = Finset.univ.filter fun r : Fin n ↦ r.1 < n := by
    ext r; simp
  obtain ⟨r, _, hwr⟩ := hw.exists_neg_prefix_of_pos_le_sup le_rfl hmpos (huniv ▸ hm)
  exact ⟨r, hwr⟩

end IsSRGF
end SignedRestrictedGrowthWord

/-! ### 2. `SignedRestrictedGrowthWord` ($SR_n$) and `SignedRestrictedGrowthWordBlock` ($SR_{n,k}$)
-/

/-- A signed restricted growth function (word) of length `2 * n + 1`, representing an element
of $SR_n$. -/
@[ext]
structure SignedRestrictedGrowthWord (n : ℕ) where
  /-- Underlying integer sequence $a_0 a_1 a_1^* \cdots a_n a_n^*$ of length `2 * n + 1`. -/
  val : Fin (2 * n + 1) → ℤ
  /-- Signed restricted growth condition on `val`. -/
  isSRGF : SignedRestrictedGrowthWord.IsSRGF val
  deriving DecidableEq

namespace SignedRestrictedGrowthWord

/-- Equivalence of `SignedRestrictedGrowthWord n` with bounded words into `signedRange n`. -/
def equivBoundedWord (n : ℕ) :
    SignedRestrictedGrowthWord n ≃
      {f : Fin (2 * n + 1) → signedRange n // IsSRGF fun j ↦ (f j).1} where
  toFun w := ⟨fun j ↦
    ⟨w.val j, mem_signedRange_of_natAbs_le (w.isSRGF.natAbs_all_le_length j)⟩, w.isSRGF⟩
  invFun f := ⟨fun j ↦ (f.1 j).1, f.2⟩
  left_inv w := by ext j; rfl
  right_inv f := by ext j; rfl

@[simp, grind =]
lemma equivBoundedWord_apply (n : ℕ) (w : SignedRestrictedGrowthWord n) (j : Fin (2 * n + 1)) :
    ((equivBoundedWord n w).1 j).1 = w.val j := rfl

@[simp, grind =]
lemma equivBoundedWord_symm_apply (n : ℕ)
    (f : {f : Fin (2 * n + 1) → signedRange n // IsSRGF fun j ↦ (f j).1}) :
    ((equivBoundedWord n).symm f).val = fun j ↦ (f.1 j).1 := rfl

/-- Constructive `Fintype` instance on $SR_n$. -/
instance instFintype (n : ℕ) : Fintype (SignedRestrictedGrowthWord n) :=
  Fintype.ofEquiv _ (equivBoundedWord n).symm

@[simp, grind =]
lemma apply_zero {n : ℕ} (w : SignedRestrictedGrowthWord n) : w.val 0 = 0 := w.isSRGF.apply_zero

/-- The first letter $a_{i+1}$ of the `i`-th signed pair in `w`. -/
def pairVal {n : ℕ} (w : SignedRestrictedGrowthWord n) (i : Fin n) : ℤ :=
  w.val ⟨2 * i.1 + 1, by omega⟩

lemma pairVal_def {n : ℕ} (w : SignedRestrictedGrowthWord n) :
    w.pairVal = fun i : Fin n ↦ w.val ⟨2 * i.1 + 1, by omega⟩ := rfl

@[simp, grind =]
lemma pairVal_apply {n : ℕ} (w : SignedRestrictedGrowthWord n) (i : Fin n) :
    w.pairVal i = w.val ⟨2 * i.1 + 1, by omega⟩ := rfl

/-- The companion letter $a_{i+1}^*$ of the `i`-th signed pair in `w`. -/
def pairStar {n : ℕ} (w : SignedRestrictedGrowthWord n) (i : Fin n) : ℤ :=
  w.val ⟨2 * i.1 + 2, by omega⟩

lemma pairStar_def {n : ℕ} (w : SignedRestrictedGrowthWord n) :
    w.pairStar = fun i : Fin n ↦ w.val ⟨2 * i.1 + 2, by omega⟩ := rfl

lemma pairStar_apply {n : ℕ} (w : SignedRestrictedGrowthWord n) (i : Fin n) :
    w.pairStar i = w.val ⟨2 * i.1 + 2, by omega⟩ := rfl

@[simp, grind =]
lemma pairStar_eq_neg_pairVal {n : ℕ} (w : SignedRestrictedGrowthWord n) (i : Fin n) :
    w.pairStar i = -w.pairVal i := w.isSRGF.pair_neg i

lemma pairVal_natAbs_le_val_add_one {n : ℕ} (w : SignedRestrictedGrowthWord n) (i : Fin n) :
    (w.pairVal i).natAbs ≤ i.1 + 1 := w.isSRGF.natAbs_le_val_add_one i
lemma pairVal_natAbs_le_length {n : ℕ} (w : SignedRestrictedGrowthWord n) (i : Fin n) :
    (w.pairVal i).natAbs ≤ n := w.isSRGF.natAbs_le_length i

/-- Maximal absolute letter $\max_{i \in \mathrm{Fin}\,n} |a_{i+1}|$ of an SRGF `w`. -/
def maxLetter {n : ℕ} (w : SignedRestrictedGrowthWord n) : ℕ :=
  Finset.univ.sup fun i : Fin n ↦ (w.pairVal i).natAbs

lemma maxLetter_def {n : ℕ} (w : SignedRestrictedGrowthWord n) :
    w.maxLetter = Finset.univ.sup fun i : Fin n ↦ (w.pairVal i).natAbs := rfl

@[simp, grind =]
lemma maxLetter_zero (w : SignedRestrictedGrowthWord 0) : w.maxLetter = 0 := by simp [maxLetter_def]

lemma pairVal_natAbs_le_maxLetter {n : ℕ} (w : SignedRestrictedGrowthWord n) (i : Fin n) :
    (w.pairVal i).natAbs ≤ w.maxLetter :=
  Finset.le_sup (f := fun i : Fin n ↦ (w.pairVal i).natAbs) (Finset.mem_univ i)

lemma maxLetter_le_length {n : ℕ} (w : SignedRestrictedGrowthWord n) : w.maxLetter ≤ n :=
  Finset.sup_le fun i _ ↦ w.pairVal_natAbs_le_length i

lemma maxLetter_eq_sup_val {n : ℕ} (w : SignedRestrictedGrowthWord n) :
    w.maxLetter = Finset.univ.sup fun j : Fin (2 * n + 1) ↦ (w.val j).natAbs := by
  refine le_antisymm (Finset.sup_le fun i _ ↦ Finset.le_sup
      (f := fun j : Fin (2 * n + 1) ↦ (w.val j).natAbs)
      (Finset.mem_univ (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * n + 1))))
    (Finset.sup_le fun p _ ↦ ?_)
  rcases Nat.eq_zero_or_pos p.1 with hp0 | hppos
  · have hp : p = 0 := Fin.ext hp0; simp [hp]
  · let i : Fin n := ⟨(p.1 - 1) / 2, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one p.1 with hmod | hmod
    · rw [show p = ⟨2 * i.1 + 2, by omega⟩ from Fin.ext (by dsimp [i]; omega),
        ← pairStar_apply, pairStar_eq_neg_pairVal, Int.natAbs_neg]
      exact w.pairVal_natAbs_le_maxLetter i
    · rw [show p = ⟨2 * i.1 + 1, by omega⟩ from Fin.ext (by dsimp [i]; omega)]
      exact w.pairVal_natAbs_le_maxLetter i

lemma insert_zero_image_Iio_pairVal_natAbs_eq_Icc {n : ℕ} (w : SignedRestrictedGrowthWord n)
    (i : Fin n) :
    insert 0 ((Finset.Iio i).image fun r : Fin n ↦ (w.pairVal r).natAbs) =
      Finset.Icc 0 ((Finset.Iio i).sup fun r : Fin n ↦ (w.pairVal r).natAbs) :=
  w.isSRGF.insert_zero_image_Iio_eq_Icc i

lemma exists_pairVal_eq_neg_of_le_maxLetter {n : ℕ} (w : SignedRestrictedGrowthWord n)
    {m : ℕ} (hmpos : 0 < m) (hm : m ≤ w.maxLetter) :
    ∃ r : Fin n, w.pairVal r = -(m : ℤ) := w.isSRGF.exists_neg_of_pos_le_sup hmpos hm

lemma exists_pairVal_eq_neg_lt_of_le_sup {n : ℕ} (w : SignedRestrictedGrowthWord n)
    {i : Fin n} {m : ℕ} (hmpos : 0 < m)
    (hm : m ≤ (Finset.Iio i).sup fun r : Fin n ↦ (w.pairVal r).natAbs) :
    ∃ r : Fin n, r < i ∧ w.pairVal r = -(m : ℤ) :=
  w.isSRGF.exists_neg_lt_of_pos_le_sup hmpos hm

end SignedRestrictedGrowthWord

/-- A signed restricted growth function of length `2 * n + 1` with maximal letter `k`,
representing an element of $SR_{n,k}$. -/
@[ext]
structure SignedRestrictedGrowthWordBlock (n k : ℕ) where
  /-- Underlying signed restricted growth function of length `2 * n + 1`. -/
  val : SignedRestrictedGrowthWord n
  /-- Maximal-letter condition `val.maxLetter = k`. -/
  maxLetter_eq : val.maxLetter = k
  deriving DecidableEq

namespace SignedRestrictedGrowthWordBlock

/-- Canonical equivalence with `{w : SignedRestrictedGrowthWord n // w.maxLetter = k}`. -/
def equivSubtype (n k : ℕ) :
    SignedRestrictedGrowthWordBlock n k ≃
      {w : SignedRestrictedGrowthWord n // w.maxLetter = k} where
  toFun w := ⟨w.val, w.maxLetter_eq⟩
  invFun w := ⟨w.1, w.2⟩
  left_inv w := by cases w; rfl
  right_inv w := by cases w; rfl

@[simp, grind =]
lemma equivSubtype_apply (n k : ℕ) (w : SignedRestrictedGrowthWordBlock n k) :
    (equivSubtype n k w).1 = w.val := rfl

@[simp, grind =]
lemma equivSubtype_symm_apply (n k : ℕ)
    (w : {w : SignedRestrictedGrowthWord n // w.maxLetter = k}) :
    ((equivSubtype n k).symm w).val = w.1 := rfl

/-- Constructive `Fintype` instance on $SR_{n,k}$. -/
instance instFintype (n k : ℕ) : Fintype (SignedRestrictedGrowthWordBlock n k) :=
  Fintype.ofEquiv _ (equivSubtype n k).symm

end SignedRestrictedGrowthWordBlock

/-! ### 3. Bijections $S_B(\langle n \rangle, k) \simeq SR_{n,k}$ and
$\Sigma_k S_B(\langle n \rangle, k) \simeq SR_n$ -/

/-- Pair letter $a_{i+1}$ encoded by a standard signed partition $\rho$. -/
def toSRGFPairVal {n k : ℕ} (ρ : StandardSignedPartition n k) (i : Fin n) : ℤ :=
  let hi : (i.1 : ℤ) + 1 ∈ signedRange n := mem_signedRange_of_natAbs_le (by omega)
  let b := (ρ.toOrderedSignedPartition.blockOf ((i.1 : ℤ) + 1) hi).1
  if b = 0 then 0 else if b % 2 = 0 then -((b / 2 : ℕ) : ℤ) else (((b + 1) / 2 : ℕ) : ℤ)

/-- Underlying length `2 * n + 1` integer sequence encoded by a standard signed partition. -/
def toSRGFValFun {n k : ℕ} (ρ : StandardSignedPartition n k) (p : Fin (2 * n + 1)) : ℤ :=
  if hp0 : p.1 = 0 then 0
  else
    let i : Fin n := ⟨(p.1 - 1) / 2, by omega⟩
    if p.1 % 2 = 1 then toSRGFPairVal ρ i else -toSRGFPairVal ρ i

lemma toSRGFValFun_zero {n k : ℕ} (ρ : StandardSignedPartition n k) :
    toSRGFValFun ρ 0 = 0 := rfl

lemma toSRGFValFun_odd {n k : ℕ} (ρ : StandardSignedPartition n k) (i : Fin n) :
    toSRGFValFun ρ ⟨2 * i.1 + 1, by omega⟩ = toSRGFPairVal ρ i := by
  dsimp only [toSRGFValFun]
  rw [dite_eq_right (fun h ↦ by omega), ite_eq_left_iff.mpr (fun _ ↦ by omega)]
  congr 1; ext; dsimp; omega

lemma toSRGFValFun_even {n k : ℕ} (ρ : StandardSignedPartition n k) (i : Fin n) :
    toSRGFValFun ρ ⟨2 * i.1 + 2, by omega⟩ = -toSRGFPairVal ρ i := by
  dsimp only [toSRGFValFun]
  rw [dite_eq_right (fun h ↦ by omega), ite_eq_right_iff.mpr (fun _ ↦ by omega)]
  congr 2; ext; dsimp; omega

private lemma toSRGFPairVal_eq_zero_iff {n k : ℕ} (ρ : StandardSignedPartition n k) (i : Fin n) :
    toSRGFPairVal ρ i = 0 ↔ ((i.1 : ℤ) + 1) ∈ ρ.blocks 0 := by
  have hi : (i.1 : ℤ) + 1 ∈ signedRange n := mem_signedRange_of_natAbs_le (by omega)
  rw [← ρ.toOrderedSignedPartition.blockOf_eq_iff hi]
  let b := ρ.toOrderedSignedPartition.blockOf ((i.1 : ℤ) + 1) hi
  change (if b.1 = 0 then (0 : ℤ) else if b.1 % 2 = 0 then -((b.1 / 2 : ℕ) : ℤ)
    else (((b.1 + 1) / 2 : ℕ) : ℤ)) = 0 ↔ b = 0
  refine ⟨fun h ↦ ?_, fun hb ↦ by rw [hb]; rfl⟩
  rw [Fin.ext_iff]; simp only [Fin.val_zero]; split_ifs at h <;> omega

private lemma toSRGFPairVal_eq_even_iff {n k : ℕ} (ρ : StandardSignedPartition n k)
    (i : Fin n) (j : Fin k) :
    toSRGFPairVal ρ i = -((j.1 : ℤ) + 1) ↔
      ((i.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * j.1 + 2, by omega⟩ := by
  have hi : (i.1 : ℤ) + 1 ∈ signedRange n := mem_signedRange_of_natAbs_le (by omega)
  rw [← ρ.toOrderedSignedPartition.blockOf_eq_iff hi]
  let b := ρ.toOrderedSignedPartition.blockOf ((i.1 : ℤ) + 1) hi
  change (if b.1 = 0 then (0 : ℤ) else if b.1 % 2 = 0 then -((b.1 / 2 : ℕ) : ℤ)
    else (((b.1 + 1) / 2 : ℕ) : ℤ)) = -((j.1 : ℤ) + 1) ↔ b = ⟨2 * j.1 + 2, by omega⟩
  refine ⟨fun h ↦ ?_, fun hb ↦ ?_⟩
  · rw [Fin.ext_iff]; split_ifs at h <;> dsimp only <;> omega
  · have hb1 : b.1 = 2 * j.1 + 2 := congrArg Fin.val hb
    rw [ite_eq_right_iff.mpr (fun _ ↦ by omega), ite_eq_left_iff.mpr (fun _ ↦ by omega)]; omega

private lemma toSRGFPairVal_eq_odd_iff {n k : ℕ} (ρ : StandardSignedPartition n k)
    (i : Fin n) (j : Fin k) :
    toSRGFPairVal ρ i = (j.1 : ℤ) + 1 ↔
      ((i.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * j.1 + 1, by omega⟩ := by
  have hi : (i.1 : ℤ) + 1 ∈ signedRange n := mem_signedRange_of_natAbs_le (by omega)
  rw [← ρ.toOrderedSignedPartition.blockOf_eq_iff hi]
  let b := ρ.toOrderedSignedPartition.blockOf ((i.1 : ℤ) + 1) hi
  change (if b.1 = 0 then (0 : ℤ) else if b.1 % 2 = 0 then -((b.1 / 2 : ℕ) : ℤ)
    else (((b.1 + 1) / 2 : ℕ) : ℤ)) = (j.1 : ℤ) + 1 ↔ b = ⟨2 * j.1 + 1, by omega⟩
  refine ⟨fun h ↦ ?_, fun hb ↦ ?_⟩
  · rw [Fin.ext_iff]; split_ifs at h <;> dsimp only <;> omega
  · have hb1 : b.1 = 2 * j.1 + 1 := congrArg Fin.val hb
    rw [ite_eq_right_iff.mpr (fun _ ↦ by omega), ite_eq_right_iff.mpr (fun _ ↦ by omega)]; omega

lemma toSRGFPairVal_natAbs_eq {n k : ℕ} (ρ : StandardSignedPartition n k) (i : Fin n) :
    (toSRGFPairVal ρ i).natAbs =
      ((ρ.toOrderedSignedPartition.blockOf ((i.1 : ℤ) + 1)
        (mem_signedRange_of_natAbs_le (by omega))).1 + 1) / 2 := by
  have hi : (i.1 : ℤ) + 1 ∈ signedRange n := mem_signedRange_of_natAbs_le (by omega)
  let b := (ρ.toOrderedSignedPartition.blockOf ((i.1 : ℤ) + 1) hi).1
  change (if b = 0 then (0 : ℤ) else if b % 2 = 0 then -((b / 2 : ℕ) : ℤ)
    else (((b + 1) / 2 : ℕ) : ℤ)).natAbs = (b + 1) / 2
  split_ifs <;> omega

lemma isSRGF_toSRGFValFun {n k : ℕ} (ρ : StandardSignedPartition n k) :
    SignedRestrictedGrowthWord.IsSRGF (toSRGFValFun ρ) := by
  refine ⟨toSRGFValFun_zero ρ, fun i ↦ by rw [toSRGFValFun_even, toSRGFValFun_odd],
    fun i ↦ ?_, fun i j hj hwi ↦ ?_⟩
  · rw [toSRGFValFun_odd, toSRGFPairVal_natAbs_eq]
    have hi : (i.1 : ℤ) + 1 ∈ signedRange n := mem_signedRange_of_natAbs_le (by omega)
    let b := ρ.toOrderedSignedPartition.blockOf ((i.1 : ℤ) + 1) hi
    change (b.1 + 1) / 2 ≤ 1 + (Finset.Iio i).sup fun r : Fin n ↦
      (toSRGFValFun ρ ⟨2 * r.1 + 1, by omega⟩).natAbs
    rcases le_or_gt ((b.1 + 1) / 2) 1 with hle1 | hge2
    · omega
    · let j : Fin k := ⟨(b.1 + 1) / 2 - 1, by omega⟩
      let j' : Fin k := ⟨(b.1 + 1) / 2 - 2, by omega⟩
      have hm_le_pair : ρ.minAbs ⟨2 * j.1 + 2, by omega⟩ ≤ i.1 + 1 := by
        have hmin_le := ρ.toOrderedSignedPartition.minAbs_le_natAbs_of_mem
          (ρ.toOrderedSignedPartition.mem_blocks_blockOf ((i.1 : ℤ) + 1) hi)
        change ρ.minAbs b ≤ (((i.1 : ℤ) + 1)).natAbs at hmin_le
        rcases Nat.mod_two_eq_zero_or_one b.1 with hmod | hmod
        · rw [show b = ⟨2 * j.1 + 2, by omega⟩ from Fin.ext (by dsimp [j]; omega)] at hmin_le
          exact hmin_le.trans (by omega)
        · rw [show b = ⟨2 * j.1 + 1, by omega⟩ from Fin.ext (by dsimp [j]; omega),
            ← ρ.toOrderedSignedPartition.minAbs_pair_even j] at hmin_le
          exact hmin_le.trans (by omega)
      have hm'_lt : ρ.minAbs ⟨2 * j'.1 + 2, by omega⟩ < i.1 + 1 :=
        (ρ.minAbs_pair_lt_of_lt (Fin.lt_def.mpr (by dsimp [j', j]; omega))).trans_le hm_le_pair
      have hm'_pos := ρ.toOrderedSignedPartition.minAbs_pos_of_ne_zero
        (i := ⟨2 * j'.1 + 2, by omega⟩) (by simp [Fin.ext_iff])
      have hm'_le_n := ρ.toOrderedSignedPartition.minAbs_le ⟨2 * j'.1 + 2, by omega⟩
      let r : Fin n := ⟨ρ.minAbs ⟨2 * j'.1 + 2, by omega⟩ - 1, by omega⟩
      have hrmem : ((r.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * j'.1 + 2, by omega⟩ := by
        rw [show ((r.1 : ℤ) + 1) = (ρ.minAbs ⟨2 * j'.1 + 2, by omega⟩ : ℤ) by dsimp [r]; omega]
        exact ρ.minAbs_mem_even j'
      have hrval : toSRGFValFun ρ ⟨2 * r.1 + 1, by omega⟩ = -((j'.1 : ℤ) + 1) := by
        rw [toSRGFValFun_odd, toSRGFPairVal_eq_even_iff]; exact hrmem
      have hrnat : (toSRGFValFun ρ ⟨2 * r.1 + 1, by omega⟩).natAbs = (b.1 + 1) / 2 - 1 := by
        rw [hrval]; dsimp [j']; omega
      have hsup := Finset.le_sup (f := fun r : Fin n ↦
        (toSRGFValFun ρ ⟨2 * r.1 + 1, by omega⟩).natAbs)
        (Finset.mem_Iio.mpr (by change r.1 < i.1; dsimp [r]; omega))
      omega
  · rw [toSRGFValFun_odd] at hwi
    have hi : (i.1 : ℤ) + 1 ∈ signedRange n := mem_signedRange_of_natAbs_le (by omega)
    let b := ρ.toOrderedSignedPartition.blockOf ((i.1 : ℤ) + 1) hi
    have hbnat := toSRGFPairVal_natAbs_eq ρ i
    have hjk : j ≤ k := by have hblt := b.2; omega
    let jf : Fin k := ⟨j - 1, by omega⟩
    have himem : ((i.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * jf.1 + 1, by omega⟩ :=
      (toSRGFPairVal_eq_odd_iff ρ i jf).mp (by dsimp [jf]; omega)
    let m : ℕ := ρ.minAbs ⟨2 * jf.1 + 2, by omega⟩
    have hm_pos := ρ.toOrderedSignedPartition.minAbs_pos_of_ne_zero
      (i := ⟨2 * jf.1 + 2, by omega⟩) (by simp [Fin.ext_iff])
    have hm_le_n := ρ.toOrderedSignedPartition.minAbs_le ⟨2 * jf.1 + 2, by omega⟩
    have hm_le_i1 : m ≤ i.1 + 1 := by
      have hm1 := ρ.toOrderedSignedPartition.minAbs_le_natAbs_of_mem himem
      rw [← ρ.toOrderedSignedPartition.minAbs_pair_even jf] at hm1
      change m ≤ (((i.1 : ℤ) + 1)).natAbs at hm1; omega
    have hm_ne_i1 : m ≠ i.1 + 1 := fun heq ↦ Finset.disjoint_left.mp
      (ρ.pairwiseDisjoint (i := ⟨2 * jf.1 + 1, by omega⟩) (j := ⟨2 * jf.1 + 2, by omega⟩)
        (by simp [Fin.ext_iff])) himem
      (by rw [show ((i.1 : ℤ) + 1) = (m : ℤ) by omega]; exact ρ.minAbs_mem_even jf)
    let r : Fin n := ⟨m - 1, by omega⟩
    refine ⟨r, Fin.lt_def.mpr (by dsimp [r]; omega), ?_⟩
    rw [toSRGFValFun_odd]
    have hrmem : ((r.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * jf.1 + 2, by omega⟩ := by
      rw [show ((r.1 : ℤ) + 1) = (m : ℤ) by dsimp [r]; omega]; exact ρ.minAbs_mem_even jf
    have hrval := (toSRGFPairVal_eq_even_iff ρ r jf).mpr hrmem
    dsimp [jf] at hrval; omega

lemma maxLetter_toSRGFValFun {n k : ℕ} (ρ : StandardSignedPartition n k) :
    (⟨toSRGFValFun ρ, isSRGF_toSRGFValFun ρ⟩ : SignedRestrictedGrowthWord n).maxLetter = k := by
  rw [SignedRestrictedGrowthWord.maxLetter_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun i _ ↦ ?_
    rw [SignedRestrictedGrowthWord.pairVal_apply]; dsimp only
    rw [toSRGFValFun_odd, toSRGFPairVal_natAbs_eq]
    have hlt := (ρ.toOrderedSignedPartition.blockOf ((i.1 : ℤ) + 1)
      (mem_signedRange_of_natAbs_le (by omega))).2
    omega
  · rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact Nat.zero_le _
    · let jmax : Fin k := ⟨k - 1, by omega⟩
      let m : ℕ := ρ.minAbs ⟨2 * jmax.1 + 2, by omega⟩
      have hm_pos := ρ.toOrderedSignedPartition.minAbs_pos_of_ne_zero
        (i := ⟨2 * jmax.1 + 2, by omega⟩) (by simp [Fin.ext_iff])
      have hm_le_n := ρ.toOrderedSignedPartition.minAbs_le ⟨2 * jmax.1 + 2, by omega⟩
      let i : Fin n := ⟨m - 1, by omega⟩
      have himem : ((i.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * jmax.1 + 2, by omega⟩ := by
        rw [show ((i.1 : ℤ) + 1) = (m : ℤ) by dsimp [i]; omega]; exact ρ.minAbs_mem_even jmax
      have hval := (toSRGFPairVal_eq_even_iff ρ i jmax).mpr himem
      have hnat : (SignedRestrictedGrowthWord.pairVal
          ⟨toSRGFValFun ρ, isSRGF_toSRGFValFun ρ⟩ i).natAbs = k := by
        rw [SignedRestrictedGrowthWord.pairVal_apply]; dsimp only
        rw [toSRGFValFun_odd, hval]; dsimp [jmax]; omega
      exact hnat.symm.trans_le (Finset.le_sup (f := fun r : Fin n ↦
        (SignedRestrictedGrowthWord.pairVal
          ⟨toSRGFValFun ρ, isSRGF_toSRGFValFun ρ⟩ r).natAbs) (Finset.mem_univ i))

/-- Map `toSRGF` sending a standard signed partition $\rho \in S_B(\langle n \rangle, k)$ to its
corresponding SRGF in $SR_{n,k}$. -/
def toSRGF {n k : ℕ} (ρ : StandardSignedPartition n k) :
    SignedRestrictedGrowthWordBlock n k :=
  ⟨⟨toSRGFValFun ρ, isSRGF_toSRGFValFun ρ⟩, maxLetter_toSRGFValFun ρ⟩

@[simp, grind =]
lemma toSRGF_val_zero {n k : ℕ} (ρ : StandardSignedPartition n k) :
    (toSRGF ρ).val.val 0 = 0 := rfl

@[grind =]
lemma toSRGF_pairVal_eq_zero_iff {n k : ℕ} (ρ : StandardSignedPartition n k) (i : Fin n) :
    (toSRGF ρ).val.pairVal i = 0 ↔ ((i.1 : ℤ) + 1) ∈ ρ.blocks 0 := by
  change toSRGFValFun ρ ⟨2 * i.1 + 1, by omega⟩ = 0 ↔ _
  rw [toSRGFValFun_odd]; exact toSRGFPairVal_eq_zero_iff ρ i

@[grind =]
lemma toSRGF_pairVal_eq_neg_iff {n k : ℕ} (ρ : StandardSignedPartition n k) (i : Fin n)
    (j : Fin k) :
    (toSRGF ρ).val.pairVal i = -((j.1 : ℤ) + 1) ↔
      ((i.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * j.1 + 2, by omega⟩ := by
  change toSRGFValFun ρ ⟨2 * i.1 + 1, by omega⟩ = -((j.1 : ℤ) + 1) ↔ _
  rw [toSRGFValFun_odd]; exact toSRGFPairVal_eq_even_iff ρ i j

@[grind =]
lemma toSRGF_pairVal_eq_pos_iff {n k : ℕ} (ρ : StandardSignedPartition n k) (i : Fin n)
    (j : Fin k) :
    (toSRGF ρ).val.pairVal i = (j.1 : ℤ) + 1 ↔
      ((i.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * j.1 + 1, by omega⟩ := by
  change toSRGFValFun ρ ⟨2 * i.1 + 1, by omega⟩ = (j.1 : ℤ) + 1 ↔ _
  rw [toSRGFValFun_odd]; exact toSRGFPairVal_eq_odd_iff ρ i j

lemma toSRGF_pairVal_natAbs_eq_iff {n k : ℕ} (ρ : StandardSignedPartition n k) (i : Fin n)
    (j : Fin k) :
    ((toSRGF ρ).val.pairVal i).natAbs = j.1 + 1 ↔
      ((i.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * j.1 + 1, by omega⟩ ∨
        ((i.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * j.1 + 2, by omega⟩ := by
  rw [← toSRGF_pairVal_eq_pos_iff, ← toSRGF_pairVal_eq_neg_iff]; omega

/-- Block index in `Fin (2 * k + 1)` assigned to a pair letter `v` and sign `isPos`. -/
def pairTargetBlock {k : ℕ} (v : ℤ) (hv : v.natAbs ≤ k) (isPos : Bool) : Fin (2 * k + 1) :=
  if v = 0 then 0
  else if isPos then if v < 0 then ⟨2 * v.natAbs, by omega⟩ else ⟨2 * v.natAbs - 1, by omega⟩
  else if v < 0 then ⟨2 * v.natAbs - 1, by omega⟩ else ⟨2 * v.natAbs, by omega⟩

private lemma pairTargetBlock_eq_zero_iff {k : ℕ} (v : ℤ) (hv : v.natAbs ≤ k) (isPos : Bool) :
    pairTargetBlock v hv isPos = 0 ↔ v = 0 := by
  dsimp only [pairTargetBlock]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  split_ifs at h <;> simp_all [Fin.ext_iff] <;> omega

private lemma pairTargetBlock_eq_even_iff {k : ℕ} (v : ℤ) (hv : v.natAbs ≤ k) (isPos : Bool)
    (r : Fin k) :
    pairTargetBlock v hv isPos = ⟨2 * r.1 + 2, by omega⟩ ↔
      (isPos = true ∧ v = -((r.1 : ℤ) + 1)) ∨ (isPos = false ∧ v = (r.1 : ℤ) + 1) := by
  dsimp only [pairTargetBlock]
  refine ⟨fun h ↦ ?_, ?_⟩
  · split_ifs at h <;> simp_all [Fin.ext_iff] <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> split_ifs <;> simp_all [Fin.ext_iff] <;> omega

private lemma pairTargetBlock_eq_odd_iff {k : ℕ} (v : ℤ) (hv : v.natAbs ≤ k) (isPos : Bool)
    (r : Fin k) :
    pairTargetBlock v hv isPos = ⟨2 * r.1 + 1, by omega⟩ ↔
      (isPos = true ∧ v = (r.1 : ℤ) + 1) ∨ (isPos = false ∧ v = -((r.1 : ℤ) + 1)) := by
  dsimp only [pairTargetBlock]
  refine ⟨fun h ↦ ?_, ?_⟩
  · split_ifs at h <;> simp_all [Fin.ext_iff] <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> split_ifs <;> simp_all [Fin.ext_iff] <;> omega

/-- Block index `Fin (2 * k + 1)` assigned to `x ∈ signedRange n` by `w ∈ SR_{n,k}`. -/
def targetBlockOfSRGF {n k : ℕ} (w : SignedRestrictedGrowthWordBlock n k) (x : ℤ) :
    Fin (2 * k + 1) :=
  if hx0 : x = 0 then 0
  else if hxn : x.natAbs ≤ n then
    let i : Fin n := ⟨x.natAbs - 1, by omega⟩
    pairTargetBlock (w.val.pairVal i)
      ((w.val.pairVal_natAbs_le_maxLetter i).trans_eq w.maxLetter_eq) (decide (0 < x))
  else 0

private lemma targetBlockOfSRGF_of_ne_zero {n k : ℕ} (w : SignedRestrictedGrowthWordBlock n k)
    {x : ℤ} (hx : x ∈ signedRange n) (hx0 : x ≠ 0) :
    targetBlockOfSRGF w x =
      let i : Fin n := ⟨x.natAbs - 1, by have := natAbs_le_of_mem_signedRange hx; omega⟩
      pairTargetBlock (w.val.pairVal i)
        ((w.val.pairVal_natAbs_le_maxLetter i).trans_eq w.maxLetter_eq) (decide (0 < x)) := by
  have hxn := natAbs_le_of_mem_signedRange hx
  dsimp only [targetBlockOfSRGF]; rw [dite_eq_right hx0, dite_eq_left hxn]

lemma targetBlockOfSRGF_eq_zero_iff {n k : ℕ} (w : SignedRestrictedGrowthWordBlock n k)
    {x : ℤ} (hx : x ∈ signedRange n) :
    targetBlockOfSRGF w x = 0 ↔
      x = 0 ∨ ∃ i : Fin n, w.val.pairVal i = 0 ∧
        (x = (i.1 : ℤ) + 1 ∨ x = -((i.1 : ℤ) + 1)) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [targetBlockOfSRGF]
  · rw [targetBlockOfSRGF_of_ne_zero w hx hx0]; dsimp only
    rw [pairTargetBlock_eq_zero_iff]
    have hxn := natAbs_le_of_mem_signedRange hx
    let i : Fin n := ⟨x.natAbs - 1, by omega⟩
    refine ⟨fun h ↦ Or.inr ⟨i, h, by dsimp [i]; omega⟩, ?_⟩
    rintro (rfl | ⟨i', hi', h⟩)
    · exact absurd rfl hx0
    · obtain rfl : i = i' := Fin.ext (by dsimp [i]; omega); exact hi'

lemma targetBlockOfSRGF_eq_even_iff {n k : ℕ} (w : SignedRestrictedGrowthWordBlock n k)
    {x : ℤ} (hx : x ∈ signedRange n) (r : Fin k) :
    targetBlockOfSRGF w x = ⟨2 * r.1 + 2, by omega⟩ ↔
      ∃ i : Fin n, (w.val.pairVal i = -((r.1 : ℤ) + 1) ∧ x = (i.1 : ℤ) + 1) ∨
        (w.val.pairVal i = (r.1 : ℤ) + 1 ∧ x = -((i.1 : ℤ) + 1)) := by
  have hxn := natAbs_le_of_mem_signedRange hx; clear hx
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [targetBlockOfSRGF, Fin.ext_iff]; omega
  · dsimp only [targetBlockOfSRGF]
    rw [dite_eq_right hx0, dite_eq_left hxn, pairTargetBlock_eq_even_iff]
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    refine ⟨?_, ?_⟩
    · rintro (⟨hpos, hv⟩ | ⟨hneg, hv⟩)
      · let i : Fin n := ⟨x.natAbs - 1, by omega⟩; exact ⟨i, Or.inl ⟨hv, by dsimp [i]; omega⟩⟩
      · let i : Fin n := ⟨x.natAbs - 1, by omega⟩; exact ⟨i, Or.inr ⟨hv, by dsimp [i]; omega⟩⟩
    · rintro ⟨i', ⟨hv, rfl⟩ | ⟨hv, rfl⟩⟩
      · have hi_eq : (⟨((i'.1 : ℤ) + 1).natAbs - 1, by omega⟩ : Fin n) = i' :=
          Fin.ext (by dsimp; omega)
        rw [hi_eq]; exact Or.inl ⟨by omega, hv⟩
      · have hi_eq : (⟨(-((i'.1 : ℤ) + 1)).natAbs - 1, by omega⟩ : Fin n) = i' :=
          Fin.ext (by dsimp; omega)
        rw [hi_eq]; exact Or.inr ⟨by omega, hv⟩

lemma targetBlockOfSRGF_eq_odd_iff {n k : ℕ} (w : SignedRestrictedGrowthWordBlock n k)
    {x : ℤ} (hx : x ∈ signedRange n) (r : Fin k) :
    targetBlockOfSRGF w x = ⟨2 * r.1 + 1, by omega⟩ ↔
      ∃ i : Fin n, (w.val.pairVal i = (r.1 : ℤ) + 1 ∧ x = (i.1 : ℤ) + 1) ∨
        (w.val.pairVal i = -((r.1 : ℤ) + 1) ∧ x = -((i.1 : ℤ) + 1)) := by
  have hxn := natAbs_le_of_mem_signedRange hx; clear hx
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [targetBlockOfSRGF, Fin.ext_iff]; omega
  · dsimp only [targetBlockOfSRGF]
    rw [dite_eq_right hx0, dite_eq_left hxn, pairTargetBlock_eq_odd_iff]
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    refine ⟨?_, ?_⟩
    · rintro (⟨hpos, hv⟩ | ⟨hneg, hv⟩)
      · let i : Fin n := ⟨x.natAbs - 1, by omega⟩; exact ⟨i, Or.inl ⟨hv, by dsimp [i]; omega⟩⟩
      · let i : Fin n := ⟨x.natAbs - 1, by omega⟩; exact ⟨i, Or.inr ⟨hv, by dsimp [i]; omega⟩⟩
    · rintro ⟨i', ⟨hv, rfl⟩ | ⟨hv, rfl⟩⟩
      · have hi_eq : (⟨((i'.1 : ℤ) + 1).natAbs - 1, by omega⟩ : Fin n) = i' :=
          Fin.ext (by dsimp; omega)
        rw [hi_eq]; exact Or.inl ⟨by omega, hv⟩
      · have hi_eq : (⟨(-((i'.1 : ℤ) + 1)).natAbs - 1, by omega⟩ : Fin n) = i' :=
          Fin.ext (by dsimp; omega)
        rw [hi_eq]; exact Or.inr ⟨by omega, hv⟩

/-- Underlying ordered signed partition reconstructed from `w ∈ SR_{n,k}`. -/
def ofSRGFOrdered {n k : ℕ} (w : SignedRestrictedGrowthWordBlock n k) :
    OrderedSignedPartition n k where
  blocks b := (signedRange n).filter fun x ↦ targetBlockOfSRGF w x = b
  nonempty b := by
    rcases Nat.eq_zero_or_pos b.1 with hb0 | hbpos
    · obtain rfl : b = 0 := Fin.ext hb0
      exact ⟨0, Finset.mem_filter.mpr ⟨zero_mem_signedRange n, rfl⟩⟩
    · rcases Nat.mod_two_eq_zero_or_one b.1 with hmod | hmod
      · let r : Fin k := ⟨b.1 / 2 - 1, by omega⟩
        obtain ⟨i, hi⟩ := w.val.exists_pairVal_eq_neg_of_le_maxLetter (m := r.1 + 1) (by omega)
          (by rw [w.maxLetter_eq]; omega)
        have hx : (i.1 : ℤ) + 1 ∈ signedRange n := mem_signedRange_of_natAbs_le (by omega)
        refine ⟨(i.1 : ℤ) + 1, Finset.mem_filter.mpr ⟨hx, ?_⟩⟩
        rw [show b = ⟨2 * r.1 + 2, by omega⟩ from Fin.ext (by dsimp [r]; omega),
          targetBlockOfSRGF_eq_even_iff w hx r]
        exact ⟨i, Or.inl ⟨by exact_mod_cast hi, rfl⟩⟩
      · let r : Fin k := ⟨b.1 / 2, by omega⟩
        obtain ⟨i, hi⟩ := w.val.exists_pairVal_eq_neg_of_le_maxLetter (m := r.1 + 1) (by omega)
          (by rw [w.maxLetter_eq]; omega)
        have hx : -((i.1 : ℤ) + 1) ∈ signedRange n := mem_signedRange_of_natAbs_le (by omega)
        refine ⟨-((i.1 : ℤ) + 1), Finset.mem_filter.mpr ⟨hx, ?_⟩⟩
        rw [show b = ⟨2 * r.1 + 1, by omega⟩ from Fin.ext (by dsimp [r]; omega),
          targetBlockOfSRGF_eq_odd_iff w hx r]
        exact ⟨i, Or.inr ⟨by exact_mod_cast hi, rfl⟩⟩
  pairwiseDisjoint b₁ b₂ hne := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    rw [Finset.mem_filter] at hx₁ hx₂; exact hne (hx₁.2.symm.trans hx₂.2)
  biUnion_eq := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨targetBlockOfSRGF w x, hx, rfl⟩⟩
  zero_mem_zeroBlock := Finset.mem_filter.mpr ⟨zero_mem_signedRange n, rfl⟩
  neg_mem_zeroBlock {x} hx := by
    rw [Finset.mem_filter] at hx ⊢
    have hnx := (neg_mem_signedRange_iff n x).mpr hx.1
    refine ⟨hnx, (targetBlockOfSRGF_eq_zero_iff w hnx).mpr ?_⟩
    rcases (targetBlockOfSRGF_eq_zero_iff w hx.1).mp hx.2 with rfl | ⟨i, hi, rfl | rfl⟩
    · exact Or.inl neg_zero
    · exact Or.inr ⟨i, hi, Or.inr rfl⟩
    · exact Or.inr ⟨i, hi, Or.inl (by simp)⟩
  pair_neg_eq r := by
    ext x; simp only [Finset.mem_image, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rintro ⟨hx, hblk⟩; rw [targetBlockOfSRGF_eq_even_iff w hx r] at hblk
      have hnx := (neg_mem_signedRange_iff n x).mpr hx
      refine ⟨-x, ⟨hnx, (targetBlockOfSRGF_eq_odd_iff w hnx r).mpr ?_⟩, neg_neg x⟩
      obtain ⟨i, ⟨hi, rfl⟩ | ⟨hi, rfl⟩⟩ := hblk
      · exact ⟨i, Or.inr ⟨hi, rfl⟩⟩
      · exact ⟨i, Or.inl ⟨hi, by simp⟩⟩
    · rintro ⟨y, ⟨hy, hblk⟩, rfl⟩; rw [targetBlockOfSRGF_eq_odd_iff w hy r] at hblk
      have hny := (neg_mem_signedRange_iff n y).mpr hy
      refine ⟨hny, (targetBlockOfSRGF_eq_even_iff w hny r).mpr ?_⟩
      obtain ⟨i, ⟨hi, rfl⟩ | ⟨hi, rfl⟩⟩ := hblk
      · exact ⟨i, Or.inr ⟨hi, rfl⟩⟩
      · exact ⟨i, Or.inl ⟨hi, by simp⟩⟩

lemma ofSRGFOrdered_minAbs_eq {n k : ℕ} (w : SignedRestrictedGrowthWordBlock n k) (r : Fin k) :
    ∃ iMin : Fin n, (w.val.pairVal iMin).natAbs = r.1 + 1 ∧
      (∀ i : Fin n, (w.val.pairVal i).natAbs = r.1 + 1 → iMin ≤ i) ∧
      (ofSRGFOrdered w).minAbs ⟨2 * r.1 + 2, by omega⟩ = iMin.1 + 1 := by
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (w.val.pairVal i).natAbs = r.1 + 1
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := w.val.exists_pairVal_eq_neg_of_le_maxLetter (m := r.1 + 1) (by omega)
      (by rw [w.maxLetter_eq]; omega)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩⟩
  let iMin : Fin n := S.min' hS
  have hiMinS : iMin ∈ S := Finset.min'_mem S hS
  have hiMinNat : (w.val.pairVal iMin).natAbs = r.1 + 1 := (Finset.mem_filter.mp hiMinS).2
  have hminle : ∀ i : Fin n, (w.val.pairVal i).natAbs = r.1 + 1 → iMin ≤ i :=
    fun i hi ↦ Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  have himg : ((ofSRGFOrdered w).blocks ⟨2 * r.1 + 2, by omega⟩).image Int.natAbs =
      S.image (fun i : Fin n ↦ i.1 + 1) := by
    ext m; simp only [Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hmem, rfl⟩
      rcases Finset.mem_filter.mp hmem with ⟨hx, hblk⟩
      rw [targetBlockOfSRGF_eq_even_iff w hx r] at hblk
      obtain ⟨i, ⟨hi, rfl⟩ | ⟨hi, rfl⟩⟩ := hblk <;>
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      have hi' : (w.val.pairVal i).natAbs = r.1 + 1 := (Finset.mem_filter.mp hi).2
      change ∃ x ∈ (signedRange n).filter (fun x ↦ targetBlockOfSRGF w x =
        ⟨2 * r.1 + 2, by omega⟩), x.natAbs = i.1 + 1
      rcases Int.natAbs_eq (w.val.pairVal i) with hpos | hneg
      · have hx : -((i.1 : ℤ) + 1) ∈ signedRange n := mem_signedRange_of_natAbs_le (by omega)
        exact ⟨-((i.1 : ℤ) + 1), Finset.mem_filter.mpr
          ⟨hx, (targetBlockOfSRGF_eq_even_iff w hx r).mpr ⟨i, Or.inr ⟨by omega, rfl⟩⟩⟩, by omega⟩
      · have hx : (i.1 : ℤ) + 1 ∈ signedRange n := mem_signedRange_of_natAbs_le (by omega)
        exact ⟨(i.1 : ℤ) + 1, Finset.mem_filter.mpr
          ⟨hx, (targetBlockOfSRGF_eq_even_iff w hx r).mpr ⟨i, Or.inl ⟨by omega, rfl⟩⟩⟩, by omega⟩
  have h1 : (ofSRGFOrdered w).minAbs ⟨2 * r.1 + 2, by omega⟩ ≤ iMin.1 + 1 := by
    rw [OrderedSignedPartition.minAbs_def]
    exact Finset.min'_le _ _ (by rw [himg]; exact Finset.mem_image_of_mem _ hiMinS)
  have h2 : iMin.1 + 1 ≤ (ofSRGFOrdered w).minAbs ⟨2 * r.1 + 2, by omega⟩ := by
    rw [OrderedSignedPartition.minAbs_def]
    refine Finset.le_min' _ _ (iMin.1 + 1) fun m hm ↦ ?_
    rw [himg, Finset.mem_image] at hm; obtain ⟨i, hi, rfl⟩ := hm
    exact Nat.add_le_add_right (Fin.le_def.mp (hminle i (Finset.mem_filter.mp hi).2)) 1
  exact ⟨iMin, hiMinNat, hminle, le_antisymm h1 h2⟩

lemma isStandard_ofSRGFOrdered {n k : ℕ} (w : SignedRestrictedGrowthWordBlock n k) :
    (ofSRGFOrdered w).IsStandard := by
  refine ⟨fun r ↦ ?_, Fin.strictMono_iff_lt_succ.mpr fun j ↦ ?_⟩
  · obtain ⟨iMin, hiMinNat, hminle, hmin_eq⟩ := ofSRGFOrdered_minAbs_eq w r; rw [hmin_eq]
    have hval : w.val.pairVal iMin = -((r.1 : ℤ) + 1) := by
      rcases Int.natAbs_eq (w.val.pairVal iMin) with hpos | hneg
      · obtain ⟨i', hi', hwi'⟩ := w.val.isSRGF.exists_neg_lt_of_pos (j := r.1 + 1) (by omega)
          (by simpa [SignedRestrictedGrowthWord.pairVal_apply] using
            (by omega : w.val.pairVal iMin = _))
        exact absurd hi' (not_lt_of_ge (hminle i'
          (by rw [SignedRestrictedGrowthWord.pairVal_apply, hwi']; omega)))
      · omega
    have hx : ((iMin.1 + 1 : ℕ) : ℤ) ∈ signedRange n := mem_signedRange_of_natAbs_le (by omega)
    exact Finset.mem_filter.mpr ⟨hx, (targetBlockOfSRGF_eq_even_iff w hx r).mpr
      ⟨iMin, Or.inl ⟨hval, by simp⟩⟩⟩
  · rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · have hkpos : 0 < k := Nat.zero_lt_of_lt j.2
      have h0 : (⟨2 * j.castSucc.1, by omega⟩ : Fin (2 * k + 1)) = 0 := by ext; simp [hj0]
      obtain ⟨iMin, _, _, hmin_eq⟩ := ofSRGFOrdered_minAbs_eq w ⟨0, hkpos⟩
      have h2 : (⟨2 * j.succ.1, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * 0 + 2, by omega⟩ := by
        ext; simp [hj0]
      rw [h0, (ofSRGFOrdered w).minAbs_zero, h2, hmin_eq]; exact Nat.succ_pos _
    · let r : Fin k := ⟨j.1 - 1, by omega⟩
      let r' : Fin k := ⟨j.1, j.2⟩
      have h1 : (⟨2 * j.castSucc.1, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * r.1 + 2, by omega⟩ := by
        ext; dsimp [r]; omega
      have h2 : (⟨2 * j.succ.1, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * r'.1 + 2, by omega⟩ := by
        ext; dsimp [r']; omega
      obtain ⟨iMin, _, hminle, hmin_eq⟩ := ofSRGFOrdered_minAbs_eq w r
      obtain ⟨iMin', hiMin'Nat, _, hmin'_eq⟩ := ofSRGFOrdered_minAbs_eq w r'
      rw [h1, h2, hmin_eq, hmin'_eq]
      have hbd := w.val.isSRGF.natAbs_le_one_add_sup iMin'
      have hnat : (w.val.val ⟨2 * iMin'.1 + 1, by omega⟩).natAbs = r.1 + 2 := by
        rw [SignedRestrictedGrowthWord.pairVal_apply] at hiMin'Nat
        dsimp [r, r'] at hiMin'Nat ⊢; omega
      have hsup : r.1 + 1 ≤ (Finset.Iio iMin').sup
          (fun p : Fin n ↦ (w.val.pairVal p).natAbs) := by
        change r.1 + 1 ≤ (Finset.Iio iMin').sup fun p : Fin n ↦
          (w.val.val ⟨2 * p.1 + 1, by omega⟩).natAbs
        omega
      obtain ⟨i', hi'lt, hwi'⟩ := w.val.exists_pairVal_eq_neg_lt_of_le_sup (by omega) hsup
      exact Nat.add_lt_add_right (lt_of_le_of_lt (hminle i' (by rw [hwi']; omega)) hi'lt) 1

/-- Map `ofSRGF` sending a bounded SRGF $w \in SR_{n,k}$ to the corresponding standard signed
partition in $S_B(\langle n \rangle, k)$. -/
def ofSRGF {n k : ℕ} (w : SignedRestrictedGrowthWordBlock n k) : StandardSignedPartition n k :=
  ⟨ofSRGFOrdered w, isStandard_ofSRGFOrdered w⟩

private lemma mem_ofSRGF_blocks_iff {n k : ℕ} (w : SignedRestrictedGrowthWordBlock n k)
    (b : Fin (2 * k + 1)) (x : ℤ) :
    x ∈ (ofSRGF w).blocks b ↔ x ∈ signedRange n ∧ targetBlockOfSRGF w x = b :=
  Finset.mem_filter

@[simp, grind =]
lemma mem_ofSRGF_blocks_zero_iff {n k : ℕ} (w : SignedRestrictedGrowthWordBlock n k) (x : ℤ) :
    x ∈ (ofSRGF w).blocks 0 ↔
      x = 0 ∨ ∃ i : Fin n, w.val.pairVal i = 0 ∧
        (x = (i.1 : ℤ) + 1 ∨ x = -((i.1 : ℤ) + 1)) := by
  rw [mem_ofSRGF_blocks_iff]
  refine ⟨fun ⟨hx, h⟩ ↦ (targetBlockOfSRGF_eq_zero_iff w hx).mp h, fun h ↦ ?_⟩
  have hx : x ∈ signedRange n := by
    rcases h with rfl | ⟨i, _, rfl | rfl⟩
    · exact zero_mem_signedRange n
    · exact mem_signedRange_of_natAbs_le (by omega)
    · exact mem_signedRange_of_natAbs_le (by omega)
  exact ⟨hx, (targetBlockOfSRGF_eq_zero_iff w hx).mpr h⟩

@[simp, grind =]
lemma mem_ofSRGF_blocks_even_iff {n k : ℕ} (w : SignedRestrictedGrowthWordBlock n k)
    (r : Fin k) (x : ℤ) :
    x ∈ (ofSRGF w).blocks ⟨2 * r.1 + 2, by omega⟩ ↔
      ∃ i : Fin n, (w.val.pairVal i = -((r.1 : ℤ) + 1) ∧ x = (i.1 : ℤ) + 1) ∨
        (w.val.pairVal i = (r.1 : ℤ) + 1 ∧ x = -((i.1 : ℤ) + 1)) := by
  rw [mem_ofSRGF_blocks_iff]
  refine ⟨fun ⟨hx, h⟩ ↦ (targetBlockOfSRGF_eq_even_iff w hx r).mp h, fun h ↦ ?_⟩
  have hx : x ∈ signedRange n := by
    obtain ⟨i, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := h <;> exact mem_signedRange_of_natAbs_le (by omega)
  exact ⟨hx, (targetBlockOfSRGF_eq_even_iff w hx r).mpr h⟩

@[simp, grind =]
lemma mem_ofSRGF_blocks_odd_iff {n k : ℕ} (w : SignedRestrictedGrowthWordBlock n k)
    (r : Fin k) (x : ℤ) :
    x ∈ (ofSRGF w).blocks ⟨2 * r.1 + 1, by omega⟩ ↔
      ∃ i : Fin n, (w.val.pairVal i = (r.1 : ℤ) + 1 ∧ x = (i.1 : ℤ) + 1) ∨
        (w.val.pairVal i = -((r.1 : ℤ) + 1) ∧ x = -((i.1 : ℤ) + 1)) := by
  rw [mem_ofSRGF_blocks_iff]
  refine ⟨fun ⟨hx, h⟩ ↦ (targetBlockOfSRGF_eq_odd_iff w hx r).mp h, fun h ↦ ?_⟩
  have hx : x ∈ signedRange n := by
    obtain ⟨i, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := h <;> exact mem_signedRange_of_natAbs_le (by omega)
  exact ⟨hx, (targetBlockOfSRGF_eq_odd_iff w hx r).mpr h⟩

private lemma targetBlockOfSRGF_toSRGF {n k : ℕ} (ρ : StandardSignedPartition n k) {x : ℤ}
    (hx : x ∈ signedRange n) :
    targetBlockOfSRGF (toSRGF ρ) x = ρ.toOrderedSignedPartition.blockOf x hx := by
  let b := ρ.toOrderedSignedPartition.blockOf x hx
  change targetBlockOfSRGF (toSRGF ρ) x = b
  have hxb : x ∈ ρ.blocks b := ρ.toOrderedSignedPartition.mem_blocks_blockOf x hx
  rcases Nat.eq_zero_or_pos b.1 with hb0 | hbpos
  · have hb : b = 0 := Fin.ext hb0; rw [hb, targetBlockOfSRGF_eq_zero_iff (toSRGF ρ) hx]
    rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
    · have hxn := natAbs_le_of_mem_signedRange hx
      let i : Fin n := ⟨x.natAbs - 1, by omega⟩
      have hxi : x = -((i.1 : ℤ) + 1) := by dsimp [i]; omega
      have hposmem : ((i.1 : ℤ) + 1) ∈ ρ.blocks 0 := by
        rw [← neg_neg ((i.1 : ℤ) + 1), ← hxi]; exact ρ.neg_mem_zeroBlock (hb ▸ hxb)
      exact Or.inr ⟨i, (toSRGF_pairVal_eq_zero_iff ρ i).mpr hposmem, Or.inr hxi⟩
    · exact Or.inl rfl
    · have hxn := natAbs_le_of_mem_signedRange hx
      let i : Fin n := ⟨x.natAbs - 1, by omega⟩
      have hxi : x = (i.1 : ℤ) + 1 := by dsimp [i]; omega
      exact Or.inr ⟨i, (toSRGF_pairVal_eq_zero_iff ρ i).mpr (hxi ▸ hb ▸ hxb), Or.inl hxi⟩
  · have hxne : x ≠ 0 := fun h0 ↦ ρ.toOrderedSignedPartition.zero_notMem_of_ne_zero
      (Fin.ne_of_val_ne (Nat.ne_of_gt hbpos)) (h0 ▸ hxb)
    have hxn := natAbs_le_of_mem_signedRange hx
    let i : Fin n := ⟨x.natAbs - 1, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one b.1 with hmod | hmod
    · let r : Fin k := ⟨b.1 / 2 - 1, by omega⟩
      have hb : b = ⟨2 * r.1 + 2, by omega⟩ := Fin.ext (by dsimp [r]; omega)
      rw [hb, targetBlockOfSRGF_eq_even_iff (toSRGF ρ) hx r]
      rcases lt_or_gt_of_ne hxne with hxneg | hxpos
      · have hxi : x = -((i.1 : ℤ) + 1) := by dsimp [i]; omega
        have hodd : ((i.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * r.1 + 1, by omega⟩ := by
          rw [← neg_neg ((i.1 : ℤ) + 1), ← hxi]
          exact (ρ.toOrderedSignedPartition.mem_pair_even_iff_neg_mem_odd r x).mp (hb ▸ hxb)
        exact ⟨i, Or.inr ⟨(toSRGF_pairVal_eq_pos_iff ρ i r).mpr hodd, hxi⟩⟩
      · have hxi : x = (i.1 : ℤ) + 1 := by dsimp [i]; omega
        exact ⟨i, Or.inl ⟨(toSRGF_pairVal_eq_neg_iff ρ i r).mpr (hxi ▸ hb ▸ hxb), hxi⟩⟩
    · let r : Fin k := ⟨b.1 / 2, by omega⟩
      have hb : b = ⟨2 * r.1 + 1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
      rw [hb, targetBlockOfSRGF_eq_odd_iff (toSRGF ρ) hx r]
      rcases lt_or_gt_of_ne hxne with hxneg | hxpos
      · have hxi : x = -((i.1 : ℤ) + 1) := by dsimp [i]; omega
        have heven : ((i.1 : ℤ) + 1) ∈ ρ.blocks ⟨2 * r.1 + 2, by omega⟩ := by
          rw [← neg_neg ((i.1 : ℤ) + 1), ← hxi]
          exact (ρ.toOrderedSignedPartition.mem_pair_odd_iff_neg_mem_even r x).mp (hb ▸ hxb)
        exact ⟨i, Or.inr ⟨(toSRGF_pairVal_eq_neg_iff ρ i r).mpr heven, hxi⟩⟩
      · have hxi : x = (i.1 : ℤ) + 1 := by dsimp [i]; omega
        exact ⟨i, Or.inl ⟨(toSRGF_pairVal_eq_pos_iff ρ i r).mpr (hxi ▸ hb ▸ hxb), hxi⟩⟩

lemma ofSRGF_toSRGF {n k : ℕ} (ρ : StandardSignedPartition n k) :
    ofSRGF (toSRGF ρ) = ρ := by
  ext b x; rw [mem_ofSRGF_blocks_iff]
  refine ⟨fun ⟨hx, h⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rwa [targetBlockOfSRGF_toSRGF ρ hx, ρ.toOrderedSignedPartition.blockOf_eq_iff hx] at h
  · have hx' := ρ.toOrderedSignedPartition.subset_signedRange b hx
    exact ⟨hx', (targetBlockOfSRGF_toSRGF ρ hx').trans
      ((ρ.toOrderedSignedPartition.blockOf_eq_iff hx').mpr hx)⟩

lemma toSRGF_ofSRGF_pairVal {n k : ℕ} (w : SignedRestrictedGrowthWordBlock n k) (i : Fin n) :
    (toSRGF (ofSRGF w)).val.pairVal i = w.val.pairVal i := by
  have hle : (w.val.pairVal i).natAbs ≤ k :=
    (w.val.pairVal_natAbs_le_maxLetter i).trans_eq w.maxLetter_eq
  let v := w.val.pairVal i; change (toSRGF (ofSRGF w)).val.pairVal i = v
  rcases lt_trichotomy v 0 with hvneg | hv0 | hvpos
  · let r : Fin k := ⟨v.natAbs - 1, by omega⟩
    have hvr : v = -((r.1 : ℤ) + 1) := by dsimp [r]; omega
    rw [hvr, toSRGF_pairVal_eq_neg_iff, mem_ofSRGF_blocks_even_iff]; exact ⟨i, Or.inl ⟨hvr, rfl⟩⟩
  · rw [hv0, toSRGF_pairVal_eq_zero_iff, mem_ofSRGF_blocks_zero_iff]
    exact Or.inr ⟨i, hv0, Or.inl rfl⟩
  · let r : Fin k := ⟨v.natAbs - 1, by omega⟩
    have hvr : v = (r.1 : ℤ) + 1 := by dsimp [r]; omega
    rw [hvr, toSRGF_pairVal_eq_pos_iff, mem_ofSRGF_blocks_odd_iff]; exact ⟨i, Or.inl ⟨hvr, rfl⟩⟩

lemma toSRGF_ofSRGF {n k : ℕ} (w : SignedRestrictedGrowthWordBlock n k) :
    toSRGF (ofSRGF w) = w := by
  ext p
  rcases Nat.eq_zero_or_pos p.1 with hp0 | hppos
  · have hp : p = 0 := Fin.ext hp0; simp [hp]
  · let i : Fin n := ⟨(p.1 - 1) / 2, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one p.1 with hmod | hmod
    · rw [show p = ⟨2 * i.1 + 2, by omega⟩ from Fin.ext (by dsimp [i]; omega)]
      change (toSRGF (ofSRGF w)).val.pairStar i = w.val.pairStar i
      rw [SignedRestrictedGrowthWord.pairStar_eq_neg_pairVal,
        SignedRestrictedGrowthWord.pairStar_eq_neg_pairVal, toSRGF_ofSRGF_pairVal]
    · rw [show p = ⟨2 * i.1 + 1, by omega⟩ from Fin.ext (by dsimp [i]; omega)]
      exact toSRGF_ofSRGF_pairVal w i

/-- Constructive bijection $S_B(\langle n \rangle, k) \simeq SR_{n,k}$ between standard signed
partitions into `2 * k + 1` blocks and SRGFs of length `2 * n + 1` with maximal letter `k`. -/
def equivSignedRestrictedGrowthWordBlock (n k : ℕ) :
    StandardSignedPartition n k ≃ SignedRestrictedGrowthWordBlock n k where
  toFun := toSRGF
  invFun := ofSRGF
  left_inv := ofSRGF_toSRGF
  right_inv := toSRGF_ofSRGF

@[simp, grind =]
lemma equivSignedRestrictedGrowthWordBlock_apply (n k : ℕ) (ρ : StandardSignedPartition n k) :
    equivSignedRestrictedGrowthWordBlock n k ρ = toSRGF ρ := rfl

@[simp, grind =]
lemma equivSignedRestrictedGrowthWordBlock_symm_apply (n k : ℕ)
    (w : SignedRestrictedGrowthWordBlock n k) :
    (equivSignedRestrictedGrowthWordBlock n k).symm w = ofSRGF w := rfl

/-- Constructive total bijection $\Sigma_k S_B(\langle n \rangle, k) \simeq SR_n$. -/
def sigmaEquivSignedRestrictedGrowthWord (n : ℕ) :
    (Σ k : ℕ, StandardSignedPartition n k) ≃ SignedRestrictedGrowthWord n :=
  (Equiv.sigmaCongrRight (equivSignedRestrictedGrowthWordBlock n)).trans
    { toFun := fun p ↦ p.2.val
      invFun := fun w ↦ ⟨w.maxLetter, ⟨w, rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, rfl⟩⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }

@[simp, grind =]
lemma sigmaEquivSignedRestrictedGrowthWord_apply (n : ℕ)
    (p : Σ k : ℕ, StandardSignedPartition n k) :
    sigmaEquivSignedRestrictedGrowthWord n p = (toSRGF p.2).val := rfl

@[simp, grind =]
lemma sigmaEquivSignedRestrictedGrowthWord_symm_apply_fst (n : ℕ)
    (w : SignedRestrictedGrowthWord n) :
    ((sigmaEquivSignedRestrictedGrowthWord n).symm w).1 = w.maxLetter := rfl

@[simp, grind =]
lemma sigmaEquivSignedRestrictedGrowthWord_symm_apply_snd (n : ℕ)
    (w : SignedRestrictedGrowthWord n) :
    ((sigmaEquivSignedRestrictedGrowthWord n).symm w).2 = ofSRGF ⟨w, rfl⟩ := rfl

/-! ### 4. Literal-Formula Witness and Benchmark Examples -/

/-- Counterexample word `![0, -2, 2, -1, 1]` at `n = 2` demonstrating the boundary omission
when restricting condition (3) to $i \ge 1$. -/
def literalSRGFCounterexample : Fin (2 * 2 + 1) → ℤ := ![0, -2, 2, -1, 1]

/-- `![0, -2, 2, -1, 1]` satisfies the literal predicate `IsLiteralSRGF`. -/
theorem literalSRGFCounterexample_isLiteralSRGF :
    SignedRestrictedGrowthWord.IsLiteralSRGF literalSRGFCounterexample := by decide

/-- `![0, -2, 2, -1, 1]` fails the repaired predicate `IsSRGF` since `|-2| = 2 > 1`. -/
theorem literalSRGFCounterexample_not_isSRGF :
    ¬ SignedRestrictedGrowthWord.IsSRGF literalSRGFCounterexample := by decide

/-- Ordered signed partition `0 / -2 / 2 / -1 / 1` associated with `literalSRGFCounterexample`,
violating standard form because `m_2 = 2 > 1 = m_4`. -/
def literalSRGFCounterexamplePartition : OrderedSignedPartition 2 2 where
  blocks := ![{0}, {-2}, {2}, {-1}, {1}]
  nonempty := by decide
  pairwiseDisjoint i j hij := by revert i j hij; decide
  biUnion_eq := by decide
  zero_mem_zeroBlock := by decide
  neg_mem_zeroBlock := by decide
  pair_neg_eq := by decide

/-- For the partition `0 / -2 / 2 / -1 / 1`, `m_2 = 2`, `m_4 = 1`, and it is not standard. -/
theorem literalSRGFCounterexamplePartition_not_isStandard :
    literalSRGFCounterexamplePartition.minAbs 2 = 2 ∧
      literalSRGFCounterexamplePartition.minAbs 4 = 1 ∧
      ¬ literalSRGFCounterexamplePartition.IsStandard := by decide

/-- No standard signed partition maps to `literalSRGFCounterexample`. -/
theorem literalSRGFCounterexample_not_mem_range_toSRGF (k : ℕ)
    (ρ : StandardSignedPartition 2 k) :
    (toSRGF ρ).val.val ≠ literalSRGFCounterexample := by
  intro heq
  have h := (toSRGF ρ).val.isSRGF
  rw [heq] at h
  exact literalSRGFCounterexample_not_isSRGF h

/-- Benchmark standard signed partition $\pi_1 = 02\bar{2}/\bar{1}7/1\bar{7}/\bar{3}\bar{6}/36/
\bar{4}5/4\bar{5} \in S_B(\langle 7 \rangle, 3)$. -/
def examplePartition1 : StandardSignedPartition 7 3 where
  blocks := ![{0, 2, -2}, {-1, 7}, {1, -7}, {-3, -6}, {3, 6}, {-4, 5}, {4, -5}]
  nonempty := by decide
  pairwiseDisjoint i j hij := by revert i j hij; decide
  biUnion_eq := by decide
  zero_mem_zeroBlock := by decide
  neg_mem_zeroBlock := by decide
  pair_neg_eq := by decide
  isStandard := by decide

/-- Verification that `toSRGF` maps $\pi_1$ to
$0\bar{1}100\bar{2}2\bar{3}33\bar{3}\bar{2}21\bar{1}$. -/
theorem examplePartition1_toSRGF :
    (toSRGF examplePartition1).val.val =
      ![0, -1, 1, 0, 0, -2, 2, -3, 3, 3, -3, -2, 2, 1, -1] := by
  ext i; fin_cases i <;> decide

/-- Benchmark SRGF word $w_2 = 000\bar{1}100\bar{2}21\bar{1}2\bar{2}\bar{3}3\bar{4}44\bar{4} \in
SR_{9,4}$. -/
def exampleSRGF2 : SignedRestrictedGrowthWordBlock 9 4 where
  val := ⟨![0, 0, 0, -1, 1, 0, 0, -2, 2, 1, -1, 2, -2, -3, 3, -4, 4, 4, -4], by decide⟩
  maxLetter_eq := by decide

/-- Benchmark standard signed partition
$\pi_2 = 01\bar{1}3\bar{3}/\bar{2}5/2\bar{5}/\bar{4}6/4\bar{6}/\bar{7}/7/\bar{8}9/8\bar{9} \in
S_B(\langle 9 \rangle, 4)$. -/
def examplePartition2 : StandardSignedPartition 9 4 where
  blocks :=
    ![{0, 1, -1, 3, -3}, {-2, 5}, {2, -5}, {-4, 6}, {4, -6}, {-7}, {7}, {-8, 9}, {8, -9}]
  nonempty := by decide
  pairwiseDisjoint i j hij := by revert i j hij; decide
  biUnion_eq := by decide
  zero_mem_zeroBlock := by decide
  neg_mem_zeroBlock := by decide
  pair_neg_eq := by decide
  isStandard := by decide

/-- Verification that `ofSRGF` maps $w_2$ to $\pi_2$. -/
theorem exampleSRGF2_ofSRGF :
    ofSRGF exampleSRGF2 = examplePartition2 := by
  refine StandardSignedPartition.ext (funext fun b ↦ ?_)
  fin_cases b <;> decide

/-- Verification that `toSRGF` maps $\pi_2$ to $w_2$. -/
theorem examplePartition2_toSRGF :
    toSRGF examplePartition2 = exampleSRGF2 :=
  (equivSignedRestrictedGrowthWordBlock 9 4).eq_symm_apply.mp exampleSRGF2_ofSRGF.symm

end Papers.arxiv_2404_14439
