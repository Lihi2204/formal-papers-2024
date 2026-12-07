module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Vasin, "Characterization of weakly
   porous sets via dyadic coverings", arXiv:2407.03675v2, https://arxiv.org/abs/2407.03675.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03675.DyadicCube
public import Papers.arxiv_2407_03675.ErrataCounterexamples
public import PaperLib.Topology.MetricSpace.UniformPorosity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.GDelta.Basic

import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Smith--Volterra--Cantor Counterexample for Source Discrepancies

Formal `sorry`-free counterexample in `EuclideanSpace ℝ (Fin 1)`, proved under standard Lean
axioms, witnessing the third erratum in `README.md#formalization-notes` for
`main.tex` (`arXiv:2407.03675v2`):

- **Omitted null-closure assumption in converses**: `svcSet` (Smith--Volterra--Cantor fat Cantor
  set) is nonempty, closed, nowhere dense, and has measure `1 / 2`; it fails uniform porosity
  and dyadic weak porosity yet satisfies both Dyn'kin and weak-porosity dyadic inequalities.

## Source correspondence

- `main.tex` (`arXiv:2407.03675v2`, Theorem 6 / `t_main` and
  Theorem 7 / `cor3`); see `README.md#formalization-notes`.

## Formalization notes

Formal counterexample for item 3 of `README.md#formalization-notes`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace Papers.arxiv_2407_03675

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

section CounterexampleSmithVolterraCantor

/-- Stage-`n` closed interval length `(2^n + 1) / 2^(2n + 1)`. -/
noncomputable def svcLen (n : ℕ) : ℝ := ((2 : ℝ) ^ n + 1) / (2 : ℝ) ^ (2 * n + 1)
/-- Open middle interval length `1 / 4^(n + 1)` removed from each stage-`n` interval. -/
noncomputable def svcGap (n : ℕ) : ℝ := 1 / (4 : ℝ) ^ (n + 1)
/-- Left endpoint of the `k`-th stage-`n` closed interval (`k < 2^n`). -/
noncomputable def svcLeft : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, k => let p := svcLeft n (k / 2); if k % 2 = 0 then p else p + svcLen (n + 1) + svcGap n
/-- The `k`-th stage-`n` closed interval `[svcLeft n k, svcLeft n k + svcLen n]`. -/
noncomputable def svcSeg (n k : ℕ) : Set ℝ := Icc (svcLeft n k) (svcLeft n k + svcLen n)
/-- The `k`-th stage-`n` removed open middle gap. -/
noncomputable def svcGapIoo (n k : ℕ) : Set ℝ :=
  Ioo (svcLeft n k + svcLen (n + 1)) (svcLeft n k + svcLen (n + 1) + svcGap n)
/-- Union of the `2^n` closed intervals at stage `n`. -/
noncomputable def svcStage (n : ℕ) : Set ℝ := ⋃ k : Fin (2 ^ n), svcSeg n k.1
/-- 1D Smith--Volterra--Cantor set `⋂ n, svcStage n` inside `[0, 1]`. -/
noncomputable def svc1D : Set ℝ := ⋂ n : ℕ, svcStage n
/-- Smith--Volterra--Cantor fat Cantor set embedded in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def svcSet : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ svc1D}

lemma svcLen_pos (n : ℕ) : 0 < svcLen n := by unfold svcLen; positivity
lemma svcGap_pos (n : ℕ) : 0 < svcGap n := by unfold svcGap; positivity
lemma svcLen_rec (n : ℕ) : 2 * svcLen (n + 1) + svcGap n = svcLen n := by
  unfold svcLen svcGap
  rw [show (4 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ (2 * n + 1) by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
        show 2 * (n + 1) = (2 * n + 1) + 1 by ring, pow_succ'],
    show (2 : ℝ) ^ (2 * (n + 1) + 1) = 4 * (2 : ℝ) ^ (2 * n + 1) by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, pow_add]; norm_num; ring,
    pow_succ]; field_simp; ring
private lemma svcLen_gt_inv_two_pow (n : ℕ) : 1 / (2 : ℝ) ^ (n + 1) < svcLen n := by
  unfold svcLen
  rw [show (2 : ℝ) ^ (2 * n + 1) = (2 : ℝ) ^ n * (2 : ℝ) ^ (n + 1) by
      rw [← pow_add, show n + (n + 1) = 2 * n + 1 by ring],
    div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos (zero_lt_two : (0 : ℝ) < 2) n, pow_pos (zero_lt_two : (0 : ℝ) < 2) (n + 1)]
lemma tendsto_svcLen_zero : Tendsto svcLen atTop (𝓝 0) := by
  refine squeeze_zero (fun n ↦ (svcLen_pos n).le) (fun n ↦ ?_) (by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul 2)
  unfold svcLen
  have h2 : (2 : ℝ) ^ n + 1 ≤ 2 * (2 : ℝ) ^ n := by
    linarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := n)]
  rw [show (2 : ℝ) ^ (2 * n + 1) = 2 * (2 : ℝ) ^ n * (2 : ℝ) ^ n by
    rw [show 2 * n + 1 = 1 + n + n by ring, pow_add, pow_add, pow_one]]
  exact (div_le_div_of_nonneg_right h2 (by positivity)).trans ((by
    rw [one_div, inv_pow]; field_simp :
    (2 * (2 : ℝ) ^ n) / (2 * (2 : ℝ) ^ n * (2 : ℝ) ^ n) = (1 / 2 : ℝ) ^ n).le.trans
    (le_mul_of_one_le_left (pow_nonneg (by norm_num) n) (by norm_num)))
private lemma svcLeft_even (n j : ℕ) : svcLeft (n + 1) (2 * j) = svcLeft n j := by simp [svcLeft]
private lemma svcLeft_odd (n j : ℕ) :
    svcLeft (n + 1) (2 * j + 1) = svcLeft n j + svcLen (n + 1) + svcGap n := by
  simp [svcLeft, Nat.mul_add_div zero_lt_two]
private lemma svcLeft_zero (n : ℕ) : svcLeft n 0 = 0 := by
  induction n with | zero => rfl | succ n ih => simp [svcLeft, ih]
private lemma svcLeft_last (n : ℕ) : svcLeft n (2 ^ n - 1) + svcLen n = 1 := by
  induction n with
  | zero => simp [svcLeft, svcLen]
  | succ n ih =>
    have h2n : 0 < 2 ^ n := pow_pos zero_lt_two n
    rw [show 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 by rw [pow_succ']; omega, svcLeft_odd]
    linarith [svcLen_rec n, ih]
private lemma svcLeft_add_svcLen_lt_succ {n k : ℕ} (hk : k + 1 < 2 ^ n) :
    svcLeft n k + svcLen n < svcLeft n (k + 1) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · rw [svcLeft_even, svcLeft_odd]; linarith [svcLen_rec n, svcGap_pos n]
    · have hj : j + 1 < 2 ^ n := by rw [pow_succ'] at hk; omega
      rw [svcLeft_odd, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, svcLeft_even]
      linarith [svcLen_rec n, ih hj]
private lemma svcLeft_add_svcLen_lt_of_lt {n k₁ k₂ : ℕ} (h12 : k₁ < k₂) (hk₂ : k₂ < 2 ^ n) :
    svcLeft n k₁ + svcLen n < svcLeft n k₂ := by
  induction k₂ with
  | zero => omega
  | succ k₂ ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp h12) with rfl | hlt
    · exact svcLeft_add_svcLen_lt_succ hk₂
    · exact (ih hlt (Nat.lt_of_succ_lt hk₂)).trans
        ((lt_add_of_pos_right _ (svcLen_pos n)).trans (svcLeft_add_svcLen_lt_succ hk₂))
private lemma svcSeg_pairwiseDisjoint (n : ℕ) :
    Set.PairwiseDisjoint (univ : Set (Fin (2 ^ n))) (fun k : Fin (2 ^ n) ↦ svcSeg n k.1) := by
  rw [Set.PairwiseDisjoint, Set.Pairwise]; intro k₁ _ k₂ _ hne; change Disjoint _ _
  rw [Set.disjoint_left]; intro _ ht₁ ht₂
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact (svcLeft_add_svcLen_lt_of_lt hlt k₂.isLt).not_ge (ht₂.1.trans ht₁.2)
  · exact (svcLeft_add_svcLen_lt_of_lt hgt k₁.isLt).not_ge (ht₁.1.trans ht₂.2)
private lemma svcLeft_nonneg {n k : ℕ} (hk : k < 2 ^ n) : 0 ≤ svcLeft n k := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · rw [svcLeft_zero]
  · have := svcLeft_add_svcLen_lt_of_lt hpos hk; rw [svcLeft_zero] at this; linarith [svcLen_pos n]
private lemma svcLeft_add_svcLen_le_one {n k : ℕ} (hk : k < 2 ^ n) : svcLeft n k + svcLen n ≤ 1 :=
    by
  by_cases hlast : k = 2 ^ n - 1; · rw [hlast, svcLeft_last]
  have : 0 < 2 ^ n := pow_pos zero_lt_two n
  have := svcLeft_add_svcLen_lt_of_lt (by omega : k < 2 ^ n - 1) (by omega : 2 ^ n - 1 < 2 ^ n)
  rw [← svcLeft_last n]; linarith [svcLen_pos n]
private lemma svcSeg_succ_subset (n k : ℕ) : svcSeg (n + 1) k ⊆ svcSeg n (k / 2) := by
  intro t ht; rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · simp only [Nat.mul_div_right _ zero_lt_two]; rw [svcSeg, svcLeft_even] at ht
    exact ⟨ht.1, ht.2.trans (by linarith [svcLen_rec n, svcGap_pos n, svcLen_pos (n + 1)])⟩
  · rw [show (2 * j + 1) / 2 = j by omega]; rw [svcSeg, svcLeft_odd] at ht
    exact ⟨by linarith [ht.1, svcLen_pos (n + 1), svcGap_pos n],
      ht.2.trans (by linarith [svcLen_rec n])⟩
private lemma svcStage_antitone : Antitone svcStage := antitone_nat_of_succ_le fun n _ ht ↦
  let ⟨⟨k, hk⟩, htk⟩ := mem_iUnion.mp ht
  mem_iUnion.mpr ⟨⟨k / 2, by rw [pow_succ'] at hk; omega⟩, svcSeg_succ_subset n k htk⟩
private lemma svcSeg_succ_pair (n k : ℕ) :
    svcSeg (n + 1) (2 * k) ∪ svcSeg (n + 1) (2 * k + 1) = svcSeg n k \ svcGapIoo n k := by
  ext t; simp only [mem_union, Set.mem_sdiff, svcSeg, svcGapIoo, svcLeft_even, svcLeft_odd,
    mem_Icc, mem_Ioo]
  rw [show svcLeft n k + svcLen (n + 1) + svcGap n + svcLen (n + 1) = svcLeft n k + svcLen n by
    linarith [svcLen_rec n]]
  have := svcGap_pos n; have := svcLen_pos (n + 1); have := svcLen_rec n
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨⟨h1, by linarith⟩, fun ⟨hlt, _⟩ ↦ hlt.not_ge h2⟩
    · exact ⟨⟨by linarith, h2⟩, fun ⟨_, hlt⟩ ↦ hlt.not_ge h1⟩
  · rintro ⟨⟨h1, h2⟩, hnot⟩
    by_cases hle : t ≤ svcLeft n k + svcLen (n + 1); · exact .inl ⟨h1, hle⟩
    by_cases hge : svcLeft n k + svcLen (n + 1) + svcGap n ≤ t; · exact .inr ⟨hge, h2⟩
    exact (hnot ⟨lt_of_not_ge hle, lt_of_not_ge hge⟩).elim
private lemma svcLeft_pow_mul (n k m : ℕ) : svcLeft (n + m) (2 ^ m * k) = svcLeft n k := by
  induction m with | zero => simp | succ m ih =>
    rw [show 2 ^ (m + 1) * k = 2 * (2 ^ m * k) by rw [pow_succ']; ring, ← add_assoc, svcLeft_even,
      ih]
private lemma svcRight_pow_mul (n k m : ℕ) :
    svcLeft (n + m) (2 ^ m * (k + 1) - 1) + svcLen (n + m) = svcLeft n k + svcLen n := by
  induction m with | zero => simp | succ m ih =>
    have hpos : 1 ≤ 2 ^ m * (k + 1) := Nat.mul_pos (pow_pos zero_lt_two m) (Nat.succ_pos k)
    rw [show 2 ^ (m + 1) * (k + 1) = 2 * (2 ^ m * (k + 1)) by rw [pow_succ']; ring,
      show 2 * (2 ^ m * (k + 1)) - 1 = 2 * (2 ^ m * (k + 1) - 1) + 1 by omega,
      ← add_assoc, svcLeft_odd]
    linarith [svcLen_rec (n + m), ih]
private lemma svcLeft_mem_svc1D {n k : ℕ} (hk : k < 2 ^ n) : svcLeft n k ∈ svc1D := by
  rw [svc1D, mem_iInter]; intro m; by_cases hmn : m ≤ n
  · exact svcStage_antitone hmn (mem_iUnion.mpr ⟨⟨k, hk⟩,
    left_mem_Icc.mpr (by linarith [svcLen_pos n])⟩)
  · push Not at hmn; rw [(Nat.add_sub_of_le hmn.le).symm]
    refine mem_iUnion.mpr ⟨⟨2 ^ (m - n) * k, by
      rw [pow_add, mul_comm (2 ^ n) _]
      exact Nat.mul_lt_mul_of_pos_left hk (pow_pos zero_lt_two _)⟩, ?_⟩
    rw [svcSeg, svcLeft_pow_mul]; exact left_mem_Icc.mpr (by linarith [svcLen_pos (n + (m - n))])
private lemma svcRight_mem_svc1D {n k : ℕ} (hk : k < 2 ^ n) : svcLeft n k + svcLen n ∈ svc1D := by
  rw [svc1D, mem_iInter]; intro m; by_cases hmn : m ≤ n
  · exact svcStage_antitone hmn (mem_iUnion.mpr ⟨⟨k, hk⟩,
    right_mem_Icc.mpr (by linarith [svcLen_pos n])⟩)
  · push Not at hmn; rw [(Nat.add_sub_of_le hmn.le).symm]
    have hpos : 1 ≤ 2 ^ (m - n) * (k + 1) := Nat.mul_pos (pow_pos zero_lt_two _) (Nat.succ_pos k)
    have hle : 2 ^ (m - n) * (k + 1) ≤ 2 ^ (n + (m - n)) := by
      rw [pow_add, mul_comm (2 ^ n) _]; exact Nat.mul_le_mul_left _ hk
    refine mem_iUnion.mpr ⟨⟨2 ^ (m - n) * (k + 1) - 1, by omega⟩, ?_⟩
    rw [svcSeg, ← svcRight_pow_mul n k (m - n)]
    exact right_mem_Icc.mpr (by linarith [svcLen_pos (n + (m - n))])
private lemma svcGapIoo_endpoints_mem_svc1D {n k : ℕ} (hk : k < 2 ^ n) :
    svcLeft n k + svcLen (n + 1) ∈ svc1D ∧ svcLeft n k + svcLen (n + 1) + svcGap n ∈ svc1D :=
  ⟨(svcLeft_even n k).symm ▸ svcRight_mem_svc1D (by rw [pow_succ']; omega),
    (svcLeft_odd n k).symm ▸ svcLeft_mem_svc1D (by rw [pow_succ']; omega)⟩
private lemma svcGapIoo_disjoint_svcStage_succ {n k : ℕ} (hk : k < 2 ^ n) :
    Disjoint (svcGapIoo n k) (svcStage (n + 1)) := by
  rw [Set.disjoint_left]; intro _ htG htS; obtain ⟨⟨m, hm⟩, htm⟩ := mem_iUnion.mp htS
  have hsub : svcGapIoo n k ⊆ svcSeg n k := fun y hy ↦
    ⟨by linarith [hy.1, svcLen_pos (n + 1)], by linarith [hy.2, svcLen_rec n, svcLen_pos (n + 1)]⟩
  have heq : m / 2 = k := by
    by_contra hne; exact Set.disjoint_left.mp (svcSeg_pairwiseDisjoint n
      (mem_univ ⟨m / 2, by rw [pow_succ'] at hm; omega⟩) (mem_univ ⟨k, hk⟩)
      (fun h ↦ hne (congrArg Fin.val h))) (svcSeg_succ_subset n m htm) (hsub htG)
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · have hj : j = k := by simpa using heq
    subst hj; exact ((svcSeg_succ_pair n j).subset (Or.inl htm)).2 htG
  · have hj : j = k := by simpa [show (2 * j + 1) / 2 = j by omega] using heq
    subst hj; exact ((svcSeg_succ_pair n j).subset (Or.inr htm)).2 htG
private lemma svcGapIoo_disjoint_svc1D {n k : ℕ} (hk : k < 2 ^ n) :
    Disjoint (svcGapIoo n k) svc1D :=
  (svcGapIoo_disjoint_svcStage_succ hk).mono_right (iInter_subset svcStage (n + 1))
private lemma svcStage_zero_eq : svcStage 0 = Icc 0 1 := by
  ext t; simp only [svcStage, mem_iUnion, svcSeg]
  have h0 := svcLeft_zero 0; have h1 : svcLen 0 = 1 := by simp [svcLen]
  exact ⟨fun ⟨⟨k, hk⟩, htk⟩ ↦ by
      have hk0 : k = 0 := by omega
      subst hk0; rwa [h0, h1, zero_add] at htk,
    fun ht ↦ ⟨⟨0, zero_lt_one⟩, by rwa [h0, h1, zero_add]⟩⟩
private lemma mem_svc1D_compl_iff {t : ℝ} :
    t ∉ svc1D ↔ t < 0 ∨ 1 < t ∨ ∃ (n : ℕ) (k : ℕ), k < 2 ^ n ∧ t ∈ svcGapIoo n k := by
  constructor
  · intro hnot
    by_cases hlt0 : t < 0; · exact .inl hlt0
    by_cases hgt1 : 1 < t; · exact .inr (.inl hgt1)
    push Not at hlt0 hgt1
    have h0 : t ∈ svcStage 0 := svcStage_zero_eq ▸ ⟨hlt0, hgt1⟩
    have hex : ∃ n : ℕ, t ∉ svcStage n := by
      by_contra hall; push Not at hall; exact hnot (mem_iInter.mpr hall)
    classical
    let n := Nat.find hex; have hspec : t ∉ svcStage n := Nat.find_spec hex
    have hn_pos : 0 < n := by by_contra hn0; exact hspec ((by omega : n = 0) ▸ h0)
    have hn_sub : n - 1 + 1 = n := Nat.sub_add_cancel hn_pos
    have hprev : t ∈ svcStage (n - 1) := by
      by_contra hnp; exact Nat.find_min hex (Nat.sub_lt hn_pos zero_lt_one) hnp
    obtain ⟨⟨k, hk⟩, htk⟩ := mem_iUnion.mp hprev
    refine .inr (.inr ⟨n - 1, k, hk, ?_⟩); by_contra hnotG
    have hpair : t ∈ svcSeg n (2 * k) ∪ svcSeg n (2 * k + 1) := by
      have : t ∈ svcSeg (n - 1 + 1) (2 * k) ∪ svcSeg (n - 1 + 1) (2 * k + 1) := by
        rw [svcSeg_succ_pair]; exact ⟨htk, hnotG⟩
      rwa [hn_sub] at this
    rcases hpair with h2k | h2k1
    · exact hspec (mem_iUnion.mpr ⟨⟨2 * k, by rw [← hn_sub, pow_succ']; omega⟩, h2k⟩)
    · exact hspec (mem_iUnion.mpr ⟨⟨2 * k + 1, by rw [← hn_sub, pow_succ']; omega⟩, h2k1⟩)
  · rintro (hlt0 | hgt1 | ⟨n, k, hk, htG⟩) hmem
    · linarith [(svcStage_zero_eq ▸ mem_iInter.mp hmem 0).1]
    · linarith [(svcStage_zero_eq ▸ mem_iInter.mp hmem 0).2]
    · exact Set.disjoint_left.mp (svcGapIoo_disjoint_svc1D hk) htG hmem
lemma isClosed_svc1D : IsClosed svc1D :=
  isClosed_iInter fun _ ↦ isClosed_iUnion_of_finite fun _ ↦ isClosed_Icc
/-- The Smith--Volterra--Cantor set `svcSet` is closed in `EuclideanSpace ℝ (Fin 1)`. -/
theorem isClosed_svcSet : IsClosed svcSet := isClosed_preimage_coord0 isClosed_svc1D
lemma interior_svc1D_eq_empty : interior svc1D = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro t ht
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior t ht
  have hsub : Ioo (t - r) (t + r) ⊆ svc1D := fun y hy ↦ interior_subset <| hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [hy.1, hy.2]
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp tendsto_svcLen_zero) (r / 2) (half_pos hr)
  have hlen_lt : svcLen n < r := by
    have := hn n le_rfl; rw [Real.dist_eq, sub_zero, abs_of_pos (svcLen_pos n)] at this; linarith
  obtain ⟨⟨k, hk⟩, htk⟩ := mem_iUnion.mp ((iInter_subset svcStage n) (interior_subset ht))
  dsimp only at htk; let y := svcLeft n k + svcLen (n + 1) + svcGap n / 2
  have hyG : y ∈ svcGapIoo n k := ⟨by dsimp [y]; linarith [svcGap_pos n],
    by dsimp [y]; linarith [svcGap_pos n]⟩
  have hy_in : y ∈ Ioo (t - r) (t + r) := by
    have := svcLen_rec n; have := svcLen_pos (n + 1); have := svcGap_pos n
    exact ⟨by dsimp [y]; linarith [htk.2], by dsimp [y]; linarith [htk.1]⟩
  exact Set.disjoint_left.mp (svcGapIoo_disjoint_svc1D hk) hyG (hsub hy_in)

/-- The Smith--Volterra--Cantor set `svcSet` has empty interior (`interior svcSet = ∅`). -/
theorem interior_svcSet_eq_empty : interior svcSet = ∅ :=
  interior_preimage_coord0_empty interior_svc1D_eq_empty

/-- The Smith--Volterra--Cantor set `svcSet` is nowhere dense (`IsNowhereDense svcSet`). -/
theorem isNowhereDense_svcSet : IsNowhereDense svcSet :=
  isClosed_svcSet.isNowhereDense_iff.mpr interior_svcSet_eq_empty
private lemma volume_svcStage (n : ℕ) :
    volume (svcStage n) = ENNReal.ofReal (1 / 2 + 1 / (2 : ℝ) ^ (n + 1)) := by
  have hdisj : Pairwise (Function.onFun Disjoint fun k : Fin (2 ^ n) ↦ svcSeg n k.1) :=
    fun i j hij ↦ svcSeg_pairwiseDisjoint n (mem_univ i) (mem_univ j) hij
  rw [svcStage, measure_iUnion hdisj fun _ ↦ measurableSet_Icc]
  simp_rw [svcSeg, Real.volume_Icc, add_sub_cancel_left]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1; unfold svcLen; push_cast
  rw [show (2 : ℝ) ^ (2 * n + 1) = (2 : ℝ) ^ n * (2 : ℝ) ^ (n + 1) by
    rw [← pow_add, show n + (n + 1) = 2 * n + 1 by ring]]
  field_simp; ring

/-- The 1D Smith--Volterra--Cantor set has Lebesgue measure `1 / 2`. -/
theorem volume_svc1D_eq : volume svc1D = ENNReal.ofReal (1 / 2) := by
  have htend_meas : Tendsto (fun n ↦ volume (svcStage n)) atTop (𝓝 (volume svc1D)) :=
    tendsto_measure_iInter_atTop
      (fun _ ↦ (MeasurableSet.iUnion fun _ ↦ measurableSet_Icc).nullMeasurableSet)
      (fun _ _ h ↦ svcStage_antitone h) ⟨0, by rw [volume_svcStage]; exact ENNReal.ofReal_ne_top⟩
  have htend_val : Tendsto (fun n ↦ ENNReal.ofReal (1 / 2 + 1 / (2 : ℝ) ^ (n + 1)))
      atTop (𝓝 (ENNReal.ofReal (1 / 2))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp <| by
      simpa [one_div, inv_pow] using tendsto_const_nhds.add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by positivity)
          (by norm_num)).comp (tendsto_add_atTop_nat 1))
  simp_rw [volume_svcStage] at htend_meas; exact tendsto_nhds_unique htend_meas htend_val

/-- The Smith--Volterra--Cantor set `svcSet` has Lebesgue measure `1 / 2` in `ℝ≥0∞`. -/
theorem volume_svcSet_eq : volume svcSet = ENNReal.ofReal (1 / 2) := by
  rw [svcSet, volume_preimage_coord0 isClosed_svc1D.measurableSet, volume_svc1D_eq]
lemma volume_closure_svcSet_pos : 0 < volume (closure svcSet) := by
  rw [isClosed_svcSet.closure_eq, volume_svcSet_eq, ENNReal.ofReal_pos]; norm_num
lemma svcSet_nonempty : svcSet.Nonempty := ⟨0, by
  rw [svcSet, mem_ofPred_eq, PiLp.zero_apply, ← svcLeft_zero 0]
  exact svcLeft_mem_svc1D zero_lt_one⟩
private lemma volume_closedBall_pt (x : E1) (r : ℝ) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (2 * r) := by
  have heq : Metric.closedBall x r = {y : E1 | y 0 ∈ Icc (x 0 - r) (x 0 + r)} := by
    ext y; simp only [Metric.mem_closedBall, dist_eq_abs_coord0, mem_ofPred_eq, mem_Icc,
      abs_sub_le_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [heq, volume_preimage_coord0 measurableSet_Icc, Real.volume_Icc]; congr 1; ring
private lemma volume_ball_pt (x : E1) (r : ℝ) :
    volume (Metric.ball x r) = ENNReal.ofReal (2 * r) := by
  have heq : Metric.ball x r = {y : E1 | y 0 ∈ Ioo (x 0 - r) (x 0 + r)} := by
    ext y; simp only [Metric.mem_ball, dist_eq_abs_coord0, mem_ofPred_eq, mem_Ioo, abs_sub_lt_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [heq, volume_preimage_coord0 measurableSet_Ioo, Real.volume_Ioo]; congr 1; ring
private lemma exists_ball_density_svcSet {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ ∈ svcSet, ∃ r > 0,
      volume (Metric.closedBall x₀ r \ svcSet) < ENNReal.ofReal (ε * (2 * r)) := by
  have hae := (Besicovitch.ae_tendsto_measure_inter_div volume svcSet).and
    (ae_restrict_mem isClosed_svcSet.measurableSet)
  have hex : ∃ x₀, Tendsto (fun r ↦ volume (svcSet ∩ Metric.closedBall x₀ r) /
      volume (Metric.closedBall x₀ r)) (𝓝[>] 0) (𝓝 1) ∧ x₀ ∈ svcSet := by
    by_contra hnone
    have huniv : {x | ¬ (Tendsto (fun r ↦ volume (svcSet ∩ Metric.closedBall x r) /
        volume (Metric.closedBall x r)) (𝓝[>] 0) (𝓝 1) ∧ x ∈ svcSet)} = univ := by
      ext x; simp only [mem_ofPred_eq, mem_univ, iff_true]; exact fun h ↦ hnone ⟨x, h⟩
    have h0 : volume svcSet = 0 := by have h := ae_iff.mp hae; rw [huniv] at h; simpa using h
    rw [volume_svcSet_eq] at h0; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne' h0
  obtain ⟨x₀, htend, hx₀⟩ := hex; let ε' := min ε (1 / 2)
  have hlt1 : ENNReal.ofReal (1 - ε') < 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    linarith [lt_min hε (by norm_num : (0 : ℝ) < 1 / 2)]
  obtain ⟨r, hratio, hr : 0 < r⟩ :=
    ((htend.eventually (eventually_gt_nhds hlt1)).and self_mem_nhdsWithin).exists
  have hcb_pos : volume (Metric.closedBall x₀ r) ≠ 0 := by
    rw [volume_closedBall_pt x₀ r]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hcb_top : volume (Metric.closedBall x₀ r) ≠ ⊤ := by
    rw [volume_closedBall_pt x₀ r]; exact ENNReal.ofReal_ne_top
  have hgt_mul := (ENNReal.lt_div_iff_mul_lt (.inl hcb_pos) (.inl hcb_top)).mp hratio
  have hsplit : volume (Metric.closedBall x₀ r) =
      volume (svcSet ∩ Metric.closedBall x₀ r) + volume (Metric.closedBall x₀ r \ svcSet) := by
    have := measure_inter_add_sdiff (μ := volume) (Metric.closedBall x₀ r)
      isClosed_svcSet.measurableSet
    rw [Set.inter_comm] at this; exact this.symm
  have hlt_diff : volume (Metric.closedBall x₀ r \ svcSet) < ENNReal.ofReal (ε' * (2 * r)) := by
    rw [volume_closedBall_pt x₀ r,
      ← ENNReal.ofReal_mul (by linarith [min_le_right ε (1 / 2)])] at hgt_mul
    have h2 : ENNReal.ofReal (2 * r) =
        ENNReal.ofReal ((1 - ε') * (2 * r)) + ENNReal.ofReal (ε' * (2 * r)) := by
      rw [← ENNReal.ofReal_add (by nlinarith [min_le_right ε (1 / 2)]) (by positivity)]
      congr 1; ring
    rw [← volume_closedBall_pt x₀ r] at h2
    have hdiff_ne : volume (Metric.closedBall x₀ r \ svcSet) ≠ ⊤ :=
      ne_top_of_le_ne_top hcb_top (measure_mono (Set.sdiff_subset (s := Metric.closedBall x₀ r)))
    have hsum_lt : volume (Metric.closedBall x₀ r \ svcSet) + ENNReal.ofReal ((1 - ε') * (2 * r)) <
        ENNReal.ofReal (ε' * (2 * r)) + ENNReal.ofReal ((1 - ε') * (2 * r)) := by
      calc volume (Metric.closedBall x₀ r \ svcSet) + ENNReal.ofReal ((1 - ε') * (2 * r))
        _ < volume (Metric.closedBall x₀ r \ svcSet) + volume (svcSet ∩ Metric.closedBall x₀ r) :=
            ENNReal.add_lt_add_left hdiff_ne hgt_mul
        _ = volume (Metric.closedBall x₀ r) := by rw [add_comm, hsplit]
        _ = _ := by rw [h2, add_comm]
    exact (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).mp hsum_lt
  exact ⟨x₀, hx₀, r, hr, hlt_diff.trans_le
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left ε (1 / 2)) (by linarith)))⟩

/-- The Smith--Volterra--Cantor set `svcSet` is not uniformly porous. -/
theorem not_isUniformlyPorous_svcSet : ¬ Metric.IsUniformlyPorous svcSet := by
  rintro ⟨α, ⟨hα0, hα1⟩, hpor⟩
  obtain ⟨x₀, hx₀, r, hr, hsmall⟩ := exists_ball_density_svcSet (ε := α / 2) (half_pos hα0)
  obtain ⟨y, hy_ball, hdisj⟩ := hpor x₀ hx₀ (r / 2) (half_pos hr)
  have hsub : Metric.ball y (α * (r / 2)) ⊆ Metric.closedBall x₀ r \ svcSet := fun z hz ↦
    ⟨by rw [Metric.mem_closedBall]; linarith [dist_triangle z y x₀, Metric.mem_ball.mp hz,
      Metric.mem_ball.mp hy_ball, mul_le_of_le_one_left (half_pos hr).le (by linarith : α ≤ 1)],
      fun hzS ↦ Set.disjoint_left.mp hdisj hz hzS⟩
  have hvol := measure_mono (μ := volume) hsub
  rw [volume_ball_pt y (α * (r / 2)),
    show 2 * (α * (r / 2)) = (α / 2) * (2 * r) by ring] at hvol
  exact (hvol.trans_lt hsmall).false

/-- The Smith--Volterra--Cantor set `svcSet` violates dyadic weak porosity for every `c > 0`. -/
theorem not_weaklyPorous_dyadic_svcSet {c : ℝ} (hc : 0 < c) :
    ∃ R : Cube 1, ((R : Set (EuclideanSpace ℝ (Fin 1))) ∩ svcSet).Nonempty ∧
      ∀ F : Finset (Cube 1),
        (∀ Q ∈ F, Q ∈ R.dyadicDecomp ∧ Disjoint (Q : Set (EuclideanSpace ℝ (Fin 1))) svcSet) →
        (F : Set (Cube 1)).PairwiseDisjoint
          (fun Q : Cube 1 ↦ (Q : Set (EuclideanSpace ℝ (Fin 1)))) →
        ∑ Q ∈ F, Q.vol < c * R.vol := by
  obtain ⟨x₀, hx₀, r, hr, hsmall⟩ := exists_ball_density_svcSet hc
  let R : Cube 1 := ⟨fun _ ↦ x₀ 0 - r, 2 * r, by positivity⟩
  have hR_sub : (R : Set E1) ⊆ Metric.closedBall x₀ r := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_eq_abs_coord0, abs_sub_le_iff]
    have hy0 := Cube.mem_coe_iff.mp hy 0; exact ⟨by linarith [hy0.2], by linarith [hy0.1]⟩
  have hx₀R : x₀ ∈ (R : Set E1) := fun i ↦ by
    fin_cases i; exact ⟨by simp [R]; linarith, by simp [R]; linarith⟩
  refine ⟨R, ⟨x₀, hx₀R, hx₀⟩, fun F hF_free hF_disj ↦ ?_⟩
  have hunion : (⋃ Q ∈ F, (Q : Set E1)) ⊆ Metric.closedBall x₀ r \ svcSet :=
    iUnion₂_subset fun Q hQ y hyQ ↦
      ⟨hR_sub (Cube.subset_of_mem_dyadicDecomp (hF_free Q hQ).1 hyQ),
        fun hyS ↦ Set.disjoint_left.mp (hF_free Q hQ).2 hyQ hyS⟩
  have hmeas := (measure_mono hunion).trans_lt hsmall
  rw [measure_biUnion_finset hF_disj fun Q _ ↦ Q.measurableSet] at hmeas
  simp_rw [Cube.volume_eq] at hmeas
  rw [← ENNReal.ofReal_sum_of_nonneg fun Q _ ↦ Q.vol_pos.le] at hmeas
  exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hc R.vol_pos)).mp (by simpa [R] using hmeas)

/-- Every cube `R : Cube 1` admits a largest `svcSet`-free dyadic subcube `M(R)`. -/
theorem isLargestFreeCube_svcSet (R : Cube 1) : ∃ M : Cube 1, R.IsLargestFreeCube svcSet M := by
  by_cases hRE : ((R : Set E1) ∩ svcSet).Nonempty
  · have hdiff : ((R : Set E1) \ closure svcSet).Nonempty := by
      rw [isClosed_svcSet.closure_eq]
      by_contra hnot; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hnot
      have hmem : R.center ∈ interior svcSet := mem_interior.mpr
        ⟨Metric.ball R.center (R.side / 2), R.ball_center_subset.trans hnot, Metric.isOpen_ball,
          Metric.mem_ball_self (half_pos R.side_pos)⟩
      rw [interior_svcSet_eq_empty] at hmem; exact hmem
    obtain ⟨x, hxR, hxcl⟩ := hdiff
    obtain ⟨Q', hQ'F, _⟩ :=
      mem_iUnion₂.mp (R.sdiff_closure_subset_iUnion_maximalFree hRE ⟨hxR, hxcl⟩)
    let S : Set ℕ := {j : ℕ | ∃ Q ∈ R.dyadicLevel j, Disjoint (Q : Set E1) svcSet}
    have hS_ne : S.Nonempty := ⟨R.dyadicLevelOf Q', Q', R.mem_dyadicLevel_dyadicLevelOf hQ'F.1,
      hQ'F.2.2.1⟩
    classical
    let j₀ := Nat.find hS_ne; obtain ⟨M, hML, hMdisj⟩ := Nat.find_spec hS_ne
    have hMD : M ∈ R.dyadicDecomp := Cube.mem_dyadicDecomp_iff.mpr ⟨j₀, hML⟩
    refine ⟨M, hMD, hMdisj, fun Q hQD hQdisj ↦ ?_⟩
    have hj₀_le := Nat.find_min' hS_ne ⟨Q, R.mem_dyadicLevel_dyadicLevelOf hQD, hQdisj⟩
    have hj₀_eq : R.dyadicLevelOf M = j₀ := by
      rcases hML with ⟨k, rfl⟩; exact R.dyadicLevelOf_subcube j₀ k
    rw [Cube.side_eq_of_mem_dyadicDecomp hQD, Cube.side_eq_of_mem_dyadicDecomp hMD, hj₀_eq]
    exact div_le_div_of_nonneg_left R.side_pos.le (pow_pos zero_lt_two _)
      (pow_le_pow_right₀ one_le_two hj₀_le)
  · rw [Set.not_nonempty_iff_eq_empty] at hRE
    refine ⟨R, R.self_mem_dyadicDecomp, Set.disjoint_iff_inter_eq_empty.mpr hRE, fun Q hQD _ ↦ ?_⟩
    rw [Cube.side_eq_of_mem_dyadicDecomp hQD]
    exact div_le_self R.side_pos.le (one_le_pow₀ one_le_two)

/-! #### Dyn'kin and Weak-Porosity Entropy Bounds on `svcSet` -/

private inductive GapTag | leftRay | rightRay | mid (n k : ℕ) deriving DecidableEq
private def gapValid : GapTag → Prop
  | .leftRay | .rightRay => True | .mid n k => k < 2 ^ n
private noncomputable def gapSet : GapTag → Set ℝ
  | .leftRay => Iio 0 | .rightRay => Ioi 1 | .mid n k => svcGapIoo n k
private def nOfTag : GapTag → ℕ | .mid n _ => n | _ => 0
private def kOfTag : GapTag → ℕ | .mid _ k => k | _ => 0
private noncomputable abbrev MFree (R : Cube 1) := R.maximalFree svcSet
private noncomputable abbrev lvl (R : Cube 1) (Q : Cube 1) : ℝ := (R.dyadicLevelOf Q : ℝ)
private lemma gapSet_ordConn (t : GapTag) : (gapSet t).OrdConnected := by
  cases t <;> [exact ordConnected_Iio; exact ordConnected_Ioi; exact ordConnected_Ioo]
private lemma gapSet_disj : Set.PairwiseDisjoint {t : GapTag | gapValid t} gapSet := by
  rw [Set.PairwiseDisjoint, Set.Pairwise]; intro t₁ ht₁ t₂ ht₂ hne
  change Disjoint (gapSet t₁) (gapSet t₂); rw [Set.disjoint_left]; intro x hx₁ hx₂
  have inSeg : ∀ {n k : ℕ}, x ∈ svcGapIoo n k → x ∈ svcSeg n k := fun {n k} hx ↦
    ⟨by linarith [hx.1, svcLen_pos (n + 1)], by linarith [hx.2, svcLen_rec n, svcLen_pos (n + 1)]⟩
  cases t₁ with
  | leftRay => cases t₂ with
    | leftRay => exact hne rfl
    | rightRay => exact (hx₁.trans (zero_lt_one.trans hx₂)).false
    | mid n k => exact (hx₁.trans_le ((add_nonneg (svcLeft_nonneg ht₂)
        (svcLen_pos (n + 1)).le).trans hx₂.1.le)).false
  | rightRay => cases t₂ with
    | leftRay => exact (hx₂.trans (zero_lt_one.trans hx₁)).false
    | rightRay => exact hne rfl
    | mid n k => exact (hx₁.trans_le (hx₂.2.le.trans (by
        linarith [svcLeft_add_svcLen_le_one ht₂, svcLen_rec n, svcLen_pos (n + 1)]))).false
  | mid n₁ k₁ => cases t₂ with
    | leftRay => exact (hx₂.trans_le ((add_nonneg (svcLeft_nonneg ht₁)
        (svcLen_pos (n₁ + 1)).le).trans hx₁.1.le)).false
    | rightRay => exact (hx₂.trans_le (hx₁.2.le.trans (by
        linarith [svcLeft_add_svcLen_le_one ht₁, svcLen_rec n₁, svcLen_pos (n₁ + 1)]))).false
    | mid n₂ k₂ =>
      rcases lt_trichotomy n₁ n₂ with h12 | rfl | h21
      · exact Set.disjoint_left.mp (svcGapIoo_disjoint_svcStage_succ ht₁) hx₁
          (svcStage_antitone (Nat.succ_le_of_lt h12) (mem_iUnion.mpr ⟨⟨k₂, ht₂⟩, inSeg hx₂⟩))
      · exact Set.disjoint_left.mp (svcSeg_pairwiseDisjoint n₁ (mem_univ ⟨k₁, ht₁⟩)
          (mem_univ ⟨k₂, ht₂⟩) fun h ↦ hne (congrArg (GapTag.mid n₁) (congrArg Fin.val h)))
          (inSeg (show x ∈ svcGapIoo n₁ k₁ from hx₁)) (inSeg (show x ∈ svcGapIoo n₁ k₂ from hx₂))
      · exact Set.disjoint_left.mp (svcGapIoo_disjoint_svcStage_succ ht₂) hx₂
          (svcStage_antitone (Nat.succ_le_of_lt h21) (mem_iUnion.mpr ⟨⟨k₁, ht₁⟩, inSeg hx₁⟩))
private lemma cube_in_gap {R Q' : Cube 1} (hQ' : Q' ∈ MFree R) {t : GapTag} (ht : gapValid t)
    (hc : Q'.center 0 ∈ gapSet t) : Ico (Q'.origin 0) (Q'.origin 0 + Q'.side) ⊆ gapSet t := by
  have hc_mem := Cube.mem_coe_iff.mp Q'.center_mem 0; have hdisj := hQ'.2.2.1
  cases t with
  | leftRay =>
    have hle : Q'.origin 0 + Q'.side ≤ 0 := by
      by_contra hgt; push Not at hgt
      exact Set.disjoint_left.mp hdisj (by
        rw [cube1_coe_eq, mem_ofPred_eq, pt1_apply]; exact ⟨hc_mem.1.trans hc.le, hgt⟩) (by
        rw [svcSet, mem_ofPred_eq, pt1_apply, ← svcLeft_zero 0]
        exact svcLeft_mem_svc1D zero_lt_one)
    exact fun _ hx ↦ hx.2.trans_le hle
  | rightRay =>
    have hgt : 1 < Q'.origin 0 := by
      by_contra hle; push Not at hle
      exact Set.disjoint_left.mp hdisj (by
        rw [cube1_coe_eq, mem_ofPred_eq, pt1_apply]; exact ⟨hle, hc.trans hc_mem.2⟩) (by
        rw [svcSet, mem_ofPred_eq, pt1_apply, ← svcLeft_last 0]
        exact svcRight_mem_svc1D zero_lt_one)
    exact fun _ hx ↦ hgt.trans_le hx.1
  | mid n k =>
    have hend := svcGapIoo_endpoints_mem_svc1D ht
    have hlo : svcLeft n k + svcLen (n + 1) < Q'.origin 0 := by
      by_contra hle; push Not at hle; exact Set.disjoint_left.mp hdisj (by
        rw [cube1_coe_eq, mem_ofPred_eq, pt1_apply]; exact ⟨hle, hc.1.trans hc_mem.2⟩) hend.1
    have hhi : Q'.origin 0 + Q'.side ≤ svcLeft n k + svcLen (n + 1) + svcGap n := by
      by_contra hlt; push Not at hlt; exact Set.disjoint_left.mp hdisj (by
        rw [cube1_coe_eq, mem_ofPred_eq, pt1_apply]; exact ⟨hc_mem.1.trans hc.2.le, hlt⟩) hend.2
    exact fun _ hx ↦ ⟨hlo.trans_le hx.1, hx.2.trans_le hhi⟩
private lemma exists_gapTag {R : Cube 1} (Q' : MFree R) :
    ∃ t : GapTag, gapValid t ∧ Ico (Q'.1.origin 0) (Q'.1.origin 0 + Q'.1.side) ⊆ gapSet t := by
  have hnot : Q'.1.center 0 ∉ svc1D := fun h ↦ Set.disjoint_left.mp Q'.2.2.2.1 Q'.1.center_mem h
  rcases mem_svc1D_compl_iff.mp hnot with hlt | hgt | ⟨n, k, hk, hmem⟩
  · exact ⟨.leftRay, trivial, cube_in_gap Q'.2 trivial hlt⟩
  · exact ⟨.rightRay, trivial, cube_in_gap Q'.2 trivial hgt⟩
  · exact ⟨.mid n k, hk, cube_in_gap Q'.2 hk hmem⟩
private noncomputable def tagOf {R : Cube 1} (Q' : MFree R) : GapTag :=
  Classical.choose (exists_gapTag Q')
private lemma tagOf_spec {R : Cube 1} (Q' : MFree R) :
    gapValid (tagOf Q') ∧ Ico (Q'.1.origin 0) (Q'.1.origin 0 + Q'.1.side) ⊆ gapSet (tagOf Q') :=
  Classical.choose_spec (exists_gapTag Q')
private lemma parent_hits {R : Cube 1} (Q' : MFree R) {t : GapTag} (ht : gapValid t)
    (hsub : Ico (Q'.1.origin 0) (Q'.1.origin 0 + Q'.1.side) ⊆ gapSet t) :
    match t with
    | .leftRay => pt1 0 ∈ (R.dyadicParent Q'.1 : Set E1)
    | .rightRay => pt1 1 ∈ (R.dyadicParent Q'.1 : Set E1)
    | .mid n k => pt1 (svcLeft n k + svcLen (n + 1)) ∈ (R.dyadicParent Q'.1 : Set E1) ∨
        pt1 (svcLeft n k + svcLen (n + 1) + svcGap n) ∈ (R.dyadicParent Q'.1 : Set E1) := by
  obtain ⟨e, heP, heS⟩ := Q'.2.2.2.2; have heP0 := Cube.mem_coe_iff.mp heP 0
  have hcP0 := Cube.mem_coe_iff.mp (R.subset_dyadicParent Q'.2.1 Q'.1.center_mem) 0
  have hcG := hsub (Cube.mem_coe_iff.mp Q'.1.center_mem 0)
  cases t with
  | leftRay => intro i; fin_cases i; exact ⟨hcP0.1.trans hcG.le,
      (svcStage_zero_eq ▸ mem_iInter.mp heS 0).1.trans_lt heP0.2⟩
  | rightRay => intro i; fin_cases i; exact ⟨heP0.1.trans
      (svcStage_zero_eq ▸ mem_iInter.mp heS 0).2, hcG.trans hcP0.2⟩
  | mid n k =>
    have he_disj : e 0 ≤ svcLeft n k + svcLen (n + 1) ∨
        svcLeft n k + svcLen (n + 1) + svcGap n ≤ e 0 := by
      by_contra h; push Not at h; exact Set.disjoint_left.mp (svcGapIoo_disjoint_svc1D ht) h heS
    rcases he_disj with hle | hge
    · exact .inl fun i ↦ by fin_cases i; exact ⟨heP0.1.trans hle, hcG.1.trans hcP0.2⟩
    · exact .inr fun i ↦ by fin_cases i; exact ⟨hcP0.1.trans hcG.2.le, hge.trans_lt heP0.2⟩
private lemma card_par_le2 {R : Cube 1} (j : ℕ) (p : E1) (s : Finset (MFree R))
    (hs : ∀ Q' ∈ s, R.dyadicLevelOf Q'.1 = j ∧ p ∈ (R.dyadicParent Q'.1 : Set E1)) :
    s.card ≤ 2 := by
  by_cases hs0 : s = ∅; · simp [hs0]
  obtain ⟨Q₀, hQ₀⟩ := Finset.nonempty_iff_ne_empty.mpr hs0; have hj_eq := (hs Q₀ hQ₀).1
  have hj_pos : 0 < j := hj_eq ▸ Nat.pos_of_ne_zero fun h0 ↦
    Q₀.2.2.1 ((R.dyadicLevelOf_eq_zero_iff Q₀.2.1).mp h0)
  have hsub_P : ∀ Q' ∈ s, (Q'.1 : Set E1) ⊆ (R.dyadicParent Q₀.1 : Set E1) := fun Q' hQ' ↦ by
    have hpar_eq : R.dyadicParent Q'.1 = R.dyadicParent Q₀.1 := by
      by_contra hne; exact Set.disjoint_left.mp (R.pairwiseDisjoint_dyadicLevel (j - 1)
        (by rw [← (hs Q' hQ').1, ← R.dyadicParent_dyadicLevelOf]
            exact R.mem_dyadicLevel_dyadicLevelOf (R.dyadicParent_mem_dyadicDecomp Q'.1))
        (by rw [← hj_eq, ← R.dyadicParent_dyadicLevelOf]
            exact R.mem_dyadicLevel_dyadicLevelOf (R.dyadicParent_mem_dyadicDecomp Q₀.1)) hne)
        (hs Q' hQ').2 (hs Q₀ hQ₀).2
    exact hpar_eq ▸ R.subset_dyadicParent Q'.2.1
  have hdisj : (s : Set (MFree R)).PairwiseDisjoint (fun Q' : MFree R ↦ (Q'.1 : Set E1)) :=
    fun a ha b hb hne ↦ R.pairwiseDisjoint_dyadicLevel j
      ((hs a ha).1 ▸ R.mem_dyadicLevel_dyadicLevelOf a.2.1)
      ((hs b hb).1 ▸ R.mem_dyadicLevel_dyadicLevelOf b.2.1) (Subtype.coe_ne_coe.mpr hne)
  have hmeas := measure_mono (μ := volume) (iUnion₂_subset hsub_P)
  rw [measure_biUnion_finset hdisj fun Q' _ ↦ Q'.1.measurableSet, (R.dyadicParent Q₀.1).volume_eq]
    at hmeas
  simp_rw [Cube.volume_eq] at hmeas
  rw [← ENNReal.ofReal_sum_of_nonneg fun Q' _ ↦ Q'.1.vol_pos.le] at hmeas
  have hreal := (ENNReal.ofReal_le_ofReal_iff (R.dyadicParent Q₀.1).vol_pos.le).mp hmeas
  rw [show ∑ Q' ∈ s, Q'.1.vol = (s.card : ℝ) * (R.side / (2 : ℝ) ^ j) by
      rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_congr rfl fun Q' hQ' ↦ by
        rw [cube1_vol_eq, Cube.side_eq_of_mem_dyadicDecomp Q'.2.1, (hs Q' hQ').1],
    show (R.dyadicParent Q₀.1).vol = 2 * (R.side / (2 : ℝ) ^ j) by
      rw [cube1_vol_eq, Cube.side_eq_of_mem_dyadicDecomp (R.dyadicParent_mem_dyadicDecomp Q₀.1),
        R.dyadicParent_dyadicLevelOf, hj_eq, show (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) by
          conv_lhs => rw [← Nat.sub_add_cancel hj_pos, pow_succ']]; ring] at hreal
  exact_mod_cast le_of_mul_le_mul_right hreal (div_pos R.side_pos (pow_pos zero_lt_two j))
private lemma card_gap_le4 {R : Cube 1} {t : GapTag} (ht : gapValid t) (j : ℕ)
    (s : Finset (MFree R)) (hs : ∀ Q' ∈ s, R.dyadicLevelOf Q'.1 = j ∧
      Ico (Q'.1.origin 0) (Q'.1.origin 0 + Q'.1.side) ⊆ gapSet t) : s.card ≤ 4 := by
  classical
  cases t with
  | leftRay => exact (card_par_le2 j (pt1 0) s fun Q' hQ' ↦
      ⟨(hs Q' hQ').1, parent_hits Q' ht (hs Q' hQ').2⟩).trans (by norm_num)
  | rightRay => exact (card_par_le2 j (pt1 1) s fun Q' hQ' ↦
      ⟨(hs Q' hQ').1, parent_hits Q' ht (hs Q' hQ').2⟩).trans (by norm_num)
  | mid n k =>
    let p₁ := pt1 (svcLeft n k + svcLen (n + 1))
    let p₂ := pt1 (svcLeft n k + svcLen (n + 1) + svcGap n)
    let s₁ := s.filter fun Q' ↦ p₁ ∈ (R.dyadicParent Q'.1 : Set E1)
    let s₂ := s.filter fun Q' ↦ p₂ ∈ (R.dyadicParent Q'.1 : Set E1)
    have hcov : s ⊆ s₁ ∪ s₂ := fun Q' hQ' ↦ Finset.mem_union.mpr <| by
      rcases parent_hits Q' ht (hs Q' hQ').2 with h1 | h2
      · exact .inl (Finset.mem_filter.mpr ⟨hQ', h1⟩)
      · exact .inr (Finset.mem_filter.mpr ⟨hQ', h2⟩)
    have h1 := card_par_le2 j p₁ s₁ fun Q' hQ' ↦
      ⟨(hs Q' (Finset.mem_filter.mp hQ').1).1, (Finset.mem_filter.mp hQ').2⟩
    have h2 := card_par_le2 j p₂ s₂ fun Q' hQ' ↦
      ⟨(hs Q' (Finset.mem_filter.mp hQ').1).1, (Finset.mem_filter.mp hQ').2⟩
    exact (Finset.card_le_card hcov).trans ((Finset.card_union_le s₁ s₂).trans (by omega))
private lemma sum_j_le {j₀ : ℕ} (hj₀ : 1 ≤ j₀) (N : ℕ) :
    ∑ m ∈ Finset.range N, ((j₀ + m : ℕ) : ℝ) / (2 : ℝ) ^ (j₀ + m) ≤
      ((j₀ : ℝ) + 1) / (2 : ℝ) ^ (j₀ - 1) := by
  let T : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2) / (2 : ℝ) ^ k
  have hcongr : ∑ m ∈ Finset.range N, ((j₀ + m : ℕ) : ℝ) / (2 : ℝ) ^ (j₀ + m) =
      ∑ m ∈ Finset.range N, (T (j₀ - 1 + m) - T (j₀ - 1 + m + 1)) :=
          Finset.sum_congr rfl fun m _ ↦ by
    rw [show j₀ + m = (j₀ - 1 + m) + 1 by omega]; dsimp [T]; push_cast; rw [pow_succ]; field_simp;
        ring
  have hsub : ∑ m ∈ Finset.range N, (T (j₀ - 1 + m) - T (j₀ - 1 + m + 1)) =
      T (j₀ - 1) - T (j₀ - 1 + N) := by
        simpa [add_assoc] using Finset.sum_range_sub' (fun m ↦ T (j₀ - 1 + m)) N
  have hT_nn : 0 ≤ T (j₀ - 1 + N) := by dsimp [T]; positivity
  have hT0 : T (j₀ - 1) = ((j₀ : ℝ) + 1) / (2 : ℝ) ^ (j₀ - 1) := by
    dsimp [T]; rw [Nat.cast_sub hj₀, Nat.cast_one]; ring_nf
  linarith [hcongr.trans hsub]
private lemma sum_gap_le {R : Cube 1} {t : GapTag} (ht : gapValid t) {j₀ : ℕ} (hj₀ : 1 ≤ j₀)
    (s : Finset (MFree R)) (hs : ∀ Q' ∈ s, j₀ ≤ R.dyadicLevelOf Q'.1 ∧
      Ico (Q'.1.origin 0) (Q'.1.origin 0 + Q'.1.side) ⊆ gapSet t) :
    ∑ Q' ∈ s, Q'.1.vol * lvl R Q'.1 ≤ 4 * R.vol * (((j₀ : ℝ) + 1) / (2 : ℝ) ^ (j₀ - 1)) := by
  classical
  let K := s.sup (fun Q' ↦ R.dyadicLevelOf Q'.1) + 1 - j₀
  have hpart : s = (Finset.range K).biUnion fun m ↦ s.filter fun Q' ↦
    R.dyadicLevelOf Q'.1 = j₀ + m := by
    ext Q'; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun hQ' ↦ ⟨R.dyadicLevelOf Q'.1 - j₀, by
        have := Finset.le_sup (f := fun q ↦ R.dyadicLevelOf q.1) hQ'; have := (hs Q' hQ').1
        dsimp [K]; omega, hQ', by have := (hs Q' hQ').1; omega⟩, fun ⟨_, _, hQ', _⟩ ↦ hQ'⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ)
      (fun m ↦ s.filter fun Q' ↦ R.dyadicLevelOf Q'.1 = j₀ + m) := fun a _ b _ hab ↦ by
    change Disjoint _ _; rw [Finset.disjoint_left]; intro Q' ha hb
    have := (Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2; omega
  rw [hpart, Finset.sum_biUnion hdisj]
  have hlev : ∀ m : ℕ, ∑ Q' ∈ s.filter (fun Q' ↦ R.dyadicLevelOf Q'.1 = j₀ + m),
        Q'.1.vol * lvl R Q'.1 ≤ 4 * R.vol * (((j₀ + m : ℕ) : ℝ) / (2 : ℝ) ^ (j₀ + m)) := fun m ↦ by
    let sm := s.filter fun Q' ↦ R.dyadicLevelOf Q'.1 = j₀ + m
    have hterm : ∀ Q' ∈ sm,
      Q'.1.vol * lvl R Q'.1 = R.vol * (((j₀ + m : ℕ) : ℝ) / (2 : ℝ) ^ (j₀ + m)) :=
      fun Q' hQ' ↦ by rw [cube1_vol_eq, cube1_vol_eq, lvl, Cube.side_eq_of_mem_dyadicDecomp Q'.2.1,
        (Finset.mem_filter.mp hQ').2]; ring
    change ∑ Q' ∈ sm, _ ≤ _; rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : (sm.card : ℝ) ≤ 4 := by
      exact_mod_cast card_gap_le4 ht (j₀ + m) sm fun Q' hQ' ↦
        ⟨(Finset.mem_filter.mp hQ').2, (hs Q' (Finset.mem_filter.mp hQ').1).2⟩
    exact (mul_le_mul_of_nonneg_right hcard (mul_nonneg R.vol_pos.le
      (div_nonneg (Nat.cast_nonneg _) (pow_pos zero_lt_two _).le))).trans_eq (by ring)
  exact (Finset.sum_le_sum fun m _ ↦ hlev m).trans ((by rw [Finset.mul_sum] :
    ∑ m ∈ Finset.range K, 4 * R.vol * (((j₀ + m : ℕ) : ℝ) / (2 : ℝ) ^ (j₀ + m)) =
      (4 * R.vol) * ∑ m ∈ Finset.range K, ((j₀ + m : ℕ) : ℝ) / (2 : ℝ) ^ (j₀ + m)).le.trans
    (mul_le_mul_of_nonneg_left (sum_j_le hj₀ K) (mul_nonneg (by norm_num) R.vol_pos.le)))
private lemma svcGap_count {R : Cube 1} (n : ℕ) (S : Finset ℕ)
    (hS : ∀ k ∈ S, k < 2 ^ n ∧ svcGapIoo n k ⊆ Ico (R.origin 0) (R.origin 0 + R.side)) :
    (S.card : ℝ) ≤ R.side * (2 : ℝ) ^ (n + 2) + 1 := by
  by_cases hSne : S.Nonempty
  · let k_max := S.max' hSne; let S' := S.erase k_max
    have hkmax := hS k_max (Finset.max'_mem S hSne)
    have hvol := measure_mono (μ := volume) (iUnion_subset fun k : S' ↦
      show svcSeg (n + 1) (2 * k.1 + 1) ⊆ Icc (R.origin 0) (R.origin 0 + R.side) from fun t ht ↦ by
        have hkS := (Finset.mem_erase.mp k.2).2
        have hL := ((hS k.1 hkS).2 (show svcLeft n k.1 + svcLen
            (n + 1) + svcGap n / 2 ∈ svcGapIoo n k.1
          from ⟨by linarith [svcGap_pos n], by linarith [svcGap_pos n]⟩)).1
        have hR := (hkmax.2 (show svcLeft n k_max + svcLen (n + 1) + svcGap n / 2 ∈
          svcGapIoo n k_max from ⟨by linarith [svcGap_pos n], by linarith [svcGap_pos n]⟩)).2
        rw [svcSeg, svcLeft_odd] at ht
        have := svcLeft_add_svcLen_lt_of_lt (lt_of_le_of_ne (Finset.le_max' S k.1 hkS)
          (Finset.mem_erase.mp k.2).1) hkmax.1; have := svcLen_rec n
        exact ⟨by linarith [ht.1, svcGap_pos n],
          by linarith [ht.2, svcLen_pos (n + 1), svcGap_pos n]⟩)
    have hdisj : Pairwise (Function.onFun Disjoint fun k : S' ↦ svcSeg (n + 1) (2 * k.1 + 1)) :=
      fun k₁ k₂ hne ↦ svcSeg_pairwiseDisjoint (n + 1)
        (mem_univ ⟨2 * k₁.1 + 1, by have :=
            (hS k₁.1 (Finset.mem_erase.mp k₁.2).2).1; rw [pow_succ']; omega⟩)
        (mem_univ ⟨2 * k₂.1 + 1, by have :=
            (hS k₂.1 (Finset.mem_erase.mp k₂.2).2).1; rw [pow_succ']; omega⟩)
        fun h ↦ hne (Subtype.ext (by have := Fin.mk.inj h; omega))
    rw [measure_iUnion hdisj fun _ ↦
      measurableSet_Icc, Real.volume_Icc, add_sub_cancel_left] at hvol
    rw [show (∑' k : S', volume (svcSeg (n + 1) (2 * k.1 + 1))) =
        ENNReal.ofReal ((S'.card : ℝ) * svcLen (n + 1)) by
      rw [tsum_fintype]; simp_rw [svcSeg, Real.volume_Icc, add_sub_cancel_left]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]] at hvol
    have hreal := (ENNReal.ofReal_le_ofReal_iff R.side_pos.le).mp hvol
    have hcard_eq : (S.card : ℝ) = (S'.card : ℝ) + 1 := by
      exact_mod_cast (Finset.card_erase_add_one (Finset.max'_mem S hSne)).symm
    have hle_div : (S'.card : ℝ) / (2 : ℝ) ^ (n + 2) ≤ (S'.card : ℝ) * svcLen (n + 1) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (svcLen_gt_inv_two_pow (n + 1)).le (Nat.cast_nonneg _)
    have := (div_le_iff₀ (pow_pos zero_lt_two (n + 2) : (0 : ℝ) < (2 : ℝ) ^ (n + 2))).mp
        (hle_div.trans hreal)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    simp only [hSne, Finset.card_empty, CharP.cast_eq_zero]
    exact add_nonneg (mul_nonneg R.side_pos.le (pow_nonneg zero_le_two _)) zero_le_one
private lemma sum_2m4_le (M : ℕ) : ∑ m ∈ Finset.range M, (2 * (m : ℝ) + 4) / (2 : ℝ) ^ m ≤ 12 := by
  let U : ℕ → ℝ := fun m ↦ (4 * (m : ℝ) + 12) / (2 : ℝ) ^ m
  have hstep : ∀ m : ℕ, (2 * (m : ℝ) + 4) / (2 : ℝ) ^ m = U m - U (m + 1) := fun m ↦ by
    dsimp [U]; push_cast; rw [pow_succ]; field_simp; ring
  have hsum : ∑ m ∈ Finset.range M, (2 * (m : ℝ) + 4) / (2 : ℝ) ^ m = U 0 - U M := by
    rw [Finset.sum_congr rfl fun m _ ↦ hstep m]; simpa using Finset.sum_range_sub' U M
  have hU_nn : 0 ≤ U M := by dsimp [U]; positivity
  have hU0 : U 0 = 12 := by dsimp [U]; norm_num
  linarith
private lemma logb_le_2self {x : ℝ} (hx : 1 ≤ x) : Real.logb 2 x ≤ 2 * x := by
  have hlog2 : 1 / 2 ≤ Real.log 2 := by linarith [Real.one_sub_inv_le_log_of_pos zero_lt_two]
  rw [Real.logb]; exact (div_le_div_of_nonneg_left (Real.log_nonneg hx) (by norm_num) hlog2).trans
    (by linarith [Real.log_le_self (by linarith : 0 ≤ x)])
private lemma svcGap_le_side {R : Cube 1} {n k : ℕ}
    (hsub : svcGapIoo n k ⊆ Ico (R.origin 0) (R.origin 0 + R.side)) : svcGap n ≤ R.side := by
  have hvol := measure_mono (μ := volume) hsub
  rw [svcGapIoo, Real.volume_Ioo, Real.volume_Ico, add_sub_cancel_left, add_sub_cancel_left] at hvol
  exact (ENNReal.ofReal_le_ofReal_iff R.side_pos.le).mp hvol
private lemma svcGap_tag_le {R : Cube 1} (s : Finset (MFree R)) {n k : ℕ} (hk : k < 2 ^ n)
    (hsub_R : svcGapIoo n k ⊆ Ico (R.origin 0) (R.origin 0 + R.side)) :
    ∑ Q' ∈ s with tagOf Q' = GapTag.mid n k, Q'.1.vol * lvl R Q'.1 ≤
      8 * svcGap n * (Real.logb 2 (R.side / svcGap n) + 2) := by
  have hex_j : ∃ j : ℕ, 1 ≤ j ∧ R.side / (2 : ℝ) ^ j ≤ svcGap n := by
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos (svcGap_pos n) R.side_pos) (by norm_num :
        (1 / 2 : ℝ) < 1)
    refine ⟨j + 1, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
    have h2 := mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / 2)
      (by norm_num) (Nat.le_succ j)).trans hj.le) R.side_pos.le
    rw [show R.side * (svcGap n / R.side) = svcGap n by field_simp [R.side_pos.ne']] at h2
    simpa [one_div, div_eq_mul_inv] using h2
  classical
  let j₀ := Nat.find hex_j; have hj₀_1 : 1 ≤ j₀ := (Nat.find_spec hex_j).1
  have hj₀_div : R.side / (2 : ℝ) ^ j₀ ≤ svcGap n := (Nat.find_spec hex_j).2
  have hsf_le := sum_gap_le (t := .mid n k) hk hj₀_1 (s.filter fun Q' ↦ tagOf Q' = GapTag.mid n k)
    fun Q' hQ' ↦ by
      have hQ'_sub : Ico (Q'.1.origin 0) (Q'.1.origin 0 + Q'.1.side) ⊆ svcGapIoo n k := by
        have hspec := (tagOf_spec Q').2; rw [(Finset.mem_filter.mp hQ').2, gapSet] at hspec
        exact hspec
      have hside_le : Q'.1.side ≤ svcGap n := by
        have hvol := measure_mono (μ := volume) hQ'_sub
        rw [Real.volume_Ico, add_sub_cancel_left, svcGapIoo, Real.volume_Ioo,
          add_sub_cancel_left] at hvol
        exact (ENNReal.ofReal_le_ofReal_iff (svcGap_pos n).le).mp hvol
      have hjQ := Nat.pos_of_ne_zero fun h0 ↦ Q'.2.2.1 ((R.dyadicLevelOf_eq_zero_iff Q'.2.1).mp h0)
      rw [Cube.side_eq_of_mem_dyadicDecomp Q'.2.1] at hside_le
      exact ⟨Nat.find_min' hex_j ⟨hjQ, hside_le⟩, hQ'_sub⟩
  have hpow_le : R.side / (2 : ℝ) ^ (j₀ - 1) ≤ 2 * svcGap n := by
    rw [show (2 : ℝ) ^ j₀ = 2 * (2 : ℝ) ^ (j₀ - 1) by
      conv_lhs => rw [← Nat.sub_add_cancel hj₀_1, pow_succ']] at hj₀_div
    linarith [show R.side / (2 * (2 : ℝ) ^ (j₀ - 1)) = (R.side / (2 : ℝ) ^ (j₀ - 1)) / 2 by ring]
  have hj₀_log : (j₀ : ℝ) + 1 ≤ Real.logb 2 (R.side / svcGap n) + 2 := by
    rcases eq_or_lt_of_le hj₀_1 with hj1 | hj2
    · have := Real.logb_nonneg one_lt_two ((one_le_div (svcGap_pos n)).mpr (svcGap_le_side hsub_R))
      rw [← hj1]; push_cast; linarith
    · have hgt : svcGap n < R.side / (2 : ℝ) ^ (j₀ - 1) := by
        by_contra hle; push Not at hle
        exact Nat.find_min hex_j (Nat.sub_lt hj₀_1 zero_lt_one) ⟨by omega, hle⟩
      have hmul_lt := (lt_div_iff₀ (pow_pos zero_lt_two (j₀ - 1))).mp hgt
      have hlt_pow : (2 : ℝ) ^ (j₀ - 1) < R.side / svcGap n :=
        (lt_div_iff₀ (svcGap_pos n)).mpr (by linarith [mul_comm (svcGap n) ((2 : ℝ) ^ (j₀ - 1))])
      have hlog_lt := Real.logb_lt_logb one_lt_two (pow_pos zero_lt_two _) hlt_pow
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_sub hj₀_1,
        Nat.cast_one] at hlog_lt; linarith
  have hR := R.side_pos; have hgn := svcGap_pos n
  have h1 : 4 * (R.side / (2 : ℝ) ^ (j₀ - 1)) * ((j₀ : ℝ) + 1) ≤
      4 * (2 * svcGap n) * (Real.logb 2 (R.side / svcGap n) + 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hj₀_log (by positivity)
        (by positivity)
  rw [cube1_vol_eq] at hsf_le
  exact hsf_le.trans ((by ring : 4 * R.side * (((j₀ : ℝ) + 1) / (2 : ℝ) ^ (j₀ - 1)) =
    4 * (R.side / (2 : ℝ) ^ (j₀ - 1)) * ((j₀ : ℝ) + 1)).le.trans (h1.trans_eq (by ring)))
private lemma svcGap_lt1 {R : Cube 1} {n₁ n : ℕ} (hge : n₁ ≤ n)
    (hn₁_le : 1 / (4 : ℝ) ^ (n₁ + 1) ≤ R.side) (hn₁_gt : R.side < 1 / (4 : ℝ) ^ n₁)
    (S : Finset ℕ) (hS : ∀ k ∈ S,
      k < 2 ^ n ∧ svcGapIoo n k ⊆ Ico (R.origin 0) (R.origin 0 + R.side)) :
    (S.card : ℝ) * (8 * svcGap n * (Real.logb 2 (R.side / svcGap n) + 2)) ≤
      40 * R.side * ((2 * ((n - n₁ : ℕ) : ℝ) + 4) / (2 : ℝ) ^ (n - n₁)) := by
  by_cases hSne : S.Nonempty
  · let m := n - n₁; have hm_eq : n = n₁ + m := (Nat.add_sub_of_le hge).symm
    obtain ⟨k₀, hk₀⟩ := hSne
    have hlog_nn : 0 ≤ Real.logb 2 (R.side / svcGap n) + 2 := by
      linarith [Real.logb_nonneg one_lt_two ((one_le_div (svcGap_pos n)).mpr (svcGap_le_side
          (hS k₀ hk₀).2))]
    have hlog_le : Real.logb 2 (R.side / svcGap n) + 2 ≤ 2 * (m : ℝ) + 4 := by
      have hratio : R.side / svcGap n < (4 : ℝ) ^ (m + 1) := by
        rw [svcGap, one_div, div_inv_eq_mul, hm_eq]
        exact (mul_lt_mul_of_pos_right hn₁_gt (by positivity)).trans_eq
          (by rw [show n₁ + m + 1 = n₁ + (m + 1) by ring, pow_add]; field_simp)
      have hlog := Real.logb_lt_logb one_lt_two (div_pos R.side_pos (svcGap_pos n)) hratio
      rw [show (4 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (2 * (m + 1)) by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul],
        Real.logb_pow, Real.logb_self_eq_one one_lt_two,
          mul_one] at hlog; push_cast at hlog; linarith
    have hgap_le : svcGap n ≤ R.side / (2 : ℝ) ^ m := by
      rw [svcGap, hm_eq, show n₁ + m + 1 = (n₁ + 1) + m by ring, pow_add, one_div, mul_inv,
        ← one_div, ← one_div]
      exact (mul_le_mul hn₁_le (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)
        (pow_le_pow_left₀ (by norm_num) (by norm_num) m)) (by positivity) R.side_pos.le).trans_eq
            (by ring)
    have h2n_gap : (R.side * (2 : ℝ) ^ (n + 2)) * svcGap n ≤ 4 * (R.side / (2 : ℝ) ^ m) := by
      rw [svcGap, show (4 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (2 * n + 2) by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf]
      rw [mul_assoc, show (2 : ℝ) ^ (n + 2) * (1 / (2 : ℝ) ^ (2 * n + 2)) = 4 / (2 : ℝ) ^ (n + 2) by
        rw [show 2 * n + 2 = (n + 2) + n by ring, pow_add]; field_simp
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, show n + 2 = 2 + n by ring, pow_add]; ring]
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ one_le_two ((Nat.sub_le n n₁).trans (Nat.le_add_right n 2))))
        R.side_pos.le).trans_eq (by ring)
    have hcard_gap : (S.card : ℝ) * svcGap n ≤ 5 * (R.side / (2 : ℝ) ^ m) := by
      have := mul_le_mul_of_nonneg_right (svcGap_count n S hS) (svcGap_pos n).le; linarith
    have hmain := mul_le_mul (mul_le_mul_of_nonneg_left hcard_gap (by norm_num : (0 : ℝ) ≤ 8))
      hlog_le hlog_nn (mul_nonneg (by norm_num) (mul_nonneg (by norm_num)
        (div_nonneg R.side_pos.le (pow_pos zero_lt_two m).le)))
    change (S.card : ℝ) * (8 * svcGap n * (Real.logb 2 (R.side / svcGap n) + 2)) ≤
      40 * R.side * ((2 * (m : ℝ) + 4) / (2 : ℝ) ^ m)
    exact (by ring : (S.card : ℝ) * (8 * svcGap n * (Real.logb 2 (R.side / svcGap n) + 2)) =
      8 * ((S.card : ℝ) * svcGap n) * (Real.logb 2 (R.side / svcGap n) + 2)).le.trans
      (hmain.trans_eq (by ring))
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    simp only [hSne, Finset.card_empty, CharP.cast_eq_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (by norm_num) R.side_pos.le) (div_nonneg
      (add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (by norm_num))
          (pow_pos zero_lt_two _).le)
private lemma sum_int_tags {R : Cube 1} (s : Finset (MFree R)) (tags_int : Finset GapTag)
    (hint_sub : ∀ t ∈ tags_int, ∃ n k : ℕ, t = GapTag.mid n k ∧ k < 2 ^ n ∧
      svcGapIoo n k ⊆ Ico (R.origin 0) (R.origin 0 + R.side)) :
    ∑ t ∈ tags_int, ∑ Q' ∈ s with tagOf Q' = t, Q'.1.vol * lvl R Q'.1 ≤ 480 * R.vol := by
  classical
  let N_max := tags_int.sup nOfTag + 1
  let stageSum : ℕ → ℝ := fun n ↦ ((Finset.range (2 ^ n)).filter
    (fun k ↦ GapTag.mid n k ∈ tags_int)).card * (8 * svcGap n * (Real.logb 2
        (R.side / svcGap n) + 2))
  have hfiber_le : ∀ n : ℕ, ∑ t ∈ tags_int with nOfTag t = n,
      ∑ Q' ∈ s with tagOf Q' = t, Q'.1.vol * lvl R Q'.1 ≤ stageSum n := fun n ↦ by
    let fib := tags_int.filter fun t ↦ nOfTag t = n
    let S := (Finset.range (2 ^ n)).filter fun k ↦ GapTag.mid n k ∈ tags_int
    have hcard : fib.card ≤ S.card := (Finset.card_le_card (fun t ht ↦ by
      obtain ⟨n', k', rfl, hk', _⟩ := hint_sub t (Finset.mem_filter.mp ht).1
      have hn' : n' = n := (Finset.mem_filter.mp ht).2; subst hn'
      exact Finset.mem_image.mpr ⟨k', Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hk', (Finset.mem_filter.mp ht).1⟩, rfl⟩ :
      fib ⊆ S.image (GapTag.mid n))).trans Finset.card_image_le
    by_cases hSne : S.Nonempty
    · obtain ⟨k₀, hk₀⟩ := hSne
      obtain ⟨_, _, heq, _, hsub_R⟩ := hint_sub _ (Finset.mem_filter.mp hk₀).2
      rcases GapTag.mid.inj heq with ⟨rfl, rfl⟩
      have hlog_nn := Real.logb_nonneg one_lt_two ((one_le_div (svcGap_pos n)).mpr
          (svcGap_le_side hsub_R))
      have hconst : ∑ _t ∈ fib, 8 * svcGap n * (Real.logb 2 (R.side / svcGap n) + 2) =
          (fib.card : ℝ) * (8 * svcGap n * (Real.logb 2 (R.side / svcGap n) + 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      exact (Finset.sum_le_sum fun t ht ↦ by
        obtain ⟨n', k', rfl, hk', hsub⟩ := hint_sub t (Finset.mem_filter.mp ht).1
        have hn' : n' = n := (Finset.mem_filter.mp ht).2; subst hn'
        exact svcGap_tag_le s hk' hsub).trans
        (hconst.le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          (mul_nonneg (mul_nonneg (by norm_num) (svcGap_pos n).le) (by linarith))))
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      have hfib0 : fib = ∅ :=
          Finset.card_eq_zero.mp (by rw [hSne, Finset.card_empty] at hcard; omega)
      have hS0 : S.card = 0 := by rw [hSne, Finset.card_empty]
      simp only [fib, hfib0, Finset.sum_empty, stageSum]; change 0 ≤ (S.card : ℝ) * _; rw [hS0]
      simp
  by_cases hR1 : 1 ≤ R.side
  · have hmap : (tags_int : Set GapTag).MapsTo nOfTag (Finset.range N_max) := fun t ht ↦
      Finset.mem_coe.mpr (Finset.mem_range.mpr (by
        have := Finset.le_sup (f := nOfTag) ht; dsimp [N_max]; omega))
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    have hstep : ∀ n : ℕ, stageSum n ≤
        2 * Real.logb 2 R.side * (1 / 2 : ℝ) ^ n + 2 * ((2 * (n : ℝ) + 4) / (2 : ℝ) ^ n) :=
            fun n ↦ by
      dsimp [stageSum]
      have hcard : (((Finset.range (2 ^ n)).filter (fun k ↦ GapTag.mid n k ∈ tags_int)).card : ℝ) ≤
          (2 : ℝ) ^ n := by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      have hlog : Real.logb 2 (R.side / svcGap n) + 2 = Real.logb 2 R.side + 2 * (n : ℝ) + 4 := by
        rw [Real.logb_div R.side_pos.ne' (svcGap_pos n).ne', svcGap, one_div, Real.logb_inv,
          show (4 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (2 * n + 2) by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf,
          Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; push_cast; ring
      have hpow_simp : (2 : ℝ) ^ n * svcGap n = 1 / 4 / (2 : ℝ) ^ n := by
        rw [svcGap, show (4 : ℝ) ^ (n + 1) = 4 * (2 : ℝ) ^ n * (2 : ℝ) ^ n by
          rw [pow_succ, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring]; field_simp
      have hR_nn := Real.logb_nonneg one_lt_two hR1
      have hlog_nn : 0 ≤ Real.logb 2 (R.side / svcGap n) + 2 := by rw [hlog]; positivity
      have hmul := mul_le_mul_of_nonneg_right hcard (mul_nonneg (mul_nonneg
        (by norm_num : (0 : ℝ) ≤ 8) (svcGap_pos n).le) hlog_nn)
      rw [hlog] at hmul ⊢
      exact hmul.trans_eq (by
        rw [show (2 : ℝ) ^ n * (8 * svcGap n * (Real.logb 2 R.side + 2 * (n : ℝ) + 4)) =
            8 * ((2 : ℝ) ^ n * svcGap n) * (Real.logb 2 R.side + 2 * (n : ℝ) + 4) by ring,
          hpow_simp]
        simp_rw [one_div, inv_pow]; ring)
    have hgeom : ∑ n ∈ Finset.range N_max, (1 / 2 : ℝ) ^ n ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have : ((1 / 2 : ℝ) ^ N_max - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N_max := by ring
      have : 0 ≤ (1 / 2 : ℝ) ^ N_max := by positivity
      linarith
    have hsum_bd : ∑ n ∈ Finset.range N_max, stageSum n ≤
        2 * Real.logb 2 R.side * (∑ n ∈ Finset.range N_max, (1 / 2 : ℝ) ^ n) +
          2 * ∑ n ∈ Finset.range N_max, (2 * (n : ℝ) + 4) / (2 : ℝ) ^ n :=
      (Finset.sum_le_sum fun n _ ↦ hstep n).trans_eq
        (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
    have := Real.logb_nonneg one_lt_two hR1
    have h2 : _ ≤ 2 * (2 * R.side) * 2 + 2 * 12 := add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left (logb_le_2self hR1) (by norm_num)) hgeom
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity))
      (mul_le_mul_of_nonneg_left (sum_2m4_le N_max) (by norm_num))
    exact (Finset.sum_le_sum fun n _ ↦ hfiber_le n).trans (hsum_bd.trans
      (h2.trans (by rw [cube1_vol_eq]; nlinarith)))
  · push Not at hR1
    have hex_n1 : ∃ n : ℕ, 1 / (4 : ℝ) ^ (n + 1) ≤ R.side := by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one R.side_pos (by norm_num : (1 / 4 : ℝ) < 1)
      exact ⟨n, by simpa [one_div] using (pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / 4)
        (by norm_num) (Nat.le_succ n)).trans hn.le⟩
    let n₁ := Nat.find hex_n1; have hn₁_le := Nat.find_spec hex_n1
    have hn₁_gt : R.side < 1 / (4 : ℝ) ^ n₁ := by
      rcases Nat.eq_zero_or_pos n₁ with h0 | hpos; · simpa [h0] using hR1
      · by_contra hle; push Not at hle
        exact Nat.find_min hex_n1 (Nat.sub_lt hpos zero_lt_one)
            ((Nat.sub_add_cancel hpos).symm ▸ hle)
    let M_top := max n₁ N_max; let K := M_top - n₁
    have hmap : (tags_int : Set GapTag).MapsTo nOfTag (Finset.Ico n₁ (K + n₁)) := fun t ht ↦ by
      obtain ⟨n, k, rfl, _, hsub_R⟩ := hint_sub t ht
      have h1 : n₁ ≤ n := Nat.find_min' hex_n1 (svcGap_le_side hsub_R)
      have h2 : n < N_max := by
        have := Finset.le_sup (f := nOfTag) ht; dsimp [nOfTag] at this; dsimp [N_max]; omega
      exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨h1, by dsimp [K, M_top, nOfTag]; omega⟩)
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    let f_m : ℕ → ℝ := fun m ↦ 40 * R.side * ((2 * (m : ℝ) + 4) / (2 : ℝ) ^ m)
    have hstep : ∀ n ∈ Finset.Ico n₁ (K + n₁), stageSum n ≤ f_m (n - n₁) := fun n hn ↦ by
      refine svcGap_lt1 (Finset.mem_Ico.mp hn).1 hn₁_le hn₁_gt _ fun k hk ↦ ?_
      obtain ⟨_, _, heq, hk', hsub_R⟩ := hint_sub _ (Finset.mem_filter.mp hk).2
      rcases GapTag.mid.inj heq with ⟨rfl, rfl⟩; exact ⟨hk', hsub_R⟩
    have hshift : ∑ n ∈ Finset.Ico n₁ (K + n₁), f_m (n - n₁) = ∑ m ∈ Finset.range K, f_m m := by
      have h := Finset.sum_Ico_add' (fun x ↦ f_m (x - n₁)) 0 K n₁
      simp only [zero_add, Nat.add_sub_cancel] at h; rw [← Nat.Ico_zero_eq_range, ← h]
    have hfm : ∑ m ∈ Finset.range K, f_m m =
        40 * R.side * ∑ m ∈ Finset.range K, (2 * (m : ℝ) + 4) / (2 : ℝ) ^ m := by
      dsimp [f_m]; rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun n _ ↦ hfiber_le n).trans ((Finset.sum_le_sum hstep).trans
      (hshift.le.trans (hfm.le.trans ((mul_le_mul_of_nonneg_left (sum_2m4_le K)
        (mul_nonneg (by norm_num) R.side_pos.le)).trans_eq (by rw [cube1_vol_eq]; ring)))))
private lemma level_part_le {R : Cube 1} :
    Summable (fun Q' : MFree R ↦ Q'.1.vol * lvl R Q'.1) ∧
      ∑' Q' : MFree R, Q'.1.vol * lvl R Q'.1 ≤ 496 * R.vol := by
  have hnonneg : ∀ Q' : MFree R, 0 ≤ Q'.1.vol * lvl R Q'.1 :=
      fun Q' ↦ mul_nonneg Q'.1.vol_pos.le (Nat.cast_nonneg _)
  have hfin : ∀ s : Finset (MFree R), ∑ Q' ∈ s, Q'.1.vol * lvl R Q'.1 ≤ 496 * R.vol := fun s ↦ by
    classical
    let a := R.origin 0; let b := R.origin 0 + R.side; let tags := s.image (fun Q' ↦ tagOf Q')
    let tags_bdry := tags.filter fun t ↦ a ∈ gapSet t ∨ b ∈ gapSet t
    let tags_int := tags.filter fun t ↦ ¬ (a ∈ gapSet t ∨ b ∈ gapSet t)
    have hpart : tags = tags_bdry ∪ tags_int := by ext t; simp [tags_bdry, tags_int]; tauto
    have hdisj : Disjoint tags_bdry tags_int := Finset.disjoint_left.mpr fun t h1 h2 ↦
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [← Finset.sum_fiberwise_of_maps_to (fun _ hQ' ↦
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hQ') :
      (s : Set (MFree R)).MapsTo (fun Q' ↦ tagOf Q') tags), hpart, Finset.sum_union hdisj]
    have hvalid : ∀ t ∈ tags, gapValid t := fun t ht ↦
      let ⟨Q', _, hq⟩ := Finset.mem_image.mp ht; hq ▸ (tagOf_spec Q').1
    have hbdry_card : tags_bdry.card ≤ 2 := by
      have hcard1 : ∀ p, (tags.filter fun t ↦ p ∈ gapSet t).card ≤ 1 := fun p ↦
        Finset.card_le_one_iff.mpr fun h₁ h₂ ↦ by
          rw [Finset.mem_filter] at h₁ h₂; by_contra hne
          exact Set.disjoint_left.mp (gapSet_disj (hvalid _ h₁.1) (hvalid _ h₂.1) hne) h₁.2 h₂.2
      exact (Finset.card_le_card (fun t ht ↦ by
        rw [Finset.mem_filter] at ht; rcases ht.2 with ha | hb
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht.1, ha⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht.1, hb⟩) :
        tags_bdry ⊆ (tags.filter fun t ↦ a ∈ gapSet t) ∪ (tags.filter fun t ↦ b ∈ gapSet t))).trans
        ((Finset.card_union_le _ _).trans (by linarith [hcard1 a, hcard1 b]))
    have hbdry_sum : ∑ t ∈ tags_bdry, ∑ Q' ∈ s with tagOf Q' = t,
      Q'.1.vol * lvl R Q'.1 ≤ 16 * R.vol := by
      have h1 : ∑ t ∈ tags_bdry, ∑ Q' ∈ s with tagOf Q' = t, Q'.1.vol * lvl R Q'.1 ≤
          ∑ _t ∈ tags_bdry, 8 * R.vol := Finset.sum_le_sum fun t ht ↦ by
        have hle := sum_gap_le (hvalid t (Finset.mem_filter.mp ht).1) (j₀ := 1) le_rfl
          (s.filter fun Q' ↦ tagOf Q' = t) fun Q' hQ' ↦ ⟨Nat.pos_of_ne_zero fun h0 ↦
            Q'.2.2.1 ((R.dyadicLevelOf_eq_zero_iff Q'.2.1).mp h0),
              (Finset.mem_filter.mp hQ').2 ▸ (tagOf_spec Q').2⟩
        norm_num at hle; simp_rw [cube1_vol_eq]; linarith
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hbdry_card :
        (tags_bdry.card : ℝ) ≤ 2) (mul_nonneg (by norm_num) R.vol_pos.le)).trans_eq (by ring))
    have hint_sub : ∀ t ∈ tags_int, ∃ n k : ℕ, t = GapTag.mid n k ∧ k < 2 ^ n ∧
        svcGapIoo n k ⊆ Ico a b := fun t ht ↦ by
      have ht_mem := (Finset.mem_filter.mp ht).1; have ht_not := (Finset.mem_filter.mp ht).2
      obtain ⟨Q', _, rfl⟩ := Finset.mem_image.mp ht_mem
      have hQ'R : Ico (Q'.1.origin 0) (Q'.1.origin 0 + Q'.1.side) ⊆ Ico a b := fun y hy ↦ by
        have hyQ : pt1 y ∈ (Q'.1 : Set E1) := by
          rw [cube1_coe_eq, mem_ofPred_eq, pt1_apply]; exact hy
        simpa [pt1_apply] using Cube.mem_coe_iff.mp (Cube.subset_of_mem_dyadicDecomp Q'.2.1 hyQ) 0
      have hQ'c := Cube.mem_coe_iff.mp Q'.1.center_mem 0
      have hgap_sub : gapSet (tagOf Q') ⊆ Ico a b := fun y hy ↦ by
        by_contra hyR; rw [mem_Ico, not_and_or, not_le, not_lt] at hyR
        rcases hyR with hlt | hge
        · exact ht_not (.inl ((gapSet_ordConn _).out hy ((tagOf_spec Q').2 hQ'c) ⟨hlt.le,
          (hQ'R hQ'c).1⟩))
        · exact ht_not (.inr ((gapSet_ordConn _).out ((tagOf_spec Q').2 hQ'c) hy ⟨(hQ'R hQ'c).2.le,
          hge⟩))
      cases ht_eq : tagOf Q' with
      | leftRay =>
        have ha_lt : a - 1 ∈ gapSet .leftRay := by
          have := (tagOf_spec Q').2 hQ'c; rw [ht_eq, gapSet, mem_Iio] at this
          simp [gapSet]; linarith [(hQ'R hQ'c).1]
        rw [ht_eq] at hgap_sub; exact (by linarith [(hgap_sub ha_lt).1] : False).elim
      | rightRay =>
        have hb_gt : b + 1 ∈ gapSet .rightRay := by
          have := (tagOf_spec Q').2 hQ'c; rw [ht_eq, gapSet, mem_Ioi] at this
          simp [gapSet]; linarith [(hQ'R hQ'c).2]
        rw [ht_eq] at hgap_sub; exact (by linarith [(hgap_sub hb_gt).2] : False).elim
      | mid n k =>
        exact ⟨n, k, rfl, hvalid (.mid n k) (ht_eq ▸ ht_mem), by simpa [gapSet,
          ht_eq] using hgap_sub⟩
    exact (add_le_add hbdry_sum (sum_int_tags s tags_int hint_sub)).trans_eq (by ring)
  exact ⟨summable_of_sum_le hnonneg hfin, Real.tsum_le_of_sum_le hnonneg hfin⟩
private lemma mfree_vol_le (R : Cube 1) :
    Summable (fun Q' : MFree R ↦ Q'.1.vol) ∧ ∑' Q' : MFree R, Q'.1.vol ≤ R.vol := by
  have hfin : ∀ s : Finset (MFree R), ∑ Q' ∈ s, Q'.1.vol ≤ R.vol := fun s ↦ by
    have hdisj : (s : Set (MFree R)).PairwiseDisjoint (fun Q' : MFree R ↦ (Q'.1 : Set E1)) :=
      fun a _ b _ h ↦ (R.pairwiseDisjoint_maximalFree svcSet) a.2 b.2 (Subtype.coe_ne_coe.mpr h)
    have hmeas : volume (⋃ Q' ∈ s, (Q'.1 : Set E1)) ≤ volume (R : Set E1) :=
      measure_mono (iUnion₂_subset fun Q' _ ↦ Cube.subset_of_mem_dyadicDecomp Q'.2.1)
    rw [measure_biUnion_finset hdisj fun Q' _ ↦ Q'.1.measurableSet, R.volume_eq] at hmeas
    simp_rw [Cube.volume_eq] at hmeas
    rw [← ENNReal.ofReal_sum_of_nonneg fun Q' _ ↦ Q'.1.vol_pos.le] at hmeas
    exact (ENNReal.ofReal_le_ofReal_iff R.vol_pos.le).mp hmeas
  exact ⟨summable_of_sum_le (fun Q' ↦ Q'.1.vol_pos.le) hfin,
    Real.tsum_le_of_sum_le (fun Q' ↦ Q'.1.vol_pos.le) hfin⟩
private lemma mfree_split (R : Cube 1) :
    (fun Q' : MFree R ↦ Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) =
      (fun Q' : MFree R ↦ Q'.1.vol * Real.logb 2 (1 / R.side) + Q'.1.vol * lvl R Q'.1) := by
  ext Q'; rw [Cube.side_eq_of_mem_dyadicDecomp Q'.2.1, div_div_eq_mul_div, one_mul,
    Real.logb_div (by positivity) R.side_pos.ne', Real.logb_pow,
    Real.logb_self_eq_one one_lt_two, mul_one, lvl,
    show (R.dyadicLevelOf Q'.1 : ℝ) - Real.logb 2 R.side =
      Real.logb 2 (1 / R.side) + (R.dyadicLevelOf Q'.1 : ℝ) by rw [one_div, Real.logb_inv]; ring,
    mul_add]

/-- For every cube `R : Cube 1`, the maximal-free dyadic entropy series for `svcSet` is
summable. -/
theorem summable_maximalFree_svcSet (R : Cube 1) :
    Summable (fun Q' : R.maximalFree svcSet ↦ Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) := by
  change Summable (fun Q' : MFree R ↦ _); rw [mfree_split]
  exact ((mfree_vol_le R).1.mul_right _).add level_part_le.1

/-- Dyn'kin's inequality holds for `svcSet` on every cube `R : Cube 1` meeting `svcSet`. -/
theorem dynkin_ineq_svcSet :
    ∃ C : ℝ, ∀ R : Cube 1, ((R : Set (EuclideanSpace ℝ (Fin 1))) ∩ svcSet).Nonempty →
      (∑' Q' : R.maximalFree svcSet, Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) ≤
        (Real.logb 2 (1 / R.side) + C) * R.vol := by
  refine ⟨497, fun R hRE ↦ ?_⟩; obtain ⟨hvol_sum, hS_le⟩ := mfree_vol_le R
  have hpartA : (∑' Q' : MFree R, Q'.1.vol) * Real.logb 2 (1 / R.side) ≤
      (Real.logb 2 (1 / R.side) + 1) * R.vol := by
    by_cases hR1 : R.side ≤ 1
    · exact (mul_le_mul_of_nonneg_right hS_le (Real.logb_nonneg one_lt_two
        ((one_le_div R.side_pos).mpr hR1))).trans (by linarith [R.vol_pos])
    · push Not at hR1
      have hcover : (R : Set E1) ⊆ svcSet ∪ ⋃ Q' ∈ MFree R, (Q' : Set E1) := fun x hxR ↦ by
        by_cases hxS : x ∈ svcSet; · exact .inl hxS
        · exact .inr (R.sdiff_closure_subset_iUnion_maximalFree hRE
            ⟨hxR, by rwa [isClosed_svcSet.closure_eq]⟩)
      have hU : volume (⋃ Q' ∈ MFree R, (Q' : Set E1)) =
          ENNReal.ofReal (∑' Q' : MFree R, Q'.1.vol) := by
        rw [measure_biUnion (R.countable_maximalFree svcSet)
          (R.pairwiseDisjoint_maximalFree svcSet) fun Q' _ ↦ Q'.measurableSet]
        simp_rw [Cube.volume_eq]
        exact (ENNReal.ofReal_tsum_of_nonneg (fun Q' ↦ Q'.1.vol_pos.le) hvol_sum).symm
      have hcov_le : volume (R : Set E1) ≤ volume svcSet + volume (⋃ Q' ∈ MFree R, (Q' : Set E1)) :=
        (measure_mono hcover).trans (measure_union_le _ _)
      rw [R.volume_eq, volume_svcSet_eq, hU, ← ENNReal.ofReal_add (by norm_num)
        (tsum_nonneg fun Q' ↦ Q'.1.vol_pos.le)] at hcov_le
      have hdiff : R.vol - ∑' Q' : MFree R, Q'.1.vol ≤ 1 / 2 := by
        linarith [(ENNReal.ofReal_le_ofReal_iff (add_nonneg (by norm_num)
          (tsum_nonneg fun Q' : MFree R ↦ Q'.1.vol_pos.le))).mp hcov_le]
      rw [one_div, Real.logb_inv]
      have h2 := add_le_add (le_refl ((-Real.logb 2 R.side) * R.vol))
        (mul_le_mul hdiff (logb_le_2self hR1.le) (Real.logb_pos one_lt_two hR1).le (by norm_num))
      rw [show (-Real.logb 2 R.side) * R.vol + (R.vol - ∑' Q' : MFree R,
        Q'.1.vol) * Real.logb 2 R.side =
        (∑' Q' : MFree R, Q'.1.vol) * (-Real.logb 2 R.side) by ring,
        show (-Real.logb 2 R.side) * R.vol + (1 / 2) * (2 * R.side) =
        (-Real.logb 2 R.side + 1) * R.vol by rw [cube1_vol_eq]; ring] at h2; exact h2
  change (∑' Q' : MFree R, Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) ≤ _
  rw [mfree_split, Summable.tsum_add (hvol_sum.mul_right _) level_part_le.1, tsum_mul_right]
  linarith [(level_part_le (R := R)).2]

/-- The weak-porosity dyadic entropy inequality also holds on `svcSet` for every cube `R : Cube 1`
meeting `svcSet` and every largest free cube `M(R)`. -/
theorem weakPorosity_dyadic_ineq_svcSet :
    ∃ C : ℝ, ∀ R : Cube 1, ((R : Set (EuclideanSpace ℝ (Fin 1))) ∩ svcSet).Nonempty →
      ∀ M : Cube 1, R.IsLargestFreeCube svcSet M →
      (∑' Q' : R.maximalFree svcSet, Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) ≤
        (Real.logb 2 (1 / M.side) + C) * R.vol := by
  obtain ⟨C, hC⟩ := dynkin_ineq_svcSet
  refine ⟨C, fun R hRE M hM ↦ (hC R hRE).trans (mul_le_mul_of_nonneg_right ?_ R.vol_pos.le)⟩
  have hMR : M.side ≤ R.side := by
    rw [Cube.side_eq_of_mem_dyadicDecomp hM.1]
    exact div_le_self R.side_pos.le (one_le_pow₀ one_le_two)
  linarith [Real.logb_le_logb_of_le one_lt_two (one_div_pos.mpr R.side_pos)
    (one_div_le_one_div_of_le M.side_pos hMR)]

end CounterexampleSmithVolterraCantor

end Papers.arxiv_2407_03675
