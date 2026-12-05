module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan M. Fraser, "On variants of the
   Furstenberg set problem", arXiv:2409.03678v1, https://arxiv.org/abs/2409.03678v1, DOI:
   https://doi.org/10.1090/proc/17521. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03678.PackingStage

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Coherent Branches and Cantor Intersection Realization (`arXiv:2409.03678v1`, Section 5)

Constructs iterated ancestor navigation `stageAncestor`, unique stage-line branches `stageBranch`
for limiting lines `L ∈ limitLines`, limit-point extraction from finite-stage marks into
`limitSet`, and the coherent compact branch Cantor subset `branchPointSet L ⊆ L ∩ limitSet`
from Section 5 of Jonathan M. Fraser, *On variants of the Furstenberg set problem*
(`arXiv:2409.03678v1`).

## Main declarations

- `Papers.arxiv_2409_03678.stageAncestor`: iterated stage-`k` ancestor of a stage-`(k + n)` line.
- `Papers.arxiv_2409_03678.stageBranch`: unique stage-`k` approximating line in `stageLines k`
  for `L ∈ limitLines`.
- `Papers.arxiv_2409_03678.exists_limitLine_of_mem_stageLines`: every stage-`k` line extends to a
  limit line `L ∈ limitLines` with `stageBranch L k = L_k`.
- `Papers.arxiv_2409_03678.exists_mem_limitSet_of_mem_stageMarks`: every stage-`k` mark extends
  to a point in `limitSet` within `stageScale k / 2`.
- `Papers.arxiv_2409_03678.branchPointSet`: coherent compact subset of `L ∩ limitSet` carrying
  the stage-by-stage Option (B) interval branching along `stageBranch L k`.
- `Papers.arxiv_2409_03678.exists_mem_branchPointSet_of_mem_stageMarks`,
  `Papers.arxiv_2409_03678.branchPointSet_nonempty`,
  `Papers.arxiv_2409_03678.exists_mem_stageMarks_near_mem_branchPointSet`: nonemptiness and
  local mark-extraction lemmas for `branchPointSet`.

## Source correspondence

- `main.tex`: Section 5, proof of Theorem 1.4, coherent branch tracking for `\mathcal{L}` and `L
  \cap X`.

## Formalization notes

None.
-/

public section

open Bornology Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2409_03678

open EuclideanGeometry

noncomputable section

section HelperCompactness

private lemma isClosed_affineLine {d : ℕ} (L : AffineGrassmannian d 1) :
    IsClosed (L : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [← AffineGrassmannian.coe_toAffineSubspace]
  exact L.toAffineSubspace.isClosed_of_finiteDimensional

private lemma nonempty_iInter_nested_isCompact_branch {X : Type*} [MetricSpace X]
    (S : ℕ → Set X) (hdec : ∀ k, S (k + 1) ⊆ S k) (hne : ∀ k, (S k).Nonempty)
    (hcomp : ∀ k, IsCompact (S k)) :
    (⋂ k, S k).Nonempty ∧ IsCompact (⋂ k, S k) :=
  ⟨IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hdec hne (hcomp 0)
    fun k ↦ (hcomp k).isClosed,
    (hcomp 0).of_isClosed_subset (isClosed_iInter fun k ↦ (hcomp k).isClosed) (iInter_subset S 0)⟩

end HelperCompactness

section AncestorAndBranch

private lemma optionARadius_le_of_le_one {d : ℕ} (hd : 2 ≤ d) {t η η' : ℝ}
    (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ)) (hη0 : 0 < η) (hη'0 : 0 < η') (hη'1 : η' ≤ 1) :
    optionARadius d t η η' ≤ η := by
  have hd_sub1_pos : (0 : ℝ) < 2 * ((d - 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 1)
    linarith
  have hexp : 0 ≤ 1 - t / (2 * ((d - 1 : ℕ) : ℝ)) := by
    rw [sub_nonneg, div_le_one hd_sub1_pos]; exact ht_le
  simpa [optionARadius_eq] using
    mul_le_of_le_one_left hη0.le (Real.rpow_le_one hη'0.le hη'1 hexp)

/-- Iterated ancestor map sending a stage-`(k + n)` line back `n` stages to stage `k`. -/
def stageAncestor (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ) (k : ℕ) :
    ℕ → AffineGrassmannian d 1 → AffineGrassmannian d 1
  | 0, L => L
  | n + 1, L => stageAncestor d hd t s_seq k n (stageParent d hd t s_seq (k + n) L)

/-- Base case `n = 0` of `stageAncestor`. -/
@[simp] theorem stageAncestor_zero (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ) (k : ℕ)
    (L : AffineGrassmannian d 1) :
    stageAncestor d hd t s_seq k 0 L = L := by
  exact rfl

/-- Step case `n + 1` of `stageAncestor`. -/
theorem stageAncestor_succ (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ) (k n : ℕ)
    (L : AffineGrassmannian d 1) :
    stageAncestor d hd t s_seq k (n + 1) L =
      stageAncestor d hd t s_seq k n (stageParent d hd t s_seq (k + n) L) := by
  exact rfl

/-- Composition law for `stageAncestor`. -/
theorem stageAncestor_add (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ) (k n m : ℕ)
    (L : AffineGrassmannian d 1) :
    stageAncestor d hd t s_seq k (n + m) L =
      stageAncestor d hd t s_seq k n (stageAncestor d hd t s_seq (k + n) m L) := by
  induction m generalizing L with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, stageAncestor_succ, ih, ← add_assoc]
    rfl

/-- Ancestor containment and telescoping distance bound for `L ∈ stageLines (k + n)`. -/
theorem stageAncestor_spec {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1)
    (k n : ℕ) {L : AffineGrassmannian d 1} (hL : L ∈ stageLines d hd t s_seq (k + n)) :
    stageAncestor d hd t s_seq k n L ∈ stageLines d hd t s_seq k ∧
      dist L (stageAncestor d hd t s_seq k n L) ≤
        (1 / 6) * (stageScale d hd t s_seq k - stageScale d hd t s_seq (k + n)) := by
  induction n generalizing L with
  | zero =>
    simpa using hL
  | succ n ih =>
    rw [stageAncestor_succ]
    have hL' : L ∈ stageLines d hd t s_seq ((k + n) + 1) := by simpa [add_assoc] using hL
    obtain ⟨hp_mem, hp_dist, _, _⟩ :=
      stageParent_spec hd ht0 ht_le hs_pos hs_le (k + n) hL'
    obtain ⟨hanc_mem, hanc_dist⟩ := ih hp_mem
    obtain ⟨_, _, _, _, h64, _, _, _, _, _, _⟩ :=
      stageScale_spec hd ht0 ht_le hs_pos hs_le (k + n)
    have hstep : stageScale d hd t s_seq (k + n) / 8 ≤
        (1 / 6) * (stageScale d hd t s_seq (k + n) - stageScale d hd t s_seq (k + n + 1)) := by
      linarith
    refine ⟨hanc_mem, (dist_triangle L (stageParent d hd t s_seq (k + n) L) _).trans ?_⟩
    have heq : (k + (n + 1)) = (k + n + 1) := by omega
    rw [heq]
    linarith

/-- Uniqueness of `stageParent`: any `L'' ∈ optionALines ... L'` has `stageParent k L'' = L'`. -/
theorem stageParent_eq_of_optionALines {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1)
    {k : ℕ} (hk : Even k) {L' : AffineGrassmannian d 1} (hL' : L' ∈ stageLines d hd t s_seq k)
    {L'' : AffineGrassmannian d 1}
    (hL'' : L'' ∈ optionALines hd t (stageScale d hd t s_seq k)
      (stageScale d hd t s_seq (k + 1)) L') :
    L'' ∈ stageLines d hd t s_seq (k + 1) ∧ stageParent d hd t s_seq k L'' = L' := by
  have hL''_mem : L'' ∈ stageLines d hd t s_seq (k + 1) :=
    (mem_stageLines_succ_even_iff d hd t s_seq hk).mpr ⟨L', hL', hL''⟩
  obtain ⟨hη0, hη1, hη'0, _, h64, h576, _, _, _, _, _⟩ :=
    stageScale_spec hd ht0 ht_le hs_pos hs_le k
  obtain ⟨_, hL_sep, hL_base⟩ := stageLines_spec hd ht0 ht_le hs_pos hs_le k
  have hAL := optionALines_spec hd ht0 ht_le hη0 hη1 hη'0 h576 (hL_base L' hL')
  have hrA_le := optionARadius_le_of_le_one hd ht_le hη0 hη'0 (by linarith)
  have hd₁ : dist L'' L' ≤ stageScale d hd t s_seq k / 8 :=
    (hAL.2.1 L'' hL'').trans (by linarith)
  obtain ⟨hp_mem, hd₂, _, _⟩ := stageParent_spec hd ht0 ht_le hs_pos hs_le k hL''_mem
  have htri : dist (stageParent d hd t s_seq k L'') L' ≤ stageScale d hd t s_seq k / 4 := by
    rw [dist_comm] at hd₂
    exact (dist_triangle _ L'' L').trans (by linarith)
  refine ⟨hL''_mem, ?_⟩
  by_contra hne
  have hs := hL_sep (Finset.mem_coe.mpr hp_mem) (Finset.mem_coe.mpr hL') hne
  change (Real.toNNReal (stageScale d hd t s_seq k) : ℝ≥0∞) < edist _ _ at hs
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hη0.le] at hs
  have hgt : stageScale d hd t s_seq k < dist (stageParent d hd t s_seq k L'') L' :=
    (ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hne)).mp hs
  linarith

/-- One-step child line and mark existence preserving `stageParent` and proximity. -/
theorem exists_child_line_and_mark {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1)
    (k : ℕ) {L' : AffineGrassmannian d 1} (hL' : L' ∈ stageLines d hd t s_seq k)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ stageMarks d hd t s_seq k L') :
    ∃ L'' ∈ stageLines d hd t s_seq (k + 1),
      stageParent d hd t s_seq k L'' = L' ∧
      ∃ x'' ∈ stageMarks d hd t s_seq (k + 1) L'',
        dist x'' x ≤ stageScale d hd t s_seq k / 3 := by
  obtain ⟨hη0, hη1, hη'0, _, h64, h576, h128, _, _, _, _⟩ :=
    stageScale_spec hd ht0 ht_le hs_pos hs_le k
  obtain ⟨_, _, hL_base⟩ := stageLines_spec hd ht0 ht_le hs_pos hs_le k
  have hM := stageMarks_spec hd ht0 ht_le hs_pos hs_le k hL'
  by_cases hk : Even k
  · have hAL := optionALines_spec hd ht0 ht_le hη0 hη1 hη'0 h576 (hL_base L' hL')
    obtain ⟨L'', hL''⟩ := hAL.1
    obtain ⟨hL''_mem, hp_eq⟩ := stageParent_eq_of_optionALines hd ht0 ht_le hs_pos hs_le hk hL' hL''
    have hAM := optionAMarks_spec hd ht0 ht_le hη0 hη1 hη'0 h576 h64 hM.1 hM.2.1 hM.2.2.1 hM.2.2.2
    obtain ⟨x'', hx'', hdist⟩ := (hAM.1 L'' hL'').2.2.2.2.2.2 x hx
    have hx''_mem : x'' ∈ stageMarks d hd t s_seq (k + 1) L'' := by
      rw [stageMarks_succ_even d hd t s_seq hk hL''_mem, hp_eq]
      exact hx''
    have hrA_le := optionARadius_le_of_le_one hd ht_le hη0 hη'0 (by linarith)
    exact ⟨L'', hL''_mem, hp_eq, x'', hx''_mem, hdist.trans (by linarith)⟩
  · have hodd : Odd k := Nat.not_even_iff_odd.mp hk
    have hL'_next : L' ∈ stageLines d hd t s_seq (k + 1) := by
      rwa [stageLines_succ_odd d hd t s_seq hodd]
    obtain ⟨_, _, _, hp_eq⟩ := stageParent_spec hd ht0 ht_le hs_pos hs_le k hL'_next
    have hBM := optionBMarksForPoint_spec (hs_pos k) (hs_le k) hη0 hη1 hη'0 h128
      (hM.2.1 x hx) (hM.2.2.2 x hx)
    obtain ⟨x'', hx''⟩ := hBM.2.1
    have hx''_B : x'' ∈ optionBMarks (s_seq k) (stageScale d hd t s_seq k)
        (stageScale d hd t s_seq (k + 1)) L' (stageMarks d hd t s_seq k L') :=
      optionBMarksForPoint_subset_optionBMarks _ _ _ _ hx hx''
    have hx''_mem : x'' ∈ stageMarks d hd t s_seq (k + 1) L' := by
      rwa [stageMarks_succ_odd d hd t s_seq hodd hL']
    have hdx := hBM.2.2.2.1 x'' hx''
    exact ⟨L', hL'_next, hp_eq hodd, x'', hx''_mem, hdx.1.trans (hdx.2.1.trans hdx.2.2)⟩

/-- Multi-stage descendant line and mark existence preserving `stageAncestor` and telescoping
proximity. -/
theorem exists_descendant_line_and_mark {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1)
    (k n : ℕ) {L' : AffineGrassmannian d 1} (hL' : L' ∈ stageLines d hd t s_seq k)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ stageMarks d hd t s_seq k L') :
    ∃ L'' ∈ stageLines d hd t s_seq (k + n),
      stageAncestor d hd t s_seq k n L'' = L' ∧
      ∃ x'' ∈ stageMarks d hd t s_seq (k + n) L'',
        dist x'' x ≤ (1 / 2) * (stageScale d hd t s_seq k - stageScale d hd t s_seq (k + n)) := by
  induction n with
  | zero =>
    refine ⟨L', hL', stageAncestor_zero .., x, hx, ?_⟩
    simp
  | succ n ih =>
    obtain ⟨L_n, hL_n, hanc_n, x_n, hx_n, hdist_n⟩ := ih
    obtain ⟨L'', hL'', hp_eq, x'', hx'', hdist_step⟩ :=
      exists_child_line_and_mark hd ht0 ht_le hs_pos hs_le (k + n) hL_n hx_n
    obtain ⟨_, _, _, _, h64, _, _, _, _, _, _⟩ :=
      stageScale_spec hd ht0 ht_le hs_pos hs_le (k + n)
    have hstep : stageScale d hd t s_seq (k + n) / 3 ≤
        (1 / 2) * (stageScale d hd t s_seq (k + n) - stageScale d hd t s_seq (k + n + 1)) := by
      linarith
    have hanc'' : stageAncestor d hd t s_seq k (n + 1) L'' = L' := by
      rw [stageAncestor_succ, hp_eq, hanc_n]
    refine ⟨L'', by simpa [add_assoc] using hL'', hanc'', x'',
      by simpa [add_assoc] using hx'', ?_⟩
    have heq : k + (n + 1) = k + n + 1 := by omega
    rw [heq]
    exact (dist_triangle x'' x_n x).trans (by linarith)

/-- Unique stage-`k` line `stageBranch L k ∈ stageLines k` within `stageScale k / 4` of `L`. -/
def stageBranch (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ)
    (L : AffineGrassmannian d 1) (k : ℕ) : AffineGrassmannian d 1 := by
  classical
  exact if h : ∃ L' ∈ stageLines d hd t s_seq k, dist L L' ≤ stageScale d hd t s_seq k / 4 then
    h.choose else graphAffineLine d (by omega) 0 0

/-- Existence, proximity, uniqueness, and coherence of `stageBranch` for `L ∈ limitLines`. -/
theorem stageBranch_spec {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1)
    {L : AffineGrassmannian d 1} (hL : L ∈ limitLines d hd t s_seq) (k : ℕ) :
    stageBranch d hd t s_seq L k ∈ stageLines d hd t s_seq k ∧
      dist L (stageBranch d hd t s_seq L k) ≤ stageScale d hd t s_seq k / 4 ∧
      (∀ L' ∈ stageLines d hd t s_seq k,
        dist L L' ≤ stageScale d hd t s_seq k / 2 → L' = stageBranch d hd t s_seq L k) ∧
      stageParent d hd t s_seq k (stageBranch d hd t s_seq L (k + 1)) =
        stageBranch d hd t s_seq L k := by
  classical
  have hex : ∀ m : ℕ, ∃ L' ∈ stageLines d hd t s_seq m,
      dist L L' ≤ stageScale d hd t s_seq m / 4 := fun m ↦ by
    have hm1 := (mem_limitLines_iff ..).mp hL (m + 1)
    rw [stageLineNhds_def, mem_iUnion₂] at hm1
    rcases hm1 with ⟨L'', hL'', hdist''⟩
    obtain ⟨hp_mem, hp_dist, _, _⟩ := stageParent_spec hd ht0 ht_le hs_pos hs_le m hL''
    obtain ⟨_, _, _, _, h64, _, _, _, _, _, _⟩ := stageScale_spec hd ht0 ht_le hs_pos hs_le m
    have hd1 : dist L L'' ≤ stageScale d hd t s_seq (m + 1) := Metric.mem_closedBall.mp hdist''
    exact ⟨stageParent d hd t s_seq m L'', hp_mem,
      (dist_triangle L L'' _).trans (by linarith)⟩
  have hchoose : ∀ m : ℕ, stageBranch d hd t s_seq L m ∈ stageLines d hd t s_seq m ∧
      dist L (stageBranch d hd t s_seq L m) ≤ stageScale d hd t s_seq m / 4 := fun m ↦ by
    simp only [stageBranch, hex m, ↓reduceDIte]
    exact (hex m).choose_spec
  have huniq : ∀ m : ℕ, ∀ L' ∈ stageLines d hd t s_seq m,
      dist L L' ≤ stageScale d hd t s_seq m / 2 → L' = stageBranch d hd t s_seq L m := by
    intro m L' hL' hdist'
    obtain ⟨hη0, _, _, _, _, _, _, _, _, _, _⟩ := stageScale_spec hd ht0 ht_le hs_pos hs_le m
    obtain ⟨_, hsep, _⟩ := stageLines_spec hd ht0 ht_le hs_pos hs_le m
    by_contra hne
    have hs := hsep (Finset.mem_coe.mpr hL') (Finset.mem_coe.mpr (hchoose m).1) hne
    change (Real.toNNReal (stageScale d hd t s_seq m) : ℝ≥0∞) < edist _ _ at hs
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hη0.le] at hs
    have hgt : stageScale d hd t s_seq m < dist L' (stageBranch d hd t s_seq L m) :=
      (ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hne)).mp hs
    have htri : dist L' (stageBranch d hd t s_seq L m) ≤
        dist L L' + dist L (stageBranch d hd t s_seq L m) :=
      dist_triangle_left L' (stageBranch d hd t s_seq L m) L
    linarith [(hchoose m).2]
  refine ⟨(hchoose k).1, (hchoose k).2, huniq k, ?_⟩
  obtain ⟨hp_mem, hp_dist, _, _⟩ :=
    stageParent_spec hd ht0 ht_le hs_pos hs_le k (hchoose (k + 1)).1
  obtain ⟨_, _, _, _, h64, _, _, _, _, _, _⟩ := stageScale_spec hd ht0 ht_le hs_pos hs_le k
  have hdist_p : dist L (stageParent d hd t s_seq k (stageBranch d hd t s_seq L (k + 1))) ≤
      stageScale d hd t s_seq k / 2 :=
    (dist_triangle L (stageBranch d hd t s_seq L (k + 1)) _).trans
      (by linarith [(hchoose (k + 1)).2])
  exact huniq k _ hp_mem hdist_p

/-- Ancestor coherence of `stageBranch` across arbitrary stage gaps `n`. -/
theorem stageAncestor_stageBranch {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1)
    {L : AffineGrassmannian d 1} (hL : L ∈ limitLines d hd t s_seq) (k n : ℕ) :
    stageAncestor d hd t s_seq k n (stageBranch d hd t s_seq L (k + n)) =
      stageBranch d hd t s_seq L k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, stageAncestor_succ,
      (stageBranch_spec hd ht0 ht_le hs_pos hs_le hL (k + n)).2.2.2, ih]

/-- When `Even k`, `stageBranch L (k + 1)` is an Option (A) child of `stageBranch L k`. -/
theorem stageBranch_succ_mem_optionALines {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1)
    {L : AffineGrassmannian d 1} (hL : L ∈ limitLines d hd t s_seq) {k : ℕ} (hk : Even k) :
    stageBranch d hd t s_seq L (k + 1) ∈
      optionALines hd t (stageScale d hd t s_seq k) (stageScale d hd t s_seq (k + 1))
        (stageBranch d hd t s_seq L k) := by
  have hsp := stageBranch_spec hd ht0 ht_le hs_pos hs_le hL k
  have hsp1 := stageBranch_spec hd ht0 ht_le hs_pos hs_le hL (k + 1)
  have hp := stageParent_spec hd ht0 ht_le hs_pos hs_le k hsp1.1
  rw [← hsp.2.2.2]
  exact hp.2.2.1 hk

/-- When `Odd k`, `stageBranch L (k + 1) = stageBranch L k`. -/
theorem stageBranch_succ_odd {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1)
    {L : AffineGrassmannian d 1} (hL : L ∈ limitLines d hd t s_seq) {k : ℕ} (hk : Odd k) :
    stageBranch d hd t s_seq L (k + 1) = stageBranch d hd t s_seq L k := by
  have hsp := stageBranch_spec hd ht0 ht_le hs_pos hs_le hL k
  have hsp1 := stageBranch_spec hd ht0 ht_le hs_pos hs_le hL (k + 1)
  have hp := stageParent_spec hd ht0 ht_le hs_pos hs_le k hsp1.1
  rw [← hsp.2.2.2, hp.2.2.2 hk]

end AncestorAndBranch

section LimitPointsAndCantorBranch

private def nextStagePair {d : ℕ} (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ) (m : ℕ)
    (p : AffineGrassmannian d 1 × EuclideanSpace ℝ (Fin d)) :
    AffineGrassmannian d 1 × EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : p.1 ∈ stageLines d hd t s_seq m ∧ p.2 ∈ stageMarks d hd t s_seq m p.1 then
    let ex := ∃ q : AffineGrassmannian d 1 × EuclideanSpace ℝ (Fin d),
      q.1 ∈ stageLines d hd t s_seq (m + 1) ∧
      stageParent d hd t s_seq m q.1 = p.1 ∧
      q.2 ∈ stageMarks d hd t s_seq (m + 1) q.1 ∧
      dist q.2 p.2 ≤ stageScale d hd t s_seq m / 3
    if hex : ex then hex.choose else p
  else p

private lemma nextStagePair_spec {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1)
    (m : ℕ) {p : AffineGrassmannian d 1 × EuclideanSpace ℝ (Fin d)}
    (hp1 : p.1 ∈ stageLines d hd t s_seq m) (hp2 : p.2 ∈ stageMarks d hd t s_seq m p.1) :
    let q := nextStagePair hd t s_seq m p
    q.1 ∈ stageLines d hd t s_seq (m + 1) ∧
      stageParent d hd t s_seq m q.1 = p.1 ∧
      q.2 ∈ stageMarks d hd t s_seq (m + 1) q.1 ∧
      dist q.2 p.2 ≤ stageScale d hd t s_seq m / 3 := by
  classical
  have hex : ∃ q : AffineGrassmannian d 1 × EuclideanSpace ℝ (Fin d),
      q.1 ∈ stageLines d hd t s_seq (m + 1) ∧
      stageParent d hd t s_seq m q.1 = p.1 ∧
      q.2 ∈ stageMarks d hd t s_seq (m + 1) q.1 ∧
      dist q.2 p.2 ≤ stageScale d hd t s_seq m / 3 := by
    obtain ⟨L'', hL'', hp_eq, x'', hx'', hdist⟩ :=
      exists_child_line_and_mark hd ht0 ht_le hs_pos hs_le m hp1 hp2
    exact ⟨(L'', x''), hL'', hp_eq, hx'', hdist⟩
  have hp : p.1 ∈ stageLines d hd t s_seq m ∧ p.2 ∈ stageMarks d hd t s_seq m p.1 := ⟨hp1, hp2⟩
  dsimp [nextStagePair]
  simp only [hp, hex, ↓reduceDIte]
  exact hex.choose_spec

private def stagePairChain {d : ℕ} (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ) (k : ℕ)
    (p₀ : AffineGrassmannian d 1 × EuclideanSpace ℝ (Fin d)) :
    ℕ → AffineGrassmannian d 1 × EuclideanSpace ℝ (Fin d)
  | 0 => p₀
  | n + 1 => nextStagePair hd t s_seq (k + n) (stagePairChain hd t s_seq k p₀ n)

private lemma stagePairChain_spec {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1)
    (k : ℕ) (p₀ : AffineGrassmannian d 1 × EuclideanSpace ℝ (Fin d))
    (hp₀1 : p₀.1 ∈ stageLines d hd t s_seq k) (hp₀2 : p₀.2 ∈ stageMarks d hd t s_seq k p₀.1)
    (n : ℕ) :
    let pn := stagePairChain hd t s_seq k p₀ n
    let pn1 := stagePairChain hd t s_seq k p₀ (n + 1)
    pn.1 ∈ stageLines d hd t s_seq (k + n) ∧
      pn.2 ∈ stageMarks d hd t s_seq (k + n) pn.1 ∧
      stageParent d hd t s_seq (k + n) pn1.1 = pn.1 ∧
      dist pn1.1 pn.1 ≤ stageScale d hd t s_seq (k + n) / 8 ∧
      dist pn1.2 pn.2 ≤ stageScale d hd t s_seq (k + n) / 3 := by
  have hmem : ∀ m : ℕ,
      (stagePairChain hd t s_seq k p₀ m).1 ∈ stageLines d hd t s_seq (k + m) ∧
      (stagePairChain hd t s_seq k p₀ m).2 ∈
        stageMarks d hd t s_seq (k + m) (stagePairChain hd t s_seq k p₀ m).1 := by
    intro m
    induction m with
    | zero => simpa [stagePairChain] using ⟨hp₀1, hp₀2⟩
    | succ m ih =>
      have hsp := nextStagePair_spec hd ht0 ht_le hs_pos hs_le (k + m) ih.1 ih.2
      have heq : k + (m + 1) = k + m + 1 := by omega
      rw [heq]
      exact ⟨hsp.1, hsp.2.2.1⟩
  obtain ⟨h1, h2⟩ := hmem n
  have hsp := nextStagePair_spec hd ht0 ht_le hs_pos hs_le (k + n) h1 h2
  obtain ⟨_, hdistL, _, _⟩ := stageParent_spec hd ht0 ht_le hs_pos hs_le (k + n) hsp.1
  rw [hsp.2.1] at hdistL
  exact ⟨h1, h2, hsp.2.1, hdistL, hsp.2.2.2⟩

/-- Every stage-`k` line `L_k ∈ stageLines k` extends to a limiting line `L ∈ limitLines` with
`stageBranch L k = L_k` and `dist L L_k ≤ stageScale k / 4`. -/
theorem exists_limitLine_of_mem_stageLines {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1)
    (k : ℕ) {L_k : AffineGrassmannian d 1} (hL_k : L_k ∈ stageLines d hd t s_seq k) :
    ∃ L ∈ limitLines d hd t s_seq,
      stageBranch d hd t s_seq L k = L_k ∧ dist L L_k ≤ stageScale d hd t s_seq k / 4 := by
  obtain ⟨x_k, hx_k⟩ := (stageMarks_spec hd ht0 ht_le hs_pos hs_le k hL_k).1
  let ch := stagePairChain hd t s_seq k (L_k, x_k)
  have hch := stagePairChain_spec hd ht0 ht_le hs_pos hs_le k (L_k, x_k) hL_k hx_k
  let B : ℕ → Set (AffineGrassmannian d 1) := fun n ↦
    Metric.closedBall (ch n).1 (stageScale d hd t s_seq (k + n) / 4)
  have hB_dec : ∀ n : ℕ, B (n + 1) ⊆ B n := fun n L hLn ↦ by
    rw [Metric.mem_closedBall] at hLn ⊢
    obtain ⟨_, _, _, _, h64, _, _, _, _, _, _⟩ :=
      stageScale_spec hd ht0 ht_le hs_pos hs_le (k + n)
    have h1 : dist L (ch (n + 1)).1 ≤ stageScale d hd t s_seq (k + n + 1) / 4 := by
      simpa [B, add_assoc] using hLn
    exact (dist_triangle L (ch (n + 1)).1 (ch n).1).trans (by linarith [(hch n).2.2.2.1])
  have hB_ne : ∀ n : ℕ, (B n).Nonempty := fun n ↦ by
    obtain ⟨hη0, _, _, _, _, _, _, _, _, _, _⟩ :=
      stageScale_spec hd ht0 ht_le hs_pos hs_le (k + n)
    exact ⟨(ch n).1, Metric.mem_closedBall_self (by linarith)⟩
  have hB_comp : ∀ n : ℕ, IsCompact (B n) := fun n ↦ isCompact_closedBall _ _
  obtain ⟨L, hL_inter⟩ := (nonempty_iInter_nested_isCompact_branch B hB_dec hB_ne hB_comp).1
  have hLB : ∀ n : ℕ, L ∈ B n := Set.mem_iInter.mp hL_inter
  have hL_lim : L ∈ limitLines d hd t s_seq := by
    rw [mem_limitLines_iff]
    intro m
    rcases le_or_gt k m with hkm | hmk
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hkm
      have hLn := Metric.mem_closedBall.mp (hLB n)
      obtain ⟨hη0, _, _, _, _, _, _, _, _, _, _⟩ :=
        stageScale_spec hd ht0 ht_le hs_pos hs_le (k + n)
      rw [stageLineNhds_def, mem_iUnion₂]
      exact ⟨(ch n).1, (hch n).1, Metric.mem_closedBall.mpr (by linarith)⟩
    · have hk_nhd : L ∈ stageLineNhds d hd t s_seq k := by
        have hL0 : dist L L_k ≤ stageScale d hd t s_seq k / 4 := by
          simpa [B, ch, stagePairChain] using Metric.mem_closedBall.mp (hLB 0)
        obtain ⟨hη0, _, _, _, _, _, _, _, _, _, _⟩ :=
          stageScale_spec hd ht0 ht_le hs_pos hs_le k
        rw [stageLineNhds_def, mem_iUnion₂]
        exact ⟨L_k, hL_k, Metric.mem_closedBall.mpr (by linarith)⟩
      have hsub : ∀ a j : ℕ,
          stageLineNhds d hd t s_seq (a + j) ⊆ stageLineNhds d hd t s_seq a := fun a j ↦ by
        induction j with
        | zero => simp
        | succ j ihj =>
          exact (stageLineNhds_succ_subset hd ht0 ht_le hs_pos hs_le (a + j)).trans ihj
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmk.le
      exact hsub m j hk_nhd
  have hdist0 : dist L L_k ≤ stageScale d hd t s_seq k / 4 := by
    simpa [B, ch, stagePairChain] using Metric.mem_closedBall.mp (hLB 0)
  have hbr_eq : stageBranch d hd t s_seq L k = L_k := by
    have huniq := (stageBranch_spec hd ht0 ht_le hs_pos hs_le hL_lim k).2.2.1 L_k hL_k
    obtain ⟨hη0, _, _, _, _, _, _, _, _, _, _⟩ := stageScale_spec hd ht0 ht_le hs_pos hs_le k
    exact (huniq (hdist0.trans (by linarith))).symm
  exact ⟨L, hL_lim, hbr_eq, hdist0⟩

/-- Every mark `x_k ∈ stageMarks k L_k` extends to a limiting point `x ∈ limitSet` within
`stageScale k / 2`. -/
theorem exists_mem_limitSet_of_mem_stageMarks {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1)
    (k : ℕ) {L_k : AffineGrassmannian d 1} (hL_k : L_k ∈ stageLines d hd t s_seq k)
    {x_k : EuclideanSpace ℝ (Fin d)} (hx_k : x_k ∈ stageMarks d hd t s_seq k L_k) :
    ∃ x ∈ limitSet d hd t s_seq, dist x x_k ≤ stageScale d hd t s_seq k / 2 := by
  let ch := stagePairChain hd t s_seq k (L_k, x_k)
  have hch := stagePairChain_spec hd ht0 ht_le hs_pos hs_le k (L_k, x_k) hL_k hx_k
  let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦
    Metric.closedBall (ch n).2 (stageScale d hd t s_seq (k + n) / 2)
  have hB_dec : ∀ n : ℕ, B (n + 1) ⊆ B n := fun n z hz ↦ by
    rw [Metric.mem_closedBall] at hz ⊢
    obtain ⟨_, _, _, _, h64, _, _, _, _, _, _⟩ :=
      stageScale_spec hd ht0 ht_le hs_pos hs_le (k + n)
    have h1 : dist z (ch (n + 1)).2 ≤ stageScale d hd t s_seq (k + n + 1) / 2 := by
      simpa [B, add_assoc] using hz
    exact (dist_triangle z (ch (n + 1)).2 (ch n).2).trans (by linarith [(hch n).2.2.2.2])
  have hB_ne : ∀ n : ℕ, (B n).Nonempty := fun n ↦ by
    obtain ⟨hη0, _, _, _, _, _, _, _, _, _, _⟩ :=
      stageScale_spec hd ht0 ht_le hs_pos hs_le (k + n)
    exact ⟨(ch n).2, Metric.mem_closedBall_self (by linarith)⟩
  have hB_comp : ∀ n : ℕ, IsCompact (B n) := fun n ↦ isCompact_closedBall _ _
  obtain ⟨x, hx_inter⟩ := (nonempty_iInter_nested_isCompact_branch B hB_dec hB_ne hB_comp).1
  have hxB : ∀ n : ℕ, x ∈ B n := Set.mem_iInter.mp hx_inter
  have hx_lim : x ∈ limitSet d hd t s_seq := by
    rw [mem_limitSet_iff]
    intro m
    rcases le_or_gt k m with hkm | hmk
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hkm
      have hxn := Metric.mem_closedBall.mp (hxB n)
      obtain ⟨hη0, _, _, _, _, _, _, _, _, _, _⟩ :=
        stageScale_spec hd ht0 ht_le hs_pos hs_le (k + n)
      rw [stagePointNhds_def, mem_iUnion₂]
      refine ⟨(ch n).2, (mem_stageAllMarks_iff ..).mpr ⟨_, (hch n).1, (hch n).2.1⟩,
        Metric.mem_closedBall.mpr (by linarith)⟩
    · have hk_nhd : x ∈ stagePointNhds d hd t s_seq k := by
        have hx0 : dist x x_k ≤ stageScale d hd t s_seq k / 2 := by
          simpa [B, ch, stagePairChain] using Metric.mem_closedBall.mp (hxB 0)
        obtain ⟨hη0, _, _, _, _, _, _, _, _, _, _⟩ :=
          stageScale_spec hd ht0 ht_le hs_pos hs_le k
        rw [stagePointNhds_def, mem_iUnion₂]
        refine ⟨x_k, (mem_stageAllMarks_iff ..).mpr ⟨L_k, hL_k, hx_k⟩,
          Metric.mem_closedBall.mpr (by linarith)⟩
      have hsub : ∀ a j : ℕ,
          stagePointNhds d hd t s_seq (a + j) ⊆ stagePointNhds d hd t s_seq a := fun a j ↦ by
        induction j with
        | zero => simp
        | succ j ihj =>
          exact (stagePointNhds_succ_subset hd ht0 ht_le hs_pos hs_le (a + j)).trans ihj
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmk.le
      exact hsub m j hk_nhd
  exact ⟨x, hx_lim, by simpa [B, ch, stagePairChain] using Metric.mem_closedBall.mp (hxB 0)⟩

/-- Coherent branch Cantor subset `branchPointSet L ⊆ L ∩ limitSet` generated by the marked
points along the unique ancestor branch `stageBranch L k`. -/
def branchPointSet (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ)
    (L : AffineGrassmannian d 1) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋂ k : ℕ, ⋃ z ∈ stageMarks d hd t s_seq k (stageBranch d hd t s_seq L k),
    (L : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.closedBall z (3 * stageScale d hd t s_seq k)

private def branchLevelSet (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ)
    (L : AffineGrassmannian d 1) (k : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ z ∈ stageMarks d hd t s_seq k (stageBranch d hd t s_seq L k),
    (L : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.closedBall z (3 * stageScale d hd t s_seq k)

private lemma isCompact_branchLevelSet (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ)
    (L : AffineGrassmannian d 1) (k : ℕ) :
    IsCompact (branchLevelSet d hd t s_seq L k) :=
  (stageMarks d hd t s_seq k (stageBranch d hd t s_seq L k)).isCompact_biUnion fun z _ ↦
    (isCompact_closedBall z _).inter_left (isClosed_affineLine L)

private lemma branchLevelSet_succ_subset {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1)
    {L : AffineGrassmannian d 1} (hL : L ∈ limitLines d hd t s_seq) (k : ℕ) :
    branchLevelSet d hd t s_seq L (k + 1) ⊆ branchLevelSet d hd t s_seq L k := by
  intro w hw
  rw [branchLevelSet, Set.mem_iUnion₂] at hw ⊢
  rcases hw with ⟨z', hz', hwL, hwz'⟩
  have hbr_k := (stageBranch_spec hd ht0 ht_le hs_pos hs_le hL k).1
  have hbr_k1 := (stageBranch_spec hd ht0 ht_le hs_pos hs_le hL (k + 1)).1
  have hp_eq := (stageBranch_spec hd ht0 ht_le hs_pos hs_le hL k).2.2.2
  obtain ⟨hη0, hη1, hη'0, _, h64, h576, h128, _, _, _, _⟩ :=
    stageScale_spec hd ht0 ht_le hs_pos hs_le k
  have hM := stageMarks_spec hd ht0 ht_le hs_pos hs_le k hbr_k
  have hex_z : ∃ z ∈ stageMarks d hd t s_seq k (stageBranch d hd t s_seq L k),
      dist z' z ≤ stageScale d hd t s_seq k / 3 := by
    by_cases hk : Even k
    · have hchild := stageBranch_succ_mem_optionALines hd ht0 ht_le hs_pos hs_le hL hk
      have hAM := optionAMarks_spec hd ht0 ht_le hη0 hη1 hη'0 h576 h64
        hM.1 hM.2.1 hM.2.2.1 hM.2.2.2
      rw [stageMarks_succ_even d hd t s_seq hk hbr_k1, hp_eq] at hz'
      obtain ⟨z, hz, hdist⟩ := (hAM.1 _ hchild).2.2.2.2.2.1 z' hz'
      have hrA_le := optionARadius_le_of_le_one hd ht_le hη0 hη'0 (by linarith)
      exact ⟨z, hz, hdist.trans (by linarith)⟩
    · have hodd : Odd k := Nat.not_even_iff_odd.mp hk
      have hbr_eq := stageBranch_succ_odd hd ht0 ht_le hs_pos hs_le hL hodd
      rw [hbr_eq, stageMarks_succ_odd d hd t s_seq hodd hbr_k] at hz'
      have hBM := optionBMarks_spec (hs_pos k) (hs_le k) hη0 hη1 hη'0 h128
        hM.1 hM.2.1 hM.2.2.1 hM.2.2.2
      obtain ⟨z, hz, h1, h2, h3⟩ := hBM.2.2.2.1 z' hz'
      exact ⟨z, hz, h1.trans (h2.trans h3)⟩
  rcases hex_z with ⟨z, hz, hdist⟩
  refine ⟨z, hz, hwL, Metric.mem_closedBall.mpr ?_⟩
  have hwz'_le := Metric.mem_closedBall.mp hwz'
  exact (dist_triangle w z' z).trans (by linarith)

private lemma branchNextMark {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1)
    {L : AffineGrassmannian d 1} (hL : L ∈ limitLines d hd t s_seq)
    (m : ℕ) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ stageMarks d hd t s_seq m (stageBranch d hd t s_seq L m)) :
    ∃ z' ∈ stageMarks d hd t s_seq (m + 1) (stageBranch d hd t s_seq L (m + 1)),
      dist z' z ≤ stageScale d hd t s_seq m / 3 := by
  have hbr_m := (stageBranch_spec hd ht0 ht_le hs_pos hs_le hL m).1
  have hbr_m1 := (stageBranch_spec hd ht0 ht_le hs_pos hs_le hL (m + 1)).1
  have hp_eq := (stageBranch_spec hd ht0 ht_le hs_pos hs_le hL m).2.2.2
  obtain ⟨hη0, hη1, hη'0, _, h64, h576, h128, _, _, _, _⟩ :=
    stageScale_spec hd ht0 ht_le hs_pos hs_le m
  have hM := stageMarks_spec hd ht0 ht_le hs_pos hs_le m hbr_m
  by_cases hm : Even m
  · have hchild := stageBranch_succ_mem_optionALines hd ht0 ht_le hs_pos hs_le hL hm
    have hAM := optionAMarks_spec hd ht0 ht_le hη0 hη1 hη'0 h576 h64
      hM.1 hM.2.1 hM.2.2.1 hM.2.2.2
    obtain ⟨z', hz', hdist⟩ := (hAM.1 _ hchild).2.2.2.2.2.2 z hz
    have hz'_mem : z' ∈ stageMarks d hd t s_seq (m + 1) (stageBranch d hd t s_seq L (m + 1)) := by
      rw [stageMarks_succ_even d hd t s_seq hm hbr_m1, hp_eq]
      exact hz'
    have hrA_le := optionARadius_le_of_le_one hd ht_le hη0 hη'0 (by linarith)
    exact ⟨z', hz'_mem, hdist.trans (by linarith)⟩
  · have hodd : Odd m := Nat.not_even_iff_odd.mp hm
    have hbr_eq := stageBranch_succ_odd hd ht0 ht_le hs_pos hs_le hL hodd
    have hBM := optionBMarksForPoint_spec (hs_pos m) (hs_le m) hη0 hη1 hη'0 h128
      (hM.2.1 z hz) (hM.2.2.2 z hz)
    obtain ⟨z', hz'⟩ := hBM.2.1
    have hz'_B : z' ∈ optionBMarks (s_seq m) (stageScale d hd t s_seq m)
        (stageScale d hd t s_seq (m + 1)) (stageBranch d hd t s_seq L m)
        (stageMarks d hd t s_seq m (stageBranch d hd t s_seq L m)) :=
      optionBMarksForPoint_subset_optionBMarks _ _ _ _ hz hz'
    have hz'_mem : z' ∈ stageMarks d hd t s_seq (m + 1) (stageBranch d hd t s_seq L (m + 1)) := by
      rwa [hbr_eq, stageMarks_succ_odd d hd t s_seq hodd hbr_m]
    have hdx := hBM.2.2.2.1 z' hz'
    exact ⟨z', hz'_mem, hdx.1.trans (hdx.2.1.trans hdx.2.2)⟩

private def branchMarkStep {d : ℕ} (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ)
    (L : AffineGrassmannian d 1) (m : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ z' ∈ stageMarks d hd t s_seq (m + 1) (stageBranch d hd t s_seq L (m + 1)),
      dist z' z ≤ stageScale d hd t s_seq m / 3 then h.choose else z

private lemma branchMarkStep_spec {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1)
    {L : AffineGrassmannian d 1} (hL : L ∈ limitLines d hd t s_seq)
    (m : ℕ) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ stageMarks d hd t s_seq m (stageBranch d hd t s_seq L m)) :
    branchMarkStep hd t s_seq L m z ∈
        stageMarks d hd t s_seq (m + 1) (stageBranch d hd t s_seq L (m + 1)) ∧
      dist (branchMarkStep hd t s_seq L m z) z ≤ stageScale d hd t s_seq m / 3 := by
  classical
  have hex := branchNextMark hd ht0 ht_le hs_pos hs_le hL m hz
  dsimp [branchMarkStep]
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec

private def branchMarkChain {d : ℕ} (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ)
    (L : AffineGrassmannian d 1) (k : ℕ) (z₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => z₀
  | n + 1 => branchMarkStep hd t s_seq L (k + n) (branchMarkChain hd t s_seq L k z₀ n)

/-- `branchPointSet L` is contained in `L ∩ limitSet`. -/
theorem branchPointSet_subset_inter {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1)
    {L : AffineGrassmannian d 1} (hL : L ∈ limitLines d hd t s_seq) :
    branchPointSet d hd t s_seq L ⊆
      (L : Set (EuclideanSpace ℝ (Fin d))) ∩ limitSet d hd t s_seq := by
  intro x hx
  have hlev : ∀ k : ℕ, x ∈ branchLevelSet d hd t s_seq L k := Set.mem_iInter.mp hx
  refine ⟨?_, (mem_limitSet_iff ..).mpr fun k ↦ ?_⟩
  · rcases Set.mem_iUnion₂.mp (hlev 0) with ⟨_, _, hxL, _⟩
    exact hxL
  · rcases Set.mem_iUnion₂.mp (hlev k) with ⟨z, hz, _, hxz⟩
    have hbr_mem := (stageBranch_spec hd ht0 ht_le hs_pos hs_le hL k).1
    obtain ⟨hη0, _, _, _, _, _, _, _, _, _, _⟩ := stageScale_spec hd ht0 ht_le hs_pos hs_le k
    rw [stagePointNhds_def, Set.mem_iUnion₂]
    exact ⟨z, (mem_stageAllMarks_iff ..).mpr ⟨_, hbr_mem, hz⟩,
      Metric.closedBall_subset_closedBall (by linarith) hxz⟩

/-- `branchPointSet L` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_branchPointSet (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (s_seq : ℕ → ℝ)
    (L : AffineGrassmannian d 1) :
    IsCompact (branchPointSet d hd t s_seq L) :=
  (isCompact_branchLevelSet d hd t s_seq L 0).of_isClosed_subset
    (isClosed_iInter fun k ↦ (isCompact_branchLevelSet d hd t s_seq L k).isClosed)
    (iInter_subset (branchLevelSet d hd t s_seq L) 0)

/-- Every mark `z_k ∈ stageMarks k (stageBranch L k)` extends to a point `x ∈ branchPointSet L`
within `3 * stageScale k`. -/
theorem exists_mem_branchPointSet_of_mem_stageMarks {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1)
    {L : AffineGrassmannian d 1} (hL : L ∈ limitLines d hd t s_seq)
    (k : ℕ) {z_k : EuclideanSpace ℝ (Fin d)}
    (hz_k : z_k ∈ stageMarks d hd t s_seq k (stageBranch d hd t s_seq L k)) :
    ∃ x ∈ branchPointSet d hd t s_seq L, dist x z_k ≤ 3 * stageScale d hd t s_seq k := by
  let zch := branchMarkChain hd t s_seq L k z_k
  have hzch_spec : ∀ n : ℕ,
      zch n ∈ stageMarks d hd t s_seq (k + n) (stageBranch d hd t s_seq L (k + n)) ∧
      dist (zch (n + 1)) (zch n) ≤ stageScale d hd t s_seq (k + n) / 3 := by
    have hmem : ∀ n : ℕ,
        zch n ∈ stageMarks d hd t s_seq (k + n) (stageBranch d hd t s_seq L (k + n)) := by
      intro n
      induction n with
      | zero => simpa [zch, branchMarkChain] using hz_k
      | succ n ih =>
        have hsp := branchMarkStep_spec hd ht0 ht_le hs_pos hs_le hL (k + n) ih
        have heq : k + (n + 1) = k + n + 1 := by omega
        rw [heq]
        exact hsp.1
    intro n
    have hsp := branchMarkStep_spec hd ht0 ht_le hs_pos hs_le hL (k + n) (hmem n)
    exact ⟨hmem n, hsp.2⟩
  let S : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦
    (L : Set (EuclideanSpace ℝ (Fin d))) ∩
      Metric.closedBall (zch n) (3 * stageScale d hd t s_seq (k + n))
  have hS_dec : ∀ n : ℕ, S (n + 1) ⊆ S n := fun n w ⟨hwL, hwz⟩ ↦ by
    refine ⟨hwL, Metric.mem_closedBall.mpr ?_⟩
    obtain ⟨_, _, _, _, h64, _, _, _, _, _, _⟩ :=
      stageScale_spec hd ht0 ht_le hs_pos hs_le (k + n)
    have h1 : dist w (zch (n + 1)) ≤ 3 * stageScale d hd t s_seq (k + n + 1) := by
      simpa [add_assoc] using Metric.mem_closedBall.mp hwz
    exact (dist_triangle w (zch (n + 1)) (zch n)).trans (by linarith [(hzch_spec n).2])
  have hS_ne : ∀ n : ℕ, (S n).Nonempty := fun n ↦ by
    have hbr := stageBranch_spec hd ht0 ht_le hs_pos hs_le hL (k + n)
    have hM := stageMarks_spec hd ht0 ht_le hs_pos hs_le (k + n) hbr.1
    obtain ⟨hη0, _, _, _, _, _, _, _, _, _, _⟩ :=
      stageScale_spec hd ht0 ht_le hs_pos hs_le (k + n)
    have hzL' := hM.2.1 (zch n) (hzch_spec n).1
    have hzn := hM.2.2.2 (zch n) (hzch_spec n).1
    obtain ⟨y, hyL, hy_norm⟩ := exists_mem_ball_of_dist_affineGrassmannian_le hzL' hbr.2.1
    have hmax : max ‖zch n‖ 1 ≤ 2 := max_le (by linarith) (by norm_num)
    refine ⟨y, hyL, Metric.mem_closedBall.mpr ?_⟩
    rw [dist_eq_norm]
    exact hy_norm.trans ((mul_le_mul_of_nonneg_right hmax (by positivity)).trans (by linarith))
  have hS_comp : ∀ n : ℕ, IsCompact (S n) := fun n ↦
    (isCompact_closedBall _ _).inter_left (isClosed_affineLine L)
  obtain ⟨x, hx_inter⟩ := (nonempty_iInter_nested_isCompact_branch S hS_dec hS_ne hS_comp).1
  have hxS : ∀ n : ℕ, x ∈ S n := Set.mem_iInter.mp hx_inter
  have hx_lev : ∀ m : ℕ, x ∈ branchLevelSet d hd t s_seq L m := fun m ↦ by
    rcases le_or_gt k m with hkm | hmk
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hkm
      rw [branchLevelSet, Set.mem_iUnion₂]
      exact ⟨zch n, (hzch_spec n).1, hxS n⟩
    · have hk_lev : x ∈ branchLevelSet d hd t s_seq L k := by
        rw [branchLevelSet, Set.mem_iUnion₂]
        exact ⟨z_k, hz_k, by simpa [S, zch, branchMarkChain] using hxS 0⟩
      have hsub : ∀ a j : ℕ,
          branchLevelSet d hd t s_seq L (a + j) ⊆ branchLevelSet d hd t s_seq L a := fun a j ↦ by
        induction j with
        | zero => simp
        | succ j ihj =>
          exact (branchLevelSet_succ_subset hd ht0 ht_le hs_pos hs_le hL (a + j)).trans ihj
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmk.le
      exact hsub m j hk_lev
  refine ⟨x, Set.mem_iInter.mpr hx_lev, ?_⟩
  simpa [S, zch, branchMarkChain] using Metric.mem_closedBall.mp (hxS 0).2

/-- `branchPointSet L` is nonempty for every `L ∈ limitLines`. -/
theorem branchPointSet_nonempty {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht0 : 0 < t) (ht_le : t ≤ 2 * ((d - 1 : ℕ) : ℝ))
    {s_seq : ℕ → ℝ} (hs_pos : ∀ k, 0 < s_seq k) (hs_le : ∀ k, s_seq k ≤ 1)
    {L : AffineGrassmannian d 1} (hL : L ∈ limitLines d hd t s_seq) :
    (branchPointSet d hd t s_seq L).Nonempty := by
  have hbr0 := (stageBranch_spec hd ht0 ht_le hs_pos hs_le hL 0).1
  obtain ⟨z₀, hz₀⟩ := (stageMarks_spec hd ht0 ht_le hs_pos hs_le 0 hbr0).1
  obtain ⟨x, hx, _⟩ :=
    exists_mem_branchPointSet_of_mem_stageMarks hd ht0 ht_le hs_pos hs_le hL 0 hz₀
  exact ⟨x, hx⟩

/-- For any `x ∈ branchPointSet L` and any stage `k`, there is a mark
`z ∈ stageMarks k (stageBranch L k)` within `3 * stageScale k` of `x`. -/
theorem exists_mem_stageMarks_near_mem_branchPointSet (d : ℕ) (hd : 2 ≤ d) (t : ℝ)
    (s_seq : ℕ → ℝ) {L : AffineGrassmannian d 1}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ branchPointSet d hd t s_seq L) (k : ℕ) :
    ∃ z ∈ stageMarks d hd t s_seq k (stageBranch d hd t s_seq L k),
      dist x z ≤ 3 * stageScale d hd t s_seq k := by
  have hk := Set.mem_iInter.mp hx k
  rcases Set.mem_iUnion₂.mp hk with ⟨z, hz, _, hxz⟩
  exact ⟨z, hz, Metric.mem_closedBall.mp hxz⟩

end LimitPointsAndCantorBranch

end

end Papers.arxiv_2409_03678
