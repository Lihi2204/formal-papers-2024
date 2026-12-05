module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Clare, Chi-Kwong Li, Edward Poon,
   Eric Swartz, "Noncommutative distances on graphs: An explicit approach via Birkhoff-James
   orthogonality", arXiv:2409.04146, https://arxiv.org/abs/2409.04146v1, DOI:
   https://doi.org/10.1016/j.geomphys.2025.105483. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04146.IrreducibleMax
public import Papers.arxiv_2409_04146.PathEquiv
public import Papers.arxiv_2409_04146.ViableSystem

/-!
# Main Path-Graph Theorems: Viable Maximum, Guaranteed-Best Criterion, and Unweighted Paths

Formalizes Theorem `\ref{thm:maxatviabledecomp}`, Proposition `\ref{prop:guaranteedbest}`,
Corollary `\ref{cor:guaranteedbest}`, and Corollary `\ref{cor:standardpath}` from
Clare--Li--Poon--Swartz (`arXiv:2409.04146v1`, Section 3).

## Main declarations

- `Papers.arxiv_2409_04146.l2_opNorm_pathTMatrix_eq_one_of_isViable`,
  `Papers.arxiv_2409_04146.isViable_of_maximizer`,
  `Papers.arxiv_2409_04146.thm_maxatviabledecomp`,
  `Papers.arxiv_2409_04146.thm_maxatviabledecomp_sum`,
  `Papers.arxiv_2409_04146.thm_maxatviabledecomp_sSup`
- `Papers.arxiv_2409_04146.prop_guaranteedbest`
- `Papers.arxiv_2409_04146.cor_guaranteedbest`,
  `Papers.arxiv_2409_04146.cor_guaranteedbest_iff_nonneg`,
  `Papers.arxiv_2409_04146.sum_canonicalPathZ_eq_of_isViable`
- `Papers.arxiv_2409_04146.standardPathEvenZ`, `Papers.arxiv_2409_04146.standardPathOddZ`,
  `Papers.arxiv_2409_04146.cor_standardpath_even`,
  `Papers.arxiv_2409_04146.cor_standardpath_odd`,
  `Papers.arxiv_2409_04146.cor_standardpath`

## Source correspondence

Corresponds to `NC_distance_arxiv_v1.tex` (`arXiv:2409.04146v1`),
Section `\label{sect:path}` (L456--513, L743--815).

## Formalization Notes

- In `\label{cor:standardpath}` (L806), the odd case `n = 2k - 1` implicitly requires `k ≥ 2`
  (since `n ≥ 2` and the formula divides by `k - 1`), and both items are labeled `(i)`.
-/

public section

open Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2409_04146

/-! ### 1. Theorem `\ref{thm:maxatviabledecomp}`: Viable Decomposition Maximum -/

section MaxAtViableDecomp

private lemma l2_opNorm_pathTMatrix_congr {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {f₁ u₁ : Fin (m₁ - 1) → ℝ} {f₂ u₂ : Fin (m₂ - 1) → ℝ}
    (hf : ∀ i : Fin (m₁ - 1), f₁ i = f₂ ⟨i.1, by omega⟩)
    (hu : ∀ i : Fin (m₁ - 1), u₁ i = u₂ ⟨i.1, by omega⟩) :
    ‖pathTMatrix m₁ f₁ u₁‖ = ‖pathTMatrix m₂ f₂ u₂‖ := by
  subst hm; rw [show f₁ = f₂ from funext hf, show u₁ = u₂ from funext hu]

private def spliceBlock {n : ℕ} (z : Fin (n - 1) → ℝ) (p q : ℕ)
    (u : Fin (q - p + 1) → ℝ) : Fin (n - 1) → ℝ :=
  fun i ↦ if h : p ≤ i.1 ∧ i.1 ≤ q then u ⟨i.1 - p, by omega⟩ else z i

private lemma spliceBlock_nonneg {n p q : ℕ} {z : Fin (n - 1) → ℝ}
    {u : Fin (q - p + 1) → ℝ} (hz : ∀ i, 0 ≤ z i) (hu : ∀ j, 0 ≤ u j) (i : Fin (n - 1)) :
    0 ≤ spliceBlock z p q u i := by
  dsimp only [spliceBlock]; split_ifs <;> [exact hu _; exact hz i]

private lemma sum_spliceBlock {n p q : ℕ} (hpq : p ≤ q) (hqn : q < n - 1)
    (z : Fin (n - 1) → ℝ) (u : Fin (q - p + 1) → ℝ) :
    ∑ i : Fin (n - 1), spliceBlock z p q u i =
      (∑ i : Fin (n - 1), z i) - (∑ j : Fin (q - p + 1), blockSubvec z p q hpq hqn j) +
        ∑ j : Fin (q - p + 1), u j := by
  have hdiff : ∑ i : Fin (n - 1), (spliceBlock z p q u i - z i) =
      ∑ j : Fin (q - p + 1), (u j - blockSubvec z p q hpq hqn j) := by
    rw [← Finset.sum_filter_of_ne (p := fun i : Fin (n - 1) ↦ p ≤ i.1 ∧ i.1 ≤ q)
      (fun i _ hi ↦ by
        by_contra hnot; exact hi (by simp only [spliceBlock, hnot, ↓reduceDIte, sub_self]))]
    refine Finset.sum_bij (fun i hi ↦ ⟨i.1 - p, by have := (Finset.mem_filter.mp hi).2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ h₁ _ h₂ heq ↦ Fin.ext (by
        have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2
        have := congrArg Fin.val heq; dsimp at this; omega))
      (fun j _ ↦ ⟨⟨p + j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := j.2; dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
      (fun i hi ↦ by
        have h := (Finset.mem_filter.mp hi).2
        simp only [spliceBlock, h, and_self, ↓reduceDIte, blockSubvec_apply]
        congr 2; exact Fin.ext (by dsimp; omega))
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hdiff; linarith

private lemma l2_opNorm_spliceBlock_le_one {n p q : ℕ} (hpq : p ≤ q) (hqn : q < n - 1)
    {d z : Fin (n - 1) → ℝ} (hz : ‖pathTMatrix n d z‖ ≤ 1)
    (hL : 0 < p → ∀ hp : p - 1 < n - 1, z ⟨p - 1, hp⟩ = 0)
    (hR : ∀ hq : q + 1 < n - 1, z ⟨q + 1, hq⟩ = 0)
    {u : Fin (q - p + 1) → ℝ}
    (hu : ‖pathTMatrix (q - p + 2) (blockWeights d p q hpq hqn) u‖ ≤ 1) :
    ‖pathTMatrix n d (spliceBlock z p q u)‖ ≤ 1 := by
  let z' := spliceBlock z p q u
  rw [l2_opNorm_pathTMatrix_le_one_iff_blocks]; intro a b hab hbn hr
  obtain ⟨_, _, hr_nz, hr_L, hr_R⟩ := (isNonzeroRun_iff z' a b).mp hr
  have hz'L : 0 < p → ∀ hp : p - 1 < n - 1, z' ⟨p - 1, hp⟩ = 0 := fun hp0 hp ↦ by
    simp only [z', spliceBlock, show ¬ (p ≤ p - 1 ∧ p - 1 ≤ q) by omega, ↓reduceDIte]
    exact hL hp0 hp
  have hz'R : ∀ hq : q + 1 < n - 1, z' ⟨q + 1, hq⟩ = 0 := fun hq ↦ by
    simp only [z', spliceBlock, show ¬ (p ≤ q + 1 ∧ q + 1 ≤ q) by omega, ↓reduceDIte]
    exact hR hq
  by_cases hin : p ≤ a ∧ b ≤ q
  · have hr' : IsNonzeroRun (n := q - p + 2) u (a - p) (b - p) :=
      (isNonzeroRun_iff (n := q - p + 2) u (a - p) (b - p)).mpr
        ⟨by omega, by omega, fun i _ _ ↦ by
            have hnz := hr_nz ⟨p + i.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
            simp only [z', spliceBlock, show p ≤ p + i.1 ∧ p + i.1 ≤ q by have := i.2; omega] at hnz
            exact (congrArg u (Fin.ext (by dsimp; omega))).trans_ne hnz,
          fun _ _ ↦ by
            have h0 := hr_L (by omega) (by omega)
            simp only [z', spliceBlock, show p ≤ a - 1 ∧ a - 1 ≤ q by omega] at h0
            exact (congrArg u (Fin.ext (by dsimp; omega))).trans h0,
          fun _ ↦ by
            have h0 := hr_R (by omega)
            simp only [z', spliceBlock, show p ≤ b + 1 ∧ b + 1 ≤ q by omega] at h0
            exact (congrArg u (Fin.ext (by dsimp; omega))).trans h0⟩
    have hcongr : ‖blockTMatrix d z' a b hab hbn‖ =
        ‖blockTMatrix (n := q - p + 2) (blockWeights d p q hpq hqn) u (a - p) (b - p)
          (by omega) (by omega)‖ := by
      rw [blockTMatrix_def, blockTMatrix_def]
      refine l2_opNorm_pathTMatrix_congr (by omega)
        (fun i ↦ by simp only [blockWeights_apply]; exact congrArg d (Fin.ext (by dsimp; omega)))
        (fun i ↦ by
          simp only [blockSubvec_apply, z', spliceBlock,
            show p ≤ a + i.1 ∧ a + i.1 ≤ q by have := i.2; omega]
          exact congrArg u (Fin.ext (by dsimp; omega)))
    exact hcongr.trans_le
      ((l2_opNorm_blockTMatrix_le (n := q - p + 2) _ u (by omega) (by omega) hr').trans hu)
  · have hstrict : b + 1 < p ∨ q + 1 < a := by
      by_cases hap : a < p
      · left; by_contra hge
        exact hr_nz ⟨p - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          (hz'L (by omega) (by omega))
      · right; by_contra hle
        exact hr_nz ⟨q + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (hz'R (by omega))
    have hout : ∀ i : Fin (n - 1), ¬ (p ≤ i.1 ∧ i.1 ≤ q) → z' i = z i := fun i hi ↦ by
      simp only [z', spliceBlock, hi, ↓reduceDIte]
    have hrz : IsNonzeroRun z a b := (isNonzeroRun_iff z a b).mpr
      ⟨hab, hbn, fun i h1 h2 ↦ by rw [← hout i (by omega)]; exact hr_nz i h1 h2,
        fun ha0 ha ↦ by rw [← hout ⟨a - 1, ha⟩ (by dsimp; omega)]; exact hr_L ha0 ha,
        fun hb ↦ by rw [← hout ⟨b + 1, hb⟩ (by dsimp; omega)]; exact hr_R hb⟩
    have hsub : blockSubvec z' a b hab hbn = blockSubvec z a b hab hbn := funext fun i ↦ by
      simp only [blockSubvec_apply]; exact hout ⟨a + i.1, by omega⟩ (by have := i.2; dsimp; omega)
    rw [blockTMatrix_def, hsub, ← blockTMatrix_def]
    exact (l2_opNorm_blockTMatrix_le d z hab hbn hrz).trans hz

private lemma not_right_double_zero_of_maximizer {n a b : ℕ} {d z : Fin (n - 1) → ℝ}
    (hd : ∀ i, 0 < d i) (hz_nn : ∀ i, 0 ≤ z i) (hz_norm : ‖pathTMatrix n d z‖ ≤ 1)
    (hmax : ∀ w : Fin (n - 1) → ℝ, (∀ i, 0 ≤ w i) → ‖pathTMatrix n d w‖ ≤ 1 →
      ∑ i, w i ≤ ∑ i, z i)
    (hr : IsNonzeroRun z a b) (hb1 : b + 1 < n - 1)
    (hright : ∀ h2 : b + 2 < n - 1, z ⟨b + 2, h2⟩ = 0) : False := by
  obtain ⟨hab, hbn, hr_nz, hr_L, hr_R⟩ := (isNonzeroRun_iff z a b).mp hr
  let q := b + 1; let m := q - a + 1
  let f : Fin m → ℝ := blockWeights d a q (by omega) hb1
  let u0 : Fin (m - 1) → ℝ := fun i ↦ z ⟨a + i.1, by omega⟩
  have hB : ‖pathLMatrix m (fun i ↦ f ⟨i.1, by omega⟩) u0‖ ≤ 1 := by
    rw [l2_opNorm_pathLMatrix_eq_l2_opNorm_pathTMatrix]
    have hcongr : ‖pathTMatrix m (fun i ↦ f ⟨i.1, by omega⟩) u0‖ =
        ‖blockTMatrix d z a b hab hbn‖ := by
      rw [blockTMatrix_def]
      refine l2_opNorm_pathTMatrix_congr (by omega)
        (fun i ↦ by simp only [f, blockWeights_apply])
        (fun i ↦ by simp only [u0, blockSubvec_apply])
    exact hcongr.trans_le ((l2_opNorm_blockTMatrix_le d z hab hbn hr).trans hz_norm)
  obtain ⟨w, hw_pos, hw_norm, hw_sum⟩ := exists_strictly_larger_sum_of_right_zero (m := m)
    (by omega)
    (fun i ↦ by rw [show f i = d ⟨a + i.1, by omega⟩ from blockWeights_apply ..]; exact hd _)
    (fun i ↦ lt_of_le_of_ne (hz_nn _)
      (hr_nz ⟨a + i.1, by omega⟩ (by dsimp; omega) (by have := i.2; dsimp; omega)).symm) hB
  have hw_T : ‖pathTMatrix (q - a + 2) f w‖ ≤ 1 := by
    rwa [← l2_opNorm_pathLMatrix_eq_l2_opNorm_pathTMatrix]
  have hsum_blk : ∑ j : Fin m, blockSubvec z a q (by omega) hb1 j = ∑ i : Fin (m - 1), u0 i := by
    let e : Fin ((m - 1) + 1) ≃ Fin m := finCongr (by omega)
    rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
    have hlast : blockSubvec z a q (by omega) hb1 (e (Fin.last (m - 1))) = 0 := by
      rw [blockSubvec_apply]
      exact (congrArg z (Fin.ext (by simp [e, m, q]; omega))).trans (hr_R hb1)
    rw [hlast, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [blockSubvec_apply]; exact congrArg z (Fin.ext (by simp [e]))
  have hz'_norm := l2_opNorm_spliceBlock_le_one (by omega) hb1 hz_norm hr_L hright hw_T
  linarith [hmax _ (spliceBlock_nonneg hz_nn fun i ↦ (hw_pos i).le) hz'_norm,
    sum_spliceBlock (by omega) hb1 z w]

/-- **Norm-one property of viable vectors** (Theorem `\ref{thm:maxatviabledecomp}`, part (ii)):
for `2 ≤ n` and positive `d`, every viable vector `z` satisfies `‖pathTMatrix n d z‖ = 1`. -/
theorem l2_opNorm_pathTMatrix_eq_one_of_isViable {n : ℕ} (hn : 2 ≤ n)
    {d z : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i) (hz : IsViable d z) :
    ‖pathTMatrix n d z‖ = 1 := by
  obtain ⟨hz_nn, hz_no, hz_sys⟩ := (isViable_iff d z).mp hz
  have hblk : ∀ a b (hab : a ≤ b) (hbn : b < n - 1), IsNonzeroRun z a b →
      ‖blockTMatrix d z a b hab hbn‖ = 1 := fun a b hab hbn hr ↦ by
    obtain ⟨_, _, hr_nz, _, _⟩ := (isNonzeroRun_iff z a b).mp hr
    have hd' : ∀ i : Fin (b - a + 1), 0 < blockWeights d a b hab hbn i := fun i ↦ by
      rw [blockWeights_apply]; exact hd _
    have hz' : ∀ i : Fin (b - a + 1), 0 < blockSubvec z a b hab hbn i := fun i ↦ by
      rw [blockSubvec_apply]
      exact lt_of_le_of_ne (hz_nn _)
        (hr_nz ⟨a + i.1, by omega⟩ (by dsimp; omega) (by have := i.2; dsimp; omega)).symm
    have hsys := hz_sys a b hab hbn hr; rw [blockTMatrix_def] at hsys ⊢
    exact l2_opNorm_pathTMatrix_eq_one_of_pos_singular_pair (n := b - a + 2) (by omega) hd' hz'
      (pathUnitX_pos (by omega) hd') (pathUnitY_pos (by omega) hd') hsys.1 hsys.2
  refine le_antisymm (l2_opNorm_pathTMatrix_le_of_forall_blocks d z zero_le_one fun a b hab hbn hr ↦
    (hblk a b hab hbn hr).le) ?_
  obtain ⟨a, b, hr, _, _⟩ :=
    exists_isNonzeroRun_of_ne_zero (((hasNoIsolatedZero_iff z).mp hz_no).1 (by omega))
  obtain ⟨hab, hbn, _, _, _⟩ := (isNonzeroRun_iff z a b).mp hr
  exact (hblk a b hab hbn hr).symm.trans_le (l2_opNorm_blockTMatrix_le d z hab hbn hr)

/-- **Maximizers are viable** (Theorem `\ref{thm:maxatviabledecomp}`, part (i)): if `2 ≤ n`,
`d > 0`, and a nonnegative `z` with `‖pathTMatrix n d z‖ = 1` maximizes `∑ i, w i` among all
nonnegative `w` with `‖pathTMatrix n d w‖ ≤ 1`, then `z` is viable. -/
theorem isViable_of_maximizer {n : ℕ} (hn : 2 ≤ n) {d z : Fin (n - 1) → ℝ}
    (hd : ∀ i, 0 < d i) (hz_nn : ∀ i, 0 ≤ z i) (hz_norm : ‖pathTMatrix n d z‖ = 1)
    (hmax : ∀ w : Fin (n - 1) → ℝ, (∀ i, 0 ≤ w i) → ‖pathTMatrix n d w‖ ≤ 1 →
      ∑ i, w i ≤ ∑ i, z i) :
    IsViable d z := by
  classical
  have hex_nz : ∃ i : Fin (n - 1), z i ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : pathTMatrix n d z = 0 := by
      rw [show z = (0 : ℝ) • z by ext i; simp [hall i], pathTMatrix_smul, zero_smul]
    simp [h0] at hz_norm
  let S : Finset (Fin (n - 1)) := Finset.univ.filter (fun i ↦ z i ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hex_nz; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hz0 : ∀ h0 : 0 < n - 1, z ⟨0, h0⟩ ≠ 0 := fun h0 hz0 ↦ by
    let aFin := S.min' hS
    have ha_nz : z aFin ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have ha_min : ∀ j : Fin (n - 1), j.1 < aFin.1 → z j = 0 := fun j hj ↦ by
      by_contra hnz
      exact absurd (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnz⟩))
        (not_le.mpr hj)
    have ha_pos : 0 < aFin.1 := Nat.pos_of_ne_zero fun h ↦
      ha_nz ((show aFin = ⟨0, h0⟩ from Fin.ext h) ▸ hz0)
    obtain ⟨a', b, hr, ha'1, _⟩ := exists_isNonzeroRun_of_ne_zero ha_nz
    obtain ⟨ha'b, hbn, hr_nz, hr_L, hr_R⟩ := (isNonzeroRun_iff z a' b).mp hr
    obtain rfl : a' = aFin.1 := le_antisymm ha'1 (by
      by_contra hlt; exact hr_nz ⟨a', by omega⟩ (by dsimp; omega) (by dsimp; omega)
        (ha_min ⟨a', by omega⟩ (by dsimp; omega)))
    let p := aFin.1 - 1; let m := b - p + 1
    let f : Fin m → ℝ := blockWeights d p b (by omega) hbn
    let u0 : Fin (m - 1) → ℝ := fun i ↦ z ⟨aFin.1 + i.1, by omega⟩
    have hB : ‖pathLMatrix m (fun i ↦ f ⟨i.1 + 1, by omega⟩) u0‖ ≤ 1 := by
      rw [l2_opNorm_pathLMatrix_eq_l2_opNorm_pathTMatrix]
      have hcongr : ‖pathTMatrix m (fun i ↦ f ⟨i.1 + 1, by omega⟩) u0‖ =
          ‖blockTMatrix d z aFin.1 b ha'b hbn‖ := by
        rw [blockTMatrix_def]
        refine l2_opNorm_pathTMatrix_congr (by omega)
          (fun i ↦ by
            simp only [f, blockWeights_apply]; exact congrArg d (Fin.ext (by dsimp [p]; omega)))
          (fun i ↦ by simp only [u0, blockSubvec_apply])
      exact hcongr.trans_le ((l2_opNorm_blockTMatrix_le d z ha'b hbn hr).trans hz_norm.le)
    obtain ⟨w, hw_pos, hw_norm, hw_sum⟩ := exists_strictly_larger_sum_of_left_zero (m := m)
      (by omega)
      (fun i ↦ by rw [show f i = d ⟨p + i.1, by omega⟩ from blockWeights_apply ..]; exact hd _)
      (fun i ↦ lt_of_le_of_ne (hz_nn _)
        (hr_nz ⟨aFin.1 + i.1, by omega⟩ (by dsimp; omega) (by have := i.2; dsimp; omega)).symm) hB
    have hw_T : ‖pathTMatrix (b - p + 2) f w‖ ≤ 1 := by
      rwa [← l2_opNorm_pathLMatrix_eq_l2_opNorm_pathTMatrix]
    have hsum_blk : ∑ j : Fin m, blockSubvec z p b (by omega) hbn j = ∑ i : Fin (m - 1), u0 i := by
      let e : Fin ((m - 1) + 1) ≃ Fin m := finCongr (by omega)
      rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
      have hfirst : blockSubvec z p b (by omega) hbn (e 0) = 0 := by
        rw [blockSubvec_apply]
        exact (congrArg z (Fin.ext (by simp [e, p]))).trans (hr_L ha_pos (by omega))
      rw [hfirst, zero_add]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [blockSubvec_apply]; exact congrArg z (Fin.ext (by simp [e, p]; omega))
    have hz'_norm := l2_opNorm_spliceBlock_le_one (by omega) hbn hz_norm.le
      (fun hp0 hp ↦ ha_min ⟨p - 1, hp⟩ (by dsimp [p]; omega)) hr_R hw_T
    linarith [hmax _ (spliceBlock_nonneg hz_nn fun i ↦ (hw_pos i).le) hz'_norm,
      sum_spliceBlock (by omega) hbn z w]
  have hzend : ∀ h0 : 0 < n - 1, z ⟨n - 2, by omega⟩ ≠ 0 := fun h0 hze ↦ by
    let bFin := S.max' hS
    have hb_nz : z bFin ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    have hb_max : ∀ j : Fin (n - 1), bFin.1 < j.1 → z j = 0 := fun j hj ↦ by
      by_contra hnz
      exact absurd (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnz⟩))
        (not_le.mpr hj)
    have hb_lt : bFin.1 + 1 < n - 1 := by
      have hne : bFin.1 ≠ n - 2 := fun h ↦
        hb_nz ((show bFin = ⟨n - 2, by omega⟩ from Fin.ext h) ▸ hze)
      omega
    obtain ⟨a, b', hr, _, hb'2⟩ := exists_isNonzeroRun_of_ne_zero hb_nz
    obtain ⟨_, hb'n, hr_nz, _, _⟩ := (isNonzeroRun_iff z a b').mp hr
    obtain rfl : b' = bFin.1 := le_antisymm (by
      by_contra hgt; exact hr_nz ⟨b', hb'n⟩ (by dsimp; omega) (by dsimp; omega)
        (hb_max ⟨b', hb'n⟩ (by dsimp; omega))) hb'2
    exact not_right_double_zero_of_maximizer hd hz_nn hz_norm.le hmax hr hb_lt
      (fun h2 ↦ hb_max ⟨bFin.1 + 2, h2⟩ (by dsimp; omega))
  have hno2 : ∀ i : ℕ, (hi : i + 1 < n - 1) → z ⟨i, by omega⟩ ≠ 0 ∨ z ⟨i + 1, hi⟩ ≠ 0 := by
    intro i hi; by_contra hboth; push Not at hboth; obtain ⟨hzi, hzi1⟩ := hboth
    have hi_pos : 0 < i := Nat.pos_of_ne_zero fun h ↦ hz0 (by omega)
      ((show (⟨0, by omega⟩ : Fin (n - 1)) = (⟨i, by omega⟩ : Fin (n - 1)) from
        Fin.ext h.symm) ▸ hzi)
    let Si : Finset (Fin (n - 1)) := Finset.univ.filter (fun j ↦ j.1 < i ∧ z j ≠ 0)
    have hSi : Si.Nonempty := ⟨⟨0, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_pos, hz0 (by omega)⟩⟩
    let bFin := Si.max' hSi
    have hb_mem := (Finset.mem_filter.mp (Finset.max'_mem Si hSi)).2
    have hb_zero_mid : ∀ j : Fin (n - 1), bFin.1 < j.1 → j.1 ≤ i + 1 → z j = 0 := fun j h1 h2 ↦ by
      by_cases hlt : j.1 < i
      · by_contra hnz
        exact absurd (Finset.le_max' Si j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt, hnz⟩))
          (not_le.mpr h1)
      · rcases show j.1 = i ∨ j.1 = i + 1 by omega with hj | hj
        · exact (show j = ⟨i, by omega⟩ from Fin.ext hj) ▸ hzi
        · exact (show j = ⟨i + 1, hi⟩ from Fin.ext hj) ▸ hzi1
    obtain ⟨a, b', hr, _, hb'2⟩ := exists_isNonzeroRun_of_ne_zero hb_mem.2
    obtain ⟨_, _, hr_nz, _, _⟩ := (isNonzeroRun_iff z a b').mp hr
    obtain rfl : b' = bFin.1 := le_antisymm (by
      by_contra hgt
      exact hr_nz ⟨bFin.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        (hb_zero_mid ⟨bFin.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega))) hb'2
    exact not_right_double_zero_of_maximizer hd hz_nn hz_norm.le hmax hr (by omega)
      (fun h2 ↦ hb_zero_mid ⟨bFin.1 + 2, h2⟩ (by dsimp; omega) (by dsimp; omega))
  rw [isViable_iff]
  refine ⟨hz_nn, (hasNoIsolatedZero_iff z).mpr ⟨hz0, hzend, hno2⟩, fun a b hab hbn hr ↦ ?_⟩
  obtain ⟨_, _, hr_nz, hr_L, hr_R⟩ := (isNonzeroRun_iff z a b).mp hr
  let f := blockWeights d a b hab hbn; let u := blockSubvec z a b hab hbn
  have hf_pos : ∀ j, 0 < f j := fun j ↦ by
    rw [show f j = d ⟨a + j.1, by omega⟩ from blockWeights_apply ..]; exact hd _
  have hu_pos : ∀ j, 0 < u j := fun j ↦ by
    rw [show u j = z ⟨a + j.1, by omega⟩ from blockSubvec_apply ..]
    exact lt_of_le_of_ne (hz_nn _)
      (hr_nz ⟨a + j.1, by omega⟩ (by dsimp; omega) (by have := j.2; dsimp; omega)).symm
  have hblk_max : ∀ w : Fin (b - a + 1) → ℝ, (∀ j, 0 ≤ w j) →
      ‖pathTMatrix (b - a + 2) f w‖ ≤ 1 → ∑ j, w j ≤ ∑ j, u j := fun w hw_nn hw_norm ↦ by
    have hz'_norm := l2_opNorm_spliceBlock_le_one hab hbn hz_norm.le hr_L hr_R hw_norm
    linarith [hmax _ (spliceBlock_nonneg hz_nn hw_nn) hz'_norm, sum_spliceBlock hab hbn z w]
  have hu_norm_le : ‖pathTMatrix (b - a + 2) f u‖ ≤ 1 := by
    rw [← blockTMatrix_def]; exact (l2_opNorm_blockTMatrix_le d z hab hbn hr).trans hz_norm.le
  let j0 : Fin (b - a + 1) := ⟨0, by omega⟩
  have hu_norm_pos : 0 < ‖pathTMatrix (b - a + 2) f u‖ :=
    (mul_pos (hf_pos j0) (hu_pos j0)).trans_le
      ((le_abs_self _).trans (abs_mul_le_l2_opNorm_pathTMatrix (n := b - a + 2) f u j0))
  have hu_norm : ‖pathTMatrix (b - a + 2) f u‖ = 1 := by
    refine le_antisymm hu_norm_le ?_; by_contra! hlt
    let w := (‖pathTMatrix (b - a + 2) f u‖)⁻¹ • u
    have hw_norm : ‖pathTMatrix (b - a + 2) f w‖ = 1 := by
      rw [pathTMatrix_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_norm_pos)]
      exact inv_mul_cancel₀ hu_norm_pos.ne'
    have hle := hblk_max w (fun j ↦ mul_nonneg (inv_nonneg.mpr hu_norm_pos.le) (hu_pos j).le)
      hw_norm.le
    have hsum_u_pos : 0 < ∑ j, u j := Finset.sum_pos (fun j _ ↦ hu_pos j) ⟨j0, Finset.mem_univ j0⟩
    have hsum_w : ∑ j, w j = (‖pathTMatrix (b - a + 2) f u‖)⁻¹ * ∑ j, u j := by
      simp only [w, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    linarith [lt_mul_of_one_lt_left hsum_u_pos ((one_lt_inv₀ hu_norm_pos).mpr hlt)]
  rw [blockTMatrix_def]
  exact ⟨pathTMatrix_mulVec_pathUnitY_of_pos_maximizer (by omega) hf_pos hu_pos hu_norm
      (fun w hw1 hw2 ↦ hblk_max w hw1 hw2.le),
    pathTMatrix_transpose_mulVec_pathUnitX_of_pos_maximizer (by omega) hf_pos hu_pos hu_norm
      (fun w hw1 hw2 ↦ hblk_max w hw1 hw2.le)⟩

/-- **Viable-decomposition maximum theorem** (Theorem `\ref{thm:maxatviabledecomp}`): for `2 ≤ n`
and positive edge weights `d`, `ncDistanceReal (pathDiracMatrix n d) 0 (n - 1)` is the achieved
maximum of `viableBlockSum d z` over all viable `z : Fin (n - 1) → ℝ`. -/
theorem thm_maxatviabledecomp {n : ℕ} (hn : 2 ≤ n) {d : Fin (n - 1) → ℝ}
    (hd : ∀ i, 0 < d i) :
    IsGreatest { r : ℝ | ∃ z : Fin (n - 1) → ℝ, IsViable d z ∧ r = viableBlockSum d z }
      (ncDistanceReal (pathDiracMatrix n d) ⟨0, by omega⟩ ⟨n - 1, by omega⟩) := by
  obtain ⟨⟨z, hz_nn, hz_norm, hzeq⟩, hle_eq⟩ := lemma_equiv_norm_T hn hd
  have hle_le := (lemma_equiv_norm_T_le hn hd).2
  have hz_viable : IsViable d z := isViable_of_maximizer hn hd hz_nn hz_norm fun w hw1 hw2 ↦
    (hle_le ⟨w, hw1, hw2, rfl⟩).trans_eq hzeq
  refine ⟨⟨z, hz_viable, hzeq.trans (sum_eq_viableBlockSum_of_isViable hd hz_viable)⟩, ?_⟩
  rintro r ⟨w, hw_viable, rfl⟩
  rw [← sum_eq_viableBlockSum_of_isViable hd hw_viable]
  exact hle_eq ⟨w, ((isViable_iff d w).mp hw_viable).1,
    l2_opNorm_pathTMatrix_eq_one_of_isViable hn hd hw_viable, rfl⟩

/-- **Viable-sum maximum theorem** (Theorem `\ref{thm:maxatviabledecomp}`, sum form):
`ncDistanceReal (pathDiracMatrix n d) 0 (n - 1)` is the achieved maximum of `∑ i, z i` over all
viable `z : Fin (n - 1) → ℝ`. -/
theorem thm_maxatviabledecomp_sum {n : ℕ} (hn : 2 ≤ n) {d : Fin (n - 1) → ℝ}
    (hd : ∀ i, 0 < d i) :
    IsGreatest { r : ℝ | ∃ z : Fin (n - 1) → ℝ, IsViable d z ∧ r = ∑ i, z i }
      (ncDistanceReal (pathDiracMatrix n d) ⟨0, by omega⟩ ⟨n - 1, by omega⟩) := by
  convert thm_maxatviabledecomp hn hd using 1
  ext r; constructor <;> rintro ⟨z, hz, rfl⟩
  · exact ⟨z, hz, sum_eq_viableBlockSum_of_isViable hd hz⟩
  · exact ⟨z, hz, (sum_eq_viableBlockSum_of_isViable hd hz).symm⟩

/-- **Supremum and extended-real forms of Theorem `\ref{thm:maxatviabledecomp}`**. -/
theorem thm_maxatviabledecomp_sSup {n : ℕ} (hn : 2 ≤ n) {d : Fin (n - 1) → ℝ}
    (hd : ∀ i, 0 < d i) :
    ncDistanceReal (pathDiracMatrix n d) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ =
        sSup { r : ℝ | ∃ z : Fin (n - 1) → ℝ, IsViable d z ∧ r = viableBlockSum d z } ∧
      ncDistance ((pathDiracMatrix n d).map Complex.ofReal) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ =
        ENNReal.ofReal
          (sSup { r : ℝ | ∃ z : Fin (n - 1) → ℝ, IsViable d z ∧ r = viableBlockSum d z }) := by
  have hs := (thm_maxatviabledecomp hn hd).csSup_eq.symm
  exact ⟨hs, (ncDistance_path_eq_ofReal hn hd).trans (congrArg ENNReal.ofReal hs)⟩

end MaxAtViableDecomp

/-! ### 2. Proposition `\ref{prop:guaranteedbest}` and Corollary `\ref{cor:guaranteedbest}` -/

section GuaranteedBest

private lemma solves_system_of_isViable_of_sum_eq {n : ℕ} (hn : 2 ≤ n)
    {d z : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i) (hz : IsViable d z)
    (hsum : ∑ i : Fin (n - 1), z i =
      ‖WithLp.toLp 2 (pathMu n d)‖ * ‖WithLp.toLp 2 (pathNu n d)‖ / d ⟨0, by omega⟩) :
    pathTMatrix n d z *ᵥ pathUnitY n d = pathUnitX n d ∧
      (pathTMatrix n d z)ᵀ *ᵥ pathUnitX n d = pathUnitY n d := by
  let T := pathTMatrix n d z; let x := pathUnitX n d; let y := pathUnitY n d
  have hM := (pathMu_norm_pos (by omega) d).ne'; have hN := (pathNu_norm_pos hn d).ne'
  have hxTy : x ⬝ᵥ (T *ᵥ y) = 1 := by
    rw [pathUnitX_dotProduct_pathTMatrix_mulVec_pathUnitY hn (fun i ↦ (hd i).ne') z, hsum]
    field_simp [hM, hN, (hd ⟨0, by omega⟩).ne']
  let xPerp := T *ᵥ y - x; let yPerp := Tᵀ *ᵥ x - y
  have hx_perp : x ⬝ᵥ xPerp = 0 := by
    rw [dotProduct_sub, hxTy, pathUnitX_dotProduct_self (by omega) d, sub_self]
  have hy_perp : y ⬝ᵥ yPerp = 0 := by
    rw [dotProduct_sub, dotProduct_comm y (Tᵀ *ᵥ x), mulVec_transpose, ← dotProduct_mulVec,
      hxTy, pathUnitY_dotProduct_self hn d, sub_self]
  obtain ⟨hTTtμ, _⟩ := prop_allviablez hn hz
  have hTTtx : T *ᵥ (Tᵀ *ᵥ x) = x := by
    rw [mulVec_mulVec, show x = (‖WithLp.toLp 2 (pathMu n d)‖)⁻¹ • pathMu n d from
      pathUnitX_def n d, mulVec_smul, hTTtμ]
  have hTyPerp : T *ᵥ yPerp = -xPerp := by
    dsimp only [xPerp, yPerp]; rw [mulVec_sub, hTTtx, neg_sub]
  have hyPerp_sq : yPerp ⬝ᵥ yPerp = 0 := calc
    yPerp ⬝ᵥ yPerp = (y + yPerp) ⬝ᵥ yPerp := by rw [add_dotProduct, hy_perp, zero_add]
    _ = (Tᵀ *ᵥ x) ⬝ᵥ yPerp := by simp [yPerp]
    _ = x ⬝ᵥ (T *ᵥ yPerp) := by rw [mulVec_transpose, ← dotProduct_mulVec]
    _ = x ⬝ᵥ (-xPerp) := by rw [hTyPerp]
    _ = 0 := by rw [dotProduct_neg, hx_perp, neg_zero]
  have hyPerp0 : yPerp = 0 := funext fun c ↦ mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (yPerp j))).mp hyPerp_sq c
      (Finset.mem_univ c))
  exact ⟨sub_eq_zero.mp (neg_eq_zero.mp (by rw [← hTyPerp, hyPerp0, mulVec_zero])),
    sub_eq_zero.mp hyPerp0⟩

/-- **Guaranteed-best criterion** (Proposition `\ref{prop:guaranteedbest}`): for `2 ≤ n` and
positive edge weights `d`, there exists a viable vector `z` satisfying `T(z) *ᵥ y = x` and
`T(z)ᵀ *ᵥ x = y` iff the endpoint distance attains `‖μ(d)‖ * ‖ν(d)‖ / d_0`. -/
theorem prop_guaranteedbest {n : ℕ} (hn : 2 ≤ n) {d : Fin (n - 1) → ℝ}
    (hd : ∀ i, 0 < d i) :
    (∃ z : Fin (n - 1) → ℝ, IsViable d z ∧
      pathTMatrix n d z *ᵥ pathUnitY n d = pathUnitX n d ∧
      (pathTMatrix n d z)ᵀ *ᵥ pathUnitX n d = pathUnitY n d) ↔
    ncDistanceReal (pathDiracMatrix n d) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ =
      ‖WithLp.toLp 2 (pathMu n d)‖ * ‖WithLp.toLp 2 (pathNu n d)‖ / d ⟨0, by omega⟩ := by
  constructor
  · rintro ⟨z, hz_viable, hTy, _⟩
    have hsum := sum_eq_norm_pathMu_mul_norm_pathNu_div_of_mulVec hn (fun i ↦ (hd i).ne') z hTy
    have hge := hsum ▸ (thm_maxatviabledecomp_sum hn hd).2 ⟨z, hz_viable, rfl⟩
    obtain ⟨w, _, hw_norm, hw_eq⟩ := (lemma_equiv_norm_T hn hd).1
    exact le_antisymm
      (hw_eq.trans_le (sum_le_norm_pathMu_mul_norm_pathNu_div_of_l2_opNorm_le_one hn hd hw_norm.le))
      hge
  · intro hdist
    obtain ⟨z, hz_viable, hz_eq⟩ := (thm_maxatviabledecomp_sum hn hd).1
    exact ⟨z, hz_viable,
      solves_system_of_isViable_of_sum_eq hn hd hz_viable (hz_eq.symm.trans hdist)⟩

/-- **Canonical-solution criterion** (Corollary `\ref{cor:guaranteedbest}`): for `2 ≤ n` and
positive `d`, `ncDistanceReal (pathDiracMatrix n d) 0 (n - 1) = ‖μ(d)‖ * ‖ν(d)‖ / d_0` iff
`canonicalPathZ d` is viable. -/
theorem cor_guaranteedbest {n : ℕ} (hn : 2 ≤ n) {d : Fin (n - 1) → ℝ}
    (hd : ∀ i, 0 < d i) :
    ncDistanceReal (pathDiracMatrix n d) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ =
      ‖WithLp.toLp 2 (pathMu n d)‖ * ‖WithLp.toLp 2 (pathNu n d)‖ / d ⟨0, by omega⟩ ↔
      IsViable d (canonicalPathZ d) := by
  rw [← prop_guaranteedbest hn hd]
  exact ⟨fun ⟨z, hz, h1, h2⟩ ↦ eq_canonicalPathZ_of_solves_system hn hd h1 h2 ▸ hz,
    fun hv ↦ ⟨canonicalPathZ d, hv, canonicalPathZ_solves_system hn hd⟩⟩

/-- **Nonnegativity form of Corollary `\ref{cor:guaranteedbest}`**. -/
theorem cor_guaranteedbest_iff_nonneg {n : ℕ} (hn : 2 ≤ n) {d : Fin (n - 1) → ℝ}
    (hd : ∀ i, 0 < d i) :
    ncDistanceReal (pathDiracMatrix n d) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ =
      ‖WithLp.toLp 2 (pathMu n d)‖ * ‖WithLp.toLp 2 (pathNu n d)‖ / d ⟨0, by omega⟩ ↔
      ∀ i, 0 ≤ canonicalPathZ d i :=
  (cor_guaranteedbest hn hd).trans (isViable_canonicalPathZ_iff_nonneg hn hd)

/-- Whenever `canonicalPathZ d` is viable, its sum equals the endpoint noncommutative distance. -/
theorem sum_canonicalPathZ_eq_of_isViable {n : ℕ} (hn : 2 ≤ n) {d : Fin (n - 1) → ℝ}
    (hd : ∀ i, 0 < d i) (hv : IsViable d (canonicalPathZ d)) :
    ∑ i : Fin (n - 1), canonicalPathZ d i =
      ncDistanceReal (pathDiracMatrix n d) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
  rw [(cor_guaranteedbest hn hd).mpr hv]
  exact sum_eq_norm_pathMu_mul_norm_pathNu_div_of_mulVec hn (fun i ↦ (hd i).ne')
    (canonicalPathZ d) (canonicalPathZ_solves_system hn hd).1

end GuaranteedBest

/-! ### 3. Corollary `\ref{cor:standardpath}`: Unweighted Path Graphs -/

section StandardPath

private lemma pathMuAux_ones {n : ℕ} :
    ∀ k : ℕ, k < (n + 1) / 2 → pathMuAux (n := n) (fun _ ↦ (1 : ℝ)) k = 1
  | 0, _ => pathMuAux_zero _
  | k + 1, hk => by rw [pathMuAux_succ _ (by omega), pathMuAux_ones k (by omega)]; norm_num

private lemma pathNuAux_ones {n : ℕ} :
    ∀ k : ℕ, k < n / 2 → pathNuAux (n := n) (fun _ ↦ (1 : ℝ)) k = 1
  | 0, _ => pathNuAux_zero _
  | k + 1, hk => by rw [pathNuAux_succ _ (by omega), pathNuAux_ones k (by omega)]; norm_num

private lemma norm_sq_prefixPathMu_ones (n m : ℕ) (hm : m ≤ (n + 1) / 2) :
    ‖WithLp.toLp 2 (prefixPathMu n (fun _ ↦ (1 : ℝ)) m hm)‖ ^ 2 = (m : ℝ) := by
  rw [sum_sq_prefixPathMu]
  exact (Finset.sum_congr rfl fun i hi ↦ by
    rw [pathMuAux_ones i (by have := Finset.mem_range.mp hi; omega), one_pow]).trans (by simp)

private lemma norm_sq_prefixPathNu_ones (n m : ℕ) (hm : m ≤ n / 2) :
    ‖WithLp.toLp 2 (prefixPathNu n (fun _ ↦ (1 : ℝ)) m hm)‖ ^ 2 = (m : ℝ) := by
  rw [sum_sq_prefixPathNu]
  exact (Finset.sum_congr rfl fun i hi ↦ by
    rw [pathNuAux_ones i (by have := Finset.mem_range.mp hi; omega), one_pow]).trans (by simp)

private lemma norm_pathMu_ones (n : ℕ) :
    ‖WithLp.toLp 2 (pathMu n (fun _ ↦ (1 : ℝ)))‖ = Real.sqrt (((n + 1) / 2 : ℕ) : ℝ) :=
  (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp <| by
    rw [← sum_sq_prefixPathMu_full, norm_sq_prefixPathMu_ones, Real.sq_sqrt (Nat.cast_nonneg _)]

private lemma norm_pathNu_ones (n : ℕ) :
    ‖WithLp.toLp 2 (pathNu n (fun _ ↦ (1 : ℝ)))‖ = Real.sqrt ((n / 2 : ℕ) : ℝ) :=
  (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp <| by
    rw [← sum_sq_prefixPathNu_full, norm_sq_prefixPathNu_ones, Real.sq_sqrt (Nat.cast_nonneg _)]

private lemma norm_prod_ones_even {k : ℕ} :
    ‖WithLp.toLp 2 (pathMu (2 * k) (fun _ ↦ (1 : ℝ)))‖ *
      ‖WithLp.toLp 2 (pathNu (2 * k) (fun _ ↦ (1 : ℝ)))‖ / (1 : ℝ) = k := by
  rw [norm_pathMu_ones, norm_pathNu_ones, div_one, show (2 * k + 1) / 2 = k by omega,
    show (2 * k) / 2 = k by omega, Real.mul_self_sqrt (Nat.cast_nonneg k)]

private lemma norm_prod_ones_odd {k : ℕ} (hk : 1 ≤ k) :
    ‖WithLp.toLp 2 (pathMu (2 * k - 1) (fun _ ↦ (1 : ℝ)))‖ *
      ‖WithLp.toLp 2 (pathNu (2 * k - 1) (fun _ ↦ (1 : ℝ)))‖ / (1 : ℝ) =
      Real.sqrt ((k : ℝ) * ((k : ℝ) - 1)) := by
  rw [norm_pathMu_ones, norm_pathNu_ones, div_one, show (2 * k - 1 + 1) / 2 = k by omega,
    show (2 * k - 1) / 2 = k - 1 by omega, Nat.cast_sub hk, Nat.cast_one,
    Real.sqrt_mul (Nat.cast_nonneg k)]

/-- Optimal viable weight vector on an unweighted even path of `2 * k` vertices:
`1` at even 0-based indices (1-based odd) and `0` at odd 0-based indices (1-based even). -/
def standardPathEvenZ (k : ℕ) : Fin (2 * k - 1) → ℝ :=
  fun j ↦ if j.1 % 2 = 0 then 1 else 0

/-- Definitional expansion of `standardPathEvenZ`. -/
theorem standardPathEvenZ_def (k : ℕ) :
    standardPathEvenZ k = fun j ↦ if j.1 % 2 = 0 then 1 else 0 := by rfl

/-- Entrywise evaluation of `standardPathEvenZ`. -/
@[simp, grind =]
theorem standardPathEvenZ_apply (k : ℕ) (j : Fin (2 * k - 1)) :
    standardPathEvenZ k j = if j.1 % 2 = 0 then 1 else 0 := by rfl

/-- Optimal viable weight vector on an unweighted odd path of `2 * k - 1` vertices (matching
Corollary `\ref{cor:standardpath}`). -/
noncomputable def standardPathOddZ (k : ℕ) : Fin (2 * k - 2) → ℝ :=
  fun i ↦
    if i.1 % 2 = 0 then
      (((i.1 / 2 : ℕ) : ℝ) + 1) * Real.sqrt (((k : ℝ) - 1) / (k : ℝ)) -
        ((i.1 / 2 : ℕ) : ℝ) * Real.sqrt ((k : ℝ) / ((k : ℝ) - 1))
    else
      (((i.1 / 2 : ℕ) : ℝ) + 1) *
        (Real.sqrt ((k : ℝ) / ((k : ℝ) - 1)) - Real.sqrt (((k : ℝ) - 1) / (k : ℝ)))

/-- Definitional expansion of `standardPathOddZ`. -/
theorem standardPathOddZ_def (k : ℕ) :
    standardPathOddZ k = fun i ↦
      if i.1 % 2 = 0 then
        (((i.1 / 2 : ℕ) : ℝ) + 1) * Real.sqrt (((k : ℝ) - 1) / (k : ℝ)) -
          ((i.1 / 2 : ℕ) : ℝ) * Real.sqrt ((k : ℝ) / ((k : ℝ) - 1))
      else
        (((i.1 / 2 : ℕ) : ℝ) + 1) *
          (Real.sqrt ((k : ℝ) / ((k : ℝ) - 1)) - Real.sqrt (((k : ℝ) - 1) / (k : ℝ))) := by rfl

/-- Evaluation of `standardPathOddZ k` at even 0-based index `2 * t`. -/
theorem standardPathOddZ_even {k t : ℕ} (ht : 2 * t < 2 * k - 2) :
    standardPathOddZ k ⟨2 * t, ht⟩ =
      ((t : ℝ) + 1) * Real.sqrt (((k : ℝ) - 1) / (k : ℝ)) -
        (t : ℝ) * Real.sqrt ((k : ℝ) / ((k : ℝ) - 1)) := by
  rw [standardPathOddZ_def]; simp [show (2 * t) % 2 = 0 by omega]

/-- Evaluation of `standardPathOddZ k` at odd 0-based index `2 * t + 1`. -/
theorem standardPathOddZ_odd {k t : ℕ} (ht : 2 * t + 1 < 2 * k - 2) :
    standardPathOddZ k ⟨2 * t + 1, ht⟩ =
      ((t : ℝ) + 1) *
        (Real.sqrt ((k : ℝ) / ((k : ℝ) - 1)) - Real.sqrt (((k : ℝ) - 1) / (k : ℝ))) := by
  rw [standardPathOddZ_def]; simp [show (2 * t + 1) / 2 = t by omega]

private lemma standardPathOddZ_even_eq_div {k t : ℕ} (hk : 2 ≤ k) (ht : 2 * t < 2 * k - 2) :
    standardPathOddZ k ⟨2 * t, ht⟩ =
      ((k : ℝ) - 1 - (t : ℝ)) / (Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) - 1)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have ha := Real.sqrt_pos.mpr hk_pos; have hb := Real.sqrt_pos.mpr hk1_pos
  rw [standardPathOddZ_even ht, Real.sqrt_div hk1_pos.le, Real.sqrt_div hk_pos.le]
  field_simp [ha.ne', hb.ne']; nlinarith [Real.sq_sqrt hk_pos.le, Real.sq_sqrt hk1_pos.le]

private lemma standardPathOddZ_odd_eq_div {k t : ℕ} (hk : 2 ≤ k) (ht : 2 * t + 1 < 2 * k - 2) :
    standardPathOddZ k ⟨2 * t + 1, ht⟩ =
      ((t : ℝ) + 1) / (Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) - 1)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have ha := Real.sqrt_pos.mpr hk_pos; have hb := Real.sqrt_pos.mpr hk1_pos
  rw [standardPathOddZ_odd ht, Real.sqrt_div hk1_pos.le, Real.sqrt_div hk_pos.le]
  field_simp [ha.ne', hb.ne']; nlinarith [Real.sq_sqrt hk_pos.le, Real.sq_sqrt hk1_pos.le]

private lemma standardPathEvenZ_eq_canonicalPathZ {k : ℕ} (hk : 1 ≤ k) :
    standardPathEvenZ k = canonicalPathZ (n := 2 * k) (fun _ ↦ 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hsk := Real.sqrt_pos.mpr hk_pos
  have hM : ‖WithLp.toLp 2 (pathMu (2 * k) (fun _ ↦ 1))‖ = Real.sqrt (k : ℝ) := by
    rw [norm_pathMu_ones, show (2 * k + 1) / 2 = k by omega]
  have hN : ‖WithLp.toLp 2 (pathNu (2 * k) (fun _ ↦ 1))‖ = Real.sqrt (k : ℝ) := by
    rw [norm_pathNu_ones, show (2 * k) / 2 = k by omega]
  ext ⟨ival, hilt⟩; rcases ival with _ | ival'
  · rw [standardPathEvenZ_apply, canonicalPathZ_zero (by omega), hM, hN, one_mul,
      div_self hsk.ne']; simp
  · rcases Nat.even_or_odd ival' with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [show (⟨ival' + 1, hilt⟩ : Fin (2 * k - 1)) = ⟨2 * t + 1, by omega⟩ from
          Fin.ext (by dsimp; omega), standardPathEvenZ_apply,
        canonicalPathZ_odd (n := 2 * k) (k := t) (by omega),
        norm_sq_prefixPathNu_ones, norm_sq_prefixPathMu_ones, hM, hN]; simp
    · rw [show (⟨ival' + 1, hilt⟩ : Fin (2 * k - 1)) = ⟨2 * t + 2, by omega⟩ from
          Fin.ext (by dsimp; omega), standardPathEvenZ_apply,
        canonicalPathZ_even_succ (n := 2 * k) (k := t) (by omega),
        norm_sq_prefixPathMu_ones, norm_sq_prefixPathNu_ones, hM, hN,
        Real.sq_sqrt hk_pos.le, one_mul, Real.mul_self_sqrt hk_pos.le]
      simp only [show (2 * t + 2) % 2 = 0 by omega, ↓reduceIte]
      push_cast; field_simp [hk_pos.ne']; ring

private lemma standardPathOddZ_eq_canonicalPathZ {k : ℕ} (hk : 2 ≤ k) :
    standardPathOddZ k = canonicalPathZ (n := 2 * k - 1) (fun _ ↦ 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have ha := Real.sqrt_pos.mpr hk_pos; have hb := Real.sqrt_pos.mpr hk1_pos
  have hM : ‖WithLp.toLp 2 (pathMu (2 * k - 1) (fun _ ↦ 1))‖ = Real.sqrt (k : ℝ) := by
    rw [norm_pathMu_ones, show (2 * k - 1 + 1) / 2 = k by omega]
  have hN : ‖WithLp.toLp 2 (pathNu (2 * k - 1) (fun _ ↦ 1))‖ = Real.sqrt ((k : ℝ) - 1) := by
    rw [norm_pathNu_ones, show (2 * k - 1) / 2 = k - 1 by omega, Nat.cast_sub (by omega),
      Nat.cast_one]
  ext ⟨ival, hilt⟩; rcases ival with _ | ival'
  · rw [show (⟨0, hilt⟩ : Fin (2 * k - 2)) = ⟨2 * 0, by omega⟩ from rfl,
      standardPathOddZ_even_eq_div hk (t := 0) (by omega),
      show (⟨2 * 0, by omega⟩ : Fin (2 * k - 1 - 1)) = ⟨0, by omega⟩ from rfl,
      canonicalPathZ_zero (n := 2 * k - 1) (by omega), hM, hN]
    simp only [Nat.cast_zero, sub_zero, one_mul]
    field_simp [ha.ne', hb.ne']; linarith [Real.sq_sqrt hk1_pos.le]
  · rcases Nat.even_or_odd ival' with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [show (⟨ival' + 1, hilt⟩ : Fin (2 * k - 2)) = ⟨2 * t + 1, by omega⟩ from
          Fin.ext (by dsimp; omega), standardPathOddZ_odd_eq_div hk (t := t) (by omega),
        canonicalPathZ_odd (n := 2 * k - 1) (k := t) (by omega), norm_sq_prefixPathNu_ones,
        norm_sq_prefixPathMu_ones, hM, hN, Real.sq_sqrt hk_pos.le, Real.sq_sqrt hk1_pos.le, one_mul]
      push_cast; ring
    · rw [show (⟨ival' + 1, hilt⟩ : Fin (2 * k - 2)) = ⟨2 * (t + 1), by omega⟩ from
          Fin.ext (by dsimp; omega), standardPathOddZ_even_eq_div hk (t := t + 1) (by omega),
        show (⟨2 * (t + 1), by omega⟩ : Fin (2 * k - 1 - 1)) = ⟨2 * t + 2, by omega⟩ from
          Fin.ext (by dsimp; omega), canonicalPathZ_even_succ (n := 2 * k - 1) (k := t) (by omega),
        norm_sq_prefixPathMu_ones, norm_sq_prefixPathNu_ones, hM, hN,
        Real.sq_sqrt hk_pos.le, Real.sq_sqrt hk1_pos.le, one_mul]
      push_cast; ring

/-- **Unweighted even path** (Corollary `\ref{cor:standardpath}`, even case): for `k ≥ 1` and
`n = 2 * k` with unit edge weights, `standardPathEvenZ k` is viable, has sum `k`, and achieves the
endpoint noncommutative distance `k`. -/
theorem cor_standardpath_even {k : ℕ} (hk : 1 ≤ k) :
    IsViable (n := 2 * k) (fun _ : Fin (2 * k - 1) ↦ (1 : ℝ)) (standardPathEvenZ k) ∧
      (∑ j : Fin (2 * k - 1), standardPathEvenZ k j) = k ∧
      ncDistanceReal (pathDiracMatrix (2 * k) (fun _ ↦ 1)) ⟨0, by omega⟩ ⟨2 * k - 1, by omega⟩ =
        k := by
  have hcanon := standardPathEvenZ_eq_canonicalPathZ hk
  have hv : IsViable (n := 2 * k) (fun _ ↦ 1) (standardPathEvenZ k) := by
    rw [hcanon, isViable_canonicalPathZ_iff_nonneg (by omega) (fun _ ↦ zero_lt_one), ← hcanon]
    intro j; rw [standardPathEvenZ_apply]; split_ifs <;> norm_num
  have hdist : ncDistanceReal (pathDiracMatrix (2 * k) (fun _ ↦ 1))
      ⟨0, by omega⟩ ⟨2 * k - 1, by omega⟩ = k :=
    ((cor_guaranteedbest (by omega) (fun _ ↦ zero_lt_one)).mpr (hcanon ▸ hv)).trans
      norm_prod_ones_even
  have hsum : ∑ j : Fin (2 * k - 1), standardPathEvenZ k j = k := by
    rw [hcanon, sum_canonicalPathZ_eq_of_isViable (by omega) (fun _ ↦ zero_lt_one) (hcanon ▸ hv),
      hdist]
  exact ⟨hv, hsum, hdist⟩

/-- **Unweighted odd path** (Corollary `\ref{cor:standardpath}`, odd case): for `k ≥ 2` and
`n = 2 * k - 1` with unit edge weights, `standardPathOddZ k` is viable, has sum `√(k * (k - 1))`,
and achieves the endpoint noncommutative distance `√(k * (k - 1))`. -/
theorem cor_standardpath_odd {k : ℕ} (hk : 2 ≤ k) :
    IsViable (n := 2 * k - 1) (fun _ : Fin (2 * k - 2) ↦ (1 : ℝ)) (standardPathOddZ k) ∧
      (∑ j : Fin (2 * k - 2), standardPathOddZ k j) = Real.sqrt ((k : ℝ) * ((k : ℝ) - 1)) ∧
      ncDistanceReal (pathDiracMatrix (2 * k - 1) (fun _ ↦ 1))
        ⟨0, by omega⟩ ⟨2 * k - 2, by omega⟩ = Real.sqrt ((k : ℝ) * ((k : ℝ) - 1)) := by
  have hcanon := standardPathOddZ_eq_canonicalPathZ hk
  have hnn : ∀ i : Fin (2 * k - 2), 0 ≤ standardPathOddZ k i := fun i ↦ by
    rcases Nat.even_or_odd i.1 with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [show i = ⟨2 * t, by omega⟩ from Fin.ext (by dsimp; omega),
        standardPathOddZ_even_eq_div hk (by omega)]
      have htk : (t : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show t + 1 ≤ k by omega)
      exact div_nonneg (by linarith) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · rw [show i = ⟨2 * t + 1, by omega⟩ from Fin.ext (by dsimp; omega),
        standardPathOddZ_odd_eq_div hk (by omega)]
      exact div_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hv : IsViable (n := 2 * k - 1) (fun _ ↦ 1) (standardPathOddZ k) := by
    rw [hcanon, isViable_canonicalPathZ_iff_nonneg (n := 2 * k - 1) (by omega)
      (fun _ ↦ zero_lt_one), ← hcanon]
    exact hnn
  have hdist : ncDistanceReal (pathDiracMatrix (2 * k - 1) (fun _ ↦ 1))
      ⟨0, by omega⟩ ⟨2 * k - 2, by omega⟩ = Real.sqrt ((k : ℝ) * ((k : ℝ) - 1)) :=
    ((cor_guaranteedbest (n := 2 * k - 1) (by omega) (fun _ ↦ zero_lt_one)).mpr
      (hcanon ▸ hv)).trans (norm_prod_ones_odd (by omega))
  have hsys : pathTMatrix (2 * k - 1) (fun _ ↦ 1) (standardPathOddZ k) *ᵥ
      pathUnitY (2 * k - 1) (fun _ ↦ 1) = pathUnitX (2 * k - 1) (fun _ ↦ 1) := by
    rw [hcanon]; exact (canonicalPathZ_solves_system (n := 2 * k - 1) (by omega)
      (fun _ ↦ zero_lt_one)).1
  have hsum : ∑ j : Fin (2 * k - 2), standardPathOddZ k j =
      Real.sqrt ((k : ℝ) * ((k : ℝ) - 1)) :=
    (sum_eq_norm_pathMu_mul_norm_pathNu_div_of_mulVec (n := 2 * k - 1) (by omega)
      (fun _ ↦ one_ne_zero) (standardPathOddZ k) hsys).trans (norm_prod_ones_odd (by omega))
  exact ⟨hv, hsum, hdist⟩

/-- **Unweighted path distance** (Corollary `\ref{cor:standardpath}`): for every `n ≥ 2` with unit
edge weights `d = (1, ..., 1)`, either `n = 2 * k` (`k ≥ 1`) with distance `k` and unique viable
maximizer `standardPathEvenZ k`, or `n = 2 * k - 1` (`k ≥ 2`) with distance `√(k * (k - 1))` and
unique viable maximizer `standardPathOddZ k`. -/
theorem cor_standardpath {n : ℕ} (hn : 2 ≤ n) :
    (∃ k : ℕ, 1 ≤ k ∧ n = 2 * k ∧
      ncDistanceReal (pathDiracMatrix n (fun _ ↦ 1)) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = k ∧
      ∀ z : Fin (n - 1) → ℝ,
        (IsViable (fun _ : Fin (n - 1) ↦ (1 : ℝ)) z ∧
          ∑ i : Fin (n - 1), z i =
            ncDistanceReal (pathDiracMatrix n (fun _ ↦ 1)) ⟨0, by omega⟩ ⟨n - 1, by omega⟩) ↔
        ∀ j : Fin (n - 1), z j = if j.1 % 2 = 0 then 1 else 0) ∨
    (∃ k : ℕ, 2 ≤ k ∧ n = 2 * k - 1 ∧
      ncDistanceReal (pathDiracMatrix n (fun _ ↦ 1)) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ =
        Real.sqrt ((k : ℝ) * ((k : ℝ) - 1)) ∧
      ∀ z : Fin (n - 1) → ℝ,
        (IsViable (fun _ : Fin (n - 1) ↦ (1 : ℝ)) z ∧
          ∑ i : Fin (n - 1), z i =
            ncDistanceReal (pathDiracMatrix n (fun _ ↦ 1)) ⟨0, by omega⟩ ⟨n - 1, by omega⟩) ↔
        ∀ i : Fin (n - 1), z i =
          if i.1 % 2 = 0 then
            (((i.1 / 2 : ℕ) : ℝ) + 1) * Real.sqrt (((k : ℝ) - 1) / (k : ℝ)) -
              ((i.1 / 2 : ℕ) : ℝ) * Real.sqrt ((k : ℝ) / ((k : ℝ) - 1))
          else
            (((i.1 / 2 : ℕ) : ℝ) + 1) *
              (Real.sqrt ((k : ℝ) / ((k : ℝ) - 1)) - Real.sqrt (((k : ℝ) - 1) / (k : ℝ)))) := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨m, hm⟩
  · obtain rfl : n = 2 * k := by omega
    have hk1 : 1 ≤ k := by omega
    obtain ⟨hv, hsum, hdist⟩ := cor_standardpath_even hk1
    have hcanon := standardPathEvenZ_eq_canonicalPathZ hk1
    left; refine ⟨k, hk1, rfl, hdist, fun z ↦ ⟨fun ⟨hzv, hzsum⟩ ↦ ?_, fun hzeq ↦ ?_⟩⟩
    · have hzs := solves_system_of_isViable_of_sum_eq (n := 2 * k) (by omega)
        (fun _ ↦ zero_lt_one) hzv (hzsum.trans (hdist.trans norm_prod_ones_even.symm))
      have heq : z = standardPathEvenZ k :=
        (eq_canonicalPathZ_of_solves_system (by omega) (fun _ ↦ zero_lt_one) hzs.1 hzs.2).trans
          hcanon.symm
      intro j; rw [heq, standardPathEvenZ_apply]
    · exact (show z = standardPathEvenZ k from funext hzeq) ▸ ⟨hv, hsum.trans hdist.symm⟩
  · let k := m + 1
    obtain rfl : n = 2 * k - 1 := by omega
    have hk2 : 2 ≤ k := by omega
    obtain ⟨hv, hsum, hdist⟩ := cor_standardpath_odd hk2
    have hcanon := standardPathOddZ_eq_canonicalPathZ hk2
    right; refine ⟨k, hk2, rfl, hdist, fun z ↦ ⟨fun ⟨hzv, hzsum⟩ ↦ ?_, fun hzeq ↦ ?_⟩⟩
    · have hzs := solves_system_of_isViable_of_sum_eq (n := 2 * k - 1) (by omega)
        (fun _ ↦ zero_lt_one) hzv (hzsum.trans (hdist.trans (norm_prod_ones_odd (by omega)).symm))
      have heq : z = standardPathOddZ k :=
        (eq_canonicalPathZ_of_solves_system (n := 2 * k - 1) (by omega) (fun _ ↦ zero_lt_one)
          hzs.1 hzs.2).trans hcanon.symm
      intro i; rw [heq, standardPathOddZ_def]
    · exact (show z = standardPathOddZ k from funext hzeq) ▸ ⟨hv, hsum.trans hdist.symm⟩

end StandardPath

end Papers.arxiv_2409_04146
