module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Busenhart, "Geometric Aspects to
   Diophantine Equations of the Form $x^2 + zxy + y^2 = M$ and $z$-Rings", arXiv:2411.00649,
   https://arxiv.org/abs/2411.00649. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00649.Subbranches

/-!
# Oriented-Area Growth, Subbranch Uniqueness, and Level-Set Partitions

Formalization of the second half of Section 4.3 (from `\label{lem_orientation_and_approx}` through
`\label{coro_neg_partition}`) of Chris Busenhart, *Geometric Aspects to Diophantine Equations of
the Form $x^2 + zxy + y^2 = M$ and $z$-Rings* (`arXiv:2411.00649v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2411.00649».lem_orientation_and_approx`,
  `Papers.«arxiv-2411.00649».counterexample_lem_orientation_and_approx_zero`: linear oriented-area
  growth and sign persistence along $\mathrm{I}_+^{\pm n}(\alpha)$, together with the concrete
  boundary check at $n = 0, \gamma = \alpha$.
- `Papers.«arxiv-2411.00649».lem_dist1`, `Papers.«arxiv-2411.00649».lem_uniqueness`,
  `Papers.«arxiv-2411.00649».lem_dist2`,
  `Papers.«arxiv-2411.00649».lem_construct_containing_subbranch`: subbranch oriented-area bound,
  orbit uniqueness, descent step, and adjacent sign-change criterion.
- `Papers.«arxiv-2411.00649».prop_part_of_branches`,
  `Papers.«arxiv-2411.00649».coro_neg_partition`: canonical subbranch partitions of branches and
  level sets under $\mathrm{I}_+$ ($z \ge 0$) and $\mathrm{I}_-$ ($z \le 0$).

## Source correspondence

- Sec. 4.3, Lem. 4.22 (`\label{lem_orientation_and_approx}`, line 1685):
  `lem_orientation_and_approx`, `counterexample_lem_orientation_and_approx_zero`.
- Sec. 4.3, Lems. 4.23–4.26 (`\label{lem_dist1}`, `\label{lem_uniqueness}`, `\label{lem_dist2}`,
  `\label{lem_construct_containing_subbranch}`, lines 1751–1833): `lem_dist1`, `lem_uniqueness`,
  `lem_dist2`, `lem_construct_containing_subbranch`.
- Sec. 4.3, Prop. 4.27 (`\label{prop_part_of_branches}`, line 1859) & Cor. 4.28
  (`\label{coro_neg_partition}`, line 1919): `prop_part_of_branches`, `coro_neg_partition`.

## Formalization notes

- In Lemma 4.22 (`\label{lem_orientation_and_approx}`, line 1690 of `arXiv:2411.00649v1`), at
  $n = 0 \in \mathbb{N}$ and $\gamma = \alpha \in B_\alpha$ one has
  $\langle \mathrm{I}_+^{-0}(\alpha), \alpha \rangle = \langle \alpha, \alpha \rangle = 0$
  (`counterexample_lem_orientation_and_approx_zero`), whereas strict opposite sign holds whenever
  $n \ge 1$ or $\gamma \ne \alpha$ (`lem_orientation_and_approx`).
-/

public section

namespace Papers.arxiv_2411_00649

open scoped QuadraticAlgebra

private theorem perm_zpow_cancel {α : Type*} (e : Equiv.Perm α) (n : ℤ) (x : α) :
    (e ^ n) ((e ^ (-n)) x) = x := by
  rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]; rfl

private theorem pairwiseDisjoint_of_image {ι α β : Type*} {f : α → β} {s : Set ι}
    {g : ι → Set α} {h : ι → Set β} (himg : ∀ i, f '' g i = h i) (hd : s.PairwiseDisjoint h) :
    s.PairwiseDisjoint g := fun i hi j hj hij ↦ by
  rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
  have hfi : f x ∈ h i := himg i ▸ ⟨x, hxi, rfl⟩
  have hfj : f x ∈ h j := himg j ▸ ⟨x, hxj, rfl⟩
  exact Set.disjoint_left.mp (hd hi hj hij) hfi hfj

private theorem notMem_three_of_ge_two {z : ℤ} (hz : 2 ≤ z) : z ∉ ({-1, 0, 1} : Set ℤ) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; omega

private theorem subbranch_subset_branch_Ipos {z M : ℤ} (hz : 2 ≤ z) (hM : M ≠ 0)
    {B : Set (RealZRing z)} (hB : IsBranch z M B) {α : RealZRing z} (hα : α ∈ B) :
    subbranch z M α ⊆ B :=
  (subbranch_subset_closedBranch_Ipos (by omega) hM hB hα).trans
    (closedBranch_subset B α (Ipos z α))

/-! ### Section 4.3 (cont.): Oriented-area growth, uniqueness, and reduction lemmas -/

private theorem realOrientedArea_Ipos_zpow_recurrence (z n : ℤ) (α γ : RealZRing z) :
    realOrientedArea ((Ipos z ^ (n + 2)) α) γ =
      (z : ℝ) * realOrientedArea ((Ipos z ^ (n + 1)) α) γ -
        realOrientedArea ((Ipos z ^ n) α) γ := by
  have hsq : ∀ β : RealZRing z, (Ipos z ^ (2 : ℤ)) β = (z : ℝ) • Ipos z β - β := fun β ↦ by
    change Ipos z (Ipos z β) = _; ext <;> simp <;> ring
  have h2 : (Ipos z ^ (n + 2)) α = (Ipos z ^ (2 : ℤ)) ((Ipos z ^ n) α) := by
    rw [← Equiv.Perm.mul_apply, ← zpow_add]; congr 2; omega
  rw [h2, ← Ipos_apply_zpow, hsq, sub_eq_add_neg, realOrientedArea_add_left,
    realOrientedArea_neg_left, realOrientedArea_smul_left]; ring

private theorem realOrientedArea_Ipos_zpow_step (z n : ℤ) (α : RealZRing z) :
    realOrientedArea ((Ipos z ^ n) α) ((Ipos z ^ (n + 1)) α) = α.norm := by
  have h1 : (Ipos z ^ (n + 1)) α = (Ipos z ^ n) (Ipos z α) := by
    change _ = ((Ipos z ^ n) * (Ipos z ^ (1 : ℤ))) α; rw [← zpow_add]
  rw [h1, realOrientedArea_Ipos_zpow, realOrientedArea_self_Ipos]

/-- Linear growth and sign persistence of $\langle \mathrm{I}_+^n(\alpha), \gamma \rangle$ and
$\langle \mathrm{I}_+^{-n}(\alpha), \gamma \rangle$ for $z \ge 2$, $M \ne 0$, and
$\gamma \in B_\alpha$. -/
theorem lem_orientation_and_approx {z M : ℤ} (hz : 2 ≤ z) (hM : M ≠ 0)
    {B : Set (RealZRing z)} (hB : IsBranch z M B) {α γ : RealZRing z}
    (hα : α ∈ B) (hγ : γ ∈ subbranch z M α) :
    (∀ n : ℕ, 1 ≤ n →
      |realOrientedArea ((Ipos z ^ (n : ℤ)) α) γ| + |α.norm| ≤
        |realOrientedArea ((Ipos z ^ ((n + 1 : ℕ) : ℤ)) α) γ| ∧
      (M : ℝ) * realOrientedArea ((Ipos z ^ (n : ℤ)) α) γ < 0) ∧
    (∀ n : ℕ,
      |realOrientedArea ((Ipos z ^ (-(n : ℤ))) α) γ| + |α.norm| ≤
        |realOrientedArea ((Ipos z ^ (-((n + 1 : ℕ) : ℤ))) α) γ| ∧
      0 ≤ (M : ℝ) * realOrientedArea ((Ipos z ^ (-(n : ℤ))) α) γ ∧
      (1 ≤ n ∨ γ ≠ α → 0 < (M : ℝ) * realOrientedArea ((Ipos z ^ (-(n : ℤ))) α) γ)) := by
  have hz3 := notMem_three_of_ge_two hz; have hz' : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hM_ne : (M : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM
  have hαM := hB.subset_levelSet hα; have hnorm : α.norm = (M : ℝ) := mem_levelSet_iff.mp hαM
  have hγB : γ ∈ B := subbranch_subset_branch_Ipos hz hM hB hα hγ
  let a : ℤ → RealZRing z := fun m ↦ (Ipos z ^ m) α
  let s : ℤ → ℝ := fun m ↦ (M : ℝ) * realOrientedArea (a m) γ
  have hs_rec : ∀ m : ℤ, s (m + 2) = (z : ℝ) * s (m + 1) - s m := fun m ↦ by
    dsimp only [s, a]; linear_combination (M : ℝ) * realOrientedArea_Ipos_zpow_recurrence z m α γ
  have hbase : 0 ≤ s 0 ∧ s 1 < 0 := by
    dsimp only [s, a]; simp only [zpow_zero, zpow_one, Equiv.Perm.coe_one, id_eq]
    rcases lt_or_gt_of_ne hM with hM_neg | hM_pos
    · obtain ⟨_, h1, h2⟩ := (mem_subbranch_of_nonneg_of_neg (by omega) hM_neg).mp hγ
      have hMr : (M : ℝ) < 0 := by exact_mod_cast hM_neg
      exact ⟨mul_nonneg_of_nonpos_of_nonpos hMr.le h1, mul_neg_of_neg_of_pos hMr h2⟩
    · obtain ⟨_, h1, h2⟩ := (mem_subbranch_of_nonneg_of_pos (by omega) hM_pos).mp hγ
      have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
      exact ⟨mul_nonneg hMr.le h1, mul_neg_of_pos_of_neg hMr h2⟩
  have hmono : ∀ u : ℕ → ℝ, (∀ k, u (k + 2) = (z : ℝ) * u (k + 1) - u k) →
      0 ≤ u 0 → u 0 < u 1 → ∀ k, 0 ≤ u k ∧ u k < u (k + 1) := fun u hrec h0 h1 k ↦ by
    induction k with
    | zero => exact ⟨h0, h1⟩
    | succ m ih => exact ⟨ih.1.trans ih.2.le, by have := hrec m; nlinarith [ih.1, ih.2]⟩
  have hpos_m : ∀ k : ℕ, 0 ≤ -s ((k + 1 : ℕ) : ℤ) ∧ -s ((k + 1 : ℕ) : ℤ) < -s ((k + 2 : ℕ) : ℤ) :=
    hmono (fun j ↦ -s ((j + 1 : ℕ) : ℤ))
      (fun j ↦ by
        have := hs_rec ((j + 1 : ℕ) : ℤ)
        rw [show ((j + 1 : ℕ) : ℤ) + 2 = ((j + 3 : ℕ) : ℤ) by omega,
          show ((j + 1 : ℕ) : ℤ) + 1 = ((j + 2 : ℕ) : ℤ) by omega] at this; linarith)
      (by simp; linarith [hbase.2])
      (by have := hs_rec 0; simp at this ⊢; nlinarith [hbase.1, hbase.2])
  have hpos_ind : ∀ k : ℕ, s ((k + 1 : ℕ) : ℤ) < 0 := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk
    · simpa using hbase.2
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk; linarith [(hpos_m m).1, (hpos_m m).2]
  have hneg_ind : ∀ k : ℕ, 0 ≤ s (-(k : ℤ)) ∧ s (-(k : ℤ)) < s (-((k + 1 : ℕ) : ℤ)) :=
    hmono (fun j ↦ s (-(j : ℤ)))
      (fun j ↦ by
        have := hs_rec (-((j + 2 : ℕ) : ℤ))
        rw [show -((j + 2 : ℕ) : ℤ) + 1 = -((j + 1 : ℕ) : ℤ) by omega,
          show -((j + 2 : ℕ) : ℤ) + 2 = -(j : ℤ) by omega] at this; linarith)
      (by simpa using hbase.1)
      (by have := hs_rec (-1); rw [show (-1 : ℤ) + 1 = 0 by omega, show (-1 : ℤ) + 2 = 1 by omega]
            at this; simp; nlinarith [hbase.1, hbase.2])
  refine ⟨fun n hn ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hs1 := hpos_ind k
    have hmid : realOrientedArea (a ((k + 1 : ℕ) : ℤ)) (a ((k + 2 : ℕ) : ℤ)) = α.norm := by
      dsimp only [a]; rw [show ((k + 2 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) + 1 by omega,
        realOrientedArea_Ipos_zpow_step]
    have hcb : a ((k + 1 : ℕ) : ℤ) ∈ closedBranch B γ (a ((k + 2 : ℕ) : ℤ)) :=
      mem_closedBranch_iff.mpr ⟨hB.Ipos_zpow_mem (by omega) _ hα, by
        rw [realOrientedArea_swap (a _) γ, realOrientedArea_swap (a _) (a _), hmid, hnorm,
          neg_mul_neg]; dsimp only [s] at hs1; nlinarith [sq_pos_of_ne_zero hM_ne, hs1]⟩
    have hineq := abs_realOrientedArea_add_le hz3 hM hB hγB (hB.Ipos_zpow_mem (by omega) _ hα) hcb
    rw [hmid, realOrientedArea_swap (a ((k + 1 : ℕ) : ℤ)) γ, abs_neg,
      realOrientedArea_swap (a ((k + 2 : ℕ) : ℤ)) γ, abs_neg] at hineq
    exact ⟨hineq, hs1⟩
  · have hs0 := (hneg_ind n).1
    have hmid : realOrientedArea (a (-((n + 1 : ℕ) : ℤ))) (a (-(n : ℤ))) = α.norm := by
      dsimp only [a]; rw [show -(n : ℤ) = (-((n + 1 : ℕ) : ℤ)) + 1 by omega,
        realOrientedArea_Ipos_zpow_step]
    have hcb : a (-(n : ℤ)) ∈ closedBranch B (a (-((n + 1 : ℕ) : ℤ))) γ :=
      mem_closedBranch_iff.mpr ⟨hB.Ipos_zpow_mem (by omega) _ hα, by
        rw [hmid, hnorm, realOrientedArea_swap (a (-(n : ℤ))) γ, mul_neg]
        dsimp only [s] at hs0; linarith⟩
    have hineq := abs_realOrientedArea_add_le hz3 hM hB (hB.Ipos_zpow_mem (by omega) _ hα) hγB hcb
    rw [hmid] at hineq
    refine ⟨by linarith, hs0, ?_⟩
    rintro (hn1 | hne)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
      exact lt_of_le_of_lt (hneg_ind k).1 (hneg_ind k).2
    · rcases eq_or_ne n 0 with rfl | hn0
      · dsimp only [s, a] at hs0
        simp only [Nat.cast_zero, neg_zero, zpow_zero, Equiv.Perm.coe_one, id_eq] at hs0 ⊢
        refine lt_of_le_of_ne hs0 fun h0 ↦ ?_
        rcases lem_orient_prod_zero hM hαM (hB.subset_levelSet hγB)
            ((mul_eq_zero.mp h0.symm).resolve_left hM_ne) with rfl | rfl
        · exact Set.disjoint_left.mp (hB.disjoint_neg hz3 hM) hγB ⟨α, hα, rfl⟩
        · exact hne rfl
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr hn0)
        exact lt_of_le_of_lt (hneg_ind k).1 (hneg_ind k).2

/-- Boundary check for `lem_orientation_and_approx`: at $z = 2$, $M = 1$, and $\alpha = \gamma = 1$,
all hypotheses hold, yet at $n = 0$ one has $\langle \mathrm{I}_+^{-0}(\alpha), \gamma \rangle = 0$
rather than a strict inequality. -/
theorem counterexample_lem_orientation_and_approx_zero :
    let α : RealZRing 2 := 1
    let B : Set (RealZRing 2) := branchOf 2 1 α
    IsBranch 2 1 B ∧ α ∈ B ∧ α ∈ subbranch 2 1 α ∧
      realOrientedArea ((Ipos 2 ^ (-(0 : ℤ))) α) α = 0 := by
  have h1 : (1 : RealZRing 2) ∈ levelSet 2 1 := by
    rw [mem_levelSet_iff, realZRing_norm_eq]; simp
  exact ⟨isBranch_branchOf h1, mem_branchOf_self h1, self_mem_subbranch (by decide) h1, by simp⟩

/-- Strict oriented-area bound $|\langle \alpha, \gamma \rangle| < |\mathrm{N}(\alpha)|$ for
$\gamma \in B_\alpha$ when $z \ge 2$ and $M \ne 0$. -/
theorem lem_dist1 {z M : ℤ} (hz : 2 ≤ z) (hM : M ≠ 0) {B : Set (RealZRing z)}
    (hB : IsBranch z M B) {α γ : RealZRing z} (hα : α ∈ B) (hγ : γ ∈ subbranch z M α) :
    |realOrientedArea α γ| < |α.norm| := by
  have hineq := abs_realOrientedArea_add_le (notMem_three_of_ge_two hz) hM hB hα
    (hB.Ipos_mem (by omega) hα) (subbranch_subset_closedBranch_Ipos hz hM hB hα hγ)
  rw [realOrientedArea_self_Ipos] at hineq
  have hne : realOrientedArea (Ipos z α) γ ≠ 0 := by
    rcases lt_or_gt_of_ne hM with hM_neg | hM_pos
    · exact ne_of_gt ((mem_subbranch_of_nonneg_of_neg (by omega) hM_neg).mp hγ).2.2
    · exact ne_of_lt ((mem_subbranch_of_nonneg_of_pos (by omega) hM_pos).mp hγ).2.2
  have : 0 < |realOrientedArea γ (Ipos z α)| := by
    rw [realOrientedArea_swap, abs_neg]; exact abs_pos.mpr hne
  linarith

/-- Uniqueness of signed $\mathrm{I}_+$-translates inside a subbranch $B_\alpha$: for $z \ge 2$,
$M \ne 0$, $\gamma \in B_\alpha$, $n \in \mathbb{Z}$, and $m \in \{0, 1\}$, we have
$\mathrm{I}_+^n((-1)^m \gamma) \in B_\alpha$ iff $n = 0$ and $m = 0$. -/
theorem lem_uniqueness {z M : ℤ} (hz : 2 ≤ z) (hM : M ≠ 0) {α γ : RealZRing z}
    (hα : α ∈ levelSet z M) (hγ : γ ∈ subbranch z M α) {n : ℤ} {m : ℕ}
    (hm : m = 0 ∨ m = 1) :
    (Ipos z ^ n) (((-1 : ℝ) ^ m) • γ) ∈ subbranch z M α ↔ n = 0 ∧ m = 0 := by
  have hz3 := notMem_three_of_ge_two hz
  have hB := isBranch_branchOf hα; have hαB := mem_branchOf_self hα
  have hγB : γ ∈ branchOf z M α := subbranch_subset_branch_Ipos hz hM hB hαB hγ
  refine ⟨fun hmem ↦ ?_, by rintro ⟨rfl, rfl⟩; simpa using hγ⟩
  have hmemB := subbranch_subset_branch_Ipos hz hM hB hαB hmem
  have hm0 : m = 0 := hm.elim id fun hm1 ↦ False.elim (by
    subst hm1
    have hneg_mem : -((Ipos z ^ n) γ) ∈ branchOf z M α := by
      rw [show -((Ipos z ^ n) γ) = (Ipos z ^ n) (-γ) by
        rw [Ipos_zpow_apply, Ipos_zpow_apply, mul_neg]]; simpa using hmemB
    exact Set.disjoint_left.mp (hB.disjoint_neg hz3 hM) hneg_mem
      ⟨(Ipos z ^ n) γ, hB.Ipos_zpow_mem (by omega) n hγB, rfl⟩)
  subst hm0; set γ' := (Ipos z ^ n) γ
  have hmem' : γ' ∈ subbranch z M α := by simpa [γ'] using hmem
  refine ⟨?_, rfl⟩
  have hstep : ∀ k : ℕ, (k : ℝ) * |α.norm| ≤ |realOrientedArea γ ((Ipos z ^ (k : ℤ)) γ)| := by
    intro k; induction k with
    | zero => simp
    | succ j ih =>
      rcases eq_or_ne j 0 with rfl | hj0
      · simp [realOrientedArea_self_Ipos, mem_levelSet_iff.mp hα,
          mem_levelSet_iff.mp (hB.subset_levelSet hγB)]
      · have h1 := ((lem_orientation_and_approx hz hM hB hγB
          (self_mem_subbranch hM (hB.subset_levelSet hγB))).1 j
          (Nat.one_le_iff_ne_zero.mpr hj0)).1
        rw [realOrientedArea_swap γ ((Ipos z ^ (j : ℤ)) γ), abs_neg,
          realOrientedArea_swap γ ((Ipos z ^ ((j + 1 : ℕ) : ℤ)) γ), abs_neg,
          mem_levelSet_iff.mp (hB.subset_levelSet hγB), ← mem_levelSet_iff.mp hα] at h1
        rw [Nat.cast_add, Nat.cast_one]; linarith
  have hbound_n : (|n| : ℝ) * |α.norm| ≤ |realOrientedArea γ γ'| := by
    rcases le_or_gt 0 n with hn | hn
    · lift n to ℕ using hn; simpa [γ'] using hstep n
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
      have hswap : |realOrientedArea γ γ'| = |realOrientedArea γ ((Ipos z ^ (k : ℤ)) γ)| := by
        dsimp only [γ']; rw [hk, ← realOrientedArea_Ipos_zpow z (k : ℤ) γ ((Ipos z ^ (-(k : ℤ))) γ),
          perm_zpow_cancel, realOrientedArea_swap, abs_neg]
      rw [hswap, hk]; simpa using hstep k
  have hnorm_pos : 0 < |α.norm| :=
    abs_pos.mpr ((mem_levelSet_iff.mp hα) ▸ Int.cast_ne_zero.mpr hM)
  have hα_sign : 0 ≤ realOrientedArea α γ * realOrientedArea α γ' := by
    rcases lt_or_gt_of_ne hM with hM_neg | hM_pos
    · exact mul_nonneg_of_nonpos_of_nonpos
        ((mem_subbranch_of_nonneg_of_neg (by omega) hM_neg).mp hγ).2.1
        ((mem_subbranch_of_nonneg_of_neg (by omega) hM_neg).mp hmem').2.1
    · exact mul_nonneg ((mem_subbranch_of_nonneg_of_pos (by omega) hM_pos).mp hγ).2.1
        ((mem_subbranch_of_nonneg_of_pos (by omega) hM_pos).mp hmem').2.1
  have hsplit : realOrientedArea α γ * realOrientedArea γ' γ ≤ 0 ∨
      realOrientedArea α γ' * realOrientedArea γ γ' ≤ 0 := by
    by_contra hboth; push Not at hboth; rw [realOrientedArea_swap γ' γ] at hboth
    nlinarith [mul_pos hboth.1 hboth.2, hα_sign, sq_nonneg (realOrientedArea γ' γ)]
  have hlt_pair : ∀ {u v : RealZRing z}, u ∈ subbranch z M α → v ∈ subbranch z M α →
      realOrientedArea α u * realOrientedArea v u ≤ 0 → |realOrientedArea u v| < |α.norm| :=
    fun {u v} hu hv hle ↦ by
      have huB := subbranch_subset_branch_Ipos hz hM hB hαB hu
      have hvB := subbranch_subset_branch_Ipos hz hM hB hαB hv
      have ha := lem_dist1 hz hM hB hαB hv
      have hb := abs_realOrientedArea_add_le hz3 hM hB hαB hvB
        (mem_closedBranch_iff.mpr ⟨huB, hle⟩)
      linarith [abs_nonneg (realOrientedArea α u)]
  have hstrict : (|n| : ℝ) * |α.norm| < |α.norm| := by
    rcases hsplit with h1 | h2
    · exact lt_of_le_of_lt hbound_n (hlt_pair hγ hmem' h1)
    · have hbound_n' : (|n| : ℝ) * |α.norm| ≤ |realOrientedArea γ' γ| := by
        rw [realOrientedArea_swap, abs_neg]; exact hbound_n
      exact lt_of_le_of_lt hbound_n' (hlt_pair hmem' hγ h2)
  have habs_int : |n| < 1 := by exact_mod_cast (show (|n| : ℝ) < 1 by nlinarith)
  exact abs_eq_zero.mp (by have := abs_nonneg n; omega)

/-- Descent step on a branch: if $|\langle \alpha, \gamma \rangle| \ge |\mathrm{N}(\alpha)|$ for
$\alpha, \gamma \in B$ ($z \ge 2, M \ne 0$), then moving $\alpha$ by $\mathrm{I}_+$ or
$\mathrm{I}_+^{-1}$ reduces the oriented area by at least $|\mathrm{N}(\alpha)|$. -/
theorem lem_dist2 {z M : ℤ} (hz : 2 ≤ z) (hM : M ≠ 0) {B : Set (RealZRing z)}
    (hB : IsBranch z M B) {α γ : RealZRing z} (hα : α ∈ B) (hγ : γ ∈ B)
    (hge : |α.norm| ≤ |realOrientedArea α γ|) :
    |realOrientedArea (Ipos z α) γ| ≤ |realOrientedArea α γ| - |α.norm| ∨
    |realOrientedArea ((Ipos z)⁻¹ α) γ| ≤ |realOrientedArea α γ| - |α.norm| := by
  have hz3 := notMem_three_of_ge_two hz
  have hα_pos := hB.Ipos_mem (by omega) hα
  have hα_neg : (Ipos z)⁻¹ α ∈ B := by simpa using hB.Ipos_zpow_mem (by omega) (-1) hα
  have hstep_pos := realOrientedArea_self_Ipos z α
  have hstep_neg : realOrientedArea α ((Ipos z)⁻¹ α) = -α.norm := by
    rw [← realOrientedArea_Ipos z α ((Ipos z)⁻¹ α),
      show Ipos z ((Ipos z)⁻¹ α) = α from (Ipos z).apply_symm_apply α,
      realOrientedArea_swap, realOrientedArea_self_Ipos]
  have hnorm_ne : α.norm ≠ 0 := (mem_levelSet_iff.mp (hB.subset_levelSet hα)) ▸
    Int.cast_ne_zero.mpr hM
  have hcb_or : Ipos z α ∈ closedBranch B α γ ∨ (Ipos z)⁻¹ α ∈ closedBranch B α γ := by
    by_contra hneither; push Not at hneither; obtain ⟨h1, h2⟩ := hneither
    have h1' : 0 < α.norm * realOrientedArea γ (Ipos z α) := by
      rw [← hstep_pos]; by_contra hle; push Not at hle
      exact h1 (mem_closedBranch_iff.mpr ⟨hα_pos, hle⟩)
    have h2' : 0 < -α.norm * realOrientedArea γ ((Ipos z)⁻¹ α) := by
      rw [← hstep_neg]; by_contra hle; push Not at hle
      exact h2 (mem_closedBranch_iff.mpr ⟨hα_neg, hle⟩)
    have hopp : realOrientedArea (Ipos z α) γ * realOrientedArea ((Ipos z)⁻¹ α) γ < 0 := by
      rw [realOrientedArea_swap γ (Ipos z α), realOrientedArea_swap γ ((Ipos z)⁻¹ α), neg_mul_neg]
      nlinarith [mul_pos h1' h2', sq_pos_of_ne_zero hnorm_ne]
    rcases le_or_gt 0 (realOrientedArea α γ * realOrientedArea (Ipos z α) γ) with hpos | hneg
    · have ha := abs_realOrientedArea_add_le hz3 hM hB hα hα_neg (mem_closedBranch_iff.mpr ⟨hγ, by
        by_cases h0 : realOrientedArea α γ = 0; · simp [h0]
        · nlinarith [sq_pos_of_ne_zero h0]⟩)
      rw [hstep_neg, abs_neg] at ha
      linarith [abs_pos.mpr (show realOrientedArea γ ((Ipos z)⁻¹ α) ≠ 0 from fun h0 ↦ by
        rw [h0, mul_zero] at h2'; exact lt_irrefl 0 h2')]
    · have ha := abs_realOrientedArea_add_le hz3 hM hB hα hα_pos
        (mem_closedBranch_iff.mpr ⟨hγ, hneg.le⟩)
      rw [hstep_pos] at ha
      linarith [abs_pos.mpr (show realOrientedArea γ (Ipos z α) ≠ 0 from fun h0 ↦ by
        rw [h0, mul_zero] at h1'; exact lt_irrefl 0 h1')]
  rcases hcb_or with hcp | hcn
  · left; have ha := abs_realOrientedArea_add_le hz3 hM hB hα hγ hcp; rw [hstep_pos] at ha; linarith
  · right; have ha := abs_realOrientedArea_add_le hz3 hM hB hα hγ hcn
    rw [hstep_neg, abs_neg] at ha; linarith

/-- Adjacent sign-change lemma: if $|\langle \mathrm{I}_+^n(\alpha), \gamma \rangle| <
|\mathrm{N}(\alpha)|$ for $\alpha, \gamma \in S_M$ ($z \ge 2, M \ne 0$), then $\gamma$ lies
between $\mathrm{I}_+^{n-1}(\alpha)$ and $\mathrm{I}_+^n(\alpha)$ or between
$\mathrm{I}_+^n(\alpha)$ and $\mathrm{I}_+^{n+1}(\alpha)$ (up to antipodal sign). -/
theorem lem_construct_containing_subbranch {z M : ℤ} (hz : 2 ≤ z) (hM : M ≠ 0)
    {α γ : RealZRing z} (hα : α ∈ levelSet z M) (hγ : γ ∈ levelSet z M) {n : ℤ}
    (hlt : |realOrientedArea ((Ipos z ^ n) α) γ| < |α.norm|) :
    realOrientedArea ((Ipos z ^ (n - 1)) α) γ * realOrientedArea ((Ipos z ^ n) α) γ ≤ 0 ∨
    realOrientedArea ((Ipos z ^ (n + 1)) α) γ * realOrientedArea ((Ipos z ^ n) α) γ ≤ 0 := by
  have hz3 := notMem_three_of_ge_two hz
  by_contra hneither; push Not at hneither; obtain ⟨h1, h2⟩ := hneither
  have hB := isBranch_branchOf hα; have hαB := mem_branchOf_self hα
  let a : ℤ → RealZRing z := fun m ↦ (Ipos z ^ m) α
  have hstep_prev : realOrientedArea (a (n - 1)) (a n) = α.norm := by
    have := realOrientedArea_Ipos_zpow_step z (n - 1) α; rwa [sub_add_cancel] at this
  have hstep_next : realOrientedArea (a n) (a (n + 1)) = α.norm :=
    realOrientedArea_Ipos_zpow_step z n α
  have hcore : ∀ γ' ∈ branchOf z M α, |realOrientedArea (a n) γ'| < |α.norm| →
      0 < realOrientedArea (a (n - 1)) γ' * realOrientedArea (a n) γ' →
      0 < realOrientedArea (a (n + 1)) γ' * realOrientedArea (a n) γ' → False := by
    intro γ' hγ'B hlt' h1' h2'
    have hne : realOrientedArea (a n) γ' ≠ 0 := fun h0 ↦ by simp [h0] at h1'
    have hsame : 0 < realOrientedArea γ' (a (n - 1)) * realOrientedArea γ' (a (n + 1)) := by
      rw [realOrientedArea_swap (a (n - 1)) γ', realOrientedArea_swap (a (n + 1)) γ', neg_mul_neg]
      nlinarith [mul_pos h1' h2', sq_pos_of_ne_zero hne]
    have hnorm_ne : α.norm ≠ 0 := (mem_levelSet_iff.mp hα) ▸ Int.cast_ne_zero.mpr hM
    rcases le_or_gt 0 (realOrientedArea γ' (a (n - 1)) * realOrientedArea (a n) (a (n - 1))) with
        hpos | hneg
    · have ha := abs_realOrientedArea_add_le hz3 hM hB hγ'B (hB.Ipos_zpow_mem (by omega) n hαB)
        (mem_closedBranch_iff.mpr ⟨hB.Ipos_zpow_mem (by omega) (n + 1) hαB, by
          rw [realOrientedArea_swap (a (n - 1)) (a n), hstep_prev] at hpos; rw [hstep_next]
          have hne_p : realOrientedArea γ' (a (n - 1)) ≠ 0 := fun h0 ↦ by simp [h0] at hsame
          nlinarith [sq_pos_of_ne_zero hnorm_ne, sq_pos_of_ne_zero hne_p]⟩)
      rw [realOrientedArea_swap (a n) (a (n + 1)), abs_neg, hstep_next,
        realOrientedArea_swap (a n) γ', abs_neg] at ha
      linarith [abs_nonneg (realOrientedArea γ' (a (n + 1)))]
    · have ha := abs_realOrientedArea_add_le hz3 hM hB hγ'B (hB.Ipos_zpow_mem (by omega) n hαB)
        (mem_closedBranch_iff.mpr ⟨hB.Ipos_zpow_mem (by omega) (n - 1) hαB, hneg.le⟩)
      rw [hstep_prev, realOrientedArea_swap (a n) γ', abs_neg] at ha
      linarith [abs_nonneg (realOrientedArea γ' (a (n - 1)))]
  rw [hB.levelSet_eq_union_neg hz3 hM] at hγ
  rcases hγ with hγB | ⟨δ, hδB, rfl⟩
  · exact hcore γ hγB hlt h1 h2
  · exact hcore δ hδB (by simpa using hlt) (by simpa using h1) (by simpa using h2)

/-! ### Section 4.3 (cont.): Subbranch partitions of branches and level sets -/

private theorem Ipos_zero_pow (α : RealZRing 0) :
    (Ipos 0 ^ (1 : ℤ)) α = Ipos 0 α ∧ (Ipos 0 ^ (2 : ℤ)) α = -α ∧
    (Ipos 0 ^ (3 : ℤ)) α = -Ipos 0 α ∧ (Ipos 0 ^ (4 : ℤ)) α = α := by
  have h1 : (Ipos 0 ^ (1 : ℤ)) α = Ipos 0 α := by simp
  have h2 : (Ipos 0 ^ (2 : ℤ)) α = -α := by
    rw [show (2 : ℤ) = 1 + 1 by rfl, ← Ipos_apply_zpow, h1]; ext <;> simp
  have h3 : (Ipos 0 ^ (3 : ℤ)) α = -Ipos 0 α := by
    rw [show (3 : ℤ) = 2 + 1 by rfl, ← Ipos_apply_zpow, h2, Ipos_neg]
  have h4 : (Ipos 0 ^ (4 : ℤ)) α = α := by
    rw [show (4 : ℤ) = 3 + 1 by rfl, ← Ipos_apply_zpow, h3]; ext <;> simp
  exact ⟨h1, h2, h3, h4⟩

private theorem Ipos_one_pow (α : RealZRing 1) :
    (Ipos 1 ^ (1 : ℤ)) α = Ipos 1 α ∧ (Ipos 1 ^ (2 : ℤ)) α = Ipos 1 α - α ∧
    (Ipos 1 ^ (3 : ℤ)) α = -α ∧ (Ipos 1 ^ (4 : ℤ)) α = -Ipos 1 α ∧
    (Ipos 1 ^ (5 : ℤ)) α = α - Ipos 1 α ∧ (Ipos 1 ^ (6 : ℤ)) α = α := by
  have h1 : (Ipos 1 ^ (1 : ℤ)) α = Ipos 1 α := by simp
  have h2 : (Ipos 1 ^ (2 : ℤ)) α = Ipos 1 α - α := by
    rw [show (2 : ℤ) = 1 + 1 by rfl, ← Ipos_apply_zpow, h1]
    exact QuadraticAlgebra.ext (by simp; ring) (by simp)
  have h3 : (Ipos 1 ^ (3 : ℤ)) α = -α := by
    rw [show (3 : ℤ) = 2 + 1 by rfl, ← Ipos_apply_zpow, h2]; ext <;> simp
  have h4 : (Ipos 1 ^ (4 : ℤ)) α = -Ipos 1 α := by
    rw [show (4 : ℤ) = 3 + 1 by rfl, ← Ipos_apply_zpow, h3, Ipos_neg]
  have h5 : (Ipos 1 ^ (5 : ℤ)) α = α - Ipos 1 α := by
    rw [show (5 : ℤ) = 4 + 1 by rfl, ← Ipos_apply_zpow, h4]; ext <;> simp
  have h6 : (Ipos 1 ^ (6 : ℤ)) α = α := by
    rw [show (6 : ℤ) = 5 + 1 by rfl, ← Ipos_apply_zpow, h5]; ext <;> simp
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private theorem part_of_branches_zero {M : ℤ} (hM : 0 < M) {α : RealZRing 0}
    (hα : α ∈ levelSet 0 M) :
    (Finset.Icc (1 : ℕ) 4 : Set ℕ).PairwiseDisjoint
      (fun j ↦ subbranch 0 M ((Ipos 0 ^ (j : ℤ)) α)) ∧
    (⋃ j ∈ Finset.Icc (1 : ℕ) 4, subbranch 0 M ((Ipos 0 ^ (j : ℤ)) α)) = levelSet 0 M := by
  obtain ⟨hp1, hp2, hp3, hp4⟩ := Ipos_zero_pow α
  have hp5 : (Ipos 0 ^ (5 : ℤ)) α = Ipos 0 α := by
    rw [show (5 : ℤ) = 4 + 1 by rfl, ← Ipos_apply_zpow, hp4]
  have hchar : ∀ δ ∈ levelSet 0 M,
      let u := realOrientedArea α δ; let v := realOrientedArea (Ipos 0 α) δ
      (δ ∈ subbranch 0 M ((Ipos 0 ^ (1 : ℤ)) α) ↔ 0 ≤ v ∧ 0 < u) ∧
      (δ ∈ subbranch 0 M ((Ipos 0 ^ (2 : ℤ)) α) ↔ u ≤ 0 ∧ 0 < v) ∧
      (δ ∈ subbranch 0 M ((Ipos 0 ^ (3 : ℤ)) α) ↔ v ≤ 0 ∧ u < 0) ∧
      (δ ∈ subbranch 0 M ((Ipos 0 ^ (4 : ℤ)) α) ↔ 0 ≤ u ∧ v < 0) := fun δ hδ ↦ by
    dsimp only; refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mem_subbranch_of_nonneg_of_pos le_rfl hM, Ipos_apply_zpow, show (1 : ℤ) + 1 = 2 by rfl,
        hp1, hp2]; simp [hδ]
    · rw [mem_subbranch_of_nonneg_of_pos le_rfl hM, Ipos_apply_zpow, show (2 : ℤ) + 1 = 3 by rfl,
        hp2, hp3]; simp [hδ]
    · rw [mem_subbranch_of_nonneg_of_pos le_rfl hM, Ipos_apply_zpow, show (3 : ℤ) + 1 = 4 by rfl,
        hp3, hp4]; simp [hδ]
    · rw [mem_subbranch_of_nonneg_of_pos le_rfl hM, Ipos_apply_zpow, show (4 : ℤ) + 1 = 5 by rfl,
        hp4, hp5]; simp [hδ]
  refine ⟨fun i hi j hj hij ↦ ?_, ?_⟩
  · rw [Function.onFun, Set.disjoint_left]; intro δ hδi hδj
    obtain ⟨hc1, hc2, hc3, hc4⟩ := hchar δ (subbranch_subset_levelSet 0 M _ hδi)
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hi; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj
    interval_cases i <;> interval_cases j <;> first | exact absurd rfl hij |
      (simp only [Nat.cast_ofNat, Nat.cast_one, hc1, hc2, hc3, hc4] at hδi hδj; linarith)
  · ext δ; simp only [Set.mem_iUnion, Finset.mem_Icc]
    refine ⟨fun ⟨j, _, hδj⟩ ↦ subbranch_subset_levelSet 0 M _ hδj, fun hδ ↦ ?_⟩
    obtain ⟨hc1, hc2, hc3, hc4⟩ := hchar δ hδ
    have hne : realOrientedArea α δ ≠ 0 ∨ realOrientedArea (Ipos 0 α) δ ≠ 0 := by
      have hid : realOrientedArea α δ ^ 2 + realOrientedArea (Ipos 0 α) δ ^ 2 = (M : ℝ) ^ 2 := by
        have h1 := mem_levelSet_iff.mp hα; have h2 := mem_levelSet_iff.mp hδ
        rw [realZRing_norm_eq] at h1 h2; rw [realOrientedArea_def, realOrientedArea_def,
          re_Ipos, im_Ipos]; simp only [Int.cast_zero, zero_mul, add_zero] at h1 h2 ⊢; nlinarith
      have hM_ne : (M : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM.ne'
      by_contra h; push Not at h; rw [h.1, h.2] at hid
      nlinarith [sq_pos_of_ne_zero hM_ne]
    rcases le_or_gt 0 (realOrientedArea α δ) with hu | hu <;>
      rcases le_or_gt 0 (realOrientedArea (Ipos 0 α) δ) with hv | hv
    · rcases eq_or_lt_of_le hu with hu0 | hu_pos
      · exact ⟨2, ⟨by omega, by omega⟩, hc2.mpr ⟨hu0.symm.le,
          lt_of_le_of_ne hv (Ne.symm (hne.resolve_left (not_not.mpr hu0.symm)))⟩⟩
      · exact ⟨1, ⟨by omega, by omega⟩, hc1.mpr ⟨hv, hu_pos⟩⟩
    · exact ⟨4, ⟨by omega, by omega⟩, hc4.mpr ⟨hu, hv⟩⟩
    · rcases eq_or_lt_of_le hv with hv0 | hv_pos
      · exact ⟨3, ⟨by omega, by omega⟩, hc3.mpr ⟨hv0.symm.le, hu⟩⟩
      · exact ⟨2, ⟨by omega, by omega⟩, hc2.mpr ⟨hu.le, hv_pos⟩⟩
    · exact ⟨3, ⟨by omega, by omega⟩, hc3.mpr ⟨hv.le, hu⟩⟩

private theorem part_of_branches_one {M : ℤ} (hM : 0 < M) {α : RealZRing 1}
    (hα : α ∈ levelSet 1 M) :
    (Finset.Icc (1 : ℕ) 6 : Set ℕ).PairwiseDisjoint
      (fun j ↦ subbranch 1 M ((Ipos 1 ^ (j : ℤ)) α)) ∧
    (⋃ j ∈ Finset.Icc (1 : ℕ) 6, subbranch 1 M ((Ipos 1 ^ (j : ℤ)) α)) = levelSet 1 M := by
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩ := Ipos_one_pow α
  have hp7 : (Ipos 1 ^ (7 : ℤ)) α = Ipos 1 α := by
    rw [show (7 : ℤ) = 6 + 1 by rfl, ← Ipos_apply_zpow, hp6]
  have hsub_area : ∀ u v δ : RealZRing 1,
      realOrientedArea (u - v) δ = realOrientedArea u δ - realOrientedArea v δ := fun u v δ ↦ by
    rw [sub_eq_add_neg, realOrientedArea_add_left, realOrientedArea_neg_left, sub_eq_add_neg]
  have hchar : ∀ δ ∈ levelSet 1 M,
      let u := realOrientedArea α δ; let v := realOrientedArea (Ipos 1 α) δ
      (δ ∈ subbranch 1 M ((Ipos 1 ^ (1 : ℤ)) α) ↔ 0 ≤ v ∧ v < u) ∧
      (δ ∈ subbranch 1 M ((Ipos 1 ^ (2 : ℤ)) α) ↔ u ≤ v ∧ 0 < u) ∧
      (δ ∈ subbranch 1 M ((Ipos 1 ^ (3 : ℤ)) α) ↔ u ≤ 0 ∧ 0 < v) ∧
      (δ ∈ subbranch 1 M ((Ipos 1 ^ (4 : ℤ)) α) ↔ v ≤ 0 ∧ u < v) ∧
      (δ ∈ subbranch 1 M ((Ipos 1 ^ (5 : ℤ)) α) ↔ v ≤ u ∧ u < 0) ∧
      (δ ∈ subbranch 1 M ((Ipos 1 ^ (6 : ℤ)) α) ↔ 0 ≤ u ∧ v < 0) := fun δ hδ ↦ by
    dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [mem_subbranch_of_nonneg_of_pos (by omega) hM, Ipos_apply_zpow,
        show (1 : ℤ) + 1 = 2 by rfl, hp1, hp2, hsub_area]; simp [hδ]
    · rw [mem_subbranch_of_nonneg_of_pos (by omega) hM, Ipos_apply_zpow,
        show (2 : ℤ) + 1 = 3 by rfl, hp2, hp3, hsub_area]; simp [hδ, sub_nonneg]
    · rw [mem_subbranch_of_nonneg_of_pos (by omega) hM, Ipos_apply_zpow,
        show (3 : ℤ) + 1 = 4 by rfl, hp3, hp4]; simp [hδ]
    · rw [mem_subbranch_of_nonneg_of_pos (by omega) hM, Ipos_apply_zpow,
        show (4 : ℤ) + 1 = 5 by rfl, hp4, hp5, hsub_area]; simp [hδ]
    · rw [mem_subbranch_of_nonneg_of_pos (by omega) hM, Ipos_apply_zpow,
        show (5 : ℤ) + 1 = 6 by rfl, hp5, hp6, hsub_area]; simp [hδ, sub_nonneg]
    · rw [mem_subbranch_of_nonneg_of_pos (by omega) hM, Ipos_apply_zpow,
        show (6 : ℤ) + 1 = 7 by rfl, hp6, hp7]; simp [hδ]
  refine ⟨fun i hi j hj hij ↦ ?_, ?_⟩
  · rw [Function.onFun, Set.disjoint_left]; intro δ hδi hδj
    obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := hchar δ (subbranch_subset_levelSet 1 M _ hδi)
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hi; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj
    interval_cases i <;> interval_cases j <;> first | exact absurd rfl hij |
      (simp only [Nat.cast_ofNat, Nat.cast_one, hc1, hc2, hc3, hc4, hc5, hc6] at hδi hδj; linarith)
  · ext δ; simp only [Set.mem_iUnion, Finset.mem_Icc]
    refine ⟨fun ⟨j, _, hδj⟩ ↦ subbranch_subset_levelSet 1 M _ hδj, fun hδ ↦ ?_⟩
    obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := hchar δ hδ
    have hne : realOrientedArea α δ ≠ 0 ∨ realOrientedArea (Ipos 1 α) δ ≠ 0 := by
      have hid : realOrientedArea α δ ^ 2 - realOrientedArea α δ * realOrientedArea (Ipos 1 α) δ +
          realOrientedArea (Ipos 1 α) δ ^ 2 = (M : ℝ) ^ 2 := by
        have h1 := mem_levelSet_iff.mp hα; have h2 := mem_levelSet_iff.mp hδ
        rw [realZRing_norm_eq] at h1 h2; rw [realOrientedArea_def, realOrientedArea_def,
          re_Ipos, im_Ipos]; simp only [Int.cast_one, one_mul] at h1 h2 ⊢
        calc _ = (α.re ^ 2 + α.re * α.im + α.im ^ 2) * (δ.re ^ 2 + δ.re * δ.im + δ.im ^ 2) := by
              ring
          _ = (M : ℝ) ^ 2 := by rw [h1, h2]; ring
      have hM_ne : (M : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM.ne'
      by_contra h; push Not at h; rw [h.1, h.2] at hid
      nlinarith [sq_pos_of_ne_zero hM_ne]
    set u := realOrientedArea α δ; set v := realOrientedArea (Ipos 1 α) δ
    by_cases hv : 0 ≤ v
    · by_cases hvu : v < u
      · exact ⟨1, ⟨by omega, by omega⟩, hc1.mpr ⟨hv, hvu⟩⟩
      · by_cases hu : 0 < u
        · exact ⟨2, ⟨by omega, by omega⟩, hc2.mpr ⟨le_of_not_gt hvu, hu⟩⟩
        · rcases eq_or_lt_of_le hv with hv0 | hv_pos
          · rcases lt_or_eq_of_le (le_of_not_gt hu) with hu_neg | hu0
            · exact ⟨4, ⟨by omega, by omega⟩, hc4.mpr ⟨hv0.symm.le, by linarith⟩⟩
            · exact False.elim (hne.elim (· hu0) (· hv0.symm))
          · exact ⟨3, ⟨by omega, by omega⟩, hc3.mpr ⟨le_of_not_gt hu, hv_pos⟩⟩
    · push Not at hv
      by_cases hu : 0 ≤ u
      · exact ⟨6, ⟨by omega, by omega⟩, hc6.mpr ⟨hu, hv⟩⟩
      · push Not at hu
        by_cases huv : u < v
        · exact ⟨4, ⟨by omega, by omega⟩, hc4.mpr ⟨hv.le, huv⟩⟩
        · exact ⟨5, ⟨by omega, by omega⟩, hc5.mpr ⟨le_of_not_gt huv, hu⟩⟩

private theorem part_of_branches_ge_two {z M : ℤ} (hz : 2 ≤ z) (hM : M ≠ 0)
    {B : Set (RealZRing z)} (hB : IsBranch z M B) {α : RealZRing z} (hα : α ∈ B) :
    ((Set.univ : Set ℤ).PairwiseDisjoint (fun j ↦ subbranch z M ((Ipos z ^ j) α)) ∧
      (⋃ j : ℤ, subbranch z M ((Ipos z ^ j) α)) = B) ∧
    ((Set.univ ×ˢ ({-1, 1} : Set ℤ)).PairwiseDisjoint
        (fun p : ℤ × ℤ ↦ subbranch z M ((Ipos z ^ p.1) (p.2 • α))) ∧
      (⋃ j : ℤ, ⋃ k ∈ ({-1, 1} : Set ℤ), subbranch z M ((Ipos z ^ j) (k • α))) =
        levelSet z M) := by
  have hz3 := notMem_three_of_ge_two hz; have hαM := hB.subset_levelSet hα
  have hnorm_pos : 0 < |α.norm| :=
    abs_pos.mpr ((mem_levelSet_iff.mp hαM) ▸ Int.cast_ne_zero.mpr hM)
  let a : ℤ → RealZRing z := fun m ↦ (Ipos z ^ m) α
  have hexists_small : ∀ δ ∈ B, ∃ n : ℤ, |realOrientedArea (a n) δ| < |α.norm| := fun δ hδB ↦ by
    have hstep_ind : ∀ k : ℕ, ∀ β ∈ B, ∃ n : ℤ,
        |realOrientedArea ((Ipos z ^ n) β) δ| < |α.norm| ∨
        |realOrientedArea ((Ipos z ^ n) β) δ| ≤ |realOrientedArea β δ| - (k : ℝ) * |α.norm| := by
      intro k; induction k with
      | zero => intro β _; exact ⟨0, Or.inr (by simp)⟩
      | succ m ih =>
        intro β hβ
        have hnorm_eq : β.norm = α.norm := by
          rw [mem_levelSet_iff.mp (hB.subset_levelSet hβ), mem_levelSet_iff.mp hαM]
        by_cases hlt : |realOrientedArea β δ| < |β.norm|
        · exact ⟨0, Or.inl (by simpa [hnorm_eq] using hlt)⟩
        · rcases lem_dist2 hz hM hB hβ hδB (le_of_not_gt hlt) with hpos | hneg
          · obtain ⟨n, hn | hn⟩ := ih (Ipos z β) (hB.Ipos_mem (by omega) hβ)
            · exact ⟨n + 1, Or.inl (by rw [zpow_add_one, Equiv.Perm.mul_apply]; exact hn)⟩
            · refine ⟨n + 1, Or.inr ?_⟩
              rw [zpow_add_one, Equiv.Perm.mul_apply, Nat.cast_add, Nat.cast_one]
              rw [hnorm_eq] at hpos; linarith
          · obtain ⟨n, hn | hn⟩ := ih ((Ipos z)⁻¹ β)
              (by simpa using hB.Ipos_zpow_mem (by omega) (-1) hβ)
            · exact ⟨n - 1, Or.inl (by rw [zpow_sub_one, Equiv.Perm.mul_apply]; exact hn)⟩
            · refine ⟨n - 1, Or.inr ?_⟩
              rw [zpow_sub_one, Equiv.Perm.mul_apply, Nat.cast_add, Nat.cast_one]
              rw [hnorm_eq] at hneg; linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (|realOrientedArea α δ| / |α.norm|)
    obtain ⟨n, hn | hn⟩ := hstep_ind k α hα
    · exact ⟨n, hn⟩
    · refine ⟨n, ?_⟩
      have hdiv := (div_lt_iff₀ hnorm_pos).mp hk
      linarith [abs_nonneg (realOrientedArea ((Ipos z ^ n) α) δ)]
  have hcover_B : ∀ δ ∈ B, ∃ j : ℤ, δ ∈ subbranch z M (a j) := fun δ hδB ↦ by
    obtain ⟨n, hn⟩ := hexists_small δ hδB
    have hδM := hB.subset_levelSet hδB
    have hsub_iff : ∀ {β : RealZRing z}, δ ∈ subbranch z M β ↔
        0 ≤ (M : ℝ) * realOrientedArea β δ ∧
          (M : ℝ) * realOrientedArea (Ipos z β) δ < 0 := fun {β} ↦ by
      rcases lt_or_gt_of_ne hM with hM_neg | hM_pos
      · have hMr : (M : ℝ) < 0 := by exact_mod_cast hM_neg
        rw [mem_subbranch_of_nonneg_of_neg (by omega) hM_neg]
        exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨mul_nonneg_of_nonpos_of_nonpos hMr.le h1,
            mul_neg_of_neg_of_pos hMr h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨hδM, by nlinarith, by nlinarith⟩⟩
      · have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
        rw [mem_subbranch_of_nonneg_of_pos (by omega) hM_pos]
        exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨mul_nonneg hMr.le h1, mul_neg_of_pos_of_neg hMr h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨hδM, by nlinarith, by nlinarith⟩⟩
    have hmem_of_pair : ∀ m : ℤ, realOrientedArea (a m) δ * realOrientedArea (a (m + 1)) δ ≤ 0 →
        ∃ j : ℤ, δ ∈ subbranch z M (a j) := fun m hprod ↦ by
      by_cases h0 : realOrientedArea (a (m + 1)) δ = 0
      · rcases lem_orient_prod_zero hM (Ipos_zpow_mem_levelSet_iff.mpr hαM) hδM h0 with hneg | rfl
        · exact False.elim (Set.disjoint_left.mp (hB.disjoint_neg hz3 hM) hδB
            ⟨a (m + 1), hB.Ipos_zpow_mem (by omega) (m + 1) hα, hneg.symm⟩)
        · exact ⟨m + 1, self_mem_subbranch hM (Ipos_zpow_mem_levelSet_iff.mpr hαM)⟩
      · have hI : Ipos z (a m) = a (m + 1) := Ipos_apply_zpow z m α
        have hM_ne : (M : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM
        have hs_prod : ((M : ℝ) * realOrientedArea (a m) δ) *
            ((M : ℝ) * realOrientedArea (a (m + 1)) δ) ≤ 0 := by
          have : 0 ≤ (M : ℝ) ^ 2 := sq_nonneg _; nlinarith
        rcases lt_or_gt_of_ne (mul_ne_zero hM_ne h0) with hneg | hpos
        · exact ⟨m, hsub_iff.mpr ⟨by nlinarith, by rwa [hI]⟩⟩
        · exact False.elim (Set.disjoint_left.mp (hB.disjoint_neg hz3 hM) hδB
            (subbranch_subset_branch_Ipos hz hM hB.neg_image
              ⟨a m, hB.Ipos_zpow_mem (by omega) m hα, rfl⟩
              (hsub_iff (β := -(a m)).mpr ⟨by rw [realOrientedArea_neg_left]; nlinarith,
                by rw [Ipos_neg, hI, realOrientedArea_neg_left]; linarith⟩)))
    rcases lem_construct_containing_subbranch hz hM hαM hδM hn with hleft | hright
    · exact hmem_of_pair (n - 1) (by rwa [sub_add_cancel])
    · exact hmem_of_pair n (by rwa [mul_comm])
  have hdisj_full : (Set.univ ×ˢ ({-1, 1} : Set ℤ)).PairwiseDisjoint
      (fun p : ℤ × ℤ ↦ subbranch z M ((Ipos z ^ p.1) (p.2 • α))) := by
    rintro ⟨j₁, k₁⟩ ⟨_, hk₁⟩ ⟨j₂, k₂⟩ ⟨_, hk₂⟩ hne
    rw [Function.onFun, Set.disjoint_left]; intro δ hδ₁ hδ₂; dsimp only at hδ₁ hδ₂
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk₁ hk₂
    have hk_mem : ∀ k : ℤ, k = -1 ∨ k = 1 → k • α ∈ levelSet z M := by
      rintro k (rfl | rfl) <;> [simpa using neg_mem_levelSet_iff.mpr hαM; simpa using hαM]
    have hk_eq : k₁ = k₂ := by
      have hsub : ∀ (j k : ℤ), k = -1 ∨ k = 1 → δ ∈ subbranch z M ((Ipos z ^ j) (k • α)) →
          δ ∈ branchOf z M (k • α) := fun j k hk hδ ↦
        subbranch_subset_branch_Ipos hz hM (isBranch_branchOf (hk_mem k hk))
          ((isBranch_branchOf (hk_mem k hk)).Ipos_zpow_mem (by omega) j
            (mem_branchOf_self (hk_mem k hk))) hδ
      have h1 := hsub j₁ k₁ hk₁ hδ₁; have h2 := hsub j₂ k₂ hk₂ hδ₂
      rcases hk₁ with rfl | rfl <;> rcases hk₂ with rfl | rfl
      · rfl
      · simp only [neg_one_zsmul, one_zsmul] at h1 h2; rw [← neg_image_branchOf] at h1
        exact False.elim (Set.disjoint_left.mp ((isBranch_branchOf hαM).disjoint_neg hz3 hM) h2 h1)
      · simp only [neg_one_zsmul, one_zsmul] at h1 h2; rw [← neg_image_branchOf] at h2
        exact False.elim (Set.disjoint_left.mp ((isBranch_branchOf hαM).disjoint_neg hz3 hM) h1 h2)
      · rfl
    subst hk_eq; have hj_ne : j₁ ≠ j₂ := fun hj ↦ hne (Prod.ext hj rfl)
    have hshift1 : (Ipos z ^ (-j₁)) δ ∈ subbranch z M (k₁ • α) := by
      rwa [← Ipos_zpow_mem_subbranch_iff (n := j₁), perm_zpow_cancel]
    have hshift2 : (Ipos z ^ (j₁ - j₂)) ((Ipos z ^ (-j₁)) δ) ∈ subbranch z M (k₁ • α) := by
      rw [← Ipos_zpow_mem_subbranch_iff (n := j₂)]
      have hcomp : (Ipos z ^ j₂) ((Ipos z ^ (j₁ - j₂)) ((Ipos z ^ (-j₁)) δ)) = δ := by
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add,
          show j₂ + (j₁ - j₂) + -j₁ = 0 by omega, zpow_zero]; rfl
      rwa [hcomp]
    have huniq := (lem_uniqueness hz hM (hk_mem k₁ hk₁) hshift1 (n := j₁ - j₂) (m := 0)
      (Or.inl rfl)).mp (by simpa using hshift2)
    exact hj_ne (by omega)
  refine ⟨⟨fun j₁ _ j₂ _ hne ↦ by
      simpa only [Function.onFun, one_zsmul] using hdisj_full (show (j₁, (1 : ℤ)) ∈ _ by simp)
        (show (j₂, (1 : ℤ)) ∈ _ by simp) (by simp [hne]),
    by ext δ; simp only [Set.mem_iUnion]
       exact ⟨fun ⟨j, hj⟩ ↦ subbranch_subset_branch_Ipos hz hM hB
         (hB.Ipos_zpow_mem (by omega) j hα) hj, hcover_B δ⟩⟩,
    ⟨hdisj_full, by
      ext δ; simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨j, k, _, hδ⟩ ↦ subbranch_subset_levelSet z M _ hδ, fun hδ ↦ ?_⟩
      rw [hB.levelSet_eq_union_neg hz3 hM] at hδ
      rcases hδ with hδB | ⟨γ, hγB, rfl⟩
      · obtain ⟨j, hj⟩ := hcover_B δ hδB; exact ⟨j, 1, Or.inr rfl, by simpa using hj⟩
      · obtain ⟨j, hj⟩ := hcover_B γ hγB
        refine ⟨j, -1, Or.inl rfl, ?_⟩
        rw [show (Ipos z ^ j) ((-1 : ℤ) • α) = -(a j) by
          dsimp only [a]; rw [neg_one_zsmul, Ipos_zpow_apply, Ipos_zpow_apply, mul_neg]]
        exact neg_mem_subbranch_neg_iff.mpr hj⟩⟩

/-- Canonical subbranch partitions of `levelSet z M` and branches $B \subseteq S_M$ for $z \ge 0$
and $M \ne 0$. -/
theorem prop_part_of_branches {z M : ℤ} (hM : M ≠ 0) {α : RealZRing z} (hα : α ∈ levelSet z M) :
    (z = 0 → 0 < M →
      (Finset.Icc (1 : ℕ) 4 : Set ℕ).PairwiseDisjoint
        (fun j ↦ subbranch z M ((Ipos z ^ (j : ℤ)) α)) ∧
      (⋃ j ∈ Finset.Icc (1 : ℕ) 4, subbranch z M ((Ipos z ^ (j : ℤ)) α)) = levelSet z M) ∧
    (z = 1 → 0 < M →
      (Finset.Icc (1 : ℕ) 6 : Set ℕ).PairwiseDisjoint
        (fun j ↦ subbranch z M ((Ipos z ^ (j : ℤ)) α)) ∧
      (⋃ j ∈ Finset.Icc (1 : ℕ) 6, subbranch z M ((Ipos z ^ (j : ℤ)) α)) = levelSet z M) ∧
    (1 < z → ∀ {B : Set (RealZRing z)}, IsBranch z M B → α ∈ B →
      ((Set.univ : Set ℤ).PairwiseDisjoint (fun j ↦ subbranch z M ((Ipos z ^ j) α)) ∧
        (⋃ j : ℤ, subbranch z M ((Ipos z ^ j) α)) = B) ∧
      ((Set.univ ×ˢ ({-1, 1} : Set ℤ)).PairwiseDisjoint
          (fun p : ℤ × ℤ ↦ subbranch z M ((Ipos z ^ p.1) (p.2 • α))) ∧
        (⋃ j : ℤ, ⋃ k ∈ ({-1, 1} : Set ℤ), subbranch z M ((Ipos z ^ j) (k • α))) =
          levelSet z M)) :=
  ⟨by rintro rfl hMpos; exact part_of_branches_zero hMpos hα,
    by rintro rfl hMpos; exact part_of_branches_one hMpos hα,
    fun hz _ hB hαB ↦ part_of_branches_ge_two (by omega) hM hB hαB⟩

/-- Canonical subbranch partitions of `levelSet z M` and branches $B \subseteq S_M$ for $z \le 0$
and $M \ne 0$, using $\mathrm{I}_-$. -/
theorem coro_neg_partition {z M : ℤ} (hM : M ≠ 0) {α : RealZRing z} (hα : α ∈ levelSet z M) :
    (z = 0 → 0 < M →
      (Finset.Icc (1 : ℕ) 4 : Set ℕ).PairwiseDisjoint
        (fun j ↦ subbranch z M ((Ineg z ^ (j : ℤ)) α)) ∧
      (⋃ j ∈ Finset.Icc (1 : ℕ) 4, subbranch z M ((Ineg z ^ (j : ℤ)) α)) = levelSet z M) ∧
    (z = -1 → 0 < M →
      (Finset.Icc (1 : ℕ) 6 : Set ℕ).PairwiseDisjoint
        (fun j ↦ subbranch z M ((Ineg z ^ (j : ℤ)) α)) ∧
      (⋃ j ∈ Finset.Icc (1 : ℕ) 6, subbranch z M ((Ineg z ^ (j : ℤ)) α)) = levelSet z M) ∧
    (z < -1 → ∀ {B : Set (RealZRing z)}, IsBranch z M B → α ∈ B →
      ((Set.univ : Set ℤ).PairwiseDisjoint (fun j ↦ subbranch z M ((Ineg z ^ j) α)) ∧
        (⋃ j : ℤ, subbranch z M ((Ineg z ^ j) α)) = B) ∧
      ((Set.univ ×ˢ ({-1, 1} : Set ℤ)).PairwiseDisjoint
          (fun p : ℤ × ℤ ↦ subbranch z M ((Ineg z ^ p.1) (p.2 • α))) ∧
        (⋃ j : ℤ, ⋃ k ∈ ({-1, 1} : Set ℤ), subbranch z M ((Ineg z ^ j) (k • α))) =
          levelSet z M)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl hMpos
    obtain ⟨hdisj, hunion⟩ := part_of_branches_zero hMpos hα
    have hIn : Ineg 0 = (Ipos 0)⁻¹ :=
      Equiv.Perm.ext fun β ↦ by rw [QuadraticAlgebra.ext_iff, re_Ipos_inv, im_Ipos_inv]; simp
    have hpow4 : Ipos 0 ^ (4 : ℤ) = 1 := Equiv.Perm.ext fun β ↦ (Ipos_zero_pow β).2.2.2
    have hcyc : ∀ k : ℤ, (Ipos 0 ^ (k + 4)) α = (Ipos 0 ^ k) α := fun k ↦ by
      rw [zpow_add, hpow4, mul_one]
    let f : ℕ → ℕ := fun j ↦ if j = 4 then 4 else 4 - j
    have hmap : ∀ j ∈ Finset.Icc (1 : ℕ) 4, (Ineg 0 ^ (j : ℤ)) α = (Ipos 0 ^ (f j : ℤ)) α := by
      intro j hj; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj; rw [hIn, inv_zpow, ← zpow_neg]
      interval_cases j
      · simpa [f] using (hcyc (-1)).symm
      · simpa [f] using (hcyc (-2)).symm
      · simpa [f] using (hcyc (-3)).symm
      · have h0 := hcyc (-4); have h4 := hcyc 0
        simpa [f] using h0.symm.trans h4.symm
    have hf_mem : ∀ j ∈ Finset.Icc (1 : ℕ) 4, f j ∈ Finset.Icc (1 : ℕ) 4 := fun j hj ↦ by
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj; rw [Finset.mem_Icc]; dsimp only [f]
      split_ifs <;> omega
    have hf_inv : ∀ j ∈ Finset.Icc (1 : ℕ) 4, f (f j) = j := fun j hj ↦ by
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj; dsimp only [f]; split_ifs <;> omega
    refine ⟨fun i hi j hj hij ↦ ?_, ?_⟩
    · have hi' := Finset.mem_coe.mp hi; have hj' := Finset.mem_coe.mp hj
      rw [Function.onFun, hmap i hi', hmap j hj']
      exact hdisj (Finset.mem_coe.mpr (hf_mem i hi')) (Finset.mem_coe.mpr (hf_mem j hj'))
        fun heq ↦ hij (by rw [← hf_inv i hi', ← hf_inv j hj', heq])
    · rw [← hunion]; ext δ; simp only [Set.mem_iUnion]
      refine ⟨by rintro ⟨j, hj, hδ⟩; exact ⟨f j, hf_mem j hj, by rwa [← hmap j hj]⟩, ?_⟩
      rintro ⟨j, hj, hδ⟩
      exact ⟨f j, hf_mem j hj, by rw [hmap _ (hf_mem j hj), hf_inv j hj]; exact hδ⟩
  · rintro rfl hMpos
    have hα_phi : Phi (-1) α ∈ levelSet (-(-1 : ℤ)) M := by
      rw [mem_levelSet_iff, norm_Phi]; exact mem_levelSet_iff.mp hα
    obtain ⟨hdisj, hunion⟩ := part_of_branches_one hMpos hα_phi
    have hsub_phi : ∀ j : ℕ, Phi (-1) '' subbranch (-1) M ((Ineg (-1) ^ (j : ℤ)) α) =
        subbranch 1 M ((Ipos 1 ^ (j : ℤ)) (Phi (-1) α)) := fun j ↦ by
      rw [Phi_image_subbranch (by decide), Phi_Ineg_zpow]; rfl
    refine ⟨pairwiseDisjoint_of_image hsub_phi hdisj, ?_⟩
    apply Set.image_injective.mpr (Phi (-1)).injective
    rw [Set.image_iUnion₂, Phi_image_levelSet]
    change (⋃ i ∈ Finset.Icc (1 : ℕ) 6,
      Phi (-1) '' subbranch (-1) M ((Ineg (-1) ^ (i : ℤ)) α)) = levelSet 1 M
    simpa only [hsub_phi] using hunion
  · intro hz B hB hαB
    obtain ⟨⟨hdisjB, hunionB⟩, ⟨hdisjF, hunionF⟩⟩ :=
      part_of_branches_ge_two (z := -z) (by omega) hM hB.Phi_image ⟨α, hαB, rfl⟩
    have hsub_phi : ∀ (j k : ℤ), Phi z '' subbranch z M ((Ineg z ^ j) (k • α)) =
        subbranch (-z) M ((Ipos (-z) ^ j) (k • Phi z α)) := fun j k ↦ by
      rw [Phi_image_subbranch (by omega), Phi_Ineg_zpow, map_zsmul]
    have hsub_phi1 : ∀ j : ℤ, Phi z '' subbranch z M ((Ineg z ^ j) α) =
        subbranch (-z) M ((Ipos (-z) ^ j) (Phi z α)) := fun j ↦ by
      simpa only [one_zsmul] using hsub_phi j 1
    refine ⟨⟨pairwiseDisjoint_of_image hsub_phi1 hdisjB,
      Set.image_injective.mpr (Phi z).injective
        (by rw [Set.image_iUnion]; simpa only [hsub_phi1] using hunionB)⟩,
      ⟨pairwiseDisjoint_of_image (fun p : ℤ × ℤ ↦ hsub_phi p.1 p.2) hdisjF,
      Set.image_injective.mpr (Phi z).injective (by
        rw [Set.image_iUnion, Phi_image_levelSet]
        have : ∀ j : ℤ,
            Phi z '' (⋃ k ∈ ({-1, 1} : Set ℤ), subbranch z M ((Ineg z ^ j) (k • α))) =
              ⋃ k ∈ ({-1, 1} : Set ℤ), subbranch (-z) M ((Ipos (-z) ^ j) (k • Phi z α)) :=
          fun j ↦ by rw [Set.image_iUnion₂]; simp only [hsub_phi]
        simpa only [this] using hunionF)⟩⟩

end Papers.arxiv_2411_00649
