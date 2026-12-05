module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Bardakov, A. L. Iskra, "Orders of
   products of horizontal class transpositions", arXiv:2409.13341,
   https://arxiv.org/abs/2409.13341. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.ClassTransposition
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Data.Int.GCD
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.GroupTheory.Perm.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# The Subgroup $CT_\infty$ and Remainder of Section 3

This module formalizes the remainder of Section 3 of V. G. Bardakov and A. L. Iskra, *Orders of
products of horizontal class transpositions* (`arXiv:2409.13341`): splitting of class
transpositions (Proposition `\ref{l}`), $CT_\infty$ and finite reduction to $S_N$
(Proposition `\ref{p2}`), worked dihedral examples ($D_4$ and $D_6$), and the coincidence
$CT_\infty = CT_{\mathrm{int}}(\mathbb{Z})$ (Proposition `\ref{p3}`).

## Main declarations

- `classTransposition_split_disjoint`, `classTransposition_eq_prod_split`,
  `split_residue_bounds`, `split_residue_lt`, `classTransposition_fin_eq_prod_split`,
  `horizClassTransposition_eq_prod_split`.
- `ctInfinity`, `ctInfinity_eq_closure`, `horizClassTransposition_mem_ctInfinity`,
  `horizontalClassTranspositionGroup_le_ctInfinity`, `ctInfinity_le_classTranspositionGroup`,
  `listLcm`, `orderOf_listProd_horizClassTransposition`, `orderOf_mul_horizClassTransposition`,
  `isOfFinOrder_of_mem_ctInfinity`, `finite_closure_of_subset_ctInfinity`.
- `orderOf_example_one`, `dihedral_example_one`, `example_one_trans_apply`,
  `orderOf_example_two`, `dihedral_example_two`, `example_two_trans_apply`.
- `IsAffineOnResidueClass`, `isAffineOnResidueClass_iff_div`, `IsAffineOnResidueClassesMod`,
  `IsAffineOnResidueClasses`, `residueAffineModulus`, `residueAffineDivisor`,
  `IsIntegralResidueAffine`, `ctIntGroup`, `ctInfinity_eq_ctIntGroup`.

## Source correspondence & errata

`main.tex` lines 220–359. All statements hold as written; in the
proof of Proposition `\ref{p3}`, `main.tex` writes $\frac{(n+r_2-r_1)m_2}{m_1}$ instead of
$\frac{m_2 n + m_1 r_2 - m_2 r_1}{m_1}$ and omits dividing out $\gcd$, which we avoid via exact
integer multiplication and reduced divisors.
-/

@[expose] public section

namespace Papers.arxiv_2409_13341

open Equiv (Perm)
open Equiv.Perm

/-! ### 1. Splitting of general class transpositions -/

private lemma mem_residueClass_of_mem_split {r : ℤ} {m n : ℕ} {k z : ℤ}
    (hz : z ∈ Int.residueClass (r + k * (m : ℤ)) (n * m)) : z ∈ Int.residueClass r m := by
  obtain ⟨l, hl⟩ := Int.mem_residueClass_iff.mp hz
  exact ⟨k + l * (n : ℤ), by rw [hl]; push_cast; ring⟩

/-- Splitting a disjoint pair `r₁(m₁)`, `r₂(m₂)` by step `n` preserves disjointness on each
translate `(r₁ + k * m₁)(n * m₁)` and `(r₂ + k * m₂)(n * m₂)`. -/
theorem classTransposition_split_disjoint {r₁ r₂ : ℤ} {m₁ m₂ : ℕ}
    (hdisj : Disjoint (Int.residueClass r₁ m₁) (Int.residueClass r₂ m₂)) (n : ℕ) (k : ℤ) :
    Disjoint (Int.residueClass (r₁ + k * (m₁ : ℤ)) (n * m₁))
      (Int.residueClass (r₂ + k * (m₂ : ℤ)) (n * m₂)) :=
  Set.disjoint_left.mpr fun _ hz₁ hz₂ ↦ Set.disjoint_left.mp hdisj
    (mem_residueClass_of_mem_split hz₁) (mem_residueClass_of_mem_split hz₂)

private lemma residueClass_split_disjoint_of_ne {r : ℤ} {m n : ℕ} (hm : 0 < m)
    {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂) :
    Disjoint (Int.residueClass (r + (k₁ : ℤ) * (m : ℤ)) (n * m))
      (Int.residueClass (r + (k₂ : ℤ) * (m : ℤ)) (n * m)) := by
  rw [Set.disjoint_left]; intro z hz₁ hz₂
  obtain ⟨l₁, hl₁⟩ := Int.mem_residueClass_iff.mp hz₁
  obtain ⟨l₂, hl₂⟩ := Int.mem_residueClass_iff.mp hz₂
  have hdiff : ((k₁ : ℤ) + l₁ * (n : ℤ) - ((k₂ : ℤ) + l₂ * (n : ℤ))) * (m : ℤ) = 0 := by
    push_cast at hl₁ hl₂; linarith
  have hq : (k₁ : ℤ) + l₁ * (n : ℤ) = (k₂ : ℤ) + l₂ * (n : ℤ) := by
    rcases mul_eq_zero.mp hdiff with h | h
    · linarith
    · omega
  have hmod := congrArg (· % (n : ℤ)) hq
  rw [Int.add_mul_emod_self_right, Int.add_mul_emod_self_right,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr k₁.isLt),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr k₂.isLt)] at hmod
  exact hne (Fin.ext (Int.ofNat.inj hmod))

/-- Pairwise commutativity of the split class transpositions indexed by `Fin n`. -/
theorem classTransposition_split_pairwise_commute {r₁ r₂ : ℤ} {m₁ m₂ n : ℕ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdisj : Disjoint (Int.residueClass r₁ m₁) (Int.residueClass r₂ m₂)) (hn : 0 < n) :
    (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise fun k₁ k₂ ↦ Commute
      (classTransposition (r₁ + (k₁ : ℤ) * (m₁ : ℤ)) (n * m₁)
        (r₂ + (k₁ : ℤ) * (m₂ : ℤ)) (n * m₂) (Nat.mul_pos hn hm₁) (Nat.mul_pos hn hm₂)
        (classTransposition_split_disjoint hdisj n (k₁ : ℤ)))
      (classTransposition (r₁ + (k₂ : ℤ) * (m₁ : ℤ)) (n * m₁)
        (r₂ + (k₂ : ℤ) * (m₂ : ℤ)) (n * m₂) (Nat.mul_pos hn hm₁) (Nat.mul_pos hn hm₂)
        (classTransposition_split_disjoint hdisj n (k₂ : ℤ))) := by
  intro k₁ _ k₂ _ hne; apply Perm.Disjoint.commute; intro z
  by_cases hz₁ : z ∈ Int.residueClass (r₁ + (k₁ : ℤ) * (m₁ : ℤ)) (n * m₁)
  · right; exact classTransposition_apply_of_notMem _ _ _ _ _ _ _
      (Set.disjoint_left.mp (residueClass_split_disjoint_of_ne hm₁ hne) hz₁)
      (Set.disjoint_left.mp hdisj (mem_residueClass_of_mem_split hz₁) ∘
        mem_residueClass_of_mem_split)
  · by_cases hz₂ : z ∈ Int.residueClass (r₂ + (k₁ : ℤ) * (m₂ : ℤ)) (n * m₂)
    · right; exact classTransposition_apply_of_notMem _ _ _ _ _ _ _
        (Set.disjoint_right.mp hdisj (mem_residueClass_of_mem_split hz₂) ∘
          mem_residueClass_of_mem_split)
        (Set.disjoint_left.mp (residueClass_split_disjoint_of_ne hm₂ hne) hz₂)
    · left; exact classTransposition_apply_of_notMem _ _ _ _ _ _ _ hz₁ hz₂

private lemma noncommProd_apply_eq_self {α ι : Type*} (s : Finset ι)
    (f : ι → Perm α) (hs : (s : Set ι).Pairwise fun i j ↦ Commute (f i) (f j))
    {x : α} (hfix : ∀ i ∈ s, f i x = x) : s.noncommProd f hs x = x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem s a f hs ha, Perm.mul_apply,
      ih (hs.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))
        (fun i hi ↦ hfix i (Finset.mem_insert_of_mem hi)),
      hfix a (Finset.mem_insert_self a s)]

private lemma noncommProd_apply_eq_single {α ι : Type*} (s : Finset ι)
    (f : ι → Perm α) (hs : (s : Set ι).Pairwise fun i j ↦ Commute (f i) (f j))
    {k : ι} (hk : k ∈ s) {x : α} (hfix₁ : ∀ i ∈ s, i ≠ k → f i x = x)
    (hfix₂ : ∀ i ∈ s, i ≠ k → f i (f k x) = f k x) : s.noncommProd f hs x = f k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hk
  | insert a s ha ih =>
    have hs' := hs.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
    rw [Finset.noncommProd_insert_of_notMem s a f hs ha, Perm.mul_apply]
    rcases Finset.mem_insert.mp hk with rfl | hks
    · rw [noncommProd_apply_eq_self s f hs'
        (fun i hi ↦ hfix₁ i (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi)))]
    · rw [ih hs' hks (fun i hi ↦ hfix₁ i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfix₂ i (Finset.mem_insert_of_mem hi)),
        hfix₂ a (Finset.mem_insert_self a s) (fun h ↦ ha (h ▸ hks))]

private lemma split_apply_left_branch {r₁ r₂ : ℤ} {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdisj : Disjoint (Int.residueClass r₁ m₁) (Int.residueClass r₂ m₂))
    {n : ℕ} (hn : 0 < n) {z : ℤ} (hz₁ : z ∈ Int.residueClass r₁ m₁) :
    (Finset.univ : Finset (Fin n)).noncommProd _
      (classTransposition_split_pairwise_commute hm₁ hm₂ hdisj hn) z =
    classTransposition r₁ m₁ r₂ m₂ hm₁ hm₂ hdisj z := by
  obtain ⟨c, rfl⟩ := Int.mem_residueClass_iff.mp hz₁
  have hn_pos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  have h0 := Int.emod_nonneg c hn_pos.ne'; have hlt := Int.emod_lt_of_pos c hn_pos
  let k₀ : Fin n := ⟨(c % (n : ℤ)).toNat, by omega⟩
  have hk₀ : (k₀ : ℤ) = c % (n : ℤ) := by simp [k₀]; omega
  have hc : c = (k₀ : ℤ) + (c / (n : ℤ)) * (n : ℤ) := by
    rw [hk₀]; linarith [Int.mul_ediv_add_emod c (n : ℤ)]
  have hz_eq : r₁ + c * (m₁ : ℤ) =
      r₁ + (k₀ : ℤ) * (m₁ : ℤ) + (c / (n : ℤ)) * ((n * m₁ : ℕ) : ℤ) := by
    conv_lhs => rw [hc]
    push_cast; ring
  have himg : r₂ + c * (m₂ : ℤ) =
      r₂ + (k₀ : ℤ) * (m₂ : ℤ) + (c / (n : ℤ)) * ((n * m₂ : ℕ) : ℤ) := by
    conv_lhs => rw [hc]
    push_cast; ring
  let f : Fin n → Perm ℤ := fun k ↦ classTransposition (r₁ + (k : ℤ) * (m₁ : ℤ)) (n * m₁)
    (r₂ + (k : ℤ) * (m₂ : ℤ)) (n * m₂) (Nat.mul_pos hn hm₁) (Nat.mul_pos hn hm₂)
    (classTransposition_split_disjoint hdisj n (k : ℤ))
  have hfk : f k₀ (r₁ + c * (m₁ : ℤ)) = r₂ + c * (m₂ : ℤ) := by
    dsimp only [f]; rw [hz_eq, classTransposition_apply_left, ← himg]
  rw [classTransposition_apply_left]
  refine (noncommProd_apply_eq_single _ f _ (Finset.mem_univ k₀) ?_ ?_).trans hfk
  · intro k _ hk; apply classTransposition_apply_of_notMem
    · rw [hz_eq]; exact Set.disjoint_left.mp (residueClass_split_disjoint_of_ne hm₁ hk.symm)
        (Int.add_mul_mem_residueClass _ _ _)
    · exact Set.disjoint_left.mp hdisj (Int.add_mul_mem_residueClass _ _ _) ∘
        mem_residueClass_of_mem_split
  · intro k _ hk; rw [hfk]; apply classTransposition_apply_of_notMem
    · exact Set.disjoint_right.mp hdisj (Int.add_mul_mem_residueClass _ _ _) ∘
        mem_residueClass_of_mem_split
    · rw [himg]; exact Set.disjoint_left.mp (residueClass_split_disjoint_of_ne hm₂ hk.symm)
        (Int.add_mul_mem_residueClass _ _ _)

/-- Splitting decomposition of a general class transposition for any `0 < n`:
`τ_{r₁(m₁), r₂(m₂)} = ∏ k : Fin n, τ_{(r₁ + k m₁)(n m₁), (r₂ + k m₂)(n m₂)}`. -/
theorem classTransposition_eq_prod_split {r₁ r₂ : ℤ} {m₁ m₂ : ℕ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdisj : Disjoint (Int.residueClass r₁ m₁) (Int.residueClass r₂ m₂)) {n : ℕ} (hn : 0 < n) :
    classTransposition r₁ m₁ r₂ m₂ hm₁ hm₂ hdisj =
      (Finset.univ : Finset (Fin n)).noncommProd
        (fun k : Fin n ↦
          classTransposition (r₁ + (k : ℤ) * (m₁ : ℤ)) (n * m₁)
            (r₂ + (k : ℤ) * (m₂ : ℤ)) (n * m₂) (Nat.mul_pos hn hm₁) (Nat.mul_pos hn hm₂)
            (classTransposition_split_disjoint hdisj n (k : ℤ)))
        (classTransposition_split_pairwise_commute hm₁ hm₂ hdisj hn) := by
  ext z
  by_cases hz₁ : z ∈ Int.residueClass r₁ m₁
  · exact (split_apply_left_branch hm₁ hm₂ hdisj hn hz₁).symm
  · by_cases hz₂ : z ∈ Int.residueClass r₂ m₂
    · have hcomm : (Finset.univ : Finset (Fin n)).noncommProd _
          (classTransposition_split_pairwise_commute hm₁ hm₂ hdisj hn) =
        (Finset.univ : Finset (Fin n)).noncommProd _
          (classTransposition_split_pairwise_commute hm₂ hm₁ hdisj.symm hn) :=
        Finset.noncommProd_congr rfl (fun k _ ↦ classTransposition_comm _ _ _ _ _ _ _) _
      rw [classTransposition_comm, hcomm]
      exact (split_apply_left_branch hm₂ hm₁ hdisj.symm hn hz₂).symm
    · rw [classTransposition_apply_of_notMem _ _ _ _ _ _ _ hz₁ hz₂]; symm
      exact noncommProd_apply_eq_self _ _ _ fun k _ ↦ classTransposition_apply_of_notMem
        _ _ _ _ _ _ _ (fun h ↦ hz₁ (mem_residueClass_of_mem_split h))
        (fun h ↦ hz₂ (mem_residueClass_of_mem_split h))

/-- Bounds `0 ≤ r + k * m < n * m` for canonical residue `0 ≤ r < m` and `k : Fin n`. -/
theorem split_residue_bounds {r : ℤ} {m n : ℕ} (hr₀ : 0 ≤ r) (hrm : r < (m : ℤ)) (k : Fin n) :
    0 ≤ r + (k : ℤ) * (m : ℤ) ∧ r + (k : ℤ) * (m : ℤ) < ((n * m : ℕ) : ℤ) := by
  have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg _
  have hkm : (k : ℤ) + 1 ≤ (n : ℤ) := by exact_mod_cast k.isLt
  have hm0 : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg _
  refine ⟨by nlinarith, ?_⟩; push_cast; nlinarith

/-- Index bound `k * m + r < n * m` for `r : Fin m` and `k : Fin n`. -/
theorem split_residue_lt {m n : ℕ} (r : Fin m) (k : Fin n) : k.1 * m + r.1 < n * m := by
  have := k.isLt; have := r.isLt; nlinarith

private lemma split_fin_ne {m n : ℕ} {r₁ r₂ : Fin m} (hne : r₁ ≠ r₂) (k : Fin n) :
    (⟨k.1 * m + r₁.1, split_residue_lt r₁ k⟩ : Fin (n * m)) ≠
      ⟨k.1 * m + r₂.1, split_residue_lt r₂ k⟩ := fun h ↦ hne <| Fin.ext <| by
  have := congrArg Fin.val h; dsimp only at this; omega

/-- Canonical `Fin`-indexed splitting of `classTransposition (r₁ : ℤ) m₁ (r₂ : ℤ) m₂`. -/
theorem classTransposition_fin_eq_prod_split {m₁ m₂ : ℕ} (r₁ : Fin m₁) (r₂ : Fin m₂)
    (hdisj : Disjoint (Int.residueClass (r₁ : ℤ) m₁) (Int.residueClass (r₂ : ℤ) m₂))
    {n : ℕ} (hn : 0 < n) :
    classTransposition (r₁ : ℤ) m₁ (r₂ : ℤ) m₂ r₁.pos r₂.pos hdisj =
      (Finset.univ : Finset (Fin n)).noncommProd
        (fun k : Fin n ↦
          classTransposition
            ((⟨k.1 * m₁ + r₁.1, split_residue_lt r₁ k⟩ : Fin (n * m₁)) : ℤ) (n * m₁)
            ((⟨k.1 * m₂ + r₂.1, split_residue_lt r₂ k⟩ : Fin (n * m₂)) : ℤ) (n * m₂)
            (Nat.mul_pos hn r₁.pos) (Nat.mul_pos hn r₂.pos)
            (by simpa [Nat.cast_add, Nat.cast_mul, add_comm] using
              classTransposition_split_disjoint hdisj n (k : ℤ)))
        (by simpa [Nat.cast_add, Nat.cast_mul, add_comm] using
          classTransposition_split_pairwise_commute r₁.pos r₂.pos hdisj hn) := by
  convert classTransposition_eq_prod_split r₁.pos r₂.pos hdisj hn using 3 with k
  all_goals simp [add_comm]

/-- Splitting of a horizontal class transposition modulo `m` into `n` horizontal class
transpositions modulo `n * m`. -/
theorem horizClassTransposition_eq_prod_split {m n : ℕ} (hn : 0 < n) (r₁ r₂ : Fin m) :
    horizClassTransposition m r₁ r₂ =
      (Finset.univ : Finset (Fin n)).noncommProd
        (fun k : Fin n ↦ horizClassTransposition (n * m)
          ⟨k.1 * m + r₁.1, split_residue_lt r₁ k⟩ ⟨k.1 * m + r₂.1, split_residue_lt r₂ k⟩)
        (fun k₁ _ k₂ _ hne ↦ by
          by_cases heq : r₁ = r₂
          · subst heq; simp
          · change Commute _ _; dsimp only
            rw [horizClassTransposition_eq_classTransposition (split_fin_ne heq k₁),
              horizClassTransposition_eq_classTransposition (split_fin_ne heq k₂)]
            simpa [Nat.cast_add, Nat.cast_mul, add_comm] using
              classTransposition_split_pairwise_commute r₁.pos r₂.pos
                (Int.disjoint_residueClass_of_fin_ne heq) hn
                (Finset.mem_univ k₁) (Finset.mem_univ k₂) hne) := by
  by_cases heq : r₁ = r₂
  · subst heq; simp only [horizClassTransposition_self]; symm
    exact Finset.noncommProd_induction _ _ _ (· = 1) (fun _ _ ha hb ↦ by simp [ha, hb]) rfl
      (fun _ _ ↦ rfl)
  · rw [horizClassTransposition_eq_classTransposition heq,
      classTransposition_fin_eq_prod_split r₁ r₂ (Int.disjoint_residueClass_of_fin_ne heq) hn]
    exact Finset.noncommProd_congr rfl
      (fun k _ ↦ (horizClassTransposition_eq_classTransposition (split_fin_ne heq k)).symm) _

/-! ### 2. The subgroup $CT_\infty$ and reduction of finite products to $S_N$ -/

/-- The subgroup $CT_\infty = \bigvee_{n \in \mathbb{N}} CT_n \le \mathrm{Perm}(\mathbb{Z})$
generated by all horizontal class transpositions. -/
def ctInfinity : Subgroup (Perm ℤ) := ⨆ n : ℕ, horizontalClassTranspositionGroup n

theorem ctInfinity_def : ctInfinity = ⨆ n : ℕ, horizontalClassTranspositionGroup n := rfl

theorem horizontalClassTranspositionGroup_le_ctInfinity (n : ℕ) :
    horizontalClassTranspositionGroup n ≤ ctInfinity :=
  le_iSup horizontalClassTranspositionGroup n

theorem horizClassTransposition_mem_ctInfinity {n : ℕ} (r₁ r₂ : Fin n) :
    horizClassTransposition n r₁ r₂ ∈ ctInfinity :=
  horizontalClassTranspositionGroup_le_ctInfinity n
    (horizClassTransposition_mem_horizClassTranspositionGroup r₁ r₂)

theorem ctInfinity_le_classTranspositionGroup : ctInfinity ≤ classTranspositionGroup :=
  iSup_le horizontalClassTranspositionGroup_le_classTranspositionGroup

/-- `ctInfinity` equals the closure of all horizontal class transpositions. -/
theorem ctInfinity_eq_closure :
    ctInfinity = Subgroup.closure {σ : Perm ℤ |
      ∃ (n : ℕ) (r₁ r₂ : Fin n), σ = horizClassTransposition n r₁ r₂} := by
  apply le_antisymm
  · refine iSup_le fun n ↦ ?_; rw [horizontalClassTranspositionGroup_def, Subgroup.closure_le]
    rintro σ ⟨⟨r₁, r₂⟩, rfl⟩; exact Subgroup.subset_closure ⟨n, r₁, r₂, rfl⟩
  · rw [Subgroup.closure_le]; rintro σ ⟨n, r₁, r₂, rfl⟩
    exact horizClassTransposition_mem_ctInfinity r₁ r₂

/-- `horizontalClassTranspositionGroup` is directed under subgroup inclusion. -/
theorem directed_horizontalClassTranspositionGroup :
    Directed (· ≤ ·) horizontalClassTranspositionGroup := by
  intro a b; let N := Nat.lcm (max a 1) (max b 1)
  have hN : 0 < N := Nat.lcm_pos (by omega) (by omega)
  refine ⟨N, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [horizontalClassTranspositionGroup_zero]; exact bot_le
    · refine horizontalClassTranspositionGroup_le_of_dvd hN ?_
      rw [← Nat.max_eq_left ha]; exact Nat.dvd_lcm_left _ _
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [horizontalClassTranspositionGroup_zero]; exact bot_le
    · refine horizontalClassTranspositionGroup_le_of_dvd hN ?_
      rw [← Nat.max_eq_left hb]; exact Nat.dvd_lcm_right _ _

/-- Every element of `ctInfinity` lies in `horizontalClassTranspositionGroup n` for some `0 < n`. -/
theorem mem_ctInfinity_iff_exists {g : Perm ℤ} :
    g ∈ ctInfinity ↔ ∃ n : ℕ, 0 < n ∧ g ∈ horizontalClassTranspositionGroup n := by
  rw [ctInfinity_def, Subgroup.mem_iSup_of_directed directed_horizontalClassTranspositionGroup]
  constructor
  · rintro ⟨n, hn⟩; rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [horizontalClassTranspositionGroup_zero, Subgroup.mem_bot] at hn
      exact ⟨1, Nat.one_pos, hn ▸ one_mem _⟩
    · exact ⟨n, hpos, hn⟩
  · rintro ⟨n, _, hn⟩; exact ⟨n, hn⟩

/-- Least common multiple of the moduli of a finite list of horizontal class transpositions. -/
def listLcm (L : List ((n : ℕ) × Fin n × Fin n)) : ℕ :=
  L.foldr (fun x acc ↦ Nat.lcm x.1 acc) 1

theorem listLcm_pos (L : List ((n : ℕ) × Fin n × Fin n)) : 0 < listLcm L := by
  induction L with
  | nil => simp [listLcm]
  | cons x xs ih => exact Nat.lcm_pos x.2.1.pos ih

theorem dvd_listLcm {L : List ((n : ℕ) × Fin n × Fin n)} {x : (n : ℕ) × Fin n × Fin n}
    (hx : x ∈ L) : x.1 ∣ listLcm L := by
  induction L with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hys
    · exact Nat.dvd_lcm_left _ _
    · exact (ih hys).trans (Nat.dvd_lcm_right _ _)

theorem listProd_horizClassTransposition_mem (L : List ((n : ℕ) × Fin n × Fin n)) :
    (L.map fun x ↦ horizClassTransposition x.1 x.2.1 x.2.2).prod ∈
      horizontalClassTranspositionGroup (listLcm L) := by
  refine Subgroup.list_prod_mem _ fun σ hσ ↦ ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hσ
  exact horizontalClassTranspositionGroup_le_of_dvd (listLcm_pos L) (dvd_listLcm hx)
    (horizClassTransposition_mem_horizClassTranspositionGroup x.2.1 x.2.2)

private lemma permCongr_swap {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (a b : α) :
    e.permCongr (Equiv.swap a b) = Equiv.swap (e a) (e b) := by
  ext x; obtain ⟨y, rfl⟩ := e.surjective x
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]; split_ifs <;> simp_all

private lemma permCongr_syncSwap_eq_finset_prod {N n : ℕ} (hdvd : n ∣ N) (r₁ r₂ : Fin n) :
    Equiv.permCongr (finCongr (Nat.div_mul_cancel hdvd)) (syncSwap n (N / n) r₁ r₂) =
      (Finset.univ : Finset (Fin (N / n))).noncommProd
        (fun k : Fin (N / n) ↦
          Equiv.swap
            (⟨k.1 * n + r₁.1, Nat.lt_of_lt_of_le (split_residue_lt r₁ k)
              (Nat.div_mul_cancel hdvd).le⟩ : Fin N)
            ⟨k.1 * n + r₂.1, Nat.lt_of_lt_of_le (split_residue_lt r₂ k)
              (Nat.div_mul_cancel hdvd).le⟩)
        (fun k₁ _ k₂ _ hne ↦ by
          have hmap := (syncSwap_pairwise_commute n (N / n) r₁ r₂ (Finset.mem_univ k₁)
            (Finset.mem_univ k₂) hne).map
            (finCongr (Nat.div_mul_cancel hdvd)).permCongrHom.toMonoidHom
          change Commute ((finCongr _).permCongr _) ((finCongr _).permCongr _) at hmap
          simpa only [permCongr_swap, finCongr_apply, Fin.cast_mk] using hmap) := by
  rw [syncSwap_eq_finset_prod]
  change (finCongr (Nat.div_mul_cancel hdvd)).permCongrHom.toMonoidHom
    ((Finset.univ : Finset (Fin (N / n))).noncommProd _ _) = _
  rw [Finset.map_noncommProd]
  exact Finset.noncommProd_congr rfl (fun k _ ↦ by
    change (finCongr (Nat.div_mul_cancel hdvd)).permCongr _ = _
    rw [permCongr_swap]
    congr 1) _

private lemma blockRestrictHom_horiz_eq_permCongr_syncSwap {N n : ℕ} (hN : 0 < N) (hdvd : n ∣ N)
    (r₁ r₂ : Fin n) :
    blockRestrictHom N 0 ⟨horizClassTransposition n r₁ r₂,
      horizontalClassTranspositionGroup_le_of_dvd hN hdvd
        (horizClassTransposition_mem_horizClassTranspositionGroup r₁ r₂)⟩ =
      Equiv.permCongr (finCongr (Nat.div_mul_cancel hdvd)) (syncSwap n (N / n) r₁ r₂) := by
  have hp : 0 < N / n := Nat.div_pos (Nat.le_of_dvd hN hdvd) r₁.pos
  have h1 := blockRestrictHom_of_dvd_eq_permCongr_prefixRestrictHom hN hp
    (Nat.div_mul_cancel hdvd).symm
    ⟨horizClassTransposition n r₁ r₂,
      horizClassTransposition_mem_horizClassTranspositionGroup r₁ r₂⟩
  rw [prefixRestrictHom_horizClassTransposition_eq_syncSwap] at h1; convert h1 using 2

/-- Finite reduction via `syncSwap`: the order in `Perm ℤ` of a finite product of horizontal
class transpositions equals the order in `Perm (Fin N)` (`N = listLcm L`) of the product of the
corresponding transported synchronous swaps. -/
theorem orderOf_listProd_horizClassTransposition_eq_syncSwap
    (L : List ((n : ℕ) × Fin n × Fin n)) :
    orderOf (L.map fun x ↦ horizClassTransposition x.1 x.2.1 x.2.2).prod =
      orderOf (L.attach.map fun x ↦
        Equiv.permCongr (finCongr (Nat.div_mul_cancel (dvd_listLcm x.2)))
          (syncSwap x.1.1 (listLcm L / x.1.1) x.1.2.1 x.1.2.2)).prod := by
  let N := listLcm L; have hN : 0 < N := listLcm_pos L
  let g : horizontalClassTranspositionGroup N :=
    ⟨(L.map fun x ↦ horizClassTransposition x.1 x.2.1 x.2.2).prod,
      listProd_horizClassTransposition_mem L⟩
  rw [show orderOf (L.map fun x ↦ horizClassTransposition x.1 x.2.1 x.2.2).prod = orderOf g.1 from
      rfl, Subgroup.orderOf_coe g, ← (horizClassTranspositionGroupMulEquivPerm N).orderOf_eq g]
  congr 1; change blockRestrictHom N 0 g = _
  have hprod : g = (L.attach.map fun x ↦ (⟨horizClassTransposition x.1.1 x.1.2.1 x.1.2.2,
      horizontalClassTranspositionGroup_le_of_dvd hN (dvd_listLcm x.2)
        (horizClassTransposition_mem_horizClassTranspositionGroup x.1.2.1 x.1.2.2)⟩ :
      horizontalClassTranspositionGroup N)).prod := by
    apply Subtype.ext; rw [SubmonoidClass.coe_list_prod, List.map_map]; simp [g, Function.comp_def]
  rw [hprod, map_list_prod, List.map_map]; congr 1; apply List.map_congr_left
  rintro ⟨x, hx⟩ _
  exact blockRestrictHom_horiz_eq_permCongr_syncSwap hN (dvd_listLcm hx) x.2.1 x.2.2

/-- Finite reduction of the order of a product of horizontal class transpositions to the symmetric
group `Perm (Fin N)` (`N = lcm(n₁, ..., nₘ)`), expressed as an explicit product of transpositions
`(nᵢ k + rᵢ, nᵢ k + r̃ᵢ)` over `0 ≤ k < N / nᵢ`. -/
theorem orderOf_listProd_horizClassTransposition (L : List ((n : ℕ) × Fin n × Fin n)) :
    orderOf (L.map fun x ↦ horizClassTransposition x.1 x.2.1 x.2.2).prod =
      orderOf (L.attach.map fun x ↦
        (Finset.univ : Finset (Fin (listLcm L / x.1.1))).noncommProd
          (fun k : Fin (listLcm L / x.1.1) ↦ Equiv.swap
            (⟨k.1 * x.1.1 + x.1.2.1.1, Nat.lt_of_lt_of_le (split_residue_lt x.1.2.1 k)
              (Nat.div_mul_cancel (dvd_listLcm x.2)).le⟩ : Fin (listLcm L))
            ⟨k.1 * x.1.1 + x.1.2.2.1, Nat.lt_of_lt_of_le (split_residue_lt x.1.2.2 k)
              (Nat.div_mul_cancel (dvd_listLcm x.2)).le⟩)
          (fun k₁ _ k₂ _ hne ↦ by
            have hmap := (syncSwap_pairwise_commute x.1.1 (listLcm L / x.1.1) x.1.2.1 x.1.2.2
              (Finset.mem_univ k₁) (Finset.mem_univ k₂) hne).map
              (finCongr (Nat.div_mul_cancel (dvd_listLcm x.2))).permCongrHom.toMonoidHom
            change Commute ((finCongr _).permCongr _) ((finCongr _).permCongr _) at hmap
            simpa only [permCongr_swap, finCongr_apply, Fin.cast_mk] using hmap)).prod := by
  rw [orderOf_listProd_horizClassTransposition_eq_syncSwap]; congr 2; apply List.map_congr_left
  rintro ⟨x, hx⟩ _; exact permCongr_syncSwap_eq_finset_prod (dvd_listLcm hx) x.2.1 x.2.2

/-- Two-element specialization of finite reduction for `τ_{r₁(n₁), r₂(n₁)} * τ_{s₁(n₂), s₂(n₂)}`. -/
theorem orderOf_mul_horizClassTransposition {n₁ n₂ : ℕ} (r₁ r₂ : Fin n₁) (s₁ s₂ : Fin n₂) :
    orderOf (horizClassTransposition n₁ r₁ r₂ * horizClassTransposition n₂ s₁ s₂) =
      orderOf (Equiv.permCongr (finCongr (Nat.div_mul_cancel (Nat.dvd_lcm_left n₁ n₂)))
          (syncSwap n₁ (Nat.lcm n₁ n₂ / n₁) r₁ r₂) *
        Equiv.permCongr (finCongr (Nat.div_mul_cancel (Nat.dvd_lcm_right n₁ n₂)))
          (syncSwap n₂ (Nat.lcm n₁ n₂ / n₂) s₁ s₂)) := by
  let N := Nat.lcm n₁ n₂; have hN : 0 < N := Nat.lcm_pos r₁.pos s₁.pos
  let g₁ : horizontalClassTranspositionGroup N :=
    ⟨horizClassTransposition n₁ r₁ r₂, horizontalClassTranspositionGroup_le_of_dvd hN
      (Nat.dvd_lcm_left n₁ n₂) (horizClassTransposition_mem_horizClassTranspositionGroup r₁ r₂)⟩
  let g₂ : horizontalClassTranspositionGroup N :=
    ⟨horizClassTransposition n₂ s₁ s₂, horizontalClassTranspositionGroup_le_of_dvd hN
      (Nat.dvd_lcm_right n₁ n₂) (horizClassTransposition_mem_horizClassTranspositionGroup s₁ s₂)⟩
  change orderOf (g₁ * g₂).1 = _
  rw [Subgroup.orderOf_coe (g₁ * g₂), ← (horizClassTranspositionGroupMulEquivPerm N).orderOf_eq]
  change orderOf (blockRestrictHom N 0 (g₁ * g₂)) = _; rw [map_mul]
  rw [blockRestrictHom_horiz_eq_permCongr_syncSwap hN (Nat.dvd_lcm_left n₁ n₂) r₁ r₂,
    blockRestrictHom_horiz_eq_permCongr_syncSwap hN (Nat.dvd_lcm_right n₁ n₂) s₁ s₂]

/-- Every element of `ctInfinity` has finite order (`IsOfFinOrder` and `0 < orderOf g`). -/
theorem isOfFinOrder_of_mem_ctInfinity {g : Perm ℤ} (hg : g ∈ ctInfinity) :
    IsOfFinOrder g ∧ 0 < orderOf g := by
  obtain ⟨n, _, hn⟩ := mem_ctInfinity_iff_exists.mp hg
  let g' : horizontalClassTranspositionGroup n := ⟨g, hn⟩
  have hfin : IsOfFinOrder (horizClassTranspositionGroupMulEquivPerm n g') :=
    isOfFinOrder_of_finite _
  have hfin' : IsOfFinOrder g' :=
    ((horizClassTranspositionGroupMulEquivPerm n).injective.isOfFinOrder_iff).mp hfin
  have hfin_g : IsOfFinOrder g := by
    simpa [g'] using (horizontalClassTranspositionGroup n).subtype.isOfFinOrder hfin'
  exact ⟨hfin_g, orderOf_pos_iff.mpr hfin_g⟩

/-- Local finiteness of `ctInfinity`: every finitely generated subgroup of `ctInfinity` is
finite. -/
theorem finite_closure_of_subset_ctInfinity {S : Finset (Perm ℤ)} (hS : ∀ g ∈ S, g ∈ ctInfinity) :
    Finite (Subgroup.closure (S : Set (Perm ℤ))) := by
  classical
  choose fn hfn_pos hfn_mem using fun (x : S) ↦ mem_ctInfinity_iff_exists.mp (hS x.1 x.2)
  let N := S.attach.lcm fn
  have hN : 0 < N := by
    rw [Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]; intro x _; exact (hfn_pos x).ne'
  have hle : Subgroup.closure (S : Set (Perm ℤ)) ≤ horizontalClassTranspositionGroup N := by
    rw [Subgroup.closure_le]; intro x hx
    exact horizontalClassTranspositionGroup_le_of_dvd hN
      (Finset.dvd_lcm (Finset.mem_attach S ⟨x, hx⟩)) (hfn_mem ⟨x, hx⟩)
  exact Finite.of_injective
    ((horizClassTranspositionGroupMulEquivPerm N).toMonoidHom.comp (Subgroup.inclusion hle))
    ((horizClassTranspositionGroupMulEquivPerm N).injective.comp (Subgroup.inclusion_injective hle))

/-! ### 3. Worked dihedral examples (Examples (1) and (2)) -/

private lemma dihedral_pair_horiz {n₁ n₂ k : ℕ} {r₁ s₁ : Fin n₁} {r₂ s₂ : Fin n₂}
    (hne₁ : r₁ ≠ s₁) (hne₂ : r₂ ≠ s₂)
    (hord : orderOf (horizClassTransposition n₁ r₁ s₁ * horizClassTransposition n₂ r₂ s₂) = k) :
    Nonempty (DihedralGroup k ≃* Subgroup.closure
      ({horizClassTransposition n₁ r₁ s₁, horizClassTransposition n₂ r₂ s₂} : Set (Perm ℤ))) := by
  let a := horizClassTransposition n₁ r₁ s₁; let b := horizClassTransposition n₂ r₂ s₂
  let G := Subgroup.closure ({a, b} : Set (Perm ℤ))
  have hne : ∀ {m : ℕ} {u v : Fin m}, u ≠ v → horizClassTransposition m u v ≠ 1 :=
    fun {m} {u v} huv h ↦ by
      have h0 := congrArg (fun σ : Perm ℤ ↦ σ (u : ℤ)) h
      have he := horizClassTransposition_apply_add_mul m u v 0
      simp only [zero_mul, add_zero, Perm.one_apply] at h0 he
      exact huv (Fin.ext (Int.ofNat.inj (he.symm.trans h0).symm))
  have hgen : Subgroup.closure ({(⟨a, Subgroup.subset_closure (by simp)⟩ : G),
      ⟨b, Subgroup.subset_closure (by simp)⟩} : Set G) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨x, hx⟩ -
    induction hx using Subgroup.closure_induction with
    | mem y hy => rcases hy with rfl | rfl <;> exact Subgroup.subset_closure (by simp)
    | one => exact one_mem _
    | mul _ _ _ _ ih₁ ih₂ => exact mul_mem ih₁ ih₂
    | inv _ _ ih => exact inv_mem ih
  exact TauCeti.nonempty_dihedralGroup_mulEquiv
    (Subtype.ext (horizClassTransposition_mul_self n₁ r₁ s₁))
    (Subtype.ext (horizClassTransposition_mul_self n₂ r₂ s₂))
    (fun h ↦ hne hne₁ (congrArg Subtype.val h)) (fun h ↦ hne hne₂ (congrArg Subtype.val h))
    (by rw [← Subgroup.orderOf_coe, Subgroup.coe_mul]; exact hord) hgen

private lemma orderOf_eq_four_of {G : Type*} [Monoid G] {g : G}
    (h4 : g ^ 4 = 1) (h2 : g ^ 2 ≠ 1) : orderOf g = 4 := by
  rw [orderOf_eq_iff (by omega)]; refine ⟨h4, fun m hm0 hm4 hm ↦ ?_⟩
  interval_cases m
  · exact h2 (by simp [show g = 1 by simpa using hm])
  · exact h2 hm
  · have h1 : g = 1 := by
      have hpow : g ^ 4 = g ^ 3 * g := by rw [← pow_succ]
      rw [h4, hm, one_mul] at hpow; exact hpow.symm
    exact h2 (by simp [h1])

private lemma orderOf_eq_six_of {G : Type*} [Monoid G] {g : G}
    (h6 : g ^ 6 = 1) (h2 : g ^ 2 ≠ 1) (h3 : g ^ 3 ≠ 1) : orderOf g = 6 := by
  rw [orderOf_eq_iff (by omega)]; refine ⟨h6, fun m hm0 hm6 hm ↦ ?_⟩
  have h1 : g ≠ 1 := fun h ↦ h2 (by simp [h])
  interval_cases m
  · exact h1 (by simpa using hm)
  · exact h2 hm
  · exact h3 hm
  · have : g ^ 2 = 1 := by
      have hpow : g ^ 6 = g ^ 4 * g ^ 2 := by rw [← pow_add]
      rw [h6, hm, one_mul] at hpow; exact hpow.symm
    exact h2 this
  · have : g = 1 := by
      have hpow : g ^ 6 = g ^ 5 * g := by rw [← pow_succ]
      rw [h6, hm, one_mul] at hpow; exact hpow.symm
    exact h1 this

private lemma trans_horiz_apply {N : ℕ} (g₁ g₂ : horizontalClassTranspositionGroup N)
    {π : Perm (Fin N)} (hπ : blockRestrictHom N 0 (g₂ * g₁) = π) (s : ℤ) (r : Fin N) :
    (g₁.1.trans g₂.1) ((r : ℤ) + (N : ℤ) * s) = ((π r : Fin N) : ℤ) + (N : ℤ) * s := by
  change (g₂ * g₁).1 ((r : ℤ) + (N : ℤ) * s) = _
  rw [add_comm (r : ℤ) ((N : ℤ) * s), mul_comm (N : ℤ) s,
    horizClassTranspositionGroup_sync_apply (g₂ * g₁).2 s r]
  have hb := blockRestrictHom_apply_cast N 0 (g₂ * g₁) r
  simp only [zero_mul, zero_add, sub_zero, hπ] at hb; rw [hb]; ring

private def ex1Perm1 : Perm (Fin 6) := Equiv.swap (0 : Fin 6) 1 * Equiv.swap 2 3 * Equiv.swap 4 5
private def ex1Perm2 : Perm (Fin 6) := Equiv.swap (0 : Fin 6) 1 * Equiv.swap 3 4

private lemma ex1_blockRestrict_1 :
    blockRestrictHom 6 0 ⟨horizClassTransposition 2 0 1,
      horizontalClassTranspositionGroup_le_of_dvd (by decide) (by decide)
        (horizClassTransposition_mem_horizClassTranspositionGroup 0 1)⟩ = ex1Perm1 := by
  ext s; apply Int.ofNat.inj; simp only [Int.ofNat_eq_natCast]
  rw [blockRestrictHom_apply_cast]; fin_cases s <;> decide

private lemma ex1_blockRestrict_2 :
    blockRestrictHom 6 0 ⟨horizClassTransposition 3 0 1,
      horizontalClassTranspositionGroup_le_of_dvd (by decide) (by decide)
        (horizClassTransposition_mem_horizClassTranspositionGroup 0 1)⟩ = ex1Perm2 := by
  ext s; apply Int.ofNat.inj; simp only [Int.ofNat_eq_natCast]
  rw [blockRestrictHom_apply_cast]; fin_cases s <;> decide

/-- Example (1): `|τ_{0(2),1(2)} * τ_{0(3),1(3)}| = 4` (both composition orders). -/
theorem orderOf_example_one :
    orderOf (horizClassTransposition 2 0 1 * horizClassTransposition 3 0 1) = 4 ∧
      orderOf ((horizClassTransposition 2 0 1).trans (horizClassTransposition 3 0 1)) = 4 := by
  let g₁ : horizontalClassTranspositionGroup 6 := ⟨horizClassTransposition 2 0 1,
    horizontalClassTranspositionGroup_le_of_dvd (by decide) (by decide)
      (horizClassTransposition_mem_horizClassTranspositionGroup 0 1)⟩
  let g₂ : horizontalClassTranspositionGroup 6 := ⟨horizClassTransposition 3 0 1,
    horizontalClassTranspositionGroup_le_of_dvd (by decide) (by decide)
      (horizClassTransposition_mem_horizClassTranspositionGroup 0 1)⟩
  have h1 : orderOf (horizClassTransposition 2 0 1 * horizClassTransposition 3 0 1) = 4 := by
    change orderOf (g₁ * g₂).1 = 4
    rw [Subgroup.orderOf_coe, ← (horizClassTranspositionGroupMulEquivPerm 6).orderOf_eq]
    change orderOf (blockRestrictHom 6 0 (g₁ * g₂)) = 4
    rw [map_mul, ex1_blockRestrict_1, ex1_blockRestrict_2]
    exact orderOf_eq_four_of (by decide) (by decide)
  have hinv : (horizClassTransposition 2 0 1).trans (horizClassTransposition 3 0 1) =
      (horizClassTransposition 2 0 1 * horizClassTransposition 3 0 1)⁻¹ := by
    change horizClassTransposition 3 0 1 * horizClassTransposition 2 0 1 = _
    rw [mul_inv_rev, horizClassTransposition_inv, horizClassTransposition_inv]
  exact ⟨h1, by rw [hinv, orderOf_inv, h1]⟩

/-- Example (1): `⟨τ_{0(2),1(2)}, τ_{0(3),1(3)}⟩ ≃* D_4` (order 8). -/
theorem dihedral_example_one :
    Nonempty (DihedralGroup 4 ≃* Subgroup.closure
      ({horizClassTransposition 2 0 1, horizClassTransposition 3 0 1} : Set (Perm ℤ))) :=
  dihedral_pair_horiz (by decide) (by decide) orderOf_example_one.1

/-- Explicit `ℤ`-action of `τ_{0(2),1(2)}.trans τ_{0(3),1(3)}` matching
`∏_{s ∈ ℤ} (6s)(1+6s)(2+6s, 4+6s, 5+6s, 3+6s)`. -/
theorem example_one_trans_apply (s : ℤ) :
    let π := (horizClassTransposition 2 0 1).trans (horizClassTransposition 3 0 1)
    π (6 * s) = 6 * s ∧ π (1 + 6 * s) = 1 + 6 * s ∧ π (2 + 6 * s) = 4 + 6 * s ∧
      π (4 + 6 * s) = 5 + 6 * s ∧ π (5 + 6 * s) = 3 + 6 * s ∧ π (3 + 6 * s) = 2 + 6 * s := by
  let g₁ : horizontalClassTranspositionGroup 6 := ⟨horizClassTransposition 2 0 1,
    horizontalClassTranspositionGroup_le_of_dvd (by decide) (by decide)
      (horizClassTransposition_mem_horizClassTranspositionGroup 0 1)⟩
  let g₂ : horizontalClassTranspositionGroup 6 := ⟨horizClassTransposition 3 0 1,
    horizontalClassTranspositionGroup_le_of_dvd (by decide) (by decide)
      (horizClassTransposition_mem_horizClassTranspositionGroup 0 1)⟩
  have hact := trans_horiz_apply g₁ g₂
    (by rw [map_mul, ex1_blockRestrict_2, ex1_blockRestrict_1]) s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hact 0; rw [show (ex1Perm2 * ex1Perm1) 0 = 0 by decide] at h; simpa using h
  · have h := hact 1; rw [show (ex1Perm2 * ex1Perm1) 1 = 1 by decide] at h; simpa using h
  · have h := hact 2; rw [show (ex1Perm2 * ex1Perm1) 2 = 4 by decide] at h; simpa using h
  · have h := hact 4; rw [show (ex1Perm2 * ex1Perm1) 4 = 5 by decide] at h; simpa using h
  · have h := hact 5; rw [show (ex1Perm2 * ex1Perm1) 5 = 3 by decide] at h; simpa using h
  · have h := hact 3; rw [show (ex1Perm2 * ex1Perm1) 3 = 2 by decide] at h; simpa using h

private def ex2Perm1 : Perm (Fin 12) :=
  Equiv.swap (0 : Fin 12) 1 * Equiv.swap 3 4 * Equiv.swap 6 7 * Equiv.swap 9 10
private def ex2Perm2 : Perm (Fin 12) :=
  Equiv.swap (2 : Fin 12) 3 * Equiv.swap 6 7 * Equiv.swap 10 11
private def ex2Cycle : Perm (Fin 12) := Equiv.swap (0 : Fin 12) 1 *
  (Equiv.swap 2 3 * Equiv.swap 3 4) * (Equiv.swap 9 11 * Equiv.swap 11 10)

private lemma ex2_blockRestrict_1 :
    blockRestrictHom 12 0 ⟨horizClassTransposition 3 0 1,
      horizontalClassTranspositionGroup_le_of_dvd (by decide) (by decide)
        (horizClassTransposition_mem_horizClassTranspositionGroup 0 1)⟩ = ex2Perm1 := by
  ext s; apply Int.ofNat.inj; simp only [Int.ofNat_eq_natCast]
  rw [blockRestrictHom_apply_cast]; fin_cases s <;> decide

private lemma ex2_blockRestrict_2 :
    blockRestrictHom 12 0 ⟨horizClassTransposition 4 2 3,
      horizontalClassTranspositionGroup_le_of_dvd (by decide) (by decide)
        (horizClassTransposition_mem_horizClassTranspositionGroup 2 3)⟩ = ex2Perm2 := by
  ext s; apply Int.ofNat.inj; simp only [Int.ofNat_eq_natCast]
  rw [blockRestrictHom_apply_cast]; fin_cases s <;> decide

/-- Example (2): `|τ_{0(3),1(3)} * τ_{2(4),3(4)}| = 6` (both composition orders). -/
theorem orderOf_example_two :
    orderOf (horizClassTransposition 3 0 1 * horizClassTransposition 4 2 3) = 6 ∧
      orderOf ((horizClassTransposition 3 0 1).trans (horizClassTransposition 4 2 3)) = 6 := by
  let g₁ : horizontalClassTranspositionGroup 12 := ⟨horizClassTransposition 3 0 1,
    horizontalClassTranspositionGroup_le_of_dvd (by decide) (by decide)
      (horizClassTransposition_mem_horizClassTranspositionGroup 0 1)⟩
  let g₂ : horizontalClassTranspositionGroup 12 := ⟨horizClassTransposition 4 2 3,
    horizontalClassTranspositionGroup_le_of_dvd (by decide) (by decide)
      (horizClassTransposition_mem_horizClassTranspositionGroup 2 3)⟩
  have hcyc : ex2Perm2 * ex2Perm1 = ex2Cycle := by ext x; fin_cases x <;> decide
  have h6 : ex2Cycle ^ 6 = 1 := by ext x; fin_cases x <;> decide
  have h2 : ex2Cycle ^ 2 ≠ 1 := fun h ↦ by have hp := DFunLike.congr_fun h 2; revert hp; decide
  have h3 : ex2Cycle ^ 3 ≠ 1 := fun h ↦ by have hp := DFunLike.congr_fun h 0; revert hp; decide
  have htrans : orderOf ((horizClassTransposition 3 0 1).trans
      (horizClassTransposition 4 2 3)) = 6 := by
    change orderOf (g₂ * g₁).1 = 6
    rw [Subgroup.orderOf_coe, ← (horizClassTranspositionGroupMulEquivPerm 12).orderOf_eq]
    change orderOf (blockRestrictHom 12 0 (g₂ * g₁)) = 6
    rw [map_mul, ex2_blockRestrict_2, ex2_blockRestrict_1, hcyc]
    exact orderOf_eq_six_of h6 h2 h3
  have hinv : horizClassTransposition 3 0 1 * horizClassTransposition 4 2 3 =
      ((horizClassTransposition 3 0 1).trans (horizClassTransposition 4 2 3))⁻¹ := by
    change _ = (horizClassTransposition 4 2 3 * horizClassTransposition 3 0 1)⁻¹
    rw [mul_inv_rev, horizClassTransposition_inv, horizClassTransposition_inv]
  exact ⟨by rw [hinv, orderOf_inv, htrans], htrans⟩

/-- Example (2): `⟨τ_{0(3),1(3)}, τ_{2(4),3(4)}⟩ ≃* D_6` (order 12). -/
theorem dihedral_example_two :
    Nonempty (DihedralGroup 6 ≃* Subgroup.closure
      ({horizClassTransposition 3 0 1, horizClassTransposition 4 2 3} : Set (Perm ℤ))) :=
  dihedral_pair_horiz (by decide) (by decide) orderOf_example_two.1

/-- Explicit `ℤ`-action of `τ_{0(3),1(3)}.trans τ_{2(4),3(4)}` matching
`∏_{s ∈ ℤ} (12s, 1+12s)(2+12s, 3+12s, 4+12s)(5+12s)(6+12s)(7+12s)(8+12s)(9+12s, 11+12s, 10+12s)`.
-/
theorem example_two_trans_apply (s : ℤ) (r : Fin 12) :
    ((horizClassTransposition 3 0 1).trans (horizClassTransposition 4 2 3)) ((r : ℤ) + 12 * s) =
      (((Equiv.swap (0 : Fin 12) 1 * (Equiv.swap 2 3 * Equiv.swap 3 4) *
        (Equiv.swap 9 11 * Equiv.swap 11 10) : Perm (Fin 12)) r : Fin 12) : ℤ) + 12 * s := by
  let g₁ : horizontalClassTranspositionGroup 12 := ⟨horizClassTransposition 3 0 1,
    horizontalClassTranspositionGroup_le_of_dvd (by decide) (by decide)
      (horizClassTransposition_mem_horizClassTranspositionGroup 0 1)⟩
  let g₂ : horizontalClassTranspositionGroup 12 := ⟨horizClassTransposition 4 2 3,
    horizontalClassTranspositionGroup_le_of_dvd (by decide) (by decide)
      (horizClassTransposition_mem_horizClassTranspositionGroup 2 3)⟩
  have hcyc : ex2Perm2 * ex2Perm1 = Equiv.swap (0 : Fin 12) 1 *
      (Equiv.swap 2 3 * Equiv.swap 3 4) * (Equiv.swap 9 11 * Equiv.swap 11 10) := by
    ext x; fin_cases x <;> decide
  exact trans_horiz_apply g₁ g₂
    (by rw [map_mul, ex2_blockRestrict_2, ex2_blockRestrict_1, hcyc]) s r

/-! ### 4. Integral affine maps and $CT_\infty = CT_{\mathrm{int}}(\mathbb{Z})$ -/

/-- A function `f : ℤ → ℤ` is **affine on the residue class** `r(m)` with reduced parameters
`(a, b, c)` if `0 < c`, `gcd(a, b, c) = 1`, and `c * f n = a * n + b` for all `n ∈ r(m)`. -/
def IsAffineOnResidueClass (f : ℤ → ℤ) (r : ℤ) (m : ℕ) (a b : ℤ) (c : ℕ) : Prop :=
  0 < c ∧ Int.gcd (Int.gcd a b) c = 1 ∧ ∀ n ∈ Int.residueClass r m, (c : ℤ) * f n = a * n + b

/-- Exact integer division formulation `f n = (a * n + b) / c` with `(c : ℤ) ∣ a * n + b`. -/
theorem isAffineOnResidueClass_iff_div (f : ℤ → ℤ) (r : ℤ) (m : ℕ) (a b : ℤ) (c : ℕ) :
    IsAffineOnResidueClass f r m a b c ↔
      0 < c ∧ Int.gcd (Int.gcd a b) c = 1 ∧
        ∀ n ∈ Int.residueClass r m, (c : ℤ) ∣ a * n + b ∧ f n = (a * n + b) / (c : ℤ) := by
  refine ⟨fun ⟨hc, hgcd, h⟩ ↦ ⟨hc, hgcd, fun n hn ↦ ?_⟩,
    fun ⟨hc, hgcd, h⟩ ↦ ⟨hc, hgcd, fun n hn ↦ ?_⟩⟩
  · have hfn := h n hn; have hc_ne : (c : ℤ) ≠ 0 := (Int.natCast_pos.mpr hc).ne'
    exact ⟨⟨f n, by rw [hfn]⟩, by rw [← hfn, Int.mul_ediv_cancel_left _ hc_ne]⟩
  · obtain ⟨hdvd, hdiv⟩ := h n hn; rw [hdiv, Int.mul_ediv_cancel' hdvd]

/-- Uniqueness of reduced affine coefficients `(a, b, c)` on a positive-modulus residue class. -/
theorem isAffineOnResidueClass_unique {f : ℤ → ℤ} {r : ℤ} {m : ℕ} (hm : 0 < m)
    {a₁ b₁ : ℤ} {c₁ : ℕ} {a₂ b₂ : ℤ} {c₂ : ℕ}
    (h₁ : IsAffineOnResidueClass f r m a₁ b₁ c₁)
    (h₂ : IsAffineOnResidueClass f r m a₂ b₂ c₂) : a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  rcases h₁ with ⟨hc₁, hg₁, hf₁⟩; rcases h₂ with ⟨hc₂, hg₂, hf₂⟩
  have h0₁ := hf₁ r (Int.self_mem_residueClass r m); have h1₁ := hf₁ (r + m) ⟨1, by ring⟩
  have h0₂ := hf₂ r (Int.self_mem_residueClass r m); have h1₂ := hf₂ (r + m) ⟨1, by ring⟩
  have ha : a₁ * (c₂ : ℤ) = a₂ * (c₁ : ℤ) := by
    have hd₁ : (c₁ : ℤ) * (f (r + m) - f r) = a₁ * m := by linarith
    have hd₂ : (c₂ : ℤ) * (f (r + m) - f r) = a₂ * m := by linarith
    have hc : (a₁ * (c₂ : ℤ) - a₂ * (c₁ : ℤ)) * (m : ℤ) = 0 := by nlinarith
    rcases mul_eq_zero.mp hc with h | h
    · linarith
    · omega
  have hb : b₁ * (c₂ : ℤ) = b₂ * (c₁ : ℤ) := by
    have hmul : (c₂ : ℤ) * ((c₁ : ℤ) * f r) = (c₁ : ℤ) * ((c₂ : ℤ) * f r) := by ring
    rw [h0₁, h0₂] at hmul
    have hmul' : (a₁ * (c₂ : ℤ)) * r + b₁ * (c₂ : ℤ) = (a₂ * (c₁ : ℤ)) * r + b₂ * (c₁ : ℤ) := by
      linarith
    rw [ha] at hmul'; linarith
  have hdvd_fn : ∀ {a₁' b₁' : ℤ} {c₁' : ℕ} {a₂' b₂' : ℤ} {c₂' : ℕ},
      Int.gcd (Int.gcd a₁' b₁') c₁' = 1 →
      a₁' * (c₂' : ℤ) = a₂' * (c₁' : ℤ) → b₁' * (c₂' : ℤ) = b₂' * (c₁' : ℤ) → c₁' ∣ c₂' := by
    intro a₁' b₁' c₁' a₂' b₂' c₂' hg ha' hb'
    have hdvd_int : (c₁' : ℤ) ∣ ((Int.gcd a₁' b₁' * c₂' : ℕ) : ℤ) := by
      refine ⟨a₂' * Int.gcdA a₁' b₁' + b₂' * Int.gcdB a₁' b₁', ?_⟩; push_cast
      calc (Int.gcd a₁' b₁' : ℤ) * c₂'
          = (a₁' * Int.gcdA a₁' b₁' + b₁' * Int.gcdB a₁' b₁') * c₂' := by
              rw [Int.gcd_eq_gcd_ab a₁' b₁']
        _ = (a₁' * c₂') * Int.gcdA a₁' b₁' + (b₁' * c₂') * Int.gcdB a₁' b₁' := by ring
        _ = (a₂' * c₁') * Int.gcdA a₁' b₁' + (b₂' * c₁') * Int.gcdB a₁' b₁' := by rw [ha', hb']
        _ = c₁' * (a₂' * Int.gcdA a₁' b₁' + b₂' * Int.gcdB a₁' b₁') := by ring
    have hcop : Nat.Coprime c₁' (Int.gcd a₁' b₁') := by
      rw [Nat.Coprime, Nat.gcd_comm]; simpa [Int.gcd_natCast_natCast] using hg
    exact hcop.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp hdvd_int)
  have hc_eq : c₁ = c₂ := Nat.dvd_antisymm (hdvd_fn hg₁ ha hb) (hdvd_fn hg₂ ha.symm hb.symm)
  subst hc_eq; have hc_ne : (c₁ : ℤ) ≠ 0 := (Int.natCast_pos.mpr hc₁).ne'
  exact ⟨mul_right_cancel₀ hc_ne ha, mul_right_cancel₀ hc_ne hb, rfl⟩

/-- `f : ℤ → ℤ` is affine on every residue class modulo `m` (`0 < m`). -/
def IsAffineOnResidueClassesMod (f : ℤ → ℤ) (m : ℕ) : Prop :=
  0 < m ∧ ∀ r : Fin m, ∃ a b : ℤ, ∃ c : ℕ, IsAffineOnResidueClass f (r : ℤ) m a b c

/-- `f : ℤ → ℤ` is affine on the set of residue classes modulo some positive integer `m`. -/
def IsAffineOnResidueClasses (f : ℤ → ℤ) : Prop := ∃ m : ℕ, IsAffineOnResidueClassesMod f m

/-- The modulus `Mod(f)`: least positive `m` such that `f` is affine on all residue classes
modulo `m` (or `0` if `f` is not residue-affine). -/
noncomputable def residueAffineModulus (f : ℤ → ℤ) : ℕ := by
  classical exact if h : IsAffineOnResidueClasses f then Nat.find h else 0

/-- The divisor of `f`: least common multiple of denominators `c_{r(m)}` at
`m = residueAffineModulus f` (or `0` if `f` is not residue-affine). -/
noncomputable def residueAffineDivisor (f : ℤ → ℤ) : ℕ := by
  classical
  exact if h : IsAffineOnResidueClasses f then
    (Finset.univ : Finset (Fin (Nat.find h))).lcm fun r ↦
      ((Nat.find_spec h).2 r).choose_spec.choose_spec.choose
  else 0

/-- A function `f : ℤ → ℤ` is **integral** if it is residue-affine with divisor `1`. -/
def IsIntegralResidueAffine (f : ℤ → ℤ) : Prop :=
  IsAffineOnResidueClasses f ∧ residueAffineDivisor f = 1

private lemma exists_fin_mem_residueClass_pair {m : ℕ} (hm : 0 < m) (z d : ℤ) :
    ∃ r₀ : Fin m, z ∈ Int.residueClass (r₀ : ℤ) m ∧
      z + (m : ℤ) * d ∈ Int.residueClass (r₀ : ℤ) m := by
  have hzm : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  have h0 := Int.emod_nonneg z hzm.ne'; have hlt := Int.emod_lt_of_pos z hzm
  let r₀ : Fin m := ⟨(z % (m : ℤ)).toNat, by omega⟩
  have hr₀ : (r₀ : ℤ) = z % (m : ℤ) := by simp [r₀]; omega
  refine ⟨r₀, (Int.mem_residueClass_iff_emod hm).mpr ?_,
    (Int.mem_residueClass_iff_emod hm).mpr ?_⟩
  · rw [hr₀, Int.emod_emod_of_dvd _ (dvd_refl _)]
  · rw [mul_comm (m : ℤ) d, Int.add_mul_emod_self_right, hr₀, Int.emod_emod_of_dvd _ (dvd_refl _)]

private lemma divisor_eq_one_of_integral_mod {f : ℤ → ℤ} {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (h : ∀ r : Fin m, ∃ a b : ℤ, IsAffineOnResidueClass f (r : ℤ) m a b 1)
    {r' : ℤ} {a' b' : ℤ} {c' : ℕ} (h' : IsAffineOnResidueClass f r' m' a' b' c') : c' = 1 := by
  rcases h' with ⟨_, hg', hf'⟩
  obtain ⟨r₀, hn₀_m, hn₁_m⟩ := exists_fin_mem_residueClass_pair hm r' (m' : ℤ)
  obtain ⟨a₀, b₀, _, _, hf₀⟩ := h r₀
  have h0_m := hf₀ _ hn₀_m; have h1_m := hf₀ _ hn₁_m
  have h0_m' := hf' _ (Int.self_mem_residueClass r' m')
  have h1_m' := hf' _ ⟨(m : ℤ), rfl⟩
  simp only [Nat.cast_one, one_mul] at h0_m h1_m
  have hmm' : (m : ℤ) * (m' : ℤ) ≠ 0 := mul_ne_zero (by omega) (by omega)
  have ha_eq : a' = (c' : ℤ) * a₀ := by
    have hd' : (c' : ℤ) * (f (r' + m * m') - f r') = a' * (m * m') := by
      rw [mul_sub, h1_m', h0_m']; ring
    have hd₀ : f (r' + m * m') - f r' = a₀ * (m * m') := by rw [h1_m, h0_m]; ring
    rw [hd₀] at hd'
    have hmul : (a' - (c' : ℤ) * a₀) * ((m : ℤ) * (m' : ℤ)) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · linarith
    · exact absurd h2 hmm'
  have hb_eq : b' = (c' : ℤ) * b₀ := by
    have hsub : (c' : ℤ) * f r' = (c' : ℤ) * (a₀ * r' + b₀) := by rw [h0_m]
    rw [h0_m', ha_eq] at hsub; linarith
  have hdvd_ab : c' ∣ Int.gcd a' b' := Int.dvd_gcd ⟨a₀, ha_eq⟩ ⟨b₀, hb_eq⟩
  exact Nat.dvd_one.mp <| by
    rw [← hg', Int.gcd_natCast_natCast]; exact Nat.dvd_gcd hdvd_ab (dvd_refl c')

/-- Characterization of `IsIntegralResidueAffine`: `f` has `c = 1` on all residue classes modulo
some `0 < m`. -/
theorem isIntegralResidueAffine_iff (f : ℤ → ℤ) :
    IsIntegralResidueAffine f ↔
      ∃ m : ℕ, 0 < m ∧ ∀ r : Fin m, ∃ a b : ℤ, IsAffineOnResidueClass f (r : ℤ) m a b 1 := by
  classical
  constructor
  · rintro ⟨h, hdiv⟩
    let m := Nat.find h; have hm := Nat.find_spec h; refine ⟨m, hm.1, fun r ↦ ?_⟩
    have hdvd : (hm.2 r).choose_spec.choose_spec.choose ∣ residueAffineDivisor f := by
      simp only [residueAffineDivisor, h, ↓reduceDIte]; exact Finset.dvd_lcm (Finset.mem_univ r)
    rw [hdiv, Nat.dvd_one] at hdvd
    refine ⟨(hm.2 r).choose, (hm.2 r).choose_spec.choose, ?_⟩
    simpa [hdvd] using (hm.2 r).choose_spec.choose_spec.choose_spec
  · rintro ⟨m, hm_pos, hm⟩
    have h : IsAffineOnResidueClasses f :=
      ⟨m, hm_pos, fun r ↦ let ⟨a, b, hab⟩ := hm r; ⟨a, b, 1, hab⟩⟩
    refine ⟨h, ?_⟩; simp only [residueAffineDivisor, h, ↓reduceDIte]
    have hc_eq : ∀ r' : Fin (Nat.find h),
        ((Nat.find_spec h).2 r').choose_spec.choose_spec.choose = 1 := fun r' ↦
      divisor_eq_one_of_integral_mod hm_pos (Nat.find_spec h).1 hm
        ((Nat.find_spec h).2 r').choose_spec.choose_spec.choose_spec
    exact Nat.dvd_one.mp <| Finset.lcm_dvd fun r' _ ↦ by rw [hc_eq r']

/-- Every horizontal class transposition is integral. -/
theorem isIntegralResidueAffine_horizClassTransposition (n : ℕ) (r₁ r₂ : Fin n) :
    IsIntegralResidueAffine (horizClassTransposition n r₁ r₂) := by
  rw [isIntegralResidueAffine_iff]; refine ⟨n, r₁.pos, fun r ↦ ?_⟩
  by_cases h1 : r = r₁
  · refine ⟨1, (r₂ : ℤ) - (r₁ : ℤ), Nat.one_pos, by simp, fun z hz ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Int.mem_residueClass_iff.mp hz
    rw [h1, horizClassTransposition_apply_add_mul]; ring
  · by_cases h2 : r = r₂
    · refine ⟨1, (r₁ : ℤ) - (r₂ : ℤ), Nat.one_pos, by simp, fun z hz ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Int.mem_residueClass_iff.mp hz
      rw [h2, horizClassTransposition_apply_add_mul_right]; ring
    · refine ⟨1, 0, Nat.one_pos, by simp, fun z hz ↦ ?_⟩
      have hmod : ∀ s : Fin n, r ≠ s → z % (n : ℤ) ≠ (s : ℤ) := fun s hs h ↦ hs <| by
        rw [Int.mem_residueClass_iff_emod r₁.pos, h,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r.isLt)] at hz
        exact Fin.ext (Int.ofNat.inj hz.symm)
      rw [horizClassTransposition_apply_of_emod_ne (hmod r₁ h1) (hmod r₂ h2)]; ring

/-- An integral class transposition `τ_{r₁(m₁), r₂(m₂)}` must have `m₁ = m₂`. -/
theorem isHorizontal_of_isIntegralResidueAffine_classTransposition
    {r₁ r₂ : ℤ} {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdisj : Disjoint (Int.residueClass r₁ m₁) (Int.residueClass r₂ m₂))
    (hint : IsIntegralResidueAffine (classTransposition r₁ m₁ r₂ m₂ hm₁ hm₂ hdisj)) :
    m₁ = m₂ := by
  rw [isIntegralResidueAffine_iff] at hint; obtain ⟨m, hm_pos, hm⟩ := hint
  have dvd_dir : ∀ (r' r'' : ℤ) (m' m'' : ℕ) (hm' : 0 < m') (hm'' : 0 < m'')
      (hd : Disjoint (Int.residueClass r' m') (Int.residueClass r'' m''))
      (_ : ∀ r : Fin m, ∃ a b : ℤ,
        IsAffineOnResidueClass (classTransposition r' m' r'' m'' hm' hm'' hd) (r : ℤ) m a b 1),
      m' ∣ m'' := fun r' r'' m' m'' hm' hm'' hd haff ↦ by
    obtain ⟨r₀, hz₀, hz₁⟩ := exists_fin_mem_residueClass_pair hm_pos r' (m' : ℤ)
    obtain ⟨a, b, _, _, hf⟩ := haff r₀; have hf0 := hf _ hz₀; have hf1 := hf _ hz₁
    have hc0 : classTransposition r' m' r'' m'' hm' hm'' hd r' = r'' := by
      simpa using classTransposition_apply_left r' m' r'' m'' hm' hm'' hd 0
    have hc1 := classTransposition_apply_left r' m' r'' m'' hm' hm'' hd m
    simp only [Nat.cast_one, one_mul, hc0, hc1] at hf0 hf1
    have hmul : (m : ℤ) * (m'' : ℤ) = (m : ℤ) * (a * (m' : ℤ)) := by linarith
    exact Int.natCast_dvd_natCast.mp ⟨a, by
      rw [mul_left_cancel₀ (Int.natCast_pos.mpr hm_pos).ne' hmul, mul_comm]⟩
  refine Nat.dvd_antisymm (dvd_dir r₁ r₂ m₁ m₂ hm₁ hm₂ hdisj hm)
    (dvd_dir r₂ r₁ m₂ m₁ hm₂ hm₁ hdisj.symm fun r ↦ ?_)
  obtain ⟨a, b, hab⟩ := hm r; rw [classTransposition_comm r₁ m₁ r₂ m₂ hm₁ hm₂ hdisj] at hab
  exact ⟨a, b, hab⟩

/-- Kohl's subgroup $CT_{\mathrm{int}}(\mathbb{Z}) \le \mathrm{Perm}(\mathbb{Z})$ generated by all
integral canonical class transpositions. -/
def ctIntGroup : Subgroup (Perm ℤ) :=
  Subgroup.closure {σ : Perm ℤ |
    ∃ (m₁ m₂ : ℕ) (r₁ : Fin m₁) (r₂ : Fin m₂)
      (hdisj : Disjoint (Int.residueClass (r₁ : ℤ) m₁) (Int.residueClass (r₂ : ℤ) m₂)),
      σ = classTransposition (r₁ : ℤ) m₁ (r₂ : ℤ) m₂ r₁.pos r₂.pos hdisj ∧
        IsIntegralResidueAffine σ}

theorem ctIntGroup_def :
    ctIntGroup = Subgroup.closure {σ : Perm ℤ |
      ∃ (m₁ m₂ : ℕ) (r₁ : Fin m₁) (r₂ : Fin m₂)
        (hdisj : Disjoint (Int.residueClass (r₁ : ℤ) m₁) (Int.residueClass (r₂ : ℤ) m₂)),
        σ = classTransposition (r₁ : ℤ) m₁ (r₂ : ℤ) m₂ r₁.pos r₂.pos hdisj ∧
          IsIntegralResidueAffine σ} := rfl

/-- Coincidence $CT_\infty = CT_{\mathrm{int}}(\mathbb{Z})$. -/
theorem ctInfinity_eq_ctIntGroup : ctInfinity = ctIntGroup := by
  apply le_antisymm
  · rw [ctInfinity_eq_closure, Subgroup.closure_le]; rintro σ ⟨n, r₁, r₂, rfl⟩
    by_cases hne : r₁ = r₂
    · subst hne; rw [horizClassTransposition_self]; exact one_mem _
    · exact Subgroup.subset_closure ⟨n, n, r₁, r₂, Int.disjoint_residueClass_of_fin_ne hne,
        horizClassTransposition_eq_classTransposition hne,
        isIntegralResidueAffine_horizClassTransposition n r₁ r₂⟩
  · rw [ctIntGroup_def, Subgroup.closure_le]; rintro σ ⟨m₁, m₂, r₁, r₂, hdisj, rfl, hint⟩
    have hm : m₁ = m₂ :=
      isHorizontal_of_isIntegralResidueAffine_classTransposition r₁.pos r₂.pos hdisj hint
    subst hm
    have hne : r₁ ≠ r₂ := fun h ↦ by
      subst h; exact Set.disjoint_left.mp hdisj (Int.self_mem_residueClass _ _)
        (Int.self_mem_residueClass _ _)
    rw [← horizClassTransposition_eq_classTransposition hne]
    exact horizClassTransposition_mem_ctInfinity r₁ r₂

end Papers.arxiv_2409_13341
