module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Stump, "Chow and augmented Chow polynomials as evaluations of Poincaré-extended
ab-indices", arXiv:2406.18932 (2025-10-20 revision), https://arxiv.org/abs/2406.18932. Original
paper copyright (c) 2024-2025 Christian Stump, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Combinatorics.Matroid.Flat
public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.Order.Partition.Coarsening
public import PaperLib.Order.Partition.Mobius
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dual.Defs

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The Real Braid Hyperplane Arrangement and Its Partition Flat Lattice

This module constructs the real braid hyperplane arrangement $\mathcal{B}_n$ inside the zero-sum
subspace $V = \{x \in \mathbb{R}^{n+1} \mid \sum_{i=1}^{n+1} x_i = 0\} \cong \mathbb{R}^n$, its
vector matroid, and the canonical order isomorphism from its flat lattice to the set-partition
lattice $\Pi_n$ on $\{1, \dots, n+1\}$.

## Main declarations

- `Papers.«arxiv-2406.18932».braidSpace`,
  `Papers.«arxiv-2406.18932».braidSpaceLinearEquiv`,
  `Papers.«arxiv-2406.18932».finrank_braidSpace`: the zero-sum hyperplane $V \le \mathbb{R}^{n+1}$
  and its linear isomorphism $V \simeq_{\mathbb{R}} \mathbb{R}^n$ of dimension $n$.
- `Papers.«arxiv-2406.18932».BraidPair`, `Papers.«arxiv-2406.18932».card_braidPair`,
  `Papers.«arxiv-2406.18932».braidForm`, `Papers.«arxiv-2406.18932».braidHyperplane`,
  `Papers.«arxiv-2406.18932».mem_braidHyperplane_iff`: ordered coordinate pairs $i < j$,
  coordinate-difference linear functionals $x \mapsto x_i - x_j$ on $V$, and arrangement hyperplanes
  $H_{ij} = \{x \in V \mid x_i = x_j\}$.
- `Papers.«arxiv-2406.18932».braidMatroid`,
  `Papers.«arxiv-2406.18932».instFiniteBraidMatroid`,
  `Papers.«arxiv-2406.18932».braidMatroid_isRepresentableOver`,
  `Papers.«arxiv-2406.18932».instSimpleBraidMatroid`,
  `Papers.«arxiv-2406.18932».instLooplessBraidMatroid`,
  `Papers.«arxiv-2406.18932».braidMatroid_rank`: the real vector matroid of $\mathcal{B}_n$ and
  its simplicity, representability, and rank $n$.
- `Papers.«arxiv-2406.18932».BraidPartitionLattice`,
  `Papers.«arxiv-2406.18932».braidFlatOrderIsoUniv`,
  `Papers.«arxiv-2406.18932».braidFlatOrderIso`: the partition lattice $\Pi_n$ of
  $\{1, \dots, n+1\}$ and the canonical flat-lattice order isomorphism
  `(braidMatroid n).Flat ≃o BraidPartitionLattice n`.

## Source correspondence

In `24-06_Stu.tex` (`\label{sec:typeA}`):

- Lines 562--566 ($\mathcal{B}_n$, $H_{ij}$, and $V \cong \mathbb{R}^n$): `braidSpace`,
  `braidSpaceLinearEquiv`, `finrank_braidSpace`, `BraidPair`, `card_braidPair`, `braidForm`,
  `braidHyperplane`, `mem_braidHyperplane_iff`, `braidMatroid`, `braidMatroid_rank`.
- Lines 612--615 (flat lattice of $\mathcal{B}_n$ identified with $\Pi_n$):
  `BraidPartitionLattice`, `braidFlatOrderIsoUniv`, `braidFlatOrderIso`.

-/

public section

open Finset

namespace Papers.arxiv_2406_18932

/-! ### 1. The Zero-Sum Ambient Space $V \le \mathbb{R}^{n+1}$ -/

/-- The zero-sum subspace $V = \{x \in \mathbb{R}^{n+1} \mid \sum_i x_i = 0\}$ hosting the
essentialized real braid arrangement $\mathcal{B}_n$. -/
@[expose] def braidSpace (n : ℕ) : Submodule ℝ (Fin (n + 1) → ℝ) where
  carrier := {x | ∑ i : Fin (n + 1), x i = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change ∑ i, (x i + y i) = 0
    rw [sum_add_distrib, hx, hy, add_zero]
  smul_mem' c {x} hx := by
    change ∑ i, c * x i = 0
    rw [← mul_sum, hx, mul_zero]

/-- Explicit carrier formula for `braidSpace`. -/
theorem braidSpace_def (n : ℕ) :
    (braidSpace n : Set (Fin (n + 1) → ℝ)) = {x | ∑ i : Fin (n + 1), x i = 0} := rfl

/-- A vector `x : Fin (n + 1) → ℝ` belongs to `braidSpace n` iff the sum of its coordinates is
zero. -/
@[simp, grind =]
theorem mem_braidSpace_iff {n : ℕ} {x : Fin (n + 1) → ℝ} :
    x ∈ braidSpace n ↔ ∑ i : Fin (n + 1), x i = 0 := Iff.rfl

/-- Canonical $\mathbb{R}$-linear equivalence projecting `braidSpace n` onto its first `n`
coordinates in `Fin n → ℝ` and reconstructing the last coordinate as minus the sum of the first
`n` coordinates. -/
noncomputable def braidSpaceLinearEquiv (n : ℕ) : braidSpace n ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun x i := x.1 i.castSucc
  invFun y := ⟨Fin.snoc y (-∑ i : Fin n, y i), by
    rw [mem_braidSpace_iff, Fin.sum_univ_castSucc]; simp⟩
  left_inv x := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ by simp) i
    have hx0 : ∑ k : Fin (n + 1), x.1 k = 0 := mem_braidSpace_iff.mp x.2
    rw [Fin.sum_univ_castSucc] at hx0
    simp [eq_neg_of_add_eq_zero_right hx0]
  right_inv y := by ext j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forward evaluation of `braidSpaceLinearEquiv` at `i : Fin n`. -/
@[simp, grind =]
theorem braidSpaceLinearEquiv_apply {n : ℕ} (x : braidSpace n) (i : Fin n) :
    braidSpaceLinearEquiv n x i = x.1 i.castSucc := by
  simp [braidSpaceLinearEquiv]

/-- Inverse evaluation of `braidSpaceLinearEquiv` on the first `n` coordinates. -/
@[simp, grind =]
theorem braidSpaceLinearEquiv_symm_apply_castSucc {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    ((braidSpaceLinearEquiv n).symm y).1 i.castSucc = y i := by
  simp [braidSpaceLinearEquiv]

/-- Inverse evaluation of `braidSpaceLinearEquiv` at the last coordinate `Fin.last n`. -/
@[simp, grind =]
theorem braidSpaceLinearEquiv_symm_apply_last {n : ℕ} (y : Fin n → ℝ) :
    ((braidSpaceLinearEquiv n).symm y).1 (Fin.last n) = -∑ i : Fin n, y i := by
  simp [braidSpaceLinearEquiv]

/-- The zero-sum ambient space `braidSpace n` has real dimension `n`. -/
@[simp]
theorem finrank_braidSpace (n : ℕ) : Module.finrank ℝ (braidSpace n) = n :=
  (braidSpaceLinearEquiv n).finrank_eq.trans (Module.finrank_fin_fun ℝ)

/-! ### 2. Hyperplanes $H_{ij}$ and the Real Braid Vector Matroid $\mathcal{B}_n$ -/

/-- Index type of ordered pairs `(i, j)` in `Fin (n + 1) × Fin (n + 1)` with `i < j`, parameterizing
the hyperplanes $H_{ij} = \{x_i = x_j\}$ of the braid arrangement $\mathcal{B}_n$. -/
@[expose] def BraidPair (n : ℕ) : Type :=
  {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2}

/-- Decidable equality on `BraidPair n`. -/
instance instDecidableEqBraidPair (n : ℕ) : DecidableEq (BraidPair n) :=
  inferInstanceAs (DecidableEq {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2})

/-- Finite-type structure on `BraidPair n`. -/
instance instFintypeBraidPair (n : ℕ) : Fintype (BraidPair n) :=
  Subtype.fintype fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 < p.2

/-- Extensionality for ordered coordinate pairs in `BraidPair n`. -/
@[ext]
theorem BraidPair.ext {n : ℕ} {p q : BraidPair n} (h₁ : p.1.1 = q.1.1) (h₂ : p.1.2 = q.1.2) :
    p = q :=
  Subtype.ext (Prod.ext h₁ h₂)

private lemma min_lt_max_of_card_eq_two {α : Type*} [LinearOrder α] {s : Finset α}
    (hcard : #s = 2) (hne : s.Nonempty) : s.min' hne < s.max' hne := by
  refine lt_of_le_of_ne (min'_le s _ (max'_mem s hne)) fun heq ↦ ?_
  have hsub : s ⊆ {s.min' hne} := fun x hx ↦ by
    have hmax : x ≤ s.max' hne := le_max' s x hx
    rw [← heq] at hmax
    exact mem_singleton.mpr (le_antisymm hmax (min'_le s x hx))
  have hle := card_le_card hsub
  rw [hcard, card_singleton] at hle
  omega

private def braidPairEquivPowersetCard (n : ℕ) :
    BraidPair n ≃ (univ : Finset (Fin (n + 1))).powersetCard 2 where
  toFun p := ⟨{p.1.1, p.1.2}, mem_powersetCard.mpr ⟨subset_univ _, card_pair p.2.ne⟩⟩
  invFun s :=
    have hcard : #s.1 = 2 := (mem_powersetCard.mp s.2).2
    have hne : s.1.Nonempty := card_pos.mp (by omega)
    ⟨(s.1.min' hne, s.1.max' hne), min_lt_max_of_card_eq_two hcard hne⟩
  left_inv p := by
    apply BraidPair.ext
    · dsimp only
      let s : Finset (Fin (n + 1)) := {p.1.1, p.1.2}
      have hs : s.Nonempty := insert_nonempty _ _
      exact le_antisymm (min'_le s p.1.1 (mem_insert_self _ _)) (le_min' s hs p.1.1 fun x hx ↦ by
        rcases mem_insert.mp hx with rfl | hx'
        · exact le_rfl
        · rw [mem_singleton.mp hx']; exact p.2.le)
    · dsimp only
      let s : Finset (Fin (n + 1)) := {p.1.1, p.1.2}
      have hs : s.Nonempty := insert_nonempty _ _
      exact le_antisymm (max'_le s hs p.1.2 fun x hx ↦ by
        rcases mem_insert.mp hx with rfl | hx'
        · exact p.2.le
        · rw [mem_singleton.mp hx'])
        (le_max' s p.1.2 (mem_insert_of_mem (mem_singleton_self _)))
  right_inv s := by
    apply Subtype.ext
    dsimp only
    have hcard : #s.1 = 2 := (mem_powersetCard.mp s.2).2
    have hne : s.1.Nonempty := card_pos.mp (by omega)
    have hlt := min_lt_max_of_card_eq_two hcard hne
    exact eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨min'_mem s.1 hne, singleton_subset_iff.mpr (max'_mem s.1 hne)⟩)
      (by rw [card_pair hlt.ne, hcard])

/-- The number of hyperplanes in the braid arrangement $\mathcal{B}_n$ is $\binom{n+1}{2}$. -/
@[simp]
theorem card_braidPair (n : ℕ) : Fintype.card (BraidPair n) = (n + 1).choose 2 := by
  rw [Fintype.card_congr (braidPairEquivPowersetCard n), Fintype.card_coe, card_powersetCard,
    card_univ, Fintype.card_fin]

/-- The coordinate-difference linear functional $x \mapsto x_i - x_j$ on `braidSpace n` associated
to an ordered pair $p = (i, j)$ with $i < j$. -/
noncomputable def braidForm (n : ℕ) (p : BraidPair n) : Module.Dual ℝ (braidSpace n) where
  toFun x := x.1 p.1.1 - x.1 p.1.2
  map_add' x y := by dsimp; ring
  map_smul' c x := by dsimp; ring

/-- Explicit linear-map characterization of `braidForm` via evaluation on `braidSpace n`. -/
theorem braidForm_def (n : ℕ) (p : BraidPair n) :
    (braidForm n p : braidSpace n → ℝ) = fun x ↦ x.1 p.1.1 - x.1 p.1.2 := by
  ext x; simp [braidForm]

/-- Evaluating `braidForm n p` at `x : braidSpace n` yields `x.1 p.1.1 - x.1 p.1.2`. -/
@[simp, grind =]
theorem braidForm_apply {n : ℕ} (p : BraidPair n) (x : braidSpace n) :
    braidForm n p x = x.1 p.1.1 - x.1 p.1.2 := by
  simp [braidForm]

/-- The hyperplane $H_{ij} = \ker(x_i - x_j) \le V$ in `braidSpace n` associated to `p = (i, j)`. -/
noncomputable def braidHyperplane (n : ℕ) (p : BraidPair n) : Submodule ℝ (braidSpace n) :=
  LinearMap.ker (braidForm n p)

/-- Definitional equation for `braidHyperplane`. -/
theorem braidHyperplane_def (n : ℕ) (p : BraidPair n) :
    braidHyperplane n p = LinearMap.ker (braidForm n p) := by
  rw [braidHyperplane]

/-- A vector `x ∈ braidSpace n` lies in `braidHyperplane n p` iff its `p.1.1`-th and `p.1.2`-th
coordinates are equal. -/
@[simp, grind =]
theorem mem_braidHyperplane_iff {n : ℕ} {p : BraidPair n} {x : braidSpace n} :
    x ∈ braidHyperplane n p ↔ x.1 p.1.1 = x.1 p.1.2 := by
  rw [braidHyperplane, LinearMap.mem_ker, braidForm_apply, sub_eq_zero]

/-- The real vector matroid of the braid arrangement $\mathcal{B}_n$, realized by the linear
functionals `braidForm n : BraidPair n → Module.Dual ℝ (braidSpace n)` on ground set `Set.univ`. -/
noncomputable def braidMatroid (n : ℕ) : Matroid (BraidPair n) :=
  Matroid.vectorMatroid ℝ (braidForm n) Set.univ

/-- Definitional equation for `braidMatroid`. -/
theorem braidMatroid_def (n : ℕ) :
    braidMatroid n = Matroid.vectorMatroid ℝ (braidForm n) Set.univ := by
  rw [braidMatroid]

/-- The ground set of `braidMatroid n` is `Set.univ`. -/
@[simp, grind =]
theorem braidMatroid_ground (n : ℕ) : (braidMatroid n).E = Set.univ := by
  rw [braidMatroid_def]; rfl

/-- The braid matroid `braidMatroid n` is finite. -/
instance instFiniteBraidMatroid (n : ℕ) : (braidMatroid n).Finite :=
  ⟨Set.toFinite _⟩

/-- The braid matroid `braidMatroid n` is linearly representable over `ℝ`. -/
theorem braidMatroid_isRepresentableOver (n : ℕ) : (braidMatroid n).IsRepresentableOver ℝ :=
  Matroid.vectorMatroid_isRepresentableOver ℝ (braidForm n) Set.univ

/-- The rank of `braidMatroid n` equals `n`. -/
@[simp]
theorem braidMatroid_rank (n : ℕ) : (braidMatroid n).rank = n := by
  rw [braidMatroid_def, Matroid.vectorMatroid_rank_eq_finrank]
  set Φ : Subspace ℝ (Module.Dual ℝ (braidSpace n)) :=
    Submodule.span ℝ (braidForm n '' Set.univ)
  have hcoann : Φ.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    have hconst : ∀ i : Fin (n + 1), x.1 i = x.1 0 := fun i ↦ by
      rcases eq_or_lt_of_le (Fin.zero_le i) with rfl | hlt
      · rfl
      · let p : BraidPair n := ⟨(0, i), hlt⟩
        have hp : braidForm n p ∈ Φ :=
          Submodule.subset_span (Set.mem_image_of_mem _ (Set.mem_univ p))
        have hz : braidForm n p x = 0 := (Submodule.mem_dualCoannihilator x).mp hx _ hp
        rw [braidForm_apply, sub_eq_zero] at hz
        exact hz.symm
    have hsum : ∑ i : Fin (n + 1), x.1 i = 0 := mem_braidSpace_iff.mp x.2
    simp_rw [hconst] at hsum
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hx0 : x.1 0 = 0 :=
      (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    ext i
    rw [hconst i, hx0]
    rfl
  have hdim := Subspace.finrank_add_finrank_dualCoannihilator_eq Φ
  rw [hcoann, finrank_bot, add_zero, finrank_braidSpace] at hdim
  exact hdim

/-! ### 3. Flat-Lattice Order Isomorphism to $\Pi_n$ -/

private lemma sum_ite_part_eq (n : ℕ) (P : Finpartition (univ : Finset (Fin (n + 1))))
    (B : Finset (Fin (n + 1))) (hB : B ∈ P.parts) (c : ℝ) :
    (∑ k : Fin (n + 1), if P.part k = B then c else 0) = (#B : ℝ) * c := by
  have hfilter : (univ.filter fun k : Fin (n + 1) ↦ P.part k = B) = B := by
    ext k; simp [P.part_eq_iff_mem hB]
  rw [← sum_filter, hfilter, sum_const, nsmul_eq_mul]

/-- For every partition `P` of `Fin (n + 1)`, the set of ordered pairs `(i, j)` lying in a common
block of `P` is a flat of `braidMatroid n`. -/
theorem braidMatroid_isFlat_samePart (n : ℕ) (P : Finpartition (univ : Finset (Fin (n + 1)))) :
    (braidMatroid n).IsFlat {p : BraidPair n | P.part p.1.1 = P.part p.1.2} := by
  let S : Set (BraidPair n) := {p | P.part p.1.1 = P.part p.1.2}
  change (braidMatroid n).IsFlat S
  rw [Matroid.isFlat_iff_closure_eq]
  refine Set.Subset.antisymm (fun p hp ↦ ?_)
    ((braidMatroid n).subset_closure _ (Set.subset_univ _))
  rw [braidMatroid_def, Matroid.mem_vectorMatroid_closure_iff, Set.inter_univ] at hp
  by_contra hpnot
  change P.part p.1.1 ≠ P.part p.1.2 at hpnot
  set B₁ := P.part p.1.1
  set B₂ := P.part p.1.2
  have hB₁ : B₁ ∈ P.parts := P.part_mem.mpr (mem_univ p.1.1)
  have hB₂ : B₂ ∈ P.parts := P.part_mem.mpr (mem_univ p.1.2)
  let w : Fin (n + 1) → ℝ := fun k ↦
    (if P.part k = B₁ then (#B₂ : ℝ) else 0) - (if P.part k = B₂ then (#B₁ : ℝ) else 0)
  have hw_mem : w ∈ braidSpace n := by
    rw [mem_braidSpace_iff]
    dsimp only [w]
    rw [sum_sub_distrib, sum_ite_part_eq n P B₁ hB₁, sum_ite_part_eq n P B₂ hB₂]
    ring
  let v : braidSpace n := ⟨w, hw_mem⟩
  let K : Submodule ℝ (Module.Dual ℝ (braidSpace n)) :=
    LinearMap.ker (Module.Dual.eval ℝ (braidSpace n) v)
  have hsub : braidForm n '' S ⊆ (K : Set (Module.Dual ℝ (braidSpace n))) := by
    rintro _ ⟨q, hq, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Module.Dual.eval_apply, braidForm_apply]
    have hq_eq : P.part q.1.1 = P.part q.1.2 := hq
    change w q.1.1 - w q.1.2 = 0
    dsimp only [w]
    rw [hq_eq, sub_self]
  have hp0 : braidForm n p v = 0 := Submodule.span_le.mpr hsub hp.2
  have hpos₁ : (0 : ℝ) < #B₁ := Nat.cast_pos.mpr (P.nonempty_of_mem_parts hB₁).card_pos
  have hpos₂ : (0 : ℝ) < #B₂ := Nat.cast_pos.mpr (P.nonempty_of_mem_parts hB₂).card_pos
  have hp_val : braidForm n p v = (#B₂ : ℝ) + (#B₁ : ℝ) := by
    rw [braidForm_apply]
    change w p.1.1 - w p.1.2 = (#B₂ : ℝ) + (#B₁ : ℝ)
    dsimp only [w]
    have h11 : P.part p.1.1 = B₁ := rfl
    have h22 : P.part p.1.2 = B₂ := rfl
    simp only [h11, h22, hpnot, hpnot.symm, ↓reduceIte]
    ring
  linarith

/-- Every braid matroid `braidMatroid n` is simple (loopless with no parallel pairs). -/
instance instSimpleBraidMatroid (n : ℕ) : (braidMatroid n).Simple := by
  rw [Matroid.simple_iff_isFlat_empty_and_singleton]
  refine ⟨?_, fun e _ ↦ ?_⟩
  · have hempty : {p : BraidPair n | (⊥ : Finpartition (univ : Finset (Fin (n + 1)))).part p.1.1 =
        (⊥ : Finpartition (univ : Finset (Fin (n + 1)))).part p.1.2} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [Finpartition.part_bot (mem_univ p.1.1), Finpartition.part_bot (mem_univ p.1.2),
        singleton_inj]
      exact p.2.ne
    exact hempty ▸ braidMatroid_isFlat_samePart n ⊥
  · let P₀ : Finpartition (univ : Finset (Fin (n + 1))) := ⊥
    have h₁ : ({e.1.1} : Finset (Fin (n + 1))) ∈ P₀.parts :=
      Finpartition.mem_bot_iff.mpr ⟨e.1.1, mem_univ _, rfl⟩
    have h₂ : ({e.1.2} : Finset (Fin (n + 1))) ∈ P₀.parts :=
      Finpartition.mem_bot_iff.mpr ⟨e.1.2, mem_univ _, rfl⟩
    let P := P₀.mergeParts h₁ h₂
    have hpair_mem : ({e.1.1, e.1.2} : Finset (Fin (n + 1))) ∈ P.parts := by
      have hunion : ({e.1.1} : Finset (Fin (n + 1))) ⊔ {e.1.2} = {e.1.1, e.1.2} := by ext x; simp
      rw [Finpartition.parts_mergeParts, hunion]
      exact mem_insert_self _ _
    have hsing : {p : BraidPair n | P.part p.1.1 = P.part p.1.2} = {e} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
      · by_cases hp1 : p.1.1 ∈ ({e.1.1, e.1.2} : Finset (Fin (n + 1)))
        · have hpart1 : P.part p.1.1 = {e.1.1, e.1.2} := P.part_eq_of_mem hpair_mem hp1
          have hp2 : p.1.2 ∈ ({e.1.1, e.1.2} : Finset (Fin (n + 1))) := by
            rw [← hpart1, hp]; exact P.mem_part (mem_univ p.1.2)
          rcases mem_insert.mp hp1 with h11 | h12 <;> rcases mem_insert.mp hp2 with h21 | h22
          · exact absurd (h11.trans h21.symm) p.2.ne
          · exact BraidPair.ext h11 (mem_singleton.mp h22)
          · have h12' := mem_singleton.mp h12
            exact absurd (p.2.trans (h21.trans_lt (e.2.trans_eq h12'.symm))) (lt_irrefl _)
          · exact absurd ((mem_singleton.mp h12).trans (mem_singleton.mp h22).symm) p.2.ne
        · have hne11 : p.1.1 ≠ e.1.1 := fun h ↦ hp1 (by simp [h])
          have hne12 : p.1.1 ≠ e.1.2 := fun h ↦ hp1 (by simp [h])
          have hmemP : ({p.1.1} : Finset (Fin (n + 1))) ∈ P.parts := by
            rw [Finpartition.parts_mergeParts]
            refine mem_insert_of_mem (mem_erase.mpr ⟨by simpa using hne12,
              mem_erase.mpr ⟨by simpa using hne11,
                Finpartition.mem_bot_iff.mpr ⟨p.1.1, mem_univ _, rfl⟩⟩⟩)
          have hpart1 : P.part p.1.1 = {p.1.1} := P.part_eq_of_mem hmemP (mem_singleton_self _)
          have hp2 : p.1.2 ∈ ({p.1.1} : Finset (Fin (n + 1))) := by
            rw [← hpart1, hp]; exact P.mem_part (mem_univ p.1.2)
          exact absurd (mem_singleton.mp hp2).symm p.2.ne
      · subst hp
        rw [P.part_eq_of_mem hpair_mem (by simp), P.part_eq_of_mem hpair_mem (by simp)]
    exact hsing ▸ braidMatroid_isFlat_samePart n P

/-- Every braid matroid `braidMatroid n` is loopless. -/
instance instLooplessBraidMatroid (n : ℕ) : (braidMatroid n).Loopless :=
  inferInstance

/-- Equivalence relation on `Fin (n + 1)` induced by a flat `F` of `braidMatroid n`: coordinates
`i` and `j` are equivalent iff every vector `x ∈ braidSpace n` annihilated by all functionals in
`F` satisfies `x.1 i = x.1 j`. -/
def braidFlatSetoid (n : ℕ) (F : (braidMatroid n).Flat) : Setoid (Fin (n + 1)) where
  r i j := ∀ x : braidSpace n, (∀ q ∈ F, braidForm n q x = 0) → x.1 i = x.1 j
  iseqv :=
    { refl := fun _ _ _ ↦ rfl
      symm := fun hij x hx ↦ (hij x hx).symm
      trans := fun hij hjk x hx ↦ (hij x hx).trans (hjk x hx) }

private lemma braidFlatSetoid_rel_iff_mem {n : ℕ} (F : (braidMatroid n).Flat) (p : BraidPair n) :
    (braidFlatSetoid n F).r p.1.1 p.1.2 ↔ p ∈ F := by
  refine ⟨fun hrel ↦ ?_, fun hp x hx ↦ sub_eq_zero.mp (hx p hp)⟩
  set Φ : Subspace ℝ (Module.Dual ℝ (braidSpace n)) :=
    Submodule.span ℝ (braidForm n '' (F : Set (BraidPair n)))
  have hmem_da : braidForm n p ∈ Φ.dualCoannihilator.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro x hx
    rw [braidForm_apply, sub_eq_zero]
    refine hrel x fun q hq ↦ ?_
    have hqΦ : braidForm n q ∈ Φ :=
      Submodule.subset_span (Set.mem_image_of_mem _ (SetLike.mem_coe.mpr hq))
    exact (Submodule.mem_dualCoannihilator x).mp hx _ hqΦ
  rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at hmem_da
  have hcl :
      p ∈ (Matroid.vectorMatroid ℝ (braidForm n) Set.univ).closure (F : Set (BraidPair n)) := by
    rw [Matroid.mem_vectorMatroid_closure_iff, Set.inter_univ]
    exact ⟨Set.mem_univ p, hmem_da⟩
  have hcl_eq :
      (Matroid.vectorMatroid ℝ (braidForm n) Set.univ).closure (F : Set (BraidPair n)) =
        (F : Set (BraidPair n)) := by
    rw [← braidMatroid_def]; exact F.closure_coe
  exact SetLike.mem_coe.mp (hcl_eq ▸ hcl)

/-- Partition of `univ : Finset (Fin (n + 1))` associated to a flat `F` of `braidMatroid n`. -/
noncomputable def braidFlatToPartition (n : ℕ) (F : (braidMatroid n).Flat) :
    Finpartition (univ : Finset (Fin (n + 1))) := by
  classical
  exact Finpartition.ofSetoid (braidFlatSetoid n F)

private lemma mem_part_braidFlatToPartition_iff {n : ℕ} (F : (braidMatroid n).Flat)
    (i j : Fin (n + 1)) :
    j ∈ (braidFlatToPartition n F).part i ↔ (braidFlatSetoid n F).r i j := by
  classical
  simpa only [braidFlatToPartition] using
    Finpartition.mem_part_ofSetoid_iff_rel (s := braidFlatSetoid n F) (a := i) (b := j)

private lemma part_braidFlatToPartition_eq_iff {n : ℕ} (F : (braidMatroid n).Flat)
    (i j : Fin (n + 1)) :
    (braidFlatToPartition n F).part i = (braidFlatToPartition n F).part j ↔
      (braidFlatSetoid n F).r i j := by
  rw [← (braidFlatToPartition n F).mem_part_iff_part_eq_part (mem_univ i) (mem_univ j),
    mem_part_braidFlatToPartition_iff]
  exact ⟨(braidFlatSetoid n F).symm, (braidFlatSetoid n F).symm⟩

/-- Order isomorphism between the flat lattice `(braidMatroid n).Flat` of the braid arrangement
$\mathcal{B}_n$ and the partition lattice `Finpartition (Finset.univ : Finset (Fin (n + 1)))`,
ordered by partition coarsening (`⊥` = singletons, `⊤` = single block). -/
noncomputable def braidFlatOrderIsoUniv (n : ℕ) :
    (braidMatroid n).Flat ≃o Finpartition (univ : Finset (Fin (n + 1))) where
  toFun := braidFlatToPartition n
  invFun P := ⟨{p | P.part p.1.1 = P.part p.1.2}, braidMatroid_isFlat_samePart n P⟩
  left_inv F := by
    ext p
    change (braidFlatToPartition n F).part p.1.1 = (braidFlatToPartition n F).part p.1.2 ↔ p ∈ F
    rw [part_braidFlatToPartition_eq_iff, braidFlatSetoid_rel_iff_mem]
  right_inv P := by
    let FP : (braidMatroid n).Flat :=
      ⟨{p | P.part p.1.1 = P.part p.1.2}, braidMatroid_isFlat_samePart n P⟩
    refine Finpartition.ext_of_part fun i _ ↦ ?_
    ext j
    change j ∈ (braidFlatToPartition n FP).part i ↔ j ∈ P.part i
    rw [mem_part_braidFlatToPartition_iff]
    have hrel : (braidFlatSetoid n FP).r i j ↔ P.part i = P.part j := by
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact braidFlatSetoid_rel_iff_mem FP ⟨(i, j), hij⟩
      · exact iff_of_true ((braidFlatSetoid n FP).refl i) rfl
      · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · exact ((braidFlatSetoid_rel_iff_mem FP ⟨(j, i), hji⟩).mp
            ((braidFlatSetoid n FP).symm h)).symm
        · exact (braidFlatSetoid n FP).symm
            ((braidFlatSetoid_rel_iff_mem FP ⟨(j, i), hji⟩).mpr h.symm)
    rw [hrel, P.mem_part_iff_part_eq_part (mem_univ j) (mem_univ i)]
    exact eq_comm
  map_rel_iff' {F₁ F₂} := by
    refine ⟨fun h p hp ↦ ?_, fun h ↦ ?_⟩
    · change braidFlatToPartition n F₁ ≤ braidFlatToPartition n F₂ at h
      rw [← braidFlatSetoid_rel_iff_mem, ← part_braidFlatToPartition_eq_iff] at hp ⊢
      exact Finpartition.part_eq_part_of_le h hp
    · change braidFlatToPartition n F₁ ≤ braidFlatToPartition n F₂
      rw [Finpartition.le_iff_forall_part_subset]
      intro i j hj
      rw [mem_part_braidFlatToPartition_iff] at hj ⊢
      exact fun x hx ↦ hj x fun q hq ↦ hx q (h hq)

/-- Two coordinates `i, j : Fin (n + 1)` lie in the same block of `braidFlatOrderIsoUniv n F` with
`i < j` iff the pair `(i, j)` belongs to the flat `F`. -/
@[simp, grind =]
theorem braidFlatOrderIsoUniv_part_eq_iff {n : ℕ} (F : (braidMatroid n).Flat) (p : BraidPair n) :
    (braidFlatOrderIsoUniv n F).part p.1.1 = (braidFlatOrderIsoUniv n F).part p.1.2 ↔ p ∈ F := by
  change (braidFlatToPartition n F).part p.1.1 = (braidFlatToPartition n F).part p.1.2 ↔ p ∈ F
  rw [part_braidFlatToPartition_eq_iff, braidFlatSetoid_rel_iff_mem]

/-- Membership in `(braidFlatOrderIsoUniv n).symm P` holds iff `p.1.1` and `p.1.2` belong to the
same block of `P`. -/
@[simp, grind =]
theorem mem_braidFlatOrderIsoUniv_symm_iff {n : ℕ}
    (P : Finpartition (univ : Finset (Fin (n + 1)))) (p : BraidPair n) :
    p ∈ (braidFlatOrderIsoUniv n).symm P ↔ P.part p.1.1 = P.part p.1.2 := Iff.rfl

/-- The set-partition lattice $\Pi_n$ of $\{1, \dots, n + 1\}$ ordered by coarsening. -/
abbrev BraidPartitionLattice (n : ℕ) : Type :=
  Finpartition (Icc 1 (n + 1))

/-- Order-preserving bijection between `univ : Finset (Fin (n + 1))` and `Finset.Icc 1 (n + 1)`
sending `i ↦ i.1 + 1`. -/
@[expose] def finSuccSetEquivIcc (n : ℕ) :
    (univ : Finset (Fin (n + 1))) ≃ Icc 1 (n + 1) where
  toFun i := ⟨i.1.1 + 1, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  invFun k := ⟨⟨k.1 - 1, by have := (mem_Icc.mp k.2).1; have := (mem_Icc.mp k.2).2; omega⟩,
    mem_univ _⟩
  left_inv i := by apply Subtype.ext; apply Fin.ext; dsimp only; omega
  right_inv k := by apply Subtype.ext; dsimp only; have := (mem_Icc.mp k.2).1; omega

/-- Forward evaluation of `finSuccSetEquivIcc`. -/
@[simp, grind =]
theorem coe_finSuccSetEquivIcc_apply {n : ℕ} (i : (univ : Finset (Fin (n + 1)))) :
    (finSuccSetEquivIcc n i : ℕ) = i.1.1 + 1 := rfl

/-- Inverse evaluation of `finSuccSetEquivIcc`. -/
@[simp, grind =]
theorem coe_finSuccSetEquivIcc_symm_apply {n : ℕ} (k : Icc 1 (n + 1)) :
    ((finSuccSetEquivIcc n).symm k).1.1 = k.1 - 1 := rfl

/-- Canonical order isomorphism from the flat lattice `(braidMatroid n).Flat` of the real braid
arrangement $\mathcal{B}_n$ to the partition lattice $\Pi_n = \mathrm{Finpartition}(\{1, \dots,
n+1\})$. -/
noncomputable def braidFlatOrderIso (n : ℕ) :
    (braidMatroid n).Flat ≃o BraidPartitionLattice n :=
  (braidFlatOrderIsoUniv n).trans (Finpartition.orderIsoOfSetEquiv (finSuccSetEquivIcc n))

/-- Unfolding formula for `braidFlatOrderIso` as the composition of `braidFlatOrderIsoUniv` and
`Finpartition.orderIsoOfSetEquiv (finSuccSetEquivIcc n)`. -/
theorem braidFlatOrderIso_def (n : ℕ) :
    braidFlatOrderIso n =
      (braidFlatOrderIsoUniv n).trans (Finpartition.orderIsoOfSetEquiv (finSuccSetEquivIcc n)) := by
  rw [braidFlatOrderIso]

private lemma finSuccSetEquivIcc_symm_val {n : ℕ} (i : Fin (n + 1)) (h : i.1 + 1 ∈ Icc 1 (n + 1)) :
    ((finSuccSetEquivIcc n).symm ⟨i.1 + 1, h⟩).1 = i := by
  apply Fin.ext
  rw [coe_finSuccSetEquivIcc_symm_apply]
  exact Nat.add_sub_cancel i.1 1

private lemma mapBlock_finSucc_part_eq_iff {n : ℕ}
    (P : Finpartition (univ : Finset (Fin (n + 1)))) (i j : Fin (n + 1)) :
    (Finpartition.mapSetEquiv (finSuccSetEquivIcc n) P).part (i.1 + 1) =
      (Finpartition.mapSetEquiv (finSuccSetEquivIcc n) P).part (j.1 + 1) ↔
      P.part i = P.part j := by
  set e := finSuccSetEquivIcc n
  set Q := Finpartition.mapSetEquiv e P
  have hi_mem : i.1 + 1 ∈ Icc 1 (n + 1) := mem_Icc.mpr ⟨by omega, by omega⟩
  have hj_mem : j.1 + 1 ∈ Icc 1 (n + 1) := mem_Icc.mpr ⟨by omega, by omega⟩
  have hB : Finpartition.mapBlock e (P.part i) ∈ Q.parts :=
    mem_image_of_mem _ (P.part_mem.mpr (mem_univ i))
  have hi_in : i.1 + 1 ∈ Finpartition.mapBlock e (P.part i) := by
    rw [Finpartition.mem_mapBlock]
    exact ⟨hi_mem, (finSuccSetEquivIcc_symm_val i hi_mem).symm ▸ P.mem_part (mem_univ i)⟩
  have hQpart_i : Q.part (i.1 + 1) = Finpartition.mapBlock e (P.part i) :=
    Q.part_eq_of_mem hB hi_in
  rw [eq_comm (a := Q.part (i.1 + 1)), ← Q.mem_part_iff_part_eq_part hj_mem hi_mem, hQpart_i,
    Finpartition.mem_mapBlock]
  refine ⟨fun ⟨hj', hm⟩ ↦ ?_, fun h ↦ ⟨hj_mem, ?_⟩⟩
  · rw [finSuccSetEquivIcc_symm_val j hj'] at hm
    exact ((P.mem_part_iff_part_eq_part (mem_univ j) (mem_univ i)).mp hm).symm
  · rw [finSuccSetEquivIcc_symm_val j hj_mem]
    exact (P.mem_part_iff_part_eq_part (mem_univ j) (mem_univ i)).mpr h.symm

/-- For any flat `F` of `braidMatroid n` and ordered pair `p = (i, j)`, `p ∈ F` holds iff
`i.1 + 1` and `j.1 + 1` belong to the same block of `braidFlatOrderIso n F`. -/
@[simp, grind =]
theorem braidFlatOrderIso_part_eq_iff {n : ℕ} (F : (braidMatroid n).Flat) (p : BraidPair n) :
    (braidFlatOrderIso n F).part (p.1.1.1 + 1) = (braidFlatOrderIso n F).part (p.1.2.1 + 1) ↔
      p ∈ F := by
  dsimp only [braidFlatOrderIso, OrderIso.trans_apply, Finpartition.orderIsoOfSetEquiv_apply]
  rw [mapBlock_finSucc_part_eq_iff, braidFlatOrderIsoUniv_part_eq_iff]

/-- Membership of `p = (i, j)` in `(braidFlatOrderIso n).symm Q` holds iff `i.1 + 1` and `j.1 + 1`
belong to the same block of `Q : BraidPartitionLattice n`. -/
@[simp, grind =]
theorem mem_braidFlatOrderIso_symm_iff {n : ℕ} (Q : BraidPartitionLattice n) (p : BraidPair n) :
    p ∈ (braidFlatOrderIso n).symm Q ↔ Q.part (p.1.1.1 + 1) = Q.part (p.1.2.1 + 1) := by
  rw [← braidFlatOrderIso_part_eq_iff ((braidFlatOrderIso n).symm Q) p,
    OrderIso.apply_symm_apply]

end Papers.arxiv_2406_18932
