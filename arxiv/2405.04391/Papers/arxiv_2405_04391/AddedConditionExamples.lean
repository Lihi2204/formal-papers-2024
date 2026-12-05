module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Thomas Karam, "On small densities defined without pseudorandomness", arXiv:2405.04391 (v1),
   https://arxiv.org/abs/2405.04391. Original paper copyright (c) 2024 Thomas Karam, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Additive.CubeLinearForm
public import Mathlib.Algebra.Order.Floor.Div

import Mathlib.Tactic.Ring

/-!
# Linearly Independent and Last-Form Separated Cube Condition Examples

This module formalizes the opening examples of Section 2 (`lines 196–210`) of Thomas Karam,
*On small densities defined without pseudorandomness* (`arXiv:2405.04391v1`), over prime fields
`ZMod p` (`p ≥ 3`) under standard Lean axioms:

1. **Coordinate-block projection sums and Boolean-cube helpers**: `blockProjSum` sums coordinate
   projections `LinearMap.proj j` over `[a, b)`, accompanied by `card_filter_Ico_fin`,
   `sum_filter_Ico_eq`, `card_boolCube_alphabet`, and `cubeDensity_boolCube_forall_mem_zero`.
2. **Example 1 (`\label{Example 1}`, `line 201`)**: The pairwise coordinate-sum family
   `example1Forms` (`x₀ + xᵢ` for `1 ≤ i < k`) and the augmented family `example1Augmented`
   (`{x₀} ∪ {x₀ + xᵢ}`) are `1`-separated (hence linearly independent over `ZMod p`), yet fail
   probabilistic independence on `{0, 1} ^ n`; moreover, fixing `x₀` restricts every `x₀ + xᵢ` to
   `{x₀, x₀ + 1}`.
3. **Example 2 (Section 2.1, `lines 208–210`)**: With `q = (p - 1) / 2` and `k = r ⌈/⌉ q`, the
   disjoint half-block sums `example2Psi` and `example2Rho`, full-block sums
   `example2Phi i = example2Psi i + example2Rho i`, and aggregate form
   `example2New = ∑ i, example2Psi i` satisfy
   `r ≤ (example2New p r n - ∑ i, a i • example2Phi p r n i).zmodSupport.card` for every
   `a : Fin k → ZMod p`, while `∀ i, example2Phi p r n i x = 0` on `{0, 1} ^ n` forces
   `example2New p r n x = 0` and leaves the Boolean-cube density unchanged and strictly positive.

## Main declarations

* `Papers.arxiv_2405_04391.card_filter_Ico_fin`, `Papers.arxiv_2405_04391.sum_filter_Ico_eq`,
  `Papers.arxiv_2405_04391.card_boolCube_alphabet`,
  `Papers.arxiv_2405_04391.cubeDensity_boolCube_forall_mem_zero`.
* `Papers.arxiv_2405_04391.blockProjSum`, `Papers.arxiv_2405_04391.blockProjSum_def`,
  `Papers.arxiv_2405_04391.blockProjSum_apply`, `Papers.arxiv_2405_04391.blockProjSum_single`,
  `Papers.arxiv_2405_04391.blockProjSum_eq_sum_Ico`,
  `Papers.arxiv_2405_04391.zmodSupport_blockProjSum`.
* `Papers.arxiv_2405_04391.example1Augmented`,
  `Papers.arxiv_2405_04391.example1Augmented_def`,
  `Papers.arxiv_2405_04391.example1Augmented_apply`,
  `Papers.arxiv_2405_04391.example1Forms`, `Papers.arxiv_2405_04391.example1Forms_def`,
  `Papers.arxiv_2405_04391.example1Forms_apply`,
  `Papers.arxiv_2405_04391.isSeparated_one_example1Augmented`,
  `Papers.arxiv_2405_04391.isSeparated_one_example1Forms`,
  `Papers.arxiv_2405_04391.example1_cubeDensity_not_indep`,
  `Papers.arxiv_2405_04391.example1_augmented_mem_pair`,
  `Papers.arxiv_2405_04391.example1_augmented_cubeDensity_not_indep`.
* `Papers.arxiv_2405_04391.example2Psi`, `Papers.arxiv_2405_04391.example2Psi_def`,
  `Papers.arxiv_2405_04391.example2Psi_apply`, `Papers.arxiv_2405_04391.example2Rho`,
  `Papers.arxiv_2405_04391.example2Rho_def`, `Papers.arxiv_2405_04391.example2Rho_apply`,
  `Papers.arxiv_2405_04391.example2Phi`, `Papers.arxiv_2405_04391.example2Phi_def`,
  `Papers.arxiv_2405_04391.example2Phi_apply`, `Papers.arxiv_2405_04391.example2New`,
  `Papers.arxiv_2405_04391.example2New_def`, `Papers.arxiv_2405_04391.example2New_apply`,
  `Papers.arxiv_2405_04391.example2_zmodSupport_sub_ge`,
  `Papers.arxiv_2405_04391.example2_implies_new_eq_zero`,
  `Papers.arxiv_2405_04391.example2_cubeDensity_and_eq`,
  `Papers.arxiv_2405_04391.example2_cubeDensity_pos`.

## Source correspondence

* Section 2, Example 1 (`\label{Example 1}`, `line 201`) ↔ `example1Forms`, `example1Augmented`,
  `isSeparated_one_example1Forms`, `isSeparated_one_example1Augmented`,
  `example1_cubeDensity_not_indep`, `example1_augmented_mem_pair`,
  `example1_augmented_cubeDensity_not_indep`.
* Section 2.1, Example 2 (`lines 208–210`) ↔ `example2Psi`, `example2Rho`, `example2Phi`,
  `example2New`, `example2_zmodSupport_sub_ge`, `example2_implies_new_eq_zero`,
  `example2_cubeDensity_and_eq`, `example2_cubeDensity_pos`.

## Formalization Notes

* **Section 2.1, Example 2 (`line 208`, `arXiv:2405.04391v1`)**: The upper summation index of
  `\psi_i` is printed as `2(i - 1)q`, which makes the 1-indexed range `[(2i - 2)q + 1, 2(i - 1)q]`
  empty (`\psi_i = 0`). It is formalized here with the intended half-block `[2iq, (2i + 1)q)`
  (1-indexed `[(2i - 2)q + 1, (2i - 1)q]`); see `Papers/arxiv_2405_04391/Errata.lean` and
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2405_04391

open Function LinearMap
open scoped BigOperators

/-! ### Coordinate-Interval Helpers and Block Projection Sums -/

section BlockHelpers

/-- Cardinality of the coordinate interval `{j : Fin n | a ≤ j.1 ∧ j.1 < b}` when `b ≤ n`. -/
theorem card_filter_Ico_fin {n a b : ℕ} (hbn : b ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter fun j ↦ a ≤ j.1 ∧ j.1 < b).card = b - a := by
  have himg : ((Finset.univ : Finset (Fin n)).filter fun j ↦ a ≤ j.1 ∧ j.1 < b).image Fin.val =
      Finset.Ico a b := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    exact ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hm ↦ ⟨⟨m, hm.2.trans_le hbn⟩, hm, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]

/-- Reindexing a sum over the `i`-th contiguous block `[i * r, (i + 1) * r)` inside `Fin n` as a
sum over `Fin r` when `(i + 1) * r ≤ n`. -/
theorem sum_filter_Ico_eq {α : Type*} [AddCommMonoid α] {n r i : ℕ}
    (hir : (i + 1) * r ≤ n) (x : Fin n → α) :
    ∑ m ∈ (Finset.univ : Finset (Fin n)).filter (fun m ↦ i * r ≤ m.1 ∧ m.1 < (i + 1) * r), x m =
      ∑ j : Fin r, x ⟨i * r + j.1, lt_of_lt_of_le (by
        have := j.isLt; rw [add_mul, one_mul]; omega) hir⟩ := by
  symm
  refine Finset.sum_nbij (fun j ↦ ⟨i * r + j.1, lt_of_lt_of_le (by
      have := j.isLt; rw [add_mul, one_mul]; omega) hir⟩)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _, by
      have hlt : i * r + j.1 < (i + 1) * r := by have := j.isLt; rw [add_mul, one_mul]; omega
      exact hlt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun m hm ↦ ⟨⟨m.1 - i * r, by
      have hmf := (Finset.mem_filter.mp hm).2; rw [add_mul, one_mul] at hmf; omega⟩,
      Finset.mem_univ _, Fin.ext (by have hmf := (Finset.mem_filter.mp hm).2; dsimp; omega)⟩)
    (fun _ _ ↦ rfl)

private lemma zmod_val_lt_ne {p a b : ℕ} (ha : a < p) (hb : b < p) (hab : a ≠ b) :
    (a : ZMod p) ≠ (b : ZMod p) := by
  have : NeZero p := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
  exact hab hv

private lemma zmod_one_ne_zero {p : ℕ} (hp : 2 ≤ p) : (1 : ZMod p) ≠ 0 := by
  simpa using zmod_val_lt_ne (by omega) (by omega) (by decide : 1 ≠ 0)

private lemma zmod_two_ne_zero {p : ℕ} (hp : 3 ≤ p) : (2 : ZMod p) ≠ 0 := by
  simpa using zmod_val_lt_ne (by omega) (by omega) (by decide : 2 ≠ 0)

private lemma zmod_two_ne_one {p : ℕ} (hp : 3 ≤ p) : (2 : ZMod p) ≠ 1 := by
  simpa using zmod_val_lt_ne (by omega) (by omega) (by decide : 2 ≠ 1)

/-- For `2 ≤ p`, the Boolean alphabet `{0, 1} : Finset (ZMod p)` has cardinality `2`. -/
theorem card_boolCube_alphabet {p : ℕ} (hp : 2 ≤ p) : ({0, 1} : Finset (ZMod p)).card = 2 :=
  Finset.card_pair (zmod_one_ne_zero hp).symm

private lemma add_eq_val_iff_boolCube {p : ℕ} (hp : 3 ≤ p) {u v : ZMod p}
    (hu : u ∈ ({0, 1} : Finset (ZMod p))) (hv : v ∈ ({0, 1} : Finset (ZMod p))) :
    (u + v = 0 ↔ u = 0 ∧ v = 0) ∧ (u + v = 2 ↔ u = 1 ∧ v = 1) := by
  have h10 := zmod_one_ne_zero (by omega : 2 ≤ p)
  have h20 := zmod_two_ne_zero hp
  have h21 := zmod_two_ne_one hp
  have h2 : (1 : ZMod p) + 1 = 2 := by ring
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  constructor <;> (rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    simp [h10, h10.symm, h2, h20, h20.symm, h21.symm])

private lemma sum_eq_zero_implies_forall_eq_zero {p n : ℕ} (hp : 2 ≤ p)
    {I : Finset (Fin n)} (hIp : I.card < p) {x : Fin n → ZMod p}
    (hx : ∀ j ∈ I, x j ∈ ({0, 1} : Finset (ZMod p))) (hsum : ∑ j ∈ I, x j = 0) :
    ∀ j ∈ I, x j = 0 := by
  let b : Fin n → ℕ := fun j ↦ if x j = 0 then 0 else 1
  have hcast : ((∑ j ∈ I, b j : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_sum]
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans hsum
    rcases Finset.mem_insert.mp (hx j hj) with h0 | h1
    · simp [b, h0]
    · simp [b, Finset.mem_singleton.mp h1, zmod_one_ne_zero hp]
  have hle : ∑ j ∈ I, b j ≤ I.card := (Finset.sum_le_sum fun j _ ↦ by
    dsimp [b]; split_ifs <;> [exact Nat.zero_le 1; exact le_rfl]).trans
    (by rw [Finset.sum_const, smul_eq_mul, mul_one])
  have hzero :=
    Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ p).mp hcast) (hle.trans_lt hIp)
  intro j hj
  by_contra hxj
  have hbj := Finset.sum_eq_zero_iff.mp hzero j hj
  simp [b, hxj] at hbj

/-- For `2 ≤ p`, the Boolean-cube density of points vanishing on `J : Finset (Fin n)` equals
`2 ^ (-(J.card : ℤ))`. -/
theorem cubeDensity_boolCube_forall_mem_zero {p n : ℕ} (hp : 2 ≤ p) (J : Finset (Fin n)) :
    Finset.cubeDensity ({0, 1} : Finset (ZMod p)) (fun x ↦ ∀ j ∈ J, x j = 0) =
      (2 : ℝ) ^ (-(J.card : ℤ)) := by
  simpa [card_boolCube_alphabet hp] using Finset.cubeDensity_forall_mem_eq
    (S := ({0, 1} : Finset (ZMod p))) ⟨0, Finset.mem_insert_self _ _⟩ J (fun _ ↦ 0)
    (fun _ _ ↦ Finset.mem_insert_self _ _)

/-- Sum of coordinate projections `LinearMap.proj j` over `j : Fin n` with `a ≤ j.1 ∧ j.1 < b`. -/
def blockProjSum (p n a b : ℕ) : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
  ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j ↦ a ≤ j.1 ∧ j.1 < b), LinearMap.proj j

/-- Definitional unfolding of `blockProjSum`. -/
theorem blockProjSum_def (p n a b : ℕ) :
    blockProjSum p n a b =
      ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j ↦ a ≤ j.1 ∧ j.1 < b),
        LinearMap.proj j := by rfl

/-- Evaluation of `blockProjSum` on a vector `x : Fin n → ZMod p`. -/
@[simp]
theorem blockProjSum_apply (p n a b : ℕ) (x : Fin n → ZMod p) :
    blockProjSum p n a b x =
      ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j ↦ a ≤ j.1 ∧ j.1 < b), x j := by
  simp [blockProjSum_def]

/-- Standard-basis evaluation of `blockProjSum`. -/
theorem blockProjSum_single {p n : ℕ} (a b : ℕ) (k : Fin n) :
    blockProjSum p n a b (Pi.single k (1 : ZMod p)) = if a ≤ k.1 ∧ k.1 < b then 1 else 0 := by
  rw [blockProjSum_apply]
  split_ifs with hk
  · rw [Finset.sum_eq_single k (fun j _ hjk ↦ Pi.single_eq_of_ne hjk 1)
      (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩) h), Pi.single_eq_same]
  · exact Finset.sum_eq_zero fun j hj ↦
      Pi.single_eq_of_ne (fun hjk ↦ by subst hjk; exact hk (Finset.mem_filter.mp hj).2) 1

/-- When `b ≤ n`, `blockProjSum p n a b` equals the projection sum indexed by `Finset.Ico a b`. -/
theorem blockProjSum_eq_sum_Ico {p n a b : ℕ} (hbn : b ≤ n) :
    blockProjSum p n a b = ∑ j ∈ (Finset.Ico a b).attach,
      LinearMap.proj ⟨j.1, (Finset.mem_Ico.mp j.2).2.trans_le hbn⟩ := by
  refine LinearMap.ext fun x ↦ ?_
  rw [blockProjSum_apply, LinearMap.sum_apply]
  simp_rw [LinearMap.proj_apply]
  symm
  refine Finset.sum_nbij (fun j ↦ ⟨j.1, (Finset.mem_Ico.mp j.2).2.trans_le hbn⟩)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp j.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg Fin.val h))
    (fun k hk ↦ ⟨⟨k.1, Finset.mem_Ico.mpr (Finset.mem_filter.mp hk).2⟩,
      Finset.mem_attach _ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)

/-- Coordinate support of `blockProjSum p n a b` over a prime field `ZMod p`. -/
@[simp]
theorem zmodSupport_blockProjSum {p n a b : ℕ} [Fact p.Prime] :
    (blockProjSum p n a b).zmodSupport =
      (Finset.univ : Finset (Fin n)).filter (fun j ↦ a ≤ j.1 ∧ j.1 < b) := by
  ext k
  rw [mem_zmodSupport_iff, blockProjSum_single]
  split_ifs with hk <;> simp [hk]

end BlockHelpers

/-! ### Linearly Independent Pairwise Sums Failing Probabilistic Independence -/

section Example1

/-- Augmented `k`-form family consisting of `proj 0` together with `proj 0 + proj i`
for `1 ≤ i < k`. -/
def example1Augmented (p k n : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
  fun i ↦ if i.1 = 0 then LinearMap.proj ⟨0, by omega⟩
    else LinearMap.proj ⟨0, by omega⟩ + LinearMap.proj ⟨i.1, by omega⟩

/-- Definitional unfolding of `example1Augmented`. -/
theorem example1Augmented_def (p k n : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    example1Augmented p k n hk hkn =
      fun i ↦ if i.1 = 0 then LinearMap.proj ⟨0, by omega⟩
        else LinearMap.proj ⟨0, by omega⟩ + LinearMap.proj ⟨i.1, by omega⟩ := by rfl

/-- Evaluation of `example1Augmented` at index `i` and vector `x`. -/
@[simp]
theorem example1Augmented_apply (p k n : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (i : Fin k)
    (x : Fin n → ZMod p) :
    example1Augmented p k n hk hkn i x =
      if i.1 = 0 then x ⟨0, by omega⟩ else x ⟨0, by omega⟩ + x ⟨i.1, by omega⟩ := by
  rw [example1Augmented_def]
  dsimp only
  split_ifs <;> simp

/-- Family of `k - 1` pairwise coordinate-sum linear forms `proj 0 + proj (i + 1)`
for `i : Fin (k - 1)`. -/
def example1Forms (p k n : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) :
    Fin (k - 1) → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
  fun i ↦ LinearMap.proj ⟨0, by omega⟩ + LinearMap.proj ⟨i.1 + 1, by omega⟩

/-- Definitional unfolding of `example1Forms`. -/
theorem example1Forms_def (p k n : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) :
    example1Forms p k n hk hkn =
      fun i ↦ LinearMap.proj ⟨0, by omega⟩ + LinearMap.proj ⟨i.1 + 1, by omega⟩ := by rfl

/-- Evaluation of `example1Forms` at index `i` and vector `x`. -/
@[simp]
theorem example1Forms_apply (p k n : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) (i : Fin (k - 1))
    (x : Fin n → ZMod p) :
    example1Forms p k n hk hkn i x = x ⟨0, by omega⟩ + x ⟨i.1 + 1, by omega⟩ := by
  simp [example1Forms_def]

/-- The augmented family `example1Augmented` is `1`-separated for every prime `p`. -/
theorem isSeparated_one_example1Augmented {p k n : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hkn : k ≤ n) :
    IsSeparated 1 (example1Augmented p k n hk hkn) := by
  rw [isSeparated_iff]
  intro a ha
  refine Finset.card_pos.mpr ?_
  by_cases htail : ∃ i : Fin k, i.1 ≠ 0 ∧ a i ≠ 0
  · obtain ⟨i, hi0, hai⟩ := htail
    refine ⟨(⟨i.1, by omega⟩ : Fin n), (mem_zmodSupport_iff _ _).mpr ?_⟩
    rw [LinearMap.sum_apply, Finset.sum_eq_single i]
    · simp [hi0, hai]
    · intro j _ hji
      have hne0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨i.1, by omega⟩ := fun h ↦ hi0 (Fin.mk.inj h).symm
      rw [LinearMap.smul_apply, example1Augmented_apply]
      split_ifs with hj0
      · simp [hne0]
      · have hnej : (⟨j.1, by omega⟩ : Fin n) ≠ ⟨i.1, by omega⟩ :=
          fun h ↦ hji (Fin.ext (Fin.mk.inj h))
        simp [hne0, hnej]
    · intro h
      exact absurd (Finset.mem_univ i) h
  · push Not at htail
    have ha0 : a ⟨0, hk⟩ ≠ 0 := fun h0 ↦ ha (funext fun j ↦
      if hj : j.1 = 0 then (Fin.ext hj : j = ⟨0, hk⟩) ▸ h0 else htail j hj)
    refine ⟨(⟨0, by omega⟩ : Fin n), (mem_zmodSupport_iff _ _).mpr ?_⟩
    rw [LinearMap.sum_apply, Finset.sum_eq_single (⟨0, hk⟩ : Fin k)]
    · simpa using ha0
    · intro j _ hj0
      simp [htail j (fun h ↦ hj0 (Fin.ext h))]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- The pairwise coordinate-sum family `example1Forms` is `1`-separated for every prime `p`. -/
theorem isSeparated_one_example1Forms {p k n : ℕ} [Fact p.Prime] (hk : 2 ≤ k) (hkn : k ≤ n) :
    IsSeparated 1 (example1Forms p k n hk hkn) := by
  let f : Fin (k - 1) → Fin k := fun i ↦ ⟨i.1 + 1, by omega⟩
  have hf : Function.Injective f := fun _ _ h ↦ Fin.ext (by
    have := congrArg Fin.val h; dsimp [f] at this; omega)
  have hcomp : example1Forms p k n hk hkn = example1Augmented p k n (by omega) hkn ∘ f := by
    ext i x
    simp [f]
  rw [hcomp]
  exact (isSeparated_one_example1Augmented (by omega) hkn).comp_injective hf

private lemma cubeDensity_boolCube_pair_sum {p n : ℕ} (hp : 3 ≤ p) {i j : Fin n} (hij : i ≠ j)
    (v : ZMod p) (hv : v = 0 ∨ v = 2) :
    Finset.cubeDensity ({0, 1} : Finset (ZMod p)) (fun x ↦ x i + x j = v) = 1 / 4 := by
  let S : Finset (ZMod p) := {0, 1}
  let c : ZMod p := if v = 0 then 0 else 1
  have hcongr : ∀ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
      x i + x j = v ↔ ∀ t ∈ ({i, j} : Finset (Fin n)), x t = c := fun x hx ↦ by
    have hx' := Fintype.mem_piFinset.mp hx
    rcases hv with rfl | rfl
    · rw [(add_eq_val_iff_boolCube hp (hx' i) (hx' j)).1]; simp [c]
    · rw [(add_eq_val_iff_boolCube hp (hx' i) (hx' j)).2]; simp [c, zmod_two_ne_zero hp]
  rw [Finset.cubeDensity_congr hcongr, Finset.cubeDensity_forall_mem_eq (S := S) ⟨0, by simp [S]⟩
    {i, j} (fun _ ↦ c) (fun _ _ ↦ by dsimp [c]; split_ifs <;> simp [S]),
    card_boolCube_alphabet (by omega), Finset.card_pair hij]
  norm_num

/-- For prime `3 ≤ p` and `3 ≤ k ≤ n`, the events `(proj 0 + proj 1) x = 0` and
`(proj 0 + proj 2) x = 0` on `{0, 1} ^ n` have densities `1 / 4` individually and `1 / 8`
jointly, failing probabilistic independence. -/
theorem example1_cubeDensity_not_indep {p k n : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hk : 3 ≤ k)
    (hkn : k ≤ n) :
    let φ := example1Forms p k n (by omega) hkn
    let S : Finset (ZMod p) := {0, 1}
    Finset.cubeDensity S (fun x ↦ φ ⟨0, by omega⟩ x = 0 ∧ φ ⟨1, by omega⟩ x = 0) = 1 / 8 ∧
    Finset.cubeDensity S (fun x ↦ φ ⟨0, by omega⟩ x = 0) = 1 / 4 ∧
    Finset.cubeDensity S (fun x ↦ φ ⟨1, by omega⟩ x = 0) = 1 / 4 ∧
    Finset.cubeDensity S (fun x ↦ φ ⟨0, by omega⟩ x = 0 ∧ φ ⟨1, by omega⟩ x = 0) ≠
      Finset.cubeDensity S (fun x ↦ φ ⟨0, by omega⟩ x = 0) *
      Finset.cubeDensity S (fun x ↦ φ ⟨1, by omega⟩ x = 0) := by
  intro φ S
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ by have := Fin.mk.inj h; omega
  have h02 : i₀ ≠ i₂ := fun h ↦ by have := Fin.mk.inj h; omega
  have h12 : i₁ ≠ i₂ := fun h ↦ by have := Fin.mk.inj h; omega
  have hd1 : Finset.cubeDensity S (fun x ↦ φ ⟨0, by omega⟩ x = 0) = 1 / 4 := by
    simpa [φ, i₀, i₁] using cubeDensity_boolCube_pair_sum hp h01 0 (.inl rfl)
  have hd2 : Finset.cubeDensity S (fun x ↦ φ ⟨1, by omega⟩ x = 0) = 1 / 4 := by
    simpa [φ, i₀, i₂] using cubeDensity_boolCube_pair_sum hp h02 0 (.inl rfl)
  have hboth : ∀ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
      (φ ⟨0, by omega⟩ x = 0 ∧ φ ⟨1, by omega⟩ x = 0) ↔
        ∀ j ∈ ({i₀, i₁, i₂} : Finset (Fin n)), x j = 0 := fun x hx ↦ by
    have hx' := Fintype.mem_piFinset.mp hx
    change (x i₀ + x i₁ = 0 ∧ x i₀ + x i₂ = 0) ↔ _
    rw [(add_eq_val_iff_boolCube hp (hx' i₀) (hx' i₁)).1,
      (add_eq_val_iff_boolCube hp (hx' i₀) (hx' i₂)).1]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    tauto
  have hdb : Finset.cubeDensity S
      (fun x ↦ φ ⟨0, by omega⟩ x = 0 ∧ φ ⟨1, by omega⟩ x = 0) = 1 / 8 := by
    rw [Finset.cubeDensity_congr hboth, cubeDensity_boolCube_forall_mem_zero (by omega),
      Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
    norm_num
  refine ⟨hdb, hd1, hd2, ?_⟩
  rw [hdb, hd1, hd2]
  norm_num

/-- On `{0, 1} ^ n`, every coordinate-sum form `example1Forms p k n hk hkn i x` lies in
`{x 0, x 0 + 1}`. -/
theorem example1_augmented_mem_pair {p k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {x : Fin n → ZMod p}
    (hx : x ∈ Fintype.piFinset (fun _ : Fin n ↦ ({0, 1} : Finset (ZMod p))))
    (i : Fin (k - 1)) :
    example1Forms p k n hk hkn i x ∈
      ({example1Augmented p k n (by omega) hkn ⟨0, by omega⟩ x,
        example1Augmented p k n (by omega) hkn ⟨0, by omega⟩ x + 1} :
          Finset (ZMod p)) := by
  have hx' := Fintype.mem_piFinset.mp hx ⟨i.1 + 1, by omega⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
  simp only [example1Forms_apply, example1Augmented_apply, ↓reduceIte]
  rcases hx' with h | h <;> [left; right] <;> simp [h]

/-- For prime `3 ≤ p` and `2 ≤ k ≤ n`, adjoining `proj 0` yields joint Boolean-cube density
`cubeDensity {0, 1} (fun x ↦ proj 0 x = 0 ∧ (proj 0 + proj 1) x = 2) = 0 ≠ (1 / 2) * (1 / 4)`. -/
theorem example1_augmented_cubeDensity_not_indep {p k n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    let ψ := example1Augmented p k n (by omega) hkn
    let S : Finset (ZMod p) := {0, 1}
    Finset.cubeDensity S (fun x ↦ ψ ⟨0, by omega⟩ x = 0 ∧ ψ ⟨1, by omega⟩ x = 2) = 0 ∧
    Finset.cubeDensity S (fun x ↦ ψ ⟨0, by omega⟩ x = 0) = 1 / 2 ∧
    Finset.cubeDensity S (fun x ↦ ψ ⟨1, by omega⟩ x = 2) = 1 / 4 ∧
    Finset.cubeDensity S (fun x ↦ ψ ⟨0, by omega⟩ x = 0 ∧ ψ ⟨1, by omega⟩ x = 2) ≠
      Finset.cubeDensity S (fun x ↦ ψ ⟨0, by omega⟩ x = 0) *
      Finset.cubeDensity S (fun x ↦ ψ ⟨1, by omega⟩ x = 2) := by
  intro ψ S
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ by have := Fin.mk.inj h; omega
  have hzero : Finset.cubeDensity S
      (fun x ↦ ψ ⟨0, by omega⟩ x = 0 ∧ ψ ⟨1, by omega⟩ x = 2) = 0 := by
    rw [Finset.cubeDensity_eq_zero_iff]
    intro x hx ⟨hx0, hx2⟩
    have h0' : x i₀ = 0 := by simpa [ψ, i₀] using hx0
    have h2' : x i₀ + x i₁ = 2 := by simpa [ψ, i₀, i₁] using hx2
    rw [h0', zero_add] at h2'
    rcases Finset.mem_insert.mp (Fintype.mem_piFinset.mp hx i₁) with h | h
    · exact zmod_two_ne_zero hp (h2'.symm.trans h)
    · exact zmod_two_ne_one hp (h2'.symm.trans (Finset.mem_singleton.mp h))
  have hd0 : Finset.cubeDensity S (fun x ↦ ψ ⟨0, by omega⟩ x = 0) = 1 / 2 := by
    rw [Finset.cubeDensity_congr (Q := fun x ↦ ∀ j ∈ ({i₀} : Finset (Fin n)), x j = 0)
      (fun x _ ↦ by simp [ψ, i₀]),
      cubeDensity_boolCube_forall_mem_zero (by omega)]
    norm_num
  have hd2 : Finset.cubeDensity S (fun x ↦ ψ ⟨1, by omega⟩ x = 2) = 1 / 4 := by
    simpa [ψ, i₀, i₁] using cubeDensity_boolCube_pair_sum hp h01 2 (.inr rfl)
  refine ⟨hzero, hd0, hd2, ?_⟩
  rw [hzero, hd0, hd2]
  norm_num

end Example1

/-! ### Implied Cube Condition Under `r`-Separation of the Last Form -/

section Example2

/-- First half-block linear form `ψᵢ` summing projections over `[2 * i * q, (2 * i + 1) * q)`
with `q = (p - 1) / 2`. -/
def example2Psi (p r n : ℕ) (i : Fin (r ⌈/⌉ ((p - 1) / 2))) :
    (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
  blockProjSum p n (2 * i.1 * ((p - 1) / 2)) ((2 * i.1 + 1) * ((p - 1) / 2))

/-- Definitional unfolding of `example2Psi`. -/
theorem example2Psi_def (p r n : ℕ) (i : Fin (r ⌈/⌉ ((p - 1) / 2))) :
    example2Psi p r n i =
      blockProjSum p n (2 * i.1 * ((p - 1) / 2)) ((2 * i.1 + 1) * ((p - 1) / 2)) := by rfl

/-- Evaluation of `example2Psi` on `x : Fin n → ZMod p`. -/
@[simp]
theorem example2Psi_apply (p r n : ℕ) (i : Fin (r ⌈/⌉ ((p - 1) / 2))) (x : Fin n → ZMod p) :
    example2Psi p r n i x =
      ∑ j ∈ (Finset.univ : Finset (Fin n)).filter
        (fun j ↦ 2 * i.1 * ((p - 1) / 2) ≤ j.1 ∧ j.1 < (2 * i.1 + 1) * ((p - 1) / 2)), x j := by
  simp [example2Psi_def]

/-- Second half-block linear form `ρᵢ` summing projections over
`[(2 * i + 1) * q, (2 * i + 2) * q)` with `q = (p - 1) / 2`. -/
def example2Rho (p r n : ℕ) (i : Fin (r ⌈/⌉ ((p - 1) / 2))) :
    (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
  blockProjSum p n ((2 * i.1 + 1) * ((p - 1) / 2)) ((2 * i.1 + 2) * ((p - 1) / 2))

/-- Definitional unfolding of `example2Rho`. -/
theorem example2Rho_def (p r n : ℕ) (i : Fin (r ⌈/⌉ ((p - 1) / 2))) :
    example2Rho p r n i =
      blockProjSum p n ((2 * i.1 + 1) * ((p - 1) / 2)) ((2 * i.1 + 2) * ((p - 1) / 2)) := by rfl

/-- Evaluation of `example2Rho` on `x : Fin n → ZMod p`. -/
@[simp]
theorem example2Rho_apply (p r n : ℕ) (i : Fin (r ⌈/⌉ ((p - 1) / 2))) (x : Fin n → ZMod p) :
    example2Rho p r n i x =
      ∑ j ∈ (Finset.univ : Finset (Fin n)).filter
        (fun j ↦ (2 * i.1 + 1) * ((p - 1) / 2) ≤ j.1 ∧ j.1 < (2 * i.1 + 2) * ((p - 1) / 2)),
        x j := by
  simp [example2Rho_def]

/-- Full block linear form `φᵢ = ψᵢ + ρᵢ` over `[2 * i * q, (2 * i + 2) * q)`. -/
def example2Phi (p r n : ℕ) (i : Fin (r ⌈/⌉ ((p - 1) / 2))) :
    (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
  example2Psi p r n i + example2Rho p r n i

/-- Definitional unfolding of `example2Phi`. -/
theorem example2Phi_def (p r n : ℕ) (i : Fin (r ⌈/⌉ ((p - 1) / 2))) :
    example2Phi p r n i = example2Psi p r n i + example2Rho p r n i := by rfl

/-- Evaluation of `example2Phi` on `x : Fin n → ZMod p`. -/
@[simp]
theorem example2Phi_apply (p r n : ℕ) (i : Fin (r ⌈/⌉ ((p - 1) / 2))) (x : Fin n → ZMod p) :
    example2Phi p r n i x = example2Psi p r n i x + example2Rho p r n i x := by
  rw [example2Phi_def, LinearMap.add_apply]

/-- Aggregate linear form `φ_new = ∑ i, ψᵢ` summing the first half-block linear forms. -/
def example2New (p r n : ℕ) : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
  ∑ i : Fin (r ⌈/⌉ ((p - 1) / 2)), example2Psi p r n i

/-- Definitional unfolding of `example2New`. -/
theorem example2New_def (p r n : ℕ) :
    example2New p r n = ∑ i : Fin (r ⌈/⌉ ((p - 1) / 2)), example2Psi p r n i := by rfl

/-- Evaluation of `example2New` on `x : Fin n → ZMod p`. -/
@[simp]
theorem example2New_apply (p r n : ℕ) (x : Fin n → ZMod p) :
    example2New p r n x = ∑ i : Fin (r ⌈/⌉ ((p - 1) / 2)), example2Psi p r n i x := by
  rw [example2New_def, LinearMap.sum_apply]

/-- For prime `3 ≤ p` and `2 * (r ⌈/⌉ ((p - 1) / 2)) * ((p - 1) / 2) ≤ n`, every linear
combination `example2New p r n - ∑ i, a i • example2Phi p r n i` has coordinate support size at
least `r`. -/
theorem example2_zmodSupport_sub_ge {p r n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hn : 2 * (r ⌈/⌉ ((p - 1) / 2)) * ((p - 1) / 2) ≤ n)
    (a : Fin (r ⌈/⌉ ((p - 1) / 2)) → ZMod p) :
    r ≤ (example2New p r n - ∑ i, a i • example2Phi p r n i).zmodSupport.card := by
  let q := (p - 1) / 2
  let k := r ⌈/⌉ q
  have hq : 0 < q := by dsimp [q]; omega
  have hq_eq : (p - 1) / 2 = q := rfl
  let hmul : ∀ u v : ℕ, u ≤ v → u * q ≤ v * q := fun _ _ h ↦ Nat.mul_le_mul_right q h
  let B : Fin k → Finset (Fin n) := fun i ↦
    if a i = 0 then (example2Psi p r n i).zmodSupport else (example2Rho p r n i).zmodSupport
  have hB_card : ∀ i : Fin k, (B i).card = q := fun i ↦ by
    have hhi : (2 * i.1 + 2) * q ≤ n :=
      (hmul _ (2 * k) (by have := i.isLt; dsimp [k]; omega)).trans
        (by simpa [q, k, mul_assoc] using hn)
    have hmid : (2 * i.1 + 1) * q ≤ n := (hmul _ _ (by omega)).trans hhi
    dsimp [B]
    rw [example2Psi_def, example2Rho_def]
    split_ifs <;> simp only [zmodSupport_blockProjSum, hq_eq]
    · rw [card_filter_Ico_fin hmid, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
    · rw [card_filter_Ico_fin hhi, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  have hB_rng : ∀ i : Fin k, ∀ j ∈ B i, 2 * i.1 * q ≤ j.1 ∧ j.1 < (2 * i.1 + 2) * q :=
    fun i j hj ↦ by
      dsimp [B] at hj
      rw [example2Psi_def, example2Rho_def] at hj
      split_ifs at hj <;>
        simp only [zmodSupport_blockProjSum, hq_eq, Finset.mem_filter, Finset.mem_univ,
          true_and] at hj
      · exact ⟨hj.1, lt_of_lt_of_le hj.2 (hmul _ _ (by omega))⟩
      · exact ⟨le_trans (hmul _ _ (by omega)) hj.1, hj.2⟩
  have hB_disj : ∀ i₁ ∈ (Finset.univ : Finset (Fin k)),
      ∀ i₂ ∈ (Finset.univ : Finset (Fin k)), i₁ ≠ i₂ → Disjoint (B i₁) (B i₂) :=
    fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.mpr fun j h₁ h₂ ↦ by
      have r₁ := hB_rng i₁ j h₁
      have r₂ := hB_rng i₂ j h₂
      rcases Nat.lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with h | h
      · have := hmul (2 * i₁.1 + 2) (2 * i₂.1) (by omega); omega
      · have := hmul (2 * i₂.1 + 2) (2 * i₁.1) (by omega); omega
  have hB_sub : ∀ i : Fin k,
      B i ⊆ (example2New p r n - ∑ m, a m • example2Phi p r n m).zmodSupport := fun i j hj ↦ by
    rw [mem_zmodSupport_iff, LinearMap.sub_apply, LinearMap.sum_apply, example2New_apply]
    have hj_rng := hB_rng i j hj
    have hother : ∀ m : Fin k, m ≠ i → example2Psi p r n m (Pi.single j 1) = 0 ∧
        example2Rho p r n m (Pi.single j 1) = 0 := fun m hmi ↦ by
      have hdisj : ¬ (2 * m.1 * q ≤ j.1 ∧ j.1 < (2 * m.1 + 1) * q) ∧
          ¬ ((2 * m.1 + 1) * q ≤ j.1 ∧ j.1 < (2 * m.1 + 2) * q) := by
        rcases Nat.lt_or_gt_of_ne (fun h ↦ hmi (Fin.ext h)) with h | h
        · have := hmul (2 * m.1 + 2) (2 * i.1) (by omega)
          have := hmul (2 * m.1 + 1) (2 * i.1) (by omega)
          exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
        · have := hmul (2 * i.1 + 2) (2 * m.1) (by omega)
          have := hmul (2 * i.1 + 2) (2 * m.1 + 1) (by omega)
          exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
      rw [example2Psi_def, example2Rho_def]
      simp only [blockProjSum_single, hq_eq, hdisj.1, hdisj.2, ↓reduceIte, and_self]
    rw [Finset.sum_eq_single i (fun m _ hmi ↦ (hother m hmi).1)
        (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single i (fun m _ hmi ↦ by
        simp [(hother m hmi).1, (hother m hmi).2])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [LinearMap.smul_apply, example2Phi_apply, smul_eq_mul]
    rw [example2Psi_def, example2Rho_def]
    simp only [blockProjSum_single, hq_eq]
    dsimp [B] at hj
    rw [example2Psi_def, example2Rho_def] at hj
    by_cases hai : a i = 0
    · simp only [hai, ↓reduceIte, zmodSupport_blockProjSum, hq_eq, Finset.mem_filter,
        Finset.mem_univ, true_and] at hj
      have hnot : ¬ ((2 * i.1 + 1) * q ≤ j.1 ∧ j.1 < (2 * i.1 + 2) * q) := by omega
      simp [hai, hj, hnot]
    · simp only [hai, ↓reduceIte, zmodSupport_blockProjSum, hq_eq, Finset.mem_filter,
        Finset.mem_univ, true_and] at hj
      have hnot : ¬ (2 * i.1 * q ≤ j.1 ∧ j.1 < (2 * i.1 + 1) * q) := by omega
      simp [hj, hnot, hai]
  calc r ≤ k * q := by rw [mul_comm]; exact (ceilDiv_le_iff_le_mul hq).1 le_rfl
    _ = ∑ i : Fin k, (B i).card := by simp [hB_card]
    _ = (Finset.univ.biUnion B).card := (Finset.card_biUnion hB_disj).symm
    _ ≤ (example2New p r n - ∑ m, a m • example2Phi p r n m).zmodSupport.card :=
        Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ ↦ hB_sub i)

/-- For `3 ≤ p` and `2 * (r ⌈/⌉ ((p - 1) / 2)) * ((p - 1) / 2) ≤ n`, every `x ∈ {0, 1} ^ n`
satisfying `∀ i, example2Phi p r n i x = 0` also satisfies `example2New p r n x = 0`. -/
theorem example2_implies_new_eq_zero {p r n : ℕ} (hp : 3 ≤ p)
    (hn : 2 * (r ⌈/⌉ ((p - 1) / 2)) * ((p - 1) / 2) ≤ n) {x : Fin n → ZMod p}
    (hx : x ∈ Fintype.piFinset (fun _ : Fin n ↦ ({0, 1} : Finset (ZMod p))))
    (hφ : ∀ i, example2Phi p r n i x = 0) :
    example2New p r n x = 0 := by
  let q := (p - 1) / 2
  let k := r ⌈/⌉ q
  rw [example2New_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  let I : Finset (Fin n) :=
    Finset.univ.filter fun j : Fin n ↦ 2 * i.1 * q ≤ j.1 ∧ j.1 < (2 * i.1 + 2) * q
  have hhi : (2 * i.1 + 2) * q ≤ n :=
    (Nat.mul_le_mul_right q (show 2 * i.1 + 2 ≤ 2 * k by
      have := i.isLt; dsimp [k, q] at *; omega)).trans (by simpa [q, k, mul_assoc] using hn)
  have hI_card : I.card < p := by
    rw [card_filter_Ico_fin hhi, Nat.add_mul, Nat.add_sub_cancel_left]
    dsimp [q]
    omega
  have hle1 : 2 * i.1 * q ≤ (2 * i.1 + 1) * q := Nat.mul_le_mul_right q (by omega)
  have hle2 : (2 * i.1 + 1) * q ≤ (2 * i.1 + 2) * q := Nat.mul_le_mul_right q (by omega)
  have hunion :
      (Finset.univ.filter fun j : Fin n ↦ 2 * i.1 * q ≤ j.1 ∧ j.1 < (2 * i.1 + 1) * q) ∪
      (Finset.univ.filter fun j : Fin n ↦ (2 * i.1 + 1) * q ≤ j.1 ∧ j.1 < (2 * i.1 + 2) * q) =
      I := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, I]
    omega
  have hdisj : Disjoint
      (Finset.univ.filter fun j : Fin n ↦ 2 * i.1 * q ≤ j.1 ∧ j.1 < (2 * i.1 + 1) * q)
      (Finset.univ.filter fun j : Fin n ↦ (2 * i.1 + 1) * q ≤ j.1 ∧ j.1 < (2 * i.1 + 2) * q) :=
    Finset.disjoint_filter.mpr fun j _ h₁ h₂ ↦ by omega
  have hsum_I : ∑ j ∈ I, x j = 0 := by
    have hadd := hφ i
    simp only [example2Phi_apply, example2Psi_apply, example2Rho_apply] at hadd
    change (∑ j ∈ Finset.univ.filter
        (fun j : Fin n ↦ 2 * i.1 * q ≤ j.1 ∧ j.1 < (2 * i.1 + 1) * q), x j) +
      (∑ j ∈ Finset.univ.filter
        (fun j : Fin n ↦ (2 * i.1 + 1) * q ≤ j.1 ∧ j.1 < (2 * i.1 + 2) * q), x j) = 0 at hadd
    rwa [← Finset.sum_union hdisj, hunion] at hadd
  have hall := sum_eq_zero_implies_forall_eq_zero (by omega) hI_card
    (fun j _ ↦ Fintype.mem_piFinset.mp hx j) hsum_I
  rw [example2Psi_apply]
  exact Finset.sum_eq_zero fun j hj ↦ hall j (Finset.mem_filter.mpr
    ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1,
      lt_of_lt_of_le (Finset.mem_filter.mp hj).2.2 hle2⟩)

/-- Adjoining `example2New p r n x = 0` preserves the Boolean-cube density of
`∀ i, example2Phi p r n i x = 0` when `3 ≤ p` and
`2 * (r ⌈/⌉ ((p - 1) / 2)) * ((p - 1) / 2) ≤ n`. -/
theorem example2_cubeDensity_and_eq {p r n : ℕ} (hp : 3 ≤ p)
    (hn : 2 * (r ⌈/⌉ ((p - 1) / 2)) * ((p - 1) / 2) ≤ n) :
    Finset.cubeDensity ({0, 1} : Finset (ZMod p))
        (fun x ↦ (∀ i, example2Phi p r n i x = 0) ∧ example2New p r n x = 0) =
      Finset.cubeDensity ({0, 1} : Finset (ZMod p)) (fun x ↦ ∀ i, example2Phi p r n i x = 0) :=
  Finset.cubeDensity_congr fun _ hx ↦
    ⟨fun h ↦ h.1, fun h ↦ ⟨h, example2_implies_new_eq_zero hp hn hx h⟩⟩

/-- For `3 ≤ p`, `{x ∈ {0, 1} ^ n | ∀ i, example2Phi p r n i x = 0}` has strictly positive cube
density. -/
theorem example2_cubeDensity_pos {p r n : ℕ} (hp : 3 ≤ p) :
    0 < Finset.cubeDensity ({0, 1} : Finset (ZMod p))
      (fun x ↦ ∀ i, example2Phi p r n i x = 0) := by
  classical
  rw [Finset.cubeDensity_def]
  refine div_pos ?_ (pow_pos (by rw [card_boolCube_alphabet (by omega)]; norm_num) n)
  rw [Nat.cast_pos, Finset.card_pos]
  exact ⟨0, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ ↦ by simp, fun _ ↦ by simp⟩⟩

end Example2

end Papers.arxiv_2405_04391
