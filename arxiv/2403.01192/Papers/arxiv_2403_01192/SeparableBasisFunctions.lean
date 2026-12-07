module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maojiang Tian, Minyang Chen, Wei Du, Yang
   Tang, Yaochu Jin, Gary G. Yen, "A Composite Decomposition Method for Large-Scale Global
   Optimization", arXiv:2403.01192 (v2), https://arxiv.org/abs/2403.01192v2. Original paper
   copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01192.SeparabilityDefs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifted-Permuted Coordinate Slices and Separable Basis Functions (`arXiv:2403.01192v2`, Sec. IV.A)

Formalization of the coordinate shift, permutation, and slice operators and the seven separable
CEC'2013 and BNS basis functions underlying the BMS benchmark suite in Section IV.A of Tian, Chen,
Du, Tang, Jin, and Yen, *"A Composite Decomposition Method for Large-Scale Global Optimization"*
(`arXiv:2403.01192v2`):
1. **Shift, permutation, and slice infrastructure**: `shiftedPermVec`, `vecSlice`, `bmsSliceIdx`,
   `bmsSliceSet`, `bmsSliceFinset`, `bmsSepQuartersSet`, covering-slice zero-difference recovery,
   slice pullback separability (`isArgminSeparableOn_comp_slice`, `isCoordSeparableOn_comp_slice`),
   and disjoint-block monotone-composition aggregation (`isArgminSeparableOn_sum_blocks_comp`,
   `isCoordSeparableOn_sum_disjoint_slices`).
2. **Additive, multiplicative, and composite separable basis functions**: `basisSphere`,
   `rastriginTerm`, `basisRastrigin`, `basisElliptic`, `basisProdSq`, `basisProdRastrigin`,
   `basisCone`, `basisAbsSum`, `strictMonoOn_log_one_add`, and `basisLogAbs`, together with
   non-vanishing additive `dgCrossResidual` witnesses on the multiplicative and composite bases.

## Main declarations

- `Papers.arxiv_2403_01192.shiftedPermVec`, `vecSlice`, `bmsSliceIdx`, `bmsSliceSet`,
  `bmsSliceFinset`, `bmsSepQuartersSet`, `isArgminSeparableOn_comp_slice`,
  `isCoordSeparableOn_comp_slice`, `isArgminSeparableOn_sum_blocks_comp`,
  `isCoordSeparableOn_sum_disjoint_slices`.
- `Papers.arxiv_2403_01192.basisSphere`, `rastriginTerm`, `basisRastrigin`, `basisElliptic`,
  `basisProdSq`, `basisProdRastrigin`, `basisCone`, `basisAbsSum`, `basisLogAbs`.
- `Papers.arxiv_2403_01192.dgCrossResidual_basisProdSq_ne_zero`,
  `dgCrossResidual_basisProdRastrigin_ne_zero`, `dgCrossResidual_basisCone_ne_zero`,
  `dgCrossResidual_basisLogAbs_ne_zero`.

## Source correspondence

Anchored to `TAI_template.tex` (`arXiv:2403.01192v2`, Section IV.A,
Table II `\label{tab BMS}`, lines 887–964):
- Shifted-permuted slices `z = x - o` and `z(P_a : P_b)` (lines 943–955): `shiftedPermVec`,
  `vecSlice`, `bmsSliceIdx`, `bmsSliceSet`, `bmsSliceFinset`, `bmsSepQuartersSet`.
- Separable CEC'2013 and BNS basis functions (Table II `\label{tab BMS}`, lines 896–947):
  `basisSphere`, `basisRastrigin`, `basisElliptic`, `basisProdSq`, `basisProdRastrigin`,
  `basisCone`, `basisLogAbs`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2403_01192

open Optimization

/-! ### 1. Shift, Permutation, and Slice Infrastructure -/

section ShiftPermSlice

/-- Permuted shifted coordinate vector `k ↦ x (P k) - o (P k)` for `z = x - o` under `P`. -/
def shiftedPermVec {D : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) : Fin D → ℝ :=
  fun k ↦ x (P k) - o (P k)
theorem shiftedPermVec_def {D : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) :
    shiftedPermVec P o x = fun k ↦ x (P k) - o (P k) := by rfl
@[simp, grind =] theorem shiftedPermVec_apply {D : ℕ} (P : Equiv.Perm (Fin D))
    (o x : Fin D → ℝ) (k : Fin D) : shiftedPermVec P o x k = x (P k) - o (P k) := by rfl
@[simp, grind =] theorem shiftedPermVec_self {D : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ) :
    shiftedPermVec P o o = 0 := by ext k; simp
/-- `shiftedPermVec P o x` vanishes if and only if `x = o`. -/
theorem shiftedPermVec_eq_zero_iff {D : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) :
    shiftedPermVec P o x = 0 ↔ x = o := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ shiftedPermVec_self P o⟩
  simpa only [shiftedPermVec_apply, Equiv.apply_symm_apply, Pi.zero_apply, sub_eq_zero]
    using congrFun h (P.symm i)

/-- Contiguous slice `j ↦ z (offset + j)` of length `len` from `z : Fin D → ℝ`. -/
def vecSlice {D : ℕ} (z : Fin D → ℝ) (offset len : ℕ) (h : offset + len ≤ D) : Fin len → ℝ :=
  fun j ↦ z ⟨offset + j.1, by omega⟩
theorem vecSlice_def {D : ℕ} (z : Fin D → ℝ) (offset len : ℕ) (h : offset + len ≤ D) :
    vecSlice z offset len h = fun j : Fin len ↦ z ⟨offset + j.1, by omega⟩ := by rfl
@[simp, grind =] theorem vecSlice_apply {D : ℕ} (z : Fin D → ℝ) (offset len : ℕ)
    (h : offset + len ≤ D) (j : Fin len) :
    vecSlice z offset len h j = z ⟨offset + j.1, by omega⟩ := by rfl
@[simp, grind =] theorem vecSlice_zero {D : ℕ} (offset len : ℕ) (h : offset + len ≤ D) :
    vecSlice (0 : Fin D → ℝ) offset len h = 0 := by ext j; simp
/-- Ambient coordinate index `P (offset + j)` addressed by slice position `j : Fin len`. -/
def bmsSliceIdx {D : ℕ} (P : Equiv.Perm (Fin D)) (offset len : ℕ) (h : offset + len ≤ D)
    (j : Fin len) : Fin D := P ⟨offset + j.1, by omega⟩
theorem bmsSliceIdx_def {D : ℕ} (P : Equiv.Perm (Fin D)) (offset len : ℕ) (h : offset + len ≤ D) :
    bmsSliceIdx P offset len h = fun j : Fin len ↦ P ⟨offset + j.1, by omega⟩ := by rfl
@[simp, grind =] theorem bmsSliceIdx_apply {D : ℕ} (P : Equiv.Perm (Fin D)) (offset len : ℕ)
    (h : offset + len ≤ D) (j : Fin len) :
    bmsSliceIdx P offset len h j = P ⟨offset + j.1, by omega⟩ := by rfl
/-- Injectivity of `bmsSliceIdx P offset len h`. -/
theorem bmsSliceIdx_injective {D : ℕ} (P : Equiv.Perm (Fin D)) (offset len : ℕ)
    (h : offset + len ≤ D) : Function.Injective (bmsSliceIdx P offset len h) := fun _ _ heq ↦
  Fin.ext (by have := congrArg Fin.val (P.injective heq); dsimp at this; omega)
/-- Ambient coordinate set `Set.range (bmsSliceIdx P offset len h)` of a slice. -/
def bmsSliceSet {D : ℕ} (P : Equiv.Perm (Fin D)) (offset len : ℕ) (h : offset + len ≤ D) :
    Set (Fin D) := Set.range (bmsSliceIdx P offset len h)
theorem bmsSliceSet_def {D : ℕ} (P : Equiv.Perm (Fin D)) (offset len : ℕ) (h : offset + len ≤ D) :
    bmsSliceSet P offset len h = Set.range (bmsSliceIdx P offset len h) := by rfl
/-- `Finset` of ambient coordinates addressed by a slice of length `len` at `offset`. -/
def bmsSliceFinset {D : ℕ} (P : Equiv.Perm (Fin D)) (offset len : ℕ) (h : offset + len ≤ D) :
    Finset (Fin D) :=
  Finset.univ.map ⟨bmsSliceIdx P offset len h, bmsSliceIdx_injective P offset len h⟩
theorem bmsSliceFinset_def {D : ℕ} (P : Equiv.Perm (Fin D)) (offset len : ℕ)
    (h : offset + len ≤ D) : bmsSliceFinset P offset len h =
      Finset.univ.map ⟨bmsSliceIdx P offset len h, bmsSliceIdx_injective P offset len h⟩ := by rfl
/-- Separable coordinate set spanning the three quarters `D/4 .. D` under permutation `P`. -/
def bmsSepQuartersSet {D : ℕ} (P : Equiv.Perm (Fin D)) : Set (Fin D) :=
  bmsSliceSet P (D / 4) (D / 4) (by omega) ∪ bmsSliceSet P (2 * (D / 4)) (D / 4) (by omega) ∪
    bmsSliceSet P (3 * (D / 4)) (D - 3 * (D / 4)) (by omega)
theorem bmsSepQuartersSet_def {D : ℕ} (P : Equiv.Perm (Fin D)) : bmsSepQuartersSet P =
    bmsSliceSet P (D / 4) (D / 4) (by omega) ∪ bmsSliceSet P (2 * (D / 4)) (D / 4) (by omega) ∪
      bmsSliceSet P (3 * (D / 4)) (D - 3 * (D / 4)) (by omega) := by rfl
@[simp, grind =] theorem card_bmsSliceFinset {D : ℕ} (P : Equiv.Perm (Fin D)) (offset len : ℕ)
    (h : offset + len ≤ D) : (bmsSliceFinset P offset len h).card = len := by
  simp [bmsSliceFinset_def]
/-- Membership in `bmsSliceFinset` agrees with membership in `bmsSliceSet`. -/
@[simp, grind =] theorem mem_bmsSliceFinset_iff {D : ℕ} (P : Equiv.Perm (Fin D)) (offset len : ℕ)
    (h : offset + len ≤ D) (i : Fin D) :
    i ∈ bmsSliceFinset P offset len h ↔ i ∈ bmsSliceSet P offset len h := by
  simp [bmsSliceFinset_def, bmsSliceSet_def]
/-- Characterization of `i ∈ bmsSliceSet P offset len h` via `(P.symm i).1`. -/
theorem mem_bmsSliceSet_iff {D : ℕ} (P : Equiv.Perm (Fin D)) (offset len : ℕ)
    (h : offset + len ≤ D) (i : Fin D) :
    i ∈ bmsSliceSet P offset len h ↔ offset ≤ (P.symm i).1 ∧ (P.symm i).1 < offset + len := by
  rw [bmsSliceSet_def]; constructor
  · rintro ⟨j, rfl⟩; simp only [bmsSliceIdx_apply, Equiv.symm_apply_apply]; omega
  · rintro ⟨hlo, hhi⟩; refine ⟨⟨(P.symm i).1 - offset, by omega⟩, ?_⟩
    apply P.symm.injective; simp only [bmsSliceIdx_apply, Equiv.symm_apply_apply]
    exact Fin.ext (by dsimp; omega)
/-- Non-overlapping index intervals produce disjoint `bmsSliceSet`s. -/
theorem disjoint_bmsSliceSet {D : ℕ} (P : Equiv.Perm (Fin D)) {off₁ len₁ off₂ len₂ : ℕ}
    (h₁ : off₁ + len₁ ≤ D) (h₂ : off₂ + len₂ ≤ D) (hsep : off₁ + len₁ ≤ off₂ ∨ off₂ + len₂ ≤ off₁) :
    Disjoint (bmsSliceSet P off₁ len₁ h₁) (bmsSliceSet P off₂ len₂ h₂) := by
  rw [Set.disjoint_left]; intro i hi₁ hi₂; rw [mem_bmsSliceSet_iff] at hi₁ hi₂; omega
/-- Non-overlapping index intervals produce disjoint `bmsSliceFinset`s. -/
theorem disjoint_bmsSliceFinset {D : ℕ} (P : Equiv.Perm (Fin D)) {off₁ len₁ off₂ len₂ : ℕ}
    (h₁ : off₁ + len₁ ≤ D) (h₂ : off₂ + len₂ ≤ D) (hsep : off₁ + len₁ ≤ off₂ ∨ off₂ + len₂ ≤ off₁) :
    Disjoint (bmsSliceFinset P off₁ len₁ h₁) (bmsSliceFinset P off₂ len₂ h₂) := by
  rw [Finset.disjoint_left]; intro i hi₁ hi₂; rw [mem_bmsSliceFinset_iff] at hi₁ hi₂
  exact Set.disjoint_left.mp (disjoint_bmsSliceSet P h₁ h₂ hsep) hi₁ hi₂
/-- `vecSlice (shiftedPermVec P o ·) offset len h` depends only on `bmsSliceSet P offset len h`. -/
theorem dependsOnlyOn_vecSlice_shiftedPerm {D : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ)
    (offset len : ℕ) (h : offset + len ≤ D) :
    DependsOnlyOn (bmsSliceSet P offset len h)
      (fun x ↦ vecSlice (shiftedPermVec P o x) offset len h) := by
  rw [dependsOnlyOn_iff]; intro x y hxy; ext j; simp only [vecSlice_apply, shiftedPermVec_apply]
  simpa [bmsSliceIdx_apply] using hxy (bmsSliceIdx P offset len h j)
    (by rw [bmsSliceSet_def]; exact ⟨j, rfl⟩)
/-- If covering slices of `shiftedPermVec P o x` all vanish, then `x = o`. -/
theorem vecSlice_shiftedPermVec_eq_zero_of_all {D : ℕ} {P : Equiv.Perm (Fin D)} {o x : Fin D → ℝ}
    {s : Finset ℕ} {off len : ℕ → ℕ} {h : ∀ k ∈ s, off k + len k ≤ D}
    (hcover : ∀ t : Fin D, ∃ k ∈ s, off k ≤ t.1 ∧ t.1 < off k + len k)
    (hz : ∀ (k : ℕ) (hk : k ∈ s), vecSlice (shiftedPermVec P o x) (off k) (len k) (h k hk) = 0) :
    x = o := by
  rw [← shiftedPermVec_eq_zero_iff P o x]; ext t; obtain ⟨k, hk, hlo, hhi⟩ := hcover t
  have hj := congrFun (hz k hk) ⟨t.1 - off k, by omega⟩
  simp only [vecSlice_apply, Pi.zero_apply] at hj
  convert hj using 2; exact Fin.ext (by dsimp; omega)
/-- If both halves `0 .. D / 2` and `D / 2 .. D` of `shiftedPermVec P o x` vanish, then `x = o`. -/
theorem vecSlice_shiftedPermVec_eq_zero_two {D : ℕ} {P : Equiv.Perm (Fin D)} {o x : Fin D → ℝ}
    (ha : vecSlice (shiftedPermVec P o x) 0 (D / 2) (by omega) = 0)
    (hb : vecSlice (shiftedPermVec P o x) (D / 2) (D - D / 2) (by omega) = 0) : x = o :=
  vecSlice_shiftedPermVec_eq_zero_of_all (s := {0, 1}) (off := fun k ↦ if k = 0 then 0 else D / 2)
    (len := fun k ↦ if k = 0 then D / 2 else D - D / 2) (h := fun k _ ↦ by split_ifs <;> omega)
    (fun t ↦ by
      by_cases ht : t.1 < D / 2
      · exact ⟨0, by simp, by simp [ht]⟩
      · exact ⟨1, by simp, by simp; omega⟩)
    fun k hk ↦ by fin_cases hk <;> [simpa using ha; simpa using hb]
/-- If three contiguous covering slices of `shiftedPermVec P o x` vanish, then `x = o`. -/
theorem vecSlice_shiftedPermVec_eq_zero_three {D o₁ l₁ o₂ l₂ o₃ l₃ : ℕ}
    (h1 : o₁ + l₁ ≤ D) (h2 : o₂ + l₂ ≤ D) (h3 : o₃ + l₃ ≤ D)
    (ho1 : o₁ = 0) (ho2 : o₂ = l₁) (ho3 : o₃ = o₂ + l₂) (hl3 : o₃ + l₃ = D)
    {P : Equiv.Perm (Fin D)} {o x : Fin D → ℝ}
    (ha : vecSlice (shiftedPermVec P o x) o₁ l₁ h1 = 0)
    (hb : vecSlice (shiftedPermVec P o x) o₂ l₂ h2 = 0)
    (hc : vecSlice (shiftedPermVec P o x) o₃ l₃ h3 = 0) : x = o :=
  vecSlice_shiftedPermVec_eq_zero_of_all (s := {0, 1, 2})
    (off := fun k ↦ if k = 0 then o₁ else if k = 1 then o₂ else o₃)
    (len := fun k ↦ if k = 0 then l₁ else if k = 1 then l₂ else l₃)
    (h := fun k _ ↦ by split_ifs <;> assumption)
    (fun t ↦ by
      by_cases ht1 : t.1 < o₂
      · exact ⟨0, by simp, by simp; omega⟩
      · by_cases ht2 : t.1 < o₃
        · exact ⟨1, by simp, by simp; omega⟩
        · exact ⟨2, by simp, by simp; omega⟩)
    fun k hk ↦ by fin_cases hk <;> [simpa using ha; simpa using hb; simpa using hc]

/-- Pulling back argmin separability of `F : (Fin len → ℝ) → ℝ` along a shifted-permuted slice. -/
theorem isArgminSeparableOn_comp_slice {D len : ℕ} {κ : Type*} (P : Equiv.Perm (Fin D))
    (o : Fin D → ℝ) (offset : ℕ) (hlen : offset + len ≤ D)
    {Ω : Fin D → Set ℝ} {c : Fin D → ℝ} (hc : c ∈ Set.pi Set.univ Ω)
    {G : κ → Set (Fin len)} {F : (Fin len → ℝ) → ℝ}
    (hF : ∀ (Ωs : Fin len → Set ℝ) (c' : Fin len → ℝ), c' ∈ Set.pi Set.univ Ωs →
      IsArgminSeparableOn (Set.pi Set.univ Ωs) G c' F) :
    IsArgminSeparableOn (Set.pi Set.univ Ω) (fun k ↦ bmsSliceIdx P offset len hlen '' G k) c
      (fun x ↦ F (vecSlice (shiftedPermVec P o x) offset len hlen)) := by
  classical
  let idx := bmsSliceIdx P offset len hlen
  have hidx := bmsSliceIdx_injective P offset len hlen
  let Ωs : Fin len → Set ℝ := fun j ↦ Ω (idx j)
  let πs : (Fin D → ℝ) → (Fin len → ℝ) := fun x j ↦ x (idx j)
  have hπs_mem : ∀ x ∈ Set.pi Set.univ Ω, πs x ∈ Set.pi Set.univ Ωs :=
    fun x hx j _ ↦ hx (idx j) (Set.mem_univ _)
  have hF_shift : ∀ c' ∈ Set.pi Set.univ Ωs, IsArgminSeparableOn (Set.pi Set.univ Ωs) G c'
      (fun u : Fin len → ℝ ↦ F (fun j ↦ u j - o (idx j))) := by
    intro c' hc'; rw [isArgminSeparableOn_iff]; intro x hx
    let sh : (Fin len → ℝ) → (Fin len → ℝ) := fun u j ↦ u j - o (idx j)
    let Ωsh : Fin len → Set ℝ := fun j ↦ (fun t ↦ t - o (idx j)) '' Ωs j
    have hmem_sh : ∀ u ∈ Set.pi Set.univ Ωs, sh u ∈ Set.pi Set.univ Ωsh :=
      fun u hu j _ ↦ ⟨u j, hu j (Set.mem_univ j), rfl⟩
    have hsurj_sh : ∀ w ∈ Set.pi Set.univ Ωsh, ∃ u ∈ Set.pi Set.univ Ωs, sh u = w := by
      intro w hw; refine ⟨fun j ↦ w j + o (idx j), fun j _ ↦ ?_, funext fun j ↦ by simp [sh]⟩
      rcases hw j (Set.mem_univ j) with ⟨t, ht, htw⟩
      dsimp only at htw ⊢; rw [← htw]; simpa using ht
    have hsh_splice : ∀ S u v, sh (coordSplice S u v) = coordSplice S (sh u) (sh v) :=
      fun S u v ↦ funext fun j ↦ by by_cases hj : j ∈ S <;> simp [sh, hj]
    have hsep := (isArgminSeparableOn_iff.mp (hF Ωsh (sh c') (hmem_sh c' hc'))) (hmem_sh x hx)
    constructor
    · intro hmin k y hy
      have h1 : IsMinOn F (Set.pi Set.univ Ωsh) (sh x) := fun w hw ↦ by
        obtain ⟨u, hu, rfl⟩ := hsurj_sh w hw; exact hmin hu
      have h2 : F (coordSplice (G k) (sh c') (sh x)) ≤ F (coordSplice (G k) (sh c') (sh y)) :=
        ((hsep.mp h1) k) (hmem_sh y hy)
      change F (sh (coordSplice (G k) c' x)) ≤ F (sh (coordSplice (G k) c' y))
      rwa [hsh_splice, hsh_splice]
    · intro hslices y hy
      have h1 : ∀ k, IsMinOn (fun v ↦ F (coordSplice (G k) (sh c') v))
          (Set.pi Set.univ Ωsh) (sh x) := fun k w hw ↦ by
        obtain ⟨u, hu, rfl⟩ := hsurj_sh w hw
        have hk : F (sh (coordSplice (G k) c' x)) ≤ F (sh (coordSplice (G k) c' u)) := hslices k hu
        change F (coordSplice (G k) (sh c') (sh x)) ≤ F (coordSplice (G k) (sh c') (sh u))
        rwa [← hsh_splice, ← hsh_splice]
      exact (hsep.mpr h1) (hmem_sh y hy)
  have hpull : ∀ w ∈ Set.pi Set.univ Ωs, ∃ y ∈ Set.pi Set.univ Ω, πs y = w := by
    intro w hw
    let y : Fin D → ℝ := fun i ↦ if hi : ∃ j, idx j = i then w hi.choose else c i
    refine ⟨y, fun i _ ↦ ?_, funext fun j ↦ ?_⟩
    · dsimp only [y]; split_ifs with hi
      · have hmem : w hi.choose ∈ Ω (idx hi.choose) := hw hi.choose (Set.mem_univ _)
        rwa [hi.choose_spec] at hmem
      · exact hc i (Set.mem_univ _)
    · dsimp only [πs, y]; split_ifs with hex
      · exact congrArg w (hidx hex.choose_spec)
      · exact False.elim (hex ⟨j, rfl⟩)
  have hπs_splice : ∀ S u v, πs (coordSplice (idx '' S) u v) = coordSplice S (πs u) (πs v) := by
    intro S u v; ext j; by_cases hj : j ∈ S
    · simp [πs, coordSplice_of_mem _ _ (Set.mem_image_of_mem idx hj), coordSplice_of_mem _ _ hj]
    · have hni : idx j ∉ idx '' S := fun ⟨j', hj', heq⟩ ↦ hj (hidx heq ▸ hj')
      simp [πs, coordSplice_of_notMem _ _ hni, coordSplice_of_notMem _ _ hj]
  rw [isArgminSeparableOn_iff]; intro x hx
  have hsep := (isArgminSeparableOn_iff.mp (hF_shift (πs c) (hπs_mem c hc))) (hπs_mem x hx)
  have hSliceEq : ∀ z, vecSlice (shiftedPermVec P o z) offset len hlen =
      fun j ↦ πs z j - o (idx j) := fun _ ↦ rfl
  constructor
  · intro hmin k; rw [isMinOn_iff] at hmin ⊢; intro y hy
    have h1 : IsMinOn (fun u : Fin len → ℝ ↦ F (fun j ↦ u j - o (idx j)))
        (Set.pi Set.univ Ωs) (πs x) := by
      rw [isMinOn_iff]; intro w hw; obtain ⟨y', hy', rfl⟩ := hpull w hw
      simpa only [hSliceEq] using hmin y' hy'
    simpa only [hSliceEq, ← hπs_splice] using isMinOn_iff.mp ((hsep.mp h1) k) (πs y) (hπs_mem y hy)
  · intro hslices; rw [isMinOn_iff]; intro y hy
    have h1 : ∀ k, IsMinOn (fun v ↦ F (fun j ↦ coordSplice (G k) (πs c) v j - o (idx j)))
        (Set.pi Set.univ Ωs) (πs x) := fun k ↦ by
      rw [isMinOn_iff]; intro w hw; obtain ⟨y', hy', rfl⟩ := hpull w hw
      simpa only [hSliceEq, ← hπs_splice] using isMinOn_iff.mp (hslices k) y' hy'
    simpa only [hSliceEq] using isMinOn_iff.mp (hsep.mpr h1) (πs y) (hπs_mem y hy)

/-- Pulling back single-coordinate separability of `F : (Fin len → ℝ) → ℝ` along a slice. -/
theorem isCoordSeparableOn_comp_slice {D len : ℕ} (P : Equiv.Perm (Fin D))
    (o : Fin D → ℝ) (offset : ℕ) (hlen : offset + len ≤ D)
    {Ω : Fin D → Set ℝ} {c : Fin D → ℝ} (hc : c ∈ Set.pi Set.univ Ω) {F : (Fin len → ℝ) → ℝ}
    (hF : ∀ (Ωs : Fin len → Set ℝ) (c' : Fin len → ℝ), c' ∈ Set.pi Set.univ Ωs →
      IsCoordSeparableOn (Set.pi Set.univ Ωs) c' F) :
    IsArgminSeparableOn (Set.pi Set.univ Ω)
      (fun j : bmsSliceSet P offset len hlen ↦ ({j.1} : Set (Fin D))) c
      (fun x ↦ F (vecSlice (shiftedPermVec P o x) offset len hlen)) := by
  have h1 := isArgminSeparableOn_comp_slice P o offset hlen hc
    (G := fun j : Fin len ↦ ({j} : Set (Fin len))) (F := F)
    fun Ωs c' hc' ↦ isCoordSeparableOn_iff_isArgminSeparableOn.mp (hF Ωs c' hc')
  rw [isArgminSeparableOn_iff]; intro x hx
  have h1x := (isArgminSeparableOn_iff.mp h1) hx; constructor
  · intro hmin ⟨i, hi⟩; rw [bmsSliceSet_def] at hi; rcases hi with ⟨j, rfl⟩
    simpa only [Set.image_singleton] using (h1x.mp hmin) j
  · intro hslices; refine h1x.mpr fun j ↦ ?_
    have hjmem : bmsSliceIdx P offset len hlen j ∈ bmsSliceSet P offset len hlen := by
      rw [bmsSliceSet_def]; exact ⟨j, rfl⟩
    simpa only [Set.image_singleton] using hslices ⟨bmsSliceIdx P offset len hlen j, hjmem⟩

/-- Combining argmin-separable block objectives across pairwise-disjoint outer coordinate subsets
`S : ι → Set (Fin D)` via strictly monotone outer transformations `H : ι → ℝ → ℝ` preserves
argmin separability across all sub-blocks `(b, r)`. -/
theorem isArgminSeparableOn_sum_blocks_comp {D : ℕ} {ι : Type*}
    {s : Finset ι} {S : ι → Set (Fin D)} {κ : ι → Type*}
    {G : ∀ b, κ b → Set (Fin D)} {g : ι → (Fin D → ℝ) → ℝ} {H : ι → ℝ → ℝ}
    {Ω : Fin D → Set ℝ} {c : Fin D → ℝ} (hc : c ∈ Set.pi Set.univ Ω)
    (hdisj : (s : Set ι).PairwiseDisjoint S) (hdep : ∀ b ∈ s, DependsOnlyOn (S b) (g b))
    (hsub : ∀ b ∈ s, ∀ r : κ b, G b r ⊆ S b)
    (hH : ∀ b ∈ s, StrictMonoOn (H b) (g b '' Set.pi Set.univ Ω))
    (hg : ∀ b ∈ s, IsArgminSeparableOn (Set.pi Set.univ Ω) (G b) c (g b)) :
    IsArgminSeparableOn (Set.pi Set.univ Ω)
      (fun p : (b : s) × κ b.1 ↦ G p.1.1 p.2) c (fun x ↦ ∑ b ∈ s, H b (g b x)) := by
  classical
  let f : (Fin D → ℝ) → ℝ := fun x ↦ ∑ b ∈ s, H b (g b x)
  have hadd : IsAdditivelySeparableOn (Set.pi Set.univ Ω) s S f :=
    IsAdditivelySeparableOn.of_sum (Set.pi Set.univ Ω) hdisj (g := fun b ↦ H b ∘ g b)
      fun b hb ↦ (hdep b hb).comp (H b)
  have hcomp_sep : ∀ b ∈ s, IsArgminSeparableOn (Set.pi Set.univ Ω) (G b) c (H b ∘ g b) :=
    fun b hb ↦ (isArgminSeparableOn_pi_comp_iff_of_strictMonoOn hc (hH b hb)).mpr (hg b hb)
  have hslice_eq : ∀ b ∈ s, ∀ r : κ b, ∀ x y,
      f (coordSplice (G b r) c y) - f (coordSplice (G b r) c x) =
        H b (g b (coordSplice (G b r) c y)) - H b (g b (coordSplice (G b r) c x)) := by
    intro b hb r x y; dsimp only [f]; rw [← Finset.sum_sub_distrib]
    have hterm : ∀ j ∈ s, H j (g j (coordSplice (G b r) c y)) -
        H j (g j (coordSplice (G b r) c x)) =
        if j = b then H b (g b (coordSplice (G b r) c y)) -
          H b (g b (coordSplice (G b r) c x)) else 0 := by
      intro j hj; split_ifs with hjb
      · subst hjb; rfl
      · have hdj : Disjoint (S j) (G b r) := (hdisj hj hb hjb).mono_right (hsub b hb r)
        have h1 := ((hdep j hj).comp (H j)).coordSplice_of_disjoint hdj c y
        have h2 := ((hdep j hj).comp (H j)).coordSplice_of_disjoint hdj c x
        dsimp only [Function.comp_apply] at h1 h2; rw [h1, h2, sub_self]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s b]; simp [hb]
  have hblock_iff : ∀ b ∈ s, ∀ x ∈ Set.pi Set.univ Ω,
      IsMinOn (fun y ↦ f (coordSplice (S b) c y)) (Set.pi Set.univ Ω) x ↔
        ∀ r : κ b, IsMinOn (fun y ↦ f (coordSplice (G b r) c y)) (Set.pi Set.univ Ω) x := by
    intro b hb x hx
    have h1 : IsMinOn (fun y ↦ f (coordSplice (S b) c y)) (Set.pi Set.univ Ω) x ↔
        IsMinOn (H b ∘ g b) (Set.pi Set.univ Ω) x := by
      simp only [isMinOn_iff, Function.comp_apply]; refine forall₂_congr fun y hy ↦ ?_
      have hdiff := coordSplice_sub_eq_of_sum_dependsOnlyOn hdisj (g := fun j ↦ H j ∘ g j)
        (fun j hj ↦ (hdep j hj).comp (H j)) (fun _ _ ↦ rfl) hc hx hb
      have hdiffy := coordSplice_sub_eq_of_sum_dependsOnlyOn hdisj (g := fun j ↦ H j ∘ g j)
        (fun j hj ↦ (hdep j hj).comp (H j)) (fun _ _ ↦ rfl) hc hy hb
      dsimp only [f, Function.comp_apply] at hdiff hdiffy ⊢; constructor <;> intro <;> linarith
    have h2 : (∀ r : κ b, IsMinOn (fun y ↦ f (coordSplice (G b r) c y)) (Set.pi Set.univ Ω) x) ↔
        ∀ r : κ b, IsMinOn (fun y ↦ (H b ∘ g b) (coordSplice (G b r) c y))
          (Set.pi Set.univ Ω) x := by
      refine forall_congr' fun r ↦ ?_; simp only [isMinOn_iff, Function.comp_apply]
      refine forall₂_congr fun y _ ↦ ?_
      have heq := hslice_eq b hb r x y; constructor <;> intro <;> linarith
    rw [h1, h2]; exact (isArgminSeparableOn_iff.mp (hcomp_sep b hb)) hx
  rw [isArgminSeparableOn_iff]; intro x hx
  rw [(isArgminSeparableOn_iff.mp (hadd.isArgminSeparableOn hc)) hx]; constructor
  · intro h p; exact (hblock_iff p.1.1 p.1.2 x hx).mp (h p.1) p.2
  · intro h b; exact (hblock_iff b.1 b.2 x hx).mpr fun r ↦ h ⟨b, r⟩

/-- Specialization of `isArgminSeparableOn_sum_blocks_comp` when each `H b = id` and every
block `b ∈ s` is coordinate-separable within `S b`, yielding `IsCoordSeparableOn`. -/
theorem isCoordSeparableOn_sum_disjoint_slices {D : ℕ} {ι : Type*}
    {s : Finset ι} {S : ι → Set (Fin D)} {g : ι → (Fin D → ℝ) → ℝ}
    {Ω : Fin D → Set ℝ} {c : Fin D → ℝ} (hc : c ∈ Set.pi Set.univ Ω)
    (hdisj : (s : Set ι).PairwiseDisjoint S) (hdep : ∀ b ∈ s, DependsOnlyOn (S b) (g b))
    (hsep : ∀ b ∈ s,
      IsArgminSeparableOn (Set.pi Set.univ Ω) (fun j : S b ↦ ({j.1} : Set (Fin D))) c (g b)) :
    IsCoordSeparableOn (Set.pi Set.univ Ω) c (fun x ↦ ∑ b ∈ s, g b x) := by
  classical
  have hblocks := isArgminSeparableOn_sum_blocks_comp (s := s) (S := S)
    (κ := fun b ↦ S b) (G := fun _ j ↦ {j.1}) (g := g) (H := fun _ ↦ id)
    hc hdisj hdep (fun b _ j _ hj ↦ hj ▸ j.2) (fun _ _ _ _ _ _ h ↦ h) hsep
  rw [isCoordSeparableOn_iff]; intro x hx; constructor
  · intro hmin i
    by_cases hi : ∃ b ∈ s, i ∈ S b
    · rcases hi with ⟨b, hb, hib⟩
      exact ((isArgminSeparableOn_iff.mp hblocks) hx).mp hmin ⟨⟨b, hb⟩, ⟨i, hib⟩⟩
    · rw [isMinOn_iff]; intro y _
      have hconst : ∑ b ∈ s, g b (coordSplice {i} c y) = ∑ b ∈ s, g b (coordSplice {i} c x) := by
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hdis : Disjoint (S b) {i} :=
          Set.disjoint_singleton_right.mpr fun hmem ↦ hi ⟨b, hb, hmem⟩
        rw [(hdep b hb).coordSplice_of_disjoint hdis, (hdep b hb).coordSplice_of_disjoint hdis]
      rw [hconst]
  · intro hcoord; exact ((isArgminSeparableOn_iff.mp hblocks) hx).mpr fun ⟨⟨_, _⟩, j⟩ ↦ hcoord j.1

end ShiftPermSlice

/-! ### 2. Separable CEC'2013 and BNS Basis Functions -/

section SeparableBasisFunctions

private lemma dependsOnlyOn_coord {d : ℕ} {β : Type*} (i : Fin d) (φ : ℝ → β) :
    DependsOnlyOn ({i} : Set (Fin d)) (fun z : Fin d → ℝ ↦ φ (z i)) :=
  dependsOnlyOn_iff.mpr fun _ _ hxy ↦ congrArg φ (hxy i (Set.mem_singleton i))

private lemma sum_univ_erase_pair_eq_zero {d : ℕ} {p q : Fin d} (hpq : p ≠ q)
    (t : Fin d → ℝ) (ht : ∀ i, i ≠ p → i ≠ q → t i = 0) :
    ∑ i : Fin d, t i = t p + t q := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩),
    Finset.sum_eq_zero (fun i hi ↦ ht i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      (Finset.mem_erase.mp hi).1), add_zero]

private lemma prod_univ_erase_pair_eq_one {d : ℕ} {p q : Fin d} (hpq : p ≠ q)
    (t : Fin d → ℝ) (ht : ∀ i, i ≠ p → i ≠ q → t i = 1) :
    ∏ i : Fin d, t i = t p * t q := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩),
    Finset.prod_eq_one (fun i hi ↦ ht i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      (Finset.mem_erase.mp hi).1), mul_one]

private lemma coordShift_pair_replace {d : ℕ} {p q : Fin d} (hpq : p ≠ q) (δ b : ℝ) :
    coordShift (coordReplace (coordReplace (0 : Fin d → ℝ) p 0) q b) p δ =
      coordReplace (coordReplace (0 : Fin d → ℝ) p δ) q b := by
  ext i; by_cases hip : i = p
  · subst hip; rw [coordShift_same, coordReplace_ne _ _ hpq, coordReplace_same, zero_add,
      coordReplace_ne _ _ hpq, coordReplace_same]
  · rw [coordShift_ne _ _ hip]; by_cases hiq : i = q
    · subst hiq; simp [coordReplace_same]
    · simp [coordReplace_ne, hip, hiq]

private lemma coordReplace_pair_apply_p {d : ℕ} {p q : Fin d} (hpq : p ≠ q) (a b : ℝ) :
    coordReplace (coordReplace (0 : Fin d → ℝ) p a) q b p = a := by
  rw [coordReplace_ne _ _ hpq, coordReplace_same]

private lemma coordReplace_pair_apply_ne {d : ℕ} {p q i : Fin d} (hip : i ≠ p) (hiq : i ≠ q)
    (a b : ℝ) : coordReplace (coordReplace (0 : Fin d → ℝ) p a) q b i = 0 := by
  rw [coordReplace_ne _ _ hiq, coordReplace_ne _ _ hip]; rfl

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := hf a (Finset.mem_insert_self a s)
    have hs1 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma prod_eq_one_iff_of_one_le_real {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : (∏ i ∈ s, f i) = 1 ↔ ∀ i ∈ s, f i = 1 := by
  classical
  refine ⟨?_, fun h ↦ Finset.prod_eq_one h⟩
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := hf a (Finset.mem_insert_self a s)
    have hsub : ∀ i ∈ s, 1 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hs1 := one_le_prod_real s hsub
    intro hprod x hx; rcases Finset.mem_insert.mp hx with rfl | hxs
    · nlinarith
    · exact ih hsub (by nlinarith) x hxs

/-- Sphere basis function `F_sphe(z) = ∑ i, (z i)^2`. -/
def basisSphere {d : ℕ} (z : Fin d → ℝ) : ℝ := ∑ i : Fin d, (z i) ^ 2
theorem basisSphere_def {d : ℕ} (z : Fin d → ℝ) : basisSphere z = ∑ i : Fin d, (z i) ^ 2 := by rfl
/-- `basisSphere` is nonnegative on `Fin d → ℝ`. -/
theorem basisSphere_nonneg {d : ℕ} (z : Fin d → ℝ) : 0 ≤ basisSphere z :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
@[simp, grind =] theorem basisSphere_zero {d : ℕ} : basisSphere (0 : Fin d → ℝ) = 0 := by
  simp [basisSphere_def]
/-- `basisSphere z = 0` if and only if `z = 0`. -/
theorem basisSphere_eq_zero_iff {d : ℕ} (z : Fin d → ℝ) : basisSphere z = 0 ↔ z = 0 := by
  rw [basisSphere_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]; simp [funext_iff]
/-- `basisSphere` is additively separable across singleton coordinates on any set `Ω`. -/
theorem isAdditivelySeparableOn_basisSphere {d : ℕ} (Ω : Set (Fin d → ℝ)) :
    IsAdditivelySeparableOn Ω Finset.univ (fun i : Fin d ↦ ({i} : Set (Fin d))) basisSphere :=
  IsAdditivelySeparableOn.of_sum Ω (fun _ _ _ _ hij ↦ Set.disjoint_singleton.mpr hij)
    fun i _ ↦ dependsOnlyOn_coord i (· ^ 2)
/-- `basisSphere` is single-coordinate separable on every Cartesian box. -/
theorem isCoordSeparableOn_basisSphere {d : ℕ} {Ω : Fin d → Set ℝ} {c : Fin d → ℝ}
    (hc : c ∈ Set.pi Set.univ Ω) : IsCoordSeparableOn (Set.pi Set.univ Ω) c basisSphere :=
  (isAdditivelySeparableOn_basisSphere (Set.pi Set.univ Ω)).isCoordSeparableOn hc

/-- Single-coordinate Rastrigin term `t^2 - 10 * cos (2π * t) + 10`. -/
noncomputable def rastriginTerm (t : ℝ) : ℝ := t ^ 2 - 10 * Real.cos (2 * Real.pi * t) + 10
theorem rastriginTerm_def (t : ℝ) :
    rastriginTerm t = t ^ 2 - 10 * Real.cos (2 * Real.pi * t) + 10 := by rfl
/-- `rastriginTerm t` is nonnegative for all `t : ℝ`. -/
theorem rastriginTerm_nonneg (t : ℝ) : 0 ≤ rastriginTerm t := by
  have hcos := Real.cos_le_one (2 * Real.pi * t); have hsq := sq_nonneg t
  rw [rastriginTerm_def]; linarith
@[simp, grind =] theorem rastriginTerm_zero : rastriginTerm 0 = 0 := by simp [rastriginTerm_def]
/-- `rastriginTerm t = 0` if and only if `t = 0`. -/
theorem rastriginTerm_eq_zero_iff (t : ℝ) : rastriginTerm t = 0 ↔ t = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact rastriginTerm_zero⟩
  have hcos := Real.cos_le_one (2 * Real.pi * t); have hsq0 := sq_nonneg t
  exact sq_eq_zero_iff.mp (by rw [rastriginTerm_def] at h; linarith)

/-- Rastrigin basis function `F_rast(z) = ∑ i, ((z i)^2 - 10 * cos (2π * z i) + 10)`. -/
noncomputable def basisRastrigin {d : ℕ} (z : Fin d → ℝ) : ℝ := ∑ i : Fin d, rastriginTerm (z i)
theorem basisRastrigin_def {d : ℕ} (z : Fin d → ℝ) :
    basisRastrigin z = ∑ i : Fin d, rastriginTerm (z i) := by rfl
/-- `basisRastrigin` is nonnegative on `Fin d → ℝ`. -/
theorem basisRastrigin_nonneg {d : ℕ} (z : Fin d → ℝ) : 0 ≤ basisRastrigin z :=
  Finset.sum_nonneg fun i _ ↦ rastriginTerm_nonneg (z i)
@[simp, grind =] theorem basisRastrigin_zero {d : ℕ} : basisRastrigin (0 : Fin d → ℝ) = 0 := by
  simp [basisRastrigin_def]
/-- `basisRastrigin z = 0` if and only if `z = 0`. -/
theorem basisRastrigin_eq_zero_iff {d : ℕ} (z : Fin d → ℝ) : basisRastrigin z = 0 ↔ z = 0 := by
  rw [basisRastrigin_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ rastriginTerm_nonneg (z i)]
  simp [rastriginTerm_eq_zero_iff, funext_iff]
/-- `basisRastrigin` is additively separable across singleton coordinates on any set `Ω`. -/
theorem isAdditivelySeparableOn_basisRastrigin {d : ℕ} (Ω : Set (Fin d → ℝ)) :
    IsAdditivelySeparableOn Ω Finset.univ (fun i : Fin d ↦ ({i} : Set (Fin d))) basisRastrigin :=
  IsAdditivelySeparableOn.of_sum Ω (fun _ _ _ _ hij ↦ Set.disjoint_singleton.mpr hij)
    fun i _ ↦ dependsOnlyOn_coord i rastriginTerm
/-- `basisRastrigin` is single-coordinate separable on every Cartesian box. -/
theorem isCoordSeparableOn_basisRastrigin {d : ℕ} {Ω : Fin d → Set ℝ} {c : Fin d → ℝ}
    (hc : c ∈ Set.pi Set.univ Ω) : IsCoordSeparableOn (Set.pi Set.univ Ω) c basisRastrigin :=
  (isAdditivelySeparableOn_basisRastrigin (Set.pi Set.univ Ω)).isCoordSeparableOn hc

/-- Elliptic basis function `F_elli(z) = ∑ i, (10^6)^(i / (d - 1)) * (z i)^2` (guarded for
`d ≤ 1`). -/
noncomputable def basisElliptic {d : ℕ} (z : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ((10 : ℝ) ^ (6 : ℝ)) ^
    (if d ≤ 1 then (0 : ℝ) else (i.1 : ℝ) / ((d - 1 : ℕ) : ℝ)) * (z i) ^ 2
theorem basisElliptic_def {d : ℕ} (z : Fin d → ℝ) :
    basisElliptic z = ∑ i : Fin d, ((10 : ℝ) ^ (6 : ℝ)) ^
      (if d ≤ 1 then (0 : ℝ) else (i.1 : ℝ) / ((d - 1 : ℕ) : ℝ)) * (z i) ^ 2 := by rfl
private lemma basisElliptic_coeff_pos (d : ℕ) (i : Fin d) :
    0 < ((10 : ℝ) ^ (6 : ℝ)) ^ (if d ≤ 1 then (0 : ℝ) else (i.1 : ℝ) / ((d - 1 : ℕ) : ℝ)) :=
  Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (by norm_num) 6) _
/-- `basisElliptic` is nonnegative on `Fin d → ℝ`. -/
theorem basisElliptic_nonneg {d : ℕ} (z : Fin d → ℝ) : 0 ≤ basisElliptic z :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (basisElliptic_coeff_pos d i).le (sq_nonneg (z i))
@[simp, grind =] theorem basisElliptic_zero {d : ℕ} :
    basisElliptic (0 : Fin d → ℝ) = 0 := by simp [basisElliptic_def]
/-- `basisElliptic z = 0` if and only if `z = 0`. -/
theorem basisElliptic_eq_zero_iff {d : ℕ} (z : Fin d → ℝ) : basisElliptic z = 0 ↔ z = 0 := by
  rw [basisElliptic_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (basisElliptic_coeff_pos d i).le (sq_nonneg (z i))]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by subst h; simp⟩
  rcases mul_eq_zero.mp (h i (Finset.mem_univ i)) with hc | hz
  · exact absurd hc (basisElliptic_coeff_pos d i).ne'
  · exact sq_eq_zero_iff.mp hz
/-- `basisElliptic` is additively separable across singleton coordinates on any set `Ω`. -/
theorem isAdditivelySeparableOn_basisElliptic {d : ℕ} (Ω : Set (Fin d → ℝ)) :
    IsAdditivelySeparableOn Ω Finset.univ (fun i : Fin d ↦ ({i} : Set (Fin d))) basisElliptic :=
  IsAdditivelySeparableOn.of_sum Ω (fun _ _ _ _ hij ↦ Set.disjoint_singleton.mpr hij)
    fun i _ ↦ dependsOnlyOn_coord i fun t ↦ ((10 : ℝ) ^ (6 : ℝ)) ^
      (if d ≤ 1 then (0 : ℝ) else (i.1 : ℝ) / ((d - 1 : ℕ) : ℝ)) * t ^ 2
/-- `basisElliptic` is single-coordinate separable on every Cartesian box. -/
theorem isCoordSeparableOn_basisElliptic {d : ℕ} {Ω : Fin d → Set ℝ} {c : Fin d → ℝ}
    (hc : c ∈ Set.pi Set.univ Ω) : IsCoordSeparableOn (Set.pi Set.univ Ω) c basisElliptic :=
  (isAdditivelySeparableOn_basisElliptic (Set.pi Set.univ Ω)).isCoordSeparableOn hc

/-- Multiplicatively separable product-of-squares basis `F_prodsqu(z) = ∏ i, (z i^2 + 1)`. -/
def basisProdSq {d : ℕ} (z : Fin d → ℝ) : ℝ := ∏ i : Fin d, ((z i) ^ 2 + 1)
theorem basisProdSq_def {d : ℕ} (z : Fin d → ℝ) :
    basisProdSq z = ∏ i : Fin d, ((z i) ^ 2 + 1) := by rfl
/-- `1 ≤ basisProdSq z` for all `z : Fin d → ℝ`. -/
theorem one_le_basisProdSq {d : ℕ} (z : Fin d → ℝ) : 1 ≤ basisProdSq z :=
  one_le_prod_real Finset.univ fun i _ ↦ le_add_of_nonneg_left (sq_nonneg (z i))
/-- `basisProdSq` is strictly positive everywhere. -/
theorem basisProdSq_pos {d : ℕ} (z : Fin d → ℝ) : 0 < basisProdSq z :=
  lt_of_lt_of_le zero_lt_one (one_le_basisProdSq z)
@[simp, grind =] theorem basisProdSq_zero {d : ℕ} : basisProdSq (0 : Fin d → ℝ) = 1 := by
  simp [basisProdSq_def]
/-- `basisProdSq z = 1` if and only if `z = 0`. -/
theorem basisProdSq_eq_one_iff {d : ℕ} (z : Fin d → ℝ) : basisProdSq z = 1 ↔ z = 0 := by
  rw [basisProdSq_def, prod_eq_one_iff_of_one_le_real Finset.univ
    fun i _ ↦ le_add_of_nonneg_left (sq_nonneg (z i))]
  simp [funext_iff]
/-- `basisProdSq` is multiplicatively separable across singleton coordinates on any set `Ω`. -/
theorem isMultiplicativelySeparableOn_basisProdSq {d : ℕ} (Ω : Set (Fin d → ℝ)) :
    IsMultiplicativelySeparableOn Ω Finset.univ
      (fun i : Fin d ↦ ({i} : Set (Fin d))) basisProdSq :=
  IsMultiplicativelySeparableOn.of_prod Ω (fun _ _ _ _ hij ↦ Set.disjoint_singleton.mpr hij)
    fun i _ ↦ dependsOnlyOn_coord i (fun t ↦ t ^ 2 + 1)
/-- `basisProdSq` is single-coordinate separable on every Cartesian box. -/
theorem isCoordSeparableOn_basisProdSq {d : ℕ} {Ω : Fin d → Set ℝ} {c : Fin d → ℝ}
    (hc : c ∈ Set.pi Set.univ Ω) : IsCoordSeparableOn (Set.pi Set.univ Ω) c basisProdSq :=
  isCoordSeparableOn_iff_isArgminSeparableOn.mpr
    (isArgminSeparableOn_prod_fintype_of_const_strict_sign
      (g := fun i z ↦ (z i) ^ 2 + 1) (fun _ _ _ _ hij ↦ Set.disjoint_singleton.mpr hij)
      (fun i ↦ dependsOnlyOn_coord i (fun t ↦ t ^ 2 + 1))
      (fun _ ↦ Or.inl fun _ _ ↦ by positivity) (fun _ _ ↦ rfl) hc)

/-- Pairwise additive `dgCrossResidual` is nonzero (`= 1`) on `basisProdSq` for `d ≥ 2`, showing
additive DG misclassifies multiplicatively separable variables as interacting. -/
theorem dgCrossResidual_basisProdSq_ne_zero {d : ℕ} (hd : 2 ≤ d) :
    let p : Fin d := ⟨0, by omega⟩; let q : Fin d := ⟨1, by omega⟩
    dgCrossResidual basisProdSq p q 1 0 1 0 0 = 1 ∧
      dgCrossResidual basisProdSq p q 1 0 1 0 0 ≠ 0 := by
  intro p q
  have hpq : p ≠ q := fun h ↦ by have := congrArg Fin.val h; dsimp [p, q] at this; omega
  have heval : ∀ a b : ℝ, basisProdSq (coordReplace (coordReplace (0 : Fin d → ℝ) p a) q b) =
      (a ^ 2 + 1) * (b ^ 2 + 1) := fun a b ↦ by
    rw [basisProdSq_def, prod_univ_erase_pair_eq_one hpq _ (fun i hip hiq ↦ by
      rw [coordReplace_pair_apply_ne hip hiq]; norm_num),
      coordReplace_pair_apply_p hpq, coordReplace_same]
  have hval : dgCrossResidual basisProdSq p q 1 0 1 0 0 = 1 := by
    rw [dgCrossResidual_def, coordForwardDiff_def, coordForwardDiff_def,
      coordShift_pair_replace hpq 1 1, coordShift_pair_replace hpq 1 0,
      heval 1 1, heval 0 1, heval 1 0, heval 0 0]; norm_num
  exact ⟨hval, by rw [hval]; exact one_ne_zero⟩

/-- Multiplicatively separable product-of-Rastrigin basis function
`F_prodras(z) = ∏ i, ((z i)^2 - 10 * cos (2π * z i) + 11)`. -/
noncomputable def basisProdRastrigin {d : ℕ} (z : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, (rastriginTerm (z i) + 1)
theorem basisProdRastrigin_def {d : ℕ} (z : Fin d → ℝ) :
    basisProdRastrigin z = ∏ i : Fin d, (rastriginTerm (z i) + 1) := by rfl
/-- `1 ≤ basisProdRastrigin z` for all `z : Fin d → ℝ`. -/
theorem one_le_basisProdRastrigin {d : ℕ} (z : Fin d → ℝ) : 1 ≤ basisProdRastrigin z :=
  one_le_prod_real Finset.univ fun i _ ↦ le_add_of_nonneg_left (rastriginTerm_nonneg (z i))
/-- `basisProdRastrigin` is strictly positive everywhere. -/
theorem basisProdRastrigin_pos {d : ℕ} (z : Fin d → ℝ) : 0 < basisProdRastrigin z :=
  lt_of_lt_of_le zero_lt_one (one_le_basisProdRastrigin z)
@[simp, grind =] theorem basisProdRastrigin_zero {d : ℕ} :
    basisProdRastrigin (0 : Fin d → ℝ) = 1 := by simp [basisProdRastrigin_def]
/-- `basisProdRastrigin z = 1` if and only if `z = 0`. -/
theorem basisProdRastrigin_eq_one_iff {d : ℕ} (z : Fin d → ℝ) :
    basisProdRastrigin z = 1 ↔ z = 0 := by
  rw [basisProdRastrigin_def, prod_eq_one_iff_of_one_le_real Finset.univ
    fun i _ ↦ le_add_of_nonneg_left (rastriginTerm_nonneg (z i))]
  simp [rastriginTerm_eq_zero_iff, funext_iff]
/-- `basisProdRastrigin` is multiplicatively separable across singleton coordinates on any `Ω`. -/
theorem isMultiplicativelySeparableOn_basisProdRastrigin {d : ℕ} (Ω : Set (Fin d → ℝ)) :
    IsMultiplicativelySeparableOn Ω Finset.univ
      (fun i : Fin d ↦ ({i} : Set (Fin d))) basisProdRastrigin :=
  IsMultiplicativelySeparableOn.of_prod Ω (fun _ _ _ _ hij ↦ Set.disjoint_singleton.mpr hij)
    fun i _ ↦ dependsOnlyOn_coord i (fun t ↦ rastriginTerm t + 1)
/-- `basisProdRastrigin` is single-coordinate separable on every Cartesian box. -/
theorem isCoordSeparableOn_basisProdRastrigin {d : ℕ} {Ω : Fin d → Set ℝ} {c : Fin d → ℝ}
    (hc : c ∈ Set.pi Set.univ Ω) : IsCoordSeparableOn (Set.pi Set.univ Ω) c basisProdRastrigin :=
  isCoordSeparableOn_iff_isArgminSeparableOn.mpr
    (isArgminSeparableOn_prod_fintype_of_const_strict_sign
      (g := fun i z ↦ rastriginTerm (z i) + 1) (fun _ _ _ _ hij ↦ Set.disjoint_singleton.mpr hij)
      (fun i ↦ dependsOnlyOn_coord i (fun t ↦ rastriginTerm t + 1))
      (fun _ ↦ Or.inl fun z _ ↦ lt_of_lt_of_le zero_lt_one
        (le_add_of_nonneg_left (rastriginTerm_nonneg (z _)))) (fun _ _ ↦ rfl) hc)

/-- Pairwise additive `dgCrossResidual` is nonzero (`= 1`) on `basisProdRastrigin` for `d ≥ 2`. -/
theorem dgCrossResidual_basisProdRastrigin_ne_zero {d : ℕ} (hd : 2 ≤ d) :
    let p : Fin d := ⟨0, by omega⟩; let q : Fin d := ⟨1, by omega⟩
    dgCrossResidual basisProdRastrigin p q 1 0 1 0 0 = 1 ∧
      dgCrossResidual basisProdRastrigin p q 1 0 1 0 0 ≠ 0 := by
  intro p q
  have hpq : p ≠ q := fun h ↦ by have := congrArg Fin.val h; dsimp [p, q] at this; omega
  have heval : ∀ a b : ℝ, basisProdRastrigin (coordReplace (coordReplace (0 : Fin d → ℝ) p a) q b) =
      (rastriginTerm a + 1) * (rastriginTerm b + 1) := fun a b ↦ by
    rw [basisProdRastrigin_def, prod_univ_erase_pair_eq_one hpq _ (fun i hip hiq ↦ by
      rw [coordReplace_pair_apply_ne hip hiq, rastriginTerm_zero]; norm_num),
      coordReplace_pair_apply_p hpq, coordReplace_same]
  have hr1 : rastriginTerm 1 = 1 := by rw [rastriginTerm_def, mul_one, Real.cos_two_pi]; norm_num
  have hval : dgCrossResidual basisProdRastrigin p q 1 0 1 0 0 = 1 := by
    rw [dgCrossResidual_def, coordForwardDiff_def, coordForwardDiff_def,
      coordShift_pair_replace hpq 1 1, coordShift_pair_replace hpq 1 0,
      heval 1 1, heval 0 1, heval 1 0, heval 0 0, hr1, rastriginTerm_zero]; norm_num
  exact ⟨hval, by rw [hval]; exact one_ne_zero⟩

/-- Compositely separable cone basis function `F_cone(z) = √(∑ i, (z i)^2)`. -/
noncomputable def basisCone {d : ℕ} (z : Fin d → ℝ) : ℝ := Real.sqrt (basisSphere z)
theorem basisCone_def {d : ℕ} (z : Fin d → ℝ) : basisCone z = Real.sqrt (basisSphere z) := by rfl
/-- `basisCone` is nonnegative on `Fin d → ℝ`. -/
theorem basisCone_nonneg {d : ℕ} (z : Fin d → ℝ) : 0 ≤ basisCone z := Real.sqrt_nonneg _
@[simp, grind =] theorem basisCone_zero {d : ℕ} : basisCone (0 : Fin d → ℝ) = 0 := by
  simp [basisCone_def]
/-- `basisCone z = 0` if and only if `z = 0`. -/
theorem basisCone_eq_zero_iff {d : ℕ} (z : Fin d → ℝ) : basisCone z = 0 ↔ z = 0 := by
  rw [basisCone_def, Real.sqrt_eq_zero (basisSphere_nonneg z), basisSphere_eq_zero_iff]
/-- `basisCone` is compositely separable across singleton coordinates on every Cartesian box. -/
theorem isCompositelySeparableOn_basisCone {d : ℕ} {Ω : Fin d → Set ℝ} {c : Fin d → ℝ}
    (hc : c ∈ Set.pi Set.univ Ω) :
    IsCompositelySeparableOn (Set.pi Set.univ Ω)
      (fun i : Fin d ↦ ({i} : Set (Fin d))) c basisCone :=
  isCompositelySeparableOn_iff.mpr ⟨basisSphere, Real.sqrt,
    isCoordSeparableOn_iff_isArgminSeparableOn.mp (isCoordSeparableOn_basisSphere hc),
    Real.strictMonoOn_sqrt.mono fun _ ⟨x, _, hx⟩ ↦ hx ▸ basisSphere_nonneg x, fun _ _ ↦ rfl⟩
/-- `basisCone` is single-coordinate separable on every Cartesian box. -/
theorem isCoordSeparableOn_basisCone {d : ℕ} {Ω : Fin d → Set ℝ} {c : Fin d → ℝ}
    (hc : c ∈ Set.pi Set.univ Ω) : IsCoordSeparableOn (Set.pi Set.univ Ω) c basisCone :=
  isCoordSeparableOn_iff_isArgminSeparableOn.mpr
    ((isCompositelySeparableOn_basisCone hc).isArgminSeparableOn hc)

/-- Pairwise additive `dgCrossResidual` is nonzero (`= √2 - 2`) on `basisCone` for `d ≥ 2`. -/
theorem dgCrossResidual_basisCone_ne_zero {d : ℕ} (hd : 2 ≤ d) :
    let p : Fin d := ⟨0, by omega⟩; let q : Fin d := ⟨1, by omega⟩
    dgCrossResidual basisCone p q 1 0 1 0 0 = Real.sqrt 2 - 2 ∧
      dgCrossResidual basisCone p q 1 0 1 0 0 ≠ 0 := by
  intro p q
  have hpq : p ≠ q := fun h ↦ by have := congrArg Fin.val h; dsimp [p, q] at this; omega
  have heval : ∀ a b : ℝ, basisSphere (coordReplace (coordReplace (0 : Fin d → ℝ) p a) q b) =
      a ^ 2 + b ^ 2 := fun a b ↦ by
    rw [basisSphere_def, sum_univ_erase_pair_eq_zero hpq _ (fun i hip hiq ↦ by
      rw [coordReplace_pair_apply_ne hip hiq]; norm_num),
      coordReplace_pair_apply_p hpq, coordReplace_same]
  have hval : dgCrossResidual basisCone p q 1 0 1 0 0 = Real.sqrt 2 - 2 := by
    rw [dgCrossResidual_def, coordForwardDiff_def, coordForwardDiff_def,
      coordShift_pair_replace hpq 1 1, coordShift_pair_replace hpq 1 0,
      basisCone_def, basisCone_def, basisCone_def, basisCone_def,
      heval 1 1, heval 0 1, heval 1 0, heval 0 0]; norm_num; ring
  have hlt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num
  exact ⟨hval, by rw [hval]; linarith⟩

/-- Sum of coordinate absolute values `∑ i, |z i|`. -/
def basisAbsSum {d : ℕ} (z : Fin d → ℝ) : ℝ := ∑ i : Fin d, |z i|
theorem basisAbsSum_def {d : ℕ} (z : Fin d → ℝ) : basisAbsSum z = ∑ i : Fin d, |z i| := by rfl
/-- `basisAbsSum` is nonnegative on `Fin d → ℝ`. -/
theorem basisAbsSum_nonneg {d : ℕ} (z : Fin d → ℝ) : 0 ≤ basisAbsSum z :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
@[simp, grind =] theorem basisAbsSum_zero {d : ℕ} : basisAbsSum (0 : Fin d → ℝ) = 0 := by
  simp [basisAbsSum_def]
/-- `t ↦ Real.log (1 + t)` is strictly monotone on `Set.Ici 0`. -/
theorem strictMonoOn_log_one_add : StrictMonoOn (fun t : ℝ ↦ Real.log (1 + t)) (Set.Ici 0) :=
  fun _ ha _ _ hab ↦ Real.log_lt_log (by linarith [Set.mem_Ici.mp ha]) (by linarith)

/-- Compositely separable log-abs basis function `F_logabs(z) = log (1 + ∑ i, |z i|)`. -/
noncomputable def basisLogAbs {d : ℕ} (z : Fin d → ℝ) : ℝ := Real.log (1 + basisAbsSum z)
theorem basisLogAbs_def {d : ℕ} (z : Fin d → ℝ) :
    basisLogAbs z = Real.log (1 + basisAbsSum z) := by rfl
/-- `basisLogAbs` is nonnegative on `Fin d → ℝ`. -/
theorem basisLogAbs_nonneg {d : ℕ} (z : Fin d → ℝ) : 0 ≤ basisLogAbs z :=
  Real.log_nonneg (by linarith [basisAbsSum_nonneg z])
@[simp, grind =] theorem basisLogAbs_zero {d : ℕ} : basisLogAbs (0 : Fin d → ℝ) = 0 := by
  simp [basisLogAbs_def]
/-- `basisLogAbs z = 0` if and only if `z = 0`. -/
theorem basisLogAbs_eq_zero_iff {d : ℕ} (z : Fin d → ℝ) : basisLogAbs z = 0 ↔ z = 0 := by
  rw [basisLogAbs_def, Real.log_eq_zero]; have hnn := basisAbsSum_nonneg z
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; right; left; simp⟩
  rcases h with h | h | h
  · linarith
  · have hsum : basisAbsSum z = 0 := by linarith
    rw [basisAbsSum_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _] at hsum
    ext i; exact abs_eq_zero.mp (hsum i (Finset.mem_univ i))
  · linarith
/-- `basisLogAbs` is compositely separable across singleton coordinates on every Cartesian box. -/
theorem isCompositelySeparableOn_basisLogAbs {d : ℕ} {Ω : Fin d → Set ℝ} {c : Fin d → ℝ}
    (hc : c ∈ Set.pi Set.univ Ω) :
    IsCompositelySeparableOn (Set.pi Set.univ Ω)
      (fun i : Fin d ↦ ({i} : Set (Fin d))) c basisLogAbs := by
  have hadd := IsAdditivelySeparableOn.of_sum (Set.pi Set.univ Ω) (s := Finset.univ)
    (fun _ _ _ _ hij ↦ Set.disjoint_singleton.mpr hij)
    (g := fun i z ↦ |z i|) fun i _ ↦ dependsOnlyOn_coord i abs
  exact isCompositelySeparableOn_iff.mpr ⟨basisAbsSum, fun t ↦ Real.log (1 + t),
    isCoordSeparableOn_iff_isArgminSeparableOn.mp (hadd.isCoordSeparableOn hc),
    strictMonoOn_log_one_add.mono fun _ ⟨x, _, hx⟩ ↦ hx ▸ basisAbsSum_nonneg x, fun _ _ ↦ rfl⟩
/-- `basisLogAbs` is single-coordinate separable on every Cartesian box. -/
theorem isCoordSeparableOn_basisLogAbs {d : ℕ} {Ω : Fin d → Set ℝ} {c : Fin d → ℝ}
    (hc : c ∈ Set.pi Set.univ Ω) : IsCoordSeparableOn (Set.pi Set.univ Ω) c basisLogAbs :=
  isCoordSeparableOn_iff_isArgminSeparableOn.mpr
    ((isCompositelySeparableOn_basisLogAbs hc).isArgminSeparableOn hc)

/-- Pairwise additive `dgCrossResidual` is nonzero (`= log (3 / 4)`) on `basisLogAbs` for `d ≥ 2`.
-/
theorem dgCrossResidual_basisLogAbs_ne_zero {d : ℕ} (hd : 2 ≤ d) :
    let p : Fin d := ⟨0, by omega⟩; let q : Fin d := ⟨1, by omega⟩
    dgCrossResidual basisLogAbs p q 1 0 1 0 0 = Real.log (3 / 4) ∧
      dgCrossResidual basisLogAbs p q 1 0 1 0 0 ≠ 0 := by
  intro p q
  have hpq : p ≠ q := fun h ↦ by have := congrArg Fin.val h; dsimp [p, q] at this; omega
  have heval : ∀ a b : ℝ, basisAbsSum (coordReplace (coordReplace (0 : Fin d → ℝ) p a) q b) =
      |a| + |b| := fun a b ↦ by
    rw [basisAbsSum_def, sum_univ_erase_pair_eq_zero hpq _ (fun i hip hiq ↦ by
      rw [coordReplace_pair_apply_ne hip hiq, abs_zero]),
      coordReplace_pair_apply_p hpq, coordReplace_same]
  have hval : dgCrossResidual basisLogAbs p q 1 0 1 0 0 = Real.log (3 / 4) := by
    rw [dgCrossResidual_def, coordForwardDiff_def, coordForwardDiff_def,
      coordShift_pair_replace hpq 1 1, coordShift_pair_replace hpq 1 0,
      basisLogAbs_def, basisLogAbs_def, basisLogAbs_def, basisLogAbs_def,
      heval 1 1, heval 0 1, heval 1 0, heval 0 0]
    norm_num [Real.log_div]
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; ring
  exact ⟨hval, by rw [hval]; exact (Real.log_neg (by norm_num) (by norm_num)).ne⟩

end SeparableBasisFunctions

end Papers.arxiv_2403_01192
