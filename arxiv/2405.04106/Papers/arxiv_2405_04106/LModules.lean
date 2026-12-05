module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roswitha Rissner, Nicholas J. Werner,
   "Counting core sets in matrix rings over finite fields", arXiv:2405.04106,
   https://arxiv.org/abs/2405.04106, DOI: https://doi.org/10.1016/j.laa.2025.04.006. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04106.Defs
public import Papers.arxiv_2405_04106.Similarity
public import Mathlib.Order.Atoms

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.SetTheory.Cardinal.Finite

/-!
# `L`-modules, `B`-sets, and minimal left ideals in `M_2(F_q)`

This module formalizes `Definition \ref{Bubble def}`, `Definition \ref{L_v def}`,
`Lemma \ref{L-module lem 1}`, and `Lemma \ref{L-module lem 2}` (together with the required
`[Werner 2022, Lemma 6.3(1), (2)]` properties of singleton `L`-modules) from Rissner and Werner,
"Counting core sets in matrix rings over finite fields" (`arXiv:2405.04106`), working under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2405_04106.bubbleSet`: the `B`-set `B(A, r)` (`Definition \ref{Bubble def}`).
* `Papers.arxiv_2405_04106.lModuleVec`: the rank-`≤ 1` left ideal `L_v` of matrices whose rows
  are scalar multiples of `v` (`Definition \ref{L_v def}`).
* `Papers.arxiv_2405_04106.isAtom_lModuleVec`, `lModuleVec_eq_iff`,
  `exists_eq_lModuleVec_of_isAtom`, and `card_isAtom_ideal_fin_two`: classification and count of
  minimal left ideals of `M_2(F)` (`Lemma \ref{L-module lem 1}`).
* `Papers.arxiv_2405_04106.lModule_conj` and
  `Papers.arxiv_2405_04106.isAtom_lModule_singleton`: conjugation covariance and minimality
  of `L({A}, r)` (`[Werner 2022, Lemma 6.3(1), (2)]`).
* `Papers.arxiv_2405_04106.lModule_singleton_eq_lModuleVec`, `bubbleSet_eq_setOf_lModule_eq`,
  `bubbleSet_eq_iff`, `not_isCore_bubbleSet`, `bubbleSet_conj`, and `bubbleSet_inv_conj`:
  structure, noncore property, and conjugation invariance of `B`-sets
  (`Lemma \ref{L-module lem 2}`).

## Source correspondence

* `section-SQD.tex:16-24`: `bubbleSet` (`Definition \ref{Bubble def}`).
* `section-SQD.tex:37-91`: `lModuleVec` (`Definition \ref{L_v def}`) and
  `Lemma \ref{L-module lem 1}`.
* `section-SQD.tex:96-156`: `Lemma \ref{L-module lem 2}` and `[Werner 2022, Lemma 6.3(1), (2)]`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2405_04106

open Matrix Polynomial

section Definitions

variable {F : Type*} [Field F]

/-- The `B`-set `B(A, r) = { B ∈ C(m) | L({A, B}, r) ≠ ⊥ }` of a matrix `A` relative to a
polynomial `m` and scalar `r` (`Definition \ref{Bubble def}`). -/
def bubbleSet (m : F[X]) (A : Matrix (Fin 2) (Fin 2) F) (r : F) :
    Set (Matrix (Fin 2) (Fin 2) F) :=
  { B ∈ minpolyClass F m | lModule {A, B} r ≠ ⊥ }

@[simp]
theorem mem_bubbleSet_iff {m : F[X]} {A B : Matrix (Fin 2) (Fin 2) F} {r : F} :
    B ∈ bubbleSet m A r ↔ B ∈ minpolyClass F m ∧ lModule {A, B} r ≠ ⊥ := Iff.rfl

theorem bubbleSet_def (m : F[X]) (A : Matrix (Fin 2) (Fin 2) F) (r : F) :
    bubbleSet m A r = { B ∈ minpolyClass F m | lModule {A, B} r ≠ ⊥ } :=
  Set.ext fun _ => mem_bubbleSet_iff

/-- Every `B`-set `B(A, r)` is contained in `C(m)`. -/
theorem bubbleSet_subset_minpolyClass (m : F[X]) (A : Matrix (Fin 2) (Fin 2) F) (r : F) :
    bubbleSet m A r ⊆ minpolyClass F m :=
  fun _ h => h.1

/-- The left ideal `L_v` of `M_2(F)` consisting of all matrices whose rows are scalar multiples
of `v : Fin 2 → F` (`Definition \ref{L_v def}`). -/
def lModuleVec (v : Fin 2 → F) : Ideal (Matrix (Fin 2) (Fin 2) F) where
  carrier := { α | ∀ i : Fin 2, ∃ y : F, α i = y • v }
  zero_mem' _ := ⟨0, funext fun _ => by simp⟩
  add_mem' hα hβ i := by
    obtain ⟨y, hy⟩ := hα i
    obtain ⟨z, hz⟩ := hβ i
    refine ⟨y + z, funext fun j => ?_⟩
    have hyj := congrFun hy j; have hzj := congrFun hz j
    simp only [Matrix.add_apply, Pi.smul_apply, smul_eq_mul] at hyj hzj ⊢
    linear_combination hyj + hzj
  smul_mem' c α hα i := by
    choose y hy using hα
    refine ⟨∑ k : Fin 2, c i k * y k, funext fun j => ?_⟩
    change (c * α) i j = ((∑ k : Fin 2, c i k * y k) • v) j
    simp only [Matrix.mul_apply, Pi.smul_apply, smul_eq_mul]
    have hmul : ∀ k : Fin 2, c i k * α k j = c i k * (y k * v j) := fun k => by
      have hkj := congrFun (hy k) j; simp only [Pi.smul_apply, smul_eq_mul] at hkj; rw [hkj]
    simp_rw [hmul, ← mul_assoc, Finset.sum_mul]

@[simp]
theorem mem_lModuleVec_iff {v : Fin 2 → F} {α : Matrix (Fin 2) (Fin 2) F} :
    α ∈ lModuleVec v ↔ ∀ i : Fin 2, ∃ y : F, α i = y • v := Iff.rfl

theorem lModuleVec_def (v : Fin 2 → F) :
    (lModuleVec v : Set (Matrix (Fin 2) (Fin 2) F)) =
      { α | ∀ i : Fin 2, ∃ y : F, α i = y • v } :=
  Set.ext fun _ => mem_lModuleVec_iff

/-- Equivalent outer-product description of `L_v` (`Definition \ref{L_v def}`). -/
theorem mem_lModuleVec_iff_exists_matrix_of {v : Fin 2 → F} {α : Matrix (Fin 2) (Fin 2) F} :
    α ∈ lModuleVec v ↔ ∃ y z : F, α = Matrix.of ![y • v, z • v] := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := h 0; obtain ⟨z, hz⟩ := h 1
    refine ⟨y, z, ?_⟩
    ext i j; fin_cases i
    · simpa using congrFun hy j
    · simpa using congrFun hz j
  · rintro ⟨y, z, rfl⟩ i
    fin_cases i <;> exact ⟨_, rfl⟩

end Definitions

section MinimalLeftIdeals

variable {F : Type*} [Field F]

@[simp]
theorem lModuleVec_zero : lModuleVec (0 : Fin 2 → F) = ⊥ := by
  ext α
  simp only [mem_lModuleVec_iff, smul_zero, exists_const, Ideal.mem_bot]
  exact ⟨fun h => Matrix.ext fun i j => congrFun (h i) j, fun h i => by
    subst h; exact funext fun _ => by simp⟩

/-- `L_v` is nonzero iff `v ≠ 0` (`Lemma \ref{L-module lem 1}(1)`). -/
theorem lModuleVec_ne_bot_iff {v : Fin 2 → F} : lModuleVec v ≠ ⊥ ↔ v ≠ 0 := by
  constructor
  · intro h hv; subst hv; exact h lModuleVec_zero
  · intro hv hbot
    have hmem : Matrix.of ![v, (0 : Fin 2 → F)] ∈ lModuleVec v :=
      mem_lModuleVec_iff_exists_matrix_of.mpr ⟨1, 0, by simp⟩
    rw [hbot, Ideal.mem_bot] at hmem
    exact hv (funext fun j => by simpa using congrFun₂ hmem 0 j)

/-- Part 1 of `Lemma \ref{L-module lem 1}`: for every nonzero `v : Fin 2 → F`, `L_v` is a minimal
left ideal of `M_2(F)`. -/
theorem isAtom_lModuleVec {v : Fin 2 → F} (hv : v ≠ 0) : IsAtom (lModuleVec v) := by
  rw [isAtom_iff_le_of_ge]
  refine ⟨lModuleVec_ne_bot_iff.mpr hv, fun I hne hle => ?_⟩
  obtain ⟨β, hβI, hβ0⟩ := (Submodule.ne_bot_iff I).mp hne
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 2, β i₀ ≠ 0 := by
    by_contra! hz; exact hβ0 (Matrix.ext fun i j => congrFun (hz i) j)
  obtain ⟨c, hc⟩ := (hle hβI) i₀
  have hc0 : c ≠ 0 := fun h0 => hi₀ (by rw [hc, h0, zero_smul])
  intro α hα; choose y hy using hα
  let M : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j => if j = i₀ then c⁻¹ * y i else 0
  have hMβ : M * β = α := by
    ext i k; simp only [M, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single i₀]
    · have hck := congrFun hc k; have hyk := congrFun (hy i) k
      simp only [Pi.smul_apply, smul_eq_mul] at hck hyk
      simp only [↓reduceIte, hck, hyk]; field_simp [hc0]
    · intro j _ hj; simp [hj]
    · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
  rw [← hMβ]; exact I.smul_mem M hβI

/-- Part 2 of `Lemma \ref{L-module lem 1}`: `L_v = L_w` iff `w` is a nonzero scalar multiple of
`v`. -/
theorem lModuleVec_eq_iff {v w : Fin 2 → F} :
    lModuleVec v = lModuleVec w ↔ ∃ c : F, c ≠ 0 ∧ w = c • v := by
  constructor
  · intro heq
    have hw_mem : Matrix.of ![w, (0 : Fin 2 → F)] ∈ lModuleVec w :=
      mem_lModuleVec_iff_exists_matrix_of.mpr ⟨1, 0, by simp⟩
    rw [← heq] at hw_mem
    obtain ⟨c, hc⟩ := hw_mem 0
    have hw_eq : w = c • v := funext fun j => by simpa using congrFun hc j
    by_cases hc0 : c = 0
    · have hw0 : w = 0 := by rw [hw_eq, hc0, zero_smul]
      have hv_bot : lModuleVec v = ⊥ := by rw [heq, hw0, lModuleVec_zero]
      have hv0 : v = 0 := by
        by_contra hvn; exact (lModuleVec_ne_bot_iff.mpr hvn) hv_bot
      exact ⟨1, one_ne_zero, by rw [hw0, hv0, smul_zero]⟩
    · exact ⟨c, hc0, hw_eq⟩
  · rintro ⟨c, hc0, rfl⟩
    ext α; simp only [mem_lModuleVec_iff]
    constructor
    · intro h i; obtain ⟨y, hy⟩ := h i
      exact ⟨y * c⁻¹, by rw [hy, smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]⟩
    · intro h i; obtain ⟨y, hy⟩ := h i; exact ⟨y * c, by rw [hy, smul_smul]⟩

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-- Part 3 of `Lemma \ref{L-module lem 1}`: every minimal left ideal of `M_2(F)` equals
`L_{[0, 1]}` or `L_{[1, λ]}` for some `λ : F`. -/
theorem exists_eq_lModuleVec_of_isAtom {L : Ideal (Matrix (Fin 2) (Fin 2) F)} (hL : IsAtom L) :
    L = lModuleVec ![0, 1] ∨ ∃ lam : F, L = lModuleVec ![1, lam] := by
  obtain ⟨α, hαL, hα0⟩ := (Submodule.ne_bot_iff L).mp hL.1
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 2, α i₀ ≠ 0 := by
    by_contra! hz; exact hα0 (Matrix.ext fun i j => congrFun (hz i) j)
  let v : Fin 2 → F := α i₀
  have hrow0 : Matrix.of ![v, (0 : Fin 2 → F)] ∈ L := by
    have hmul : Matrix.single (0 : Fin 2) i₀ (1 : F) * α = Matrix.of ![v, 0] := by
      ext i j; fin_cases i
      · simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, Fin.isValue, v]
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro k _ hk; simp [hk.symm]
        · intro hk; exact (hk (Finset.mem_univ i₀)).elim
      · simp [Matrix.mul_apply, Matrix.single]
    rw [← hmul]; exact L.smul_mem _ hαL
  have hle : lModuleVec v ≤ L := by
    intro β hβ; obtain ⟨y, z, rfl⟩ := mem_lModuleVec_iff_exists_matrix_of.mp hβ
    have hmul : Matrix.of ![![y, 0], ![z, 0]] * Matrix.of ![v, 0] = Matrix.of ![y • v, z • v] := by
      ext i j; fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [← hmul]; exact L.smul_mem _ hrow0
  have hEq : L = lModuleVec v :=
    ((hL.le_iff.mp hle).resolve_left (lModuleVec_ne_bot_iff.mpr hi₀)).symm
  rw [hEq]
  by_cases hv0 : v 0 = 0
  · left
    have hv1 : v 1 ≠ 0 := fun h1 => hi₀ (funext fun j => by
      rcases fin_two_cases j with rfl | rfl <;> assumption)
    refine lModuleVec_eq_iff.mpr ⟨(v 1)⁻¹, inv_ne_zero hv1, funext fun j => ?_⟩
    fin_cases j <;> simp [hv0, inv_mul_cancel₀ hv1]
  · right
    refine ⟨(v 0)⁻¹ * v 1, lModuleVec_eq_iff.mpr ⟨(v 0)⁻¹, inv_ne_zero hv0, funext fun j => ?_⟩⟩
    fin_cases j <;> simp [inv_mul_cancel₀ hv0]

/-- `L_{[0, 1]}` is distinct from `L_{[1, λ]}` for every `λ : F`. -/
theorem lModuleVec_e1_ne_e0_add (lam : F) :
    lModuleVec (![0, 1] : Fin 2 → F) ≠ lModuleVec ![1, lam] := by
  intro h; obtain ⟨c, _, hc⟩ := lModuleVec_eq_iff.mp h; have h0 := congrFun hc 0; simp at h0

/-- The map `λ ↦ L_{[1, λ]}` is injective. -/
theorem lModuleVec_e0_add_injective :
    Function.Injective (fun lam : F => lModuleVec ![1, lam]) := by
  intro lam₁ lam₂ h; obtain ⟨c, _, hc⟩ := lModuleVec_eq_iff.mp h
  have h0 : (1 : F) = c := by simpa using congrFun hc 0
  have h1 : lam₂ = c * lam₁ := by simpa using congrFun hc 1
  rw [h1, ← h0, one_mul]

/-- Explicit bijection between `Option F` and the minimal left ideals of `M_2(F)`. -/
noncomputable def isAtomEquivOption :
    Option F ≃ { L : Ideal (Matrix (Fin 2) (Fin 2) F) // IsAtom L } :=
  Equiv.ofBijective
    (fun x => match x with
      | none => ⟨lModuleVec ![0, 1], isAtom_lModuleVec (fun h => by simpa using congrFun h 1)⟩
      | some lam =>
        ⟨lModuleVec ![1, lam], isAtom_lModuleVec (fun h => by simpa using congrFun h 0)⟩)
    (by
      constructor
      · intro x y hxy
        rcases x with _ | lam₁ <;> rcases y with _ | lam₂
        · rfl
        · exact (lModuleVec_e1_ne_e0_add lam₂ (congrArg Subtype.val hxy)).elim
        · exact (lModuleVec_e1_ne_e0_add lam₁ (congrArg Subtype.val hxy).symm).elim
        · congr 1; exact lModuleVec_e0_add_injective (congrArg Subtype.val hxy)
      · rintro ⟨L, hL⟩
        rcases exists_eq_lModuleVec_of_isAtom hL with h | ⟨lam, h⟩
        · exact ⟨none, Subtype.ext h.symm⟩
        · exact ⟨some lam, Subtype.ext h.symm⟩)

/-- Over a finite field `F`, `M_2(F)` has `|F| + 1` minimal left ideals
(`Lemma \ref{L-module lem 1}`). -/
theorem card_isAtom_ideal_fin_two [Finite F] :
    Nat.card { L : Ideal (Matrix (Fin 2) (Fin 2) F) // IsAtom L } = Nat.card F + 1 := by
  rw [← Nat.card_congr (isAtomEquivOption (F := F)),
    Nat.card_congr (Equiv.optionEquivSumPUnit.{0} F), Nat.card_sum,
    Nat.card_unique (α := PUnit.{1})]

end MinimalLeftIdeals

section WernerSixThree

variable {F : Type*} [Field F]

private lemma conj_inv_conj (U : GL (Fin 2) F) (A : Matrix (Fin 2) (Fin 2) F) :
    (U : Matrix (Fin 2) (Fin 2) F) * (((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * A *
        (U : Matrix (Fin 2) (Fin 2) F)) *
        ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = A := by
  have h1 : (U : Matrix (Fin 2) (Fin 2) F) *
      ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = 1 := U.mul_inv
  simp only [mul_assoc, h1, mul_one]; rw [← mul_assoc, h1, one_mul]

private lemma inv_conj_conj (U : GL (Fin 2) F) (A : Matrix (Fin 2) (Fin 2) F) :
    ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * ((U : Matrix (Fin 2) (Fin 2) F) * A *
        ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) *
        (U : Matrix (Fin 2) (Fin 2) F) = A := by
  simpa [inv_inv] using conj_inv_conj U⁻¹ A

private lemma conj_sub_smul_one (U : GL (Fin 2) F) (A : Matrix (Fin 2) (Fin 2) F) (r : F) :
    ((U : Matrix (Fin 2) (Fin 2) F) * A *
        ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) - r • 1 =
      (U : Matrix (Fin 2) (Fin 2) F) * (A - r • 1) *
        ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := by
  have hsc : (U : Matrix (Fin 2) (Fin 2) F) * (r • (1 : Matrix (Fin 2) (Fin 2) F)) *
      ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = r • 1 := by
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, U.mul_inv]
  rw [mul_sub, sub_mul, hsc]

private lemma conj_mul_conj (U : GL (Fin 2) F) (X Y : Matrix (Fin 2) (Fin 2) F) :
    ((U : Matrix (Fin 2) (Fin 2) F) * X * ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) *
      ((U : Matrix (Fin 2) (Fin 2) F) * Y * ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) =
      (U : Matrix (Fin 2) (Fin 2) F) * (X * Y) *
        ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := by
  have h1 : ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
      (U : Matrix (Fin 2) (Fin 2) F) = 1 := U.inv_mul
  simp only [mul_assoc]
  rw [← mul_assoc _ (U : Matrix (Fin 2) (Fin 2) F), h1, one_mul]

/-- Conjugation covariance for `L`-modules (`[Werner 2022, Lemma 6.3(2)]`). -/
theorem mem_lModule_conj_image_iff (U : GL (Fin 2) F)
    (S : Set (Matrix (Fin 2) (Fin 2) F)) (r : F) (α : Matrix (Fin 2) (Fin 2) F) :
    (U : Matrix (Fin 2) (Fin 2) F) * α *
        ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) ∈
      lModule ((fun A => (U : Matrix (Fin 2) (Fin 2) F) * A *
        ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) '' S) r ↔
      α ∈ lModule S r := by
  simp only [mem_lModule_iff, Set.mem_image]
  constructor
  · intro h A hA
    have hmul := h _ ⟨A, hA, rfl⟩
    rw [conj_sub_smul_one, conj_mul_conj] at hmul
    have hback := congrArg (fun X => ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * X *
      (U : Matrix (Fin 2) (Fin 2) F)) hmul
    simpa only [inv_conj_conj, zero_mul, mul_zero] using hback
  · rintro h _ ⟨A, hA, rfl⟩
    rw [conj_sub_smul_one, conj_mul_conj, h A hA, mul_zero, zero_mul]

/-- Set-level conjugation formula `L(U S U⁻¹, r) = U L(S, r) U⁻¹`
(`Lemma \ref{L-module lem 2}`, `[Werner 2022, Lemma 6.3(2)]`). -/
theorem lModule_conj (U : GL (Fin 2) F) (S : Set (Matrix (Fin 2) (Fin 2) F)) (r : F) :
    (lModule ((fun A => (U : Matrix (Fin 2) (Fin 2) F) * A *
        ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) '' S) r :
      Set (Matrix (Fin 2) (Fin 2) F)) =
      (fun α => (U : Matrix (Fin 2) (Fin 2) F) * α *
        ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) ''
        (lModule S r : Set (Matrix (Fin 2) (Fin 2) F)) := by
  ext β; simp only [SetLike.mem_coe, Set.mem_image]
  constructor
  · intro hβ
    let α := ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * β *
      (U : Matrix (Fin 2) (Fin 2) F)
    have hαβ := conj_inv_conj U β
    refine ⟨α, ?_, hαβ⟩
    rwa [← mem_lModule_conj_image_iff U S r α, hαβ]
  · rintro ⟨α, hα, rfl⟩; exact (mem_lModule_conj_image_iff U S r α).mpr hα

/-- Conjugating a set preserves vanishing of its `L`-module. -/
theorem lModule_conj_eq_bot_iff (U : GL (Fin 2) F)
    (S : Set (Matrix (Fin 2) (Fin 2) F)) (r : F) :
    lModule ((fun A => (U : Matrix (Fin 2) (Fin 2) F) * A *
        ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) '' S) r = ⊥ ↔
      lModule S r = ⊥ := by
  constructor
  · intro hbot; rw [eq_bot_iff]; intro α hα
    have hmem : (U : Matrix (Fin 2) (Fin 2) F) * α *
        ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = 0 := by
      have hm := (mem_lModule_conj_image_iff U S r α).mpr hα
      rwa [hbot, Ideal.mem_bot] at hm
    have hback := congrArg (fun X => ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * X *
      (U : Matrix (Fin 2) (Fin 2) F)) hmem
    simpa only [inv_conj_conj, zero_mul, mul_zero, Ideal.mem_bot] using hback
  · intro hbot; rw [eq_bot_iff]; intro β hβ
    rcases (lModule_conj U S r).subset hβ with ⟨α, hα, rfl⟩
    have hα0 : α = 0 := by simp only [SetLike.mem_coe] at hα; rwa [hbot, Ideal.mem_bot] at hα
    simp [hα0]

private lemma exists_vec_eq_lModule_of_ne_zero_of_det_eq_zero {A : Matrix (Fin 2) (Fin 2) F}
    {r : F} (hne : A - r • 1 ≠ 0) (hdet : (A - r • 1).det = 0) :
    ∃ v : Fin 2 → F, v ≠ 0 ∧ lModule {A} r = lModuleVec v := by
  let M : Matrix (Fin 2) (Fin 2) F := A - r • 1
  obtain ⟨i₀, j₀, hij⟩ : ∃ i₀ j₀ : Fin 2, M i₀ j₀ ≠ 0 := by
    by_contra! hz; exact hne (Matrix.ext hz)
  let v : Fin 2 → F := ![M 1 j₀, -M 0 j₀]
  have hv0 : v ≠ 0 := fun h0 => by
    rcases fin_two_cases i₀ with rfl | rfl
    · exact hij (by simpa [v] using congrFun h0 1)
    · exact hij (by simpa [v] using congrFun h0 0)
  have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 := by simpa [M, Matrix.det_fin_two] using hdet
  have hvM : v ᵥ* M = 0 := by
    ext k
    rcases fin_two_cases j₀ with rfl | rfl <;> rcases fin_two_cases k with rfl | rfl <;>
      simp only [v, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
    · ring
    · linear_combination -hdet'
    · linear_combination hdet'
    · ring
  refine ⟨v, hv0, ?_⟩
  ext α
  rw [mem_lModule_iff, mem_lModuleVec_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  constructor
  · intro hαM i
    have hi : (α i) ᵥ* M = 0 := funext fun k => by
      simpa [M, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using
        congrFun₂ hαM i k
    have hcol : α i 0 * M 0 j₀ + α i 1 * M 1 j₀ = 0 := by
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congrFun hi j₀
    rcases fin_two_cases i₀ with rfl | rfl
    · refine ⟨-α i 1 * (M 0 j₀)⁻¹, funext fun k => ?_⟩
      rcases fin_two_cases k with rfl | rfl <;>
        simp only [v, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        field_simp [hij]; linear_combination hcol
    · refine ⟨α i 0 * (M 1 j₀)⁻¹, funext fun k => ?_⟩
      rcases fin_two_cases k with rfl | rfl <;>
        simp only [v, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        field_simp [hij]; linear_combination hcol
  · intro hα; choose y hy using hα; ext i k
    have hk := congrFun hvM k
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at hk
    have hy0 := congrFun (hy i) 0
    have hy1 := congrFun (hy i) 1
    simp only [Pi.smul_apply, smul_eq_mul] at hy0 hy1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
    change α i 0 * M 0 k + α i 1 * M 1 k = 0; rw [hy0, hy1]; linear_combination y i * hk

/-- If `minpoly F A` has degree `2` and `X - C r` divides `minpoly F A`, then `L({A}, r)` is a
minimal left ideal of `M_2(F)` (`[Werner 2022, Lemma 6.3(1)]`). -/
theorem isAtom_lModule_singleton_of_dvd {m : F[X]} (hdeg : m.natDegree = 2) {r : F}
    (hdvd : X - C r ∣ m) {A : Matrix (Fin 2) (Fin 2) F} (hA : A ∈ minpolyClass F m) :
    IsAtom (lModule {A} r) := by
  have hmA : minpoly F A = m := mem_minpolyClass_iff.mp hA
  have hns : A ∉ Set.range (Matrix.scalar (Fin 2)) :=
    notMem_range_scalar_of_natDegree_minpoly_eq_two (hmA ▸ hdeg)
  have hne : A - r • (1 : Matrix (Fin 2) (Fin 2) F) ≠ 0 := by
    intro h0
    refine hns ⟨r, ?_⟩
    rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
    exact (sub_eq_zero.mp h0).symm
  have hdet : (A - r • (1 : Matrix (Fin 2) (Fin 2) F)).det = 0 := by
    rw [← eval_charpoly_fin_two, ← minpoly_eq_charpoly_of_notMem_range_scalar hns, hmA]
    obtain ⟨q, rfl⟩ := hdvd
    simp
  obtain ⟨v, hv0, hEq⟩ := exists_vec_eq_lModule_of_ne_zero_of_det_eq_zero hne hdet
  rw [hEq]
  exact isAtom_lModuleVec hv0

private lemma sqd_poly_monic (a b : F) : ((X - C a) * (X - C b)).Monic :=
  (monic_X_sub_C a).mul (monic_X_sub_C b)

private lemma sqd_poly_natDegree (a b : F) : ((X - C a) * (X - C b)).natDegree = 2 := by
  rw [natDegree_mul (monic_X_sub_C a).ne_zero (monic_X_sub_C b).ne_zero,
    natDegree_X_sub_C, natDegree_X_sub_C]

private lemma X_sub_C_dvd_sqd_poly {a b r : F} (hr : r = a ∨ r = b) :
    X - C r ∣ (X - C a) * (X - C b) := by
  rcases hr with rfl | rfl
  · exact dvd_mul_right _ _
  · rw [mul_comm]; exact dvd_mul_right _ _

/-- For `A ∈ C((X - a)(X - b))` and `r ∈ {a, b}`, the singleton `L`-module `L({A}, r)` is a
minimal left ideal (`[Werner 2022, Lemma 6.3(1)]`). -/
theorem isAtom_lModule_singleton {m : F[X]} {a b r : F}
    (hm : m = (X - C a) * (X - C b)) (hr : r = a ∨ r = b)
    {A : Matrix (Fin 2) (Fin 2) F} (hA : A ∈ minpolyClass F m) :
    IsAtom (lModule {A} r) := by
  subst hm
  exact isAtom_lModule_singleton_of_dvd (sqd_poly_natDegree a b) (X_sub_C_dvd_sqd_poly hr) hA

/-- Every matrix `A ∈ C((X - a)(X - b))` lies in both of its `B`-sets `B(A, a)` and `B(A, b)`
(`Definition \ref{Bubble def}`). -/
theorem self_mem_bubbleSet {m : F[X]} {a b : F} (hm : m = (X - C a) * (X - C b))
    {A : Matrix (Fin 2) (Fin 2) F} (hA : A ∈ minpolyClass F m) :
    A ∈ bubbleSet m A a ∧ A ∈ bubbleSet m A b := by
  have ha := isAtom_lModule_singleton hm (.inl rfl) hA
  have hb := isAtom_lModule_singleton hm (.inr rfl) hA
  simp only [mem_bubbleSet_iff, Set.pair_eq_singleton]
  exact ⟨⟨hA, ha.1⟩, ⟨hA, hb.1⟩⟩

end WernerSixThree

section LModuleLemTwo

variable {F : Type*} [Field F]

/-- Part 1 of `Lemma \ref{L-module lem 2}`: for `A ∈ C((X - a)(X - b))` and `r ∈ {a, b}`,
`L({A}, r)` equals `L_{[0, 1]}` or `L_{[1, λ]}` for some `λ : F`. -/
theorem lModule_singleton_eq_lModuleVec {m : F[X]} {a b r : F}
    (hm : m = (X - C a) * (X - C b)) (hr : r = a ∨ r = b)
    {A : Matrix (Fin 2) (Fin 2) F} (hA : A ∈ minpolyClass F m) :
    lModule {A} r = lModuleVec ![0, 1] ∨ ∃ lam : F, lModule {A} r = lModuleVec ![1, lam] :=
  exists_eq_lModuleVec_of_isAtom (isAtom_lModule_singleton hm hr hA)

/-- Part 2 of `Lemma \ref{L-module lem 2}`: `B(A, r)` consists of all matrices in `C(m)` with
the same singleton `L`-module at `r` as `A`. -/
theorem bubbleSet_eq_setOf_lModule_eq {m : F[X]} {a b r : F}
    (hm : m = (X - C a) * (X - C b)) (hr : r = a ∨ r = b)
    {A : Matrix (Fin 2) (Fin 2) F} (hA : A ∈ minpolyClass F m) :
    bubbleSet m A r = { B ∈ minpolyClass F m | lModule {B} r = lModule {A} r } := by
  have hAtA := isAtom_lModule_singleton hm hr hA
  ext B; simp only [mem_bubbleSet_iff, Set.mem_sep_iff]
  refine and_congr_right fun hB => ?_
  have hAtB := isAtom_lModule_singleton hm hr hB
  rw [Set.insert_eq, lModule_union]
  constructor
  · intro hne
    have hinfA := (hAtA.le_iff.mp inf_le_left).resolve_left hne
    have hinfB := (hAtB.le_iff.mp inf_le_right).resolve_left hne
    exact hinfB.symm.trans hinfA
  · intro heq; rw [heq, inf_idem]; exact hAtA.1

/-- Part 2 of `Lemma \ref{L-module lem 2}`: `B(A, r) = B(B, r)` iff `L({A}, r) = L({B}, r)`. -/
theorem bubbleSet_eq_iff {m : F[X]} {a b r : F}
    (hm : m = (X - C a) * (X - C b)) (hr : r = a ∨ r = b)
    {A B : Matrix (Fin 2) (Fin 2) F}
    (hA : A ∈ minpolyClass F m) (hB : B ∈ minpolyClass F m) :
    bubbleSet m A r = bubbleSet m B r ↔ lModule {A} r = lModule {B} r := by
  constructor
  · intro heq
    have hself : A ∈ bubbleSet m A r :=
      hr.elim (fun h => h ▸ (self_mem_bubbleSet hm hA).1)
        (fun h => h ▸ (self_mem_bubbleSet hm hA).2)
    rw [heq, bubbleSet_eq_setOf_lModule_eq hm hr hB] at hself; exact hself.2
  · intro heq
    rw [bubbleSet_eq_setOf_lModule_eq hm hr hA, bubbleSet_eq_setOf_lModule_eq hm hr hB, heq]

private lemma natDegree_C_mul_X_sub_scalar {α : Matrix (Fin 2) (Fin 2) F} (hα : α ≠ 0)
    (c : F) :
    (C α * (X - C (Matrix.scalar (Fin 2) c))).natDegree = 1 := by
  have heq : C α * (X - C (Matrix.scalar (Fin 2) c)) =
      scalarPoly (Fin 2) (X - C c) * C α := by
    have h1 : X - C (Matrix.scalar (Fin 2) c) = scalarPoly (Fin 2) (X - C c) := by
      rw [scalarPoly_sub, scalarPoly_X, scalarPoly_C]
    rw [h1]; exact (commute_scalarPoly (Fin 2) (X - C c) (C α)).eq.symm
  rw [heq, (scalarPoly_monic (Fin 2) (monic_X_sub_C c)).natDegree_mul' (C_ne_zero.mpr hα),
    scalarPoly_natDegree, natDegree_X_sub_C, natDegree_C]

/-- Part 3 of `Lemma \ref{L-module lem 2}`: every `B`-set `B(A, r)` is noncore. -/
theorem not_isCore_bubbleSet [Finite F] {m : F[X]} {a b r : F}
    (hm : m = (X - C a) * (X - C b)) (hr : r = a ∨ r = b)
    {A : Matrix (Fin 2) (Fin 2) F} (hA : A ∈ minpolyClass F m) :
    ¬ IsCore (bubbleSet m A r) := by
  have hAt := isAtom_lModule_singleton hm hr hA
  obtain ⟨α, hα, hα0⟩ := (Submodule.ne_bot_iff _).mp hAt.1
  have hne : (bubbleSet m A r).Nonempty :=
    ⟨A, hr.elim (fun h => h ▸ (self_mem_bubbleSet hm hA).1)
      (fun h => h ▸ (self_mem_bubbleSet hm hA).2)⟩
  rw [not_isCore_iff_exists_natDegree_eq_one (hm ▸ sqd_poly_monic a b)
    (hm ▸ sqd_poly_natDegree a b) (bubbleSet_subset_minpolyClass m A r) hne]
  refine ⟨C α * (X - C (Matrix.scalar (Fin 2) r)), ?_, natDegree_C_mul_X_sub_scalar hα0 r⟩
  rw [← mem_lModule_iff_nullIdeal, mem_lModule_iff]
  intro B hB
  rw [bubbleSet_eq_setOf_lModule_eq hm hr hA] at hB
  exact (mem_lModule_iff.mp (hB.2.symm ▸ hα)) B rfl

private lemma image_pair_conj (U : GL (Fin 2) F) (A C : Matrix (Fin 2) (Fin 2) F) :
    (fun X => (U : Matrix (Fin 2) (Fin 2) F) * X *
        ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) '' {A, C} =
      {(U : Matrix (Fin 2) (Fin 2) F) * A * ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F),
       (U : Matrix (Fin 2) (Fin 2) F) * C * ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)} := by
  ext X; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨Y, rfl | rfl, rfl⟩; exacts [.inl rfl, .inr rfl],
    by rintro (rfl | rfl); exacts [⟨A, .inl rfl, rfl⟩, ⟨C, .inr rfl, rfl⟩]⟩

/-- Part 4 of `Lemma \ref{L-module lem 2}` (forward conjugation):
`B(U A U⁻¹, r) = U B(A, r) U⁻¹`. -/
theorem bubbleSet_conj (m : F[X]) (A : Matrix (Fin 2) (Fin 2) F) (r : F)
    (U : GL (Fin 2) F) :
    bubbleSet m ((U : Matrix (Fin 2) (Fin 2) F) * A *
        ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) r =
      (fun B => (U : Matrix (Fin 2) (Fin 2) F) * B *
        ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) '' bubbleSet m A r := by
  ext B; simp only [mem_bubbleSet_iff, Set.mem_image]
  constructor
  · rintro ⟨hB, hne⟩
    let C := ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * B * (U : Matrix (Fin 2) (Fin 2) F)
    have hBC := conj_inv_conj U B
    refine ⟨C, ⟨?_, ?_⟩, hBC⟩
    · rw [← hBC, mem_minpolyClass_iff, minpoly_conj] at hB; exact mem_minpolyClass_iff.mpr hB
    · rw [← hBC, ← image_pair_conj, ne_eq, lModule_conj_eq_bot_iff] at hne; exact hne
  · rintro ⟨C, ⟨hC, hne⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mem_minpolyClass_iff, minpoly_conj]; exact mem_minpolyClass_iff.mp hC
    · rw [← image_pair_conj, ne_eq, lModule_conj_eq_bot_iff]; exact hne

/-- Part 4 of `Lemma \ref{L-module lem 2}` (`U⁻¹` form):
`B(U⁻¹ A U, r) = U⁻¹ B(A, r) U`. -/
theorem bubbleSet_inv_conj (m : F[X]) (A : Matrix (Fin 2) (Fin 2) F) (r : F)
    (U : GL (Fin 2) F) :
    bubbleSet m (((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * A *
        (U : Matrix (Fin 2) (Fin 2) F)) r =
      (fun B => ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * B *
        (U : Matrix (Fin 2) (Fin 2) F)) '' bubbleSet m A r := by
  simpa [inv_inv] using bubbleSet_conj m A r U⁻¹

end LModuleLemTwo

end Papers.arxiv_2405_04106
