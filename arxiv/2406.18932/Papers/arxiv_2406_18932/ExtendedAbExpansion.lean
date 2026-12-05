module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Stump, "Chow and augmented Chow polynomials as evaluations of Poincaré-extended
ab-indices", arXiv:2406.18932 (2025-10-20 revision), https://arxiv.org/abs/2406.18932. Original
paper copyright (c) 2024-2025 Christian Stump, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2406_18932.ExtendedAbIndex

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Combinatorial Expansion of the Poincaré-Extended `ab`-Index (`Theorem 2.4` and `Corollary 2.5`)

This module proves the combinatorial expansion of the Poincaré-extended `ab`-index
$\mathrm{ex}\Psi_P(y, \mathbf{a}, \mathbf{b})$ over maximal chains of any finite bounded
$\mathbb{N}$-graded poset equipped with an $R$-labeling (`Theorem 2.4`), together with the
ordinary `ab`-index specialization at $y = 0$, the $\omega$-substitution formula
$\mathrm{ex}\Psi_P = \omega(\Psi_P)$ (`Corollary 2.5`), and coefficient nonnegativity for
$\mathrm{ex}\Psi_P$, $\mathrm{ex}\widetilde{\Psi}_P$, and
$\mathbf{b} \cdot \mathrm{ex}\widetilde{\Psi}_P$.

## Main declarations

- `Papers.«arxiv-2406.18932».extPsi_eq_sum_statMon`: **Theorem 2.4**
  (`\label{thm:combinatorial-interp}`), expressing `extPsi P` as
  `∑ F, ∑ E, (X ^ E.card) • statMon F lam E`.
- `Papers.«arxiv-2406.18932».abIndex_eq_sum_statMon_empty`: `y = 0` specialization expressing
  `abIndex P` as `∑ F, statMon F lam ∅`.
- `Papers.«arxiv-2406.18932».extPsi_eq_omegaSub_abIndex`: **Corollary 2.5**
  (`\label{thm:refinement-of-ber}`), showing `extPsi P = omegaSub (abIndex P)`.
- `Papers.«arxiv-2406.18932».abWordCoeff_extPsi_nonneg`,
  `Papers.«arxiv-2406.18932».abWordCoeff_extPsiIota_nonneg`,
  `Papers.«arxiv-2406.18932».abWordCoeff_varB_mul_extPsiIota_nonneg`: nonnegativity of all word
  coefficient polynomials in `extPsi P`, `extPsiIota P`, and `varB * extPsiIota P`.

## Source correspondence

In `24-06_Stu.tex` (`\label{sec:abindex}`):

- Theorem 2.4 (`\label{thm:combinatorial-interp}`, lines 392--398): `extPsi_eq_sum_statMon`.
- Display `\eqref{eq:abindexeval}` (line 403): `abIndex_eq_sum_statMon_empty`.
- Corollary 2.5 (`\label{thm:refinement-of-ber}`, lines 405--422):
  `extPsi_eq_omegaSub_abIndex`, `abWordCoeff_extPsi_nonneg`, `abWordCoeff_extPsiIota_nonneg`,
  `abWordCoeff_varB_mul_extPsiIota_nonneg`.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2406_18932

/-! ### 1. Boolean Monomials, Chain Splicing, and Interval Validity -/

section Helpers

private noncomputable def boolProd (n : ℕ) (p : ℕ → Bool) : AbAlgebra :=
  ((List.range n).map fun i ↦ if p i then varA else varB).prod

private lemma boolProd_eq_sum_wtSet (n : ℕ) (p : ℕ → Bool) :
    boolProd n p =
      ∑ S ∈ (Finset.range n).powerset with (∀ i < n, p i = false → i ∈ S), wtSet n S := by
  induction n with
  | zero => simp [boolProd]
  | succ n ih =>
    let P₀ := (Finset.range n).powerset.filter fun S ↦ ∀ i < n, p i = false → i ∈ S
    have memP₀ : ∀ {S}, S ∈ P₀ → n ∉ S := fun {S} hS hn ↦ by
      simpa using Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hn
    have hdisj : Disjoint P₀ (P₀.image (insert n)) := Finset.disjoint_left.mpr fun S hS hS' ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hS'; exact memP₀ hS (Finset.mem_insert_self _ _)
    have hinj : ∀ S₁ ∈ P₀, ∀ S₂ ∈ P₀, insert n S₁ = insert n S₂ → S₁ = S₂ := fun S₁ h₁ S₂ h₂ h ↦ by
      rw [← Finset.erase_insert (memP₀ h₁), h, Finset.erase_insert (memP₀ h₂)]
    have hstep : boolProd (n + 1) p = boolProd n p * (if p n then varA else varB) := by
      rw [boolProd, boolProd, List.range_succ, List.map_append, List.prod_append,
        List.map_singleton, List.prod_singleton]
    have hsum1 : (∑ S ∈ P₀, wtSet (n + 1) S) = boolProd n p * (varA - varB) := by
      rw [ih, Finset.sum_mul]
      exact Finset.sum_congr rfl fun S hS ↦ by rw [wtSet_succ_right]; simp [memP₀ hS]
    have hsum2 : (∑ S ∈ P₀.image (insert n), wtSet (n + 1) S) = boolProd n p * varB := by
      rw [Finset.sum_image hinj, ih, Finset.sum_mul]
      exact Finset.sum_congr rfl fun S _ ↦ by rw [wtSet_succ_right, wtSet_insert_eq]; simp
    have erase_memP₀ : ∀ {S}, S ⊆ Finset.range (n + 1) →
        (∀ i < n + 1, p i = false → i ∈ S) → S.erase n ∈ P₀ := fun hSr hSp ↦
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun x hx ↦
        Finset.mem_range.mpr (lt_of_le_of_ne (Nat.lt_succ_iff.mp
          (Finset.mem_range.mp (hSr (Finset.erase_subset _ _ hx)))) (Finset.ne_of_mem_erase hx)),
        fun i hi hpi ↦ Finset.mem_erase.mpr ⟨by omega, hSp i (Nat.lt_succ_of_lt hi) hpi⟩⟩
    by_cases hpn : p n = true
    · have hfilt : (Finset.range (n + 1)).powerset.filter
          (fun S ↦ ∀ i < n + 1, p i = false → i ∈ S) = P₀ ∪ P₀.image (insert n) := by
        ext S
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
        refine ⟨fun ⟨hSr, hSp⟩ ↦ if hnS : n ∈ S then
            Or.inr ⟨S.erase n, erase_memP₀ hSr hSp, Finset.insert_erase hnS⟩
          else Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun x hx ↦
            Finset.mem_range.mpr (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hSr hx)))
              fun h ↦ hnS (h ▸ hx)), fun i hi hpi ↦ hSp i (Nat.lt_succ_of_lt hi) hpi⟩), ?_⟩
        rintro (hS | ⟨S', hS', rfl⟩)
        · obtain ⟨hSr, hSp⟩ := Finset.mem_filter.mp hS
          exact ⟨(Finset.mem_powerset.mp hSr).trans (Finset.range_mono (Nat.le_succ n)),
            fun i hi hpi ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (fun h ↦ hSp i h hpi)
              (fun h ↦ by simp [h, hpn] at hpi)⟩
        · obtain ⟨hSr, hSp⟩ := Finset.mem_filter.mp hS'
          exact ⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self n),
              (Finset.mem_powerset.mp hSr).trans (Finset.range_mono (Nat.le_succ n))⟩,
            fun i hi hpi ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim
              (fun h ↦ Finset.mem_insert_of_mem (hSp i h hpi)) (fun h ↦ by simp [h, hpn] at hpi)⟩
      rw [hfilt, Finset.sum_union hdisj, hsum1, hsum2, hstep]
      simp only [hpn, ↓reduceIte]; rw [← mul_add, sub_add_cancel]
    · have hpn' : p n = false := Bool.eq_false_of_not_eq_true hpn
      have hfilt : (Finset.range (n + 1)).powerset.filter
          (fun S ↦ ∀ i < n + 1, p i = false → i ∈ S) = P₀.image (insert n) := by
        ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
        refine ⟨fun ⟨hSr, hSp⟩ ↦ ⟨S.erase n, erase_memP₀ hSr hSp,
            Finset.insert_erase (hSp n (Nat.lt_succ_self n) hpn')⟩, ?_⟩
        rintro ⟨S', hS', rfl⟩
        obtain ⟨hSr, hSp⟩ := Finset.mem_filter.mp hS'
        exact ⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self n),
            (Finset.mem_powerset.mp hSr).trans (Finset.range_mono (Nat.le_succ n))⟩,
          fun i hi hpi ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim
            (fun h ↦ Finset.mem_insert_of_mem (hSp i h hpi))
            (fun h ↦ h ▸ Finset.mem_insert_self _ _)⟩
      rw [hfilt, hsum2, hstep]; simp only [hpn', Bool.false_eq_true, ↓reduceIte]

private lemma edgeLabel_eq_of_eq {P : Type*} [PartialOrder P] (lam : EdgeLabeling P)
    {u₁ u₂ v₁ v₂ : P} (hu : u₁ = u₂) (hv : v₁ = v₂) (h₁ : u₁ ⋖ v₁) (h₂ : u₂ ⋖ v₂) :
    lam h₁ = lam h₂ := by
  subst hu hv; rfl

private lemma eq_of_le_of_grade_eq {P : Type*} [PartialOrder P] [GradeOrder ℕ P] {x y : P}
    (hxy : x ≤ y) (hg : grade ℕ x = grade ℕ y) : x = y :=
  hxy.eq_or_lt.elim id fun hlt ↦ absurd hg (grade_strictMono hlt).ne

private def spliceChain {P : Type*} [PartialOrder P] [GradeOrder ℕ P] {u x v : P}
    (hux : u ≤ x) (hxv : x ≤ v) (c₁ : IntervalMaxChain P u x) (c₂ : IntervalMaxChain P x v) :
    IntervalMaxChain P u v :=
  have hgu := grade_mono (𝕆 := ℕ) hux; have hgv := grade_mono (𝕆 := ℕ) hxv
  ⟨fun i ↦ if hi : i.1 ≤ grade ℕ x - grade ℕ u then c₁.1 ⟨i.1, Nat.lt_succ_of_le hi⟩
    else c₂.1 ⟨i.1 - (grade ℕ x - grade ℕ u), by omega⟩,
   by simp,
   by
     dsimp only; split_ifs with hdk
     · have h1 : (⟨grade ℕ v - grade ℕ u, Nat.lt_succ_of_le hdk⟩ :
           Fin (grade ℕ x - grade ℕ u + 1)) = ⟨grade ℕ x - grade ℕ u, Nat.lt_succ_self _⟩ :=
         Fin.ext (by dsimp only; omega)
       exact (congrArg c₁.1 h1).trans (c₁.apply_last.trans (eq_of_le_of_grade_eq hxv (by omega)))
     · have h2 : (⟨grade ℕ v - grade ℕ u - (grade ℕ x - grade ℕ u), by omega⟩ :
           Fin (grade ℕ v - grade ℕ x + 1)) = ⟨grade ℕ v - grade ℕ x, Nat.lt_succ_self _⟩ :=
         Fin.ext (by dsimp only; omega)
       exact (congrArg c₂.1 h2).trans c₂.apply_last,
   fun ⟨m, hm⟩ ↦ by
     dsimp only [Fin.castSucc_mk, Fin.succ_mk]; split_ifs with h1 h2 h3
     · exact c₁.covBy ⟨m, by omega⟩
     · have h1e : (⟨m, Nat.lt_succ_of_le h1⟩ : Fin (grade ℕ x - grade ℕ u + 1)) =
           ⟨grade ℕ x - grade ℕ u, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp only; omega)
       have h2e : (⟨m + 1 - (grade ℕ x - grade ℕ u), by omega⟩ :
           Fin (grade ℕ v - grade ℕ x + 1)) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
       have hcov := c₂.covBy ⟨0, by omega⟩
       rw [congrArg c₁.1 h1e, c₁.apply_last, congrArg c₂.1 h2e]
       simpa [c₂.apply_zero] using hcov
     · exfalso; omega
     · have hcov := c₂.covBy ⟨m - (grade ℕ x - grade ℕ u), by omega⟩
       have h1e : (⟨m + 1 - (grade ℕ x - grade ℕ u), by omega⟩ :
           Fin (grade ℕ v - grade ℕ x + 1)) = ⟨m - (grade ℕ x - grade ℕ u) + 1, by omega⟩ :=
         Fin.ext (by dsimp only; omega)
       simpa [Fin.castSucc_mk, Fin.succ_mk, congrArg c₂.1 h1e] using hcov⟩

private lemma spliceChain_apply_le {P : Type*} [PartialOrder P] [GradeOrder ℕ P] {u x v : P}
    (hux : u ≤ x) (hxv : x ≤ v) (c₁ : IntervalMaxChain P u x) (c₂ : IntervalMaxChain P x v)
    (i : Fin (grade ℕ v - grade ℕ u + 1)) (hi : i.1 ≤ grade ℕ x - grade ℕ u) :
    (spliceChain hux hxv c₁ c₂).1 i = c₁.1 ⟨i.1, Nat.lt_succ_of_le hi⟩ :=
  dite_eq_left hi

private lemma spliceChain_apply_ge {P : Type*} [PartialOrder P] [GradeOrder ℕ P] {u x v : P}
    (hux : u ≤ x) (hxv : x ≤ v) (c₁ : IntervalMaxChain P u x) (c₂ : IntervalMaxChain P x v)
    (i : Fin (grade ℕ v - grade ℕ u + 1)) (hi : grade ℕ x - grade ℕ u ≤ i.1)
    (hbd : i.1 - (grade ℕ x - grade ℕ u) < grade ℕ v - grade ℕ x + 1) :
    (spliceChain hux hxv c₁ c₂).1 i = c₂.1 ⟨i.1 - (grade ℕ x - grade ℕ u), hbd⟩ := by
  dsimp only [spliceChain]; split_ifs with hle
  · have h1 : (⟨i.1, Nat.lt_succ_of_le hle⟩ : Fin (grade ℕ x - grade ℕ u + 1)) =
        ⟨grade ℕ x - grade ℕ u, Nat.lt_succ_self _⟩ := Fin.ext (le_antisymm hle hi)
    have h2 : (⟨i.1 - (grade ℕ x - grade ℕ u), hbd⟩ : Fin (grade ℕ v - grade ℕ x + 1)) = 0 :=
      Fin.ext (Nat.sub_eq_zero_of_le hle)
    rw [congrArg c₁.1 h1, congrArg c₂.1 h2, c₁.apply_last, c₂.apply_zero]
  · rfl

private lemma spliceChain_edgeLabel_lt {P : Type*} [PartialOrder P] [GradeOrder ℕ P] {u x v : P}
    (hux : u ≤ x) (hxv : x ≤ v) (c₁ : IntervalMaxChain P u x) (c₂ : IntervalMaxChain P x v)
    (lam : EdgeLabeling P) {j : ℕ} (hj : j < grade ℕ x - grade ℕ u)
    (hjv : j < grade ℕ v - grade ℕ u) :
    (spliceChain hux hxv c₁ c₂).edgeLabel lam ⟨j, hjv⟩ = c₁.edgeLabel lam ⟨j, hj⟩ := by
  rw [IntervalMaxChain.edgeLabel_def, IntervalMaxChain.edgeLabel_def]
  exact edgeLabel_eq_of_eq lam
    (spliceChain_apply_le hux hxv c₁ c₂ ⟨j, Nat.lt_succ_of_lt hjv⟩ hj.le)
    (spliceChain_apply_le hux hxv c₁ c₂ ⟨j + 1, Nat.succ_lt_succ hjv⟩ hj) _ _

private lemma spliceChain_edgeLabel_ge {P : Type*} [PartialOrder P] [GradeOrder ℕ P] {u x v : P}
    (hux : u ≤ x) (hxv : x ≤ v) (c₁ : IntervalMaxChain P u x) (c₂ : IntervalMaxChain P x v)
    (lam : EdgeLabeling P) {j : ℕ} (hj : grade ℕ x - grade ℕ u ≤ j)
    (hjv : j < grade ℕ v - grade ℕ u) (hjm : j - (grade ℕ x - grade ℕ u) < grade ℕ v - grade ℕ x) :
    (spliceChain hux hxv c₁ c₂).edgeLabel lam ⟨j, hjv⟩ =
      c₂.edgeLabel lam ⟨j - (grade ℕ x - grade ℕ u), hjm⟩ := by
  have hgu := grade_mono (𝕆 := ℕ) hux; have hgv := grade_mono (𝕆 := ℕ) hxv
  rw [IntervalMaxChain.edgeLabel_def, IntervalMaxChain.edgeLabel_def]
  have h1 := spliceChain_apply_ge hux hxv c₁ c₂
    ⟨j, Nat.lt_succ_of_lt hjv⟩ hj (Nat.lt_succ_of_lt hjm)
  have h2 := spliceChain_apply_ge hux hxv c₁ c₂ ⟨j + 1, Nat.succ_lt_succ hjv⟩
    (hj.trans (Nat.le_succ j)) (by omega)
  have hidx : (⟨j + 1 - (grade ℕ x - grade ℕ u), by omega⟩ : Fin (grade ℕ v - grade ℕ x + 1)) =
      ⟨j - (grade ℕ x - grade ℕ u) + 1, Nat.succ_lt_succ hjm⟩ := Fin.ext (by dsimp only; omega)
  exact edgeLabel_eq_of_eq lam h1 (h2.trans (congrArg c₂.1 hidx)) _ _

private def prefixChain {P : Type*} [PartialOrder P] [GradeOrder ℕ P] {u v : P}
    (c : IntervalMaxChain P u v) (k : Fin (grade ℕ v - grade ℕ u + 1)) :
    IntervalMaxChain P u (c.1 k) :=
  have hk : grade ℕ (c.1 k) - grade ℕ u = k.1 := by rw [c.grade_apply]; omega
  ⟨fun i ↦ c.1 ⟨i.1, by omega⟩, by simp, congrArg c.1 (Fin.ext hk), fun i ↦ c.covBy ⟨i.1, by omega⟩⟩

private lemma prefixChain_edgeLabel {P : Type*} [PartialOrder P] [GradeOrder ℕ P] {u v : P}
    (c : IntervalMaxChain P u v) (k : Fin (grade ℕ v - grade ℕ u + 1)) (lam : EdgeLabeling P)
    (i : Fin (grade ℕ (c.1 k) - grade ℕ u)) :
    (prefixChain c k).edgeLabel lam i =
      c.edgeLabel lam ⟨i.1, by have := c.grade_apply k; omega⟩ := by
  rw [IntervalMaxChain.edgeLabel_def, IntervalMaxChain.edgeLabel_def]; rfl

private def suffixChain {P : Type*} [PartialOrder P] [GradeOrder ℕ P] {u v : P}
    (c : IntervalMaxChain P u v) (k : Fin (grade ℕ v - grade ℕ u + 1)) :
    IntervalMaxChain P (c.1 k) v :=
  have hgv := grade_mono (𝕆 := ℕ) c.le; have hgc := c.grade_apply k
  ⟨fun i ↦ c.1 ⟨k.1 + i.1, by omega⟩, congrArg c.1 (Fin.ext (Nat.add_zero k.1)),
   (congrArg c.1 (Fin.ext (by dsimp only; omega))).trans c.apply_last,
   fun i ↦ by
     have hcov := c.covBy ⟨k.1 + i.1, by omega⟩
     have hidx : (⟨k.1 + (i.1 + 1), by omega⟩ : Fin (grade ℕ v - grade ℕ u + 1)) =
         ⟨k.1 + i.1 + 1, by omega⟩ := Fin.ext (Nat.add_assoc k.1 i.1 1).symm
     simpa [Fin.castSucc_mk, Fin.succ_mk, congrArg c.1 hidx] using hcov⟩

private lemma suffixChain_edgeLabel {P : Type*} [PartialOrder P] [GradeOrder ℕ P] {u v : P}
    (c : IntervalMaxChain P u v) (k : Fin (grade ℕ v - grade ℕ u + 1)) (lam : EdgeLabeling P)
    (i : Fin (grade ℕ v - grade ℕ (c.1 k))) :
    (suffixChain c k).edgeLabel lam i =
      c.edgeLabel lam ⟨k.1 + i.1, by
        have := c.grade_apply k; have := grade_mono (𝕆 := ℕ) c.le; omega⟩ := by
  have hgv := grade_mono (𝕆 := ℕ) c.le; have hgc := c.grade_apply k
  rw [IntervalMaxChain.edgeLabel_def, IntervalMaxChain.edgeLabel_def]
  have hidx : (⟨k.1 + (i.1 + 1), by omega⟩ : Fin (grade ℕ v - grade ℕ u + 1)) =
      ⟨k.1 + i.1 + 1, by omega⟩ := Fin.ext (Nat.add_assoc k.1 i.1 1).symm
  exact edgeLabel_eq_of_eq lam rfl (congrArg c.1 hidx) _ _

private lemma splice_prefix_suffix {P : Type*} [PartialOrder P] [GradeOrder ℕ P] {u v : P}
    (c : IntervalMaxChain P u v) (k : Fin (grade ℕ v - grade ℕ u + 1)) :
    spliceChain (c.mem_Icc k).1 (c.mem_Icc k).2 (prefixChain c k) (suffixChain c k) = c := by
  ext ⟨i, hi⟩
  have hk : grade ℕ (c.1 k) - grade ℕ u = k.1 := by rw [c.grade_apply]; omega
  by_cases hik : i ≤ k.1
  · exact spliceChain_apply_le _ _ _ _ ⟨i, hi⟩ (hk ▸ hik)
  · have hgv := grade_mono (𝕆 := ℕ) c.le; have := c.grade_apply k
    exact (spliceChain_apply_ge (c.mem_Icc k).1 (c.mem_Icc k).2 (prefixChain c k) (suffixChain c k)
      ⟨i, hi⟩ (by dsimp only; omega) (by omega)).trans
        (congrArg c.1 (Fin.ext (by dsimp only; omega)))

private def pairCond (a b : ℕ) : Bool → Bool → Prop
  | false, false => a ≤ b
  | false, true  => False
  | true,  false => True
  | true,  true  => b < a

private instance instDecidablePairCond (a b : ℕ) (x y : Bool) : Decidable (pairCond a b x y) := by
  cases x <;> cases y <;> dsimp [pairCond] <;> infer_instance

private def intervalValid {P : Type*} [PartialOrder P] [GradeOrder ℕ P] {u v : P}
    (lam : EdgeLabeling P) (S : Finset ℕ) (c : IntervalMaxChain P u v) (E : Finset ℕ) : Prop :=
  ∀ i : Fin (grade ℕ v - grade ℕ u), 0 < i.1 → i.1 ∉ S →
    pairCond (c.edgeLabel lam ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) i.2⟩)
      (c.edgeLabel lam i) (decide (i.1 ∈ E)) (decide (i.1 + 1 ∈ E))

private lemma intervalValid_empty_iff {P : Type*} [PartialOrder P] [GradeOrder ℕ P] {u v : P}
    (lam : EdgeLabeling P) (c : IntervalMaxChain P u v) {E : Finset ℕ}
    (hE : E ⊆ Finset.Icc 1 (grade ℕ v - grade ℕ u)) :
    intervalValid lam ∅ c E ↔
      ∃ s : Fin (grade ℕ v - grade ℕ u + 1), E = Finset.Icc 1 s.1 ∧
        (prefixChain c s).IsStrictlyDec lam ∧ (suffixChain c s).IsWeaklyInc lam := by
  let d := grade ℕ v - grade ℕ u
  have hgc : grade ℕ u ≤ grade ℕ v := grade_mono (𝕆 := ℕ) c.le
  constructor
  · intro hv
    have hdown : ∀ k, ∀ j ∈ E, 1 ≤ j - k → j - k ∈ E := fun k ↦ by
      induction k with
      | zero => intro j hj _; simpa using hj
      | succ k ih =>
        intro j hj hjk
        have hmem := ih j hj (by omega); have hjd := (Finset.mem_Icc.mp (hE hj)).2
        have hstep := hv ⟨j - (k + 1), by omega⟩ hjk (notMem_empty _)
        have hsucc : j - (k + 1) + 1 ∈ E := by rwa [show j - (k + 1) + 1 = j - k by omega]
        by_contra hnot; simp [hnot, hsucc, pairCond] at hstep
    have hsub : E ⊆ Finset.Icc 1 E.card := fun j hj ↦ by
      have hj1 := (Finset.mem_Icc.mp (hE hj)).1
      have hc := Finset.card_le_card (show Finset.Icc 1 j ⊆ E from fun x hx ↦ by
        obtain ⟨hx1, hxj⟩ := Finset.mem_Icc.mp hx
        simpa [show j - (j - x) = x by omega] using hdown (j - x) j hj (by omega))
      rw [Nat.card_Icc] at hc; exact Finset.mem_Icc.mpr ⟨hj1, by omega⟩
    let m := E.card
    have hcard_le : m ≤ d := by simpa [Nat.card_Icc] using Finset.card_le_card hE
    have hEeq : E = Finset.Icc 1 m :=
      Finset.eq_of_subset_of_card_le hsub (by simp [m, Nat.card_Icc])
    let s : Fin (d + 1) := ⟨m, Nat.lt_succ_of_le hcard_le⟩
    have hgs : grade ℕ (c.1 s) - grade ℕ u = m := by rw [c.grade_apply s]; dsimp only [s]; omega
    have hgv : grade ℕ v - grade ℕ (c.1 s) = d - m := by
      rw [c.grade_apply s]; dsimp only [d, s]; omega
    refine ⟨s, hEeq, ?_, ?_⟩
    · rw [IntervalMaxChain.isStrictlyDec_iff_adj]; rintro ⟨i, hi⟩
      have hp := hv ⟨i + 1, by omega⟩ (Nat.succ_pos _) (notMem_empty _)
      have h1 : i + 1 ∈ E := hEeq ▸ Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h2 : i + 1 + 1 ∈ E := hEeq ▸ Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp only [h1, h2, decide_true, pairCond] at hp; simpa [prefixChain_edgeLabel] using hp
    · rw [IntervalMaxChain.isWeaklyInc_iff_adj]; rintro ⟨i, hi⟩
      have hp := hv ⟨m + i + 1, by omega⟩ (Nat.succ_pos _) (notMem_empty _)
      have h1 : m + i + 1 ∉ E := by rw [hEeq, Finset.mem_Icc]; omega
      have h2 : m + i + 1 + 1 ∉ E := by rw [hEeq, Finset.mem_Icc]; omega
      simp only [h1, h2, decide_false, pairCond] at hp
      rw [suffixChain_edgeLabel, suffixChain_edgeLabel]; exact hp
  · rintro ⟨s, rfl, hdec, hinc⟩ ⟨i, hi⟩ hi0 _
    dsimp only at hi0
    rw [IntervalMaxChain.isStrictlyDec_iff_adj] at hdec
    rw [IntervalMaxChain.isWeaklyInc_iff_adj] at hinc
    have hgs : grade ℕ (c.1 s) - grade ℕ u = s.1 := by rw [c.grade_apply]; omega
    have hgv : grade ℕ v - grade ℕ (c.1 s) = d - s.1 := by rw [c.grade_apply]; dsimp only [d]; omega
    by_cases his : i + 1 ≤ s.1
    · have h1 : i ∈ Finset.Icc 1 s.1 := Finset.mem_Icc.mpr ⟨hi0, by omega⟩
      have h2 : i + 1 ∈ Finset.Icc 1 s.1 := Finset.mem_Icc.mpr ⟨by omega, his⟩
      simp only [h1, h2, decide_true, pairCond]
      have hd := hdec ⟨i - 1, by rw [hgs]; omega⟩
      rw [prefixChain_edgeLabel, prefixChain_edgeLabel] at hd
      simpa [show i - 1 + 1 = i by omega] using hd
    · by_cases hieq : i = s.1
      · simp [Finset.mem_Icc.mpr ⟨hi0, hieq.le⟩, show i + 1 ∉ Finset.Icc 1 s.1 by
          rw [Finset.mem_Icc]; omega, pairCond]
      · have h1 : i ∉ Finset.Icc 1 s.1 := by rw [Finset.mem_Icc]; omega
        have h2 : i + 1 ∉ Finset.Icc 1 s.1 := by rw [Finset.mem_Icc]; omega
        simp only [h1, h2, decide_false, pairCond]
        have hw := hinc ⟨i - 1 - s.1, by rw [hgv]; omega⟩
        rw [suffixChain_edgeLabel, suffixChain_edgeLabel] at hw
        have h1e : (⟨s.1 + (i - 1 - s.1), by have := c.grade_apply s; dsimp only [d]; omega⟩ :
            Fin d) = ⟨i - 1, Nat.lt_of_le_of_lt (Nat.sub_le i 1) hi⟩ := Fin.ext (by dsimp; omega)
        have h2e : (⟨s.1 + (i - 1 - s.1 + 1), by have := c.grade_apply s; dsimp only [d]; omega⟩ :
            Fin d) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega)
        rwa [h1e, h2e] at hw

private noncomputable instance instDecidableIntervalValid {P : Type*} [PartialOrder P]
    [GradeOrder ℕ P] {u v : P} (lam : EdgeLabeling P) (S : Finset ℕ)
    (c : IntervalMaxChain P u v) : DecidablePred (intervalValid lam S c) := fun _ ↦ by
  classical dsimp only [intervalValid]; infer_instance

private lemma sum_intervalValid_empty {P : Type*} [PartialOrder P] [Finite P] [GradeOrder ℕ P]
    {lam : EdgeLabeling P} (hlam : IsRLabeling P lam) {u v : P} (_huv : u ≤ v)
    [instFT : Fintype (IntervalMaxChain P u v)] :
    (∑ c : IntervalMaxChain P u v,
      ∑ E ∈ (Finset.Icc 1 (grade ℕ v - grade ℕ u)).powerset with intervalValid lam ∅ c E,
        (X : ℤ[X]) ^ E.card) = intervalPoin u v := by
  let instLF : LocallyFiniteOrder P := LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _
  let _ := instLF
  let d := grade ℕ v - grade ℕ u
  classical
  have hinner : ∀ c : IntervalMaxChain P u v,
      (∑ E ∈ (Finset.Icc 1 d).powerset with intervalValid lam ∅ c E, (X : ℤ[X]) ^ E.card) =
        ∑ s : Fin (d + 1),
          if (prefixChain c s).IsStrictlyDec lam ∧ (suffixChain c s).IsWeaklyInc lam
          then (X : ℤ[X]) ^ s.1 else 0 := fun c ↦ by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun E hE ↦ ⟨E.card, by
        have := Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1)
        simp only [Nat.card_Icc] at this; omega⟩)
      (fun s _ ↦ Finset.Icc 1 s.1) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro E hE
      obtain ⟨hEp, hEv⟩ := Finset.mem_filter.mp hE
      obtain ⟨s, hsE, hdec, hinc⟩ :=
        (intervalValid_empty_iff lam c (Finset.mem_powerset.mp hEp)).mp hEv
      have hsc : E.card = s.1 := by simpa [Nat.card_Icc] using congrArg Finset.card hsE
      rw [show (⟨E.card, by have := s.2; omega⟩ : Fin (d + 1)) = s from Fin.ext hsc]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdec, hinc⟩
    · intro s hs
      obtain ⟨_, hdec, hinc⟩ := Finset.mem_filter.mp hs
      have hsub : Finset.Icc 1 s.1 ⊆ Finset.Icc 1 d := Finset.Icc_subset_Icc_right (by omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub,
        (intervalValid_empty_iff lam c hsub).mpr ⟨s, rfl, hdec, hinc⟩⟩
    · intro E hE
      obtain ⟨hEp, hEv⟩ := Finset.mem_filter.mp hE
      obtain ⟨s, hsE, _⟩ := (intervalValid_empty_iff lam c (Finset.mem_powerset.mp hEp)).mp hEv
      have hsc : E.card = s.1 := by simpa [Nat.card_Icc] using congrArg Finset.card hsE
      exact (hsE.trans (congrArg (Finset.Icc 1) hsc.symm)).symm
    · intro s _; ext; simp [Nat.card_Icc]
  rw [Finset.sum_congr rfl fun c _ ↦ by convert hinner c]
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  let _ : ∀ x : P, Fintype (IntervalMaxChain P u x) := fun _ ↦ Fintype.ofFinite _
  have hbij :
      (∑ p ∈ (Finset.univ : Finset (IntervalMaxChain P u v × Fin (d + 1))).filter (fun p ↦
            (prefixChain p.1 p.2).IsStrictlyDec lam ∧ (suffixChain p.1 p.2).IsWeaklyInc lam),
          (X : ℤ[X]) ^ p.2.1) =
        ∑ q ∈ (Finset.Icc u v).sigma
            (fun x ↦ Finset.univ.filter fun c₁ : IntervalMaxChain P u x ↦ c₁.IsStrictlyDec lam),
          (X : ℤ[X]) ^ (grade ℕ q.1 - grade ℕ u) := by
    refine Finset.sum_bij' (fun p _ ↦ ⟨p.1.1 p.2, prefixChain p.1 p.2⟩)
      (fun q hq ↦
        let hx := Finset.mem_Icc.mp (Finset.mem_sigma.mp hq).1
        (spliceChain hx.1 hx.2 q.2 (isRLabeling_def.mp hlam hx.2).choose,
          ⟨grade ℕ q.1 - grade ℕ u, by
            have := grade_mono (𝕆 := ℕ) hx.1; have := grade_mono (𝕆 := ℕ) hx.2; omega⟩))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr (p.1.mem_Icc p.2),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩⟩
    · intro q hq
      have hx := Finset.mem_Icc.mp (Finset.mem_sigma.mp hq).1
      have hdec := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2
      have hgu := grade_mono (𝕆 := ℕ) hx.1; have hgv := grade_mono (𝕆 := ℕ) hx.2
      let s : Fin (d + 1) := ⟨grade ℕ q.1 - grade ℕ u, by omega⟩
      let c := spliceChain hx.1 hx.2 q.2 (isRLabeling_def.mp hlam hx.2).choose
      have hs_eq : c.1 s = q.1 :=
        (spliceChain_apply_le hx.1 hx.2 _ _ s le_rfl).trans q.2.apply_last
      have hpref : (prefixChain c s).IsStrictlyDec lam := by
        rw [IntervalMaxChain.isStrictlyDec_iff_adj]; rintro ⟨i, hi⟩
        rw [hs_eq] at hi
        rw [prefixChain_edgeLabel, prefixChain_edgeLabel,
          spliceChain_edgeLabel_lt hx.1 hx.2 _ _ lam (by dsimp only; omega) (by dsimp only; omega),
          spliceChain_edgeLabel_lt hx.1 hx.2 _ _ lam (by dsimp only; omega) (by dsimp only; omega)]
        exact (IntervalMaxChain.isStrictlyDec_iff_adj).mp hdec ⟨i, hi⟩
      have hsuf : (suffixChain c s).IsWeaklyInc lam := by
        rw [IntervalMaxChain.isWeaklyInc_iff_adj]; rintro ⟨i, hi⟩
        rw [hs_eq] at hi
        have hgc := c.grade_apply s; have hle := grade_mono (𝕆 := ℕ) c.le
        rw [suffixChain_edgeLabel, suffixChain_edgeLabel,
          spliceChain_edgeLabel_ge hx.1 hx.2 _ _ lam (by dsimp only [s]; omega)
            (by omega) (by omega),
          spliceChain_edgeLabel_ge hx.1 hx.2 _ _ lam (by dsimp only [s]; omega)
            (by omega) (by omega)]
        have hw := (IntervalMaxChain.isWeaklyInc_iff_adj).mp
          (isRLabeling_def.mp hlam hx.2).choose_spec.1 ⟨i, hi⟩
        simpa [s, Nat.add_sub_cancel_left] using hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpref, hsuf⟩
    · intro p hp
      have huniq := (isRLabeling_def.mp hlam (p.1.mem_Icc p.2).2).choose_spec.2 _
        (Finset.mem_filter.mp hp).2.2
      ext <;> dsimp only
      · rw [← huniq, splice_prefix_suffix]
      · rw [p.1.grade_apply p.2]; omega
    · intro q hq
      have hx := Finset.mem_Icc.mp (Finset.mem_sigma.mp hq).1
      have hgu := grade_mono (𝕆 := ℕ) hx.1; have hgv := grade_mono (𝕆 := ℕ) hx.2
      let s : Fin (d + 1) := ⟨grade ℕ q.1 - grade ℕ u, by omega⟩
      have hval : (spliceChain hx.1 hx.2 q.2 (isRLabeling_def.mp hlam hx.2).choose).1 s = q.1 :=
        (spliceChain_apply_le hx.1 hx.2 _ _ s le_rfl).trans q.2.apply_last
      rcases q with ⟨x, c₁⟩; dsimp only at *
      have hc : ∀ (y : P) (_ : y = x) (a : IntervalMaxChain P u y),
          (∀ i hi1 hi2, a.1 ⟨i, hi1⟩ = c₁.1 ⟨i, hi2⟩) → HEq a c₁ := by
        rintro y rfl a ha; exact heq_of_eq (IntervalMaxChain.ext (funext fun ⟨i, hi⟩ ↦ ha i hi hi))
      refine Sigma.ext hval (hc _ hval _ fun i _ hi2 ↦
        spliceChain_apply_le hx.1 hx.2 c₁ _
          ⟨i, Nat.lt_of_lt_of_le hi2
            (Nat.add_le_add_right (Nat.sub_le_sub_right (grade_mono (𝕆 := ℕ) hx.2) _) 1)⟩
          (Nat.lt_succ_iff.mp hi2))
    · intro p _; dsimp only; rw [p.1.grade_apply p.2, Nat.add_sub_cancel_left]
  trans ∑ q ∈ (Finset.Icc u v).sigma
      (fun x ↦ Finset.univ.filter fun c₁ : IntervalMaxChain P u x ↦ c₁.IsStrictlyDec lam),
      (X : ℤ[X]) ^ (grade ℕ q.1 - grade ℕ u)
  · convert hbij
  rw [Finset.sum_sigma, intervalPoin_eq_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hux := (Finset.mem_Icc.mp hx).1
  dsimp only
  rw [Finset.sum_const, nsmul_eq_mul, ← C_eq_natCast,
    ← neg_one_pow_mul_posetMu_eq_card_isStrictlyDec hlam hux, C_mul]
  have hpow : C ((-1 : ℤ) ^ (grade ℕ x - grade ℕ u)) * (X : ℤ[X]) ^ (grade ℕ x - grade ℕ u) =
      (-X : ℤ[X]) ^ (grade ℕ x - grade ℕ u) := by
    rw [neg_eq_neg_one_mul (X : ℤ[X]), mul_pow, ← C_1, ← map_neg, ← map_pow]
  rw [mul_assoc, mul_left_comm, hpow]

end Helpers

/-! ### 2. Fiber Decomposition and Proof of `Theorem 2.4` -/

section FiberDecomp

private def validCond {P : Type*} [PartialOrder P] [GradeOrder ℕ P] {u v : P}
    (lam : EdgeLabeling P) (reqNotOne : Bool) (S : Finset ℕ)
    (c : IntervalMaxChain P u v) (E : Finset ℕ) : Prop :=
  (reqNotOne = true → 1 ∉ E) ∧ intervalValid lam S c E

private noncomputable instance instDecidableValidCond {P : Type*} [PartialOrder P]
    [GradeOrder ℕ P] {u v : P} (lam : EdgeLabeling P) (reqNotOne : Bool) (S : Finset ℕ)
    (c : IntervalMaxChain P u v) : DecidablePred (validCond lam reqNotOne S c) := fun _ ↦ by
  classical dsimp only [validCond]; infer_instance

private lemma validCond_empty_true_iff {P : Type*} [PartialOrder P] [GradeOrder ℕ P] {u v : P}
    (lam : EdgeLabeling P) (c : IntervalMaxChain P u v) {E : Finset ℕ}
    (hE : E ⊆ Finset.Icc 1 (grade ℕ v - grade ℕ u)) :
    validCond lam true ∅ c E ↔ E = ∅ ∧ c.IsWeaklyInc lam := by
  have hsuf0 : (suffixChain c 0).IsWeaklyInc lam ↔ c.IsWeaklyInc lam := by
    have h0 : c.1 0 = u := c.apply_zero
    rw [IntervalMaxChain.isWeaklyInc_iff_adj, IntervalMaxChain.isWeaklyInc_iff_adj]
    exact ⟨fun h ⟨i, hi⟩ ↦ by simpa [suffixChain_edgeLabel] using h ⟨i, by rw [h0]; exact hi⟩,
      fun h ⟨i, hi⟩ ↦ by
        rw [suffixChain_edgeLabel, suffixChain_edgeLabel]
        simpa using h ⟨i, by rw [h0] at hi; exact hi⟩⟩
  constructor
  · rintro ⟨hnot1, hv⟩
    obtain ⟨s, hsE, _, hinc⟩ := (intervalValid_empty_iff lam c hE).mp hv
    have hs0 : s = 0 := Fin.ext (by
      by_contra hne; exact hnot1 rfl (hsE ▸ Finset.mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero hne⟩))
    subst hs0; exact ⟨by simpa using hsE, hsuf0.mp hinc⟩
  · rintro ⟨rfl, hinc⟩
    refine ⟨fun _ ↦ notMem_empty 1, (intervalValid_empty_iff lam c hE).mpr ⟨0, by simp, ?_, ?_⟩⟩
    · rw [IntervalMaxChain.isStrictlyDec_iff_adj]; rintro ⟨i, hi⟩
      rw [c.apply_zero, Nat.sub_self] at hi; omega
    · exact hsuf0.mpr hinc

private lemma sum_validCond_empty_true {P : Type*} [PartialOrder P] [GradeOrder ℕ P]
    {lam : EdgeLabeling P} (hlam : IsRLabeling P lam) {u v : P} (huv : u ≤ v)
    [Fintype (IntervalMaxChain P u v)] :
    (∑ c : IntervalMaxChain P u v,
      ∑ E ∈ (Finset.Icc 1 (grade ℕ v - grade ℕ u)).powerset with validCond lam true ∅ c E,
        (X : ℤ[X]) ^ E.card) = 1 := by
  classical
  obtain ⟨c₀, hc₀, huniq⟩ := isRLabeling_def.mp hlam huv
  rw [Finset.sum_eq_single c₀]
  · rw [Finset.sum_eq_single ∅]
    · simp
    · intro E hE hne
      obtain ⟨hEp, hEv⟩ := Finset.mem_filter.mp hE
      exact absurd ((validCond_empty_true_iff lam c₀ (Finset.mem_powerset.mp hEp)).mp hEv).1 hne
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (empty_subset _),
        (validCond_empty_true_iff lam c₀ (empty_subset _)).mpr ⟨rfl, hc₀⟩⟩) hnot
  · intro c _ hne
    refine Finset.sum_eq_zero fun E hE ↦ ?_
    obtain ⟨hEp, hEv⟩ := Finset.mem_filter.mp hE
    exact absurd (huniq c ((validCond_empty_true_iff lam c
      (Finset.mem_powerset.mp hEp)).mp hEv).2) hne
  · intro hnot; exact absurd (Finset.mem_univ c₀) hnot

private noncomputable def validSum {P : Type*} [PartialOrder P] [OrderTop P] [Finite P]
    [GradeOrder ℕ P] (lam : EdgeLabeling P) (reqNotOne : Bool) (u : P) (S : Finset ℕ) : ℤ[X] :=
  let _ : Fintype (IntervalMaxChain P u ⊤) := Fintype.ofFinite _
  ∑ c : IntervalMaxChain P u ⊤,
    ∑ E ∈ (Finset.Icc 1 (grade ℕ (⊤ : P) - grade ℕ u)).powerset with
      validCond lam reqNotOne S c E, (X : ℤ[X]) ^ E.card

private lemma validSum_eq_sum {P : Type*} [PartialOrder P] [OrderTop P] [Finite P] [GradeOrder ℕ P]
    (lam : EdgeLabeling P) (reqNotOne : Bool) (u : P) (S : Finset ℕ)
    [instFT : Fintype (IntervalMaxChain P u ⊤)] :
    validSum lam reqNotOne u S =
      ∑ c : IntervalMaxChain P u ⊤,
        ∑ E ∈ (Finset.Icc 1 (grade ℕ (⊤ : P) - grade ℕ u)).powerset with
          validCond lam reqNotOne S c E, (X : ℤ[X]) ^ E.card := by
  unfold validSum
  rw [show Fintype.ofFinite (IntervalMaxChain P u ⊤) = instFT from Subsingleton.elim _ _]

private lemma validSum_singleton_zero {P : Type*} [PartialOrder P] [OrderTop P] [Finite P]
    [GradeOrder ℕ P] {lam : EdgeLabeling P} (hlam : IsRLabeling P lam) (u : P) :
    validSum lam false u {0} = intervalPoin u ⊤ := by
  let _ : Fintype (IntervalMaxChain P u ⊤) := Fintype.ofFinite _
  rw [validSum_eq_sum]
  have hcongr : ∀ c : IntervalMaxChain P u ⊤,
      (Finset.Icc 1 (grade ℕ (⊤ : P) - grade ℕ u)).powerset.filter (validCond lam false {0} c) =
        (Finset.Icc 1 (grade ℕ (⊤ : P) - grade ℕ u)).powerset.filter (intervalValid lam ∅ c) := by
    intro c; ext E
    simp only [Finset.mem_filter, validCond, Bool.false_eq_true, false_implies, true_and,
      intervalValid, Finset.mem_singleton, notMem_empty, not_false_eq_true, forall_true_left]
    exact ⟨fun ⟨h, hv⟩ ↦ ⟨h, fun i hi ↦ hv i hi (Nat.ne_of_gt hi)⟩,
      fun ⟨h, hv⟩ ↦ ⟨h, fun i hi _ ↦ hv i hi⟩⟩
  simpa only [hcongr] using sum_intervalValid_empty hlam (le_top : u ≤ ⊤)

private def splitL (k : ℕ) (E : Finset ℕ) : Finset ℕ := E.filter (· ≤ k)
private def splitR (k : ℕ) (E : Finset ℕ) : Finset ℕ := (E.filter (k < ·)).image (· - k)
private def joinE (k : ℕ) (E₁ E₂ : Finset ℕ) : Finset ℕ := E₁ ∪ E₂.image (· + k)

private lemma mem_splitR_iff {k j : ℕ} {E : Finset ℕ} (hj : 1 ≤ j) :
    j ∈ splitR k E ↔ j + k ∈ E := by
  simp only [splitR, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨a, ⟨ha, hak⟩, h⟩ ↦ by rwa [show j + k = a by omega],
    fun h ↦ ⟨j + k, ⟨h, by omega⟩, Nat.add_sub_cancel j k⟩⟩

private lemma joinE_card {k d : ℕ} {E₁ E₂ : Finset ℕ} (h1 : E₁ ⊆ Finset.Icc 1 k)
    (h2 : E₂ ⊆ Finset.Icc 1 (d - k)) : (joinE k E₁ E₂).card = E₁.card + E₂.card := by
  have hdisj : Disjoint E₁ (E₂.image (· + k)) := Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm2
    have := (Finset.mem_Icc.mp (h1 hm1)).2; have := (Finset.mem_Icc.mp (h2 hj)).1; omega
  rw [joinE, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (add_left_injective k)]

private lemma joinE_split {k : ℕ} (E : Finset ℕ) : joinE k (splitL k E) (splitR k E) = E := by
  ext m; simp only [joinE, splitL, splitR, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro (⟨hm, _⟩ | ⟨_, ⟨a, ⟨ha, hak⟩, rfl⟩, rfl⟩)
    · exact hm
    · rwa [Nat.sub_add_cancel hak.le]
  · intro hm; exact if hmk : m ≤ k then Or.inl ⟨hm, hmk⟩
      else Or.inr ⟨m - k, ⟨m, ⟨hm, by omega⟩, rfl⟩, by omega⟩

private lemma splitL_joinE {k d : ℕ} {E₁ E₂ : Finset ℕ} (h1 : E₁ ⊆ Finset.Icc 1 k)
    (h2 : E₂ ⊆ Finset.Icc 1 (d - k)) : splitL k (joinE k E₁ E₂) = E₁ := by
  ext m; simp only [splitL, joinE, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨h1m | ⟨j, hj, rfl⟩, _⟩
    · exact h1m
    · have := (Finset.mem_Icc.mp (h2 hj)).1; omega
  · intro hm; exact ⟨Or.inl hm, (Finset.mem_Icc.mp (h1 hm)).2⟩

private lemma splitR_joinE {k d : ℕ} {E₁ E₂ : Finset ℕ} (h1 : E₁ ⊆ Finset.Icc 1 k)
    (h2 : E₂ ⊆ Finset.Icc 1 (d - k)) : splitR k (joinE k E₁ E₂) = E₂ := by
  ext j; simp only [splitR, joinE, Finset.mem_image, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨_, ⟨h1m | ⟨r, hr, rfl⟩, hak⟩, rfl⟩
    · have := (Finset.mem_Icc.mp (h1 h1m)).2; omega
    · simpa using hr
  · intro hj
    exact ⟨j + k, ⟨Or.inr ⟨j, hj, rfl⟩, by have := (Finset.mem_Icc.mp (h2 hj)).1; omega⟩,
      Nat.add_sub_cancel j k⟩

private lemma validSum_split {P : Type*} [PartialOrder P] [OrderTop P] [GradeOrder ℕ P]
    {lam : EdgeLabeling P} (hlam : IsRLabeling P lam) (reqNotOne : Bool) (u : P) {S : Finset ℕ}
    {k : ℕ} (hk0 : 0 < k) (hkd : k < grade ℕ (⊤ : P) - grade ℕ u) (hkS : k ∈ S)
    (hmin : ∀ j ∈ S, j ≠ 0 → k ≤ j) [Fintype P]
    [DecidablePred (fun x : P ↦ u ≤ x ∧ grade ℕ x - grade ℕ u = k)] :
    validSum lam reqNotOne u S =
      ∑ x : P with u ≤ x ∧ grade ℕ x - grade ℕ u = k,
        (if reqNotOne then (1 : ℤ[X]) else intervalPoin u x) *
          validSum lam false x ((S.erase 0).image (· - k)) := by
  classical
  let _ : ∀ a b : P, Fintype (IntervalMaxChain P a b) := fun _ _ ↦ Fintype.ofFinite _
  let d := grade ℕ (⊤ : P) - grade ℕ u
  let S'' := (S.erase 0).image (· - k)
  let idx : Fin (d + 1) := ⟨k, by omega⟩
  have hgu_top : grade ℕ u ≤ grade ℕ (⊤ : P) := grade_mono (𝕆 := ℕ) le_top
  have hmem_S'' : ∀ {i : ℕ}, k < i → (i - k ∈ S'' ↔ i ∈ S) := fun {i} hki ↦ by
    simp only [S'', Finset.mem_image, Finset.mem_erase]
    exact ⟨fun ⟨m, ⟨hm0, hmS⟩, hEq⟩ ↦ by have := hmin m hmS hm0; rwa [show i = m by omega],
      fun hiS ↦ ⟨i, ⟨by omega, hiS⟩, rfl⟩⟩
  let LHS_set := (Finset.univ : Finset (IntervalMaxChain P u ⊤)).sigma fun c ↦
    (Finset.Icc 1 d).powerset.filter (validCond lam reqNotOne S c)
  let X_set := (Finset.univ : Finset P).filter fun x ↦ u ≤ x ∧ grade ℕ x - grade ℕ u = k
  let F1 (x : P) := (Finset.univ : Finset (IntervalMaxChain P u x)).sigma fun c₁ ↦
    (Finset.Icc 1 (grade ℕ x - grade ℕ u)).powerset.filter (validCond lam reqNotOne ∅ c₁)
  let F2 (x : P) := (Finset.univ : Finset (IntervalMaxChain P x ⊤)).sigma fun c₂ ↦
    (Finset.Icc 1 (grade ℕ (⊤ : P) - grade ℕ x)).powerset.filter (validCond lam false S'' c₂)
  let RHS_set := X_set.sigma fun x ↦ (F1 x) ×ˢ (F2 x)
  have hLHS : validSum lam reqNotOne u S = ∑ p ∈ LHS_set, (X : ℤ[X]) ^ p.2.card := by
    rw [validSum_eq_sum, Finset.sum_sigma']
  have hRHS : (∑ x : P with u ≤ x ∧ grade ℕ x - grade ℕ u = k,
      (if reqNotOne then (1 : ℤ[X]) else intervalPoin u x) * validSum lam false x S'') =
      ∑ q ∈ RHS_set, (X : ℤ[X]) ^ q.2.1.2.card * (X : ℤ[X]) ^ q.2.2.2.card := by
    symm; dsimp only [RHS_set]; rw [Finset.sum_sigma]; symm
    refine Finset.sum_congr (by ext x; simp [X_set]) fun x hx ↦ ?_
    obtain ⟨hux, _⟩ := (Finset.mem_filter.mp hx).2
    rw [Finset.sum_product]; dsimp only
    rw [← Finset.sum_mul_sum, Finset.sum_sigma, Finset.sum_sigma, validSum_eq_sum]
    congr 1
    cases reqNotOne
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hcongr : ∀ c₁ : IntervalMaxChain P u x,
          (Finset.Icc 1 (grade ℕ x - grade ℕ u)).powerset.filter (validCond lam false ∅ c₁) =
            (Finset.Icc 1 (grade ℕ x - grade ℕ u)).powerset.filter (intervalValid lam ∅ c₁) := by
        intro c₁; ext E; simp [validCond]
      simpa only [hcongr] using (sum_intervalValid_empty hlam hux).symm
    · simp only [↓reduceIte]; exact (sum_validCond_empty_true hlam hux).symm
  rw [hLHS, hRHS]
  refine Finset.sum_bij'
    (fun p _ ↦ ⟨p.1.1 idx, (⟨prefixChain p.1 idx, splitL k p.2⟩,
      ⟨suffixChain p.1 idx, splitR k p.2⟩)⟩)
    (fun q hq ↦
      let hux := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).1).2.1
      ⟨spliceChain hux le_top q.2.1.1 q.2.2.1, joinE k q.2.1.2 q.2.2.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hEp, h1, hv⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2
    have hEsub := Finset.mem_powerset.mp hEp
    have hgx : grade ℕ (p.1.1 idx) - grade ℕ u = k := by
      rw [p.1.grade_apply idx]; dsimp only [idx]; omega
    have hgt : grade ℕ (⊤ : P) - grade ℕ (p.1.1 idx) = d - k := by
      rw [p.1.grade_apply idx]; dsimp only [d, idx]; omega
    have hLsub : splitL k p.2 ⊆ Finset.Icc 1 k := fun m hm ↦
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hEsub (Finset.mem_filter.mp hm).1)).1,
        (Finset.mem_filter.mp hm).2⟩
    have hRsub : splitR k p.2 ⊆ Finset.Icc 1 (d - k) := fun j hj ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨haE, hak⟩ := Finset.mem_filter.mp ha
      have := (Finset.mem_Icc.mp (hEsub haE)).2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (p.1.mem_Icc idx).1, hgx⟩,
      Finset.mem_product.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hgx ▸ hLsub),
          ⟨fun hr hm ↦ h1 hr (Finset.mem_filter.mp hm).1, fun ⟨i, hi⟩ hi0 _ ↦ ?_⟩⟩⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hgt ▸ hRsub),
            ⟨fun h ↦ Bool.noConfusion h, fun ⟨j, hj⟩ hj0 hjS ↦ ?_⟩⟩⟩⟩⟩
    · dsimp only at hi hi0
      have hik : i < k := by omega
      have hiS : i ∉ S := fun h ↦ by have := hmin i h (by omega); omega
      have hp' := hv ⟨i, by omega⟩ hi0 hiS
      rw [prefixChain_edgeLabel, prefixChain_edgeLabel]
      simpa only [splitL, Finset.mem_filter, show i ≤ k by omega, show i + 1 ≤ k by omega,
        and_true] using hp'
    · dsimp only at hj hj0 hjS
      have hjk : j < d - k := by omega
      have hkd' : k + j < d := by omega
      have hiS : k + j ∉ S := fun h ↦ hjS (by
        have := (hmem_S'' (by omega : k < k + j)).mpr h
        simpa [Nat.add_sub_cancel_left] using this)
      have hp' := hv ⟨k + j, hkd'⟩ (Nat.add_pos_left hk0 j) hiS
      have hm1 : decide (j ∈ splitR k p.2) = decide (k + j ∈ p.2) :=
        decide_eq_decide.mpr (by rw [mem_splitR_iff hj0, Nat.add_comm])
      have hm2 : decide (j + 1 ∈ splitR k p.2) = decide (k + j + 1 ∈ p.2) :=
        decide_eq_decide.mpr
          (by rw [mem_splitR_iff (by omega), show j + 1 + k = k + j + 1 by omega])
      rw [suffixChain_edgeLabel, suffixChain_edgeLabel, hm1, hm2]
      have hidx1 : (⟨k + (j - 1), by dsimp only [d] at *; omega⟩ : Fin d) =
          ⟨k + j - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hkd'⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx1]; exact hp'
  · intro q hq
    obtain ⟨hx, hprod⟩ := Finset.mem_sigma.mp hq
    obtain ⟨hux, hgx⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hf1, hf2⟩ := Finset.mem_product.mp hprod
    obtain ⟨hE1p, h1, hv1⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp hf1).2
    obtain ⟨hE2p, _, hv2⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp hf2).2
    have hgu_x : grade ℕ u ≤ grade ℕ q.1 := grade_mono (𝕆 := ℕ) hux
    have hgt : grade ℕ (⊤ : P) - grade ℕ q.1 = d - k := by dsimp only [d]; omega
    have hE1sub : q.2.1.2 ⊆ Finset.Icc 1 k := hgx ▸ Finset.mem_powerset.mp hE1p
    have hE2sub : q.2.2.2 ⊆ Finset.Icc 1 (d - k) := hgt ▸ Finset.mem_powerset.mp hE2p
    have hJsub : joinE k q.2.1.2 q.2.2.2 ⊆ Finset.Icc 1 d := fun m hm ↦ by
      rcases Finset.mem_union.mp hm with h1m | h2m
      · exact Finset.Icc_subset_Icc_right hkd.le (hE1sub h1m)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2m
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp (hE2sub hj)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hmemL : ∀ m ≤ k, m ∈ joinE k q.2.1.2 q.2.2.2 ↔ m ∈ q.2.1.2 := fun m hm ↦ by
      simp only [joinE, Finset.mem_union, Finset.mem_image]
      exact ⟨fun h ↦ h.elim id fun ⟨j, hj, hEq⟩ ↦
          by have := (Finset.mem_Icc.mp (hE2sub hj)).1; omega,
        Or.inl⟩
    have hmemR : ∀ m, k < m → (m ∈ joinE k q.2.1.2 q.2.2.2 ↔ m - k ∈ q.2.2.2) := fun m hm ↦ by
      simp only [joinE, Finset.mem_union, Finset.mem_image]
      exact ⟨fun h ↦ h.elim (fun h1m ↦ by have := (Finset.mem_Icc.mp (hE1sub h1m)).2; omega)
          fun ⟨j, hj, hEq⟩ ↦ by rwa [show m - k = j by omega],
        fun h ↦ Or.inr ⟨m - k, h, by omega⟩⟩
    refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hJsub,
        ⟨fun hr hm ↦ h1 hr ((hmemL 1 hk0).mp hm), fun ⟨i, hi⟩ hi0 hiS ↦ ?_⟩⟩⟩
    dsimp only at hi0 hiS ⊢
    rcases Nat.lt_or_gt_of_ne (show i ≠ k from fun h ↦ hiS (h ▸ hkS)) with hik | hki
    · rw [spliceChain_edgeLabel_lt hux le_top _ _ lam (by omega) _,
        spliceChain_edgeLabel_lt hux le_top _ _ lam (by omega) _,
        decide_eq_decide.mpr (hmemL i hik.le), decide_eq_decide.mpr (hmemL (i + 1) hik)]
      exact hv1 ⟨i, by omega⟩ hi0 (notMem_empty _)
    · have hd1 : decide (i ∈ joinE k q.2.1.2 q.2.2.2) = decide (i - k ∈ q.2.2.2) :=
        decide_eq_decide.mpr (hmemR i hki)
      have hd2 : decide (i + 1 ∈ joinE k q.2.1.2 q.2.2.2) = decide (i + 1 - k ∈ q.2.2.2) :=
        decide_eq_decide.mpr (hmemR (i + 1) (by omega))
      rw [spliceChain_edgeLabel_ge hux le_top _ _ lam (by omega) _ (by omega),
        spliceChain_edgeLabel_ge hux le_top _ _ lam (by omega) _ (by omega), hd1, hd2]
      have h1e : (⟨i - 1 - (grade ℕ q.1 - grade ℕ u), by omega⟩ :
          Fin (grade ℕ (⊤ : P) - grade ℕ q.1)) = ⟨i - k - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have h2e : (⟨i - (grade ℕ q.1 - grade ℕ u), by omega⟩ :
          Fin (grade ℕ (⊤ : P) - grade ℕ q.1)) = ⟨i - k, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [h1e, h2e]
      have h3e : decide (i + 1 - k ∈ q.2.2.2) = decide (i - k + 1 ∈ q.2.2.2) :=
        decide_eq_decide.mpr (by rw [show i + 1 - k = i - k + 1 by omega])
      rw [h3e]
      exact hv2 ⟨i - k, by dsimp only [d] at *; omega⟩ (Nat.sub_pos_of_lt hki)
        fun h ↦ hiS ((hmem_S'' hki).mp h)
  · intro p _
    exact Sigma.ext (splice_prefix_suffix p.1 idx) (heq_of_eq (joinE_split p.2))
  · intro q hq
    obtain ⟨hx, hprod⟩ := Finset.mem_sigma.mp hq
    obtain ⟨hux, hgx⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hf1, hf2⟩ := Finset.mem_product.mp hprod
    obtain ⟨hE1p, _⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp hf1).2
    obtain ⟨hE2p, _⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp hf2).2
    have hgu_x : grade ℕ u ≤ grade ℕ q.1 := grade_mono (𝕆 := ℕ) hux
    have hgt : grade ℕ (⊤ : P) - grade ℕ q.1 = d - k := by dsimp only [d]; omega
    have hE1sub : q.2.1.2 ⊆ Finset.Icc 1 k := hgx ▸ Finset.mem_powerset.mp hE1p
    have hE2sub : q.2.2.2 ⊆ Finset.Icc 1 (d - k) := hgt ▸ Finset.mem_powerset.mp hE2p
    let c := spliceChain hux le_top q.2.1.1 q.2.2.1
    have hc_idx : c.1 idx = q.1 := by
      have h1 := spliceChain_apply_le hux le_top q.2.1.1 q.2.2.1 idx (by dsimp only [idx]; omega)
      have h2 : (⟨k, Nat.lt_succ_of_le (by omega)⟩ : Fin (grade ℕ q.1 - grade ℕ u + 1)) =
          ⟨grade ℕ q.1 - grade ℕ u, Nat.lt_succ_self _⟩ := Fin.ext hgx.symm
      exact h1.trans ((congrArg q.2.1.1.1 h2).trans q.2.1.1.apply_last)
    rcases q with ⟨x, ⟨c₁, E₁⟩, ⟨c₂, E₂⟩⟩; dsimp only at *
    have hcast : ∀ (y : P) (_ : y = x) (a₁ : IntervalMaxChain P u y) (a₂ : IntervalMaxChain P y ⊤)
        (b₁ b₂ : Finset ℕ),
        (∀ i hi1 hi2, a₁.1 ⟨i, hi1⟩ = c₁.1 ⟨i, hi2⟩) →
        (∀ i hi1 hi2, a₂.1 ⟨i, hi1⟩ = c₂.1 ⟨i, hi2⟩) → b₁ = E₁ → b₂ = E₂ →
        HEq ((⟨a₁, b₁⟩, ⟨a₂, b₂⟩) :
          (Σ _ : IntervalMaxChain P u y, Finset ℕ) ×
            (Σ _ : IntervalMaxChain P y ⊤, Finset ℕ))
          ((⟨c₁, E₁⟩, ⟨c₂, E₂⟩) :
            (Σ _ : IntervalMaxChain P u x, Finset ℕ) ×
              (Σ _ : IntervalMaxChain P x ⊤, Finset ℕ)) := by
      rintro y rfl a₁ a₂ b₁ b₂ ha₁ ha₂ rfl rfl
      exact heq_of_eq (Prod.ext
        (Sigma.ext (IntervalMaxChain.ext (funext fun ⟨i, hi⟩ ↦ ha₁ i hi hi)) HEq.rfl)
        (Sigma.ext (IntervalMaxChain.ext (funext fun ⟨i, hi⟩ ↦ ha₂ i hi hi)) HEq.rfl))
    refine Sigma.ext hc_idx (hcast (c.1 idx) hc_idx (prefixChain c idx) (suffixChain c idx)
      (splitL k (joinE k E₁ E₂)) (splitR k (joinE k E₁ E₂)) ?_ ?_
      (splitL_joinE hE1sub hE2sub) (splitR_joinE hE1sub hE2sub))
    · intro i hi1 hi2
      exact spliceChain_apply_le hux le_top c₁ c₂ ⟨i, by dsimp only [d] at *; omega⟩
        (by dsimp only; omega)
    · intro i hi1 hi2
      exact (spliceChain_apply_ge hux le_top c₁ c₂ ⟨k + i, by dsimp only [d] at *; omega⟩
        (by dsimp only; omega) (by dsimp only [d] at *; omega)).trans
        (congrArg c₂.1 (Fin.ext (by dsimp only; omega)))
  · intro p hp
    have hEsub := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).1
    have hLsub : splitL k p.2 ⊆ Finset.Icc 1 k := fun m hm ↦
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hEsub (Finset.mem_filter.mp hm).1)).1,
        (Finset.mem_filter.mp hm).2⟩
    have hRsub : splitR k p.2 ⊆ Finset.Icc 1 (d - k) := fun j hj ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨haE, hak⟩ := Finset.mem_filter.mp ha
      have := (Finset.mem_Icc.mp (hEsub haE)).2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hcard : p.2.card = (splitL k p.2).card + (splitR k p.2).card := by
      conv_lhs => rw [← joinE_split (k := k) p.2]
      exact joinE_card hLsub hRsub
    dsimp only; rw [hcard, pow_add]

private noncomputable def relRankSet {P : Type*} [PartialOrder P] [OrderTop P] [GradeOrder ℕ P]
    (u : P) (C : TopChain P) : Finset ℕ :=
  let _ : DecidableEq P := Classical.decEq P
  (C.1.erase ⊤).image fun x ↦ grade ℕ x - grade ℕ u

private lemma mem_relRankSet_iff {P : Type*} [PartialOrder P] [OrderTop P] [GradeOrder ℕ P]
    (u : P) (C : TopChain P) {r : ℕ} :
    r ∈ relRankSet u C ↔ ∃ x ∈ C.1, x ≠ ⊤ ∧ grade ℕ x - grade ℕ u = r := by
  classical
  dsimp only [relRankSet]; simp only [Finset.mem_image, Finset.mem_erase, and_assoc]
  exact ⟨fun ⟨x, hne, hx, hr⟩ ↦ ⟨x, hx, hne, hr⟩, fun ⟨x, hx, hne, hr⟩ ↦ ⟨x, hne, hx, hr⟩⟩

private lemma relRankSet_bot {P : Type*} [PartialOrder P] [BoundedOrder P] [GradeOrder ℕ P]
    (C : TopChain P) : relRankSet (⊥ : P) C = C.rankSet := by
  ext r; rw [mem_relRankSet_iff, TopChain.mem_rankSet_iff]; rfl

private lemma relRankSet_shift_eq {P : Type*} [PartialOrder P] [OrderTop P] [GradeOrder ℕ P]
    {u x : P} {C : TopChain P} (hux : u ≤ x) (hxC : x ≤ C.minElem) :
    relRankSet u C = (relRankSet x C).image (· + (grade ℕ x - grade ℕ u)) := by
  ext r; simp only [mem_relRankSet_iff, Finset.mem_image]
  have hgu : grade ℕ u ≤ grade ℕ x := grade_mono (𝕆 := ℕ) hux
  constructor
  · rintro ⟨y, hy, hytop, rfl⟩
    have hxy : grade ℕ x ≤ grade ℕ y := grade_mono (𝕆 := ℕ) (hxC.trans (C.minElem_le hy))
    exact ⟨grade ℕ y - grade ℕ x, ⟨y, hy, hytop, rfl⟩, by omega⟩
  · rintro ⟨_, ⟨y, hy, hytop, rfl⟩, rfl⟩
    have hxy : grade ℕ x ≤ grade ℕ y := grade_mono (𝕆 := ℕ) (hxC.trans (C.minElem_le hy))
    exact ⟨y, hy, hytop, by omega⟩

private lemma relRankSet_insertBelow {P : Type*} [PartialOrder P] [OrderTop P] [GradeOrder ℕ P]
    [DecidableEq P] {u : P} {C : TopChain P} (hu : u < C.minElem) :
    relRankSet u (TopChain.insertBelow u C hu) = insert 0 (relRankSet u C) := by
  ext r; simp only [mem_relRankSet_iff, Finset.mem_insert, TopChain.coe_insertBelow]
  exact ⟨fun ⟨y, hy, hytop, hr⟩ ↦ hy.elim (fun h ↦ Or.inl (by rw [← hr, h, Nat.sub_self]))
      (fun h ↦ Or.inr ⟨y, h, hytop, hr⟩),
    fun h ↦ h.elim (fun h ↦ ⟨u, Or.inl rfl, (hu.trans_le le_top).ne, by rw [h, Nat.sub_self]⟩)
      (fun ⟨y, hy, hytop, hr⟩ ↦ ⟨y, Or.inr hy, hytop, hr⟩)⟩

private lemma image_sub_add_cancel {S : Finset ℕ} {k : ℕ} (hk : ∀ j ∈ S, k ≤ j) :
    (S.image (· - k)).image (· + k) = S := by
  ext r; simp only [Finset.mem_image]
  exact ⟨fun ⟨_, ⟨j, hj, rfl⟩, h⟩ ↦ by rwa [← h, Nat.sub_add_cancel (hk j hj)],
    fun hr ↦ ⟨r - k, ⟨r, hr, rfl⟩, Nat.sub_add_cancel (hk r hr)⟩⟩

private lemma image_add_sub_cancel (S : Finset ℕ) (k : ℕ) :
    (S.image (· + k)).image (· - k) = S := by
  ext r; simp only [Finset.mem_image]
  exact ⟨fun ⟨_, ⟨j, hj, rfl⟩, h⟩ ↦ by rw [← h, Nat.add_sub_cancel]; exact hj,
    fun hr ↦ ⟨r + k, ⟨r, hr, rfl⟩, Nat.add_sub_cancel r k⟩⟩

private lemma minElem_eq_of_zero_mem_relRankSet {P : Type*} [PartialOrder P] [OrderTop P]
    [GradeOrder ℕ P] {u : P} {C : TopChain P} (hle : u ≤ C.minElem) (h0 : 0 ∈ relRankSet u C) :
    C.minElem = u ∧ u ≠ ⊤ := by
  obtain ⟨x, hx, hxtop, hrx⟩ := (mem_relRankSet_iff u C).mp h0
  have hux : u ≤ x := hle.trans (C.minElem_le hx)
  have hgu : grade ℕ u ≤ grade ℕ x := grade_mono (𝕆 := ℕ) hux
  have hxeq : x = u := (eq_of_le_of_grade_eq hux (by omega)).symm
  subst hxeq; exact ⟨le_antisymm (C.minElem_le hx) hle, hxtop⟩

private noncomputable def chainPoinSum {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] (u : P) (S : Finset ℕ) : ℤ[X] :=
  let _ : Fintype (TopChain P) := Fintype.ofFinite _
  let _ : DecidablePred (fun C : TopChain P ↦ u ≤ C.minElem ∧ relRankSet u C = S) :=
    Classical.decPred _
  ∑ C : TopChain P with u ≤ C.minElem ∧ relRankSet u C = S, C.chainPoin

private lemma chainPoinSum_eq_sum {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] (u : P) (S : Finset ℕ) [instFT : Fintype (TopChain P)]
    [instDP : DecidablePred (fun C : TopChain P ↦ u ≤ C.minElem ∧ relRankSet u C = S)] :
    chainPoinSum u S =
      ∑ C : TopChain P with u ≤ C.minElem ∧ relRankSet u C = S, C.chainPoin := by
  unfold chainPoinSum
  rw [show Fintype.ofFinite (TopChain P) = instFT from Subsingleton.elim _ _]
  refine Finset.sum_congr (by ext C; simp) fun _ _ ↦ rfl

private lemma validSum_eq_chainPoinSum {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] {lam : EdgeLabeling P} (hlam : IsRLabeling P lam) :
    ∀ (m : ℕ) (u : P) (S : Finset ℕ),
      2 * S.card + (if 0 ∈ S then 0 else 1) = m →
      S ⊆ Finset.range (grade ℕ (⊤ : P) - grade ℕ u) →
      validSum lam (decide (0 ∉ S)) u S = chainPoinSum u S := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro u S hm hSr
    classical
    let _ : Fintype P := Fintype.ofFinite P
    let _ : Fintype (TopChain P) := Fintype.ofFinite _
    by_cases hne : (S.erase 0).Nonempty
    · let k := (S.erase 0).min' hne
      have hk_mem : k ∈ S.erase 0 := Finset.min'_mem _ hne
      have hk0 : 0 < k := Nat.pos_of_ne_zero (Finset.mem_erase.mp hk_mem).1
      have hkS : k ∈ S := (Finset.mem_erase.mp hk_mem).2
      have hkd : k < grade ℕ (⊤ : P) - grade ℕ u := Finset.mem_range.mp (hSr hkS)
      have hmin : ∀ j ∈ S, j ≠ 0 → k ≤ j := fun j hjS hj0 ↦
        Finset.min'_le _ j (Finset.mem_erase.mpr ⟨hj0, hjS⟩)
      let S'' := (S.erase 0).image (· - k)
      have h0_S'' : 0 ∈ S'' := Finset.mem_image.mpr ⟨k, hk_mem, Nat.sub_self k⟩
      have hmeas : 2 * S''.card + (if 0 ∈ S'' then 0 else 1) < m := by
        have h1 : S''.card ≤ (S.erase 0).card := Finset.card_image_le
        by_cases h0 : 0 ∈ S
        · have h2 : (S.erase 0).card = S.card - 1 := Finset.card_erase_of_mem h0
          have hpos : 0 < S.card := Finset.card_pos.mpr ⟨0, h0⟩
          simp only [h0, h0_S'', ↓reduceIte, add_zero] at hm ⊢; omega
        · have h2 : (S.erase 0).card = S.card := by rw [Finset.erase_eq_of_notMem h0]
          simp only [h0, h0_S'', ↓reduceIte, add_zero] at hm ⊢; omega
      rw [validSum_split hlam (decide (0 ∉ S)) u hk0 hkd hkS hmin]
      have hrec : ∀ x : P, u ≤ x → grade ℕ x - grade ℕ u = k →
          validSum lam false x S'' = chainPoinSum x S'' := fun x hux hgx ↦ by
        have hgu_x : grade ℕ u ≤ grade ℕ x := grade_mono (𝕆 := ℕ) hux
        have hS''_sub : S'' ⊆ Finset.range (grade ℕ (⊤ : P) - grade ℕ x) := fun r hr ↦ by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
          have hjd := Finset.mem_range.mp (hSr (Finset.mem_erase.mp hj).2)
          exact Finset.mem_range.mpr (by omega)
        have hih := ih _ hmeas x S'' rfl hS''_sub
        simpa [h0_S''] using hih
      have hstep_sum :
          (∑ x : P with u ≤ x ∧ grade ℕ x - grade ℕ u = k,
            (if decide (0 ∉ S) = true then (1 : ℤ[X]) else intervalPoin u x) *
              validSum lam false x S'') =
          ∑ q ∈ ((Finset.univ : Finset P).filter fun x ↦ u ≤ x ∧ grade ℕ x - grade ℕ u = k).sigma
              (fun x ↦ (Finset.univ : Finset (TopChain P)).filter fun C' ↦
                x ≤ C'.minElem ∧ relRankSet x C' = S''),
            (if 0 ∉ S then (1 : ℤ[X]) else intervalPoin u q.1) * q.2.chainPoin := by
        symm; rw [Finset.sum_sigma]; symm
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        obtain ⟨hux, hgx⟩ := (Finset.mem_filter.mp hx).2
        rw [hrec x hux hgx, chainPoinSum_eq_sum, Finset.mul_sum]
        simp only [decide_eq_true_eq]
      rw [hstep_sum, chainPoinSum_eq_sum]
      by_cases h0 : 0 ∈ S
      · have hu_lt_top : u < ⊤ := lt_of_le_of_ne le_top fun h ↦ by subst h; simpa using hSr h0
        refine Finset.sum_bij'
          (fun q hq ↦
            have hx := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).1).2
            have hC' := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2
            have hminC' := (minElem_eq_of_zero_mem_relRankSet hC'.1 (hC'.2.symm ▸ h0_S'')).1
            TopChain.insertBelow u q.2 (by
              rw [hminC']; exact lt_of_le_of_ne hx.1 fun h ↦ by subst h; simp at hx; omega))
          (fun C hC ↦
            have hC' := (Finset.mem_filter.mp hC).2
            have hminC := minElem_eq_of_zero_mem_relRankSet hC'.1 (hC'.2.symm ▸ h0)
            ⟨(C.eraseMin (by rw [hminC.1]; exact hminC.2)).minElem,
              C.eraseMin (by rw [hminC.1]; exact hminC.2)⟩)
          ?_ ?_ ?_ ?_ ?_
        · intro q hq
          obtain ⟨hux, hgx⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).1).2
          obtain ⟨hxC', hrelC'⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [TopChain.minElem_insertBelow], ?_⟩
          rw [relRankSet_insertBelow, relRankSet_shift_eq hux hxC', hgx, hrelC',
            image_sub_add_cancel fun j hj ↦ hmin j (Finset.mem_erase.mp hj).2
              (Finset.mem_erase.mp hj).1, Finset.insert_erase h0]
        · intro C hC
          obtain ⟨huC, hrelC⟩ := (Finset.mem_filter.mp hC).2
          have hminC := minElem_eq_of_zero_mem_relRankSet huC (hrelC.symm ▸ h0)
          have hCne : C.minElem ≠ ⊤ := by rw [hminC.1]; exact hminC.2
          let C' := C.eraseMin hCne
          have hu_lt_C' : u < C'.minElem := hminC.1 ▸ C.minElem_lt_minElem_eraseMin hCne
          have hrel_erase : relRankSet u C' = S.erase 0 := by
            have hins : TopChain.insertBelow u C' hu_lt_C' = C := TopChain.ext (by
              rw [TopChain.coe_insertBelow, TopChain.coe_eraseMin, ← hminC.1,
                Finset.insert_erase C.minElem_mem])
            have h0not : 0 ∉ relRankSet u C' := fun h ↦
              hu_lt_C'.ne' (minElem_eq_of_zero_mem_relRankSet hu_lt_C'.le h).1
            have h1 := relRankSet_insertBelow hu_lt_C'; rw [hins, hrelC] at h1
            rw [h1, Finset.erase_insert h0not]
          have hgr_C' : grade ℕ C'.minElem - grade ℕ u = k := by
            have hC'_ne_top : C'.minElem ≠ ⊤ := fun htop ↦ by
              obtain ⟨_, hj⟩ := hne
              obtain ⟨y, hy, hytop, _⟩ := (mem_relRankSet_iff u C').mp (hrel_erase.symm ▸ hj)
              exact hytop (le_antisymm le_top (htop ▸ C'.minElem_le hy))
            have hle1 : k ≤ grade ℕ C'.minElem - grade ℕ u := Finset.min'_le _ _
              (hrel_erase ▸
                (mem_relRankSet_iff u C').mpr ⟨C'.minElem, C'.minElem_mem, hC'_ne_top, rfl⟩)
            obtain ⟨y, hy, _, hry⟩ := (mem_relRankSet_iff u C').mp (hrel_erase.symm ▸ hk_mem)
            have hle2 := grade_mono (𝕆 := ℕ) (C'.minElem_le hy)
            have hgu := grade_mono (𝕆 := ℕ) hu_lt_C'.le; omega
          refine Finset.mem_sigma.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_lt_C'.le, hgr_C'⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, ?_⟩⟩
          have hsh := relRankSet_shift_eq hu_lt_C'.le (le_refl C'.minElem)
          rw [hrel_erase, hgr_C'] at hsh
          rw [← image_add_sub_cancel (relRankSet C'.minElem C') k, ← hsh]
        · intro q hq
          have hx := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).1).2
          have hC' := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2
          have hminC' := (minElem_eq_of_zero_mem_relRankSet hC'.1 (hC'.2.symm ▸ h0_S'')).1
          have hux_lt : u < q.2.minElem := by
            rw [hminC']; exact lt_of_le_of_ne hx.1 fun h ↦ by subst h; simp at hx; omega
          have herase := TopChain.eraseMin_insertBelow u q.2 hux_lt
          rcases q with ⟨x, C'⟩; dsimp only at *
          exact Sigma.ext (by rw [herase, hminC']) (heq_iff_eq.mpr herase)
        · intro C hC
          obtain ⟨huC, hrelC⟩ := (Finset.mem_filter.mp hC).2
          have hminC := minElem_eq_of_zero_mem_relRankSet huC (hrelC.symm ▸ h0)
          dsimp only; apply TopChain.ext
          rw [TopChain.coe_insertBelow, TopChain.coe_eraseMin, ← hminC.1,
            Finset.insert_erase C.minElem_mem]
        · intro q hq
          have hC' := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2
          have hminC' := (minElem_eq_of_zero_mem_relRankSet hC'.1 (hC'.2.symm ▸ h0_S'')).1
          simp only [h0, not_true_eq_false, ↓reduceIte, TopChain.chainPoin_insertBelow, hminC']
      · have hS_erase : S.erase 0 = S := Finset.erase_eq_of_notMem h0
        refine Finset.sum_bij' (fun q _ ↦ q.2) (fun C _ ↦ ⟨C.minElem, C⟩) ?_ ?_ ?_ ?_
          (fun _ _ ↦ by simp [h0])
        · intro q hq
          obtain ⟨hux, hgx⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).1).2
          obtain ⟨hxC, hrelC⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux.trans hxC, ?_⟩
          rw [relRankSet_shift_eq hux hxC, hgx, hrelC]; dsimp only [S'']; rw [hS_erase]
          exact image_sub_add_cancel fun j hj ↦ hmin j hj (fun h ↦ h0 (h ▸ hj))
        · intro C hC
          obtain ⟨huC, hrelC⟩ := (Finset.mem_filter.mp hC).2
          have hgr_C : grade ℕ C.minElem - grade ℕ u = k := by
            have hC_ne_top : C.minElem ≠ ⊤ := fun htop ↦ by
              obtain ⟨y, hyC, hytop, _⟩ := (mem_relRankSet_iff u C).mp (hrelC.symm ▸ hkS)
              exact hytop (le_antisymm le_top (htop ▸ C.minElem_le hyC))
            have hmem := hrelC ▸
              (mem_relRankSet_iff u C).mpr ⟨C.minElem, C.minElem_mem, hC_ne_top, rfl⟩
            have hle1 : k ≤ grade ℕ C.minElem - grade ℕ u :=
              hmin _ hmem (fun h ↦ h0 (h ▸ hmem))
            obtain ⟨y, hyC, _, hry⟩ := (mem_relRankSet_iff u C).mp (hrelC.symm ▸ hkS)
            have hle2 := grade_mono (𝕆 := ℕ) (C.minElem_le hyC)
            have hgu := grade_mono (𝕆 := ℕ) huC; omega
          refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huC, hgr_C⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, ?_⟩⟩
          have hsh := relRankSet_shift_eq huC (le_refl C.minElem)
          rw [hrelC, hgr_C] at hsh
          rw [← image_add_sub_cancel (relRankSet C.minElem C) k, ← hsh]; dsimp only [S'']
          rw [hS_erase]
        · intro q hq
          have hC := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2
          have hminC := (minElem_eq_of_zero_mem_relRankSet hC.1 (hC.2.symm ▸ h0_S'')).1
          rcases q with ⟨x, C⟩; dsimp only at *; subst hminC; rfl
        · intro _ _; rfl
    · let C_top : TopChain P := ⟨{⊤}, by simp⟩
      have hmin_top : C_top.minElem = ⊤ := (TopChain.minElem_eq_top_iff _).mpr rfl
      have hrel_top : relRankSet u C_top = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun r hr ↦ by
          obtain ⟨x, hx, hxtop, _⟩ := (mem_relRankSet_iff u C_top).mp hr
          exact hxtop (Finset.mem_singleton.mp hx)
      by_cases h0 : 0 ∈ S
      · have hS_eq : S = {0} := by
          ext r; simp only [Finset.mem_singleton]
          exact ⟨fun hr ↦ by by_contra hr0; exact hne ⟨r, Finset.mem_erase.mpr ⟨hr0, hr⟩⟩,
            fun h ↦ h ▸ h0⟩
        subst hS_eq
        have hu_lt_top : u < ⊤ := lt_of_le_of_ne le_top fun h ↦ by
          subst h; simpa using hSr (Finset.mem_singleton_self 0)
        simp only [Finset.mem_singleton, not_true_eq_false, decide_false]
        rw [validSum_singleton_zero hlam u, chainPoinSum_eq_sum]
        let C₀ := TopChain.insertBelow u C_top (by rw [hmin_top]; exact hu_lt_top)
        have hC₀_mem : u ≤ C₀.minElem ∧ relRankSet u C₀ = {0} :=
          ⟨by rw [TopChain.minElem_insertBelow], by rw [relRankSet_insertBelow, hrel_top]; rfl⟩
        rw [Finset.sum_eq_single C₀]
        · rw [TopChain.chainPoin_insertBelow, hmin_top,
            TopChain.chainPoin_of_minElem_eq_top hmin_top, mul_one]
        · intro C hC hCne; exfalso; obtain ⟨huC, hrelC⟩ := (Finset.mem_filter.mp hC).2
          have hminC := minElem_eq_of_zero_mem_relRankSet huC
            (hrelC.symm ▸ Finset.mem_singleton_self 0)
          apply hCne; apply TopChain.ext; rw [TopChain.coe_insertBelow]
          ext x; simp only [C_top, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun hx ↦ if hxtop : x = ⊤ then Or.inr hxtop else Or.inl ?_,
            fun h ↦ h.elim (fun h ↦ h ▸ hminC.1 ▸ C.minElem_mem) (fun h ↦ h ▸ C.2.2)⟩
          have hrx := Finset.mem_singleton.mp
            (hrelC ▸ (mem_relRankSet_iff u C).mpr ⟨x, hx, hxtop, rfl⟩)
          have hux := huC.trans (C.minElem_le hx)
          have hgu := grade_mono (𝕆 := ℕ) hux
          exact (eq_of_le_of_grade_eq hux (by omega)).symm
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ C₀, hC₀_mem⟩) hnot
      · have hS_eq : S = ∅ := by
          rw [← Finset.erase_eq_of_notMem h0]; exact Finset.not_nonempty_iff_eq_empty.mp hne
        subst hS_eq
        simp only [notMem_empty, not_false_eq_true, decide_true]
        have hval : validSum lam true u ∅ = 1 := by
          let _ : Fintype (IntervalMaxChain P u ⊤) := Fintype.ofFinite _
          rw [validSum_eq_sum]; exact sum_validCond_empty_true hlam (le_top : u ≤ ⊤)
        rw [hval, chainPoinSum_eq_sum, Finset.sum_eq_single C_top]
        · exact (TopChain.chainPoin_of_minElem_eq_top hmin_top).symm
        · intro C hC hCne; exfalso; obtain ⟨_, hrelC⟩ := (Finset.mem_filter.mp hC).2
          apply hCne; apply TopChain.ext; ext x; simp only [C_top, Finset.mem_singleton]
          refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ C.2.2⟩
          by_contra hxtop
          have hmem : grade ℕ x - grade ℕ u ∈ relRankSet u C :=
            (mem_relRankSet_iff u C).mpr ⟨x, hx, hxtop, rfl⟩
          rw [hrelC] at hmem; exact notMem_empty _ hmem
        · intro hnot
          exact absurd (Finset.mem_filter.mpr
            ⟨Finset.mem_univ C_top, hmin_top.symm ▸ le_top, hrel_top⟩) hnot

private lemma statMon_eq_sum_wtSet_of_pos {P : Type*} [PartialOrder P] [BoundedOrder P]
    [GradeOrder ℕ P] {lam : EdgeLabeling P} (hpos : ∀ {u v : P} (h : u ⋖ v), 0 < lam h)
    (hr : 0 < totalRank P) (F : MaxChain P) (E : Finset ℕ) :
    statMon F lam E =
      ∑ S ∈ (Finset.range (totalRank P)).powerset with
          validCond lam (decide (0 ∉ S)) S F E,
        wtSet (totalRank P) S := by
  let p : ℕ → Bool := fun i ↦
    decide (if i + 1 ∈ E then signedEdgeLabel F lam E i < signedEdgeLabel F lam E (i + 1)
      else signedEdgeLabel F lam E i ≤ signedEdgeLabel F lam E (i + 1))
  have hstat : statMon F lam E = boolProd (totalRank P) p := by
    rw [statMon_def, boolProd]
    refine congrArg List.prod (List.map_congr_left fun i _ ↦ ?_)
    by_cases h : (if i + 1 ∈ E then signedEdgeLabel F lam E i < signedEdgeLabel F lam E (i + 1)
      else signedEdgeLabel F lam E i ≤ signedEdgeLabel F lam E (i + 1)) <;> simp [p, h]
  rw [hstat, boolProd_eq_sum_wtSet]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext S; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
  have hp0 : p 0 = true ↔ 1 ∉ E := by
    dsimp only [p]; rw [signedEdgeLabel_zero, signedEdgeLabel_succ_of_lt _ _ _ hr]
    have hlt : 0 < F.edgeLabel lam ⟨0, hr⟩ := by rw [IntervalMaxChain.edgeLabel_def]; exact hpos _
    by_cases h1 : 1 ∈ E <;> simp [h1]
  have hpi : ∀ (i : ℕ) (hi0 : 0 < i) (hi : i < totalRank P),
      p i = true ↔
        pairCond (F.edgeLabel lam ⟨i - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hi⟩)
          (F.edgeLabel lam ⟨i, hi⟩) (decide (i ∈ E)) (decide (i + 1 ∈ E)) := fun i hi0 hi ↦ by
    cases i with
    | zero => omega
    | succ m =>
      have hm : m < totalRank P := Nat.lt_of_succ_lt hi
      dsimp only [p]
      rw [signedEdgeLabel_succ_of_lt _ _ _ hm, signedEdgeLabel_succ_of_lt _ _ _ hi]
      have ha : 0 < F.edgeLabel lam ⟨m, hm⟩ := by rw [IntervalMaxChain.edgeLabel_def]; exact hpos _
      have hb : 0 < F.edgeLabel lam ⟨m + 1, hi⟩ := by
        rw [IntervalMaxChain.edgeLabel_def]; exact hpos _
      by_cases hm1 : m + 1 ∈ E <;> by_cases hm2 : m + 1 + 1 ∈ E <;> simp [hm1, hm2, pairCond]
  constructor
  · intro hp
    exact ⟨fun hnot0 ↦ hp0.mp (Bool.eq_true_of_not_eq_false fun hf ↦
        (of_decide_eq_true hnot0) (hp 0 hr hf)),
      fun ⟨i, hi⟩ hi0 hiS ↦ (hpi i hi0 hi).mp (Bool.eq_true_of_not_eq_false fun hf ↦
        hiS (hp i hi hf))⟩
  · rintro ⟨h1, hv⟩ i hi hpf
    by_contra hiS
    cases i with
    | zero => exact Bool.false_ne_true (hpf.symm.trans (hp0.mpr (h1 (decide_eq_true hiS))))
    | succ m =>
      exact Bool.false_ne_true (hpf.symm.trans ((hpi (m + 1) (Nat.succ_pos m) hi).mpr
        (hv ⟨m + 1, hi⟩ (Nat.succ_pos m) hiS)))

end FiberDecomp

/-! ### 3. Main Theorems: `Theorem 2.4`, `Corollary 2.5`, and Nonnegativity -/

section MainTheorems

/-- For every finite bounded $\mathbb{N}$-graded poset `P` equipped with an $R$-labeling `lam`,
the Poincaré-extended `ab`-index equals the sum over maximal chains `F` and subsets
`E ⊆ {1, …, n}` of `y^|E| • StatMon_{F, E}(a, b)`. -/
theorem extPsi_eq_sum_statMon {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] {lam : EdgeLabeling P} (hlam : IsRLabeling P lam)
    [Fintype (MaxChain P)] :
    extPsi P =
      ∑ F : MaxChain P, ∑ E ∈ (Finset.Icc 1 (totalRank P)).powerset,
        ((X : ℤ[X]) ^ E.card) • statMon F lam E := by
  classical
  by_cases hr0 : totalRank P = 0
  · rw [extPsi_of_totalRank_zero hr0]
    obtain ⟨F₀, _, _⟩ := isRLabeling_def.mp hlam (bot_le : (⊥ : P) ≤ ⊤)
    have huniq : ∀ F : MaxChain P, F = F₀ := fun F ↦
      IntervalMaxChain.ext (funext fun ⟨i, hi⟩ ↦ by
        have hi0 : i = 0 := by change i < totalRank P + 1 at hi; omega
        subst hi0; exact F.apply_zero.trans F₀.apply_zero.symm)
    rw [Finset.sum_eq_single F₀]
    · simp [hr0, statMon_def]
    · intro F _ hne; exact absurd (huniq F) hne
    · intro hnot; exact absurd (Finset.mem_univ F₀) hnot
  · have hr : 0 < totalRank P := Nat.pos_of_ne_zero hr0
    let lam' := shiftPosLabel lam
    have hlam' : IsPosRLabeling P lam' := hlam.shiftPos
    have hstat_shift :
        (∑ F : MaxChain P, ∑ E ∈ (Finset.Icc 1 (totalRank P)).powerset,
          ((X : ℤ[X]) ^ E.card) • statMon F lam E) =
        ∑ F : MaxChain P, ∑ E ∈ (Finset.Icc 1 (totalRank P)).powerset,
          ((X : ℤ[X]) ^ E.card) • statMon F lam' E :=
      Finset.sum_congr rfl fun F _ ↦ Finset.sum_congr rfl fun E _ ↦ by rw [statMon_shiftPosLabel]
    rw [hstat_shift]
    let _ : Fintype (TopChain P) := Fintype.ofFinite _
    rw [extPsi_eq_sum]
    have hLHS : (∑ C : TopChain P, C.chainPoin • C.wtChain) =
        ∑ S ∈ (Finset.range (totalRank P)).powerset,
          (∑ C : TopChain P with C.rankSet = S, C.chainPoin) • wtSet (totalRank P) S := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := TopChain.rankSet)
        (fun C _ ↦ Finset.mem_powerset.mpr fun k hk ↦ Finset.mem_range.mpr (C.mem_rankSet_lt hk))]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun C hC ↦ by
        rw [TopChain.wtChain_def, (Finset.mem_filter.mp hC).2]
    have hRHS : (∑ F : MaxChain P, ∑ E ∈ (Finset.Icc 1 (totalRank P)).powerset,
        ((X : ℤ[X]) ^ E.card) • statMon F lam' E) =
        ∑ S ∈ (Finset.range (totalRank P)).powerset,
          (validSum lam' (decide (0 ∉ S)) (⊥ : P) S) • wtSet (totalRank P) S := by
      have h1 : ∀ (F : MaxChain P) (E : Finset ℕ),
          ((X : ℤ[X]) ^ E.card) • statMon F lam' E =
            ∑ S ∈ (Finset.range (totalRank P)).powerset,
              if validCond lam' (decide (0 ∉ S)) S F E then
                ((X : ℤ[X]) ^ E.card) • wtSet (totalRank P) S
              else 0 := fun F E ↦ by
        rw [statMon_eq_sum_wtSet_of_pos hlam'.pos hr F E, Finset.smul_sum, Finset.sum_filter]
      simp_rw [h1]
      conv_lhs => arg 2; ext F; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [validSum_eq_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      rw [Finset.sum_smul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun E _ ↦ by split_ifs <;> simp
    rw [hLHS, hRHS]
    refine Finset.sum_congr rfl fun S hS ↦ congrArg (· • wtSet (totalRank P) S) ?_
    have hSr : S ⊆ Finset.range (grade ℕ (⊤ : P) - grade ℕ (⊥ : P)) := Finset.mem_powerset.mp hS
    have hchain : chainPoinSum (⊥ : P) S = ∑ C : TopChain P with C.rankSet = S, C.chainPoin := by
      rw [chainPoinSum_eq_sum]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and, bot_le, relRankSet_bot]
    rw [← hchain]
    exact (validSum_eq_chainPoinSum hlam'.isRLabeling _ (⊥ : P) S rfl hSr).symm

private lemma zeroEval_statMon {P : Type*} [PartialOrder P] [BoundedOrder P] [GradeOrder ℕ P]
    (F : MaxChain P) (lam : EdgeLabeling P) (E : Finset ℕ) :
    zeroEval (statMon F lam E) = statMon F lam E := by
  rw [statMon_def, map_list_prod]; congr 1; rw [List.map_map]
  refine List.map_congr_left fun i _ ↦ ?_
  dsimp only [Function.comp_apply]
  by_cases h : (if i + 1 ∈ E then signedEdgeLabel F lam E i < signedEdgeLabel F lam E (i + 1)
    else signedEdgeLabel F lam E i ≤ signedEdgeLabel F lam E (i + 1)) <;> simp [h]

/-- Specialization at $y = 0$: the ordinary `ab`-index equals the sum of `statMon F lam ∅`
over all maximal chains `F`. -/
theorem abIndex_eq_sum_statMon_empty {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] {lam : EdgeLabeling P} (hlam : IsRLabeling P lam)
    [Fintype (MaxChain P)] :
    abIndex P = ∑ F : MaxChain P, statMon F lam ∅ := by
  rw [abIndex_def, extPsi_eq_sum_statMon hlam, map_sum]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [map_sum, Finset.sum_eq_single ∅]
  · rw [zeroEval_smul, Finset.card_empty, pow_zero, eval_one, map_one, one_smul, zeroEval_statMon]
  · intro E _ hne
    have hcard : E.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    rw [zeroEval_smul, eval_pow, eval_X, zero_pow hcard, map_zero, zero_smul]
  · intro hnot; exact absurd (Finset.mem_powerset.mpr (empty_subset _)) hnot

/-- For every finite bounded $\mathbb{N}$-graded poset `P` admitting an $R$-labeling,
$\mathrm{ex}\Psi_P(y, \mathbf{a}, \mathbf{b}) = \omega(\Psi_P(\mathbf{a}, \mathbf{b}))$. -/
theorem extPsi_eq_omegaSub_abIndex {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] {lam : EdgeLabeling P} (hlam : IsRLabeling P lam) :
    extPsi P = omegaSub (abIndex P) := by
  let _ : Fintype (MaxChain P) := Fintype.ofFinite _
  rw [extPsi_eq_sum_statMon hlam, abIndex_eq_sum_statMon_empty hlam, map_sum]
  exact Finset.sum_congr rfl fun F _ ↦ sum_statMon_eq_omegaSub F lam

private lemma statMon_eq_abWord {P : Type*} [PartialOrder P] [BoundedOrder P] [GradeOrder ℕ P]
    (F : MaxChain P) (lam : EdgeLabeling P) (E : Finset ℕ) :
    ∃ u : List Bool, statMon F lam E = abWord u := by
  classical
  refine ⟨(List.range (totalRank P)).map fun i ↦
    !(decide (if i + 1 ∈ E then signedEdgeLabel F lam E i < signedEdgeLabel F lam E (i + 1)
      else signedEdgeLabel F lam E i ≤ signedEdgeLabel F lam E (i + 1))), ?_⟩
  rw [statMon_def, abWord_def, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun i _ ↦ ?_)
  dsimp only [Function.comp_apply]
  by_cases h : (if i + 1 ∈ E then signedEdgeLabel F lam E i < signedEdgeLabel F lam E (i + 1)
    else signedEdgeLabel F lam E i ≤ signedEdgeLabel F lam E (i + 1)) <;>
    simp [h, varA_def, varB_def]

private lemma abWordCoeff_X_pow_smul_abWord_nonneg (m : ℕ) (u w : List Bool) (k : ℕ) :
    0 ≤ (abWordCoeff (((X : ℤ[X]) ^ m) • abWord u) w).coeff k := by
  rw [abWordCoeff_smul, abWordCoeff_abWord]
  split_ifs
  · rw [mul_one, coeff_X_pow]; split_ifs <;> norm_num
  · simp

/-- Nonnegativity of all word coefficient polynomials in `extPsi P` when `P` admits an
$R$-labeling. -/
theorem abWordCoeff_extPsi_nonneg {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] {lam : EdgeLabeling P} (hlam : IsRLabeling P lam)
    (w : List Bool) (k : ℕ) :
    0 ≤ (abWordCoeff (extPsi P) w).coeff k := by
  let _ : Fintype (MaxChain P) := Fintype.ofFinite _
  rw [extPsi_eq_sum_statMon hlam, abWordCoeff_sum, ← lcoeff_apply, map_sum]
  exact Finset.sum_nonneg fun F _ ↦ abWordCoeff_sum_statMon_nonneg F lam w k

/-- Nonnegativity of all word coefficient polynomials in `extPsiIota P` when `P` admits an
$R$-labeling. -/
theorem abWordCoeff_extPsiIota_nonneg {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] {lam : EdgeLabeling P} (hlam : IsRLabeling P lam)
    (w : List Bool) (k : ℕ) :
    0 ≤ (abWordCoeff (extPsiIota P) w).coeff k := by
  let _ : Fintype (MaxChain P) := Fintype.ofFinite _
  rw [extPsiIota_def, extPsi_eq_sum_statMon hlam, map_sum, abWordCoeff_sum, ← lcoeff_apply, map_sum]
  refine Finset.sum_nonneg fun F _ ↦ ?_
  rw [lcoeff_apply, map_sum, abWordCoeff_sum, ← lcoeff_apply, map_sum]
  refine Finset.sum_nonneg fun E _ ↦ ?_
  obtain ⟨u, hu⟩ := statMon_eq_abWord F lam E
  rw [lcoeff_apply, map_smul, hu, iotaLin_abWord]
  exact abWordCoeff_X_pow_smul_abWord_nonneg E.card u.tail w k

/-- Nonnegativity of all word coefficient polynomials in `varB * extPsiIota P` when `P` admits an
$R$-labeling. -/
theorem abWordCoeff_varB_mul_extPsiIota_nonneg {P : Type*} [PartialOrder P] [BoundedOrder P]
    [Finite P] [GradeOrder ℕ P] {lam : EdgeLabeling P} (hlam : IsRLabeling P lam)
    (w : List Bool) (k : ℕ) :
    0 ≤ (abWordCoeff (varB * extPsiIota P) w).coeff k := by
  let _ : Fintype (MaxChain P) := Fintype.ofFinite _
  rw [extPsiIota_def, extPsi_eq_sum_statMon hlam, map_sum, Finset.mul_sum, abWordCoeff_sum,
    ← lcoeff_apply, map_sum]
  refine Finset.sum_nonneg fun F _ ↦ ?_
  rw [lcoeff_apply, map_sum, Finset.mul_sum, abWordCoeff_sum, ← lcoeff_apply, map_sum]
  refine Finset.sum_nonneg fun E _ ↦ ?_
  obtain ⟨u, hu⟩ := statMon_eq_abWord F lam E
  rw [lcoeff_apply, map_smul, mul_smul_comm, hu, iotaLin_abWord, ← abWord_cons_true]
  exact abWordCoeff_X_pow_smul_abWord_nonneg E.card (true :: u.tail) w k

end MainTheorems

end Papers.arxiv_2406_18932
