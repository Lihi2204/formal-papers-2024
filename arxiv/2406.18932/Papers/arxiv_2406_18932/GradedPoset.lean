module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Stump, "Chow and augmented Chow polynomials as evaluations of Poincaré-extended
ab-indices", arXiv:2406.18932 (2025-10-20 revision), https://arxiv.org/abs/2406.18932. Original
paper copyright (c) 2024-2025 Christian Stump, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Order.MobiusInversion.Inversion
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Order.Grade

import PaperLib.Order.SpecialMatching.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import TauCeti.Algebra.Polynomial.Reverse

/-!
# Graded Bounded Posets, Möbius Functions, and Characteristic Polynomials

This module formalizes finite graded bounded posets, their Möbius functions, Poincaré
polynomials, characteristic polynomials, and reduced characteristic polynomials as presented in
Section 2 of Stump (`arXiv:2406.18932`), together with the interval reflection bridge linking
`intervalPoin` and `intervalReducedChi`.

## Main declarations

- `Papers.«arxiv-2406.18932».relRank`, `Papers.«arxiv-2406.18932».totalRank`,
  `Papers.«arxiv-2406.18932».posetMu`: relative rank, total rank, and order-theoretic Möbius
  function on finite graded bounded posets, with `OrderIso` invariance and uniqueness principle.
- `Papers.«arxiv-2406.18932».intervalPoin`, `Papers.«arxiv-2406.18932».intervalChi`,
  `Papers.«arxiv-2406.18932».intervalReducedChi`, `Papers.«arxiv-2406.18932».poinPoly`,
  `Papers.«arxiv-2406.18932».chiPoly`, `Papers.«arxiv-2406.18932».reducedChiPoly`: interval and
  global Poincaré, characteristic, and reduced characteristic polynomials over `ℤ`, together with
  `one_sub_X_mul_reflect_intervalReducedChi` and `OrderIso` invariance.

## Source correspondence

In `24-06_Stu.tex` (`\label{sec:evaluation}`):

- Lines 265--283 (`\rank`, `\mu`, `\Poin_P`, `\Chi_P`, `\redChi_P`): `relRank`, `totalRank`,
  `posetMu`, `intervalPoin`, `intervalChi`, `intervalReducedChi`, `poinPoly`, `chiPoly`,
  `reducedChiPoly`.
- Lines 507--522 (polynomial reflection bridge for intervals):
  `reflect_intervalPoin_comp_neg_X`, `one_sub_X_mul_reflect_intervalReducedChi`.

-/

public section

open Finset Polynomial

namespace Papers.arxiv_2406_18932

/-! ### 1. Relative Rank and Möbius Function on Finite Graded Bounded Posets -/

section GradedRank

private lemma grade_sub_le_map_aux {P Q : Type*} [PartialOrder P] [GradeOrder ℕ P]
    [PartialOrder Q] [GradeOrder ℕ Q] (e : P ≃o Q) :
    ∀ (d : ℕ) (u v : P), u ≤ v → grade ℕ v - grade ℕ u = d →
      grade ℕ v - grade ℕ u ≤ grade ℕ (e v) - grade ℕ (e u)
  | 0, u, v, _, hd => by omega
  | d + 1, u, v, huv, hd => by
      have hlt : u < v := lt_of_le_of_ne huv fun heq ↦ by subst heq; simp at hd
      obtain ⟨z, huz, hzv⟩ := Order.exists_covBy_le_of_lt_of_gradeOrder hlt
      have hgz : grade ℕ z = grade ℕ u + 1 :=
        (Nat.covBy_iff_add_one_eq.mp (CovBy.grade (𝕆 := ℕ) huz)).symm
      have hguv : grade ℕ u ≤ grade ℕ v := grade_mono huv
      have hgzv : grade ℕ z ≤ grade ℕ v := grade_mono hzv
      have ih := grade_sub_le_map_aux e d z v hzv (by omega)
      have hez : grade ℕ (e u) < grade ℕ (e z) := grade_strictMono (e.strictMono huz.lt)
      have hezv : grade ℕ (e z) ≤ grade ℕ (e v) := grade_mono (e.monotone hzv)
      omega

private lemma grade_sub_le_map {P Q : Type*} [PartialOrder P] [GradeOrder ℕ P]
    [PartialOrder Q] [GradeOrder ℕ Q] (e : P ≃o Q) {u v : P} (huv : u ≤ v) :
    grade ℕ v - grade ℕ u ≤ grade ℕ (e v) - grade ℕ (e u) :=
  grade_sub_le_map_aux e (grade ℕ v - grade ℕ u) u v huv rfl

/-- Order isomorphisms between `ℕ`-graded posets preserve grade differences across intervals. -/
@[simp]
theorem orderIso_grade_sub_grade_map {P Q : Type*} [PartialOrder P] [GradeOrder ℕ P]
    [PartialOrder Q] [GradeOrder ℕ Q] (e : P ≃o Q) {u v : P} (huv : u ≤ v) :
    grade ℕ (e v) - grade ℕ (e u) = grade ℕ v - grade ℕ u := by
  refine le_antisymm ?_ (grade_sub_le_map e huv)
  have h := grade_sub_le_map e.symm (e.monotone huv)
  simpa [e.symm_apply_apply] using h

/-- Total rank of a graded bounded poset `P`, defined as `grade ℕ (⊤ : P) - grade ℕ (⊥ : P)`. -/
@[expose] def totalRank (P : Type*) [PartialOrder P] [BoundedOrder P] [GradeOrder ℕ P] : ℕ :=
  grade ℕ (⊤ : P) - grade ℕ (⊥ : P)

variable {P Q : Type*} [PartialOrder P] [BoundedOrder P] [GradeOrder ℕ P]
variable [PartialOrder Q] [BoundedOrder Q] [GradeOrder ℕ Q]

/-- Relative rank of `x : P` above `⊥`, defined as `grade ℕ x - grade ℕ (⊥ : P)`. -/
@[expose] def relRank (x : P) : ℕ :=
  grade ℕ x - grade ℕ (⊥ : P)

/-- Relative rank of `⊥` is `0`. -/
@[simp, grind =]
theorem relRank_bot : relRank (⊥ : P) = 0 :=
  Nat.sub_self _

/-- Relative rank of `⊤` equals `totalRank P`. -/
@[simp, grind =]
theorem relRank_top : relRank (⊤ : P) = totalRank P := rfl

/-- When `grade ℕ (⊥ : P) = 0`, `relRank x` agrees with `grade ℕ x`. -/
theorem relRank_eq_grade (hbot : grade ℕ (⊥ : P) = 0) (x : P) : relRank x = grade ℕ x := by
  simp [relRank, hbot]

/-- Relative rank is monotone on `P`. -/
theorem relRank_mono : Monotone (relRank : P → ℕ) := fun _ _ hab ↦
  Nat.sub_le_sub_right (grade_mono hab) _

/-- Relative rank is strictly monotone on `P`. -/
theorem relRank_strictMono : StrictMono (relRank : P → ℕ) := fun _ _ hxy ↦
  Nat.sub_lt_sub_right (grade_mono bot_le) (grade_strictMono hxy)

/-- Every element of `P` has relative rank at most `totalRank P`. -/
theorem relRank_le_totalRank (x : P) : relRank x ≤ totalRank P :=
  relRank_mono le_top

/-- An element has relative rank `0` iff it equals `⊥`. -/
@[simp]
theorem relRank_eq_zero_iff {x : P} : relRank x = 0 ↔ x = ⊥ := by
  refine ⟨fun h ↦ eq_bot_iff.mpr ?_, fun h ↦ by subst h; simp⟩
  by_contra hx
  have hne : x ≠ ⊥ := fun heq ↦ hx heq.le
  have := relRank_strictMono (bot_lt_iff_ne_bot.mpr hne)
  omega

/-- A cover relation `x ⋖ y` increases relative rank by `1`. -/
theorem relRank_covBy {x y : P} (h : x ⋖ y) : relRank y = relRank x + 1 := by
  have hg := Nat.covBy_iff_add_one_eq.mp (CovBy.grade (𝕆 := ℕ) h)
  have hbot : grade ℕ (⊥ : P) ≤ grade ℕ x := grade_mono bot_le
  dsimp only [relRank]
  omega

/-- Difference of relative ranks equals difference of grades for `u ≤ v`. -/
theorem relRank_sub_relRank {u v : P} (huv : u ≤ v) :
    relRank v - relRank u = grade ℕ v - grade ℕ u := by
  have hbu : grade ℕ (⊥ : P) ≤ grade ℕ u := grade_mono bot_le
  have huv_g : grade ℕ u ≤ grade ℕ v := grade_mono huv
  dsimp only [relRank]
  omega

/-- Order isomorphisms between finite graded bounded posets preserve `relRank`. -/
@[simp]
theorem orderIso_relRank_map (e : P ≃o Q) (x : P) : relRank (e x) = relRank x := by
  have h := orderIso_grade_sub_grade_map e (bot_le : (⊥ : P) ≤ x)
  rwa [OrderIso.map_bot] at h

/-- Order isomorphisms between finite graded bounded posets preserve `totalRank`. -/
theorem orderIso_totalRank_map (e : P ≃o Q) : totalRank Q = totalRank P := by
  have htop : e (⊤ : P) = ⊤ := OrderIso.map_top e
  simpa [relRank_top, htop] using orderIso_relRank_map e (⊤ : P)

end GradedRank

section Mobius

private lemma mu_eq_mu_of_instances {P : Type*} [PartialOrder P] (lf₁ lf₂ : LocallyFiniteOrder P)
    (de₁ de₂ : DecidableEq P) (u v : P) :
    (let _ := lf₁; let _ := de₁; IncidenceAlgebra.mu ℤ u v) =
      (let _ := lf₂; let _ := de₂; IncidenceAlgebra.mu ℤ u v) := by
  have hde : de₁ = de₂ := Subsingleton.elim _ _
  subst hde
  have hIco : ∀ a b : P,
      (let _ := lf₁; Finset.Ico a b) = (let _ := lf₂; Finset.Ico a b) := fun a b ↦ by
    ext x
    change (let _ := lf₁; x ∈ Finset.Ico a b) ↔ (let _ := lf₂; x ∈ Finset.Ico a b)
    simp only [Finset.mem_Ico]
  have hf : ∀ (n : ℕ) (a b : P),
      (let _ := lf₂; (Finset.Icc a b).card = n) →
      (let _ := lf₁; let _ := de₁; IncidenceAlgebra.mu ℤ a b) =
        (let _ := lf₂; let _ := de₁; IncidenceAlgebra.mu ℤ a b) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b hcard
      by_cases hab : a = b
      · subst hab
        have h1 : (let _ := lf₁; let _ := de₁; IncidenceAlgebra.mu ℤ a a) = 1 :=
          let _ := lf₁; let _ := de₁; IncidenceAlgebra.mu_self a
        have h2 : (let _ := lf₂; let _ := de₁; IncidenceAlgebra.mu ℤ a a) = 1 :=
          let _ := lf₂; let _ := de₁; IncidenceAlgebra.mu_self a
        rw [h1, h2]
      · have h1 : (let _ := lf₁; let _ := de₁; IncidenceAlgebra.mu ℤ a b) =
            -∑ x ∈ (let _ := lf₁; Finset.Ico a b),
              (let _ := lf₁; let _ := de₁; IncidenceAlgebra.mu ℤ a x) :=
          let _ := lf₁; let _ := de₁; IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hab
        have h2 : (let _ := lf₂; let _ := de₁; IncidenceAlgebra.mu ℤ a b) =
            -∑ x ∈ (let _ := lf₂; Finset.Ico a b),
              (let _ := lf₂; let _ := de₁; IncidenceAlgebra.mu ℤ a x) :=
          let _ := lf₂; let _ := de₁; IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hab
        rw [h1, h2, hIco a b]
        congr 1
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx_mem : a ≤ x ∧ x < b := by
          change x ∈ (let _ := lf₂; Finset.Ico a b) at hx
          exact (let _ := lf₂; Finset.mem_Ico).mp hx
        let _ := lf₂
        have hss : Finset.Icc a x ⊂ Finset.Icc a b := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩
          · exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hy).1,
              (Finset.mem_Icc.mp hy).2.trans hx_mem.2.le⟩
          · have hb_in : b ∈ Finset.Icc a x :=
              heq ▸ Finset.mem_Icc.mpr ⟨hx_mem.1.trans hx_mem.2.le, le_rfl⟩
            exact not_le_of_gt hx_mem.2 (Finset.mem_Icc.mp hb_in).2
        exact ih (Finset.Icc a x).card (hcard ▸ Finset.card_lt_card hss) a x rfl
  exact hf _ u v rfl

variable {P Q : Type*} [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q]

/-- The order-theoretic Möbius function `μ(u, v)` on any finite poset `P`, constructed via
`IncidenceAlgebra.mu ℤ u v` with classical decidability and locally finite intervals. -/
noncomputable def posetMu (u v : P) : ℤ :=
  let _ : DecidableEq P := Classical.decEq P
  let _ : LocallyFiniteOrder P := LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _
  IncidenceAlgebra.mu ℤ u v

/-- Definitional unfolding of `posetMu`. -/
theorem posetMu_def (u v : P) :
    posetMu u v =
      (let _ : DecidableEq P := Classical.decEq P
       let _ : LocallyFiniteOrder P := LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _
       IncidenceAlgebra.mu ℤ u v) := by
  rw [posetMu]

/-- For any explicit `[DecidableEq P] [LocallyFiniteOrder P]`, `posetMu u v` agrees with
`IncidenceAlgebra.mu ℤ u v`. -/
theorem posetMu_eq_mu [DecidableEq P] [LocallyFiniteOrder P] (u v : P) :
    posetMu u v = IncidenceAlgebra.mu ℤ u v := by
  rw [posetMu_def]
  exact mu_eq_mu_of_instances _ _ _ _ u v

/-- Diagonal Möbius value: `posetMu u u = 1`. -/
@[simp, grind =]
theorem posetMu_self (u : P) : posetMu u u = 1 := by
  classical
  let instLF : LocallyFiniteOrder P := LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _
  let _ := instLF
  rw [posetMu_eq_mu, IncidenceAlgebra.mu_self]

/-- Off-support Möbius value: `posetMu u v = 0` when `¬ u ≤ v`. -/
theorem posetMu_of_not_le {u v : P} (h : ¬ u ≤ v) : posetMu u v = 0 := by
  classical
  let instLF : LocallyFiniteOrder P := LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _
  let _ := instLF
  rw [posetMu_eq_mu]
  exact IncidenceAlgebra.apply_eq_zero_of_not_le h _

/-- Left `Icc` Möbius orthogonality. -/
theorem sum_Icc_posetMu_left [DecidableEq P] [LocallyFiniteOrder P] (u v : P) :
    ∑ x ∈ Icc u v, posetMu x v = if u = v then 1 else 0 := by
  simp_rw [posetMu_eq_mu]
  exact IncidenceAlgebra.sum_Icc_mu_left u v

/-- Right `Icc` Möbius orthogonality. -/
theorem sum_Icc_posetMu_right [DecidableEq P] [LocallyFiniteOrder P] (u v : P) :
    ∑ x ∈ Icc u v, posetMu u x = if u = v then 1 else 0 := by
  simp_rw [posetMu_eq_mu]
  exact IncidenceAlgebra.sum_Icc_mu_right u v

/-- Left-recursive `Ico` recurrence for `posetMu` when `u ≠ v`. -/
theorem posetMu_eq_neg_sum_Ico_of_ne [LocallyFiniteOrder P] {u v : P} (huv : u ≠ v) :
    posetMu u v = -∑ x ∈ Ico u v, posetMu u x := by
  classical
  rw [posetMu_eq_mu, IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne huv]
  simp_rw [posetMu_eq_mu]

/-- Right-recursive `Ioc` recurrence for `posetMu` when `u ≠ v`. -/
theorem posetMu_eq_neg_sum_Ioc_of_ne [LocallyFiniteOrder P] {u v : P} (huv : u ≠ v) :
    posetMu u v = -∑ x ∈ Ioc u v, posetMu x v := by
  classical
  rw [posetMu_eq_mu, IncidenceAlgebra.mu_eq_neg_sum_Ioc_of_ne huv]
  simp_rw [posetMu_eq_mu]

/-- Uniqueness principle for `posetMu u v`: any function `f : P → P → ℤ` satisfying `f u u = 1`
and `∑ x ∈ Icc u v, f u x = 0` for every `u < v` agrees with `posetMu u v` on all `u ≤ v`. -/
theorem posetMu_eq_of_eq_one_of_sum_Icc_eq_zero [LocallyFiniteOrder P]
    (f : P → P → ℤ) (hdiag : ∀ u, f u u = 1)
    (hsum : ∀ ⦃u v : P⦄, u < v → ∑ x ∈ Icc u v, f u x = 0) {u v : P} (huv : u ≤ v) :
    posetMu u v = f u v := by
  classical
  suffices h : ∀ (n : ℕ) (w : P), u ≤ w → (Icc u w).card = n → posetMu u w = f u w from
    h _ v huv rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro w huw hcard
    rcases eq_or_lt_of_le huw with rfl | hlt
    · rw [posetMu_self, hdiag]
    · have hIcc_eq : Icc u w = insert w (Ico u w) := by
        ext x
        simp only [mem_Icc, mem_insert, mem_Ico]
        exact ⟨fun ⟨hux, hxw⟩ ↦ (eq_or_lt_of_le hxw).elim Or.inl fun h ↦ Or.inr ⟨hux, h⟩,
          fun h ↦ h.elim (fun heq ↦ by subst heq; exact ⟨huw, le_rfl⟩)
            fun ⟨hux, hxw⟩ ↦ ⟨hux, hxw.le⟩⟩
      have hnot : w ∉ Ico u w := fun h ↦ (mem_Ico.mp h).2.false
      have h0 : f u w + ∑ x ∈ Ico u w, f u x = 0 := by
        have hs := hsum hlt
        rwa [hIcc_eq, sum_insert hnot] at hs
      have hIH : ∑ x ∈ Ico u w, posetMu u x = ∑ x ∈ Ico u w, f u x := by
        refine sum_congr rfl fun x hx ↦ ?_
        obtain ⟨hux, hxw⟩ := mem_Ico.mp hx
        have hss : Icc u x ⊂ Icc u w := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩
          · exact mem_Icc.mpr ⟨(mem_Icc.mp hy).1, (mem_Icc.mp hy).2.trans hxw.le⟩
          · have hw_in : w ∈ Icc u x := by rw [heq]; exact mem_Icc.mpr ⟨huw, le_rfl⟩
            exact not_le_of_gt hxw (mem_Icc.mp hw_in).2
        exact ih (Icc u x).card (hcard ▸ Finset.card_lt_card hss) x hux rfl
      rw [posetMu_eq_neg_sum_Ico_of_ne hlt.ne, hIH]
      omega

/-- Order isomorphisms preserve `posetMu`. -/
@[simp]
theorem orderIso_posetMu_map (e : P ≃o Q) (u v : P) : posetMu (e u) (e v) = posetMu u v := by
  by_cases huv : u ≤ v
  · classical
    let instLFP : LocallyFiniteOrder P := LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _
    let instLFQ : LocallyFiniteOrder Q := LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _
    let _ := instLFP
    let _ := instLFQ
    symm
    refine posetMu_eq_of_eq_one_of_sum_Icc_eq_zero (fun a b ↦ posetMu (e a) (e b))
      (fun a ↦ posetMu_self (e a)) (fun a b hab ↦ ?_) huv
    have hsum : ∑ y ∈ Icc (e a) (e b), posetMu (e a) y = 0 := by
      rw [sum_Icc_posetMu_right]
      simp [(e.strictMono hab).ne]
    rw [← hsum]
    refine sum_bij (fun x _ ↦ e x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
    · exact mem_Icc.mpr ⟨e.monotone (mem_Icc.mp hx).1, e.monotone (mem_Icc.mp hx).2⟩
    · refine ⟨e.symm y, mem_Icc.mpr ⟨?_, ?_⟩, e.apply_symm_apply y⟩
      · simpa [e.symm_apply_apply] using e.symm.monotone (mem_Icc.mp hy).1
      · simpa [e.symm_apply_apply] using e.symm.monotone (mem_Icc.mp hy).2
  · rw [posetMu_of_not_le huv, posetMu_of_not_le (fun h ↦ huv (e.map_rel_iff.mp h))]

end Mobius

/-! ### 2. Poincaré, Characteristic, and Reduced Characteristic Polynomials -/

section IntervalPolys

variable {P Q : Type*} [PartialOrder P] [Finite P] [GradeOrder ℕ P]
variable [PartialOrder Q] [Finite Q] [GradeOrder ℕ Q]

/-- Interval Poincaré polynomial $\mathrm{Poin}_{[u,v]}(q) = \sum_{x \in [u,v]} \mu(u,x)
(-q)^{\mathrm{grade}(x) - \mathrm{grade}(u)}$. -/
noncomputable def intervalPoin (u v : P) : ℤ[X] :=
  let _ : DecidableEq P := Classical.decEq P
  let _ : LocallyFiniteOrder P := LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _
  ∑ x ∈ Icc u v, C (posetMu u x) * (-X) ^ (grade ℕ x - grade ℕ u)

/-- Interval characteristic polynomial $\chi_{[u,v]}(q) = \sum_{x \in [u,v]} \mu(u,x)
q^{\mathrm{grade}(v) - \mathrm{grade}(x)}$. -/
noncomputable def intervalChi (u v : P) : ℤ[X] :=
  let _ : DecidableEq P := Classical.decEq P
  let _ : LocallyFiniteOrder P := LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _
  ∑ x ∈ Icc u v, C (posetMu u x) * X ^ (grade ℕ v - grade ℕ x)

/-- Interval reduced characteristic polynomial $\overline{\chi}_{[u,v]}(q) =
\chi_{[u,v]}(q) / (q - 1)$. -/
noncomputable def intervalReducedChi (u v : P) : ℤ[X] :=
  intervalChi u v /ₘ (X - 1)

private lemma eval_sum_eq {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (a : ℤ) :
    (∑ i ∈ s, f i).eval a = ∑ i ∈ s, (f i).eval a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, sum_insert hi, eval_add, ih]

/-- Explicit sum formula for `intervalPoin` using an ambient `LocallyFiniteOrder P`. -/
theorem intervalPoin_eq_sum [LocallyFiniteOrder P] (u v : P) :
    intervalPoin u v = ∑ x ∈ Icc u v, C (posetMu u x) * (-X) ^ (grade ℕ x - grade ℕ u) := by
  classical
  rw [intervalPoin]
  congr 1
  ext x
  simp

/-- Explicit sum formula for `intervalChi` using an ambient `LocallyFiniteOrder P`. -/
theorem intervalChi_eq_sum [LocallyFiniteOrder P] (u v : P) :
    intervalChi u v = ∑ x ∈ Icc u v, C (posetMu u x) * X ^ (grade ℕ v - grade ℕ x) := by
  classical
  rw [intervalChi]
  congr 1
  ext x
  simp

/-- Explicit division formula for `intervalReducedChi`. -/
theorem intervalReducedChi_def (u v : P) :
    intervalReducedChi u v = intervalChi u v /ₘ (X - 1) := by
  rw [intervalReducedChi]

/-- Evaluating `intervalPoin u v` at `0` equals `1` whenever `u ≤ v`. -/
@[simp]
theorem eval_zero_intervalPoin {u v : P} (huv : u ≤ v) : (intervalPoin u v).eval 0 = 1 := by
  classical
  let instLF : LocallyFiniteOrder P := LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _
  let _ := instLF
  rw [intervalPoin_eq_sum, eval_sum_eq]
  have hu : u ∈ Icc u v := mem_Icc.mpr ⟨le_rfl, huv⟩
  rw [sum_eq_single u (fun x hx hne ↦ ?_) (fun h ↦ absurd hu h)]
  · simp [posetMu_self]
  · have hlt : u < x := lt_of_le_of_ne (mem_Icc.mp hx).1 hne.symm
    have hgt : 0 < grade ℕ x - grade ℕ u := Nat.sub_pos_of_lt (grade_strictMono hlt)
    simp [zero_pow hgt.ne']

/-- Evaluating `intervalChi u v` at `1` equals `0` whenever `u < v`. -/
@[simp]
theorem eval_one_intervalChi {u v : P} (huv : u < v) : (intervalChi u v).eval 1 = 0 := by
  classical
  let instLF : LocallyFiniteOrder P := LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _
  let _ := instLF
  rw [intervalChi_eq_sum, eval_sum_eq]
  simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
  rw [sum_Icc_posetMu_right u v]
  simp [huv.ne]

/-- For `u < v`, `(X - 1)` divides `intervalChi u v`. -/
theorem X_sub_one_dvd_intervalChi {u v : P} (huv : u < v) : (X - 1) ∣ intervalChi u v := by
  rw [show (X - 1 : ℤ[X]) = X - C (1 : ℤ) by simp, Polynomial.dvd_iff_isRoot, IsRoot.def]
  exact eval_one_intervalChi huv

/-- For `u < v`, `(X - 1) * intervalReducedChi u v = intervalChi u v`. -/
theorem X_sub_one_mul_intervalReducedChi {u v : P} (huv : u < v) :
    (X - 1) * intervalReducedChi u v = intervalChi u v := by
  rw [intervalReducedChi_def, show (X - 1 : ℤ[X]) = X - C (1 : ℤ) by simp]
  have hmod : intervalChi u v %ₘ (X - C (1 : ℤ)) = 0 := by
    rw [modByMonic_X_sub_C_eq_C_eval, eval_one_intervalChi huv, C_0]
  have hdiv := modByMonic_add_div (intervalChi u v) (X - C (1 : ℤ))
  rwa [hmod, zero_add] at hdiv

/-- Degree bound `(intervalPoin u v).natDegree ≤ grade ℕ v - grade ℕ u`. -/
theorem natDegree_intervalPoin_le (u v : P) :
    (intervalPoin u v).natDegree ≤ grade ℕ v - grade ℕ u := by
  classical
  let instLF : LocallyFiniteOrder P := LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _
  let _ := instLF
  rw [intervalPoin_eq_sum]
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun x hx ↦ ?_)
  refine (natDegree_C_mul_le _ _).trans ?_
  have hgx : grade ℕ x - grade ℕ u ≤ grade ℕ v - grade ℕ u :=
    Nat.sub_le_sub_right (grade_mono (mem_Icc.mp hx).2) _
  have hneg : ((-X : ℤ[X]) ^ (grade ℕ x - grade ℕ u)).natDegree ≤ grade ℕ x - grade ℕ u := by
    rw [neg_eq_neg_one_mul, mul_pow]
    refine natDegree_mul_le.trans ?_
    have hpow : ((-1 : ℤ[X]) ^ (grade ℕ x - grade ℕ u)).natDegree = 0 := by
      rw [show (-1 : ℤ[X]) = C (-1) by simp, ← map_pow, natDegree_C]
    simp [hpow]
  exact hneg.trans hgx

/-- Degree bound `(intervalChi u v).natDegree ≤ grade ℕ v - grade ℕ u`. -/
theorem natDegree_intervalChi_le (u v : P) :
    (intervalChi u v).natDegree ≤ grade ℕ v - grade ℕ u := by
  classical
  let instLF : LocallyFiniteOrder P := LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _
  let _ := instLF
  rw [intervalChi_eq_sum]
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun x hx ↦ ?_)
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact Nat.sub_le_sub_left (grade_mono (mem_Icc.mp hx).1) _

/-- Degree bound `(intervalReducedChi u v).natDegree ≤ grade ℕ v - grade ℕ u - 1`. -/
theorem natDegree_intervalReducedChi_le (u v : P) :
    (intervalReducedChi u v).natDegree ≤ grade ℕ v - grade ℕ u - 1 := by
  rw [intervalReducedChi_def, show (X - 1 : ℤ[X]) = X - C (1 : ℤ) by simp,
    natDegree_divByMonic _ (monic_X_sub_C (1 : ℤ)), natDegree_X_sub_C]
  exact Nat.sub_le_sub_right (natDegree_intervalChi_le u v) 1

private lemma reflect_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (N : ℕ) :
    Polynomial.reflect N (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.reflect N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, sum_insert hi, reflect_add, ih]

private lemma reflect_C_mul_X_pow (c : ℤ) {k N : ℕ} (hk : k ≤ N) :
    Polynomial.reflect N (C c * X ^ k) = C c * X ^ (N - k) := by
  have h1 : (C c).natDegree ≤ 0 := (natDegree_C c).le
  have h2 : (X ^ k : ℤ[X]).natDegree ≤ k := natDegree_X_pow_le k
  rw [show N = 0 + (N - k + k) by omega,
    reflect_mul (C c) (X ^ k) h1 (h2.trans (Nat.le_add_left k (N - k))), reflect_C]
  simp

/-- Reflection identity between `intervalPoin` and `intervalChi`:
`reflect (grade ℕ v - grade ℕ u) ((intervalPoin u v).comp (-X)) = intervalChi u v`. -/
theorem reflect_intervalPoin_comp_neg_X (u v : P) :
    Polynomial.reflect (grade ℕ v - grade ℕ u) ((intervalPoin u v).comp (-X)) =
      intervalChi u v := by
  classical
  let instLF : LocallyFiniteOrder P := LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _
  let _ := instLF
  rw [intervalPoin_eq_sum, intervalChi_eq_sum, Polynomial.sum_comp]
  have hcomp : ∀ x ∈ Icc u v,
      (C (posetMu u x) * (-X) ^ (grade ℕ x - grade ℕ u)).comp (-X) =
        C (posetMu u x) * X ^ (grade ℕ x - grade ℕ u) := fun x _ ↦ by
    simp [mul_comp, pow_comp]
  rw [sum_congr rfl hcomp, reflect_sum]
  refine sum_congr rfl fun x hx ↦ ?_
  have hgx_ge : grade ℕ u ≤ grade ℕ x := grade_mono (mem_Icc.mp hx).1
  have hgx_le : grade ℕ x ≤ grade ℕ v := grade_mono (mem_Icc.mp hx).2
  rw [reflect_C_mul_X_pow _ (Nat.sub_le_sub_right hgx_le _)]
  congr 2
  omega

/-- Reflection identity linking `intervalReducedChi` and `intervalPoin`: for `u < v`,
`(1 - X) * reflect (grade ℕ v - grade ℕ u - 1) (intervalReducedChi u v) =
  (intervalPoin u v).comp (-X)`. -/
theorem one_sub_X_mul_reflect_intervalReducedChi {u v : P} (huv : u < v) :
    (1 - X) * Polynomial.reflect (grade ℕ v - grade ℕ u - 1) (intervalReducedChi u v) =
      (intervalPoin u v).comp (-X) := by
  set d := grade ℕ v - grade ℕ u
  have hd : 1 ≤ d := Nat.sub_pos_of_lt (grade_strictMono huv)
  have href : Polynomial.reflect d (intervalChi u v) = (intervalPoin u v).comp (-X) := by
    rw [← reflect_intervalPoin_comp_neg_X u v, reflect_reflect]
  have hXsub : Polynomial.reflect 1 (X - 1 : ℤ[X]) = 1 - X := by
    rw [show (X - 1 : ℤ[X]) = C (1 : ℤ) * X ^ 1 + C (-1 : ℤ) * X ^ 0 by
        simp [sub_eq_add_neg],
      reflect_add, reflect_C_mul_X_pow 1 (by omega), reflect_C_mul_X_pow (-1) (by omega)]
    simp [sub_eq_add_neg]
  have hnd1 : (X - 1 : ℤ[X]).natDegree ≤ 1 := natDegree_X_sub_C_le 1
  have hnd2 : (intervalReducedChi u v).natDegree ≤ d - 1 := natDegree_intervalReducedChi_le u v
  have hmul := reflect_mul (X - 1) (intervalReducedChi u v) hnd1 hnd2
  rw [show 1 + (d - 1) = d by omega, X_sub_one_mul_intervalReducedChi huv, href, hXsub] at hmul
  exact hmul.symm

/-- Order isomorphisms preserve `intervalPoin`. -/
@[simp]
theorem orderIso_intervalPoin_map (e : P ≃o Q) (u v : P) :
    intervalPoin (e u) (e v) = intervalPoin u v := by
  classical
  let instLFP : LocallyFiniteOrder P := LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _
  let instLFQ : LocallyFiniteOrder Q := LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _
  let _ := instLFP
  let _ := instLFQ
  rw [intervalPoin_eq_sum, intervalPoin_eq_sum]
  symm
  refine sum_bij (fun x _ ↦ e x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun y hy ↦ ?_) (fun x hx ↦ ?_)
  · exact mem_Icc.mpr ⟨e.monotone (mem_Icc.mp hx).1, e.monotone (mem_Icc.mp hx).2⟩
  · refine ⟨e.symm y, mem_Icc.mpr ⟨?_, ?_⟩, e.apply_symm_apply y⟩
    · simpa [e.symm_apply_apply] using e.symm.monotone (mem_Icc.mp hy).1
    · simpa [e.symm_apply_apply] using e.symm.monotone (mem_Icc.mp hy).2
  · rw [orderIso_posetMu_map, orderIso_grade_sub_grade_map e (mem_Icc.mp hx).1]

/-- Order isomorphisms preserve `intervalChi`. -/
@[simp]
theorem orderIso_intervalChi_map (e : P ≃o Q) (u v : P) :
    intervalChi (e u) (e v) = intervalChi u v := by
  classical
  let instLFP : LocallyFiniteOrder P := LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _
  let instLFQ : LocallyFiniteOrder Q := LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _
  let _ := instLFP
  let _ := instLFQ
  rw [intervalChi_eq_sum, intervalChi_eq_sum]
  symm
  refine sum_bij (fun x _ ↦ e x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun y hy ↦ ?_) (fun x hx ↦ ?_)
  · exact mem_Icc.mpr ⟨e.monotone (mem_Icc.mp hx).1, e.monotone (mem_Icc.mp hx).2⟩
  · refine ⟨e.symm y, mem_Icc.mpr ⟨?_, ?_⟩, e.apply_symm_apply y⟩
    · simpa [e.symm_apply_apply] using e.symm.monotone (mem_Icc.mp hy).1
    · simpa [e.symm_apply_apply] using e.symm.monotone (mem_Icc.mp hy).2
  · rw [orderIso_posetMu_map, orderIso_grade_sub_grade_map e (mem_Icc.mp hx).2]

/-- Order isomorphisms preserve `intervalReducedChi`. -/
@[simp]
theorem orderIso_intervalReducedChi_map (e : P ≃o Q) (u v : P) :
    intervalReducedChi (e u) (e v) = intervalReducedChi u v := by
  rw [intervalReducedChi_def, intervalReducedChi_def, orderIso_intervalChi_map]

end IntervalPolys

section PosetPolys

/-- Poincaré polynomial of a finite graded bounded poset `P`:
$\mathrm{Poin}_P(q) = \sum_{F \in P} \mu(\hat{0}, F) (-q)^{\mathrm{rank}(F)}$. -/
noncomputable def poinPoly (P : Type*) [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] : ℤ[X] :=
  intervalPoin (⊥ : P) ⊤

/-- Characteristic polynomial of a finite graded bounded poset `P`:
$\chi_P(q) = \sum_{F \in P} \mu(\hat{0}, F) q^{\mathrm{rank}(P) - \mathrm{rank}(F)}$. -/
noncomputable def chiPoly (P : Type*) [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] : ℤ[X] :=
  intervalChi (⊥ : P) ⊤

/-- Reduced characteristic polynomial $\overline{\chi}_P(q) = \chi_P(q) / (q - 1)$. -/
noncomputable def reducedChiPoly (P : Type*) [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] : ℤ[X] :=
  intervalReducedChi (⊥ : P) ⊤

/-- Sum formula for `poinPoly P` over `Fintype.elems` when `[Fintype P]`. -/
theorem poinPoly_eq_sum {P : Type*} [PartialOrder P] [BoundedOrder P] [Fintype P]
    [GradeOrder ℕ P] :
    poinPoly P = ∑ F : P, C (posetMu (⊥ : P) F) * (-X) ^ relRank F := by
  classical
  let instLF : LocallyFiniteOrder P := LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _
  let _ := instLF
  rw [poinPoly, intervalPoin_eq_sum]
  have hIcc : Icc (⊥ : P) ⊤ = univ := by ext x; simp
  rw [hIcc]
  rfl

/-- Sum formula for `chiPoly P` over `Fintype.elems` when `[Fintype P]`. -/
theorem chiPoly_eq_sum {P : Type*} [PartialOrder P] [BoundedOrder P] [Fintype P]
    [GradeOrder ℕ P] :
    chiPoly P = ∑ F : P, C (posetMu (⊥ : P) F) * X ^ (totalRank P - relRank F) := by
  classical
  let instLF : LocallyFiniteOrder P := LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _
  let _ := instLF
  rw [chiPoly, intervalChi_eq_sum]
  have hIcc : Icc (⊥ : P) ⊤ = univ := by ext x; simp
  rw [hIcc]
  refine sum_congr rfl fun F _ ↦ ?_
  have hbot : grade ℕ (⊥ : P) ≤ grade ℕ F := grade_mono bot_le
  have htop : grade ℕ F ≤ grade ℕ (⊤ : P) := grade_mono le_top
  congr 2
  dsimp only [totalRank, relRank]
  omega

variable {P Q : Type*} [PartialOrder P] [BoundedOrder P] [Finite P] [GradeOrder ℕ P]
variable [PartialOrder Q] [BoundedOrder Q] [Finite Q] [GradeOrder ℕ Q]

/-- Definitional unfolding of `reducedChiPoly`. -/
theorem reducedChiPoly_def : reducedChiPoly P = chiPoly P /ₘ (X - 1) := by
  rw [reducedChiPoly, chiPoly, intervalReducedChi_def]

/-- Evaluating `poinPoly P` at `0` equals `1`. -/
@[simp]
theorem eval_zero_poinPoly : (poinPoly P).eval 0 = 1 :=
  eval_zero_intervalPoin bot_le

/-- When `1 ≤ totalRank P`, `(X - 1) * reducedChiPoly P = chiPoly P`. -/
theorem X_sub_one_mul_reducedChiPoly (hr : 1 ≤ totalRank P) :
    (X - 1) * reducedChiPoly P = chiPoly P := by
  have hlt : (⊥ : P) < ⊤ := by
    refine lt_of_le_of_ne bot_le fun heq ↦ ?_
    have : totalRank P = 0 := by simp [totalRank, heq]
    omega
  exact X_sub_one_mul_intervalReducedChi hlt

/-- Degree bound `(reducedChiPoly P).natDegree ≤ totalRank P - 1`. -/
theorem natDegree_reducedChiPoly_le : (reducedChiPoly P).natDegree ≤ totalRank P - 1 :=
  natDegree_intervalReducedChi_le (⊥ : P) ⊤

/-- Order isomorphisms preserve `poinPoly`, `chiPoly`, and `reducedChiPoly`. -/
theorem orderIso_poinPoly_map (e : P ≃o Q) : poinPoly Q = poinPoly P := by
  rw [poinPoly, poinPoly, ← e.map_bot, ← e.map_top, orderIso_intervalPoin_map]

theorem orderIso_chiPoly_map (e : P ≃o Q) : chiPoly Q = chiPoly P := by
  rw [chiPoly, chiPoly, ← e.map_bot, ← e.map_top, orderIso_intervalChi_map]

theorem orderIso_reducedChiPoly_map (e : P ≃o Q) : reducedChiPoly Q = reducedChiPoly P := by
  rw [reducedChiPoly, reducedChiPoly, ← e.map_bot, ← e.map_top, orderIso_intervalReducedChi_map]

end PosetPolys

end Papers.arxiv_2406_18932
