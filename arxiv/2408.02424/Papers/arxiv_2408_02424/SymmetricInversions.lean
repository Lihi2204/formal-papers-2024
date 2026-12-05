module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Kessouri, Moussa Ahmia, Hasan Arslan,
   Salim Mesbahi, "Combinatorics of $q$-Mahonian numbers of type $B$ and log-concavity",
   arXiv:2408.02424, https://arxiv.org/abs/2408.02424v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Data.Fintype.Perm
public import TauCeti.Data.Finset.Inversions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Symmetric-Group Inversions, Lehmer Code, and Inversion Generating Function

This module formalizes the inversion-statistic preliminaries on `Equiv.Perm (Fin n)` from Section 2
of Kessouri, Ahmia, Arslan, and Mesbahi (`arXiv:2408.02424v1`) on canonical shared carriers
(`Finset.inversions`, `QAnalogue.qInt`, `QAnalogue.qFactorial`):

- Inversion set `symmInvSet σ = Finset.univ.inversions σ` and inversion number `symmInv σ`.
- Value reversal complementation `symmInv (Fin.revPerm * σ) + symmInv σ = n.choose 2`, proving
  `Fin.revPerm` achieves the maximum inversion count `n.choose 2`.
- Product generating function `sum_perm_pow_symmInv`:
  $\sum_{\sigma \in S_n} q^{\mathrm{inv}(\sigma)} = [n]_q!$.
- Right-to-left Lehmer code equivalence
  `lehmerCode n : Equiv.Perm (Fin n) ≃ ((j : Fin n) → Fin (j.1 + 1))`
  and additive inversion identity `symmInv_eq_sum_lehmerCode`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2408.02424v1`, lines 155–196):
- Inversion statistic (lines 158–160): `symmInvSet`, `symmInv`.
- Generating identity in `\label{Im}` (lines 171–176): `sum_perm_pow_symmInv`.
- Maximum inversion permutation (lines 188–192): `symmInv_revPerm`, `symmInv_le_choose_two`.
- Lehmer code for balls-in-boxes (line 184): `lehmerCode`, `symmInv_eq_sum_lehmerCode`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2408_02424

section SymmInversions

variable {n : ℕ}

/-- The set of inversions `Inv(σ) = {(i, j) | i < j ∧ σ j < σ i}` of `σ : Equiv.Perm (Fin n)`. -/
def symmInvSet (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.inversions σ

lemma symmInvSet_def (σ : Equiv.Perm (Fin n)) : symmInvSet σ = Finset.univ.inversions σ := by
  rfl

@[simp, grind =] theorem mem_symmInvSet_iff {σ : Equiv.Perm (Fin n)} {p : Fin n × Fin n} :
    p ∈ symmInvSet σ ↔ p.1 < p.2 ∧ σ p.2 < σ p.1 := by
  simp [symmInvSet_def]

/-- The inversion number `inv(σ) = |Inv(σ)|` of a permutation `σ : Equiv.Perm (Fin n)`. -/
def symmInv (σ : Equiv.Perm (Fin n)) : ℕ := #(symmInvSet σ)

lemma symmInv_def (σ : Equiv.Perm (Fin n)) : symmInv σ = #(Finset.univ.inversions σ) := by
  rfl

@[simp] theorem symmInv_one (n : ℕ) : symmInv (1 : Equiv.Perm (Fin n)) = 0 := by
  simp [symmInv_def, Finset.inversions_eq_empty_of_monotone monotone_id]

@[simp] theorem symmInv_zero (σ : Equiv.Perm (Fin 0)) : symmInv σ = 0 := by
  simp [symmInv_def]

@[simp] theorem symmInv_one_fin (σ : Equiv.Perm (Fin 1)) : symmInv σ = 0 := by
  have h : σ = 1 := Subsingleton.elim σ 1
  subst h
  exact symmInv_one 1

/-- Reversing values via `Fin.revPerm * σ` complements inversions against `n.choose 2`. -/
theorem symmInv_revPerm_mul_add (σ : Equiv.Perm (Fin n)) :
    symmInv (Fin.revPerm * σ) + symmInv σ = n.choose 2 := by
  let revσ : Equiv.Perm (Fin n) := Fin.revPerm * σ
  change symmInv revσ + symmInv σ = n.choose 2
  rw [symmInv_def, symmInv_def, Finset.inversions_univ, Finset.inversions_univ]
  let P : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
  have hdisj : Disjoint (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧
        revσ p.2 < revσ p.1)
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1) := by
    rw [Finset.disjoint_filter]
    intro p _ ⟨_, h1⟩ ⟨_, h2⟩
    simp only [revσ, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev] at h1
    exact lt_asymm h1 h2
  have hunion : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧
        revσ p.2 < revσ p.1) ∪
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1) = P := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      revσ, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev, P]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hp
      have hne : σ p.2 ≠ σ p.1 := fun h ↦ (ne_of_lt hp).symm (σ.injective h)
      exact (lt_or_gt_of_ne hne).symm.imp (fun h ↦ ⟨hp, h⟩) (fun h ↦ ⟨hp, h⟩)
  rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hbij : P.card = #(Finset.univ.powersetCard 2 : Finset (Finset (Fin n))) := by
    refine Finset.card_bij (fun p _ ↦ {p.1, p.2}) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      (fun s hs ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hp
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hp)⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hp₁ hp₂
      have hp1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
      have hp2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
      rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
      have hlt₁ : a₁.1 < b₁.1 := hp₁
      have hlt₂ : a₂.1 < b₂.1 := hp₂
      have hp1' : a₁.1 = a₂.1 ∨ a₁.1 = b₂.1 := hp1.imp (congrArg Fin.val) (congrArg Fin.val)
      have hp2' : b₁.1 = a₂.1 ∨ b₁.1 = b₂.1 := hp2.imp (congrArg Fin.val) (congrArg Fin.val)
      ext <;> omega
    · rw [Finset.mem_powersetCard] at hs
      rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), by simp [P, hlt], rfl⟩
      · exact ⟨(b, a), by simp [P, hgt], Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The reversal permutation `Fin.revPerm` achieves the maximum inversion count `n.choose 2`. -/
@[simp] theorem symmInv_revPerm (n : ℕ) :
    symmInv (Fin.revPerm : Equiv.Perm (Fin n)) = n.choose 2 := by
  have h := symmInv_revPerm_mul_add (1 : Equiv.Perm (Fin n))
  simpa using h

/-- Sharp upper bound `symmInv σ ≤ n.choose 2` on `Equiv.Perm (Fin n)`. -/
theorem symmInv_le_choose_two (σ : Equiv.Perm (Fin n)) : symmInv σ ≤ n.choose 2 := by
  have h := symmInv_revPerm_mul_add σ
  omega

private def finComplEquiv (p : Fin (n + 1)) : Fin n ≃ {x : Fin (n + 1) // x ≠ p} where
  toFun i := ⟨p.succAbove i, Fin.succAbove_ne p i⟩
  invFun x :=
    if h : x.1 < p then ⟨x.1.1, by have := p.isLt; have hx : x.1.1 < p.1 := h; omega⟩
    else ⟨x.1.1 - 1, by
      have hxlt := x.1.isLt; have hxne : x.1.1 ≠ p.1 := fun hv ↦ x.2 (Fin.ext hv)
      have hple : p.1 ≤ x.1.1 := le_of_not_gt h; omega⟩
  left_inv i := by
    dsimp only
    by_cases hi : i.castSucc < p
    · have hsa := Fin.succAbove_of_castSucc_lt p i hi
      simp only [hsa, hi, ↓reduceDIte, Fin.val_castSucc]
    · have hle := le_of_not_gt hi
      have hsa := Fin.succAbove_of_le_castSucc p i hle
      have hnlt : ¬ (i.succ < p) := not_lt_of_ge (hle.trans (Fin.castSucc_lt_succ (i := i)).le)
      simp only [hsa, hnlt, ↓reduceDIte, Fin.val_succ, Nat.add_sub_cancel]
  right_inv x := by
    ext; dsimp only
    by_cases hx : x.1 < p
    · simp only [hx, ↓reduceDIte]
      have hcs : (⟨x.1.1, by have := p.isLt; have hx' : x.1.1 < p.1 := hx; omega⟩ :
          Fin n).castSucc < p := hx
      rw [Fin.succAbove_of_castSucc_lt p _ hcs]; rfl
    · simp only [hx, ↓reduceDIte]
      have hxne : x.1.1 ≠ p.1 := fun hv ↦ x.2 (Fin.ext hv)
      have hple : p.1 < x.1.1 := lt_of_le_of_ne (le_of_not_gt hx) hxne.symm
      have hx1 : p.1 ≤ x.1.1 - 1 := by omega
      have hcs : p ≤ (⟨x.1.1 - 1, by have := x.1.isLt; omega⟩ : Fin n).castSucc := by
        rw [Fin.le_def, Fin.val_castSucc]; exact hx1
      rw [Fin.succAbove_of_le_castSucc p _ hcs, Fin.val_succ]
      dsimp only
      omega

/-- Insert value `q` at the end `Fin.last n` of `τ : Equiv.Perm (Fin n)`. -/
def permInsertLast (τ : Equiv.Perm (Fin n)) (q : Fin (n + 1)) :
    Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases q (fun i ↦ q.succAbove (τ i))
  invFun x :=
    if hx : x = q then Fin.last n
    else (τ.symm ((finComplEquiv q).symm ⟨x, hx⟩)).castSucc
  left_inv k := by
    refine Fin.lastCases (by simp) (fun i ↦ ?_) k
    simp only [Fin.lastCases_castSucc, Fin.succAbove_ne, ↓reduceDIte]
    have hsymm : (finComplEquiv q).symm ⟨q.succAbove (τ i), Fin.succAbove_ne q (τ i)⟩ = τ i :=
      (finComplEquiv q).symm_apply_apply (τ i)
    rw [hsymm, τ.symm_apply_apply]
  right_inv x := by
    by_cases hx : x = q
    · subst hx; simp
    · simp only [hx, ↓reduceDIte, Fin.lastCases_castSucc, τ.apply_symm_apply]
      exact congrArg Subtype.val ((finComplEquiv q).apply_symm_apply ⟨x, hx⟩)

@[simp] lemma permInsertLast_at_last (τ : Equiv.Perm (Fin n)) (q : Fin (n + 1)) :
    permInsertLast τ q (Fin.last n) = q := by
  simp [permInsertLast]

@[simp] lemma permInsertLast_at_castSucc (τ : Equiv.Perm (Fin n)) (q : Fin (n + 1)) (i : Fin n) :
    permInsertLast τ q i.castSucc = q.succAbove (τ i) := by
  simp [permInsertLast]

private lemma permInsertLast_symmInv (τ : Equiv.Perm (Fin n)) (q : Fin (n + 1)) :
    symmInv (permInsertLast τ q) = symmInv τ + (n - q.1) := by
  rw [symmInv_def, symmInv_def, Finset.card_univ_inversions_eq_comp_succAbove
    (permInsertLast τ q) (Fin.last n)]
  have hcomp : (permInsertLast τ q : Fin (n + 1) → Fin (n + 1)) ∘ (Fin.last n).succAbove =
      q.succAbove ∘ τ := by
    funext i
    simp [Fin.succAbove_last, permInsertLast_at_castSucc]
  have hinv_comp : #(Finset.univ.inversions (q.succAbove ∘ τ)) = #(Finset.univ.inversions τ) := by
    congr 1
    ext ⟨a, b⟩
    simp [Finset.mem_inversions, Fin.succAbove_lt_succAbove_iff]
  have hgt : #{j : Fin (n + 1) | Fin.last n < j ∧
      permInsertLast τ q j < permInsertLast τ q (Fin.last n)} = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ h
    exact not_lt_of_ge (Fin.le_last j) h.1
  have hlt : #{i : Fin (n + 1) | i < Fin.last n ∧
      permInsertLast τ q (Fin.last n) < permInsertLast τ q i} = n - q.1 := by
    have hbij : #{i : Fin (n + 1) | i < Fin.last n ∧
          permInsertLast τ q (Fin.last n) < permInsertLast τ q i} =
        #{y : Fin (n + 1) | q < y} := by
      refine Finset.card_bij (fun i _ ↦ permInsertLast τ q i) (fun i hi ↦ ?_)
        (fun _ _ _ _ h ↦ (permInsertLast τ q).injective h) (fun y hy ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simpa [permInsertLast_at_last] using hi.2
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        have hne : (permInsertLast τ q).symm y ≠ Fin.last n := fun heq ↦ by
          have hyq : y = permInsertLast τ q (Fin.last n) := by
            rw [← (permInsertLast τ q).apply_symm_apply y, heq]
          rw [permInsertLast_at_last] at hyq
          exact (ne_of_gt hy) hyq
        refine ⟨(permInsertLast τ q).symm y, ?_, (permInsertLast τ q).apply_symm_apply y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          (permInsertLast τ q).apply_symm_apply]
        exact ⟨lt_of_le_of_ne (Fin.le_last _) hne, by simpa [permInsertLast_at_last] using hy⟩
    rw [hbij]
    refine (Finset.card_bij (fun y _ ↦ y.1 - (q.1 + 1)) (fun y hy ↦ ?_)
      (fun y₁ hy₁ y₂ hy₂ h ↦ ?_) (fun k hk ↦ ?_)).trans (Finset.card_range (n - q.1))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hy' : q.1 < y.1 := hy
      exact Finset.mem_range.mpr (by have := y.isLt; omega)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
      have h1 : q.1 < y₁.1 := hy₁
      have h2 : q.1 < y₂.1 := hy₂
      ext; omega
    · rw [Finset.mem_range] at hk
      refine ⟨⟨q.1 + 1 + k, by omega⟩, ?_, by dsimp; omega⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp; omega)⟩
  rw [hcomp, hinv_comp, hgt, add_zero, hlt]

private lemma succAbove_finComplEquiv_symm (p x : Fin (n + 1)) (hx : x ≠ p) :
    p.succAbove ((finComplEquiv p).symm ⟨x, hx⟩) = x :=
  congrArg Subtype.val ((finComplEquiv p).apply_symm_apply ⟨x, hx⟩)

/-- Equivalence decomposing `Equiv.Perm (Fin (n + 1))` by its value at `Fin.last n`. -/
def permInsertLastEquiv (n : ℕ) :
    Equiv.Perm (Fin n) × Fin (n + 1) ≃ Equiv.Perm (Fin (n + 1)) where
  toFun tr := permInsertLast tr.1 tr.2
  invFun σ :=
    let q := σ (Fin.last n)
    let τ : Equiv.Perm (Fin n) :=
      (finComplEquiv (Fin.last n)).trans
        ((σ.subtypeEquiv fun k ↦ by
            constructor
            · intro hk h; exact hk (σ.injective h)
            · intro hk h; exact hk (h ▸ rfl)).trans
          (finComplEquiv q).symm)
    (τ, q)
  left_inv := fun ⟨τ, q⟩ ↦ by
    refine Prod.ext (Equiv.Perm.ext fun i ↦ ?_) (permInsertLast_at_last τ q)
    dsimp only
    apply Fin.succAbove_right_injective (p := (permInsertLast τ q) (Fin.last n))
    simp only [Equiv.trans_apply, Equiv.subtypeEquiv_apply, succAbove_finComplEquiv_symm]
    rw [permInsertLast_at_last]
    dsimp [finComplEquiv]
    rw [Fin.succAbove_last, permInsertLast_at_castSucc]
  right_inv σ := by
    refine Equiv.Perm.ext fun k ↦ Fin.lastCases ?_ (fun i ↦ ?_) k
    · exact permInsertLast_at_last _ _
    · rw [permInsertLast_at_castSucc]
      dsimp only
      simp only [Equiv.trans_apply, Equiv.subtypeEquiv_apply, succAbove_finComplEquiv_symm]
      dsimp [finComplEquiv]
      rw [Fin.succAbove_last]

@[simp] lemma permInsertLastEquiv_apply (n : ℕ) (tr : Equiv.Perm (Fin n) × Fin (n + 1)) :
    permInsertLastEquiv n tr = permInsertLast tr.1 tr.2 := by
  rfl

lemma permInsertLastEquiv_symm_apply_fst_last (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    permInsertLast ((permInsertLastEquiv n).symm σ).1 ((permInsertLastEquiv n).symm σ).2 = σ :=
  (permInsertLastEquiv n).apply_symm_apply σ

@[simp] lemma permInsertLastEquiv_symm_permInsertLast (n : ℕ) (τ : Equiv.Perm (Fin n))
    (q : Fin (n + 1)) :
    (permInsertLastEquiv n).symm (permInsertLast τ q) = (τ, q) :=
  (permInsertLastEquiv n).symm_apply_apply (τ, q)

/-- Product formula $\sum_{\sigma \in S_n} q^{\mathrm{inv}(\sigma)} = [n]_q!$ for `symmInv`. -/
theorem sum_perm_pow_symmInv {R : Type*} [CommSemiring R] (n : ℕ) (q : R) :
    (∑ σ : Equiv.Perm (Fin n), q ^ symmInv σ) = QAnalogue.qFactorial q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Equiv.sum_comp (permInsertLastEquiv n)]
    have hexp : ∀ tr : Equiv.Perm (Fin n) × Fin (n + 1),
        q ^ symmInv (permInsertLastEquiv n tr) = q ^ symmInv tr.1 * q ^ (n - tr.2.1) := by
      rintro ⟨τ, r⟩
      change q ^ symmInv (permInsertLast τ r) = _
      rw [permInsertLast_symmInv, pow_add]
    simp_rw [hexp, Fintype.sum_prod_type, ← Finset.sum_mul_sum, ih]
    have hrev : ∑ r : Fin (n + 1), q ^ (n - r.1) = ∑ r : Fin (n + 1), q ^ r.1 := by
      refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans
        (Equiv.sum_comp Fin.revPerm (fun r : Fin (n + 1) ↦ q ^ r.1))
      congr 1
      simp only [Fin.revPerm_apply, Fin.val_rev]
      have := r.isLt
      omega
    rw [hrev, Fin.sum_univ_eq_sum_range (fun t ↦ q ^ t) (n + 1), ← QAnalogue.qInt_def,
      QAnalogue.qFactorial_succ]

private def lehmerToFun : (n : ℕ) → Equiv.Perm (Fin n) → ((j : Fin n) → Fin (j.1 + 1))
  | 0, _ => fun j ↦ Fin.elim0 j
  | d + 1, σ =>
    let tr := (permInsertLastEquiv d).symm σ
    Fin.lastCases (motive := fun j : Fin (d + 1) ↦ Fin (j.1 + 1))
      ⟨d - tr.2.1, by simp only [Fin.val_last]; omega⟩
      (fun i ↦ lehmerToFun d tr.1 i)

private lemma lehmerToFun_succ_last (d : ℕ) (σ : Equiv.Perm (Fin (d + 1))) :
    (lehmerToFun (d + 1) σ (Fin.last d)).1 = d - ((permInsertLastEquiv d).symm σ).2.1 := by
  dsimp [lehmerToFun]
  rw [Fin.lastCases_last (motive := fun j : Fin (d + 1) ↦ Fin (j.1 + 1))]

private lemma lehmerToFun_succ_castSucc (d : ℕ) (σ : Equiv.Perm (Fin (d + 1))) (i : Fin d) :
    lehmerToFun (d + 1) σ i.castSucc = lehmerToFun d ((permInsertLastEquiv d).symm σ).1 i := by
  dsimp [lehmerToFun]
  rw [Fin.lastCases_castSucc (motive := fun j : Fin (d + 1) ↦ Fin (j.1 + 1))]

private def lehmerInvFun : (n : ℕ) → ((j : Fin n) → Fin (j.1 + 1)) → Equiv.Perm (Fin n)
  | 0, _ => 1
  | d + 1, f =>
    permInsertLast (lehmerInvFun d (fun i ↦ f i.castSucc))
      ⟨d - (f (Fin.last d)).1, by
        have hlt := (f (Fin.last d)).isLt
        simp only [Fin.val_last] at hlt
        omega⟩

private lemma lehmerLeftInv :
    ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), lehmerInvFun n (lehmerToFun n σ) = σ
  | 0, σ => Subsingleton.elim _ σ
  | d + 1, σ => by
    have hfn : (fun i : Fin d ↦ lehmerToFun (d + 1) σ i.castSucc) =
        lehmerToFun d ((permInsertLastEquiv d).symm σ).1 := by
      funext i
      exact lehmerToFun_succ_castSucc d σ i
    have hq : (⟨d - (lehmerToFun (d + 1) σ (Fin.last d)).1, by
        have hlt := (lehmerToFun (d + 1) σ (Fin.last d)).isLt
        simp only [Fin.val_last] at hlt
        omega⟩ : Fin (d + 1)) = ((permInsertLastEquiv d).symm σ).2 := by
      ext
      have := ((permInsertLastEquiv d).symm σ).2.isLt
      dsimp only
      rw [lehmerToFun_succ_last]
      omega
    dsimp [lehmerInvFun]
    rw [hfn, lehmerLeftInv d ((permInsertLastEquiv d).symm σ).1, hq]
    exact permInsertLastEquiv_symm_apply_fst_last d σ

private lemma lehmerRightInv :
    ∀ (n : ℕ) (f : (j : Fin n) → Fin (j.1 + 1)), lehmerToFun n (lehmerInvFun n f) = f
  | 0, f => funext fun j ↦ Fin.elim0 j
  | d + 1, f => by
    funext j
    refine Fin.lastCases (motive := fun k : Fin (d + 1) ↦
        lehmerToFun (d + 1) (lehmerInvFun (d + 1) f) k = f k) ?_ (fun i ↦ ?_) j
    · apply Fin.ext
      rw [lehmerToFun_succ_last]
      dsimp [lehmerInvFun]
      rw [permInsertLastEquiv_symm_permInsertLast]
      have hlt := (f (Fin.last d)).isLt
      simp only [Fin.val_last] at hlt
      dsimp only
      omega
    · rw [lehmerToFun_succ_castSucc]
      dsimp [lehmerInvFun]
      rw [permInsertLastEquiv_symm_permInsertLast]
      exact congrFun (lehmerRightInv d (fun r ↦ f r.castSucc)) i

/-- Inversion-vector equivalence `Equiv.Perm (Fin n) ≃ ((j : Fin n) → Fin (j.1 + 1))`
(Lehmer code from right to left). -/
def lehmerCode (n : ℕ) : Equiv.Perm (Fin n) ≃ ((j : Fin n) → Fin (j.1 + 1)) where
  toFun := lehmerToFun n
  invFun := lehmerInvFun n
  left_inv := lehmerLeftInv n
  right_inv := lehmerRightInv n

/-- Total inversion count equals the sum of Lehmer code coordinates:
`symmInv σ = ∑ j : Fin n, (lehmerCode n σ j).1`. -/
theorem symmInv_eq_sum_lehmerCode :
    ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), symmInv σ = ∑ j : Fin n, (lehmerCode n σ j).1
  | 0, σ => by simp
  | d + 1, σ => by
    let tr := (permInsertLastEquiv d).symm σ
    have hσ : σ = permInsertLast tr.1 tr.2 := (permInsertLastEquiv_symm_apply_fst_last d σ).symm
    conv_lhs => rw [hσ, permInsertLast_symmInv, symmInv_eq_sum_lehmerCode d tr.1]
    rw [Fin.sum_univ_castSucc]
    simp_rw [lehmerCode, Equiv.coe_fn_mk, lehmerToFun_succ_castSucc, lehmerToFun_succ_last]
    rfl

end SymmInversions

end Papers.arxiv_2408_02424
