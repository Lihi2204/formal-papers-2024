module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan Berele, Peter Danchev, Bridget Eileen
   Tenner, "Two-Term Polynomial Identities", arXiv:2407.09666, https://arxiv.org/abs/2407.09666.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09666.Defs
public import Mathlib.Data.Fin.Rev
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Sign
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Special Cases of Two-Term Polynomial Identities

Formalizes Section `sec:special` (`main.tex:425-530`) of Berele, Danchev, and Tenner,
"Two-Term Polynomial Identities" (`arXiv:2407.09666`), under standard Lean axioms: generalized
commutativity `IsGeneralizedCommutative` (`Fin.revPerm`), `alternatingGroup` containment via
`Equiv.swap i.castSucc i.succ * Fin.revPerm = permStep i.castSucc.succ Fin.revPerm`, the
odd-permutation step `lem:if one odd`, `thm:eventually commutative` via `Fin.sign_revPerm`, and
the examples `(1 n)` (`eq:2`) and `(1 2 ... n)` (`eq:3a`) in `sec:more examples`.

## Main declarations

- `Papers.«arxiv-2407.09666».IsGeneralizedCommutative`
- `Papers.«arxiv-2407.09666».alternatingGroup_le_permSubgroup_of_isGeneralizedCommutative`
- `Papers.«arxiv-2407.09666».isEventuallyCommutativeDeg_of_alternatingGroup_le_of_odd`
- `Papers.«arxiv-2407.09666».alternatingGroup_succ_le_permSubgroup`
- `Papers.«arxiv-2407.09666».isEventuallyCommutativeDeg_succ_of_alternatingGroup_le`
- `Papers.«arxiv-2407.09666».isEventuallyCommutativeDeg_of_isGeneralizedCommutative_of_mod_ne_one`
- `Papers.«arxiv-2407.09666».isEventuallyCommutativeDeg_of_isGeneralizedCommutative`
- `Papers.«arxiv-2407.09666».isEventuallyCommutativeDeg_of_swap_zero_last`
- `Papers.«arxiv-2407.09666».isEventuallyCommutativeDeg_of_finRotate`

## Source correspondence

- `\label{defn:generalized and eventual}`, `\label{defn:long element}` (`main.tex:431-436`):
  `IsGeneralizedCommutative`.
- `\label{lem:general commutativity and even permutations}` (`main.tex:440-455`):
  `alternatingGroup_le_permSubgroup_of_isGeneralizedCommutative`.
- `\label{lem:if one odd}` (`main.tex:459-475`):
  `isEventuallyCommutativeDeg_of_alternatingGroup_le_of_odd`,
  `alternatingGroup_succ_le_permSubgroup`,
  `isEventuallyCommutativeDeg_succ_of_alternatingGroup_le`.
- `\label{thm:eventually commutative}` (`main.tex:479-493`):
  `isEventuallyCommutativeDeg_of_isGeneralizedCommutative`.
- `\label{sec:more examples}`, `\eqref{eq:2}`, `\eqref{eq:3a}` (`main.tex:495-529`):
  `isEventuallyCommutativeDeg_of_swap_zero_last`, `isEventuallyCommutativeDeg_of_finRotate`.

## Formalization notes

In `main.tex:459-493`, the statements omit `3 ≤ k` (in `lem:if one odd` for degree `k + 1`, whose
proof claims `k = 2` is trivial yet uses `(1 2 3)`) and `2 ≤ n` (in `thm:eventually commutative`,
which holds vacuously at `n = 1` without implying eventual commutativity). Here `3 ≤ k` and
`2 ≤ n` are stated explicitly (and `2 ≤ n` is included as a standing index condition in `eq:2`
and `eq:3a`).
-/

public section

namespace Papers.arxiv_2407_09666

/-! ### 1. Generalized commutativity (`defn:generalized and eventual`, `defn:long element`) -/

section GeneralizedCommutativity

variable (F A : Type*) [CommRing F] [NonUnitalRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

/-- A non-unital `F`-algebra `A` is **generalized commutative of degree `n`** if `0 < n` and
`A` satisfies the reversal identity $x_0 \cdots x_{n-1} = x_{n-1} \cdots x_0$, corresponding to
the long element `Fin.revPerm`. -/
def IsGeneralizedCommutative (n : ℕ) : Prop :=
  0 < n ∧ ∀ (hn : 0 < n), SatisfiesPermId F A hn Fin.revPerm

variable {F A}

/-- Definitional formula for `IsGeneralizedCommutative`. -/
theorem isGeneralizedCommutative_def (n : ℕ) :
    IsGeneralizedCommutative F A n =
      (0 < n ∧ ∀ (hn : 0 < n), SatisfiesPermId F A hn Fin.revPerm) := by rfl

/-- Characterization of `IsGeneralizedCommutative`. -/
@[simp]
theorem isGeneralizedCommutative_iff (n : ℕ) :
    IsGeneralizedCommutative F A n ↔
      0 < n ∧ ∀ (hn : 0 < n), SatisfiesPermId F A hn Fin.revPerm := by rfl

/-- Positivity of the degree in `IsGeneralizedCommutative`. -/
theorem isGeneralizedCommutative_pos {n : ℕ} (h : IsGeneralizedCommutative F A n) : 0 < n :=
  ((isGeneralizedCommutative_iff n).mp h).1

/-- Extract `SatisfiesPermId` for `Fin.revPerm` from `IsGeneralizedCommutative`. -/
theorem isGeneralizedCommutative_satisfiesPermId {n : ℕ}
    (h : IsGeneralizedCommutative F A n) :
    SatisfiesPermId F A (isGeneralizedCommutative_pos h) Fin.revPerm :=
  ((isGeneralizedCommutative_iff n).mp h).2 (isGeneralizedCommutative_pos h)

/-- Membership form of `IsGeneralizedCommutative` in `permSubgroup`. -/
theorem isGeneralizedCommutative_iff_mem_permSubgroup {n : ℕ} (hn : 0 < n) :
    IsGeneralizedCommutative F A n ↔
      (Fin.revPerm : Equiv.Perm (Fin n)) ∈ permSubgroup F A hn := by
  rw [isGeneralizedCommutative_iff, mem_permSubgroup_iff]
  exact ⟨fun h ↦ h.2 hn, fun h ↦ ⟨hn, fun _ ↦ h⟩⟩

end GeneralizedCommutativity

/-! ### 2. Generalized commutativity and even permutations -/

section EvenPermutations

private lemma adjacentSwap_mul_revPerm_eq_permStep {n : ℕ} (j : Fin n) :
    Equiv.swap j.castSucc j.succ * Fin.revPerm = permStep j.castSucc.succ Fin.revPerm := by
  refine Equiv.Perm.ext fun x ↦ ?_
  let p : Fin (n + 1) := j.rev.succ
  rcases eq_or_ne x p with rfl | hxp
  · have hrev : Fin.revPerm p = j.castSucc := Fin.ext <| by
      simp only [Fin.revPerm_apply, Fin.val_rev, p, Fin.val_succ, Fin.val_castSucc]; omega
    rw [Equiv.Perm.mul_apply, hrev, Equiv.swap_apply_left]
    simpa [p] using (permStep_succ_castSucc_apply_symm_succ j Fin.revPerm).symm
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hxp
    have hrhs :
        permStep j.castSucc.succ Fin.revPerm (p.succAbove k) = j.succ.succAbove k.rev := by
      simpa [p] using permStep_succ_castSucc_apply_symm_succAbove j Fin.revPerm k
    rw [hrhs, Equiv.Perm.mul_apply]
    rcases lt_trichotomy k j.rev with hlt | rfl | hgt
    · have hjk : j.1 < k.rev.1 := by
        have := Fin.lt_def.mp hlt; simp only [Fin.val_rev] at this ⊢; omega
      have hrev : Fin.revPerm (p.succAbove k) = k.rev.succ := by
        rw [Fin.succAbove_of_castSucc_lt _ _
          (by rw [Fin.lt_def, Fin.val_castSucc]; exact Nat.lt_succ_of_lt (Fin.lt_def.mp hlt))]
        exact Fin.ext (by simp [Fin.val_rev]; omega)
      rw [hrev, Equiv.swap_apply_of_ne_of_ne
        (Fin.ne_of_gt (by rw [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]; omega))
        (Fin.ne_of_gt (by rw [Fin.lt_def, Fin.val_succ, Fin.val_succ]; omega)),
        Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_iff_val_le_val, Fin.val_succ]; exact hjk)]
    · have hrev : Fin.revPerm (p.succAbove j.rev) = j.succ := by
        rw [Fin.succAbove_of_castSucc_lt _ _
          (by rw [Fin.lt_def, Fin.val_castSucc]; exact Nat.lt_succ_self _)]
        exact Fin.ext (by simp [Fin.val_rev]; omega)
      rw [hrev, Equiv.swap_apply_right, Fin.rev_rev,
        Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]
    · have hkj : k.rev.1 < j.1 := by
        have := Fin.lt_def.mp hgt; simp only [Fin.val_rev] at this ⊢; omega
      have hrev : Fin.revPerm (p.succAbove k) = k.rev.castSucc := by
        rw [Fin.succAbove_of_le_castSucc _ _
          (by rw [Fin.le_iff_val_le_val, Fin.val_castSucc]; exact Fin.lt_def.mp hgt)]
        exact Fin.ext (by simp [Fin.val_rev])
      rw [hrev, Equiv.swap_apply_of_ne_of_ne
        (Fin.ne_of_lt (by rw [Fin.lt_def, Fin.val_castSucc, Fin.val_castSucc]; exact hkj))
        (Fin.ne_of_lt (by rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)),
        Fin.succAbove_of_castSucc_lt _ _
          (Fin.castSucc_lt_succ_iff.mpr (Fin.le_iff_val_le_val.mpr hkj.le))]

private lemma alternatingGroup_le_of_adjacentSwap_mul_mem {n : ℕ} (hn : 0 < n)
    {H : Subgroup (Equiv.Perm (Fin (n + 1)))}
    (hmem : ∀ i j : Fin n, Equiv.swap i.castSucc i.succ * Equiv.swap j.castSucc j.succ ∈ H) :
    alternatingGroup (Fin (n + 1)) ≤ H := by
  let s : Fin n → Equiv.Perm (Fin (n + 1)) := fun i ↦ Equiv.swap i.castSucc i.succ
  let j₀ : Fin n := ⟨0, hn⟩
  have hs_sign : ∀ i : Fin n, Equiv.Perm.sign (s i) = -1 :=
    fun _ ↦ Equiv.Perm.sign_swap Fin.castSucc_lt_succ.ne
  have hind : ∀ σ : Equiv.Perm (Fin (n + 1)),
      (Equiv.Perm.sign σ = 1 → σ ∈ H) ∧ (Equiv.Perm.sign σ = -1 → s j₀ * σ ∈ H) := by
    intro σ
    induction σ using Submonoid.induction_of_closure_eq_top_left
      (Equiv.Perm.mclosure_swap_castSucc_succ n) with
    | one => exact ⟨fun _ ↦ H.one_mem, fun h ↦ by rw [map_one] at h; cases h⟩
    | mul_left x hx y ihy =>
      rcases hx with ⟨i, rfl⟩
      rcases Int.units_eq_one_or (Equiv.Perm.sign y) with hy1 | hyneg
      · have hsign : Equiv.Perm.sign (s i * y) = -1 := by rw [map_mul, hs_sign i, hy1, mul_one]
        exact ⟨fun h ↦ False.elim (by cases (hsign.symm.trans h)),
          fun _ ↦ by rw [← mul_assoc]; exact H.mul_mem (hmem j₀ i) (ihy.1 hy1)⟩
      · have hsign : Equiv.Perm.sign (s i * y) = 1 := by rw [map_mul, hs_sign i, hyneg]; decide
        refine ⟨fun _ ↦ ?_, fun h ↦ False.elim (by cases (hsign.symm.trans h))⟩
        rw [show s i * y = (s i * s j₀) * (s j₀ * y) by
          rw [mul_assoc, ← mul_assoc (s j₀), Equiv.swap_mul_self, one_mul]]
        exact H.mul_mem (hmem i j₀) (ihy.2 hyneg)
  exact fun σ hσ ↦ (hind σ).1 (Equiv.Perm.mem_alternatingGroup.mp hσ)

section

variable {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

/-- Lemma `lem:general commutativity and even permutations`: if `A` is generalized commutative
of degree `n`, then `permSubgroup F A (Nat.succ_pos n)` contains `alternatingGroup (Fin (n + 1))`
(so `A` satisfies $f_\tau$ for all even $\tau \in S_{n+1}$). -/
theorem alternatingGroup_le_permSubgroup_of_isGeneralizedCommutative {n : ℕ}
    (h : IsGeneralizedCommutative F A n) :
    alternatingGroup (Fin (n + 1)) ≤ permSubgroup F A (Nat.succ_pos n) := by
  have hn : 0 < n := isGeneralizedCommutative_pos h
  have hrev := isGeneralizedCommutative_satisfiesPermId h
  have hstep : ∀ j : Fin n,
      Equiv.swap j.castSucc j.succ * Fin.revPerm ∈ permSubgroup F A (Nat.succ_pos n) := fun j ↦ by
    rw [mem_permSubgroup_iff, adjacentSwap_mul_revPerm_eq_permStep]
    exact satisfiesPermId_permStep hn j.castSucc.succ hrev
  refine alternatingGroup_le_of_adjacentSwap_mul_mem hn fun i j ↦ ?_
  have hmul : (Equiv.swap i.castSucc i.succ * Fin.revPerm) *
      (Equiv.swap j.castSucc j.succ * Fin.revPerm)⁻¹ =
        Equiv.swap i.castSucc i.succ * Equiv.swap j.castSucc j.succ := by
    rw [mul_inv_rev, Equiv.swap_inv, ← mul_assoc, mul_assoc _ Fin.revPerm, mul_inv_cancel,
      mul_one]
  rw [← hmul]
  exact (permSubgroup F A (Nat.succ_pos n)).mul_mem (hstep i)
    ((permSubgroup F A (Nat.succ_pos n)).inv_mem (hstep j))

end

end EvenPermutations

/-! ### 3. Even permutations plus one odd permutation (`lem:if one odd`) -/

section IfOneOdd

private lemma embedPermSucc_swap {k : ℕ} (a b : Fin k) :
    embedPermSucc (Equiv.swap a b) = Equiv.swap a.castSucc b.castSucc := by
  refine Equiv.Perm.ext fun x ↦ Fin.lastCases ?_ (fun y ↦ ?_) x
  · rw [embedPermSucc_last,
      Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last a).symm (Fin.castSucc_ne_last b).symm]
  · rw [embedPermSucc_castSucc]
    simp only [Equiv.swap_apply_def, Fin.castSucc_inj]
    split_ifs <;> rfl

private lemma permStep_zero_swap {k : ℕ} (a b : Fin k) :
    permStep 0 (Equiv.swap a b) = Equiv.swap a.succ b.succ := by
  refine Equiv.Perm.ext fun x ↦ Fin.cases ?_ (fun y ↦ ?_) x
  · rw [permStep_zero_apply_zero,
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a).symm (Fin.succ_ne_zero b).symm]
  · rw [permStep_zero_apply_succ]
    simp only [Equiv.swap_apply_def, Fin.succ_inj]
    split_ifs <;> rfl

private lemma permStep_zero_mul {k : ℕ} (σ τ : Equiv.Perm (Fin k)) :
    permStep 0 (σ * τ) = permStep 0 σ * permStep 0 τ := by
  simp only [permStep_zero, embedPermSucc_mul]; group

private lemma permStep_two_cycleRange_two {k : ℕ} (hk3 : 3 ≤ k) :
    permStep (⟨1, by omega⟩ : Fin k).castSucc.succ (Fin.cycleRange ⟨2, hk3⟩) =
      Fin.cycleRange ⟨3, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  let j : Fin (m + 3) := ⟨1, by omega⟩
  let z : Fin (m + 4) := ⟨0, by omega⟩
  let i₁ : Fin (m + 4) := ⟨1, by omega⟩
  let i₂ : Fin (m + 4) := ⟨2, by omega⟩
  let i₃ : Fin (m + 4) := ⟨3, by omega⟩
  let c : Equiv.Perm (Fin (m + 3)) := Fin.cycleRange ⟨2, by omega⟩
  have hadd1 : ∀ {n a : ℕ} (ha : a + 1 < n + 1),
      (⟨a, by omega⟩ : Fin (n + 1)) + 1 = ⟨a + 1, ha⟩ :=
    fun ha ↦ Fin.ext (by rw [Fin.val_add_one_of_lt' ha])
  have hc0 : c ⟨0, by omega⟩ = j := by
    rw [Fin.cycleRange_of_lt (by simp [Fin.lt_def]), hadd1 (by omega : 0 + 1 < m + 3)]
  have hc1 : c j = ⟨2, by omega⟩ := by
    rw [Fin.cycleRange_of_lt (by simp [Fin.lt_def, j]), hadd1 (by omega : 1 + 1 < m + 3)]
  have hc2 : c ⟨2, by omega⟩ = ⟨0, by omega⟩ := Fin.cycleRange_self ⟨2, by omega⟩
  have hp_eq : (c.symm j).succ = i₁ := by rw [c.symm_apply_eq.mpr hc0.symm]; rfl
  refine Equiv.Perm.ext fun x ↦ ?_
  rcases eq_or_ne x i₁ with rfl | hx1
  · conv_lhs => rw [← hp_eq]
    rw [permStep_succ_castSucc_apply_symm_succ]; symm
    rw [Fin.cycleRange_of_lt (by simp [Fin.lt_def, i₁]), hadd1 (by omega : 1 + 1 < m + 4)]; rfl
  · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hx1
    have hstep := permStep_succ_castSucc_apply_symm_succAbove j c t
    rw [hp_eq] at hstep; rw [hstep, show j.succ = i₂ from rfl]
    rcases (by omega : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ 3 ≤ t.1) with ht0 | ht1 | ht2 | ht3
    · have ht' : t = ⟨0, by omega⟩ := Fin.ext ht0; rw [ht', hc0]
      rw [Fin.succAbove_of_castSucc_lt i₂ j (by simp [Fin.lt_def, i₂, j]),
        Fin.succAbove_of_castSucc_lt i₁ ⟨0, by omega⟩ (by simp [i₁]),
        show (⟨0, by omega⟩ : Fin (m + 3)).castSucc = z from rfl,
        Fin.cycleRange_of_lt (by simp [Fin.lt_def, z]), hadd1 (by omega : 0 + 1 < m + 4)]; rfl
    · have ht' : t = j := Fin.ext ht1; rw [ht', hc1]
      rw [Fin.succAbove_of_le_castSucc i₂ ⟨2, by omega⟩ (by simp [i₂]),
        Fin.succAbove_of_le_castSucc i₁ j (by simp [i₁, j]),
        show j.succ = i₂ from rfl,
        Fin.cycleRange_of_lt (by simp [Fin.lt_def, i₂]), hadd1 (by omega : 2 + 1 < m + 4)]; rfl
    · have ht' : t = ⟨2, by omega⟩ := Fin.ext ht2; rw [ht', hc2]
      rw [Fin.succAbove_of_castSucc_lt i₂ ⟨0, by omega⟩ (by simp [Fin.lt_def, i₂]),
        Fin.succAbove_of_le_castSucc i₁ ⟨2, by omega⟩ (by simp [Fin.le_iff_val_le_val, i₁])]
      symm
      rw [show (⟨2, by omega⟩ : Fin (m + 3)).succ = i₃ from rfl, Fin.cycleRange_self]; rfl
    · have hct : c t = t := Fin.cycleRange_of_gt (by simp [Fin.lt_def]; omega)
      rw [hct, Fin.succAbove_of_le_castSucc i₂ t (by simp [Fin.le_iff_val_le_val, i₂]; omega),
        Fin.succAbove_of_le_castSucc i₁ t (by simp [Fin.le_iff_val_le_val, i₁]; omega),
        Fin.cycleRange_of_gt (by simp [Fin.lt_def]; omega)]

variable {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

/-- Lemma `lem:if one odd` (part 1): if `permSubgroup F A hk` contains `alternatingGroup (Fin k)`
and at least one odd permutation, then `A` is eventually commutative of degree `k`. -/
theorem isEventuallyCommutativeDeg_of_alternatingGroup_le_of_odd {k : ℕ} {hk : 0 < k}
    (hA : alternatingGroup (Fin k) ≤ permSubgroup F A hk)
    (hodd : ∃ ν : Equiv.Perm (Fin k), Equiv.Perm.sign ν = -1 ∧ ν ∈ permSubgroup F A hk) :
    IsEventuallyCommutativeDeg F A k := by
  obtain ⟨ν, hsign, hν⟩ := hodd
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    subst hk1
    have hν1 : ν = 1 := Subsingleton.elim _ _
    rw [hν1, map_one] at hsign
    exact absurd hsign (by decide)
  rw [isEventuallyCommutativeDeg_iff_le_and_permSubgroup_eq_top hk]
  refine ⟨hk2, ?_⟩
  rw [Subgroup.eq_top_iff']
  intro σ
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hneg
  · exact hA (Equiv.Perm.mem_alternatingGroup.mpr h1)
  · have hmul_sign : Equiv.Perm.sign (σ * ν⁻¹) = 1 := by
      rw [map_mul, map_inv, hneg, hsign]; decide
    simpa [mul_assoc] using (permSubgroup F A hk).mul_mem
      (hA (Equiv.Perm.mem_alternatingGroup.mpr hmul_sign)) hν

/-- Alternating-group propagation step in Lemma `lem:if one odd`: if `3 ≤ k` and
`permSubgroup F A hk` contains `alternatingGroup (Fin k)`, then
`permSubgroup F A (Nat.succ_pos k)` contains `alternatingGroup (Fin (k + 1))`. -/
theorem alternatingGroup_succ_le_permSubgroup {k : ℕ} {hk : 0 < k} (hk3 : 3 ≤ k)
    (hA : alternatingGroup (Fin k) ≤ permSubgroup F A hk) :
    alternatingGroup (Fin (k + 1)) ≤ permSubgroup F A (Nat.succ_pos k) := by
  let s : Fin k → Equiv.Perm (Fin (k + 1)) := fun i ↦ Equiv.swap i.castSucc i.succ
  have hcast : ∀ i j : Fin k, i.1 + 1 < k → j.1 + 1 < k →
      s i * s j ∈ permSubgroup F A (Nat.succ_pos k) := by
    intro i j hi hj
    let i' : Fin k := ⟨i.1 + 1, hi⟩
    let j' : Fin k := ⟨j.1 + 1, hj⟩
    have htau : Equiv.swap i i' * Equiv.swap j j' ∈ permSubgroup F A hk := hA <| by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul,
        Equiv.Perm.sign_swap (Fin.ne_of_lt (by rw [Fin.lt_def]; simp [i'])),
        Equiv.Perm.sign_swap (Fin.ne_of_lt (by rw [Fin.lt_def]; simp [j']))]; decide
    have hstep := satisfiesPermId_permStep hk (Fin.last (k + 1))
      ((mem_permSubgroup_iff hk).mp htau)
    rw [permStep_last, embedPermSucc_mul, embedPermSucc_swap, embedPermSucc_swap,
      show i'.castSucc = i.succ from Fin.ext (by simp [i']),
      show j'.castSucc = j.succ from Fin.ext (by simp [j']), ← mem_permSubgroup_iff] at hstep
    exact hstep
  have hsucc : ∀ i j : Fin k, 0 < i.1 → 0 < j.1 →
      s i * s j ∈ permSubgroup F A (Nat.succ_pos k) := by
    intro i j hi hj
    let ip : Fin k := ⟨i.1 - 1, by omega⟩
    let jp : Fin k := ⟨j.1 - 1, by omega⟩
    have htau : Equiv.swap ip i * Equiv.swap jp j ∈ permSubgroup F A hk := hA <| by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul,
        Equiv.Perm.sign_swap (Fin.ne_of_lt (by rw [Fin.lt_def]; simp [ip]; omega)),
        Equiv.Perm.sign_swap (Fin.ne_of_lt (by rw [Fin.lt_def]; simp [jp]; omega))]; decide
    have hstep := satisfiesPermId_permStep hk 0 ((mem_permSubgroup_iff hk).mp htau)
    rw [permStep_zero_mul, permStep_zero_swap, permStep_zero_swap,
      show ip.succ = i.castSucc from Fin.ext (by simp [ip]; omega),
      show jp.succ = j.castSucc from Fin.ext (by simp [jp]; omega),
      ← mem_permSubgroup_iff] at hstep
    exact hstep
  refine alternatingGroup_le_of_adjacentSwap_mul_mem hk fun i j ↦ ?_
  let i₁ : Fin k := ⟨1, by omega⟩
  have hmid : ∀ x y : Fin k, s x * s y = (s x * s i₁) * (s i₁ * s y) := fun x y ↦ by
    rw [mul_assoc, ← mul_assoc (s i₁), Equiv.swap_mul_self, one_mul]
  by_cases hi : i.1 + 1 < k <;> by_cases hj : j.1 + 1 < k
  · exact hcast i j hi hj
  · rw [hmid i j]
    exact (permSubgroup F A (Nat.succ_pos k)).mul_mem
      (hcast i i₁ hi (by simp [i₁]; omega)) (hsucc i₁ j (by simp [i₁]) (by omega))
  · rw [hmid i j]
    exact (permSubgroup F A (Nat.succ_pos k)).mul_mem
      (hsucc i i₁ (by omega) (by simp [i₁])) (hcast i₁ j (by simp [i₁]; omega) hj)
  · exact hsucc i j (by omega) (by omega)

/-- Lemma `lem:if one odd` (part 2): if `3 ≤ k` and `permSubgroup F A hk` contains
`alternatingGroup (Fin k)`, then `A` is eventually commutative of degree `k + 1`. -/
theorem isEventuallyCommutativeDeg_succ_of_alternatingGroup_le {k : ℕ} {hk : 0 < k}
    (hk3 : 3 ≤ k) (hA : alternatingGroup (Fin k) ≤ permSubgroup F A hk) :
    IsEventuallyCommutativeDeg F A (k + 1) := by
  have hA' := alternatingGroup_succ_le_permSubgroup hk3 hA
  have hc_mem : Fin.cycleRange (⟨2, hk3⟩ : Fin k) ∈ permSubgroup F A hk := by
    apply hA
    simp [Equiv.Perm.mem_alternatingGroup]
  have hstep : permStep (⟨1, by omega⟩ : Fin k).castSucc.succ
      (Fin.cycleRange (⟨2, hk3⟩ : Fin k)) ∈ permSubgroup F A (Nat.succ_pos k) := by
    rw [mem_permSubgroup_iff]
    exact satisfiesPermId_permStep hk _ ((mem_permSubgroup_iff hk).mp hc_mem)
  rw [permStep_two_cycleRange_two hk3] at hstep
  have hsign : Equiv.Perm.sign (Fin.cycleRange (⟨3, by omega⟩ : Fin (k + 1))) = -1 := by
    rw [Fin.sign_cycleRange]
    exact (by decide : (-1 : ℤˣ) ^ 3 = -1)
  exact isEventuallyCommutativeDeg_of_alternatingGroup_le_of_odd hA'
    ⟨Fin.cycleRange ⟨3, by omega⟩, hsign, hstep⟩

end IfOneOdd

/-! ### 4. Eventual commutativity under generalized commutativity -/

section GeneralizedEventuallyCommutative

private lemma sign_embedPermSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (embedPermSucc σ) = Equiv.Perm.sign σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul τ a b hab ih =>
    rw [embedPermSucc_mul, map_mul, map_mul, ih, embedPermSucc_swap,
      Equiv.Perm.sign_swap ((Fin.castSucc_injective n).ne hab), Equiv.Perm.sign_swap hab]

private lemma neg_one_pow_two_mul_add {a : ℕ} (r : ℕ) :
    (-1 : ℤˣ) ^ (2 * a + r) = (-1 : ℤˣ) ^ r := by
  rw [pow_add, pow_mul, show (-1 : ℤˣ) ^ 2 = 1 from by decide, one_pow, one_mul]

private lemma sign_revPerm_mod_four (k : ℕ) :
    Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k)) =
      if k % 4 = 0 ∨ k % 4 = 1 then 1 else -1 := by
  rw [Fin.sign_revPerm, Nat.choose_two_right]
  let q := k / 4
  have hdiv : k = 4 * q + k % 4 := (Nat.div_add_mod k 4).symm
  split_ifs with h
  · rcases h with h0 | h1
    · have hk : k = 4 * q := by omega
      have hm : k * (k - 1) = 2 * (2 * (q * (4 * q - 1))) := by rw [hk]; ring
      rw [hm, Nat.mul_div_cancel_left _ (by omega), ← add_zero (2 * (q * (4 * q - 1))),
        neg_one_pow_two_mul_add, pow_zero]
    · have hk : k = 4 * q + 1 := by omega
      have hm : k * (k - 1) = 2 * (2 * ((4 * q + 1) * q)) := by
        rw [hk, Nat.add_sub_cancel]; ring
      rw [hm, Nat.mul_div_cancel_left _ (by omega), ← add_zero (2 * ((4 * q + 1) * q)),
        neg_one_pow_two_mul_add, pow_zero]
  · rcases (by omega : k % 4 = 2 ∨ k % 4 = 3) with h2 | h3
    · have hk : k = 4 * q + 2 := by omega
      have hm : k * (k - 1) = 2 * (2 * (4 * q * q + 3 * q) + 1) := by
        rw [hk, show 4 * q + 2 - 1 = 4 * q + 1 from by omega]; ring
      rw [hm, Nat.mul_div_cancel_left _ (by omega), neg_one_pow_two_mul_add, pow_one]
    · have hk : k = 4 * q + 3 := by omega
      have hm : k * (k - 1) = 2 * (2 * (4 * q * q + 5 * q + 1) + 1) := by
        rw [hk, show 4 * q + 3 - 1 = 4 * q + 2 from by omega]; ring
      rw [hm, Nat.mul_div_cancel_left _ (by omega), neg_one_pow_two_mul_add, pow_one]

variable {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

/-- Theorem `thm:eventually commutative` (`n % 4 ≠ 1` branch): if `n % 4 ≠ 1` and `A` is
generalized commutative of degree `n`, then `A` is eventually commutative of degree `n + 1`. -/
theorem isEventuallyCommutativeDeg_of_isGeneralizedCommutative_of_mod_ne_one {n : ℕ}
    (hmod : n % 4 ≠ 1) (h : IsGeneralizedCommutative F A n) :
    IsEventuallyCommutativeDeg F A (n + 1) := by
  have hn : 0 < n := isGeneralizedCommutative_pos h
  have hrev := isGeneralizedCommutative_satisfiesPermId h
  have hA := alternatingGroup_le_permSubgroup_of_isGeneralizedCommutative h
  refine isEventuallyCommutativeDeg_of_alternatingGroup_le_of_odd hA ?_
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 2 ∨ n % 4 = 3) with h0 | h23
  · let j₀ : Fin n := ⟨0, hn⟩
    refine ⟨Equiv.swap j₀.castSucc j₀.succ * Fin.revPerm, ?_, ?_⟩
    · rw [map_mul, Equiv.Perm.sign_swap Fin.castSucc_lt_succ.ne, sign_revPerm_mod_four,
        ite_eq_left (Or.inr (by omega)), mul_one]
    · rw [mem_permSubgroup_iff, adjacentSwap_mul_revPerm_eq_permStep]
      exact satisfiesPermId_permStep hn j₀.castSucc.succ hrev
  · refine ⟨embedPermSucc (Fin.revPerm : Equiv.Perm (Fin n)), ?_, ?_⟩
    · rw [sign_embedPermSucc, sign_revPerm_mod_four,
        ite_eq_right (by omega : ¬(n % 4 = 0 ∨ n % 4 = 1))]
    · rw [mem_permSubgroup_iff, ← permStep_last]
      exact satisfiesPermId_permStep hn (Fin.last (n + 1)) hrev

/-- Theorem `thm:eventually commutative`: if `2 ≤ n` and `A` is generalized commutative of
degree `n`, then `A` is eventually commutative of degree `n + 1` when `n % 4 ≠ 1`, and of degree
`n + 2` when `n % 4 = 1`. -/
theorem isEventuallyCommutativeDeg_of_isGeneralizedCommutative {n : ℕ} (hn2 : 2 ≤ n)
    (h : IsGeneralizedCommutative F A n) :
    if n % 4 ≠ 1 then IsEventuallyCommutativeDeg F A (n + 1)
    else IsEventuallyCommutativeDeg F A (n + 2) := by
  split_ifs with hmod
  · exact isEventuallyCommutativeDeg_of_isGeneralizedCommutative_of_mod_ne_one hmod h
  · exact isEventuallyCommutativeDeg_succ_of_alternatingGroup_le (by omega : 3 ≤ n + 1)
      (alternatingGroup_le_permSubgroup_of_isGeneralizedCommutative h)

end GeneralizedEventuallyCommutative

/-! ### 5. Two more examples (`sec:more examples`) -/

section MoreExamples

private lemma lift_comp_map_freeSemigroup {α β γ : Type*} (g : β → γ) (f : α → β)
    [Semigroup γ] (w : FreeSemigroup α) :
    FreeSemigroup.lift g (FreeSemigroup.map f w) = FreeSemigroup.lift (g ∘ f) w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => simp
  | ih2 _ _ _ hu =>
    rw [map_mul, map_mul, map_mul, FreeSemigroup.map_of, FreeSemigroup.lift_of,
      FreeSemigroup.lift_of, hu]; rfl

private lemma lift_lift_freeSemigroup {α β γ : Type*} (h : β → γ) (g : α → FreeSemigroup β)
    [Semigroup γ] (w : FreeSemigroup α) :
    FreeSemigroup.lift h (FreeSemigroup.lift g w) =
      FreeSemigroup.lift (FreeSemigroup.lift h ∘ g) w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => simp
  | ih2 _ _ _ hu =>
    rw [map_mul, map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of, hu]; rfl

private lemma toFreeMonoid_lift {α β : Type*} (g : α → FreeSemigroup β) (w : FreeSemigroup α) :
    FreeSemigroup.toFreeMonoid (FreeSemigroup.lift g w) =
      FreeSemigroup.lift (FreeSemigroup.toFreeMonoid ∘ g) w :=
  DFunLike.congr_fun
    (FreeSemigroup.hom_ext (funext fun _ ↦ by simp) :
      FreeSemigroup.toFreeMonoid.comp (FreeSemigroup.lift g) = _) w

private lemma prod_ofFn_freeMonoid_of' {α : Type*} {k : ℕ} (f : Fin k → α) :
    (List.ofFn fun t : Fin k ↦ FreeMonoid.of (f t)).prod = FreeMonoid.ofList (List.ofFn f) := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, FreeMonoid.ofList_cons, ih]

private lemma lift_ofFin_eq_map {α β : Type*} {k : ℕ} (hk : 0 < k) (f : Fin k → α)
    (g : α → FreeSemigroup β) (h : α → β) (hgh : ∀ t, g (f t) = FreeSemigroup.of (h (f t))) :
    FreeSemigroup.lift g (FreeSemigroup.ofFin hk f) =
      FreeSemigroup.map h (FreeSemigroup.ofFin hk f) := by
  apply FreeSemigroup.toFreeMonoid_injective
  rw [toFreeMonoid_lift, FreeSemigroup.lift_ofFin_eq_prod, FreeSemigroup.map_ofFin,
    FreeSemigroup.toFreeMonoid_ofFin, ← prod_ofFn_freeMonoid_of']
  congr 2; funext t; exact congrArg FreeSemigroup.toFreeMonoid (hgh t)

private lemma ofFin_snoc {X : Type*} {m : ℕ} (hm : 0 < m) (f : Fin (m + 1) → X) :
    FreeSemigroup.ofFin (Nat.succ_pos m) f =
      FreeSemigroup.ofFin hm (f ∘ Fin.castSucc) * FreeSemigroup.of (f (Fin.last m)) := by
  apply FreeSemigroup.toFreeMonoid_injective
  rw [map_mul, FreeSemigroup.toFreeMonoid_ofFin, FreeSemigroup.toFreeMonoid_ofFin,
    FreeSemigroup.toFreeMonoid_of, ← FreeMonoid.ofList_append, List.ofFn_succ']
  simp [List.concat_eq_append]; rfl

private lemma lift_ofFin_one_eq_of_split {m : ℕ} (k₀ : Fin (m + 2))
    (g : Fin (m + 2) → FreeSemigroup (Fin (m + 3))) (τ : Equiv.Perm (Fin (m + 3)))
    (hpre : ∀ r : Fin (m + 2), r < k₀ → g r = FreeSemigroup.of (τ r.castSucc))
    (hmid : g k₀ = FreeSemigroup.of (τ k₀.castSucc) * FreeSemigroup.of (τ k₀.succ))
    (hsuf : ∀ r : Fin (m + 2), k₀ < r → g r = FreeSemigroup.of (τ r.succ)) :
    FreeSemigroup.lift g (FreeSemigroup.ofFin (Nat.succ_pos (m + 1))
      (⇑(1 : Equiv.Perm (Fin (m + 2))))) = FreeSemigroup.ofFin (Nat.succ_pos (m + 2)) τ := by
  apply FreeSemigroup.toFreeMonoid_injective
  rw [toFreeMonoid_lift, FreeSemigroup.lift_ofFin_eq_prod, FreeSemigroup.toFreeMonoid_ofFin]
  change (List.ofFn fun r : Fin (m + 2) ↦ FreeSemigroup.toFreeMonoid (g r)).prod =
    FreeMonoid.ofList (List.ofFn τ)
  have hsplit1 : ∀ l : Fin (m + 2) → FreeMonoid (Fin (m + 3)),
      List.ofFn l = List.ofFn (fun t : Fin k₀.1 ↦ l ⟨t.1, by omega⟩) ++ [l k₀] ++
        List.ofFn (fun t : Fin (m + 1 - k₀.1) ↦ l ⟨k₀.1 + 1 + t.1, by omega⟩) := fun l ↦ by
    refine List.ext_getElem (by simp; omega) fun r hr _ ↦ ?_
    simp only [List.append_assoc, List.getElem_ofFn, List.getElem_append, List.length_ofFn,
      List.length_cons, List.length_nil]
    split_ifs with ha hb
    · rfl
    · obtain rfl : r = k₀.1 := by omega
      simp
    · congr 1; exact Fin.ext (by simp; omega)
  have hsplit2 : List.ofFn τ =
      List.ofFn (fun t : Fin k₀.1 ↦ τ ⟨t.1, by omega⟩) ++ [τ k₀.castSucc, τ k₀.succ] ++
        List.ofFn (fun t : Fin (m + 1 - k₀.1) ↦ τ ⟨k₀.1 + 1 + 1 + t.1, by omega⟩) := by
    refine List.ext_getElem (by simp; omega) fun r hr _ ↦ ?_
    simp only [List.append_assoc, List.getElem_ofFn, List.getElem_append, List.length_ofFn,
      List.length_cons, List.length_nil]
    split_ifs with ha hb
    · rfl
    · rcases (by omega : r - k₀.1 = 0 ∨ r - k₀.1 = 1) with hc | hc
      · simp only [hc, List.getElem_cons_zero]; congr 1; exact Fin.ext (by simp; omega)
      · simp only [hc, List.getElem_cons_succ, List.getElem_cons_zero]
        congr 1; exact Fin.ext (by simp; omega)
    · congr 1; exact Fin.ext (by simp; omega)
  rw [hsplit1, hsplit2]
  simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one]
  have hL : (List.ofFn fun t : Fin k₀.1 ↦ FreeSemigroup.toFreeMonoid (g ⟨t.1, by omega⟩)).prod =
      FreeMonoid.ofList (List.ofFn fun t : Fin k₀.1 ↦ τ ⟨t.1, by omega⟩) := by
    rw [← prod_ofFn_freeMonoid_of']; congr 2; funext t
    exact congrArg FreeSemigroup.toFreeMonoid (hpre _ (by simp [Fin.lt_def, t.isLt]))
  have hR : (List.ofFn fun t : Fin (m + 1 - k₀.1) ↦
      FreeSemigroup.toFreeMonoid (g ⟨k₀.1 + 1 + t.1, by omega⟩)).prod = FreeMonoid.ofList
        (List.ofFn fun t : Fin (m + 1 - k₀.1) ↦ τ ⟨k₀.1 + 1 + 1 + t.1, by omega⟩) := by
    rw [← prod_ofFn_freeMonoid_of']; congr 2; funext t
    rw [hsuf _ (by simp [Fin.lt_def]; omega),
      show (⟨k₀.1 + 1 + t.1, by omega⟩ : Fin (m + 2)).succ = ⟨k₀.1 + 1 + 1 + t.1, by omega⟩ from
        Fin.ext (by simp; omega)]; rfl
  rw [hL, hR, hmid]; rfl

private lemma satisfiesPermId_of_word_factor {F A : Type*} [CommRing F] [NonUnitalRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] {m : ℕ}
    {σ : Equiv.Perm (Fin (m + 2))} (hσ : SatisfiesPermId F A (Nat.succ_pos (m + 1)) σ)
    {τ : Equiv.Perm (Fin (m + 3))} (g : Fin (m + 2) → FreeSemigroup (Fin (m + 3)))
    (extWord : FreeSemigroup (Fin (m + 2)) → FreeSemigroup (Fin (m + 3)))
    (hext : ∀ w : Fin (m + 3) → A, ∃ (f : A → A) (v : Fin (m + 2) → A),
      FreeSemigroup.lift w (NonUnitalFreeAlgebra.permWord (Nat.succ_pos (m + 2)) 1) =
        f (FreeSemigroup.lift v (NonUnitalFreeAlgebra.permWord (Nat.succ_pos (m + 1)) 1)) ∧
      ∀ u, FreeSemigroup.lift w (extWord u) = f (FreeSemigroup.lift v u))
    (hword_σ : FreeSemigroup.lift g (NonUnitalFreeAlgebra.permWord (Nat.succ_pos (m + 1)) σ) =
      extWord (NonUnitalFreeAlgebra.permWord (Nat.succ_pos (m + 1)) σ))
    (hword_one : FreeSemigroup.lift g (NonUnitalFreeAlgebra.permWord (Nat.succ_pos (m + 1)) 1) =
      NonUnitalFreeAlgebra.permWord (Nat.succ_pos (m + 2)) τ) :
    SatisfiesPermId F A (Nat.succ_pos (m + 2)) τ := by
  rw [satisfiesPermId_iff_eval_eq] at hσ ⊢; intro w; obtain ⟨f, v, h1, h2⟩ := hext w
  calc FreeSemigroup.lift w (NonUnitalFreeAlgebra.permWord (Nat.succ_pos (m + 2)) 1)
      = f (FreeSemigroup.lift v (NonUnitalFreeAlgebra.permWord (Nat.succ_pos (m + 1)) 1)) := h1
    _ = f (FreeSemigroup.lift v (NonUnitalFreeAlgebra.permWord (Nat.succ_pos (m + 1)) σ)) :=
        congrArg f (hσ v)
    _ = FreeSemigroup.lift w
          (extWord (NonUnitalFreeAlgebra.permWord (Nat.succ_pos (m + 1)) σ)) := (h2 _).symm
    _ = FreeSemigroup.lift (FreeSemigroup.lift w ∘ g)
          (NonUnitalFreeAlgebra.permWord (Nat.succ_pos (m + 1)) σ) := by
        rw [← hword_σ, lift_lift_freeSemigroup]
    _ = FreeSemigroup.lift (FreeSemigroup.lift w ∘ g)
          (NonUnitalFreeAlgebra.permWord (Nat.succ_pos (m + 1)) 1) :=
        (hσ (FreeSemigroup.lift w ∘ g)).symm
    _ = FreeSemigroup.lift w (NonUnitalFreeAlgebra.permWord (Nat.succ_pos (m + 2)) τ) := by
        rw [← hword_one, lift_lift_freeSemigroup]

private lemma satisfiesPermId_cycleRange_head {F A : Type*} [CommRing F] [NonUnitalRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] {n : ℕ} (hn2 : 2 ≤ n)
    {σ : Equiv.Perm (Fin n)} (hσ : SatisfiesPermId F A (by omega : 0 < n) σ) :
    SatisfiesPermId F A (Nat.succ_pos n) (Fin.cycleRange (σ ⟨0, by omega⟩).castSucc) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let i₀ : Fin (m + 2) := σ 0
  let g : Fin (m + 2) → FreeSemigroup (Fin (m + 3)) := fun r ↦
    if r = i₀ then FreeSemigroup.of 0 * FreeSemigroup.of i₀.succ else FreeSemigroup.of r.succ
  refine satisfiesPermId_of_word_factor hσ g
    (fun u ↦ FreeSemigroup.of 0 * FreeSemigroup.map Fin.succ u)
    (fun w ↦ ⟨(w 0 * ·), w ∘ Fin.succ, ?_, ?_⟩) ?_ ?_
  · rw [NonUnitalFreeAlgebra.permWord_def,
      FreeSemigroup.ofFin_succ (Nat.succ_pos (m + 1)) (⇑(1 : Equiv.Perm (Fin (m + 3)))),
      map_mul, FreeSemigroup.lift_of,
      show (⇑(1 : Equiv.Perm (Fin (m + 3))) ∘ Fin.succ) =
        (Fin.succ ∘ ⇑(1 : Equiv.Perm (Fin (m + 2)))) from rfl,
      ← FreeSemigroup.map_ofFin, lift_comp_map_freeSemigroup,
      NonUnitalFreeAlgebra.permWord_def]; rfl
  · intro u; dsimp; rw [map_mul, FreeSemigroup.lift_of, lift_comp_map_freeSemigroup]
  · rw [NonUnitalFreeAlgebra.permWord_def,
      FreeSemigroup.ofFin_succ (Nat.succ_pos m) (σ : Fin (m + 2) → Fin (m + 2)),
      map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.map_of,
      show g (σ 0) = FreeSemigroup.of 0 * FreeSemigroup.of i₀.succ from by simp [i₀, g],
      mul_assoc, lift_ofFin_eq_map _ _ _ Fin.succ fun k ↦ by
        have hne : σ k.succ ≠ i₀ := fun h ↦ Fin.succ_ne_zero k (σ.injective h)
        simp [g, hne]]
  · rw [NonUnitalFreeAlgebra.permWord_def, NonUnitalFreeAlgebra.permWord_def]
    refine lift_ofFin_one_eq_of_split i₀ g (Fin.cycleRange i₀.castSucc) (fun r hr ↦ ?_) ?_
      (fun r hr ↦ ?_)
    · dsimp [g]; rw [ite_eq_right (Fin.ne_of_lt hr),
        Fin.cycleRange_of_lt (Fin.castSucc_lt_castSucc_iff.mpr hr), Fin.coeSucc_eq_succ]
    · simp only [g, ↓reduceIte, Fin.cycleRange_self,
        Fin.cycleRange_of_gt (Fin.castSucc_lt_succ : i₀.castSucc < i₀.succ)]
    · dsimp [g]; rw [ite_eq_right (Fin.ne_of_gt hr), Fin.cycleRange_of_gt
        (lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hr) Fin.castSucc_lt_succ)]

private lemma satisfiesPermId_cycleIcc_last {F A : Type*} [CommRing F] [NonUnitalRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] {n : ℕ} (hn2 : 2 ≤ n)
    {σ : Equiv.Perm (Fin n)} (hσ : SatisfiesPermId F A (by omega : 0 < n) σ) :
    SatisfiesPermId F A (Nat.succ_pos n)
      (Fin.cycleIcc (σ ⟨n - 1, by omega⟩).succ (Fin.last n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let j₀ : Fin (m + 2) := σ (Fin.last (m + 1))
  let g : Fin (m + 2) → FreeSemigroup (Fin (m + 3)) := fun r ↦
    if r = j₀ then FreeSemigroup.of j₀.castSucc * FreeSemigroup.of (Fin.last (m + 2))
    else FreeSemigroup.of r.castSucc
  let τ : Equiv.Perm (Fin (m + 3)) := (Fin.cycleIcc j₀.succ (Fin.last (m + 2)))⁻¹
  have hτ_sat : SatisfiesPermId F A (Nat.succ_pos (m + 2)) τ := by
    refine satisfiesPermId_of_word_factor hσ g
      (fun u ↦ FreeSemigroup.map Fin.castSucc u * FreeSemigroup.of (Fin.last (m + 2)))
      (fun w ↦ ⟨(· * w (Fin.last (m + 2))), w ∘ Fin.castSucc, ?_, ?_⟩) ?_ ?_
    · rw [NonUnitalFreeAlgebra.permWord_def,
        ofFin_snoc (Nat.succ_pos (m + 1)) (⇑(1 : Equiv.Perm (Fin (m + 3)))),
        map_mul, FreeSemigroup.lift_of,
        show (⇑(1 : Equiv.Perm (Fin (m + 3))) ∘ Fin.castSucc) =
          (Fin.castSucc ∘ ⇑(1 : Equiv.Perm (Fin (m + 2)))) from rfl,
        ← FreeSemigroup.map_ofFin, lift_comp_map_freeSemigroup,
        NonUnitalFreeAlgebra.permWord_def]; rfl
    · intro u; dsimp; rw [map_mul, FreeSemigroup.lift_of, lift_comp_map_freeSemigroup]
    · rw [NonUnitalFreeAlgebra.permWord_def,
        ofFin_snoc (Nat.succ_pos m) (σ : Fin (m + 2) → Fin (m + 2)),
        map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.map_of,
        show g (σ (Fin.last (m + 1))) =
          FreeSemigroup.of j₀.castSucc * FreeSemigroup.of (Fin.last (m + 2)) from by simp [j₀, g],
        ← mul_assoc, lift_ofFin_eq_map _ _ _ Fin.castSucc fun k ↦ by
          have hne : σ k.castSucc ≠ j₀ := fun h ↦ Fin.castSucc_ne_last k (σ.injective h)
          simp [g, hne]]
    · have hτ_le : ∀ r : Fin (m + 3), r < j₀.succ → τ r = r := fun r hr ↦
        Equiv.Perm.inv_eq_iff_eq.mpr (Fin.cycleIcc_of_lt hr).symm
      have hτ_gt : ∀ r : Fin (m + 3), j₀.succ < r → τ r = r - 1 := fun r hr ↦
        Equiv.Perm.inv_eq_iff_eq.mpr <| by
          rw [Fin.cycleIcc_of_ge_of_lt
            (by rw [Fin.le_iff_val_le_val, Fin.val_sub_one_of_ne_zero (Fin.ne_zero_of_lt hr)]
                exact Nat.le_sub_one_of_lt (Fin.lt_def.mp hr))
            (by rw [Fin.lt_def, Fin.val_sub_one_of_ne_zero (Fin.ne_zero_of_lt hr), Fin.val_last]
                have := r.isLt; omega), sub_add_cancel]
      have hτ_mid : τ j₀.succ = Fin.last (m + 2) :=
        Equiv.Perm.inv_eq_iff_eq.mpr (Fin.cycleIcc_of_last (Fin.le_last j₀.succ)).symm
      rw [NonUnitalFreeAlgebra.permWord_def, NonUnitalFreeAlgebra.permWord_def]
      refine lift_ofFin_one_eq_of_split j₀ g τ (fun r hr ↦ ?_) ?_ (fun r hr ↦ ?_)
      · dsimp [g]; rw [ite_eq_right (Fin.ne_of_lt hr),
          hτ_le r.castSucc (Fin.castSucc_lt_succ_iff.mpr hr.le)]
      · simp only [g, ↓reduceIte, hτ_le j₀.castSucc Fin.castSucc_lt_succ, hτ_mid]
      · dsimp [g]; rw [ite_eq_right (Fin.ne_of_gt hr), hτ_gt r.succ (Fin.succ_lt_succ_iff.mpr hr)]
        congr 1; exact Fin.ext (by rw [Fin.val_sub_one_of_ne_zero (Fin.succ_ne_zero r)]; rfl)
  have hτ_inv : τ⁻¹ ∈ permSubgroup F A (Nat.succ_pos (m + 2)) :=
    (permSubgroup F A (Nat.succ_pos (m + 2))).inv_mem ((mem_permSubgroup_iff _).mpr hτ_sat)
  rw [show (⟨(m + 2) - 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) from Fin.ext rfl]
  simpa [τ, inv_inv, j₀] using (mem_permSubgroup_iff _).mp hτ_inv

private lemma isEventuallyCommutativeDeg_of_swap_zero_one_mem_of_cycleIcc_mem {F A : Type*}
    [CommRing F] [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    {m : ℕ} (h01 : Equiv.swap (0 : Fin (m + 3)) 1 ∈ permSubgroup F A (Nat.succ_pos (m + 2)))
    (hcyc : Fin.cycleIcc (1 : Fin (m + 3)) (Fin.last (m + 2)) ∈
      permSubgroup F A (Nat.succ_pos (m + 2))) :
    IsEventuallyCommutativeDeg F A (m + 3) := by
  have hrot_eq : Equiv.swap (0 : Fin (m + 3)) 1 *
      Fin.cycleIcc (1 : Fin (m + 3)) (Fin.last (m + 2)) = finRotate (m + 3) := by
    refine Equiv.Perm.ext fun x ↦ ?_; rw [Equiv.Perm.mul_apply]
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [Fin.cycleIcc_of_lt Fin.zero_lt_one, Equiv.swap_apply_left, finRotate_apply_zero]
    · rcases eq_or_ne x (Fin.last (m + 2)) with rfl | hxl
      · rw [Fin.cycleIcc_of_last (by simp [Fin.le_iff_val_le_val]),
          Equiv.swap_apply_right, finRotate_last]
      · have hxl' : x < Fin.last (m + 2) := Fin.lt_last_iff_ne_last.mpr hxl
        have hxl_val : x.1 + 1 < m + 3 := by simpa [Fin.lt_def] using hxl'
        have hne0 : x + 1 ≠ 0 := fun h ↦ by
          have hv := congrArg Fin.val h; rw [Fin.val_add_one_of_lt' hxl_val] at hv; simp at hv
        have hne1 : x + 1 ≠ 1 := fun h ↦ by
          have hv := congrArg Fin.val h; rw [Fin.val_add_one_of_lt' hxl_val] at hv
          simp at hv; omega
        rw [Fin.cycleIcc_of_ge_of_lt (by simp [Fin.le_iff_val_le_val,
            Nat.one_le_iff_ne_zero.mpr (fun h ↦ hx0 (Fin.ext h))]) hxl',
          Equiv.swap_apply_of_ne_of_ne hne0 hne1, finRotate_apply]
  have hcl : Subgroup.closure
      ({finRotate (m + 3), Equiv.swap (0 : Fin (m + 3)) (finRotate (m + 3) 0)} :
        Set (Equiv.Perm (Fin (m + 3)))) = ⊤ :=
    Equiv.Perm.closure_cycle_adjacent_swap (isCycle_finRotate_of_le (by omega))
      (support_finRotate_of_le (by omega)) 0
  have hsub : ({finRotate (m + 3), Equiv.swap (0 : Fin (m + 3)) (finRotate (m + 3) 0)} :
      Set (Equiv.Perm (Fin (m + 3)))) ⊆ permSubgroup F A (Nat.succ_pos (m + 2)) := by
    rintro τ (rfl | rfl)
    · rw [← hrot_eq]; exact (permSubgroup F A (Nat.succ_pos (m + 2))).mul_mem h01 hcyc
    · simpa [finRotate_apply_zero] using h01
  exact (isEventuallyCommutativeDeg_iff_permSubgroup_eq_top (by omega : 2 ≤ m + 3)).mpr
    (top_le_iff.mp (hcl ▸ (Subgroup.closure_le _).mpr hsub))

variable {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

/-- Theorem from Section `sec:more examples` (`eq:2`): if `2 ≤ n` and `A` satisfies the
permutation identity for the transposition `(0, n - 1)` (`(1 n)` in 1-based indexing), then `A`
is eventually commutative of degree `n + 1`. -/
theorem isEventuallyCommutativeDeg_of_swap_zero_last {n : ℕ} (hn2 : 2 ≤ n)
    (h : SatisfiesPermId F A (by omega : 0 < n)
      (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨n - 1, by omega⟩)) :
    IsEventuallyCommutativeDeg F A (n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let σ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 (Fin.last (m + 1))
  have h' : SatisfiesPermId F A (Nat.succ_pos (m + 1)) σ := h
  have hstep_last : Equiv.swap (0 : Fin (m + 3)) (Fin.last (m + 1)).castSucc ∈
      permSubgroup F A (Nat.succ_pos (m + 2)) := by
    have hs := satisfiesPermId_permStep (Nat.succ_pos (m + 1)) (Fin.last (m + 3)) h'
    rwa [permStep_last, embedPermSucc_swap, ← mem_permSubgroup_iff] at hs
  have hc1 : Fin.cycleRange (Fin.last (m + 1)).castSucc ∈
      permSubgroup F A (Nat.succ_pos (m + 2)) := by
    have hc := satisfiesPermId_cycleRange_head hn2 h'
    rwa [show (⟨0, by omega⟩ : Fin (m + 2)) = 0 from rfl, Equiv.swap_apply_left,
      ← mem_permSubgroup_iff] at hc
  have hc2 : Fin.cycleIcc (1 : Fin (m + 3)) (Fin.last (m + 2)) ∈
      permSubgroup F A (Nat.succ_pos (m + 2)) := by
    have hc := satisfiesPermId_cycleIcc_last hn2 h'
    rwa [show (⟨(m + 2) - 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) from Fin.ext rfl,
      Equiv.swap_apply_right, show (0 : Fin (m + 2)).succ = 1 from rfl,
      ← mem_permSubgroup_iff] at hc
  have h01_eq : Fin.cycleRange (Fin.last (m + 1)).castSucc *
      Equiv.swap (0 : Fin (m + 3)) (Fin.last (m + 1)).castSucc *
      (Fin.cycleRange (Fin.last (m + 1)).castSucc)⁻¹ = Equiv.swap (0 : Fin (m + 3)) 1 := by
    rw [Equiv.mul_swap_eq_swap_mul, mul_inv_cancel_right, Fin.cycleRange_self,
      Fin.cycleRange_of_lt (by simp [Fin.lt_def] : (0 : Fin (m + 3)) < _), zero_add,
      Equiv.swap_comm]
  exact isEventuallyCommutativeDeg_of_swap_zero_one_mem_of_cycleIcc_mem
    (h01_eq ▸ (permSubgroup F A (Nat.succ_pos (m + 2))).mul_mem
      ((permSubgroup F A (Nat.succ_pos (m + 2))).mul_mem hc1 hstep_last)
      ((permSubgroup F A (Nat.succ_pos (m + 2))).inv_mem hc1)) hc2

/-- Theorem from Section `sec:more examples` (`eq:3a`): if `2 ≤ n` and `A` satisfies the
permutation identity for the $n$-cycle `finRotate n`, then `A` is eventually commutative of
degree `n + 1`. -/
theorem isEventuallyCommutativeDeg_of_finRotate {n : ℕ} (hn2 : 2 ≤ n)
    (h : SatisfiesPermId F A (by omega : 0 < n) (finRotate n)) :
    IsEventuallyCommutativeDeg F A (n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h01_eq : Fin.cycleRange (1 : Fin (m + 3)) = Equiv.swap (0 : Fin (m + 3)) 1 := by
    refine Equiv.Perm.ext fun x ↦ ?_; rw [Fin.cycleRange_apply]; split_ifs with hlt heq
    · obtain rfl : x = 0 := Fin.ext (by have := Fin.lt_def.mp hlt; simp at this; omega)
      rw [zero_add, Equiv.swap_apply_left]
    · rw [heq, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h0 ↦ hlt (by simp [h0])) heq]
  have h01 : Equiv.swap (0 : Fin (m + 3)) 1 ∈ permSubgroup F A (Nat.succ_pos (m + 2)) := by
    have hc := satisfiesPermId_cycleRange_head hn2 h
    rw [show (⟨0, by omega⟩ : Fin (m + 2)) = 0 from rfl, finRotate_apply_zero,
      show (1 : Fin (m + 2)).castSucc = (1 : Fin (m + 3)) from rfl] at hc
    rwa [← h01_eq, mem_permSubgroup_iff]
  have hc2 : Fin.cycleIcc (1 : Fin (m + 3)) (Fin.last (m + 2)) ∈
      permSubgroup F A (Nat.succ_pos (m + 2)) := by
    have hc := satisfiesPermId_cycleIcc_last hn2 h
    rwa [show (⟨(m + 2) - 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) from Fin.ext rfl,
      finRotate_last, show (0 : Fin (m + 2)).succ = 1 from rfl, ← mem_permSubgroup_iff] at hc
  exact isEventuallyCommutativeDeg_of_swap_zero_one_mem_of_cycleIcc_mem h01 hc2

end MoreExamples

end Papers.arxiv_2407_09666
