module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Anbarloei, "On weakly S-primary
   hyyperideals", arXiv:2408.01758v1, https://arxiv.org/abs/2408.01758v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01758.Defs
public import PaperLib.Algebra.Hyperstructure.KrasnerMNHyperring.Hypermodule
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Field.Rat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Strongly Weakly $n$-ary $S$-Primary Hyperideals and Nakayama's Lemma

This module formalizes the strongly weakly $n$-ary primary and $S$-primary hyperideal theory from
Section 3 of Mahdi Anbarloei, *"On weakly $S$-primary hyperideals"* (`arXiv:2408.01758v1`, lines
400–442), together with concrete non-degenerate separating witnesses:

1. **Strongly weakly $n$-ary primary hyperideals (`IsStronglyWeaklyNAryPrimary`)**:
   definition via $n$-ary hyperideal products (`MNHyperideal.naryProd`), equivalence with
   `IsStronglyWeaklyNArySPrimary Q {1}`, and implications to weakly $n$-ary primary and $S$-primary
   hyperideals.
2. **Replacement vanishing theorem**: if `x : Fin n → A` has `hmul x = 0` while every coordinate
   fails the strongly weakly $S$-primary conditions for `s`, replacing any subset `J` of
   coordinates by `Q` annihilates the resulting $n$-ary product
   (`naryProd_update_subset_zero_of_isStronglyWeaklySPrimaryElem` and
   `naryProd_ite_principal_eq_bot_of_isStronglyWeaklySPrimaryElem`).
3. **Reduction to $n$-ary $S$-primarity, radical nilpotence, and Nakayama's Lemma**:
   - If `naryProd (fun _ ↦ Q) ≠ ⊥`, `Q` is $n$-ary $S$-primary
     (`IsStronglyWeaklyNArySPrimary.isNArySPrimary_of_naryProd_ne_bot`).
   - Otherwise `Q.rad = (⊥ : MNHyperideal A).rad`
     (`IsStronglyWeaklyNArySPrimary.rad_eq_rad_bot_of_not_isNArySPrimary`).
   - Any $(m, n)$-hypermodule `M` with `Set.univ = MNModule.smulTwoSet (Q : Set A) Set.univ`
     for such `Q` collapses to `{0}`
     (`eq_zero_of_univ_eq_smulTwoSet_of_isStronglyWeaklyNArySPrimary`).
4. **Non-degenerate `Q ≠ ⊥` separating witnesses (`WitnessRing`, `WitnessRingN`)**:
   commutative torsion-free quotient rings `ℚ[Y, Z, W] / (Y Z, Y W, Z W, W^2)` (`WitnessRing`)
   and `ℚ[Y_0, ..., Y_{n-1}, W] / ({Y_i Y_j | i ≠ j}, {Y_i W}, W^2)` (`WitnessRingN n`), furnishing
   nonzero principal hyperideals `Q ≠ ⊥` that are strongly weakly $n$-ary `{1}`-primary yet not
   $n$-ary `{1}`-primary (at `n = 2` for `WitnessRing`, and for all `2 ≤ m, 2 ≤ n` for
   `WitnessRingN n`).

## Source correspondence

- `main.tex`: lines 400–442 (`\label{27}`,
  unlabeled radical theorem, and `\label{29}` Nakayama's Lemma).

## Formalization Notes

None for the results formalized in this module.
-/

public section

namespace Papers.arxiv_2408_01758

open _root_.CanonicalNAryHypergroup _root_.CommKrasnerMNHyperring _root_.MNHyperideal

/-! ### Section 1: Strongly Weakly $n$-ary Primary Hyperideals -/

section StronglyWeaklyPrimary

variable {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]
variable {Q : MNHyperideal A} {S : Set A}

private lemma principal_one_eq_top : MNHyperideal.principal (1 : A) = ⊤ :=
  (eq_top_iff_one_mem _).mpr (mem_principal_self 1)

private lemma naryProd_mono {Qs₁ Qs₂ : Fin n → MNHyperideal A} (h : ∀ i, Qs₁ i ≤ Qs₂ i) :
    MNHyperideal.naryProd Qs₁ ≤ MNHyperideal.naryProd Qs₂ := by
  rw [naryProd_le_iff]
  exact fun v hv ↦ hmul_mem_naryProd fun i ↦ h i (hv i)

/-- A hyperideal `Q` is strongly weakly `n`-ary primary if `Q ≠ ⊤` and whenever
`MNHyperideal.naryProd Qs ≠ ⊥` and `MNHyperideal.naryProd Qs ≤ Q`, some index `i : Fin n`
satisfies `Qs i ≤ Q` or `MNHyperideal.naryProd (Function.update Qs i ⊤) ≤ Q.rad`. -/
def IsStronglyWeaklyNAryPrimary (Q : MNHyperideal A) : Prop :=
  Q ≠ ⊤ ∧ ∀ Qs : Fin n → MNHyperideal A,
    MNHyperideal.naryProd Qs ≠ ⊥ → MNHyperideal.naryProd Qs ≤ Q →
    ∃ i : Fin n, Qs i ≤ Q ∨ MNHyperideal.naryProd (Function.update Qs i ⊤) ≤ Q.rad

/-- Characterization of `IsStronglyWeaklyNAryPrimary`. -/
@[grind =] theorem isStronglyWeaklyNAryPrimary_iff :
    IsStronglyWeaklyNAryPrimary Q ↔
      Q ≠ ⊤ ∧ ∀ Qs : Fin n → MNHyperideal A,
        MNHyperideal.naryProd Qs ≠ ⊥ → MNHyperideal.naryProd Qs ≤ Q →
        ∃ i : Fin n, Qs i ≤ Q ∨ MNHyperideal.naryProd (Function.update Qs i ⊤) ≤ Q.rad :=
  Iff.rfl

/-- Definitional unfolding of `IsStronglyWeaklyNAryPrimary`. -/
lemma isStronglyWeaklyNAryPrimary_def (Q : MNHyperideal A) :
    IsStronglyWeaklyNAryPrimary Q =
      (Q ≠ ⊤ ∧ ∀ Qs : Fin n → MNHyperideal A,
        MNHyperideal.naryProd Qs ≠ ⊥ → MNHyperideal.naryProd Qs ≤ Q →
        ∃ i : Fin n, Qs i ≤ Q ∨ MNHyperideal.naryProd (Function.update Qs i ⊤) ≤ Q.rad) :=
  propext isStronglyWeaklyNAryPrimary_iff

/-- A strongly weakly `n`-ary primary hyperideal is proper (`Q ≠ ⊤`). -/
theorem IsStronglyWeaklyNAryPrimary.ne_top (hQ : IsStronglyWeaklyNAryPrimary Q) : Q ≠ ⊤ :=
  hQ.1

/-- `IsStronglyWeaklyNAryPrimary Q` coincides with `IsStronglyWeaklyNArySPrimary Q {1}`. -/
theorem isStronglyWeaklyNAryPrimary_iff_isStronglyWeaklyNArySPrimary_singleton :
    IsStronglyWeaklyNAryPrimary Q ↔ IsStronglyWeaklyNArySPrimary Q {1} := by
  rw [isStronglyWeaklyNAryPrimary_iff, isStronglyWeaklyNArySPrimary_iff,
    Set.disjoint_singleton_right, SetLike.mem_coe, ← eq_top_iff_one_mem]
  simp [isStronglyWeaklySPrimaryElem_iff, principal_one_eq_top, one_mulTwo, IsConcreteLE.le_iff]

/-- Every strongly weakly `n`-ary primary hyperideal is weakly `n`-ary primary. -/
theorem IsStronglyWeaklyNAryPrimary.isWeaklyNAryPrimary (hQ : IsStronglyWeaklyNAryPrimary Q) :
    IsWeaklyNAryPrimary Q :=
  isWeaklyNAryPrimary_iff_isWeaklyNArySPrimary_singleton.mpr
    (isStronglyWeaklyNAryPrimary_iff_isStronglyWeaklyNArySPrimary_singleton.mp
      hQ).isWeaklyNArySPrimary

/-- Every strongly weakly `n`-ary primary hyperideal disjoint from a nonempty set `S` is strongly
weakly `n`-ary `S`-primary. -/
theorem IsStronglyWeaklyNAryPrimary.isStronglyWeaklyNArySPrimary
    (hQ : IsStronglyWeaklyNAryPrimary Q) (hdisj : Disjoint (Q : Set A) S) (hS : S.Nonempty) :
    IsStronglyWeaklyNArySPrimary Q S := by
  obtain ⟨s, hs⟩ := hS
  rw [isStronglyWeaklyNArySPrimary_iff]
  refine ⟨hdisj, s, hs, isStronglyWeaklySPrimaryElem_iff.mpr fun Qs hne hle ↦ ?_⟩
  obtain ⟨i, hi | hi⟩ := hQ.2 Qs hne hle
  · exact ⟨i, Or.inl fun x hx ↦ Q.mulTwo_mem s (hi hx)⟩
  · refine ⟨i, Or.inr (le_trans (naryProd_mono fun j ↦ ?_) hi)⟩
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]

/-- `Q.IsNAryPrimary` coincides with `Q.IsNArySPrimary {1}`. -/
theorem isNAryPrimary_iff_isNArySPrimary_singleton :
    Q.IsNAryPrimary ↔ Q.IsNArySPrimary {1} := by
  rw [isNAryPrimary_def, isNArySPrimary_def, Set.disjoint_singleton_right,
    SetLike.mem_coe, ← eq_top_iff_one_mem]
  simp [one_mulTwo]

end StronglyWeaklyPrimary

/-! ### Section 2: Replacement Vanishing Theorem for Strongly Weakly $S$-Primary Elements -/

section ReplacementVanishing

variable {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]
variable {Q : MNHyperideal A} {s : A}

private lemma naryProd_le_of_le_principal_sup {x : Fin n → A} (hxQ : hmul x ∈ Q)
    {Qs : Fin n → MNHyperideal A} (hQs : ∀ j, Qs j ≤ MNHyperideal.principal (x j) ⊔ Q) :
    MNHyperideal.naryProd Qs ≤ Q := by
  rw [naryProd_le_iff]
  intro w hw
  have hsup : ∀ j : Fin n, ∃ p ∈ MNHyperideal.principal (x j), ∃ q ∈ Q, w j ∈ haddTwo p q :=
    fun j ↦ mem_sup_iff.mp (hQs j (hw j))
  choose p hp q hq hwpq using hsup
  choose r hr using fun j ↦ mem_principal_iff.mp (hp j)
  have hp_mem : hmul p ∈ Q := by
    have hpeq : p = fun j ↦ mulTwo (r j) (x j) := funext hr
    rw [hpeq, hmul_mulTwo]
    exact Q.mulTwo_mem (hmul r) hxQ
  let u : ℕ → Fin n → A := fun k j ↦ if j.val < k then w j else p j
  have hu : ∀ k : ℕ, k ≤ n → hmul (u k) ∈ Q := by
    intro k
    induction k with
    | zero =>
        intro _
        have hu0 : u 0 = p := funext fun j ↦ ite_eq_right_iff.mpr (Nat.not_lt_zero j.val).elim
        simpa [hu0] using hp_mem
    | succ k ih =>
        intro hk
        let j₀ : Fin n := ⟨k, hk⟩
        have hstep : u (k + 1) = Function.update (u k) j₀ (w j₀) := by
          ext j
          rcases eq_or_ne j j₀ with rfl | hj
          · simp [u, j₀]
          · have hne : j.val ≠ k := fun h ↦ hj (Fin.ext h)
            have hlt : j.val < k + 1 ↔ j.val < k := by omega
            simp [u, hj, hlt]
        have huk : Function.update (u k) j₀ (p j₀) = u k := by
          ext j
          rcases eq_or_ne j j₀ with rfl | hj
          · simp [u, j₀]
          · simp [hj]
        have himg : hmul (Function.update (u k) j₀ (w j₀)) ∈
            (fun a ↦ hmul (Function.update (u k) j₀ a)) '' haddTwo (p j₀) (q j₀) :=
          ⟨w j₀, hwpq j₀, rfl⟩
        rw [haddTwo_def, hmul_hadd] at himg
        have htwo : (fun t : Fin m ↦
            hmul (Function.update (u k) j₀ (NAry.twoSlot m (p j₀) (q j₀) 0 t))) =
            NAry.twoSlot m (hmul (u k)) (hmul (Function.update (u k) j₀ (q j₀))) 0 := by
          ext t
          rw [NAry.twoSlot_apply]
          split_ifs with ht0 ht1
          · rw [(Fin.ext ht0 : t = ⟨0, by omega⟩), NAry.twoSlot_mk_zero, huk]
          · rw [(Fin.ext ht1 : t = ⟨1, by omega⟩), NAry.twoSlot_mk_one]
          · rw [NAry.twoSlot_of_two_le _ _ _ (by omega : 2 ≤ t.val)]
            exact hmul_zero _ ⟨j₀, Function.update_self _ _ _⟩
        rw [htwo, ← haddTwo_def] at himg
        rw [hstep]
        exact Q.haddTwo_subset (ih (Nat.le_of_lt hk))
          (Q.hmul_mem j₀ _ (by simpa using hq j₀)) himg
  have hun : u n = w := funext fun j ↦ ite_eq_left_iff.mpr fun h ↦ absurd j.isLt h
  simpa [hun] using hu n le_rfl

/-- Hyperideal-product form of the replacement vanishing theorem for a strongly weakly `S`-primary
element `s`: if `hmul x = 0` while `mulTwo s (x i) ∉ Q` and `hmul (Function.update x i s) ∉ Q.rad`
for every `i : Fin n`, then replacing any subset `J : Finset (Fin n)` of coordinates with `Q`
yields `⊥`. -/
theorem naryProd_ite_principal_eq_bot_of_isStronglyWeaklySPrimaryElem
    (hsElem : IsStronglyWeaklySPrimaryElem Q s)
    {x : Fin n → A} (hx0 : hmul x = 0)
    (hxQ : ∀ i : Fin n, mulTwo s (x i) ∉ Q)
    (hxRad : ∀ i : Fin n, hmul (Function.update x i s) ∉ Q.rad)
    (J : Finset (Fin n)) :
    MNHyperideal.naryProd (fun j ↦ if j ∈ J then Q else MNHyperideal.principal (x j)) = ⊥ := by
  let Qs : Fin n → MNHyperideal A := fun j ↦
    if j ∈ J then MNHyperideal.principal (x j) ⊔ Q else MNHyperideal.principal (x j)
  have hle : MNHyperideal.naryProd Qs ≤ Q := by
    refine naryProd_le_of_le_principal_sup (hx0.symm ▸ Q.zero_mem) fun j ↦ ?_
    dsimp only [Qs]; split_ifs <;> simp [le_sup_left]
  have hbot : MNHyperideal.naryProd Qs = ⊥ := by
    by_contra hne
    obtain ⟨i, hi | hi⟩ := (isStronglyWeaklySPrimaryElem_iff.mp hsElem) Qs hne hle
    · have hxi : x i ∈ Qs i := by
        dsimp only [Qs]; split_ifs
        · exact (le_sup_left : MNHyperideal.principal (x i) ≤ _) (mem_principal_self (x i))
        · exact mem_principal_self (x i)
      exact hxQ i (hi (x i) hxi)
    · rw [naryProd_update_principal_le_iff] at hi
      refine hxRad i (hi x fun j ↦ ?_)
      dsimp only [Qs]; split_ifs
      · exact (le_sup_left : MNHyperideal.principal (x j) ≤ _) (mem_principal_self (x j))
      · exact mem_principal_self (x j)
  refine le_bot_iff.mp (le_trans (naryProd_mono fun j ↦ ?_) hbot.le)
  dsimp only [Qs]; split_ifs <;> simp [le_sup_right]

/-- Elementwise tuple form of the replacement vanishing theorem for a strongly weakly `S`-primary
element `s`. -/
theorem naryProd_update_subset_zero_of_isStronglyWeaklySPrimaryElem
    (hsElem : IsStronglyWeaklySPrimaryElem Q s)
    {x : Fin n → A} (hx0 : hmul x = 0)
    (hxQ : ∀ i : Fin n, mulTwo s (x i) ∉ Q)
    (hxRad : ∀ i : Fin n, hmul (Function.update x i s) ∉ Q.rad)
    (J : Finset (Fin n)) (v : Fin n → A)
    (hv_out : ∀ j ∉ J, v j = x j) (hv_in : ∀ j ∈ J, v j ∈ Q) :
    hmul v = 0 := by
  have hmem : hmul v ∈
      MNHyperideal.naryProd (fun j ↦ if j ∈ J then Q else MNHyperideal.principal (x j)) := by
    refine hmul_mem_naryProd fun j ↦ ?_
    by_cases hj : j ∈ J
    · simp [hj, hv_in j hj]
    · simp only [hj, ↓reduceIte, hv_out j hj]; exact mem_principal_self (x j)
  rw [naryProd_ite_principal_eq_bot_of_isStronglyWeaklySPrimaryElem
    hsElem hx0 hxQ hxRad J, mem_bot] at hmem
  exact hmem

/-- Full replacement (`J = Finset.univ`) corollary of the replacement vanishing theorem. -/
theorem naryProd_const_eq_bot_of_isStronglyWeaklySPrimaryElem
    (hsElem : IsStronglyWeaklySPrimaryElem Q s)
    {x : Fin n → A} (hx0 : hmul x = 0)
    (hxQ : ∀ i : Fin n, mulTwo s (x i) ∉ Q)
    (hxRad : ∀ i : Fin n, hmul (Function.update x i s) ∉ Q.rad) :
    MNHyperideal.naryProd (fun _ : Fin n ↦ Q) = ⊥ := by
  simpa using naryProd_ite_principal_eq_bot_of_isStronglyWeaklySPrimaryElem
    hsElem hx0 hxQ hxRad Finset.univ

end ReplacementVanishing

/-! ### Section 3: Primarity Reduction, Radical Nilpotence, and Nakayama's Lemma -/

section PrimarityAndNakayama

variable {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]
variable {Q : MNHyperideal A} {S : Set A}

/-- A strongly weakly `n`-ary `S`-primary hyperideal `Q` with
`MNHyperideal.naryProd (fun _ ↦ Q) ≠ ⊥` is `n`-ary `S`-primary. -/
theorem IsStronglyWeaklyNArySPrimary.isNArySPrimary_of_naryProd_ne_bot
    (hQ : IsStronglyWeaklyNArySPrimary Q S)
    (hne : MNHyperideal.naryProd (fun _ : Fin n ↦ Q) ≠ ⊥) :
    Q.IsNArySPrimary S := by
  obtain ⟨hdisj, s, hs, hsElem⟩ := isStronglyWeaklyNArySPrimary_iff.mp hQ
  rw [isNArySPrimary_def]
  refine ⟨hdisj, s, hs, fun x hxQ ↦ ?_⟩
  by_cases hx0 : hmul x = 0
  · by_contra hnot; push Not at hnot
    exact hne (naryProd_const_eq_bot_of_isStronglyWeaklySPrimaryElem hsElem hx0
      (fun i ↦ (hnot i).1) (fun i ↦ (hnot i).2))
  · let Qs : Fin n → MNHyperideal A := fun j ↦ MNHyperideal.principal (x j)
    have hQs_ne : MNHyperideal.naryProd Qs ≠ ⊥ :=
      naryProd_ne_bot_iff.mpr ⟨x, fun j ↦ mem_principal_self (x j), hx0⟩
    have hQs_le : MNHyperideal.naryProd Qs ≤ Q := by
      rw [naryProd_le_iff]; intro v hv
      choose r hr using fun j ↦ mem_principal_iff.mp (hv j)
      have hveq : v = fun j ↦ mulTwo (r j) (x j) := funext hr
      rw [hveq, hmul_mulTwo]; exact Q.mulTwo_mem (hmul r) hxQ
    obtain ⟨i, hi | hi⟩ := (isStronglyWeaklySPrimaryElem_iff.mp hsElem) Qs hQs_ne hQs_le
    · exact ⟨i, Or.inl (hi (x i) (mem_principal_self (x i)))⟩
    · rw [naryProd_update_principal_le_iff] at hi
      exact ⟨i, Or.inr (hi x fun j ↦ mem_principal_self (x j))⟩

/-- A strongly weakly `n`-ary primary hyperideal `Q` with
`MNHyperideal.naryProd (fun _ ↦ Q) ≠ ⊥` is `n`-ary primary. -/
theorem IsStronglyWeaklyNAryPrimary.isNAryPrimary_of_naryProd_ne_bot
    (hQ : IsStronglyWeaklyNAryPrimary Q)
    (hne : MNHyperideal.naryProd (fun _ : Fin n ↦ Q) ≠ ⊥) : Q.IsNAryPrimary :=
  isNAryPrimary_iff_isNArySPrimary_singleton.mpr
    ((isStronglyWeaklyNAryPrimary_iff_isStronglyWeaklyNArySPrimary_singleton.mp
      hQ).isNArySPrimary_of_naryProd_ne_bot hne)

/-- If a strongly weakly `n`-ary `S`-primary hyperideal `Q` is not `n`-ary `S`-primary, then
`MNHyperideal.naryProd (fun _ ↦ Q) = ⊥`. -/
theorem IsStronglyWeaklyNArySPrimary.naryProd_eq_bot_of_not_isNArySPrimary
    (hQ : IsStronglyWeaklyNArySPrimary Q S) (hnprim : ¬ Q.IsNArySPrimary S) :
    MNHyperideal.naryProd (fun _ : Fin n ↦ Q) = ⊥ := by
  by_contra hne; exact hnprim (hQ.isNArySPrimary_of_naryProd_ne_bot hne)

/-- If a strongly weakly `n`-ary `S`-primary hyperideal `Q` is not `n`-ary `S`-primary, then its
radical equals `(⊥ : MNHyperideal A).rad`. -/
theorem IsStronglyWeaklyNArySPrimary.rad_eq_rad_bot_of_not_isNArySPrimary
    (hQ : IsStronglyWeaklyNArySPrimary Q S) (hnprim : ¬ Q.IsNArySPrimary S) :
    Q.rad = (⊥ : MNHyperideal A).rad := by
  have hn : 2 ≤ n := two_le_mul A
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hrad := congrArg MNHyperideal.rad (hQ.naryProd_eq_bot_of_not_isNArySPrimary hnprim)
  rwa [rad_naryProd, iInf_const] at hrad

/-- If a strongly weakly `n`-ary primary hyperideal `Q` is not `n`-ary primary, then its radical
equals `(⊥ : MNHyperideal A).rad`. -/
theorem IsStronglyWeaklyNAryPrimary.rad_eq_rad_bot_of_not_isNAryPrimary
    (hQ : IsStronglyWeaklyNAryPrimary Q) (hnprim : ¬ Q.IsNAryPrimary) :
    Q.rad = (⊥ : MNHyperideal A).rad :=
  (isStronglyWeaklyNAryPrimary_iff_isStronglyWeaklyNArySPrimary_singleton.mp
    hQ).rad_eq_rad_bot_of_not_isNArySPrimary
    (fun h ↦ hnprim (isNAryPrimary_iff_isNArySPrimary_singleton.mpr h))

/-- Nakayama's Lemma for strongly weakly `n`-ary `S`-primary hyperideals: if `Q` is strongly
weakly `n`-ary `S`-primary and not `n`-ary `S`-primary, and an `(m, n)`-hypermodule `M` satisfies
`(Set.univ : Set M) = MNModule.smulTwoSet (Q : Set A) Set.univ`, then every element of `M` is
`0`. -/
theorem eq_zero_of_univ_eq_smulTwoSet_of_isStronglyWeaklyNArySPrimary
    {M : Type*} [MNModule A M m n]
    (hQ : IsStronglyWeaklyNArySPrimary Q S) (hnprim : ¬ Q.IsNArySPrimary S)
    (hM : (Set.univ : Set M) = MNModule.smulTwoSet (Q : Set A) Set.univ) (x : M) : x = 0 := by
  have hbot := hQ.naryProd_eq_bot_of_not_isNArySPrimary hnprim
  have hsub : NAry.opSet hmul (fun _ ↦ (Q : Set A)) ⊆ ({0} : Set A) := by
    rintro y ⟨v, hv, rfl⟩
    exact mem_bot.mp (hbot ▸ hmul_mem_naryProd hv)
  exact MNModule.eq_zero_of_univ_eq_smulTwoSet (Q : Set A) hM hsub x

/-- Subsingleton form of Nakayama's Lemma for strongly weakly `n`-ary `S`-primary hyperideals. -/
theorem subsingleton_of_univ_eq_smulTwoSet_of_isStronglyWeaklyNArySPrimary
    {M : Type*} [MNModule A M m n]
    (hQ : IsStronglyWeaklyNArySPrimary Q S) (hnprim : ¬ Q.IsNArySPrimary S)
    (hM : (Set.univ : Set M) = MNModule.smulTwoSet (Q : Set A) Set.univ) : Subsingleton M :=
  ⟨fun x y ↦
    (eq_zero_of_univ_eq_smulTwoSet_of_isStronglyWeaklyNArySPrimary hQ hnprim hM x).trans
      (eq_zero_of_univ_eq_smulTwoSet_of_isStronglyWeaklyNArySPrimary hQ hnprim hM y).symm⟩

/-- Nakayama's Lemma for strongly weakly `n`-ary primary hyperideals (`S = {1}`). -/
theorem eq_zero_of_univ_eq_smulTwoSet_of_isStronglyWeaklyNAryPrimary
    {M : Type*} [MNModule A M m n]
    (hQ : IsStronglyWeaklyNAryPrimary Q) (hnprim : ¬ Q.IsNAryPrimary)
    (hM : (Set.univ : Set M) = MNModule.smulTwoSet (Q : Set A) Set.univ) (x : M) : x = 0 :=
  eq_zero_of_univ_eq_smulTwoSet_of_isStronglyWeaklyNArySPrimary
    (isStronglyWeaklyNAryPrimary_iff_isStronglyWeaklyNArySPrimary_singleton.mp hQ)
    (fun h ↦ hnprim (isNAryPrimary_iff_isNArySPrimary_singleton.mpr h)) hM x

end PrimarityAndNakayama

/-! ### Section 4: Concrete Non-Degenerate `Q ≠ ⊥` Witnesses -/

section ConcreteWitnesses

private lemma poly_pow_eq_zero {p : Polynomial ℚ} {u : ℕ} (h : p ^ u = 0) : p = 0 := by
  induction u with
  | zero => simp at h
  | succ u ih =>
      rw [pow_succ] at h
      rcases mul_eq_zero.mp h with hu | hp
      · exact ih hu
      · exact hp

private lemma exists_c_ne_zero_of_prod_d_ne_zero {R : Type*} [CommRing R]
    (fc : R →+* ℚ) (fd : R → ℚ) (hfd1 : fd 1 = 0)
    (hfd_mul : ∀ a b : R, fd (a * b) = fc a * fd b + fc b * fd a)
    {ι : Type*} (s : Finset ι) (f : ι → R) (hd : fd (∏ i ∈ s, f i) ≠ 0) :
    ∃ i ∈ s, fd (f i) ≠ 0 ∧ ∀ j ∈ s, j ≠ i → fc (f j) ≠ 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp [hfd1] at hd
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, hfd_mul] at hd
      by_cases h1 : fc (f a) * fd (∏ i ∈ s, f i) ≠ 0
      · obtain ⟨hc_ne, hd_ne⟩ := mul_ne_zero_iff.mp h1
        obtain ⟨i, his, hid, hjc⟩ := ih hd_ne
        refine ⟨i, Finset.mem_insert_of_mem his, hid, fun j hj hji ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · exact hc_ne
        · exact hjc j hjs hji
      · push Not at h1
        rw [h1, zero_add] at hd
        obtain ⟨hprod_c, had⟩ := mul_ne_zero_iff.mp hd
        rw [map_prod] at hprod_c
        refine ⟨a, Finset.mem_insert_self a s, had, fun j hj hja ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · exact absurd rfl hja
        · exact Finset.prod_ne_zero_iff.mp hprod_c j hjs

private lemma mulTwo_mk_discrete {R : Type*} {m n : ℕ} [CommRing R] [IsAddTorsionFree R]
    [Fact (2 ≤ m)] [Fact (2 ≤ n)] (a b : R) :
    mulTwo (⟨a⟩ : DiscreteMN R m n) ⟨b⟩ = ⟨a * b⟩ := by
  have hn : 2 ≤ n := Fact.out
  rw [mulTwo_def, DiscreteMN.hmul_apply]; ext
  let f : Fin n → R := fun i ↦ (NAry.twoSlot n (⟨a⟩ : DiscreteMN R m n) ⟨b⟩ 1 i).val
  change (∏ i : Fin n, f i) = a * b
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase (Finset.univ.erase i₀) f
      (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩)]
  have hf0 : f i₀ = a := rfl
  have hf1 : f i₁ = b := by simp [f, i₁, NAry.twoSlot_apply]
  have htail : (∏ j ∈ (Finset.univ.erase i₀).erase i₁, f j) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hj1 : j ≠ i₁ := (Finset.mem_erase.mp hj).1
    have hj0 : j ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hj0' : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
    have hj1' : j.val ≠ 1 := fun h ↦ hj1 (Fin.ext h)
    simp [f, NAry.twoSlot_apply, hj0', hj1']
  rw [hf0, hf1, htail, mul_one]

private lemma mpow_mk_discrete {R : Type*} {m n : ℕ} [CommRing R] [IsAddTorsionFree R]
    [Fact (2 ≤ m)] [Fact (2 ≤ n)] (a : R) (u : ℕ) :
    mpow (⟨a⟩ : DiscreteMN R m n) u = ⟨a ^ u⟩ := by
  induction u with
  | zero => ext; simp
  | succ u ih => rw [mpow_succ, ih, mulTwo_mk_discrete, pow_succ]

/-- Elements of `ℚ[Y, Z, W] / (Y Z, Y W, Z W, W^2)` in normal form
`c + Y * px(Y) + Z * py(Z) + d * W`. -/
@[ext] structure WitnessRing where
  /-- Constant coefficient in `ℚ`. -/
  c : ℚ
  /-- Polynomial factor of `Y` (representing `Y * px(Y)`). -/
  px : Polynomial ℚ
  /-- Polynomial factor of `Z` (representing `Z * py(Z)`). -/
  py : Polynomial ℚ
  /-- Coefficient of the nilpotent generator `W` (`W^2 = 0`). -/
  d : ℚ

namespace WitnessRing

/-- Commutative ring structure on `WitnessRing`. -/
noncomputable instance instCommRing : CommRing WitnessRing where
  zero := ⟨0, 0, 0, 0⟩
  one := ⟨1, 0, 0, 0⟩
  add a b := ⟨a.c + b.c, a.px + b.px, a.py + b.py, a.d + b.d⟩
  neg a := ⟨-a.c, -a.px, -a.py, -a.d⟩
  mul a b :=
    ⟨a.c * b.c,
     Polynomial.C a.c * b.px + Polynomial.C b.c * a.px + Polynomial.X * a.px * b.px,
     Polynomial.C a.c * b.py + Polynomial.C b.c * a.py + Polynomial.X * a.py * b.py,
     a.c * b.d + b.c * a.d⟩
  add_assoc a b e := WitnessRing.ext (add_assoc _ _ _) (add_assoc _ _ _)
    (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := WitnessRing.ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero a := WitnessRing.ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  nsmul k a := ⟨k • a.c, k • a.px, k • a.py, k • a.d⟩
  nsmul_zero a := WitnessRing.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ k a := WitnessRing.ext (succ_nsmul _ _) (succ_nsmul _ _)
    (succ_nsmul _ _) (succ_nsmul _ _)
  neg_add_cancel a := WitnessRing.ext (neg_add_cancel _) (neg_add_cancel _)
    (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := WitnessRing.ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
  zsmul k a := ⟨k • a.c, k • a.px, k • a.py, k • a.d⟩
  zsmul_zero' a := WitnessRing.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' k a := WitnessRing.ext (SubNegMonoid.zsmul_succ' k a.c)
    (SubNegMonoid.zsmul_succ' k a.px) (SubNegMonoid.zsmul_succ' k a.py)
    (SubNegMonoid.zsmul_succ' k a.d)
  zsmul_neg' k a := WitnessRing.ext (SubNegMonoid.zsmul_neg' k a.c)
    (SubNegMonoid.zsmul_neg' k a.px) (SubNegMonoid.zsmul_neg' k a.py)
    (SubNegMonoid.zsmul_neg' k a.d)
  mul_assoc a b e := by
    apply WitnessRing.ext
    · change (a.c * b.c) * e.c = a.c * (b.c * e.c); ring
    · change Polynomial.C (a.c * b.c) * e.px + Polynomial.C e.c *
          (Polynomial.C a.c * b.px + Polynomial.C b.c * a.px + Polynomial.X * a.px * b.px) +
          Polynomial.X *
            (Polynomial.C a.c * b.px + Polynomial.C b.c * a.px + Polynomial.X * a.px * b.px) *
            e.px =
        Polynomial.C a.c *
            (Polynomial.C b.c * e.px + Polynomial.C e.c * b.px + Polynomial.X * b.px * e.px) +
          Polynomial.C (b.c * e.c) * a.px +
          Polynomial.X * a.px *
            (Polynomial.C b.c * e.px + Polynomial.C e.c * b.px + Polynomial.X * b.px * e.px)
      simp only [map_mul]; ring
    · change Polynomial.C (a.c * b.c) * e.py + Polynomial.C e.c *
          (Polynomial.C a.c * b.py + Polynomial.C b.c * a.py + Polynomial.X * a.py * b.py) +
          Polynomial.X *
            (Polynomial.C a.c * b.py + Polynomial.C b.c * a.py + Polynomial.X * a.py * b.py) *
            e.py =
        Polynomial.C a.c *
            (Polynomial.C b.c * e.py + Polynomial.C e.c * b.py + Polynomial.X * b.py * e.py) +
          Polynomial.C (b.c * e.c) * a.py +
          Polynomial.X * a.py *
            (Polynomial.C b.c * e.py + Polynomial.C e.c * b.py + Polynomial.X * b.py * e.py)
      simp only [map_mul]; ring
    · change (a.c * b.c) * e.d + e.c * (a.c * b.d + b.c * a.d) =
        a.c * (b.c * e.d + e.c * b.d) + (b.c * e.c) * a.d
      ring
  one_mul a := by
    apply WitnessRing.ext
    · exact one_mul a.c
    · change Polynomial.C (1 : ℚ) * a.px + Polynomial.C a.c * 0 + Polynomial.X * 0 * a.px = a.px
      simp
    · change Polynomial.C (1 : ℚ) * a.py + Polynomial.C a.c * 0 + Polynomial.X * 0 * a.py = a.py
      simp
    · change 1 * a.d + a.c * 0 = a.d; simp
  mul_one a := by
    apply WitnessRing.ext
    · exact mul_one a.c
    · change Polynomial.C a.c * 0 + Polynomial.C (1 : ℚ) * a.px + Polynomial.X * a.px * 0 = a.px
      simp
    · change Polynomial.C a.c * 0 + Polynomial.C (1 : ℚ) * a.py + Polynomial.X * a.py * 0 = a.py
      simp
    · change a.c * 0 + 1 * a.d = a.d; simp
  zero_mul a := by
    apply WitnessRing.ext
    · exact zero_mul a.c
    · change Polynomial.C (0 : ℚ) * a.px + Polynomial.C a.c * 0 + Polynomial.X * 0 * a.px = 0
      simp
    · change Polynomial.C (0 : ℚ) * a.py + Polynomial.C a.c * 0 + Polynomial.X * 0 * a.py = 0
      simp
    · change 0 * a.d + a.c * 0 = 0; simp
  mul_zero a := by
    apply WitnessRing.ext
    · exact mul_zero a.c
    · change Polynomial.C a.c * 0 + Polynomial.C (0 : ℚ) * a.px + Polynomial.X * a.px * 0 = 0
      simp
    · change Polynomial.C a.c * 0 + Polynomial.C (0 : ℚ) * a.py + Polynomial.X * a.py * 0 = 0
      simp
    · change a.c * 0 + 0 * a.d = 0; simp
  left_distrib a b e := by
    apply WitnessRing.ext
    · change a.c * (b.c + e.c) = a.c * b.c + a.c * e.c; ring
    · change Polynomial.C a.c * (b.px + e.px) + Polynomial.C (b.c + e.c) * a.px +
          Polynomial.X * a.px * (b.px + e.px) =
        (Polynomial.C a.c * b.px + Polynomial.C b.c * a.px + Polynomial.X * a.px * b.px) +
          (Polynomial.C a.c * e.px + Polynomial.C e.c * a.px + Polynomial.X * a.px * e.px)
      simp only [map_add]; ring
    · change Polynomial.C a.c * (b.py + e.py) + Polynomial.C (b.c + e.c) * a.py +
          Polynomial.X * a.py * (b.py + e.py) =
        (Polynomial.C a.c * b.py + Polynomial.C b.c * a.py + Polynomial.X * a.py * b.py) +
          (Polynomial.C a.c * e.py + Polynomial.C e.c * a.py + Polynomial.X * a.py * e.py)
      simp only [map_add]; ring
    · change a.c * (b.d + e.d) + (b.c + e.c) * a.d =
        (a.c * b.d + b.c * a.d) + (a.c * e.d + e.c * a.d)
      ring
  right_distrib a b e := by
    apply WitnessRing.ext
    · change (a.c + b.c) * e.c = a.c * e.c + b.c * e.c; ring
    · change Polynomial.C (a.c + b.c) * e.px + Polynomial.C e.c * (a.px + b.px) +
          Polynomial.X * (a.px + b.px) * e.px =
        (Polynomial.C a.c * e.px + Polynomial.C e.c * a.px + Polynomial.X * a.px * e.px) +
          (Polynomial.C b.c * e.px + Polynomial.C e.c * b.px + Polynomial.X * b.px * e.px)
      simp only [map_add]; ring
    · change Polynomial.C (a.c + b.c) * e.py + Polynomial.C e.c * (a.py + b.py) +
          Polynomial.X * (a.py + b.py) * e.py =
        (Polynomial.C a.c * e.py + Polynomial.C e.c * a.py + Polynomial.X * a.py * e.py) +
          (Polynomial.C b.c * e.py + Polynomial.C e.c * b.py + Polynomial.X * b.py * e.py)
      simp only [map_add]; ring
    · change (a.c + b.c) * e.d + e.c * (a.d + b.d) =
        (a.c * e.d + e.c * a.d) + (b.c * e.d + e.c * b.d)
      ring
  mul_comm a b := by
    apply WitnessRing.ext
    · exact mul_comm _ _
    · change Polynomial.C a.c * b.px + Polynomial.C b.c * a.px + Polynomial.X * a.px * b.px =
        Polynomial.C b.c * a.px + Polynomial.C a.c * b.px + Polynomial.X * b.px * a.px
      ring
    · change Polynomial.C a.c * b.py + Polynomial.C b.c * a.py + Polynomial.X * a.py * b.py =
        Polynomial.C b.c * a.py + Polynomial.C a.c * b.py + Polynomial.X * b.py * a.py
      ring
    · change a.c * b.d + b.c * a.d = b.c * a.d + a.c * b.d; ring

@[simp] theorem zero_c : (0 : WitnessRing).c = 0 := rfl
@[simp] theorem zero_px : (0 : WitnessRing).px = 0 := rfl
@[simp] theorem zero_py : (0 : WitnessRing).py = 0 := rfl
@[simp] theorem zero_d : (0 : WitnessRing).d = 0 := rfl
@[simp] theorem one_c : (1 : WitnessRing).c = 1 := rfl
@[simp] theorem one_px : (1 : WitnessRing).px = 0 := rfl
@[simp] theorem one_py : (1 : WitnessRing).py = 0 := rfl
@[simp] theorem one_d : (1 : WitnessRing).d = 0 := rfl
@[simp] theorem add_c (a b : WitnessRing) : (a + b).c = a.c + b.c := rfl
@[simp] theorem add_px (a b : WitnessRing) : (a + b).px = a.px + b.px := rfl
@[simp] theorem add_py (a b : WitnessRing) : (a + b).py = a.py + b.py := rfl
@[simp] theorem add_d (a b : WitnessRing) : (a + b).d = a.d + b.d := rfl
@[simp] theorem mul_c (a b : WitnessRing) : (a * b).c = a.c * b.c := rfl
@[simp] theorem mul_px (a b : WitnessRing) :
    (a * b).px = Polynomial.C a.c * b.px + Polynomial.C b.c * a.px + Polynomial.X * a.px * b.px :=
  rfl
@[simp] theorem mul_py (a b : WitnessRing) :
    (a * b).py = Polynomial.C a.c * b.py + Polynomial.C b.c * a.py + Polynomial.X * a.py * b.py :=
  rfl
@[simp] theorem mul_d (a b : WitnessRing) : (a * b).d = a.c * b.d + b.c * a.d := rfl

/-- `WitnessRing` is additive torsion-free (`IsAddTorsionFree`). -/
instance instIsAddTorsionFree : IsAddTorsionFree WitnessRing where
  eq_of_nsmul_eq_nsmul_of_addCommute k hn a b _ h := by
    have hns : ∀ (t : ℕ) (x : WitnessRing),
        t • x = ⟨t • x.c, t • x.px, t • x.py, t • x.d⟩ := fun t x ↦ rfl
    rw [hns k a, hns k b] at h
    exact WitnessRing.ext
      (eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) (congrArg c h))
      (eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) (congrArg px h))
      (eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) (congrArg py h))
      (eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) (congrArg d h))

/-- Constant-coefficient ring homomorphism `WitnessRing →+* ℚ`. -/
@[expose] def projC : WitnessRing →+* ℚ where
  toFun a := a.c
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem projC_apply (a : WitnessRing) : projC a = a.c := rfl

/-- Ring homomorphism `WitnessRing →+* Polynomial ℚ` projecting onto `c + X * px`. -/
@[expose] noncomputable def projY : WitnessRing →+* Polynomial ℚ where
  toFun a := Polynomial.C a.c + Polynomial.X * a.px
  map_one' := by simp
  map_mul' a b := by simp only [mul_c, mul_px, map_mul]; ring
  map_zero' := by simp
  map_add' a b := by simp only [add_c, add_px, map_add]; ring

@[simp] theorem projY_apply (a : WitnessRing) :
    projY a = Polynomial.C a.c + Polynomial.X * a.px := rfl

/-- Ring homomorphism `WitnessRing →+* Polynomial ℚ` projecting onto `c + X * py`. -/
@[expose] noncomputable def projZ : WitnessRing →+* Polynomial ℚ where
  toFun a := Polynomial.C a.c + Polynomial.X * a.py
  map_one' := by simp
  map_mul' a b := by simp only [mul_c, mul_py, map_mul]; ring
  map_zero' := by simp
  map_add' a b := by simp only [add_c, add_py, map_add]; ring

@[simp] theorem projZ_apply (a : WitnessRing) :
    projZ a = Polynomial.C a.c + Polynomial.X * a.py := rfl

theorem projY_eq_zero_iff (a : WitnessRing) : projY a = 0 ↔ a.c = 0 ∧ a.px = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hc, hpx⟩ ↦ by simp [hc, hpx]⟩
  have hev : (Polynomial.C a.c + Polynomial.X * a.px).eval 0 = 0 := by
    rw [← projY_apply, h, Polynomial.eval_zero]
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
    zero_mul, add_zero] at hev
  exact ⟨hev, (mul_eq_zero.mp (by simpa [hev] using h)).resolve_left Polynomial.X_ne_zero⟩

theorem projZ_eq_zero_iff (a : WitnessRing) : projZ a = 0 ↔ a.c = 0 ∧ a.py = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hc, hpy⟩ ↦ by simp [hc, hpy]⟩
  have hev : (Polynomial.C a.c + Polynomial.X * a.py).eval 0 = 0 := by
    rw [← projZ_apply, h, Polynomial.eval_zero]
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
    zero_mul, add_zero] at hev
  exact ⟨hev, (mul_eq_zero.mp (by simpa [hev] using h)).resolve_left Polynomial.X_ne_zero⟩

/-- The generator `Y = ⟨0, 1, 0, 0⟩` in `WitnessRing`. -/
@[expose] noncomputable def genY : WitnessRing := ⟨0, 1, 0, 0⟩
/-- The generator `Z = ⟨0, 0, 1, 0⟩` in `WitnessRing`. -/
@[expose] noncomputable def genZ : WitnessRing := ⟨0, 0, 1, 0⟩
/-- The nilpotent generator `W = ⟨0, 0, 0, 1⟩` in `WitnessRing`. -/
@[expose] noncomputable def genW : WitnessRing := ⟨0, 0, 0, 1⟩

@[simp] theorem genY_c : genY.c = 0 := rfl
@[simp] theorem genY_px : genY.px = 1 := rfl
@[simp] theorem genY_py : genY.py = 0 := rfl
@[simp] theorem genY_d : genY.d = 0 := rfl
@[simp] theorem genZ_c : genZ.c = 0 := rfl
@[simp] theorem genZ_px : genZ.px = 0 := rfl
@[simp] theorem genZ_py : genZ.py = 1 := rfl
@[simp] theorem genZ_d : genZ.d = 0 := rfl
@[simp] theorem genW_c : genW.c = 0 := rfl
@[simp] theorem genW_px : genW.px = 0 := rfl
@[simp] theorem genW_py : genW.py = 0 := rfl
@[simp] theorem genW_d : genW.d = 1 := rfl

theorem genY_mul_genZ : genY * genZ = 0 := by apply WitnessRing.ext <;> simp

end WitnessRing

/-- The nonzero principal hyperideal generated by `W = ⟨0, 0, 0, 1⟩` in
`DiscreteMN WitnessRing m n`. -/
@[expose] noncomputable def witnessIdeal (m n : ℕ) [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    MNHyperideal (DiscreteMN WitnessRing m n) :=
  MNHyperideal.principal ⟨WitnessRing.genW⟩

/-- Definitional unfolding of `witnessIdeal`. -/
lemma witnessIdeal_def (m n : ℕ) [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    witnessIdeal m n = MNHyperideal.principal (⟨WitnessRing.genW⟩ : DiscreteMN WitnessRing m n) :=
  rfl

/-- Membership characterization for `witnessIdeal m n`. -/
@[simp, grind =] theorem mem_witnessIdeal_iff (m n : ℕ) [Fact (2 ≤ m)] [Fact (2 ≤ n)]
    (x : DiscreteMN WitnessRing m n) :
    x ∈ witnessIdeal m n ↔ x.val.c = 0 ∧ x.val.px = 0 ∧ x.val.py = 0 := by
  rw [witnessIdeal_def, mem_principal_iff]
  refine ⟨fun ⟨⟨r⟩, hr⟩ ↦ ?_, fun ⟨hc, hpx, hpy⟩ ↦ ?_⟩
  · rw [mulTwo_mk_discrete, DiscreteMN.ext_iff] at hr; simp [hr]
  · refine ⟨⟨⟨x.val.d, 0, 0, 0⟩⟩, ?_⟩
    rw [mulTwo_mk_discrete, DiscreteMN.ext_iff]
    apply WitnessRing.ext <;> simp [hc, hpx, hpy]

/-- The radical of `witnessIdeal m n` equals `witnessIdeal m n`. -/
@[simp] theorem witnessIdeal_rad_eq (m n : ℕ) [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    (witnessIdeal m n).rad = witnessIdeal m n := by
  refine le_antisymm (fun x hx ↦ ?_) (le_rad _)
  obtain ⟨u, _, hux⟩ := mem_rad_iff.mp hx
  rw [mpow_mk_discrete, mem_witnessIdeal_iff] at hux
  have hy : (WitnessRing.projY x.val) ^ u = 0 := by
    rw [← map_pow, WitnessRing.projY_eq_zero_iff]; exact ⟨hux.1, hux.2.1⟩
  have hz : (WitnessRing.projZ x.val) ^ u = 0 := by
    rw [← map_pow, WitnessRing.projZ_eq_zero_iff]; exact ⟨hux.1, hux.2.2⟩
  have hy0 := (WitnessRing.projY_eq_zero_iff x.val).mp (poly_pow_eq_zero hy)
  have hz0 := (WitnessRing.projZ_eq_zero_iff x.val).mp (poly_pow_eq_zero hz)
  exact (mem_witnessIdeal_iff m n x).mpr ⟨hy0.1, hy0.2, hz0.2⟩

/-- `witnessIdeal m n` is nonzero (`≠ ⊥`). -/
theorem witnessIdeal_ne_bot (m n : ℕ) [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    witnessIdeal m n ≠ ⊥ := by
  intro hbot
  have hmem : (⟨WitnessRing.genW⟩ : DiscreteMN WitnessRing m n) ∈ (⊥ : MNHyperideal _) :=
    hbot ▸ (mem_witnessIdeal_iff m n ⟨WitnessRing.genW⟩).mpr ⟨rfl, rfl, rfl⟩
  rw [mem_bot, DiscreteMN.ext_iff, DiscreteMN.val_zero] at hmem
  have hd : WitnessRing.genW.d = (0 : WitnessRing).d := congrArg WitnessRing.d hmem
  simp at hd

/-- `witnessIdeal m n` is strongly weakly `n`-ary `{1}`-primary for all `2 ≤ m, 2 ≤ n`. -/
theorem witnessIdeal_isStronglyWeaklyNArySPrimary (m n : ℕ) [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    IsStronglyWeaklyNArySPrimary (witnessIdeal m n) {1} := by
  have hdisj : Disjoint (witnessIdeal m n : Set (DiscreteMN WitnessRing m n)) {1} := by
    rw [Set.disjoint_left]; intro x hx hx1
    rw [Set.mem_singleton_iff] at hx1; rw [hx1, SetLike.mem_coe, mem_witnessIdeal_iff] at hx
    simp at hx
  rw [isStronglyWeaklyNArySPrimary_iff]
  refine ⟨hdisj, 1, Set.mem_singleton 1, isStronglyWeaklySPrimaryElem_iff.mpr fun Qs hne hle ↦ ?_⟩
  obtain ⟨w, hw, hwm0⟩ := naryProd_ne_bot_iff.mp hne
  have hwmQ := (mem_witnessIdeal_iff m n (hmul w)).mp (hle (hmul_mem_naryProd hw))
  rw [DiscreteMN.hmul_apply] at hwmQ
  have hwd0 : (∏ i : Fin n, (w i).val).d ≠ 0 := fun hd ↦ hwm0 <| DiscreteMN.ext <| by
    rw [DiscreteMN.hmul_apply, DiscreteMN.val_zero]
    exact WitnessRing.ext hwmQ.1 hwmQ.2.1 hwmQ.2.2 hd
  obtain ⟨i₀, _, _, hjc⟩ := exists_c_ne_zero_of_prod_d_ne_zero WitnessRing.projC WitnessRing.d rfl
    WitnessRing.mul_d Finset.univ (fun i ↦ (w i).val) hwd0
  refine ⟨i₀, Or.inl fun z hz ↦ ?_⟩
  rw [one_mulTwo, mem_witnessIdeal_iff]
  have hupd_mem : hmul (Function.update w i₀ z) ∈ witnessIdeal m n :=
    hle (hmul_mem_naryProd fun j ↦ by rcases eq_or_ne j i₀ with rfl | hj <;> simp [*])
  rw [DiscreteMN.hmul_apply, mem_witnessIdeal_iff] at hupd_mem
  have hpy : (∏ j : Fin n, WitnessRing.projY (Function.update w i₀ z j).val) = 0 := by
    rw [← map_prod, WitnessRing.projY_eq_zero_iff]; exact ⟨hupd_mem.1, hupd_mem.2.1⟩
  have hpz : (∏ j : Fin n, WitnessRing.projZ (Function.update w i₀ z j).val) = 0 := by
    rw [← map_prod, WitnessRing.projZ_eq_zero_iff]; exact ⟨hupd_mem.1, hupd_mem.2.2⟩
  obtain ⟨j₁, _, hj₁⟩ := Finset.prod_eq_zero_iff.mp hpy
  have hj₁_eq : j₁ = i₀ := by
    by_contra hne1
    exact hjc j₁ (Finset.mem_univ j₁) hne1
      ((WitnessRing.projY_eq_zero_iff (w j₁).val).mp (by simpa [hne1] using hj₁)).1
  obtain ⟨j₂, _, hj₂⟩ := Finset.prod_eq_zero_iff.mp hpz
  have hj₂_eq : j₂ = i₀ := by
    by_contra hne2
    exact hjc j₂ (Finset.mem_univ j₂) hne2
      ((WitnessRing.projZ_eq_zero_iff (w j₂).val).mp (by simpa [hne2] using hj₂)).1
  have hzy := (WitnessRing.projY_eq_zero_iff z.val).mp (by simpa [hj₁_eq] using hj₁)
  have hzz := (WitnessRing.projZ_eq_zero_iff z.val).mp (by simpa [hj₂_eq] using hj₂)
  exact ⟨hzy.1, hzy.2, hzz.2⟩

/-- `witnessIdeal m n` is not strictly `n`-ary `{1}`-primary for all `2 ≤ m, 2 ≤ n`. -/
theorem witnessIdeal_not_isStrictNArySPrimary (m n : ℕ) [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    ¬ MNHyperideal.IsStrictNArySPrimary (witnessIdeal m n) {1} := by
  rw [isStrictNArySPrimary_iff_mulTwo]
  rintro ⟨_, s, hs, h2⟩
  rw [Set.mem_singleton_iff] at hs; subst hs
  have hmul : mulTwo (⟨WitnessRing.genY⟩ : DiscreteMN WitnessRing m n) ⟨WitnessRing.genZ⟩ ∈
      witnessIdeal m n := by
    rw [mulTwo_mk_discrete, WitnessRing.genY_mul_genZ]; exact (witnessIdeal m n).zero_mem
  rcases h2 ⟨WitnessRing.genY⟩ ⟨WitnessRing.genZ⟩ hmul with hY | hZ
  · rw [one_mulTwo, mem_witnessIdeal_iff] at hY; exact one_ne_zero hY.2.1
  · rw [one_mulTwo, witnessIdeal_rad_eq, mem_witnessIdeal_iff] at hZ; exact one_ne_zero hZ.2.2

/-- When `n = 2`, `witnessIdeal m 2` is not `2`-ary `{1}`-primary. -/
theorem witnessIdeal_not_isNArySPrimary_of_eq_two (m n : ℕ) [Fact (2 ≤ m)] [Fact (2 ≤ n)]
    (hn : n = 2) : ¬ MNHyperideal.IsNArySPrimary (witnessIdeal m n) {1} := by
  subst hn; rw [isNArySPrimary_def]
  rintro ⟨_, s, hs, h⟩
  rw [Set.mem_singleton_iff] at hs; subst hs
  let v : Fin 2 → DiscreteMN WitnessRing m 2 :=
    NAry.twoSlot 2 ⟨WitnessRing.genY⟩ ⟨WitnessRing.genZ⟩ 1
  have hv_mem : hmul v ∈ witnessIdeal m 2 := by
    have hv_eq : hmul v =
        mulTwo (⟨WitnessRing.genY⟩ : DiscreteMN WitnessRing m 2) ⟨WitnessRing.genZ⟩ :=
      (mulTwo_def _ _).symm
    rw [hv_eq, mulTwo_mk_discrete, WitnessRing.genY_mul_genZ]; exact (witnessIdeal m 2).zero_mem
  obtain ⟨i, hi | hi⟩ := h v hv_mem
  · fin_cases i
    · rw [one_mulTwo] at hi; exact one_ne_zero ((mem_witnessIdeal_iff m 2 _).mp hi).2.1
    · rw [one_mulTwo] at hi; exact one_ne_zero ((mem_witnessIdeal_iff m 2 _).mp hi).2.2
  · rw [witnessIdeal_rad_eq] at hi
    fin_cases i
    · have hupd : Function.update v (0 : Fin 2) 1 =
          NAry.twoSlot 2 (1 : DiscreteMN WitnessRing m 2) ⟨WitnessRing.genZ⟩ 1 := by
        funext j; fin_cases j <;> simp [v, NAry.twoSlot_apply]
      change hmul (Function.update v (0 : Fin 2) 1) ∈ witnessIdeal m 2 at hi
      rw [hupd, ← mulTwo_def, one_mulTwo, mem_witnessIdeal_iff] at hi
      exact one_ne_zero hi.2.2
    · have hupd : Function.update v (1 : Fin 2) 1 =
          NAry.twoSlot 2 ⟨WitnessRing.genY⟩ (1 : DiscreteMN WitnessRing m 2) 1 := by
        funext j; fin_cases j <;> simp [v, NAry.twoSlot_apply]
      change hmul (Function.update v (1 : Fin 2) 1) ∈ witnessIdeal m 2 at hi
      rw [hupd, ← mulTwo_def, mulTwo_one, mem_witnessIdeal_iff] at hi
      exact one_ne_zero hi.2.1

/-- $n$-branch analogue `ℚ[Y_0, ..., Y_{n-1}, W] / ({Y_i Y_j | i ≠ j}, {Y_i W}, W^2)` of
`WitnessRing`, providing a nonzero strongly weakly `n`-ary `{1}`-primary, non-`n`-ary-`{1}`-primary
witness for every arity `n ≥ 2`. -/
@[ext] structure WitnessRingN (n : ℕ) where
  /-- Constant coefficient in `ℚ`. -/
  c : ℚ
  /-- Branch polynomials `p i` for `i : Fin n` (representing `Y_i * p_i(Y_i)`). -/
  p : Fin n → Polynomial ℚ
  /-- Coefficient of the nilpotent generator `W` (`W^2 = 0`). -/
  d : ℚ

namespace WitnessRingN

/-- Commutative ring structure on `WitnessRingN n`. -/
noncomputable instance instCommRing (n : ℕ) : CommRing (WitnessRingN n) where
  zero := ⟨0, 0, 0⟩
  one := ⟨1, 0, 0⟩
  add a b := ⟨a.c + b.c, a.p + b.p, a.d + b.d⟩
  neg a := ⟨-a.c, -a.p, -a.d⟩
  mul a b :=
    ⟨a.c * b.c,
     fun i ↦ Polynomial.C a.c * b.p i + Polynomial.C b.c * a.p i + Polynomial.X * a.p i * b.p i,
     a.c * b.d + b.c * a.d⟩
  add_assoc a b e := WitnessRingN.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := WitnessRingN.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero a := WitnessRingN.ext (add_zero _) (add_zero _) (add_zero _)
  nsmul k a := ⟨k • a.c, k • a.p, k • a.d⟩
  nsmul_zero a := WitnessRingN.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ k a := WitnessRingN.ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  neg_add_cancel a := WitnessRingN.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := WitnessRingN.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  zsmul k a := ⟨k • a.c, k • a.p, k • a.d⟩
  zsmul_zero' a := WitnessRingN.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' k a := WitnessRingN.ext (SubNegMonoid.zsmul_succ' k a.c)
    (SubNegMonoid.zsmul_succ' k a.p) (SubNegMonoid.zsmul_succ' k a.d)
  zsmul_neg' k a := WitnessRingN.ext (SubNegMonoid.zsmul_neg' k a.c)
    (SubNegMonoid.zsmul_neg' k a.p) (SubNegMonoid.zsmul_neg' k a.d)
  mul_assoc a b e := by
    apply WitnessRingN.ext
    · change (a.c * b.c) * e.c = a.c * (b.c * e.c); ring
    · funext i
      change Polynomial.C (a.c * b.c) * e.p i + Polynomial.C e.c *
            (Polynomial.C a.c * b.p i + Polynomial.C b.c * a.p i +
              Polynomial.X * a.p i * b.p i) +
            Polynomial.X *
              (Polynomial.C a.c * b.p i + Polynomial.C b.c * a.p i +
                Polynomial.X * a.p i * b.p i) *
              e.p i =
          Polynomial.C a.c *
              (Polynomial.C b.c * e.p i + Polynomial.C e.c * b.p i +
                Polynomial.X * b.p i * e.p i) +
            Polynomial.C (b.c * e.c) * a.p i +
            Polynomial.X * a.p i *
              (Polynomial.C b.c * e.p i + Polynomial.C e.c * b.p i + Polynomial.X * b.p i * e.p i)
      simp only [map_mul]; ring
    · change (a.c * b.c) * e.d + e.c * (a.c * b.d + b.c * a.d) =
        a.c * (b.c * e.d + e.c * b.d) + (b.c * e.c) * a.d
      ring
  one_mul a := by
    apply WitnessRingN.ext
    · exact one_mul a.c
    · funext i
      change Polynomial.C (1 : ℚ) * a.p i + Polynomial.C a.c * 0 +
          Polynomial.X * 0 * a.p i = a.p i
      simp
    · change 1 * a.d + a.c * 0 = a.d; simp
  mul_one a := by
    apply WitnessRingN.ext
    · exact mul_one a.c
    · funext i
      change Polynomial.C a.c * 0 + Polynomial.C (1 : ℚ) * a.p i +
          Polynomial.X * a.p i * 0 = a.p i
      simp
    · change a.c * 0 + 1 * a.d = a.d; simp
  zero_mul a := by
    apply WitnessRingN.ext
    · exact zero_mul a.c
    · funext i
      change Polynomial.C (0 : ℚ) * a.p i + Polynomial.C a.c * 0 +
          Polynomial.X * 0 * a.p i = 0
      simp
    · change 0 * a.d + a.c * 0 = 0; simp
  mul_zero a := by
    apply WitnessRingN.ext
    · exact mul_zero a.c
    · funext i
      change Polynomial.C a.c * 0 + Polynomial.C (0 : ℚ) * a.p i +
          Polynomial.X * a.p i * 0 = 0
      simp
    · change a.c * 0 + 0 * a.d = 0; simp
  left_distrib a b e := by
    apply WitnessRingN.ext
    · change a.c * (b.c + e.c) = a.c * b.c + a.c * e.c; ring
    · funext i
      change Polynomial.C a.c * (b.p i + e.p i) + Polynomial.C (b.c + e.c) * a.p i +
            Polynomial.X * a.p i * (b.p i + e.p i) =
          (Polynomial.C a.c * b.p i + Polynomial.C b.c * a.p i + Polynomial.X * a.p i * b.p i) +
            (Polynomial.C a.c * e.p i + Polynomial.C e.c * a.p i + Polynomial.X * a.p i * e.p i)
      simp only [map_add]; ring
    · change a.c * (b.d + e.d) + (b.c + e.c) * a.d =
        (a.c * b.d + b.c * a.d) + (a.c * e.d + e.c * a.d)
      ring
  right_distrib a b e := by
    apply WitnessRingN.ext
    · change (a.c + b.c) * e.c = a.c * e.c + b.c * e.c; ring
    · funext i
      change Polynomial.C (a.c + b.c) * e.p i + Polynomial.C e.c * (a.p i + b.p i) +
            Polynomial.X * (a.p i + b.p i) * e.p i =
          (Polynomial.C a.c * e.p i + Polynomial.C e.c * a.p i + Polynomial.X * a.p i * e.p i) +
            (Polynomial.C b.c * e.p i + Polynomial.C e.c * b.p i + Polynomial.X * b.p i * e.p i)
      simp only [map_add]; ring
    · change (a.c + b.c) * e.d + e.c * (a.d + b.d) =
        (a.c * e.d + e.c * a.d) + (b.c * e.d + e.c * b.d)
      ring
  mul_comm a b := by
    apply WitnessRingN.ext
    · exact mul_comm _ _
    · funext i
      change Polynomial.C a.c * b.p i + Polynomial.C b.c * a.p i + Polynomial.X * a.p i * b.p i =
          Polynomial.C b.c * a.p i + Polynomial.C a.c * b.p i + Polynomial.X * b.p i * a.p i
      ring
    · change a.c * b.d + b.c * a.d = b.c * a.d + a.c * b.d; ring

@[simp] theorem zero_c (n : ℕ) : (0 : WitnessRingN n).c = 0 := rfl
@[simp] theorem zero_p (n : ℕ) : (0 : WitnessRingN n).p = 0 := rfl
@[simp] theorem zero_d (n : ℕ) : (0 : WitnessRingN n).d = 0 := rfl
@[simp] theorem one_c (n : ℕ) : (1 : WitnessRingN n).c = 1 := rfl
@[simp] theorem one_p (n : ℕ) : (1 : WitnessRingN n).p = 0 := rfl
@[simp] theorem one_d (n : ℕ) : (1 : WitnessRingN n).d = 0 := rfl
@[simp] theorem add_c {n : ℕ} (a b : WitnessRingN n) : (a + b).c = a.c + b.c := rfl
@[simp] theorem add_p {n : ℕ} (a b : WitnessRingN n) : (a + b).p = a.p + b.p := rfl
@[simp] theorem add_d {n : ℕ} (a b : WitnessRingN n) : (a + b).d = a.d + b.d := rfl
@[simp] theorem mul_c {n : ℕ} (a b : WitnessRingN n) : (a * b).c = a.c * b.c := rfl
@[simp] theorem mul_p {n : ℕ} (a b : WitnessRingN n) (i : Fin n) :
    (a * b).p i =
      Polynomial.C a.c * b.p i + Polynomial.C b.c * a.p i + Polynomial.X * a.p i * b.p i := rfl
@[simp] theorem mul_d {n : ℕ} (a b : WitnessRingN n) : (a * b).d = a.c * b.d + b.c * a.d := rfl

/-- `WitnessRingN n` is additive torsion-free (`IsAddTorsionFree`). -/
instance instIsAddTorsionFree (n : ℕ) : IsAddTorsionFree (WitnessRingN n) where
  eq_of_nsmul_eq_nsmul_of_addCommute k hn a b _ h := by
    have hns : ∀ (t : ℕ) (x : WitnessRingN n), t • x = ⟨t • x.c, t • x.p, t • x.d⟩ :=
      fun t x ↦ rfl
    rw [hns k a, hns k b] at h
    exact WitnessRingN.ext
      (eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) (congrArg c h))
      (eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) (congrArg p h))
      (eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) (congrArg d h))

/-- Constant-coefficient ring homomorphism `WitnessRingN n →+* ℚ`. -/
@[expose] def projC (n : ℕ) : WitnessRingN n →+* ℚ where
  toFun a := a.c
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem projC_apply {n : ℕ} (a : WitnessRingN n) : projC n a = a.c := rfl

/-- Branch projection ring homomorphism `WitnessRingN n →+* Polynomial ℚ` at index `k`. -/
@[expose] noncomputable def projBranch {n : ℕ} (k : Fin n) : WitnessRingN n →+* Polynomial ℚ where
  toFun a := Polynomial.C a.c + Polynomial.X * a.p k
  map_one' := by simp
  map_mul' a b := by simp only [mul_c, mul_p, map_mul]; ring
  map_zero' := by simp
  map_add' a b := by simp only [add_c, add_p, Pi.add_apply, map_add]; ring

@[simp] theorem projBranch_apply {n : ℕ} (k : Fin n) (a : WitnessRingN n) :
    projBranch k a = Polynomial.C a.c + Polynomial.X * a.p k := rfl

theorem projBranch_eq_zero_iff {n : ℕ} (k : Fin n) (a : WitnessRingN n) :
    projBranch k a = 0 ↔ a.c = 0 ∧ a.p k = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hc, hpk⟩ ↦ by simp [hc, hpk]⟩
  have hev : (Polynomial.C a.c + Polynomial.X * a.p k).eval 0 = 0 := by
    rw [← projBranch_apply k a, h, Polynomial.eval_zero]
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
    zero_mul, add_zero] at hev
  exact ⟨hev, (mul_eq_zero.mp (by simpa [hev] using h)).resolve_left Polynomial.X_ne_zero⟩

/-- The nilpotent generator `W = ⟨0, 0, 1⟩` in `WitnessRingN n`. -/
@[expose] noncomputable def genW (n : ℕ) : WitnessRingN n := ⟨0, 0, 1⟩

/-- The `i`-th off-diagonal branch element `u_i = ⟨0, fun k ↦ if k = i then 0 else 1, 0⟩`. -/
@[expose] noncomputable def branchElim {n : ℕ} (i : Fin n) : WitnessRingN n :=
  ⟨0, fun k ↦ if k = i then 0 else 1, 0⟩

@[simp] theorem genW_c (n : ℕ) : (genW n).c = 0 := rfl
@[simp] theorem genW_p (n : ℕ) : (genW n).p = 0 := rfl
@[simp] theorem genW_d (n : ℕ) : (genW n).d = 1 := rfl
@[simp] theorem branchElim_c {n : ℕ} (i : Fin n) : (branchElim i).c = 0 := rfl
@[simp] theorem branchElim_p {n : ℕ} (i k : Fin n) :
    (branchElim i).p k = if k = i then 0 else 1 := rfl
@[simp] theorem branchElim_d {n : ℕ} (i : Fin n) : (branchElim i).d = 0 := rfl

end WitnessRingN

/-- The nonzero principal hyperideal generated by `W = ⟨0, 0, 1⟩` in
`DiscreteMN (WitnessRingN n) m n`. -/
@[expose] noncomputable def witnessIdealN (m n : ℕ) [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    MNHyperideal (DiscreteMN (WitnessRingN n) m n) :=
  MNHyperideal.principal ⟨WitnessRingN.genW n⟩

/-- Definitional unfolding of `witnessIdealN`. -/
lemma witnessIdealN_def (m n : ℕ) [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    witnessIdealN m n =
      MNHyperideal.principal (⟨WitnessRingN.genW n⟩ : DiscreteMN (WitnessRingN n) m n) := rfl

/-- Membership characterization for `witnessIdealN m n`. -/
@[simp, grind =] theorem mem_witnessIdealN_iff (m n : ℕ) [Fact (2 ≤ m)] [Fact (2 ≤ n)]
    (x : DiscreteMN (WitnessRingN n) m n) :
    x ∈ witnessIdealN m n ↔ x.val.c = 0 ∧ x.val.p = 0 := by
  rw [witnessIdealN_def, mem_principal_iff]
  refine ⟨fun ⟨⟨r⟩, hr⟩ ↦ ?_, fun ⟨hc, hp⟩ ↦ ?_⟩
  · rw [mulTwo_mk_discrete, DiscreteMN.ext_iff] at hr
    exact ⟨by simp [hr], funext fun i ↦ by simp [hr]⟩
  · refine ⟨⟨⟨x.val.d, 0, 0⟩⟩, ?_⟩
    rw [mulTwo_mk_discrete, DiscreteMN.ext_iff]
    apply WitnessRingN.ext
    · simp [hc]
    · funext i; simp [congrFun hp i]
    · simp

/-- The radical of `witnessIdealN m n` equals `witnessIdealN m n`. -/
@[simp] theorem witnessIdealN_rad_eq (m n : ℕ) [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    (witnessIdealN m n).rad = witnessIdealN m n := by
  refine le_antisymm (fun x hx ↦ ?_) (le_rad _)
  obtain ⟨u, _, hux⟩ := mem_rad_iff.mp hx
  rw [mpow_mk_discrete, mem_witnessIdealN_iff] at hux
  have hb : ∀ k : Fin n, (WitnessRingN.projBranch k x.val) ^ u = 0 := fun k ↦ by
    rw [← map_pow, WitnessRingN.projBranch_eq_zero_iff]; exact ⟨hux.1, congrFun hux.2 k⟩
  have hn : 2 ≤ n := Fact.out
  have h0 := (WitnessRingN.projBranch_eq_zero_iff ⟨0, by omega⟩ x.val).mp
    (poly_pow_eq_zero (hb ⟨0, by omega⟩))
  refine (mem_witnessIdealN_iff m n x).mpr ⟨h0.1, funext fun k ↦ ?_⟩
  exact ((WitnessRingN.projBranch_eq_zero_iff k x.val).mp (poly_pow_eq_zero (hb k))).2

/-- `witnessIdealN m n` is nonzero (`≠ ⊥`). -/
theorem witnessIdealN_ne_bot (m n : ℕ) [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    witnessIdealN m n ≠ ⊥ := by
  intro hbot
  have hmem : (⟨WitnessRingN.genW n⟩ : DiscreteMN (WitnessRingN n) m n) ∈
      (⊥ : MNHyperideal _) :=
    hbot ▸ (mem_witnessIdealN_iff m n ⟨WitnessRingN.genW n⟩).mpr ⟨rfl, rfl⟩
  rw [mem_bot, DiscreteMN.ext_iff, DiscreteMN.val_zero] at hmem
  have hd : (WitnessRingN.genW n).d = (0 : WitnessRingN n).d := congrArg WitnessRingN.d hmem
  simp at hd

/-- `witnessIdealN m n` is strongly weakly `n`-ary `{1}`-primary for all `2 ≤ m, 2 ≤ n`. -/
theorem witnessIdealN_isStronglyWeaklyNArySPrimary (m n : ℕ) [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    IsStronglyWeaklyNArySPrimary (witnessIdealN m n) {1} := by
  have hdisj : Disjoint (witnessIdealN m n : Set (DiscreteMN (WitnessRingN n) m n)) {1} := by
    rw [Set.disjoint_left]; intro x hx hx1
    rw [Set.mem_singleton_iff] at hx1; rw [hx1, SetLike.mem_coe, mem_witnessIdealN_iff] at hx
    simp at hx
  rw [isStronglyWeaklyNArySPrimary_iff]
  refine ⟨hdisj, 1, Set.mem_singleton 1, isStronglyWeaklySPrimaryElem_iff.mpr fun Qs hne hle ↦ ?_⟩
  obtain ⟨w, hw, hwm0⟩ := naryProd_ne_bot_iff.mp hne
  have hwmQ := (mem_witnessIdealN_iff m n (hmul w)).mp (hle (hmul_mem_naryProd hw))
  rw [DiscreteMN.hmul_apply] at hwmQ
  have hwd0 : (∏ i : Fin n, (w i).val).d ≠ 0 := fun hd ↦ hwm0 <| DiscreteMN.ext <| by
    rw [DiscreteMN.hmul_apply, DiscreteMN.val_zero]; exact WitnessRingN.ext hwmQ.1 hwmQ.2 hd
  obtain ⟨i₀, _, _, hjc⟩ := exists_c_ne_zero_of_prod_d_ne_zero (WitnessRingN.projC n)
    WitnessRingN.d rfl WitnessRingN.mul_d Finset.univ (fun i ↦ (w i).val) hwd0
  refine ⟨i₀, Or.inl fun z hz ↦ ?_⟩
  rw [one_mulTwo, mem_witnessIdealN_iff]
  have hupd_mem : hmul (Function.update w i₀ z) ∈ witnessIdealN m n :=
    hle (hmul_mem_naryProd fun j ↦ by rcases eq_or_ne j i₀ with rfl | hj <;> simp [*])
  rw [DiscreteMN.hmul_apply, mem_witnessIdealN_iff] at hupd_mem
  have hbr : ∀ k : Fin n,
      (∏ j : Fin n, WitnessRingN.projBranch k (Function.update w i₀ z j).val) = 0 := fun k ↦ by
    rw [← map_prod, WitnessRingN.projBranch_eq_zero_iff]
    exact ⟨hupd_mem.1, congrFun hupd_mem.2 k⟩
  have hzk : ∀ k : Fin n, z.val.c = 0 ∧ z.val.p k = 0 := fun k ↦ by
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp (hbr k)
    have hjeq : j = i₀ := by
      by_contra hne_ji
      exact hjc j (Finset.mem_univ j) hne_ji
        ((WitnessRingN.projBranch_eq_zero_iff k (w j).val).mp (by simpa [hne_ji] using hj)).1
    exact (WitnessRingN.projBranch_eq_zero_iff k z.val).mp (by simpa [hjeq] using hj)
  have hn : 2 ≤ n := Fact.out
  exact ⟨(hzk ⟨0, by omega⟩).1, funext fun k ↦ (hzk k).2⟩

/-- `witnessIdealN m n` is not `n`-ary `{1}`-primary for all `2 ≤ m, 2 ≤ n`. -/
theorem witnessIdealN_not_isNArySPrimary (m n : ℕ) [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    ¬ MNHyperideal.IsNArySPrimary (witnessIdealN m n) {1} := by
  have hn : 2 ≤ n := Fact.out
  rw [isNArySPrimary_def]; rintro ⟨_, s, hs, h⟩
  rw [Set.mem_singleton_iff] at hs; subst hs
  let v : Fin n → DiscreteMN (WitnessRingN n) m n := fun i ↦ ⟨WitnessRingN.branchElim i⟩
  have hmul : hmul v ∈ witnessIdealN m n := by
    rw [DiscreteMN.hmul_apply, mem_witnessIdealN_iff]
    have hprod : ∏ i : Fin n, WitnessRingN.branchElim i = 0 := by
      have hc0 : WitnessRingN.projC n (∏ i : Fin n, WitnessRingN.branchElim i) = 0 := by
        rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) rfl
      have hp0 : ∀ k : Fin n,
          WitnessRingN.projBranch k (∏ i : Fin n, WitnessRingN.branchElim i) = 0 := fun k ↦ by
        rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
      have hd0 : (∏ i : Fin n, WitnessRingN.branchElim i).d = 0 := by
        by_contra hd
        obtain ⟨i, _, hid, _⟩ := exists_c_ne_zero_of_prod_d_ne_zero (WitnessRingN.projC n)
          WitnessRingN.d rfl WitnessRingN.mul_d Finset.univ
          (fun i : Fin n ↦ WitnessRingN.branchElim i) hd
        exact hid rfl
      exact WitnessRingN.ext hc0
        (funext fun k ↦ ((WitnessRingN.projBranch_eq_zero_iff k _).mp (hp0 k)).2) hd0
    simp [v, hprod]
  obtain ⟨i, hi | hi⟩ := h v hmul
  · rw [one_mulTwo, mem_witnessIdealN_iff] at hi
    let k : Fin n := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hki : k ≠ i := by
      dsimp only [k]; split_ifs with hi0 <;> intro heq
      · have hval := congrArg Fin.val heq; simp [hi0] at hval
      · exact hi0 (congrArg Fin.val heq).symm
    have hpk := congrFun hi.2 k; simp [v, hki] at hpk
  · rw [witnessIdealN_rad_eq, DiscreteMN.hmul_apply, mem_witnessIdealN_iff] at hi
    have hpi : WitnessRingN.projBranch i (∏ j : Fin n, (Function.update v i 1 j).val) = 0 := by
      rw [WitnessRingN.projBranch_eq_zero_iff]; exact ⟨hi.1, congrFun hi.2 i⟩
    rw [map_prod, Finset.prod_eq_zero_iff] at hpi
    obtain ⟨j, _, hj⟩ := hpi
    rcases eq_or_ne j i with rfl | hji
    · simp [WitnessRingN.projBranch_apply] at hj
    · have hj' : (Function.update v i 1 j).val = WitnessRingN.branchElim j := by simp [v, hji]
      rw [hj', WitnessRingN.projBranch_eq_zero_iff] at hj
      simp [hji.symm] at hj

/-- Non-degenerate `Q ≠ ⊥` separation witness for every `m ≥ 2` and `n ≥ 2`: there exists a
commutative Krasner `(m, n)`-hyperring `A` and a nonzero hyperideal `Q ≠ ⊥` of `A` that is
strongly weakly `n`-ary `{1}`-primary yet not `n`-ary `{1}`-primary. -/
theorem exists_nonzero_stronglyWeaklyNArySPrimary_not_isNArySPrimary
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∃ (A : Type) (_ : CommKrasnerMNHyperring A m n) (Q : MNHyperideal A),
      Q ≠ ⊥ ∧ IsStronglyWeaklyNArySPrimary Q {1} ∧ ¬ MNHyperideal.IsNArySPrimary Q {1} := by
  let _ : Fact (2 ≤ m) := ⟨hm⟩
  let _ : Fact (2 ≤ n) := ⟨hn⟩
  exact ⟨DiscreteMN (WitnessRingN n) m n, DiscreteMN.instCommKrasnerMNHyperring,
    witnessIdealN m n, witnessIdealN_ne_bot m n,
    witnessIdealN_isStronglyWeaklyNArySPrimary m n, witnessIdealN_not_isNArySPrimary m n⟩

end ConcreteWitnesses

end Papers.arxiv_2408_01758
