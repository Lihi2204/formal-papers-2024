module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Adenbaum, Jennifer Elder, Pamela E.
   Harris, J. Carlos Martínez Mori, "Boolean intervals in the weak Bruhat order of a finite
   Coxeter group", arXiv:2403.07989, https://arxiv.org/abs/2403.07989. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2403_07989.ClassicalDCoxeter
public import Papers.arxiv_2403_07989.WeakBooleanInterval

/-!
# Boolean Intervals in the Weak Order of Type `D_n`

This module formalizes under standard Lean axioms Section 3.3 of Adenbaum, Elder, Harris, and
Martínez Mori (`arXiv:2403.07989v1`), building the mirrored-permutation realization of `D_n` inside
`Equiv.Perm (Fin (2 * n))`, characterizing its right weak cover relations, and proving the local
and global Boolean interval enumerations together with their bivariate and univariate exponential
generating functions (re-exporting `ClassicalDCoxeter` for the signed-permutation Coxeter system).

## Main declarations

* `Papers.arxiv_2403_07989.IsEvenMirroredPerm`,
  `Papers.arxiv_2403_07989.mirroredTypeDSubgroup`,
  `Papers.arxiv_2403_07989.typeDSubgroupToMirroredMulEquiv`,
  `Papers.arxiv_2403_07989.mirroredTypeDCoxeterSystem`,
  `Papers.arxiv_2403_07989.covBy_mirroredTypeD_iff`: mirrored-permutation realization of `D_n`
  inside `Equiv.Perm (Fin (2 * n))` and its right weak cover relations.
* `Papers.arxiv_2403_07989.natCard_booleanIntervalsAbove_typeD`,
  `Papers.arxiv_2403_07989.natCard_booleanIntervalsAbove_mirroredTypeD`: local enumeration of
  Boolean intervals above a fixed element of `D_n`.
* `Papers.arxiv_2403_07989.typeDRankCount`, `Papers.arxiv_2403_07989.typeDTotalCount`,
  `Papers.arxiv_2403_07989.ratCast_typeDRankCount_eq`,
  `Papers.arxiv_2403_07989.typeDRankCount_eq_of_four_le`,
  `Papers.arxiv_2403_07989.natCard_covBy_typeD`: global rank-`k` and rank-`1` Boolean counts.
* `Papers.arxiv_2403_07989.typeDRankEGF`, `Papers.arxiv_2403_07989.typeDRankEGF_eq`,
  `Papers.arxiv_2403_07989.typeDTotalEGF`, `Papers.arxiv_2403_07989.typeDTotalEGF_eq`:
  rational bivariate and univariate exponential generating functions for Boolean intervals in `D_n`.

## Source correspondence

* Section 3.3, mirrored permutations and Eq. (5) (`main.tex`, lines 628–657) —
  `IsEvenMirroredPerm`, `mirroredTypeDSubgroup`, `typeDSubgroupToMirroredMulEquiv`,
  `mirroredTypeDCoxeterSystem`, `covBy_mirroredTypeD_iff`.
* Theorem 3.12 (`\label{thm:Booleans type D}`, `main.tex`, lines 673–687) —
  `natCard_booleanIntervalsAbove_typeD`, `natCard_booleanIntervalsAbove_typeD_finprod`,
  `natCard_booleanIntervalsAbove_mirroredTypeD`,
  `natCard_booleanIntervalsAbove_mirroredTypeD_finprod`.
* Theorem 3.14 (`\label{thm:Booleans in Dn}`, `main.tex`, lines 707–711) —
  `ratCast_typeDRankCount_eq`, `ratCast_natCard_booleanRightWeakIntervalOfRank_typeD`,
  `typeDRankCount_eq_of_four_le`, `natCard_booleanRightWeakIntervalOfRank_typeD`,
  `typeDRankCount_eq_natChoose`, `natCard_booleanRightWeakIntervalOfRank_mirroredTypeD`.
* Corollary 3.15 and rank-`2` sequence (`main.tex`, lines 719–728) —
  `natCard_covBy_typeD`, `natCard_covBy_mirroredTypeD`, `typeDRankCount_one`,
  `typeDRankCount_two_small`.
* Corollaries 3.16 & 3.17 (`main.tex`, lines 732–747) —
  `typeDRankCount_rec`, `typeDRankEGF`, `typeDRankEGF_eq`, `typeDTotalEGF`, `typeDTotalEGF_eq`.

## Formalization Notes

* In Section 3.3, Eq. (5) (`arXiv:2403.07989v1`, `main.tex`, lines 639–646), the second branch
  writes $\sigma s_i s_{2n - i + 1} = \tau$ for $i \in \mathrm{Des}(\tau) \cap [n - 1]$; for a
  mirrored permutation in $\mathfrak{S}_{2n}$, the transposition paired with $s_i = (i, i + 1)$ by
  $k \mapsto 2n + 1 - k$ is $s_{2n - i}$ rather than $s_{2n - i + 1}$. On $D_4 \le \mathfrak{S}_8$
  at $i = 2 \in [3]$, `not_mem_mirroredTypeDSubgroup_eqFive_counterexample` shows that $s_2 s_7$
  breaks mirror symmetry and does not lie in `mirroredTypeDSubgroup 4`, whereas $s_2 s_6$ lies in
  `mirroredTypeDSubgroup 4` and covers `1`. Moreover, when $\mathrm{Des}(\tau)$ is read as one-line
  descents in $\mathfrak{S}_{2n}$, the first branch $\tau = \sigma (s_n s_{n-1} s_{n+1} s_n)$
  requires $\tau_{n-1} > \tau_{n+1}$ (`τ.1 ⟨n, _⟩ < τ.1 ⟨n - 2, _⟩`) rather than
  $\tau_n > \tau_{n+1}$, as witnessed on $D_3$ by
  `not_covBy_mirroredTypeD_of_mid_descent_counterexample` and repaired in `covBy_mirroredTypeD_iff`.
-/

public section

namespace Papers.arxiv_2403_07989

open CoxeterSystem

private theorem val_lt_of_typeDNumGen {m : ℕ} (i : Fin (typeDNumGen (m + 2))) : i.val < m + 2 :=
  i.isLt.trans_eq (typeDNumGen_eq_self (by omega))

private theorem nat_zero_or_one_or_add_two (n : ℕ) : n = 0 ∨ n = 1 ∨ ∃ m, n = m + 2 :=
  match n with | 0 => Or.inl rfl | 1 => Or.inr (Or.inl rfl) | m + 2 => Or.inr (Or.inr ⟨m, rfl⟩)

/-! ### Section 1: Mirrored Even Permutations in `Equiv.Perm (Fin (2 * n))` -/

/-- A permutation `π : Equiv.Perm (Fin (2 * n))` is an even mirrored permutation if it commutes
with `Fin.rev` and maps an even number of elements of `{0, ..., n - 1}` into `{n, ..., 2n - 1}`. -/
def IsEvenMirroredPerm {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) : Prop :=
  (∀ i : Fin (2 * n), π i.rev = (π i).rev) ∧
    Even (Finset.univ.filter fun i : Fin n ↦ n ≤ (π ⟨i.val, by omega⟩ : ℕ)).card

/-- Explicit unfolding of `IsEvenMirroredPerm`. -/
theorem isEvenMirroredPerm_def {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    IsEvenMirroredPerm π =
      ((∀ i : Fin (2 * n), π i.rev = (π i).rev) ∧
        Even (Finset.univ.filter fun i : Fin n ↦ n ≤ (π ⟨i.val, by omega⟩ : ℕ)).card) := by rfl

/-- Characterization of `IsEvenMirroredPerm`. -/
@[grind =] theorem isEvenMirroredPerm_iff {n : ℕ} {π : Equiv.Perm (Fin (2 * n))} :
    IsEvenMirroredPerm π ↔
      (∀ i : Fin (2 * n), π i.rev = (π i).rev) ∧
        Even (Finset.univ.filter fun i : Fin n ↦ n ≤ (π ⟨i.val, by omega⟩ : ℕ)).card := by rfl

private def signedCoordEquiv (n : ℕ) : Fin n × Bool ≃ Fin (2 * n) where
  toFun p := if p.2 then ⟨n + p.1.val, by omega⟩ else ⟨n - 1 - p.1.val, by omega⟩
  invFun x :=
    if hx : x.val < n then (⟨n - 1 - x.val, by omega⟩, false) else (⟨x.val - n, by omega⟩, true)
  left_inv := fun ⟨k, b⟩ ↦ by
    have := k.isLt
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
    · rw [dite_eq_left (by omega)]; exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
    · rw [dite_eq_right (by omega)]; exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
  right_inv x := by
    have := x.isLt; dsimp only
    by_cases hx : x.val < n
    · rw [dite_eq_left hx]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact Fin.ext (by dsimp only; omega)
    · rw [dite_eq_right hx]; simp only [↓reduceIte]
      exact Fin.ext (by dsimp only; omega)

@[simp] private theorem val_signedCoordEquiv {n : ℕ} (k : Fin n) (b : Bool) :
    (signedCoordEquiv n (k, b) : ℕ) = if b then n + k.val else n - 1 - k.val := by
  cases b <;> rfl

private theorem signedCoordEquiv_rev {n : ℕ} (p : Fin n × Bool) :
    (signedCoordEquiv n p).rev = signedCoordEquiv n (p.1, !p.2) := by
  rcases p with ⟨k, b⟩; have := k.isLt
  cases b <;> ext <;> simp only [Fin.val_rev, val_signedCoordEquiv, ↓reduceIte,
    Bool.false_eq_true, Bool.not_false, Bool.not_true] <;> omega

private def signedActHom (n : ℕ) : SignedPerm n →* Equiv.Perm (Fin n × Bool) where
  toFun w :=
    { toFun := fun p ↦ (w.perm p.1, xor (w.sign p.1) p.2)
      invFun := fun p ↦ (w.perm⁻¹ p.1, xor (w.sign (w.perm⁻¹ p.1)) p.2)
      left_inv := fun ⟨k, b⟩ ↦ by simp
      right_inv := fun ⟨k, b⟩ ↦ by simp }
  map_one' := by ext ⟨k, b⟩ <;> simp
  map_mul' a b := by ext ⟨k, b'⟩ <;> simp

private def signedPermToMirroredHom (n : ℕ) : SignedPerm n →* Equiv.Perm (Fin (2 * n)) where
  toFun w := (signedCoordEquiv n).permCongr (signedActHom n w)
  map_one' := by rw [map_one]; ext; simp
  map_mul' a b := by rw [map_mul]; ext; simp

private theorem signedPermToMirroredHom_coord {n : ℕ} (w : SignedPerm n) (k : Fin n) (b : Bool) :
    signedPermToMirroredHom n w (signedCoordEquiv n (k, b)) =
      signedCoordEquiv n (w.perm k, xor (w.sign k) b) := by
  change (signedCoordEquiv n).permCongr (signedActHom n w) (signedCoordEquiv n (k, b)) = _
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]; rfl

private theorem signedPermToMirroredHom_injective (n : ℕ) :
    Function.Injective (signedPermToMirroredHom n) := by
  intro a b hab
  refine SignedPerm.ext (Equiv.Perm.ext fun k ↦ ?_) (funext fun k ↦ ?_)
  · exact congrArg Prod.fst ((signedCoordEquiv n).injective
      (by simpa only [signedPermToMirroredHom_coord] using
        Equiv.Perm.congr_fun hab (signedCoordEquiv n (k, false))))
  · exact congrArg Prod.snd ((signedCoordEquiv n).injective
      (by simpa only [signedPermToMirroredHom_coord, Bool.xor_false] using
        Equiv.Perm.congr_fun hab (signedCoordEquiv n (k, false))))

private theorem signedPermToMirroredHom_rev {n : ℕ} (w : SignedPerm n) (x : Fin (2 * n)) :
    signedPermToMirroredHom n w x.rev = (signedPermToMirroredHom n w x).rev := by
  obtain ⟨⟨k, b⟩, rfl⟩ := (signedCoordEquiv n).surjective x
  rw [signedCoordEquiv_rev, signedPermToMirroredHom_coord, signedPermToMirroredHom_coord,
    signedCoordEquiv_rev]
  cases w.sign k <;> cases b <;> rfl

private theorem signedCoordEquiv_rev_false {n : ℕ} (a : Fin n) :
    signedCoordEquiv n (a.rev, false) = ⟨a.val, by omega⟩ := by
  ext; simp only [val_signedCoordEquiv, Bool.false_eq_true, ↓reduceIte, Fin.val_rev]; omega

private theorem card_upper_signedPermToMirroredHom {n : ℕ} (w : SignedPerm n) :
    (Finset.univ.filter fun i : Fin n ↦
      n ≤ (signedPermToMirroredHom n w ⟨i.val, by omega⟩ : ℕ)).card = w.negCount := by
  rw [SignedPerm.negCount_def]
  refine Finset.card_equiv Fin.revPerm fun i ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply,
    SignedPerm.isNegative_iff, ← signedCoordEquiv_rev_false i, signedPermToMirroredHom_coord,
    Bool.xor_false, val_signedCoordEquiv]
  have := (w.perm i.rev).isLt
  cases hs : w.sign i.rev
  · simp only [Bool.false_eq_true, ↓reduceIte, iff_false, not_le]; omega
  · simp only [↓reduceIte, iff_true]; omega

private theorem isEvenMirroredPerm_iff_exists_typeDSubgroup {n : ℕ}
    {π : Equiv.Perm (Fin (2 * n))} :
    IsEvenMirroredPerm π ↔
      ∃ w ∈ SignedPerm.typeDSubgroup n, signedPermToMirroredHom n w = π := by
  refine ⟨fun ⟨hrev, heven⟩ ↦ ?_, fun ⟨w, hw, hwπ⟩ ↦ hwπ ▸ ⟨signedPermToMirroredHom_rev w,
    by rw [card_upper_signedPermToMirroredHom]; exact (SignedPerm.mem_typeDSubgroup_iff w).mp hw⟩⟩
  let f : Fin n → Fin n × Bool :=
    fun k ↦ (signedCoordEquiv n).symm (π (signedCoordEquiv n (k, false)))
  have hp_inj : Function.Injective (fun k ↦ (f k).1) := by
    intro k₁ k₂ hk
    have hfk1 : π (signedCoordEquiv n (k₁, false)) = signedCoordEquiv n (f k₁) :=
      ((signedCoordEquiv n).apply_symm_apply _).symm
    have hfk2 : π (signedCoordEquiv n (k₂, false)) = signedCoordEquiv n (f k₂) :=
      ((signedCoordEquiv n).apply_symm_apply _).symm
    by_cases hb : (f k₁).2 = (f k₂).2
    · exact congrArg Prod.fst ((signedCoordEquiv n).injective
        (π.injective (hfk1.trans ((Prod.ext hk hb : f k₁ = f k₂) ▸ hfk2.symm))))
    · exfalso
      have hb' : (f k₁).2 = !(f k₂).2 := by
        cases h1 : (f k₁).2 <;> cases h2 : (f k₂).2 <;> simp_all
      have hpair : ((f k₂).1, !(f k₂).2) = f k₁ := Prod.ext hk.symm hb'.symm
      have hrev2 : π (signedCoordEquiv n (k₂, true)) = signedCoordEquiv n (f k₁) := by
        calc π (signedCoordEquiv n (k₂, true))
            = (π (signedCoordEquiv n (k₂, false))).rev := by rw [← hrev, signedCoordEquiv_rev]; rfl
          _ = signedCoordEquiv n (f k₁) := by rw [hfk2, signedCoordEquiv_rev, hpair]
      exact Bool.false_ne_true (congrArg Prod.snd
        ((signedCoordEquiv n).injective (π.injective (hfk1.trans hrev2.symm))))
  let w : SignedPerm n :=
    ⟨Equiv.ofBijective _ ⟨hp_inj, Finite.surjective_of_injective hp_inj⟩, fun k ↦ (f k).2⟩
  have hwπ : signedPermToMirroredHom n w = π := Equiv.Perm.ext fun x ↦ by
    obtain ⟨⟨k, b⟩, rfl⟩ := (signedCoordEquiv n).surjective x
    have h0 : signedPermToMirroredHom n w (signedCoordEquiv n (k, false)) =
        π (signedCoordEquiv n (k, false)) := by
      rw [signedPermToMirroredHom_coord, Bool.xor_false]
      change signedCoordEquiv n ((f k).1, (f k).2) = _
      rw [Prod.mk.eta, Equiv.apply_symm_apply]
    cases b
    · exact h0
    · rw [show signedCoordEquiv n (k, true) = (signedCoordEquiv n (k, false)).rev from
        (signedCoordEquiv_rev (k, false)).symm, signedPermToMirroredHom_rev, h0, hrev]
  rw [← hwπ, card_upper_signedPermToMirroredHom] at heven
  exact ⟨w, (SignedPerm.mem_typeDSubgroup_iff w).mpr heven, hwπ⟩

/-- Subgroup of `Equiv.Perm (Fin (2 * n))` of even mirrored permutations, isomorphic to `D_n`. -/
def mirroredTypeDSubgroup (n : ℕ) : Subgroup (Equiv.Perm (Fin (2 * n))) where
  carrier := {π | IsEvenMirroredPerm π}
  one_mem' := by
    refine ⟨fun _ ↦ rfl, ?_⟩
    have hempty : (Finset.univ.filter fun i : Fin n ↦
        n ≤ ((1 : Equiv.Perm (Fin (2 * n))) ⟨i.val, by omega⟩ : ℕ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro i _; simp [i.isLt]
    rw [hempty, Finset.card_empty]; exact Even.zero
  mul_mem' {a b} ha hb := by
    obtain ⟨wa, hwa, rfl⟩ := isEvenMirroredPerm_iff_exists_typeDSubgroup.mp ha
    obtain ⟨wb, hwb, rfl⟩ := isEvenMirroredPerm_iff_exists_typeDSubgroup.mp hb
    exact isEvenMirroredPerm_iff_exists_typeDSubgroup.mpr ⟨wa * wb, mul_mem hwa hwb, map_mul _ _ _⟩
  inv_mem' {a} ha := by
    obtain ⟨wa, hwa, rfl⟩ := isEvenMirroredPerm_iff_exists_typeDSubgroup.mp ha
    exact isEvenMirroredPerm_iff_exists_typeDSubgroup.mpr ⟨wa⁻¹, inv_mem hwa, map_inv _ _⟩

/-- Membership in `mirroredTypeDSubgroup n` is equivalent to `IsEvenMirroredPerm`. -/
@[simp, grind =] theorem mem_mirroredTypeDSubgroup_iff {n : ℕ} {π : Equiv.Perm (Fin (2 * n))} :
    π ∈ mirroredTypeDSubgroup n ↔ IsEvenMirroredPerm π := by rfl

private def typeDSubgroupToMirroredHom (n : ℕ) :
    SignedPerm.typeDSubgroup n →* mirroredTypeDSubgroup n where
  toFun w := ⟨signedPermToMirroredHom n w.1,
    isEvenMirroredPerm_iff_exists_typeDSubgroup.mpr ⟨w.1, w.2, rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.1 b.1)

/-- Group isomorphism `SignedPerm.typeDSubgroup n ≃* mirroredTypeDSubgroup n`. -/
noncomputable def typeDSubgroupToMirroredMulEquiv (n : ℕ) :
    SignedPerm.typeDSubgroup n ≃* mirroredTypeDSubgroup n :=
  MulEquiv.ofBijective (typeDSubgroupToMirroredHom n)
    ⟨fun a b h ↦ Subtype.ext (signedPermToMirroredHom_injective n (congrArg Subtype.val h)),
     fun ⟨π, hπ⟩ ↦ by
       obtain ⟨w, hw, rfl⟩ := isEvenMirroredPerm_iff_exists_typeDSubgroup.mp hπ
       exact ⟨⟨w, hw⟩, rfl⟩⟩

private theorem typeDSubgroupToMirroredMulEquiv_val {n : ℕ} (w : SignedPerm.typeDSubgroup n) :
    (typeDSubgroupToMirroredMulEquiv n w).1 = signedPermToMirroredHom n w.1 := by
  unfold typeDSubgroupToMirroredMulEquiv; change (typeDSubgroupToMirroredHom n w).1 = _; rfl

/-- The Coxeter system of type `D_n` on `mirroredTypeDSubgroup n`. -/
noncomputable def mirroredTypeDCoxeterSystem (n : ℕ) :
    CoxeterSystem (typeDCoxeterMatrix n) (mirroredTypeDSubgroup n) :=
  (typeDCoxeterSystem n).map (typeDSubgroupToMirroredMulEquiv n)

private theorem signedPermToMirroredHom_flipGen_zero (m : ℕ) :
    signedPermToMirroredHom (m + 1) (SignedPerm.flipGen 0) =
      Equiv.swap ⟨m, by omega⟩ ⟨m + 1, by omega⟩ := by
  apply Equiv.Perm.ext; intro x
  obtain ⟨⟨k, b⟩, rfl⟩ := (signedCoordEquiv (m + 1)).surjective x
  rw [signedPermToMirroredHom_coord]
  change signedCoordEquiv (m + 1) (k, xor (decide (k = 0)) b) = _
  by_cases hk0 : k = 0
  · subst hk0
    have hc0 : signedCoordEquiv (m + 1) (0, false) = ⟨m, by omega⟩ := Fin.ext (by simp)
    have hc1 : signedCoordEquiv (m + 1) (0, true) = ⟨m + 1, by omega⟩ := Fin.ext (by simp)
    cases b <;> simp only [decide_true, Bool.true_xor, Bool.not_false, Bool.not_true, hc0, hc1,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
  · have hk_pos : 1 ≤ k.val := Nat.pos_of_ne_zero fun h0 ↦ hk0 (Fin.ext h0)
    have := k.isLt
    have hne1 : signedCoordEquiv (m + 1) (k, b) ≠ ⟨m, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; simp only [val_signedCoordEquiv] at hv
      split_ifs at hv <;> omega
    have hne2 : signedCoordEquiv (m + 1) (k, b) ≠ ⟨m + 1, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; simp only [val_signedCoordEquiv] at hv
      split_ifs at hv <;> omega
    simp only [hk0, decide_false, Bool.false_xor, Equiv.swap_apply_of_ne_of_ne hne1 hne2]

private theorem signedPermToMirroredHom_swapGen {n : ℕ} (r : Fin (n - 1)) :
    signedPermToMirroredHom n (SignedPerm.swapGen r) =
      Equiv.swap ⟨n - 2 - r.val, by omega⟩ ⟨n - 1 - r.val, by omega⟩ *
        Equiv.swap ⟨n + r.val, by omega⟩ ⟨n + 1 + r.val, by omega⟩ := by
  have hr_lt := r.isLt
  apply Equiv.Perm.ext; intro x; obtain ⟨⟨k, b⟩, rfl⟩ := (signedCoordEquiv n).surjective x
  rw [signedPermToMirroredHom_coord]
  change signedCoordEquiv n ((SignedPerm.swapGen r).perm k, xor false b) = _
  rw [Bool.false_xor, Equiv.Perm.mul_apply]
  let a1 : Fin (2 * n) := ⟨n - 2 - r.val, by omega⟩
  let a2 : Fin (2 * n) := ⟨n - 1 - r.val, by omega⟩
  let b1 : Fin (2 * n) := ⟨n + r.val, by omega⟩
  let b2 : Fin (2 * n) := ⟨n + 1 + r.val, by omega⟩
  change signedCoordEquiv n ((SignedPerm.swapGen r).perm k, b) =
    Equiv.swap a1 a2 (Equiv.swap b1 b2 (signedCoordEquiv n (k, b)))
  have hk_lt := k.isLt
  cases b
  · have hnb1 : signedCoordEquiv n (k, false) ≠ b1 := fun h ↦ by
      have hv := congrArg Fin.val h
      simp only [val_signedCoordEquiv, Bool.false_eq_true, ↓reduceIte, b1] at hv; omega
    have hnb2 : signedCoordEquiv n (k, false) ≠ b2 := fun h ↦ by
      have hv := congrArg Fin.val h
      simp only [val_signedCoordEquiv, Bool.false_eq_true, ↓reduceIte, b2] at hv; omega
    rw [Equiv.swap_apply_of_ne_of_ne hnb1 hnb2, Equiv.swap_apply_def]
    split_ifs <;> apply Fin.ext <;>
      simp_all only [Fin.ext_iff, val_signedCoordEquiv, Bool.false_eq_true, ↓reduceIte,
        SignedPerm.val_swapGen_perm, a1, a2] <;> split_ifs <;> omega
  · have hna : ∀ y : Fin (2 * n), n ≤ y.val → Equiv.swap a1 a2 y = y := fun y hy ↦
      Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ by have hv := congrArg Fin.val h; dsimp only [a1] at hv; omega)
        (fun h ↦ by have hv := congrArg Fin.val h; dsimp only [a2] at hv; omega)
    have hge : n ≤ (Equiv.swap b1 b2 (signedCoordEquiv n (k, true))).val := by
      rw [Equiv.swap_apply_def]; split_ifs <;>
        simp only [val_signedCoordEquiv, ↓reduceIte, b1, b2] <;> omega
    rw [hna _ hge, Equiv.swap_apply_def]
    split_ifs <;> apply Fin.ext <;>
      simp_all only [Fin.ext_iff, val_signedCoordEquiv, ↓reduceIte,
        SignedPerm.val_swapGen_perm, b1, b2] <;> split_ifs <;> omega

/-- Generator `0` of `mirroredTypeDCoxeterSystem (m + 2)` acts as `s_{n-1} s_{n+1}`. -/
theorem mirroredTypeDCoxeterSystem_simple_zero_val (m : ℕ) :
    ((mirroredTypeDCoxeterSystem (m + 2)).simple ⟨0, by simp⟩).1 =
      Equiv.swap ⟨m, by omega⟩ ⟨m + 1, by omega⟩ *
        Equiv.swap ⟨m + 2, by omega⟩ ⟨m + 3, by omega⟩ := by
  rw [mirroredTypeDCoxeterSystem, CoxeterSystem.map_simple, typeDCoxeterSystem_simple,
    typeDSubgroupToMirroredMulEquiv_val, typeDSimple_zero_val, signedPermToMirroredHom_swapGen]
  rfl

/-- Generator `1` of `mirroredTypeDCoxeterSystem (m + 2)` acts as `s_n (s_{n-1} s_{n+1}) s_n`. -/
theorem mirroredTypeDCoxeterSystem_simple_one_val (m : ℕ) :
    ((mirroredTypeDCoxeterSystem (m + 2)).simple ⟨1, by simp⟩).1 =
      Equiv.swap ⟨m + 1, by omega⟩ ⟨m + 2, by omega⟩ *
        (Equiv.swap ⟨m, by omega⟩ ⟨m + 1, by omega⟩ *
          Equiv.swap ⟨m + 2, by omega⟩ ⟨m + 3, by omega⟩) *
        Equiv.swap ⟨m + 1, by omega⟩ ⟨m + 2, by omega⟩ := by
  rw [mirroredTypeDCoxeterSystem, CoxeterSystem.map_simple, typeDCoxeterSystem_simple,
    typeDSubgroupToMirroredMulEquiv_val, typeDSimple_one_val, map_mul, map_mul,
    signedPermToMirroredHom_flipGen_zero, signedPermToMirroredHom_swapGen]; rfl

/-- Generator `k + 2` of `mirroredTypeDCoxeterSystem (m + 2)` acts as `s_i s_{2n - i}`. -/
theorem mirroredTypeDCoxeterSystem_simple_add_two_val {m : ℕ} (k : Fin m) :
    ((mirroredTypeDCoxeterSystem (m + 2)).simple
      ⟨k.val + 2, by have := typeDNumGen_eq_self (n := m + 2) (by omega); omega⟩).1 =
      Equiv.swap ⟨m - 1 - k.val, by omega⟩ ⟨m - k.val, by omega⟩ *
        Equiv.swap ⟨m + 3 + k.val, by omega⟩ ⟨m + 4 + k.val, by omega⟩ := by
  have h1 : (⟨m + 2 - 2 - (k.val + 1), by omega⟩ : Fin (2 * (m + 2))) = ⟨m - 1 - k.val, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have h2 : (⟨m + 2 - 1 - (k.val + 1), by omega⟩ : Fin (2 * (m + 2))) = ⟨m - k.val, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have h3 : (⟨m + 2 + (k.val + 1), by omega⟩ : Fin (2 * (m + 2))) = ⟨m + 3 + k.val, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have h4 : (⟨m + 2 + 1 + (k.val + 1), by omega⟩ : Fin (2 * (m + 2))) =
      ⟨m + 4 + k.val, by omega⟩ := Fin.ext (by dsimp only; omega)
  rw [mirroredTypeDCoxeterSystem, CoxeterSystem.map_simple, typeDCoxeterSystem_simple,
    typeDSubgroupToMirroredMulEquiv_val, typeDSimple_add_two_val,
    signedPermToMirroredHom_swapGen, h1, h2, h3, h4]

private def mirroredValOfSigned (n : ℕ) (z : ℤ) : ℤ :=
  if 0 < z then (n : ℤ) - z else (n : ℤ) - 1 - z

private theorem intCast_signedPermToMirroredHom_lower {n : ℕ} (w : SignedPerm n) (a : Fin n) :
    ((signedPermToMirroredHom n w ⟨a.val, by omega⟩ : ℕ) : ℤ) =
      mirroredValOfSigned n (w.signedVal a.rev) := by
  rw [← signedCoordEquiv_rev_false a, signedPermToMirroredHom_coord, Bool.xor_false,
    val_signedCoordEquiv, SignedPerm.signedVal_def, mirroredValOfSigned]
  have := (w.perm a.rev).isLt
  cases hs : w.sign a.rev <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
  · rw [ite_eq_left (by omega)]; omega
  · rw [ite_eq_right (by omega)]; omega

private theorem intCast_signedPermToMirroredHom_mid_upper {m : ℕ} (w : SignedPerm (m + 1)) :
    ((signedPermToMirroredHom (m + 1) w ⟨m + 1, by omega⟩ : ℕ) : ℤ) =
      mirroredValOfSigned (m + 1) (-w.signedVal 0) := by
  rw [show (⟨m + 1, by omega⟩ : Fin (2 * (m + 1))) = (⟨m, by omega⟩ : Fin (2 * (m + 1))).rev from
    Fin.ext (by simp; omega), signedPermToMirroredHom_rev, Fin.val_rev]
  have hlt := (signedPermToMirroredHom (m + 1) w ⟨m, by omega⟩).isLt
  have hlow := intCast_signedPermToMirroredHom_lower w ⟨m, by omega⟩
  rw [show (⟨m, by omega⟩ : Fin (m + 1)).rev = 0 from Fin.ext (by simp)] at hlow
  have hsub : ((2 * (m + 1) -
      ((signedPermToMirroredHom (m + 1) w ⟨m, by omega⟩ : ℕ) + 1) : ℕ) : ℤ) =
      2 * ((m : ℤ) + 1) - 1 - ((signedPermToMirroredHom (m + 1) w ⟨m, by omega⟩ : ℕ) : ℤ) := by
    omega
  rw [hsub, hlow]; dsimp only [mirroredValOfSigned]; have := w.signedVal_ne_zero 0
  split_ifs <;> omega

/-- Right-descent characterization for the fork reflection `1` on `mirroredTypeDCoxeterSystem`. -/
theorem isRightDescent_mirroredTypeD_one_iff {m : ℕ} (τ : mirroredTypeDSubgroup (m + 2)) :
    (mirroredTypeDCoxeterSystem (m + 2)).IsRightDescent τ ⟨1, by simp⟩ ↔
      τ.1 ⟨m + 2, by omega⟩ < τ.1 ⟨m, by omega⟩ := by
  obtain ⟨w, rfl⟩ := (typeDSubgroupToMirroredMulEquiv (m + 2)).surjective τ
  rw [mirroredTypeDCoxeterSystem, CoxeterSystem.IsRightDescent, CoxeterSystem.map_simple,
    ← map_mul, CoxeterSystem.length_map, CoxeterSystem.length_map, ← CoxeterSystem.IsRightDescent,
    isRightDescent_typeDCoxeterSystem_one_iff, typeDSubgroupToMirroredMulEquiv_val,
    Fin.lt_def, ← Int.ofNat_lt, intCast_signedPermToMirroredHom_mid_upper w.1]
  have hlow := intCast_signedPermToMirroredHom_lower w.1 ⟨m, by omega⟩
  have hrev_m : (⟨m, by omega⟩ : Fin (m + 2)).rev = 1 :=
    Fin.ext (by rw [Fin.val_rev]; change m + 2 - (m + 1) = 1; omega)
  rw [hrev_m] at hlow
  rw [hlow]; dsimp only [mirroredValOfSigned]
  have := w.1.signedVal_ne_zero 0; have := w.1.signedVal_ne_zero 1; split_ifs <;> omega

private theorem isRightDescent_mirroredTypeD_swap_iff {m : ℕ} (τ : mirroredTypeDSubgroup (m + 2))
    (a : Fin (m + 1)) :
    (mirroredTypeDCoxeterSystem (m + 2)).IsRightDescent τ
        (if (a : ℕ) = m then ⟨0, by simp⟩
          else ⟨m + 1 - a.val, by have := typeDNumGen_eq_self (n := m + 2) (by omega); omega⟩) ↔
      τ.1 ⟨a.val + 1, by omega⟩ < τ.1 ⟨a.val, by omega⟩ := by
  obtain ⟨w, rfl⟩ := (typeDSubgroupToMirroredMulEquiv (m + 2)).surjective τ
  rw [mirroredTypeDCoxeterSystem, CoxeterSystem.IsRightDescent, CoxeterSystem.map_simple,
    ← map_mul, CoxeterSystem.length_map, CoxeterSystem.length_map, ← CoxeterSystem.IsRightDescent]
  have hrhs : ((typeDSubgroupToMirroredMulEquiv (m + 2) w).1 ⟨a.val + 1, by omega⟩ <
      (typeDSubgroupToMirroredMulEquiv (m + 2) w).1 ⟨a.val, by omega⟩) ↔
      w.1.signedVal (⟨a.val, by omega⟩ : Fin (m + 2)).rev <
        w.1.signedVal (⟨a.val + 1, by omega⟩ : Fin (m + 2)).rev := by
    rw [typeDSubgroupToMirroredMulEquiv_val, Fin.lt_def, ← Int.ofNat_lt,
      intCast_signedPermToMirroredHom_lower w.1 ⟨a.val + 1, by omega⟩,
      intCast_signedPermToMirroredHom_lower w.1 ⟨a.val, by omega⟩]
    dsimp only [mirroredValOfSigned]
    have := w.1.signedVal_ne_zero (⟨a.val + 1, by omega⟩ : Fin (m + 2)).rev
    have := w.1.signedVal_ne_zero (⟨a.val, by omega⟩ : Fin (m + 2)).rev
    split_ifs <;> omega
  rw [hrhs]; have hnum := typeDNumGen_eq_self (n := m + 2) (by omega)
  by_cases ham : (a : ℕ) = m
  · rw [ite_eq_left ham, isRightDescent_typeDCoxeterSystem_zero_iff,
      show (⟨a.val + 1, by omega⟩ : Fin (m + 2)).rev = 0 from Fin.ext (by simp; omega),
      show (⟨a.val, by omega⟩ : Fin (m + 2)).rev = 1 from Fin.ext (by simp; omega)]
  · rw [ite_eq_right ham]; let k : Fin m := ⟨m - 1 - a.val, by omega⟩
    have hidx : (⟨m + 1 - a.val, by omega⟩ : Fin (typeDNumGen (m + 2))) =
        ⟨k.val + 2, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
    rw [hidx, isRightDescent_typeDCoxeterSystem_add_two_iff,
      show (⟨a.val + 1, by omega⟩ : Fin (m + 2)).rev = ⟨k.val + 1, by omega⟩ from
        Fin.ext (by dsimp only [k]; simp; omega),
      show (⟨a.val, by omega⟩ : Fin (m + 2)).rev = ⟨k.val + 2, by omega⟩ from
        Fin.ext (by dsimp only [k]; simp; omega)]

/-- Sharp right-weak cover characterization on `mirroredTypeDSubgroup n` for `2 ≤ n` via the fork
reflection `s_n (s_{n-1} s_{n+1}) s_n` and mirrored transposition pairs `s_i s_{2n - i}`. -/
theorem covBy_mirroredTypeD_iff {n : ℕ} (hn : 2 ≤ n) (σ τ : mirroredTypeDSubgroup n) :
    CovBy (RightWeak.ofElem (cs := mirroredTypeDCoxeterSystem n) σ) (RightWeak.ofElem τ) ↔
      (τ.1 = σ.1 * (Equiv.swap ⟨n - 1, by omega⟩ ⟨n, by omega⟩ *
            (Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ *
              Equiv.swap ⟨n, by omega⟩ ⟨n + 1, by omega⟩) *
            Equiv.swap ⟨n - 1, by omega⟩ ⟨n, by omega⟩) ∧
          τ.1 ⟨n, by omega⟩ < τ.1 ⟨n - 2, by omega⟩) ∨
        ∃ i : Fin (n - 1),
          τ.1 = σ.1 * (Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ *
              Equiv.swap ⟨2 * n - 2 - i.val, by omega⟩ ⟨2 * n - 1 - i.val, by omega⟩) ∧
            τ.1 ⟨i.val + 1, by omega⟩ < τ.1 ⟨i.val, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hnum := typeDNumGen_eq_self (n := m + 2) (by omega)
  have hcov_desc :
      CovBy (RightWeak.ofElem (cs := mirroredTypeDCoxeterSystem (m + 2)) σ) (RightWeak.ofElem τ) ↔
      ∃ j : Fin (typeDNumGen (m + 2)),
        τ = σ * (mirroredTypeDCoxeterSystem (m + 2)).simple j ∧
        (mirroredTypeDCoxeterSystem (m + 2)).IsRightDescent τ j := by
    rw [(mirroredTypeDCoxeterSystem (m + 2)).covBy_rightWeak_iff]
    refine exists_congr fun j ↦ and_congr_right fun hτ ↦ ?_
    have hσ : τ * (mirroredTypeDCoxeterSystem (m + 2)).simple j = σ := by
      rw [hτ, mul_assoc, (mirroredTypeDCoxeterSystem (m + 2)).simple_mul_simple_self, mul_one]
    rw [CoxeterSystem.isRightDescent_iff, hσ]
  have hswap_gen : ∀ i : Fin (m + 1),
      ((mirroredTypeDCoxeterSystem (m + 2)).simple
        (if (i : ℕ) = m then ⟨0, by simp⟩ else ⟨m + 1 - i.val, by omega⟩)).1 =
      Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ *
        Equiv.swap ⟨2 * (m + 2) - 2 - i.val, by omega⟩ ⟨2 * (m + 2) - 1 - i.val, by omega⟩ := by
    intro i; by_cases him : (i : ℕ) = m
    · rw [ite_eq_left him, mirroredTypeDCoxeterSystem_simple_zero_val]
      have e1 : (⟨m, by omega⟩ : Fin (2 * (m + 2))) = ⟨i.val, by omega⟩ := Fin.ext him.symm
      have e2 : (⟨m + 1, by omega⟩ : Fin (2 * (m + 2))) = ⟨i.val + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have e3 : (⟨m + 2, by omega⟩ : Fin (2 * (m + 2))) = ⟨2 * (m + 2) - 2 - i.val, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have e4 : (⟨m + 3, by omega⟩ : Fin (2 * (m + 2))) = ⟨2 * (m + 2) - 1 - i.val, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [e1, e2, e3, e4]
    · let k : Fin m := ⟨m - 1 - i.val, by omega⟩
      have hk_eq : (⟨m + 1 - i.val, by omega⟩ : Fin (typeDNumGen (m + 2))) =
          ⟨k.val + 2, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
      rw [ite_eq_right him, hk_eq, mirroredTypeDCoxeterSystem_simple_add_two_val]
      have e1 : (⟨m - 1 - k.val, by omega⟩ : Fin (2 * (m + 2))) = ⟨i.val, by omega⟩ :=
        Fin.ext (by dsimp only [k]; omega)
      have e2 : (⟨m - k.val, by omega⟩ : Fin (2 * (m + 2))) = ⟨i.val + 1, by omega⟩ :=
        Fin.ext (by dsimp only [k]; omega)
      have e3 : (⟨m + 3 + k.val, by omega⟩ : Fin (2 * (m + 2))) =
          ⟨2 * (m + 2) - 2 - i.val, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
      have e4 : (⟨m + 4 + k.val, by omega⟩ : Fin (2 * (m + 2))) =
          ⟨2 * (m + 2) - 1 - i.val, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
      rw [e1, e2, e3, e4]
  rw [hcov_desc]; constructor
  · rintro ⟨j, hτ, hdesc⟩
    by_cases hj1 : (j : ℕ) = 1
    · obtain rfl : j = ⟨1, by simp⟩ := Fin.ext hj1; left
      refine ⟨?_, (isRightDescent_mirroredTypeD_one_iff τ).mp hdesc⟩
      have hv := congrArg Subtype.val hτ
      rwa [Subgroup.coe_mul, mirroredTypeDCoxeterSystem_simple_one_val] at hv
    · right; have hj_lt := val_lt_of_typeDNumGen j
      let i : Fin (m + 1) := if hj0 : (j : ℕ) = 0 then ⟨m, by omega⟩ else ⟨m + 1 - j.val, by omega⟩
      have hj_idx : (if (i : ℕ) = m then (⟨0, by simp⟩ : Fin (typeDNumGen (m + 2)))
          else ⟨m + 1 - i.val, by omega⟩) = j := by
        dsimp only [i]; by_cases hj0 : (j : ℕ) = 0
        · simp only [hj0, ↓reduceDIte, ↓reduceIte]; exact Fin.ext hj0.symm
        · simp only [hj0, ↓reduceDIte, show m + 1 - j.val ≠ m by omega, ↓reduceIte]
          exact Fin.ext (by dsimp only; omega)
      refine ⟨⟨i.val, by omega⟩, ?_,
        (isRightDescent_mirroredTypeD_swap_iff τ i).mp (hj_idx.symm ▸ hdesc)⟩
      have hv := congrArg Subtype.val hτ
      rwa [Subgroup.coe_mul, ← hj_idx, hswap_gen i] at hv
  · rintro (⟨hτ_eq, hlt⟩ | ⟨i', hτ_eq, hlt⟩)
    · refine ⟨⟨1, by simp⟩, Subtype.ext ?_, (isRightDescent_mirroredTypeD_one_iff τ).mpr hlt⟩
      rwa [Subgroup.coe_mul, mirroredTypeDCoxeterSystem_simple_one_val]
    · let i : Fin (m + 1) := ⟨i'.val, by omega⟩
      refine ⟨if (i : ℕ) = m then ⟨0, by simp⟩ else ⟨m + 1 - i.val, by omega⟩,
        Subtype.ext ?_, (isRightDescent_mirroredTypeD_swap_iff τ i).mpr hlt⟩
      rwa [Subgroup.coe_mul, hswap_gen i]

/-- On `D_4` (`Equiv.Perm (Fin 8)`), for 1-indexed `i = 2`, the unshifted product
`Equiv.swap 1 2 * Equiv.swap 6 7` ($s_2 s_7$) fails mirror symmetry and does not lie in
`mirroredTypeDSubgroup 4`, whereas the mirrored pair `Equiv.swap 1 2 * Equiv.swap 5 6` ($s_2 s_6$)
lies in `mirroredTypeDSubgroup 4` and covers `1` in `mirroredTypeDCoxeterSystem 4`. -/
theorem not_mem_mirroredTypeDSubgroup_eqFive_counterexample :
    let bad : Equiv.Perm (Fin 8) := Equiv.swap 1 2 * Equiv.swap 6 7
    let good : Equiv.Perm (Fin 8) := Equiv.swap 1 2 * Equiv.swap 5 6
    bad (0 : Fin 8).rev ≠ (bad 0).rev ∧ bad ∉ mirroredTypeDSubgroup 4 ∧
      ∃ hgood : good ∈ mirroredTypeDSubgroup 4,
        CovBy (RightWeak.ofElem (cs := mirroredTypeDCoxeterSystem 4) 1)
          (RightWeak.ofElem ⟨good, hgood⟩) := by
  dsimp only; let good : Equiv.Perm (Fin 8) := Equiv.swap 1 2 * Equiv.swap 5 6
  refine ⟨by decide, fun hmem ↦ ?_, ?_⟩
  · have hrev := (mem_mirroredTypeDSubgroup_iff.mp hmem).1 0; revert hrev; decide
  · have hgood : good ∈ mirroredTypeDSubgroup 4 := by
      rw [mem_mirroredTypeDSubgroup_iff, isEvenMirroredPerm_iff]; decide
    refine ⟨hgood, (covBy_mirroredTypeD_iff (by decide : 2 ≤ 4) 1 ⟨good, hgood⟩).mpr (Or.inr ?_)⟩
    exact ⟨⟨1, by decide⟩, by change good = 1 * good; simp, by change good 2 < good 1; decide⟩

/-- On `D_3` (`Equiv.Perm (Fin 6)`), the central inversion condition `τ.1 3 < τ.1 2` does not
suffice for `σ = τ * (s_3 s_2 s_4 s_3)` to be covered by `τ`: for `τ` corresponding to
`(-2, +3, -1)` (one-line `415263`), `τ` is covered by `σ` instead because `τ.1 1 < τ.1 3`. -/
theorem not_covBy_mirroredTypeD_of_mid_descent_counterexample :
    ∃ σ τ : mirroredTypeDSubgroup 3,
      τ.1 = σ.1 * (Equiv.swap 2 3 * (Equiv.swap 1 2 * Equiv.swap 3 4) * Equiv.swap 2 3) ∧
      τ.1 3 < τ.1 2 ∧
      ¬ CovBy (RightWeak.ofElem (cs := mirroredTypeDCoxeterSystem 3) σ) (RightWeak.ofElem τ) ∧
      CovBy (RightWeak.ofElem (cs := mirroredTypeDCoxeterSystem 3) τ) (RightWeak.ofElem σ) := by
  let wτ : SignedPerm 3 :=
    ⟨Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1, fun k ↦ decide (k = 0 ∨ k = 2)⟩
  have hwτ : wτ ∈ SignedPerm.typeDSubgroup 3 := by decide
  let cs := mirroredTypeDCoxeterSystem 3
  let τ : mirroredTypeDSubgroup 3 := typeDSubgroupToMirroredMulEquiv 3 ⟨wτ, hwτ⟩
  let s1 : mirroredTypeDSubgroup 3 := cs.simple ⟨1, by simp⟩
  let σ : mirroredTypeDSubgroup 3 := τ * s1
  have hτ_val : τ.1 = signedPermToMirroredHom 3 wτ := typeDSubgroupToMirroredMulEquiv_val ⟨wτ, hwτ⟩
  have h3 : ((signedPermToMirroredHom 3 wτ ⟨3, by omega⟩ : ℕ) : ℤ) = 1 :=
    (intCast_signedPermToMirroredHom_mid_upper (m := 2) wτ).trans
      (by decide : mirroredValOfSigned 3 (-wτ.signedVal 0) = 1)
  have h2 : ((signedPermToMirroredHom 3 wτ ⟨2, by omega⟩ : ℕ) : ℤ) = 4 := by
    rw [intCast_signedPermToMirroredHom_lower wτ ⟨2, by omega⟩]; decide
  have h1 : ((signedPermToMirroredHom 3 wτ ⟨1, by omega⟩ : ℕ) : ℤ) = 0 := by
    rw [intCast_signedPermToMirroredHom_lower wτ ⟨1, by omega⟩]; decide
  have hndesc : ¬ cs.IsRightDescent τ ⟨1, by simp⟩ := by
    rw [isRightDescent_mirroredTypeD_one_iff, hτ_val, Fin.lt_def, ← Int.ofNat_lt]
    change ¬ ((signedPermToMirroredHom 3 wτ ⟨3, by omega⟩ : ℕ) : ℤ) <
      ((signedPermToMirroredHom 3 wτ ⟨1, by omega⟩ : ℕ) : ℤ); omega
  refine ⟨σ, τ, ?_, ?_, fun hcov ↦ hndesc ((RightWeak.lt_iff.mp hcov.lt).1.length_lt_of_ne
    (RightWeak.lt_iff.mp hcov.lt).2), ?_⟩
  · have hmul : σ * s1 = τ := by
      dsimp only [σ, s1]; rw [mul_assoc, cs.simple_mul_simple_self, mul_one]
    have hval := congrArg Subtype.val hmul.symm
    rwa [Subgroup.coe_mul, mirroredTypeDCoxeterSystem_simple_one_val 1] at hval
  · rw [hτ_val, Fin.lt_def, ← Int.ofNat_lt]
    change ((signedPermToMirroredHom 3 wτ ⟨3, by omega⟩ : ℕ) : ℤ) <
      ((signedPermToMirroredHom 3 wτ ⟨2, by omega⟩ : ℕ) : ℤ); omega
  · refine cs.covBy_rightWeak_iff.mpr ⟨⟨1, by simp⟩, rfl, ?_⟩
    have hmod := cs.length_mul_mod_two τ s1; rw [cs.length_simple] at hmod
    have hle := cs.length_mul_le τ s1; rw [cs.length_simple] at hle
    rw [CoxeterSystem.IsRightDescent] at hndesc
    change cs.length τ + 1 = cs.length (τ * cs.simple ⟨1, by simp⟩)
    dsimp only [s1] at hmod hle; omega

/-! ### Section 3: Local and Global Boolean Interval Enumeration in `D_n` -/

/-- Local Boolean interval count above `v : SignedPerm.typeDSubgroup n` (`Finset.prod` form). -/
theorem natCard_booleanIntervalsAbove_typeD (n : ℕ) (v : SignedPerm.typeDSubgroup n)
    [Fintype ((typeDCoxeterMatrix n).graph.induce
      {s : Fin (typeDNumGen n) | s ∉ rightDescentSet (typeDCoxeterSystem n) v}).ConnectedComponent]
    [DecidablePred (HasDegThreeVertex ((typeDCoxeterMatrix n).graph.induce
      {s : Fin (typeDNumGen n) | s ∉ rightDescentSet (typeDCoxeterSystem n) v}))] :
    let H := (typeDCoxeterMatrix n).graph.induce
      {s : Fin (typeDNumGen n) | s ∉ rightDescentSet (typeDCoxeterSystem n) v}
    Nat.card {w : SignedPerm.typeDSubgroup n //
        IsBooleanRightWeakInterval (typeDCoxeterSystem n) v w} =
      typeDSeq (degThreeCompCard H) *
        ∏ c ∈ Finset.univ.filter (fun c : H.ConnectedComponent ↦ ¬ HasDegThreeVertex H c),
          Nat.fib (Nat.card c + 2) := by
  dsimp only; rw [natCard_isBooleanRightWeakInterval_above_eq, ← indepTotalCard_def,
    indepTotalCard_induce_typeDCoxeterGraph]

/-- Typeclass-free `finprod` form of `natCard_booleanIntervalsAbove_typeD`. -/
theorem natCard_booleanIntervalsAbove_typeD_finprod (n : ℕ) (v : SignedPerm.typeDSubgroup n) :
    let H := (typeDCoxeterMatrix n).graph.induce
      {s : Fin (typeDNumGen n) | s ∉ rightDescentSet (typeDCoxeterSystem n) v}
    Nat.card {w : SignedPerm.typeDSubgroup n //
        IsBooleanRightWeakInterval (typeDCoxeterSystem n) v w} =
      typeDSeq (degThreeCompCard H) *
        ∏ᶠ (c : H.ConnectedComponent) (_ : ¬ HasDegThreeVertex H c), Nat.fib (Nat.card c + 2) := by
  dsimp only; rw [natCard_isBooleanRightWeakInterval_above_eq, ← indepTotalCard_def,
    indepTotalCard_induce_typeDCoxeterGraph_finprod]

/-- Local Boolean interval count above `π : mirroredTypeDSubgroup n` (`Finset.prod` form). -/
theorem natCard_booleanIntervalsAbove_mirroredTypeD (n : ℕ) (π : mirroredTypeDSubgroup n)
    [Fintype ((typeDCoxeterMatrix n).graph.induce {s : Fin (typeDNumGen n) |
      s ∉ rightDescentSet (mirroredTypeDCoxeterSystem n) π}).ConnectedComponent]
    [DecidablePred (HasDegThreeVertex ((typeDCoxeterMatrix n).graph.induce
      {s : Fin (typeDNumGen n) | s ∉ rightDescentSet (mirroredTypeDCoxeterSystem n) π}))] :
    let H := (typeDCoxeterMatrix n).graph.induce
      {s : Fin (typeDNumGen n) | s ∉ rightDescentSet (mirroredTypeDCoxeterSystem n) π}
    Nat.card {w : mirroredTypeDSubgroup n //
        IsBooleanRightWeakInterval (mirroredTypeDCoxeterSystem n) π w} =
      typeDSeq (degThreeCompCard H) *
        ∏ c ∈ Finset.univ.filter (fun c : H.ConnectedComponent ↦ ¬ HasDegThreeVertex H c),
          Nat.fib (Nat.card c + 2) := by
  dsimp only; rw [natCard_isBooleanRightWeakInterval_above_eq, ← indepTotalCard_def,
    indepTotalCard_induce_typeDCoxeterGraph]

/-- Typeclass-free `finprod` form of `natCard_booleanIntervalsAbove_mirroredTypeD`. -/
theorem natCard_booleanIntervalsAbove_mirroredTypeD_finprod (n : ℕ)
    (π : mirroredTypeDSubgroup n) :
    let H := (typeDCoxeterMatrix n).graph.induce
      {s : Fin (typeDNumGen n) | s ∉ rightDescentSet (mirroredTypeDCoxeterSystem n) π}
    Nat.card {w : mirroredTypeDSubgroup n //
        IsBooleanRightWeakInterval (mirroredTypeDCoxeterSystem n) π w} =
      typeDSeq (degThreeCompCard H) *
        ∏ᶠ (c : H.ConnectedComponent) (_ : ¬ HasDegThreeVertex H c), Nat.fib (Nat.card c + 2) := by
  dsimp only; rw [natCard_isBooleanRightWeakInterval_above_eq, ← indepTotalCard_def,
    indepTotalCard_induce_typeDCoxeterGraph_finprod]

/-- Number of Boolean intervals of rank `k` in the right weak order of `typeDCoxeterSystem n`. -/
noncomputable def typeDRankCount (n k : ℕ) : ℕ :=
  Nat.card {p : SignedPerm.typeDSubgroup n × SignedPerm.typeDSubgroup n //
    IsBooleanRightWeakIntervalOfRank (typeDCoxeterSystem n) k p.1 p.2}

/-- Explicit unfolding of `typeDRankCount`. -/
theorem typeDRankCount_def (n k : ℕ) :
    typeDRankCount n k =
      Nat.card {p : SignedPerm.typeDSubgroup n × SignedPerm.typeDSubgroup n //
        IsBooleanRightWeakIntervalOfRank (typeDCoxeterSystem n) k p.1 p.2} := by rfl

/-- Total number of Boolean intervals in the right weak order of `typeDCoxeterSystem n`. -/
noncomputable def typeDTotalCount (n : ℕ) : ℕ :=
  Nat.card {p : SignedPerm.typeDSubgroup n × SignedPerm.typeDSubgroup n //
    IsBooleanRightWeakInterval (typeDCoxeterSystem n) p.1 p.2}

/-- Explicit unfolding of `typeDTotalCount`. -/
theorem typeDTotalCount_def (n : ℕ) :
    typeDTotalCount n =
      Nat.card {p : SignedPerm.typeDSubgroup n × SignedPerm.typeDSubgroup n //
        IsBooleanRightWeakInterval (typeDCoxeterSystem n) p.1 p.2} := by rfl

/-- Agreement of rank-`k` Boolean interval counts between `mirroredTypeDCoxeterSystem n` and
`typeDCoxeterSystem n`. -/
theorem natCard_booleanRightWeakIntervalOfRank_mirroredTypeD_eq (n k : ℕ) :
    Nat.card {p : mirroredTypeDSubgroup n × mirroredTypeDSubgroup n //
      IsBooleanRightWeakIntervalOfRank (mirroredTypeDCoxeterSystem n) k p.1 p.2} =
      typeDRankCount n k := by
  rw [typeDRankCount_def, mirroredTypeDCoxeterSystem]
  let e := typeDSubgroupToMirroredMulEquiv n
  exact Nat.card_congr
    { toFun := fun p ↦ ⟨(e.symm p.1.1, e.symm p.1.2), by
        have hp := p.2
        rw [← e.apply_symm_apply p.1.1, ← e.apply_symm_apply p.1.2,
          isBooleanRightWeakIntervalOfRank_map_iff] at hp; exact hp⟩
      invFun := fun q ↦ ⟨(e q.1.1, e q.1.2),
        (isBooleanRightWeakIntervalOfRank_map_iff (typeDCoxeterSystem n) e).mpr q.2⟩
      left_inv := fun _ ↦ Subtype.ext (Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _))
      right_inv := fun _ ↦ Subtype.ext (Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _)) }

private theorem typeDRankCount_mul_two_pow (n k : ℕ) :
    typeDRankCount n k * 2 ^ k =
      indepCardOfSize (typeDCoxeterMatrix n).graph k * Nat.card (SignedPerm.typeDSubgroup n) := by
  rw [typeDRankCount_def, indepCardOfSize_def]
  exact natCard_booleanRightWeakIntervalOfRank_mul_two_pow (typeDCoxeterSystem n) k

/-- Exact `ℚ`-valued formula for `typeDRankCount n k` for every `1 ≤ n` and `k : ℕ`. -/
theorem ratCast_typeDRankCount_eq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (typeDRankCount n k : ℚ) =
      (2 : ℚ) ^ ((n : ℤ) - k - 1) * (n.factorial : ℚ) *
        ((combChoose ((n : ℤ) - k) ((k : ℤ) - 2) +
          combChoose ((n : ℤ) - k - 1) ((k : ℤ) - 1) +
          combChoose ((n : ℤ) - k) k : ℕ) : ℚ) := by
  have hmul : (typeDRankCount n k : ℚ) * (2 : ℚ) ^ k =
      ((indepCardOfSize (typeDCoxeterMatrix n).graph k : ℕ) : ℚ) *
        ((2 ^ (n - 1) * n.factorial : ℕ) : ℚ) := by
    have h := typeDRankCount_mul_two_pow n k
    rw [SignedPerm.natCard_typeDSubgroup hn] at h; exact_mod_cast h
  rw [indepCardOfSize_typeDCoxeterGraph_of_one_le hn k] at hmul
  have hzpow : (2 : ℚ) ^ ((n : ℤ) - k - 1) * (2 : ℚ) ^ k = (2 : ℚ) ^ (n - 1) := by
    rw [← zpow_natCast (2 : ℚ) k, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
      ← zpow_natCast (2 : ℚ) (n - 1)]; congr 1; omega
  apply mul_right_cancel₀ (pow_ne_zero k (by norm_num : (2 : ℚ) ≠ 0))
  rw [hmul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← hzpow]; ring

/-- Unpacked `Nat.card` form of `ratCast_typeDRankCount_eq` for `1 ≤ n`. -/
theorem ratCast_natCard_booleanRightWeakIntervalOfRank_typeD {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (Nat.card {p : SignedPerm.typeDSubgroup n × SignedPerm.typeDSubgroup n //
      IsBooleanRightWeakIntervalOfRank (typeDCoxeterSystem n) k p.1 p.2} : ℚ) =
      (2 : ℚ) ^ ((n : ℤ) - k - 1) * (n.factorial : ℚ) *
        ((combChoose ((n : ℤ) - k) ((k : ℤ) - 2) +
          combChoose ((n : ℤ) - k - 1) ((k : ℤ) - 1) +
          combChoose ((n : ℤ) - k) k : ℕ) : ℚ) := by
  rw [← typeDRankCount_def]; exact ratCast_typeDRankCount_eq hn k

/-- Exact `ℕ`-valued formula for `typeDRankCount n k` for `4 ≤ n` and every `k : ℕ`. -/
theorem typeDRankCount_eq_of_four_le {n : ℕ} (hn : 4 ≤ n) (k : ℕ) :
    typeDRankCount n k =
      2 ^ (n - k - 1) * n.factorial *
        (combChoose ((n : ℤ) - k) ((k : ℤ) - 2) +
          combChoose ((n : ℤ) - k - 1) ((k : ℤ) - 1) +
          combChoose ((n : ℤ) - k) k) := by
  have hrat := ratCast_typeDRankCount_eq (by omega : 1 ≤ n) k
  rcases le_or_gt (k + 1) n with hkn | hnk
  · have hpow : (2 : ℚ) ^ ((n : ℤ) - k - 1) = ((2 ^ (n - k - 1) : ℕ) : ℚ) := by
      rw [show (n : ℤ) - k - 1 = ((n - k - 1 : ℕ) : ℤ) by omega, zpow_natCast]; push_cast; rfl
    rw [hpow] at hrat; exact_mod_cast hrat
  · have hc0 : combChoose ((n : ℤ) - k) ((k : ℤ) - 2) +
        combChoose ((n : ℤ) - k - 1) ((k : ℤ) - 1) + combChoose ((n : ℤ) - k) k = 0 := by
      rw [combChoose_of_lt (by omega), combChoose_of_neg_left (by omega),
        combChoose_of_lt (by omega)]
    rw [hc0, mul_zero]; rw [hc0, Nat.cast_zero, mul_zero] at hrat; exact_mod_cast hrat

/-- Unpacked `Nat.card` form of `typeDRankCount_eq_of_four_le`. -/
theorem natCard_booleanRightWeakIntervalOfRank_typeD {n : ℕ} (hn : 4 ≤ n) (k : ℕ) :
    Nat.card {p : SignedPerm.typeDSubgroup n × SignedPerm.typeDSubgroup n //
      IsBooleanRightWeakIntervalOfRank (typeDCoxeterSystem n) k p.1 p.2} =
      2 ^ (n - k - 1) * n.factorial *
        (combChoose ((n : ℤ) - k) ((k : ℤ) - 2) +
          combChoose ((n : ℤ) - k - 1) ((k : ℤ) - 1) +
          combChoose ((n : ℤ) - k) k) := by
  rw [← typeDRankCount_def]; exact typeDRankCount_eq_of_four_le hn k

/-- Mirrored-group counterpart of `natCard_booleanRightWeakIntervalOfRank_typeD` for `4 ≤ n`. -/
theorem natCard_booleanRightWeakIntervalOfRank_mirroredTypeD {n : ℕ} (hn : 4 ≤ n) (k : ℕ) :
    Nat.card {p : mirroredTypeDSubgroup n × mirroredTypeDSubgroup n //
      IsBooleanRightWeakIntervalOfRank (mirroredTypeDCoxeterSystem n) k p.1 p.2} =
      2 ^ (n - k - 1) * n.factorial *
        (combChoose ((n : ℤ) - k) ((k : ℤ) - 2) +
          combChoose ((n : ℤ) - k - 1) ((k : ℤ) - 1) +
          combChoose ((n : ℤ) - k) k) := by
  rw [natCard_booleanRightWeakIntervalOfRank_mirroredTypeD_eq]
  exact typeDRankCount_eq_of_four_le hn k

/-- Pure `Nat.choose` form of `typeDRankCount n k` for `4 ≤ n`, `2 ≤ k`, `k + 1 ≤ n`. -/
theorem typeDRankCount_eq_natChoose {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) (hkn : k + 1 ≤ n) :
    typeDRankCount n k =
      2 ^ (n - k - 1) * n.factorial *
        ((n - k).choose (k - 2) + (n - k - 1).choose (k - 1) + (n - k).choose k) := by
  rw [typeDRankCount_eq_of_four_le hn k, ← indepCardOfSize_typeDCoxeterGraph hn k,
    indepCardOfSize_typeDCoxeterGraph_natChoose hn hk hkn]

/-- Rank-`1` Boolean interval count in `D_n` for `2 ≤ n`: equals `2 ^ (n - 2) * n! * n`. -/
theorem typeDRankCount_one {n : ℕ} (hn : 2 ≤ n) :
    typeDRankCount n 1 = 2 ^ (n - 2) * n.factorial * n := by
  have hrat := ratCast_typeDRankCount_eq (by omega : 1 ≤ n) 1
  have hpow : (2 : ℚ) ^ ((n : ℤ) - (1 : ℕ) - 1) = ((2 ^ (n - 2) : ℕ) : ℚ) := by
    rw [show (n : ℤ) - (1 : ℕ) - 1 = ((n - 2 : ℕ) : ℤ) by omega, zpow_natCast]; push_cast; rfl
  have hcomb : combChoose ((n : ℤ) - (1 : ℕ)) (((1 : ℕ) : ℤ) - 2) +
      combChoose ((n : ℤ) - (1 : ℕ) - 1) (((1 : ℕ) : ℤ) - 1) +
      combChoose ((n : ℤ) - (1 : ℕ)) (1 : ℕ) = n := by
    rw [combChoose_of_neg_right _ (by omega),
      show ((1 : ℕ) : ℤ) - 1 = 0 from rfl, combChoose_zero_right (by omega),
      show ((n : ℤ) - (1 : ℕ)) = ((n - 1 : ℕ) : ℤ) by omega, combChoose_natCast,
      Nat.choose_one_right]; omega
  rw [hpow, hcomb] at hrat; exact_mod_cast hrat

/-- Number of cover relations in the right weak order of `typeDCoxeterSystem n` (`2 ≤ n`). -/
theorem natCard_covBy_typeD {n : ℕ} (hn : 2 ≤ n) :
    Nat.card {p : SignedPerm.typeDSubgroup n × SignedPerm.typeDSubgroup n //
      CovBy (RightWeak.ofElem (cs := typeDCoxeterSystem n) p.1) (RightWeak.ofElem p.2)} =
      2 ^ (n - 2) * n.factorial * n := by
  rw [← Nat.card_congr (booleanRightWeakIntervalOfRankOneEquivCovBy (typeDCoxeterSystem n)),
    ← typeDRankCount_def, typeDRankCount_one hn]

/-- Number of cover relations in the right weak order of `mirroredTypeDCoxeterSystem n`. -/
theorem natCard_covBy_mirroredTypeD {n : ℕ} (hn : 2 ≤ n) :
    Nat.card {p : mirroredTypeDSubgroup n × mirroredTypeDSubgroup n //
      CovBy (RightWeak.ofElem (cs := mirroredTypeDCoxeterSystem n) p.1) (RightWeak.ofElem p.2)} =
      2 ^ (n - 2) * n.factorial * n := by
  rw [← Nat.card_congr (booleanRightWeakIntervalOfRankOneEquivCovBy (mirroredTypeDCoxeterSystem n)),
    natCard_booleanRightWeakIntervalOfRank_mirroredTypeD_eq, typeDRankCount_one hn]

/-- Benchmark values of `typeDRankCount n 2` for `1 ≤ n ≤ 5` (`0, 1, 6, 144, 2880`). -/
theorem typeDRankCount_two_small :
    typeDRankCount 1 2 = 0 ∧ typeDRankCount 2 2 = 1 ∧ typeDRankCount 3 2 = 6 ∧
      typeDRankCount 4 2 = 144 ∧ typeDRankCount 5 2 = 2880 := by
  have h (n : ℕ) (hn : 1 ≤ n) := ratCast_typeDRankCount_eq hn 2
  have h1 := h 1 le_rfl; norm_num [combChoose_def] at h1
  have h2 := h 2 (by decide); norm_num [combChoose_def] at h2
  have h3 := h 3 (by decide); norm_num [combChoose_def] at h3
  have h4 := h 4 (by decide); norm_num [combChoose_def] at h4
  have h5 := h 5 (by decide); norm_num [combChoose_def] at h5
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3,
    by exact_mod_cast h4, by exact_mod_cast h5⟩

/-! ### Section 4: Exponential Generating Functions for Boolean Intervals in `D_n` -/

private theorem typeDRankCount_eq_zero_of_gt {n k : ℕ} (h : n < k) :
    typeDRankCount n k = 0 := by
  have hmul := typeDRankCount_mul_two_pow n k
  have hle : typeDNumGen n ≤ n := by
    rcases nat_zero_or_one_or_add_two n with rfl | rfl | ⟨m, rfl⟩ <;>
      [simp; simp; rw [typeDNumGen_eq_self (by omega)]]
  have hi0 : indepCardOfSize (typeDCoxeterMatrix n).graph k = 0 :=
    indepCardOfSize_of_card_lt _ (by rw [Fintype.card_fin]; omega)
  rw [hi0, zero_mul, mul_eq_zero] at hmul; exact hmul.resolve_right (by positivity)

private theorem typeDRankCount_zero_left (k : ℕ) :
    typeDRankCount 0 k = if k = 0 then 1 else 0 := by
  rcases k with _ | k
  · have hmul := typeDRankCount_mul_two_pow 0 0
    have : Subsingleton (SignedPerm.typeDSubgroup 0) :=
      ⟨fun a b ↦ Subtype.ext (SignedPerm.ext (Equiv.Perm.ext fun i ↦ i.elim0)
        (funext fun i ↦ i.elim0))⟩
    rw [indepCardOfSize_zero, one_mul, pow_zero, mul_one, Nat.card_eq_fintype_card] at hmul
    rw [hmul]; exact Fintype.card_ofSubsingleton ⟨1, one_mem _⟩
  · exact typeDRankCount_eq_zero_of_gt (Nat.succ_pos k)

private theorem typeDRankCount_one_left (k : ℕ) :
    typeDRankCount 1 k = if k = 0 then 1 else 0 := by
  rcases k with _ | _ | k
  · have hmul := typeDRankCount_mul_two_pow 1 0
    rw [indepCardOfSize_zero, one_mul, pow_zero, mul_one,
      SignedPerm.natCard_typeDSubgroup (by decide)] at hmul; simpa using hmul
  · have hmul := typeDRankCount_mul_two_pow 1 1
    rw [indepCardOfSize_of_card_lt _ (by rw [Fintype.card_fin, typeDNumGen_one]; decide),
      zero_mul, pow_one, mul_eq_zero] at hmul
    exact hmul.resolve_right (by decide)
  · exact typeDRankCount_eq_zero_of_gt (by omega)

private theorem typeDRankCount_two_left (k : ℕ) :
    typeDRankCount 2 k = if k = 0 then 4 else if k = 1 then 4 else if k = 2 then 1 else 0 := by
  rcases k with _ | _ | _ | k
  · have h := ratCast_typeDRankCount_eq (by decide : 1 ≤ 2) 0
    norm_num [combChoose_def] at h; simpa using (by exact_mod_cast h : typeDRankCount 2 0 = 4)
  · simpa using typeDRankCount_one (by decide : 2 ≤ 2)
  · exact typeDRankCount_two_small.2.1
  · simpa using typeDRankCount_eq_zero_of_gt (n := 2) (k := k + 3) (by omega)

private theorem indepCardOfSize_typeDCoxeterGraph_rec (m r : ℕ) :
    indepCardOfSize (typeDCoxeterMatrix (m + 3)).graph (r + 1) =
      indepCardOfSize (typeDCoxeterMatrix (m + 2)).graph (r + 1) +
        indepCardOfSize (typeDCoxeterMatrix (m + 1)).graph r := by
  rw [indepCardOfSize_typeDCoxeterGraph_of_one_le (by omega) (r + 1),
    indepCardOfSize_typeDCoxeterGraph_of_one_le (by omega) (r + 1),
    indepCardOfSize_typeDCoxeterGraph_of_one_le (by omega) r]
  have hA : combChoose (((m + 1 : ℕ) : ℤ) - r) ((r : ℤ) - 2) +
      combChoose (((m + 2 : ℕ) : ℤ) - (r + 1 : ℕ)) (((r + 1 : ℕ) : ℤ) - 2) =
      combChoose (((m + 3 : ℕ) : ℤ) - (r + 1 : ℕ)) (((r + 1 : ℕ) : ℤ) - 2) := by
    rcases r with _ | _ | r
    · rw [combChoose_of_neg_right _ (by decide), combChoose_of_neg_right _ (by decide),
        combChoose_of_neg_right _ (by decide)]
    · rw [combChoose_of_neg_right _ (by decide), show ((0 + 1 + 1 : ℕ) : ℤ) - 2 = 0 from rfl,
        combChoose_zero_right (by push_cast; omega),
        combChoose_zero_right (by push_cast; omega), zero_add]
    · have hp := combChoose_add_one_eq (((m + 3 : ℕ) : ℤ) - (r + 3 : ℕ))
        (r := ((r + 3 : ℕ) : ℤ) - 2) (by push_cast; omega)
      have e1 : (((m + 1 : ℕ) : ℤ) - (r + 2 : ℕ)) = (((m + 3 : ℕ) : ℤ) - (r + 3 : ℕ)) - 1 := by
        push_cast; ring
      have e2 : (((r + 2 : ℕ) : ℤ) - 2) = (((r + 3 : ℕ) : ℤ) - 2) - 1 := by push_cast; ring
      have e3 : (((m + 2 : ℕ) : ℤ) - (r + 3 : ℕ)) = (((m + 3 : ℕ) : ℤ) - (r + 3 : ℕ)) - 1 := by
        push_cast; ring
      rwa [e1, e2, e3]
  have hB : combChoose (((m + 1 : ℕ) : ℤ) - r - 1) ((r : ℤ) - 1) +
      combChoose (((m + 2 : ℕ) : ℤ) - (r + 1 : ℕ) - 1) (((r + 1 : ℕ) : ℤ) - 1) =
      combChoose (((m + 3 : ℕ) : ℤ) - (r + 1 : ℕ) - 1) (((r + 1 : ℕ) : ℤ) - 1) := by
    rcases r with _ | r
    · rw [combChoose_of_neg_right _ (by decide), show ((0 + 1 : ℕ) : ℤ) - 1 = 0 from rfl,
        combChoose_zero_right (by push_cast; omega),
        combChoose_zero_right (by push_cast; omega), zero_add]
    · have hp := combChoose_add_one_eq (((m + 3 : ℕ) : ℤ) - (r + 2 : ℕ) - 1)
        (r := ((r + 2 : ℕ) : ℤ) - 1) (by push_cast; omega)
      have e1 : (((m + 1 : ℕ) : ℤ) - (r + 1 : ℕ) - 1) =
          (((m + 3 : ℕ) : ℤ) - (r + 2 : ℕ) - 1) - 1 := by push_cast; ring
      have e2 : (((r + 1 : ℕ) : ℤ) - 1) = (((r + 2 : ℕ) : ℤ) - 1) - 1 := by push_cast; ring
      have e3 : (((m + 2 : ℕ) : ℤ) - (r + 2 : ℕ) - 1) =
          (((m + 3 : ℕ) : ℤ) - (r + 2 : ℕ) - 1) - 1 := by push_cast; ring
      rwa [e1, e2, e3]
  have hC : combChoose (((m + 1 : ℕ) : ℤ) - r) r +
      combChoose (((m + 2 : ℕ) : ℤ) - (r + 1 : ℕ)) (r + 1 : ℕ) =
      combChoose (((m + 3 : ℕ) : ℤ) - (r + 1 : ℕ)) (r + 1 : ℕ) := by
    have hp := combChoose_add_one_eq (((m + 3 : ℕ) : ℤ) - (r + 1 : ℕ))
      (r := ((r + 1 : ℕ) : ℤ)) (by push_cast; omega)
    have e1 : (((m + 1 : ℕ) : ℤ) - r) = (((m + 3 : ℕ) : ℤ) - (r + 1 : ℕ)) - 1 := by push_cast; ring
    have e2 : (r : ℤ) = ((r + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
    have e3 : (((m + 2 : ℕ) : ℤ) - (r + 1 : ℕ)) = (((m + 3 : ℕ) : ℤ) - (r + 1 : ℕ)) - 1 := by
      push_cast; ring
    rwa [e1, e2, e3]
  omega

/-- Two-term recurrence for `typeDRankCount` when `3 ≤ n` and `1 ≤ k`. -/
theorem typeDRankCount_rec {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    typeDRankCount n k =
      2 * n * typeDRankCount (n - 1) k + 2 * n * (n - 1) * typeDRankCount (n - 2) (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  change typeDRankCount (m + 3) (r + 1) = 2 * (m + 3) * typeDRankCount (m + 2) (r + 1) +
    2 * (m + 3) * (m + 2) * typeDRankCount (m + 1) r
  have hmul1 := typeDRankCount_mul_two_pow (m + 3) (r + 1)
  have hmul2 := typeDRankCount_mul_two_pow (m + 2) (r + 1)
  have hmul3 := typeDRankCount_mul_two_pow (m + 1) r
  rw [SignedPerm.natCard_typeDSubgroup (by omega),
    indepCardOfSize_typeDCoxeterGraph_rec m r] at hmul1
  rw [SignedPerm.natCard_typeDSubgroup (by omega)] at hmul2 hmul3
  have hcomb : (2 * (m + 3) * typeDRankCount (m + 2) (r + 1) +
      2 * (m + 3) * (m + 2) * typeDRankCount (m + 1) r) * 2 ^ (r + 1) =
      typeDRankCount (m + 3) (r + 1) * 2 ^ (r + 1) := by
    calc (2 * (m + 3) * typeDRankCount (m + 2) (r + 1) +
            2 * (m + 3) * (m + 2) * typeDRankCount (m + 1) r) * 2 ^ (r + 1)
        = 2 * (m + 3) * (typeDRankCount (m + 2) (r + 1) * 2 ^ (r + 1)) +
            (m + 3) * (m + 2) * 4 * (typeDRankCount (m + 1) r * 2 ^ r) := by rw [pow_succ 2 r]; ring
      _ = (indepCardOfSize (typeDCoxeterMatrix (m + 2)).graph (r + 1) +
            indepCardOfSize (typeDCoxeterMatrix (m + 1)).graph r) *
              (2 ^ (m + 3 - 1) * (m + 3).factorial) := by
          rw [hmul2, hmul3]
          simp only [Nat.add_sub_cancel, show m + 3 - 1 = m + 2 from rfl,
            show m + 2 - 1 = m + 1 from rfl]
          rw [Nat.factorial_succ (m + 2), Nat.factorial_succ (m + 1), pow_succ 2 (m + 1),
            pow_succ 2 m]; ring
      _ = typeDRankCount (m + 3) (r + 1) * 2 ^ (r + 1) := hmul1.symm
  exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ (r + 1)) hcomb.symm

private theorem egf_rec_cancel (r : ℕ) (c2 c1 c0 : ℚ)
    (h : c2 = 2 * ((r + 3 : ℕ) : ℚ) * c1 + 2 * ((r + 3 : ℕ) : ℚ) * ((r + 2 : ℕ) : ℚ) * c0) :
    c2 / ((r + 3).factorial : ℚ) - 2 * (c1 / ((r + 2).factorial : ℚ)) -
      2 * (c0 / ((r + 1).factorial : ℚ)) = 0 := by
  have hfac3 : ((r + 3).factorial : ℚ) =
      ((r + 3 : ℕ) : ℚ) * (((r + 2 : ℕ) : ℚ) * ((r + 1).factorial : ℚ)) := by
    rw [Nat.factorial_succ (r + 2), Nat.factorial_succ (r + 1)]; push_cast; ring
  have hfac2 : ((r + 2).factorial : ℚ) = ((r + 2 : ℕ) : ℚ) * ((r + 1).factorial : ℚ) := by
    exact_mod_cast Nat.factorial_succ (r + 1)
  have h1_ne : ((r + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2_ne : ((r + 2 : ℕ) : ℚ) ≠ 0 := by positivity
  have h3_ne : ((r + 3 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [h, hfac3, hfac2]; field_simp [h1_ne, h2_ne, h3_ne]; ring

/-- Bivariate exponential generating function for `typeDRankCount` in `MvPowerSeries (Fin 2) ℚ`. -/
noncomputable def typeDRankEGF : MvPowerSeries (Fin 2) ℚ :=
  fun m ↦ (typeDRankCount (m 0) (m 1) : ℚ) / ((m 0).factorial : ℚ)

/-- Explicit unfolding of `typeDRankEGF`. -/
theorem typeDRankEGF_def :
    typeDRankEGF = fun m ↦ (typeDRankCount (m 0) (m 1) : ℚ) / ((m 0).factorial : ℚ) := by rfl

/-- Coefficient evaluation of `typeDRankEGF`. -/
@[simp] theorem coeff_typeDRankEGF (m : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff m typeDRankEGF =
      (typeDRankCount (m 0) (m 1) : ℚ) / ((m 0).factorial : ℚ) := by rfl

/-- Closed rational form of the bivariate exponential generating function `typeDRankEGF`. -/
theorem typeDRankEGF_eq :
    typeDRankEGF =
      (1 / 2 : ℚ) •
        ((2 * MvPowerSeries.X 0 +
            (4 * MvPowerSeries.X 1 + MvPowerSeries.X 1 ^ 2) * MvPowerSeries.X 0 ^ 2) *
          (1 - 2 * MvPowerSeries.X 0 - 2 * MvPowerSeries.X 1 * MvPowerSeries.X 0 ^ 2)⁻¹) + 1 := by
  let Q : MvPowerSeries (Fin 2) ℚ :=
    1 - 2 * MvPowerSeries.X 0 - 2 * MvPowerSeries.X 1 * MvPowerSeries.X 0 ^ 2
  let N : MvPowerSeries (Fin 2) ℚ :=
    2 * MvPowerSeries.X 0 +
      (4 * MvPowerSeries.X 1 + MvPowerSeries.X 1 ^ 2) * MvPowerSeries.X 0 ^ 2
  let G : MvPowerSeries (Fin 2) ℚ := typeDRankEGF - 1
  have hQ0 : MvPowerSeries.constantCoeff Q ≠ 0 := by simp [Q]
  suffices hmul : G * Q = (1 / 2 : ℚ) • N by
    have hinv : G = ((1 / 2 : ℚ) • N) * Q⁻¹ := (MvPowerSeries.eq_mul_inv_iff_mul_eq hQ0).mpr hmul
    rw [smul_mul_assoc] at hinv; exact eq_add_of_sub_eq hinv
  have hfeq : ∀ {d m : Fin 2 →₀ ℕ}, m = d ↔ m 0 = d 0 ∧ m 1 = d 1 := fun {d m} ↦ by
    rw [Finsupp.ext_iff, Fin.forall_fin_two]
  have hfle : ∀ {d m : Fin 2 →₀ ℕ}, d ≤ m ↔ d 0 ≤ m 0 ∧ d 1 ≤ m 1 := fun {d m} ↦ by
    rw [Finsupp.le_def, Fin.forall_fin_two]
  have hX0 : (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℚ) =
      MvPowerSeries.monomial (Finsupp.single 0 1) 1 := rfl
  have hX10 : (MvPowerSeries.X (1 : Fin 2) * MvPowerSeries.X 0 ^ 2 : MvPowerSeries (Fin 2) ℚ) =
      MvPowerSeries.monomial (Finsupp.single 1 1 + Finsupp.single 0 2) 1 := by
    rw [MvPowerSeries.X_def, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, one_mul]
  have hX120 : (MvPowerSeries.X (1 : Fin 2) ^ 2 * MvPowerSeries.X 0 ^ 2 :
      MvPowerSeries (Fin 2) ℚ) =
      MvPowerSeries.monomial (Finsupp.single 1 2 + Finsupp.single 0 2) 1 := by
    rw [MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial,
      one_mul]
  let g : ℕ → ℕ → ℚ := fun n k ↦ if n = 0 then 0 else (typeDRankCount n k : ℚ) / (n.factorial : ℚ)
  have hcoeffG : ∀ m : Fin 2 →₀ ℕ, MvPowerSeries.coeff m G = g (m 0) (m 1) := fun m ↦ by
    rw [map_sub, coeff_typeDRankEGF, MvPowerSeries.coeff_one]; dsimp only [g]
    simp only [hfeq, Finsupp.coe_zero, Pi.zero_apply]
    rcases eq_or_ne (m 0) 0 with hm0 | hm0
    · rw [hm0, ite_eq_left rfl, typeDRankCount_zero_left]
      by_cases hm1 : m 1 = 0 <;> simp [hm1]
    · simp [hm0]
  ext m
  have hexpand : G * Q = G - MvPowerSeries.C 2 * (G * MvPowerSeries.X 0) -
      MvPowerSeries.C 2 * (G * (MvPowerSeries.X 1 * MvPowerSeries.X 0 ^ 2)) := by
    simp only [Q, map_ofNat]; ring
  have hN_exp : N = MvPowerSeries.C 2 * MvPowerSeries.monomial (Finsupp.single 0 1) 1 +
      MvPowerSeries.C 4 * MvPowerSeries.monomial (Finsupp.single 1 1 + Finsupp.single 0 2) 1 +
      MvPowerSeries.monomial (Finsupp.single 1 2 + Finsupp.single 0 2) 1 := by
    simp only [N, map_ofNat]; rw [← hX120, ← hX10, ← hX0]; ring
  rw [hexpand, map_sub, map_sub, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul,
    MvPowerSeries.coeff_smul, hN_exp, map_add, map_add, MvPowerSeries.coeff_C_mul,
    MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_monomial,
    MvPowerSeries.coeff_monomial, hX10, hX0, MvPowerSeries.coeff_mul_monomial,
    MvPowerSeries.coeff_mul_monomial]
  simp only [hfeq, hfle, hcoeffG, Finsupp.tsub_apply, Finsupp.coe_add, Pi.add_apply,
    Finsupp.single_apply, Fin.isValue, ↓reduceIte, show ¬ ((1 : Fin 2) = 0) by decide,
    show ¬ ((0 : Fin 2) = 1) by decide, add_zero, zero_add, mul_one]
  dsimp only [g]
  rcases m 0 with _ | _ | _ | r
  · simp
  · rw [show 0 + 1 = 1 from rfl]
    by_cases hm1 : m 1 = 0 <;> simp [hm1, typeDRankCount_one_left]
  · rw [show 0 + 1 + 1 = 2 from rfl]
    rcases m 1 with _ | _ | _ | k <;>
      simp [typeDRankCount_two_left, typeDRankCount_one_left, Nat.factorial] <;> norm_num
  · simp only [show 1 ≤ r + 3 by omega, show 2 ≤ r + 3 by omega, true_and, ↓reduceIte,
      show r + 3 - 1 = r + 2 from rfl, show r + 3 - 2 = r + 1 from rfl,
      show ¬ (r + 3 = 0) by omega, show ¬ (r + 2 = 0) by omega, show ¬ (r + 1 = 0) by omega,
      show ¬ (r + 3 = 1) by omega, show ¬ (r + 3 = 2) by omega, false_and, mul_zero, add_zero]
    rcases m 1 with _ | k
    · simp only [le_refl, tsub_zero, show ¬ (1 ≤ 0) by decide, ↓reduceIte, mul_zero]
      have hrec0 : ((typeDRankCount (r + 3) 0 : ℕ) : ℚ) =
          2 * ((r + 3 : ℕ) : ℚ) * (typeDRankCount (r + 2) 0 : ℚ) +
            2 * ((r + 3 : ℕ) : ℚ) * ((r + 2 : ℕ) : ℚ) * 0 := by
        have hz : ∀ n, 1 ≤ n → typeDRankCount n 0 = 2 ^ (n - 1) * n.factorial := fun n hn ↦ by
          have hm := typeDRankCount_mul_two_pow n 0
          rwa [indepCardOfSize_zero, one_mul, pow_zero, mul_one,
            SignedPerm.natCard_typeDSubgroup hn] at hm
        rw [mul_zero, add_zero, hz (r + 3) (by omega), hz (r + 2) (by omega),
          show r + 3 - 1 = r + 2 from rfl, show r + 2 - 1 = r + 1 from rfl,
          Nat.factorial_succ (r + 2), pow_succ 2 (r + 1)]; push_cast; ring
      have hc := egf_rec_cancel r (typeDRankCount (r + 3) 0) (typeDRankCount (r + 2) 0) 0 hrec0
      simpa using hc
    · simp only [show 1 ≤ k + 1 by omega, ↓reduceIte, Nat.add_sub_cancel, tsub_zero]
      refine egf_rec_cancel r (typeDRankCount (r + 3) (k + 1)) (typeDRankCount (r + 2) (k + 1))
        (typeDRankCount (r + 1) k) ?_
      have h := typeDRankCount_rec (n := r + 3) (k := k + 1) (by omega) (by omega)
      exact_mod_cast h

/-- `MvPowerSeries.C`-multiplied form of `typeDRankEGF_eq`. -/
theorem typeDRankEGF_eq_C_mul :
    typeDRankEGF =
      MvPowerSeries.C (1 / 2 : ℚ) *
        ((2 * MvPowerSeries.X 0 +
            (4 * MvPowerSeries.X 1 + MvPowerSeries.X 1 ^ 2) * MvPowerSeries.X 0 ^ 2) *
          (1 - 2 * MvPowerSeries.X 0 - 2 * MvPowerSeries.X 1 * MvPowerSeries.X 0 ^ 2)⁻¹) + 1 := by
  rw [← MvPowerSeries.smul_eq_C_mul, typeDRankEGF_eq]

/-- Decomposition of `typeDTotalCount n` as the sum of `typeDRankCount n k` over `0 ≤ k ≤ n`. -/
theorem typeDTotalCount_eq_sum_range (n : ℕ) :
    typeDTotalCount n = ∑ k ∈ Finset.range (n + 1), typeDRankCount n k := by
  classical
  let cs := typeDCoxeterSystem n
  have hrank_le : ∀ {p : SignedPerm.typeDSubgroup n × SignedPerm.typeDSubgroup n} {k : ℕ},
      IsBooleanRightWeakIntervalOfRank cs k p.1 p.2 → k < n + 1 := fun {p k} hk ↦ by
    obtain ⟨_, J, _, hcard, _⟩ := (isBooleanRightWeakIntervalOfRank_iff_exists_indepProd cs).mp hk
    have hJ : J.card ≤ Fintype.card (Fin (typeDNumGen n)) := Finset.card_le_univ J
    have hgen : typeDNumGen n ≤ n := by
      rcases nat_zero_or_one_or_add_two n with rfl | rfl | ⟨m, rfl⟩ <;>
        [simp; simp; rw [typeDNumGen_eq_self (by omega)]]
    rw [Fintype.card_fin] at hJ; omega
  let e : {p : SignedPerm.typeDSubgroup n × SignedPerm.typeDSubgroup n //
        IsBooleanRightWeakInterval cs p.1 p.2} ≃
      Σ k : Fin (n + 1), {p : SignedPerm.typeDSubgroup n × SignedPerm.typeDSubgroup n //
        IsBooleanRightWeakIntervalOfRank cs k.1 p.1 p.2} :=
    { toFun := fun ⟨p, hp⟩ ↦
        let k := cs.length p.2 - cs.length p.1
        have hk : IsBooleanRightWeakIntervalOfRank cs k p.1 p.2 := by
          obtain ⟨k', hk'⟩ := (isBooleanRightWeakInterval_iff cs).mp hp
          have heq : k' = k := by have := hk'.length_eq_add; omega
          exact heq ▸ hk'
        ⟨⟨k, hrank_le hk⟩, ⟨p, hk⟩⟩
      invFun := fun ⟨k, ⟨p, hk⟩⟩ ↦ ⟨p, (isBooleanRightWeakInterval_iff cs).mpr ⟨k.1, hk⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨kval, hk_lt⟩, ⟨p, hk⟩⟩ ↦ by
        have hkeq : cs.length p.2 - cs.length p.1 = kval := by
          have hlen : cs.length p.1 + kval = cs.length p.2 := hk.length_eq_add
          omega
        revert hk_lt hk; rw [← hkeq]; intro _ _; rfl }
  rw [typeDTotalCount_def, Nat.card_congr e]
  let _ := fun k : Fin (n + 1) ↦ Fintype.ofFinite
    {p : SignedPerm.typeDSubgroup n × SignedPerm.typeDSubgroup n //
      IsBooleanRightWeakIntervalOfRank cs k.1 p.1 p.2}
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ ↦ (Nat.card_eq_fintype_card.symm)

private theorem typeDTotalCount_rec (m : ℕ) :
    typeDTotalCount (m + 3) =
      2 * (m + 3) * typeDTotalCount (m + 2) +
        2 * (m + 3) * (m + 2) * typeDTotalCount (m + 1) := by
  rw [typeDTotalCount_eq_sum_range (m + 3), Finset.sum_range_succ' _ (m + 3)]
  have hsum : ∑ k ∈ Finset.range (m + 3), typeDRankCount (m + 3) (k + 1) =
      2 * (m + 3) * ∑ k ∈ Finset.range (m + 3), typeDRankCount (m + 2) (k + 1) +
        2 * (m + 3) * (m + 2) * ∑ k ∈ Finset.range (m + 3), typeDRankCount (m + 1) k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦
      typeDRankCount_rec (n := m + 3) (k := k + 1) (by omega) (Nat.succ_pos k)
  have h1 : typeDTotalCount (m + 2) =
      (∑ k ∈ Finset.range (m + 3), typeDRankCount (m + 2) (k + 1)) + typeDRankCount (m + 2) 0 := by
    rw [← Finset.sum_range_succ' _ (m + 3), Finset.sum_range_succ _ (m + 3),
      typeDRankCount_eq_zero_of_gt (by omega), add_zero, ← typeDTotalCount_eq_sum_range]
  have h2 : typeDTotalCount (m + 1) = ∑ k ∈ Finset.range (m + 3), typeDRankCount (m + 1) k := by
    rw [typeDTotalCount_eq_sum_range (m + 1), Finset.sum_range_succ _ (m + 2),
      typeDRankCount_eq_zero_of_gt (by omega), add_zero]
  have hz : ∀ n, 1 ≤ n → typeDRankCount n 0 = 2 ^ (n - 1) * n.factorial := fun n hn ↦ by
    have hm := typeDRankCount_mul_two_pow n 0
    rwa [indepCardOfSize_zero, one_mul, pow_zero, mul_one,
      SignedPerm.natCard_typeDSubgroup hn] at hm
  have h0_rec : typeDRankCount (m + 3) 0 = 2 * (m + 3) * typeDRankCount (m + 2) 0 := by
    rw [hz (m + 3) (by omega), hz (m + 2) (by omega), show m + 3 - 1 = m + 2 from rfl,
      show m + 2 - 1 = m + 1 from rfl, pow_succ 2 (m + 1), Nat.factorial_succ (m + 2)]; ring
  rw [hsum, h1, h2, h0_rec]; ring

/-- Univariate exponential generating function for `typeDTotalCount` in `PowerSeries ℚ`. -/
noncomputable def typeDTotalEGF : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (typeDTotalCount n : ℚ) / (n.factorial : ℚ)

/-- Explicit unfolding of `typeDTotalEGF`. -/
theorem typeDTotalEGF_def :
    typeDTotalEGF = PowerSeries.mk fun n ↦ (typeDTotalCount n : ℚ) / (n.factorial : ℚ) := by rfl

/-- Coefficient evaluation of `typeDTotalEGF`. -/
@[simp] theorem coeff_typeDTotalEGF (n : ℕ) :
    PowerSeries.coeff n typeDTotalEGF = (typeDTotalCount n : ℚ) / (n.factorial : ℚ) :=
  PowerSeries.coeff_mk n _

/-- Closed rational form of the univariate exponential generating function `typeDTotalEGF`. -/
theorem typeDTotalEGF_eq :
    typeDTotalEGF =
      (1 / 2 : ℚ) •
        ((2 * PowerSeries.X + 5 * PowerSeries.X ^ 2) *
          (1 - 2 * PowerSeries.X - 2 * PowerSeries.X ^ 2)⁻¹) + 1 := by
  let Q : PowerSeries ℚ := 1 - 2 * PowerSeries.X - 2 * PowerSeries.X ^ 2
  let N : PowerSeries ℚ := 2 * PowerSeries.X + 5 * PowerSeries.X ^ 2
  let H : PowerSeries ℚ := typeDTotalEGF - 1
  have hQ0 : PowerSeries.constantCoeff Q ≠ 0 := by simp [Q]
  suffices hmul : H * Q = (1 / 2 : ℚ) • N by
    have hinv : H = ((1 / 2 : ℚ) • N) * Q⁻¹ := (PowerSeries.eq_mul_inv_iff_mul_eq hQ0).mpr hmul
    rw [smul_mul_assoc] at hinv; exact eq_add_of_sub_eq hinv
  have hc0 : typeDTotalCount 0 = 1 := by
    rw [typeDTotalCount_eq_sum_range 0]; simp [typeDRankCount_zero_left]
  have hc1 : typeDTotalCount 1 = 1 := by
    rw [typeDTotalCount_eq_sum_range 1, Finset.sum_range_succ, Finset.sum_range_one,
      typeDRankCount_one_left, typeDRankCount_one_left]; rfl
  have hc2 : typeDTotalCount 2 = 9 := by
    rw [typeDTotalCount_eq_sum_range 2]; simp [Finset.sum_range_succ, typeDRankCount_two_left]
  have hcoeffH : ∀ n : ℕ, PowerSeries.coeff n H =
      if n = 0 then 0 else (typeDTotalCount n : ℚ) / (n.factorial : ℚ) := fun n ↦ by
    rw [map_sub, coeff_typeDTotalEGF, PowerSeries.coeff_one]; rcases n with _ | n <;> simp [hc0]
  ext n
  have hexp : H * Q = H - 2 * (H * PowerSeries.X) - 2 * (H * PowerSeries.X ^ 2) := by
    dsimp only [Q]; ring
  rw [hexp, map_sub, map_sub, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_smul, map_add, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  rcases n with _ | _ | _ | r
  · simp [hcoeffH]
  · simp [hcoeffH, PowerSeries.coeff_mul_X_pow', hc1]
  · rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_X_pow H 2 0]
    simp [hcoeffH, hc1, hc2, Nat.factorial_two]; norm_num
  · rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_X_pow H 2 (r + 1)]
    simp only [hcoeffH, show ¬ (r + 3 = 0) by omega, show ¬ (r + 2 = 0) by omega,
      show ¬ (r + 1 = 0) by omega, show ¬ (r + 3 = 1) by omega, show ¬ (r + 3 = 2) by omega,
      ↓reduceIte, mul_zero, add_zero, smul_zero]
    refine egf_rec_cancel r (typeDTotalCount (r + 3)) (typeDTotalCount (r + 2))
      (typeDTotalCount (r + 1)) ?_
    have h := typeDTotalCount_rec r; exact_mod_cast h

/-- `PowerSeries.C`-multiplied form of `typeDTotalEGF_eq`. -/
theorem typeDTotalEGF_eq_C_mul :
    typeDTotalEGF =
      PowerSeries.C (1 / 2 : ℚ) *
        ((2 * PowerSeries.X + 5 * PowerSeries.X ^ 2) *
          (1 - 2 * PowerSeries.X - 2 * PowerSeries.X ^ 2)⁻¹) + 1 := by
  rw [← PowerSeries.smul_eq_C_mul, typeDTotalEGF_eq]

end Papers.arxiv_2403_07989
