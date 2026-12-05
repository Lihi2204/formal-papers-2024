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
public import Papers.arxiv_2407_09666.Consequences
public import Papers.arxiv_2407_09666.SpecialCases

import Mathlib.GroupTheory.Perm.Closure

/-!
# Block Subgroups and Permutation Growth

Formalization of the first half of Section 2.2 (`main.tex:313-355`) of Berele, Danchev, and Tenner,
"Two-Term Polynomial Identities" (`arXiv:2407.09666`), under standard Lean axioms:

1. **Corollary `cor:4identities` (`main.tex:316-322`)**: cycles `(0 1 ... σ(0))` and
   `(σ(n-1)+1 ... n)` in `H_{n+1}` and transpositions `(0 1)` and `(n, n+1)` in `H_{n+2}`.
2. **Lemma `lem:2.10` (`main.tex:324-332`)**: `H_{n+2}` contains all permutations of
   `{0, ..., (σ 0).1 + 1}` and of `{(σ (n-1)).1 + 1, ..., n + 1}`.
3. **Subgroups `S(n; a, b)` (`main.tex:336-340`)**: `firstBlockSubgroup`, `lastBlockSubgroup`,
   `blockGenSubgroup`, fullness when `n < a + b`, and properness when `0 < a < n` and `a + b ≤ n`.
4. **Lemmas `lem:2.13` and `lem:increasing n` (`main.tex:342-353`)**: shift of transpositions and
   growth `S(k; a, b) ≤ H_k → S(k + 1; a + 1, b + 1) ≤ H_{k + 1}` (repaired with `k + 1` and
   `a ≠ 1`, `b ≠ 1`).
-/

public section

namespace Papers.arxiv_2407_09666

open Equiv (Perm swap)
open Equiv.Perm (viaEmbedding viaEmbedding_apply viaEmbedding_apply_of_notMem)
open NonUnitalFreeAlgebra (permWord permWord_def)
open FreeSemigroup (lift ofFin lift_ofFin_succ)

/-! ### 1. Corollary `cor:4identities` and Lemma `lem:2.10` -/

section Cor4AndLem210

variable {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

private lemma lift_permWord_eq_of_fun {k : ℕ} (hk : 0 < k) (v : Fin k → A)
    (σ : Perm (Fin k)) :
    lift v (permWord hk σ) = lift (v ∘ σ) (permWord hk 1) := by
  rw [permWord_def, permWord_def]
  have h : ofFin hk (⇑σ) = FreeSemigroup.map (⇑σ) (ofFin hk (⇑(1 : Perm (Fin k)))) := by
    rw [FreeSemigroup.map_ofFin]; rfl
  rw [h]
  exact DFunLike.congr_fun
    (FreeSemigroup.hom_ext (funext fun x ↦ by simp) :
      (lift v).comp (FreeSemigroup.map (⇑σ)) = lift (v ∘ σ)) _

private lemma lift_permWord_comp_finCongr {a b : ℕ} (hab : a = b) (ha : 0 < a) (hb : 0 < b)
    (v : Fin b → A) (τ : Perm (Fin a)) :
    lift (v ∘ finCongr hab) (permWord ha τ) =
      lift v (permWord hb ((finCongr hab).permCongr τ)) := by
  subst hab
  have h1 : (finCongr rfl).permCongr τ = τ := by ext x; simp
  rw [h1]; rfl

/-- Evaluating a word where `v 0` is inserted immediately before `v i.succ` yields the cycle
`Fin.cycleRange ⟨i.1, _⟩` applied to `v`. -/
theorem lift_update_cycleRange {n : ℕ} (hn : 0 < n) (i : Fin n) (hi : i ≠ ⟨0, hn⟩)
    (v : Fin (n + 1) → A) :
    lift (Function.update (v ∘ Fin.succ) i (v 0 * v i.succ)) (permWord hn 1) =
      lift v (permWord (Nat.succ_pos n) (Fin.cycleRange ⟨i.1, by omega⟩)) := by
  have hi0 : 0 < i.1 := by
    by_contra h
    exact hi (Fin.ext (by simp; omega))
  rw [lift_permWord_eq_of_fun (Nat.succ_pos n) v]
  have hcomp_lift : ∀ {k : ℕ} (hk : 0 < k) (f : Fin (k + 1) → A),
      lift f (ofFin hk (⇑(1 : Perm (Fin (k + 1))) ∘ Fin.succ)) =
        lift (f ∘ Fin.succ) (permWord hk 1) := by
    intro k hk f
    rw [permWord_def]
    have hm1 : ofFin hk (⇑(1 : Perm (Fin (k + 1))) ∘ Fin.succ) =
        FreeSemigroup.map Fin.succ (ofFin hk (⇑(1 : Perm (Fin k)))) := by
      rw [FreeSemigroup.map_ofFin]; rfl
    rw [hm1]
    exact DFunLike.congr_fun
      (FreeSemigroup.hom_ext (funext fun x ↦ by simp) :
        (lift f).comp (FreeSemigroup.map Fin.succ) = lift (f ∘ Fin.succ)) _
  have hrec : ∀ (m : ℕ) (hm : 0 < m) (j : Fin m) (hj : 0 < j.1) (w : Fin (m + 1) → A),
      lift (Function.update (w ∘ Fin.succ) j (w 0 * w j.succ)) (permWord hm 1) =
        lift (w ∘ ⇑(Fin.cycleRange ⟨j.1, by omega⟩)) (permWord (Nat.succ_pos m) 1) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      intro j hj w
      rcases eq_or_ne m 0 with rfl | hm0
      · omega
      have hm' : 0 < m := Nat.pos_of_ne_zero hm0
      have hjne : j ≠ 0 := by intro h; subst h; simp at hj
      obtain ⟨j', rfl⟩ : ∃ j' : Fin m, j = j'.succ := ⟨j.pred hjne, (Fin.succ_pred j hjne).symm⟩
      rw [permWord_def, lift_ofFin_succ _ hm', permWord_def, lift_ofFin_succ _ (Nat.succ_pos m)]
      simp only [Equiv.Perm.one_apply, Function.comp_apply]
      have h0 : Fin.cycleRange (⟨j'.succ.1, by omega⟩ : Fin (m + 2)) 0 = 1 := by
        rw [Fin.cycleRange_of_lt (show (0 : Fin (m + 2)).1 < j'.succ.1 by simp)]; rfl
      have hl0 : Function.update (w ∘ Fin.succ) j'.succ (w 0 * w j'.succ.succ) 0 = w 1 := by
        rw [Function.update_of_ne (Fin.succ_ne_zero j').symm]; rfl
      rw [hl0, h0]
      congr 1
      rw [hcomp_lift hm', hcomp_lift (Nat.succ_pos m)]
      rcases eq_or_ne j'.1 0 with hj'0 | hj'ne
      · have hj'eq : j' = ⟨0, hm'⟩ := Fin.ext hj'0
        subst hj'eq
        have h1 : (w ∘ ⇑(Fin.cycleRange (⟨(⟨0, hm'⟩ : Fin m).succ.1, by omega⟩ : Fin (m + 2)))) ∘
            Fin.succ = Fin.cons (w 0) (fun t : Fin m ↦ w t.succ.succ) := by
          ext x
          refine Fin.cases ?_ (fun t ↦ ?_) x
          · simp only [Function.comp_apply, Fin.cons_zero]
            have h1eq : (0 : Fin (m + 1)).succ = ⟨(⟨0, hm'⟩ : Fin m).succ.1, by omega⟩ :=
              Fin.ext (by simp)
            rw [h1eq, Fin.cycleRange_self]
          · simp only [Function.comp_apply, Fin.cons_succ]
            have hgt : (⟨(⟨0, hm'⟩ : Fin m).succ.1, by omega⟩ : Fin (m + 2)) < t.succ.succ := by
              change 1 < t.1 + 2; omega
            rw [Fin.cycleRange_of_gt hgt]
        have hupd : Function.update (w ∘ Fin.succ) (⟨0, hm'⟩ : Fin m).succ
            (w 0 * w (⟨0, hm'⟩ : Fin m).succ.succ) ∘ Fin.succ =
            Function.update (fun t : Fin m ↦ w t.succ.succ) ⟨0, hm'⟩
              (w 0 * w (⟨0, hm'⟩ : Fin m).succ.succ) := by
          ext t; rcases eq_or_ne t ⟨0, hm'⟩ with rfl | ht
          · simp
          · have hts : t.succ ≠ (⟨0, hm'⟩ : Fin m).succ := fun h ↦ ht (Fin.succ_injective _ h)
            rw [Function.comp_apply, Function.update_of_ne hts, Function.update_of_ne ht]; rfl
        rw [hupd, h1]
        rcases m with _ | m'
        · omega
        · nth_rw 2 [permWord_def]
          rw [lift_ofFin_succ _ (Nat.succ_pos m')]
          simp only [Equiv.Perm.one_apply, Fin.cons_zero]
          rw [hcomp_lift (Nat.succ_pos m')]
          rcases eq_or_ne m' 0 with rfl | hm'0
          · simp [permWord_def, FreeSemigroup.ofFin_one]
          · have hm'pos : 0 < m' := Nat.pos_of_ne_zero hm'0
            rw [permWord_def, lift_ofFin_succ _ hm'pos, lift_ofFin_succ _ hm'pos]
            simp only [Equiv.Perm.one_apply, Function.comp_apply, Fin.cons_succ]
            have h0eq : (0 : Fin (m' + 1)) = ⟨0, hm'⟩ := rfl
            rw [h0eq, Function.update_self, mul_assoc]
            congr 1; congr 1
            rw [hcomp_lift hm'pos, hcomp_lift hm'pos]
            exact congrArg (fun f ↦ lift f _) (funext fun t ↦ by simp)
      · have hj'pos : 0 < j'.1 := Nat.pos_of_ne_zero hj'ne
        let w' : Fin (m + 1) → A := Fin.cons (w 0) (fun t : Fin m ↦ w t.succ.succ)
        have hstep := ih hm' j' hj'pos w'
        have hL : (Function.update (w ∘ Fin.succ) j'.succ (w 0 * w j'.succ.succ)) ∘ Fin.succ =
            Function.update (w' ∘ Fin.succ) j' (w' 0 * w' j'.succ) := by
          ext t; rcases eq_or_ne t j' with rfl | ht
          · simp [w']
          · have hts : t.succ ≠ j'.succ := fun h ↦ ht (Fin.succ_injective _ h)
            rw [Function.comp_apply, Function.update_of_ne hts, Function.update_of_ne ht]; rfl
        have hR : (w ∘ ⇑(Fin.cycleRange (⟨j'.succ.1, by omega⟩ : Fin (m + 2)))) ∘ Fin.succ =
            w' ∘ ⇑(Fin.cycleRange (⟨j'.1, by omega⟩ : Fin (m + 1))) := by
          ext t
          simp only [Function.comp_apply]
          rcases lt_trichotomy t.1 j'.1 with hlt | heq | hgt
          · have h1 : t.succ < (⟨j'.succ.1, by omega⟩ : Fin (m + 2)) :=
              show t.1 + 1 < j'.1 + 1 by omega
            have h2 : t < (⟨j'.1, by omega⟩ : Fin (m + 1)) := hlt
            rw [Fin.cycleRange_of_lt h1, Fin.cycleRange_of_lt h2]
            have h1last : t.succ < Fin.last (m + 1) := lt_of_lt_of_le h1 (Fin.le_last _)
            have h2last : t < Fin.last m := lt_of_lt_of_le h2 (Fin.le_last _)
            have hts : t.succ + 1 = (t + 1).succ := Fin.ext (by
              rw [Fin.val_add_one_of_lt h1last, Fin.val_succ, Fin.val_succ,
                Fin.val_add_one_of_lt h2last])
            have ht1ne : t + 1 ≠ 0 := by
              intro h0
              have := congrArg Fin.val h0
              rw [Fin.val_add_one_of_lt h2last] at this; simp at this
            obtain ⟨u, hu⟩ := Fin.eq_succ_of_ne_zero ht1ne
            rw [hts, hu]; rfl
          · have h1e : t.succ = (⟨j'.succ.1, by omega⟩ : Fin (m + 2)) := Fin.ext (by simp [heq])
            have h2e : t = (⟨j'.1, by omega⟩ : Fin (m + 1)) := Fin.ext (by simp [heq])
            rw [h1e, Fin.cycleRange_self, h2e, Fin.cycleRange_self]; rfl
          · have h1g : (⟨j'.succ.1, by omega⟩ : Fin (m + 2)) < t.succ :=
              show j'.1 + 1 < t.1 + 1 by omega
            have h2g : (⟨j'.1, by omega⟩ : Fin (m + 1)) < t := hgt
            rw [Fin.cycleRange_of_gt h1g, Fin.cycleRange_of_gt h2g]
            obtain ⟨t', rfl⟩ := Fin.eq_succ_of_ne_zero
              (show t ≠ 0 from fun h ↦ by subst h; simp at hgt)
            rfl
        rw [hL, hR]
        exact hstep
  exact hrec n hn i hi0 v

/-- Left cycle of Corollary `cor:4identities` (`main.tex:316-322`): if `A` satisfies `f_σ` with
`σ 0 ≠ 0`, then `Fin.cycleRange ⟨(σ 0).1, _⟩ ∈ permSubgroup F A (Nat.succ_pos n)`. -/
theorem cycleRange_mem_permSubgroup_succ {n : ℕ} {hn : 0 < n} {σ : Perm (Fin n)}
    (hσ : SatisfiesPermId F A hn σ) (hσ0 : σ ⟨0, hn⟩ ≠ ⟨0, hn⟩) :
    Fin.cycleRange ⟨(σ ⟨0, hn⟩).1, by omega⟩ ∈ permSubgroup F A (Nat.succ_pos n) := by
  rw [mem_permSubgroup_iff, satisfiesPermId_iff_eval_eq]
  intro v
  have hl := latyshev_left_insert hσ hσ0 (v 0) (v ∘ Fin.succ)
  change v 0 * lift (v ∘ Fin.succ) (permWord hn 1) =
    lift (Function.update (v ∘ Fin.succ) (σ ⟨0, hn⟩) (v 0 * v (σ ⟨0, hn⟩).succ))
      (permWord hn 1) at hl
  rw [lift_update_cycleRange hn (σ ⟨0, hn⟩) hσ0 v] at hl
  have hL : lift v (permWord (Nat.succ_pos n) 1) = v 0 * lift (v ∘ Fin.succ) (permWord hn 1) := by
    rw [permWord_def, lift_ofFin_succ _ hn]
    simp only [Equiv.Perm.one_apply]
    congr 1
    rw [permWord_def]
    have hmap : ofFin hn (⇑(1 : Perm (Fin (n + 1))) ∘ Fin.succ) =
        FreeSemigroup.map Fin.succ (ofFin hn (⇑(1 : Perm (Fin n)))) := by
      rw [FreeSemigroup.map_ofFin]; rfl
    rw [hmap]
    exact DFunLike.congr_fun
      (FreeSemigroup.hom_ext (funext fun x ↦ by simp) :
        (lift v).comp (FreeSemigroup.map Fin.succ) = lift (v ∘ Fin.succ)) _
  rw [hL]
  exact hl

/-- Left transposition of Corollary `cor:4identities` (`main.tex:317`): `(0 1) ∈ H_{n+2}`. -/
theorem swap_zero_one_mem_permSubgroup_add_two {n : ℕ} {hn : 0 < n} {σ : Perm (Fin n)}
    (hσ : SatisfiesPermId F A hn σ) (hσ0 : σ ⟨0, hn⟩ ≠ ⟨0, hn⟩) :
    swap (0 : Fin (n + 2)) 1 ∈ permSubgroup F A (by omega : 0 < n + 2) := by
  have hlat := latyshev_left_permSubgroup hσ hσ0 2 (swap (0 : Fin 2) 1)
  have heq : (finCongr (add_comm 2 n)).permCongr
      (viaEmbedding (swap (0 : Fin 2) 1) (Fin.castAddEmb n)) = swap (0 : Fin (n + 2)) 1 := by
    ext x
    simp only [Equiv.permCongr_apply, finCongr_symm]
    by_cases hx0 : x = 0
    · subst hx0
      have h0 : (finCongr (add_comm n 2)) (0 : Fin (n + 2)) = Fin.castAddEmb n 0 :=
        Fin.ext (by simp)
      rw [h0, viaEmbedding_apply]; simp
    · by_cases hx1 : x = 1
      · subst hx1
        have h1 : (finCongr (add_comm n 2)) (1 : Fin (n + 2)) = Fin.castAddEmb n 1 :=
          Fin.ext (by simp)
        rw [h1, viaEmbedding_apply]; simp
      · have hnot : (finCongr (add_comm n 2)) x ∉ Set.range (Fin.castAddEmb n) := by
          rintro ⟨y, hy⟩
          have hv := congrArg Fin.val hy
          simp only [Fin.castAddEmb_apply, Fin.val_castAdd, finCongr_apply, Fin.val_cast] at hv
          have hy2 := y.isLt
          rcases (by omega : x.1 = 0 ∨ x.1 = 1) with h0 | h1
          · exact hx0 (Fin.ext (by simpa using h0))
          · exact hx1 (Fin.ext (by simpa using h1))
        rw [viaEmbedding_apply_of_notMem _ _ _ hnot, Equiv.swap_apply_of_ne_of_ne hx0 hx1]
        simp
  have hone : (finCongr (add_comm 2 n)).permCongr (1 : Perm (Fin (2 + n))) = 1 := by
    ext x; simp
  rw [mem_permSubgroup_iff, satisfiesPermId_iff_eval_eq]
  intro v
  rw [mem_permSubgroup_iff, satisfiesPermId_iff_eval_eq] at hlat
  have h := hlat (v ∘ finCongr (add_comm 2 n))
  rw [lift_permWord_comp_finCongr (add_comm 2 n) (Nat.add_pos_right 2 hn) (by omega),
    lift_permWord_comp_finCongr (add_comm 2 n) (Nat.add_pos_right 2 hn) (by omega),
    hone, heq] at h
  exact h

private lemma revPerm_conj_cycleRange {n : ℕ} (k : Fin (n + 1)) :
    Fin.revPerm * Fin.cycleRange k * Fin.revPerm =
      (Fin.cycleIcc (Fin.rev k) (Fin.last n))⁻¹ := by
  ext x
  simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply]
  rw [← hatCycle_def (n := n) (i := k.rev)]
  by_cases hlt : x.rev < k
  · have hgt : k.rev < x := Fin.rev_lt_iff.mp hlt
    rw [Fin.cycleRange_of_lt hlt, hatCycle_inv_of_lt_self hgt]
    rw [Fin.val_rev, Fin.val_add_one_of_lt (lt_of_lt_of_le hlt (Fin.le_last k)),
      Fin.val_sub_one_of_ne_zero (Fin.ne_zero_of_lt hgt), Fin.val_rev]
    have hxlt := x.isLt
    have h1 : x.1 > 0 := Fin.pos_iff_ne_zero.mpr (Fin.ne_zero_of_lt hgt)
    omega
  · by_cases heq : x.rev = k
    · have hxeq : x = k.rev := by simpa using congrArg Fin.rev heq
      subst hxeq
      rw [Fin.rev_rev, Fin.cycleRange_self, Fin.rev_zero, hatCycle_inv_self]
    · have hgt : k < x.rev := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
      have hxlt : x < k.rev := Fin.lt_rev_iff.mp hgt
      rw [Fin.cycleRange_of_gt hgt, Fin.rev_rev, hatCycle_inv_of_lt hxlt]

private lemma op_conj_not_fix_zero {n : ℕ} {hn : 0 < n} {σ : Perm (Fin n)}
    (hσ : SatisfiesPermId F A hn σ)
    (hσlast : σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) :
    SatisfiesPermId F Aᵐᵒᵖ hn (Fin.revPerm * σ * Fin.revPerm : Perm (Fin n)) ∧
      (Fin.revPerm * σ * Fin.revPerm : Perm (Fin n)) ⟨0, hn⟩ ≠ ⟨0, hn⟩ ∧
      ((Fin.revPerm * σ * Fin.revPerm : Perm (Fin n)) ⟨0, hn⟩).1 =
        n - 1 - (σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).1 := by
  have hσop : SatisfiesPermId F Aᵐᵒᵖ hn (Fin.revPerm * σ * Fin.revPerm) :=
    (satisfiesPermId_op_iff hn σ).mpr hσ
  have h0 : Fin.revPerm (⟨0, hn⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ :=
    Fin.ext (by simp [Fin.val_rev])
  refine ⟨hσop, ?_, ?_⟩
  · intro heq; apply hσlast
    have := congrArg Fin.revPerm heq
    simpa [Equiv.Perm.mul_apply, h0] using this
  · simp only [Equiv.Perm.mul_apply, h0, Fin.revPerm_apply, Fin.val_rev]
    omega

/-- Right cycle of Corollary `cor:4identities` (`main.tex:316-322`): if `A` satisfies `f_σ` with
`σ (n - 1) ≠ n - 1`, then `Fin.cycleIcc ⟨(σ (n - 1)).1 + 1, _⟩ (Fin.last n) ∈ H_{n+1}`. -/
theorem cycleIcc_mem_permSubgroup_succ {n : ℕ} {hn : 0 < n} {σ : Perm (Fin n)}
    (hσ : SatisfiesPermId F A hn σ)
    (hσlast : σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) :
    Fin.cycleIcc ⟨(σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).1 + 1, by omega⟩ (Fin.last n) ∈
      permSubgroup F A (Nat.succ_pos n) := by
  obtain ⟨hσop, hσop0, hval⟩ := op_conj_not_fix_zero hσ hσlast
  let σop : Perm (Fin n) := Fin.revPerm * σ * Fin.revPerm
  have hc := cycleRange_mem_permSubgroup_succ hσop hσop0
  have hrevk : Fin.rev (⟨(σop ⟨0, hn⟩).1, by omega⟩ : Fin (n + 1)) =
      ⟨(σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).1 + 1, by omega⟩ := by
    apply Fin.ext; simp only [Fin.val_rev, σop, hval]
    have hlt := (σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).isLt
    omega
  rw [mem_permSubgroup_iff, ← satisfiesPermId_op_iff (Nat.succ_pos n)]
  have hinv := (permSubgroup F Aᵐᵒᵖ (Nat.succ_pos n)).inv_mem hc
  have heq : Fin.revPerm *
      Fin.cycleIcc ⟨(σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).1 + 1, by omega⟩ (Fin.last n) *
      Fin.revPerm = (Fin.cycleRange ⟨(σop ⟨0, hn⟩).1, by omega⟩)⁻¹ := by
    have h := revPerm_conj_cycleRange (⟨(σop ⟨0, hn⟩).1, by omega⟩ : Fin (n + 1))
    rw [hrevk] at h
    have hrr : (Fin.revPerm : Perm (Fin (n + 1))) * Fin.revPerm = 1 := by ext x; simp
    have hri : (Fin.revPerm : Perm (Fin (n + 1)))⁻¹ = Fin.revPerm := by ext x; simp
    calc Fin.revPerm * Fin.cycleIcc ⟨(σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).1 + 1, by omega⟩
            (Fin.last n) * Fin.revPerm
        = Fin.revPerm * (Fin.revPerm * Fin.cycleRange ⟨(σop ⟨0, hn⟩).1, by omega⟩ *
            Fin.revPerm)⁻¹ * Fin.revPerm := by rw [h, inv_inv]
      _ = (Fin.cycleRange ⟨(σop ⟨0, hn⟩).1, by omega⟩)⁻¹ := by
          simp only [mul_inv_rev, mul_assoc, hri]
          rw [← mul_assoc Fin.revPerm Fin.revPerm, hrr, one_mul, mul_one]
  rw [heq]; exact (mem_permSubgroup_iff _).mp hinv

/-- Right transposition of Corollary `cor:4identities` (`main.tex:317`): `(n, n+1) ∈ H_{n+2}`. -/
theorem swap_last_mem_permSubgroup_add_two {n : ℕ} {hn : 0 < n} {σ : Perm (Fin n)}
    (hσ : SatisfiesPermId F A hn σ)
    (hσlast : σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) :
    swap (⟨n, by omega⟩ : Fin (n + 2)) (Fin.last (n + 1)) ∈
      permSubgroup F A (by omega : 0 < n + 2) := by
  obtain ⟨hσop, hσop0, _⟩ := op_conj_not_fix_zero hσ hσlast
  have hsw := swap_zero_one_mem_permSubgroup_add_two hσop hσop0
  rw [mem_permSubgroup_iff, ← satisfiesPermId_op_iff (by omega : 0 < n + 2)]
  have heq : Fin.revPerm * swap (⟨n, by omega⟩ : Fin (n + 2)) (Fin.last (n + 1)) * Fin.revPerm =
      swap (0 : Fin (n + 2)) 1 := by
    ext x
    simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply]
    by_cases hx0 : x = 0
    · subst hx0
      have hr : Fin.rev (0 : Fin (n + 2)) = Fin.last (n + 1) := Fin.rev_zero _
      rw [hr, Equiv.swap_apply_right, Equiv.swap_apply_left]
      simp [Fin.val_rev]
    · by_cases hx1 : x = 1
      · subst hx1
        have hr : Fin.rev (1 : Fin (n + 2)) = ⟨n, by omega⟩ := by
          apply Fin.ext; simp [Fin.val_rev]
        rw [hr, Equiv.swap_apply_left, Equiv.swap_apply_right, Fin.rev_last]
      · have hne1 : Fin.rev x ≠ (⟨n, by omega⟩ : Fin (n + 2)) := by
          intro h; apply hx1
          have hv := congrArg Fin.val h; simp only [Fin.val_rev] at hv
          have hxlt := x.isLt
          exact Fin.ext (by change x.1 = 1; omega)
        have hne2 : Fin.rev x ≠ Fin.last (n + 1) := by
          intro h; apply hx0
          have hv := congrArg Fin.val h; simp only [Fin.val_rev, Fin.val_last] at hv
          have hxlt := x.isLt
          exact Fin.ext (by change x.1 = 0; omega)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hx0 hx1,
          Fin.rev_rev]
  rw [heq]; exact (mem_permSubgroup_iff _).mp hsw

/-- Corollary `cor:4identities` (`main.tex:316-322`): combined statement of all four identities. -/
theorem cor_4identities {n : ℕ} {hn : 0 < n} {σ : Perm (Fin n)}
    (hσ : SatisfiesPermId F A hn σ) (hσ0 : σ ⟨0, hn⟩ ≠ ⟨0, hn⟩)
    (hσlast : σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) :
    Fin.cycleRange ⟨(σ ⟨0, hn⟩).1, by omega⟩ ∈ permSubgroup F A (Nat.succ_pos n) ∧
    Fin.cycleIcc ⟨(σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).1 + 1, by omega⟩ (Fin.last n) ∈
      permSubgroup F A (Nat.succ_pos n) ∧
    swap (0 : Fin (n + 2)) 1 ∈ permSubgroup F A (by omega : 0 < n + 2) ∧
    swap (⟨n, by omega⟩ : Fin (n + 2)) (Fin.last (n + 1)) ∈
      permSubgroup F A (by omega : 0 < n + 2) :=
  ⟨cycleRange_mem_permSubgroup_succ hσ hσ0, cycleIcc_mem_permSubgroup_succ hσ hσlast,
   swap_zero_one_mem_permSubgroup_add_two hσ hσ0, swap_last_mem_permSubgroup_add_two hσ hσlast⟩

private lemma permStep_cycleRange {m : ℕ} (k : Fin (m + 1)) (hk0 : 0 < k.1) :
    permStep k.castSucc.succ (Fin.cycleRange k) = Fin.cycleRange ⟨k.1 + 1, by omega⟩ := by
  have hk_lt : k.1 < m + 1 := k.isLt
  have hinv_k : (Fin.cycleRange k)⁻¹ k = ⟨k.1 - 1, by omega⟩ := by
    apply Equiv.Perm.inv_eq_iff_eq.mpr
    have hlt : (⟨k.1 - 1, by omega⟩ : Fin (m + 1)) < k := show k.1 - 1 < k.1 by omega
    rw [Fin.cycleRange_of_lt hlt]
    apply Fin.ext
    rw [Fin.val_add_one_of_lt (lt_of_lt_of_le hlt (Fin.le_last k))]
    simp; omega
  have hp : ((Fin.cycleRange k)⁻¹ k).succ = (⟨k.1, by omega⟩ : Fin (m + 2)) := by
    rw [hinv_k]; exact Fin.ext (by simp; omega)
  let p : Fin (m + 2) := ((Fin.cycleRange k)⁻¹ k).succ
  have hval_sa : ∀ (r : Fin (m + 2)) (y : Fin (m + 1)),
      (r.succAbove y).1 = if y.1 < r.1 then y.1 else y.1 + 1 := fun r y ↦ by
    by_cases hyr : y.castSucc < r
    · have hlt : y.1 < r.1 := hyr
      rw [Fin.succAbove_of_castSucc_lt _ _ hyr]; simp [hlt]
    · have hge : ¬ y.1 < r.1 := hyr
      rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hyr)]; simp [hge]
  ext x
  by_cases hxp : x = p
  · subst hxp
    rw [permStep_succ_castSucc_apply_inv_succ]
    have hplt : p < (⟨k.1 + 1, by omega⟩ : Fin (m + 2)) := by
      change p.1 < k.1 + 1; rw [show p.1 = k.1 from congrArg Fin.val hp]; omega
    rw [Fin.cycleRange_of_lt hplt, Fin.val_add_one_of_lt (lt_of_lt_of_le hplt (Fin.le_last _))]
    have hpv : p.1 = k.1 := congrArg Fin.val hp
    simp [hpv]
  · obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hxp
    rw [permStep_succ_castSucc_apply_succAbove]
    have hpv : p.1 = k.1 := congrArg Fin.val hp
    rcases lt_trichotomy y.1 k.1 with hlt | heq | hgt
    · have hyk : y < k := hlt
      have hpy : p.succAbove y < (⟨k.1 + 1, by omega⟩ : Fin (m + 2)) := by
        change (p.succAbove y).1 < k.1 + 1; rw [hval_sa, hpv]; simp [hlt]; omega
      rw [Fin.cycleRange_of_lt hyk, Fin.cycleRange_of_lt hpy, hval_sa,
        Fin.val_add_one_of_lt (lt_of_lt_of_le hpy (Fin.le_last _)), hval_sa, hpv,
        Fin.val_add_one_of_lt (lt_of_lt_of_le hyk (Fin.le_last _))]
      simp [hlt]
    · have hyk : y = k := Fin.ext heq
      have hpeq : p.succAbove y = (⟨k.1 + 1, by omega⟩ : Fin (m + 2)) := by
        apply Fin.ext; rw [hval_sa, hpv, heq]; simp
      rw [hpeq]
      simp only [hyk, Fin.cycleRange_self, hval_sa]; simp
    · have hyk : k < y := hgt
      have hpg : (⟨k.1 + 1, by omega⟩ : Fin (m + 2)) < p.succAbove y := by
        change k.1 + 1 < (p.succAbove y).1; rw [hval_sa, hpv]
        simp only [show ¬ y.1 < k.1 by omega, ↓reduceIte]; omega
      rw [Fin.cycleRange_of_gt hyk, Fin.cycleRange_of_gt hpg, hval_sa, hval_sa, hpv]
      split_ifs <;> simp at * <;> omega

private lemma firstBlock_mem_of_viaEmbedding_top {m a : ℕ} (ha : a ≤ m)
    {H : Subgroup (Perm (Fin m))}
    (hle : Subgroup.map (Equiv.Perm.viaEmbeddingHom
      ⟨fun i : Fin a ↦ (⟨i.1, by omega⟩ : Fin m),
        fun _ _ h ↦ Fin.ext (by simpa using h)⟩) ⊤ ≤ H)
    {τ : Perm (Fin m)} (hτ : ∀ x : Fin m, a ≤ x.1 → τ x = x) : τ ∈ H := by
  let e : Fin a ↪ Fin m := ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using h)⟩
  let f : Perm (Fin a) →* Perm (Fin m) := Equiv.Perm.viaEmbeddingHom e
  have hmem : ∀ x : Fin a, (τ (e x)).1 < a := fun x ↦ by
    by_contra h
    have hfix := hτ (τ (e x)) (le_of_not_gt h)
    have heq := congrArg Fin.val (τ.injective hfix)
    have hlt := x.isLt
    change (τ (e x)).1 = x.1 at heq; omega
  have hmem_inv : ∀ x : Fin a, (τ⁻¹ (e x)).1 < a := fun x ↦ by
    by_contra h
    have hfix := hτ (τ⁻¹ (e x)) (le_of_not_gt h)
    have happ : τ (τ⁻¹ (e x)) = e x := by simp
    rw [happ] at hfix
    have heq := congrArg Fin.val hfix
    have hlt := x.isLt
    change x.1 = (τ⁻¹ (e x)).1 at heq; omega
  let τ' : Perm (Fin a) :=
    { toFun := fun x ↦ ⟨(τ (e x)).1, hmem x⟩
      invFun := fun x ↦ ⟨(τ⁻¹ (e x)).1, hmem_inv x⟩
      left_inv := fun x ↦ by
        apply Fin.ext
        change (τ⁻¹ ⟨(τ (e x)).1, _⟩).1 = x.1
        have h1 : (⟨(τ (e x)).1, by omega⟩ : Fin m) = τ (e x) := Fin.ext rfl
        rw [h1]; simp; rfl
      right_inv := fun x ↦ by
        apply Fin.ext
        change (τ ⟨(τ⁻¹ (e x)).1, _⟩).1 = x.1
        have h1 : (⟨(τ⁻¹ (e x)).1, by omega⟩ : Fin m) = τ⁻¹ (e x) := Fin.ext rfl
        rw [h1]; simp; rfl }
  have hfτ' : f τ' = τ := by
    ext x
    by_cases hx : x.1 < a
    · have hxeq : x = e ⟨x.1, hx⟩ := Fin.ext rfl
      rw [hxeq, Equiv.Perm.viaEmbeddingHom_apply, viaEmbedding_apply]; rfl
    · have hnot : x ∉ Set.range e := by rintro ⟨y, rfl⟩; exact hx y.isLt
      rw [Equiv.Perm.viaEmbeddingHom_apply, viaEmbedding_apply_of_notMem _ _ _ hnot,
        hτ x (le_of_not_gt hx)]
  rw [← hfτ']
  exact hle ⟨τ', Subgroup.mem_top _, rfl⟩

/-- Any subgroup of `S_m` containing the `a`-cycle `Fin.cycleRange ⟨a - 1, _⟩` and the transposition
`(0 1)` (`2 ≤ a ≤ m`) contains every permutation fixing `{a, ..., m - 1}`. -/
theorem firstBlock_le_of_cycleRange_and_swap {m a : ℕ} (ha : a ≤ m) (ha2 : 2 ≤ a)
    {H : Subgroup (Perm (Fin m))}
    (hc : Fin.cycleRange ⟨a - 1, by omega⟩ ∈ H) (hs : swap ⟨0, by omega⟩ ⟨1, by omega⟩ ∈ H) :
    ∀ τ : Perm (Fin m), (∀ x : Fin m, a ≤ x.1 → τ x = x) → τ ∈ H := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  let e : Fin (a' + 1) ↪ Fin (m' + 1) :=
    ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using h)⟩
  let f : Perm (Fin (a' + 1)) →* Perm (Fin (m' + 1)) := Equiv.Perm.viaEmbeddingHom e
  have hev : ∀ i : Fin (a' + 1), (e i).1 = i.1 := fun _ ↦ rfl
  have hcyc : f (finRotate (a' + 1)) = Fin.cycleRange ⟨a' + 1 - 1, by omega⟩ := by
    ext x
    by_cases hx : x.1 < a' + 1
    · have hxeq : x = e ⟨x.1, hx⟩ := Fin.ext rfl
      rw [hxeq, Equiv.Perm.viaEmbeddingHom_apply, viaEmbedding_apply]
      by_cases hlt : x.1 < a'
      · have hlt' : e ⟨x.1, hx⟩ < (⟨a' + 1 - 1, by omega⟩ : Fin (m' + 1)) :=
          show x.1 < a' + 1 - 1 by omega
        have hrot : (finRotate (a' + 1) ⟨x.1, hx⟩).1 = x.1 + 1 := by
          rw [finRotate_apply,
            Fin.val_add_one_of_lt (show (⟨x.1, hx⟩ : Fin (a' + 1)) < Fin.last a' by
              change x.1 < a'; exact hlt)]
        rw [Fin.cycleRange_of_lt hlt', hev, hrot,
          Fin.val_add_one_of_lt (lt_of_lt_of_le hlt' (Fin.le_last _)), hev]
      · have heq : e ⟨x.1, hx⟩ = (⟨a' + 1 - 1, by omega⟩ : Fin (m' + 1)) :=
          Fin.ext (by change x.1 = a' + 1 - 1; omega)
        have hxeq' : (⟨x.1, hx⟩ : Fin (a' + 1)) = Fin.last a' := Fin.ext (by simp; omega)
        rw [heq, Fin.cycleRange_self, hxeq', finRotate_last, hev]; rfl
    · have hnot : x ∉ Set.range e := by rintro ⟨y, rfl⟩; exact hx y.isLt
      rw [Equiv.Perm.viaEmbeddingHom_apply, viaEmbedding_apply_of_notMem _ _ _ hnot,
        Fin.cycleRange_of_gt (show a' + 1 - 1 < x.1 by omega)]
  have hsw : f (swap ⟨0, by omega⟩ ⟨1, by omega⟩) = swap ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    ext x
    by_cases hx : x.1 < a' + 1
    · have hxeq : x = e ⟨x.1, hx⟩ := Fin.ext rfl
      rw [hxeq, Equiv.Perm.viaEmbeddingHom_apply, viaEmbedding_apply]
      by_cases h0 : x.1 = 0
      · have h0' : (⟨x.1, hx⟩ : Fin (a' + 1)) = ⟨0, by omega⟩ := Fin.ext h0
        have h0m : e ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext rfl
        rw [h0', h0m, Equiv.swap_apply_left, Equiv.swap_apply_left]; rfl
      · by_cases h1 : x.1 = 1
        · have h1' : (⟨x.1, hx⟩ : Fin (a' + 1)) = ⟨1, by omega⟩ := Fin.ext h1
          have h1m : e ⟨1, by omega⟩ = ⟨1, by omega⟩ := Fin.ext rfl
          rw [h1', h1m, Equiv.swap_apply_right, Equiv.swap_apply_right]; rfl
        · rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff, h0]) (by simp [Fin.ext_iff, h1]),
            Equiv.swap_apply_of_ne_of_ne (fun h ↦ h0 (congrArg Fin.val h))
              (fun h ↦ h1 (congrArg Fin.val h))]
    · have hnot : x ∉ Set.range e := by rintro ⟨y, rfl⟩; exact hx y.isLt
      rw [Equiv.Perm.viaEmbeddingHom_apply, viaEmbedding_apply_of_notMem _ _ _ hnot,
        Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ by have hv := congrArg Fin.val h; change x.1 = 0 at hv; omega)
          (fun h ↦ by have hv := congrArg Fin.val h; change x.1 = 1 at hv; omega)]
  have htop : Subgroup.closure ({finRotate (a' + 1), swap ⟨0, by omega⟩ ⟨1, by omega⟩} :
      Set (Perm (Fin (a' + 1)))) = ⊤ := by
    have hrot0 : finRotate (a' + 1) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
      rw [finRotate_apply]
      apply Fin.ext
      rw [Fin.val_add_one_of_lt (show (⟨0, by omega⟩ : Fin (a' + 1)) < Fin.last a' by
        change 0 < a'; omega)]
    rw [← hrot0]
    exact Equiv.Perm.closure_cycle_adjacent_swap (isCycle_finRotate_of_le ha2)
      (support_finRotate_of_le ha2) ⟨0, by omega⟩
  have hle : Subgroup.map f ⊤ ≤ H := by
    rw [← htop, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨g, hg, rfl⟩
    rcases hg with rfl | rfl
    · rwa [hcyc]
    · rwa [hsw]
  exact fun _ hτ ↦ firstBlock_mem_of_viaEmbedding_top ha hle hτ

/-- Left half of Lemma `lem:2.10` (`main.tex:324-332`): `H_{n+2}` contains all permutations of
`{0, ..., (σ 0).1 + 1}` (the first `(σ 0).1 + 2` letters). -/
theorem firstBlock_le_permSubgroup_add_two {n : ℕ} {hn : 0 < n} {σ : Perm (Fin n)}
    (hσ : SatisfiesPermId F A hn σ) (hσ0 : σ ⟨0, hn⟩ ≠ ⟨0, hn⟩) :
    ∀ τ : Perm (Fin (n + 2)), (∀ x : Fin (n + 2), (σ ⟨0, hn⟩).1 + 2 ≤ x.1 → τ x = x) →
      τ ∈ permSubgroup F A (by omega : 0 < n + 2) := by
  have hi0 : 0 < (σ ⟨0, hn⟩).1 := by
    by_contra h; exact hσ0 (Fin.ext (by simp; omega))
  have hc1 := cycleRange_mem_permSubgroup_succ hσ hσ0
  have hc2 : Fin.cycleRange (⟨(σ ⟨0, hn⟩).1 + 1, by omega⟩ : Fin (n + 2)) ∈
      permSubgroup F A (by omega : 0 < n + 2) := by
    have hstep := satisfiesPermId_permStep (Nat.succ_pos n)
      (⟨(σ ⟨0, hn⟩).1, by omega⟩ : Fin (n + 1)).castSucc.succ ((mem_permSubgroup_iff _).mp hc1)
    rw [permStep_cycleRange ⟨(σ ⟨0, hn⟩).1, by omega⟩ hi0] at hstep
    exact (mem_permSubgroup_iff _).mpr hstep
  have hs := swap_zero_one_mem_permSubgroup_add_two hσ hσ0
  exact firstBlock_le_of_cycleRange_and_swap (a := (σ ⟨0, hn⟩).1 + 2) (by omega) (by omega)
    (by simpa using hc2) hs

/-- Right half of Lemma `lem:2.10` (`main.tex:324-332`): `H_{n+2}` contains all permutations of
`{(σ (n-1)).1 + 1, ..., n + 1}`. -/
theorem lastBlock_le_permSubgroup_add_two {n : ℕ} {hn : 0 < n} {σ : Perm (Fin n)}
    (hσ : SatisfiesPermId F A hn σ)
    (hσlast : σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) :
    ∀ τ : Perm (Fin (n + 2)),
      (∀ x : Fin (n + 2), x.1 < (σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).1 + 1 → τ x = x) →
      τ ∈ permSubgroup F A (by omega : 0 < n + 2) := by
  obtain ⟨hσop, hσop0, hval⟩ := op_conj_not_fix_zero hσ hσlast
  let σop : Perm (Fin n) := Fin.revPerm * σ * Fin.revPerm
  intro τ hτ
  rw [mem_permSubgroup_iff, ← satisfiesPermId_op_iff (by omega : 0 < n + 2)]
  refine (mem_permSubgroup_iff _).mp
    (firstBlock_le_permSubgroup_add_two hσop hσop0 (Fin.revPerm * τ * Fin.revPerm) fun x hx ↦ ?_)
  have hlt : (Fin.rev x).1 < (σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).1 + 1 := by
    rw [Fin.val_rev]; rw [hval] at hx
    have := (σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).isLt
    omega
  simp [Equiv.Perm.mul_apply, hτ (Fin.rev x) hlt]

end Cor4AndLem210

/-! ### 2. Subgroups `S(n; a, b)`, Lemmas `lem:2.13` and `lem:increasing n` -/

section BlockSubgroups

/-- Subgroup of `Equiv.Perm (Fin n)` permuting only the first `a` letters `{0, ..., a - 1}`. -/
def firstBlockSubgroup (n a : ℕ) : Subgroup (Perm (Fin n)) where
  carrier := {σ | ∀ x : Fin n, a ≤ x.1 → σ x = x}
  mul_mem' h₁ h₂ x hx := by simp [h₂ x hx, h₁ x hx]
  one_mem' _ _ := rfl
  inv_mem' h x hx := Equiv.Perm.inv_eq_iff_eq.mpr (h x hx).symm

@[simp, grind =]
theorem mem_firstBlockSubgroup {n a : ℕ} {σ : Perm (Fin n)} :
    σ ∈ firstBlockSubgroup n a ↔ ∀ x : Fin n, a ≤ x.1 → σ x = x := Iff.rfl

/-- Subgroup of `Equiv.Perm (Fin n)` permuting only the last `b` letters `{n - b, ..., n - 1}`. -/
def lastBlockSubgroup (n b : ℕ) : Subgroup (Perm (Fin n)) where
  carrier := {σ | ∀ x : Fin n, x.1 < n - b → σ x = x}
  mul_mem' h₁ h₂ x hx := by simp [h₂ x hx, h₁ x hx]
  one_mem' _ _ := rfl
  inv_mem' h x hx := Equiv.Perm.inv_eq_iff_eq.mpr (h x hx).symm

@[simp, grind =]
theorem mem_lastBlockSubgroup {n b : ℕ} {σ : Perm (Fin n)} :
    σ ∈ lastBlockSubgroup n b ↔ ∀ x : Fin n, x.1 < n - b → σ x = x := Iff.rfl

/-- Definition `S(n; a, b)` (`main.tex:336-338`): the subgroup of `S_n` generated by permutations
of the first `a` letters and permutations of the last `b` letters. -/
def blockGenSubgroup (n a b : ℕ) : Subgroup (Perm (Fin n)) :=
  firstBlockSubgroup n a ⊔ lastBlockSubgroup n b

/-- Definitional formula for `blockGenSubgroup`. -/
theorem blockGenSubgroup_def (n a b : ℕ) :
    blockGenSubgroup n a b = firstBlockSubgroup n a ⊔ lastBlockSubgroup n b := by rfl

theorem firstBlockSubgroup_le_blockGenSubgroup (n a b : ℕ) :
    firstBlockSubgroup n a ≤ blockGenSubgroup n a b := le_sup_left

theorem lastBlockSubgroup_le_blockGenSubgroup (n a b : ℕ) :
    lastBlockSubgroup n b ≤ blockGenSubgroup n a b := le_sup_right

theorem blockGenSubgroup_le_iff {n a b : ℕ} {H : Subgroup (Perm (Fin n))} :
    blockGenSubgroup n a b ≤ H ↔
      firstBlockSubgroup n a ≤ H ∧ lastBlockSubgroup n b ≤ H := sup_le_iff

/-- Remark (`main.tex:340`): if `n < a + b` (`a + b > n`), then `S(n; a, b) = S_n`. -/
theorem blockGenSubgroup_eq_top_of_lt_add {n a b : ℕ} (hab : n < a + b) :
    blockGenSubgroup n a b = ⊤ := by
  rcases n with _ | m
  · exact Subsingleton.elim _ _
  · rw [eq_top_iff]
    have hmc : Submonoid.closure
        (Set.range fun i : Fin m ↦ swap i.castSucc i.succ) = ⊤ :=
      Equiv.Perm.mclosure_swap_castSucc_succ m
    intro σ _
    have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin m ↦ swap i.castSucc i.succ) := by
      rw [hmc]; trivial
    refine Submonoid.closure_induction ?_ (Subgroup.one_mem _)
      (fun _ _ _ _ ha hb ↦ Subgroup.mul_mem _ ha hb) hσ
    rintro _ ⟨i, rfl⟩
    by_cases hi : i.1 + 1 < a
    · exact firstBlockSubgroup_le_blockGenSubgroup (m + 1) a b fun x hx ↦
        Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
    · exact lastBlockSubgroup_le_blockGenSubgroup (m + 1) a b fun x hx ↦
        Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)

/-- Characterization of `S(n; a, b)` when `a + b ≤ n`: elements preserve `{x < a}`, fix
`[a, n - b)`, and preserve `{x ≥ n - b}`. -/
theorem mem_blockGenSubgroup_iff_of_add_le {n a b : ℕ} (hab : a + b ≤ n) {σ : Perm (Fin n)} :
    σ ∈ blockGenSubgroup n a b ↔
      (∀ x : Fin n, x.1 < a → (σ x).1 < a) ∧
      (∀ x : Fin n, a ≤ x.1 → x.1 < n - b → σ x = x) ∧
      (∀ x : Fin n, n - b ≤ x.1 → n - b ≤ (σ x).1) := by
  let K : Subgroup (Perm (Fin n)) :=
    { carrier := {τ | (∀ x : Fin n, x.1 < a → (τ x).1 < a) ∧
        (∀ x : Fin n, a ≤ x.1 → x.1 < n - b → τ x = x) ∧
        (∀ x : Fin n, n - b ≤ x.1 → n - b ≤ (τ x).1)}
      mul_mem' := fun ⟨h1a, h1m, h1b⟩ ⟨h2a, h2m, h2b⟩ ↦
        ⟨fun x hx ↦ h1a _ (h2a x hx), fun x hxa hxb ↦ by simp [h2m x hxa hxb, h1m x hxa hxb],
         fun x hx ↦ h1b _ (h2b x hx)⟩
      one_mem' := ⟨fun _ h ↦ h, fun _ _ _ ↦ rfl, fun _ h ↦ h⟩
      inv_mem' := fun {τ} ⟨ha, hm, hb⟩ ↦ by
        refine ⟨fun x hx ↦ ?_, fun x hxa hxb ↦ Equiv.Perm.inv_eq_iff_eq.mpr (hm x hxa hxb).symm,
          fun x hx ↦ ?_⟩
        · by_contra hge
          have hle := le_of_not_gt hge
          have happ : τ (τ⁻¹ x) = x := by simp
          by_cases hlt : (τ⁻¹ x).1 < n - b
          · have := hm (τ⁻¹ x) hle hlt; rw [happ] at this
            have := congrArg Fin.val this; omega
          · have := hb (τ⁻¹ x) (le_of_not_gt hlt); rw [happ] at this; omega
        · by_contra hlt
          have hlt' := lt_of_not_ge hlt
          have happ : τ (τ⁻¹ x) = x := by simp
          by_cases hxa : (τ⁻¹ x).1 < a
          · have := ha (τ⁻¹ x) hxa; rw [happ] at this; omega
          · have := hm (τ⁻¹ x) (le_of_not_gt hxa) hlt'; rw [happ] at this
            have := congrArg Fin.val this; omega }
  have hle : blockGenSubgroup n a b ≤ K := by
    rw [blockGenSubgroup_le_iff]
    refine ⟨fun τ hτ ↦ ⟨fun x hx ↦ ?_, fun x hxa _ ↦ hτ x hxa, fun x hx ↦ by
        rw [hτ x (by omega)]; exact hx⟩,
      fun τ hτ ↦ ⟨fun x hx ↦ by rw [hτ x (by omega)]; exact hx, fun x _ hxb ↦ hτ x hxb,
        fun x hx ↦ ?_⟩⟩
    · by_contra hge
      have hfix := hτ (τ x) (le_of_not_gt hge)
      have := congrArg Fin.val (τ.injective hfix); omega
    · by_contra hlt
      have hfix := hτ (τ x) (lt_of_not_ge hlt)
      have := congrArg Fin.val (τ.injective hfix); omega
  refine ⟨fun h ↦ hle h, fun ⟨ha, hm, hb⟩ ↦ ?_⟩
  let τ₁ : Perm (Fin n) :=
    { toFun := fun x ↦ if hx : x.1 < a then σ x else x
      invFun := fun x ↦ if hx : x.1 < a then σ⁻¹ x else x
      left_inv := fun x ↦ by
        by_cases hx : x.1 < a
        · simp [hx, ha x hx]
        · simp [hx]
      right_inv := fun x ↦ by
        dsimp only
        by_cases hx : x.1 < a
        · have hinv : (σ.symm x).1 < a := (K.inv_mem ⟨ha, hm, hb⟩).1 x hx
          simp [hx, hinv]
        · simp [hx] }
  have hτ₁ : τ₁ ∈ firstBlockSubgroup n a := fun x hx ↦ by
    change (if h : x.1 < a then σ x else x) = x; simp [not_lt.mpr hx]
  have hτ₂ : τ₁⁻¹ * σ ∈ lastBlockSubgroup n b := fun x hx ↦ by
    rw [Equiv.Perm.mul_apply]
    by_cases hxa : x.1 < a
    · change (if h : (σ x).1 < a then σ⁻¹ (σ x) else σ x) = x
      simp [ha x hxa]
    · have hfix := hm x (le_of_not_gt hxa) hx
      rw [hfix]
      change (if h : x.1 < a then σ⁻¹ x else x) = x
      simp [hxa]
  have heq : σ = τ₁ * (τ₁⁻¹ * σ) := by simp
  rw [heq]
  exact Subgroup.mul_mem _ (firstBlockSubgroup_le_blockGenSubgroup n a b hτ₁)
    (lastBlockSubgroup_le_blockGenSubgroup n a b hτ₂)

/-- Remark (`main.tex:340`): if `0 < a`, `a < n`, and `a + b ≤ n`, then `S(n; a, b)` is a proper
subgroup of `S_n`. -/
theorem blockGenSubgroup_ne_top_of_add_le {n a b : ℕ} (ha0 : 0 < a) (han : a < n)
    (hab : a + b ≤ n) : blockGenSubgroup n a b ≠ ⊤ := by
  intro htop
  have hmem : swap (⟨0, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ ∈ blockGenSubgroup n a b := by
    rw [htop]; trivial
  have hlt := ((mem_blockGenSubgroup_iff_of_add_le hab).mp hmem).1 ⟨0, by omega⟩ ha0
  simp only [Equiv.swap_apply_left] at hlt
  omega

section Lem213AndIncreasing

variable {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

/-- Lemma `lem:2.13` (`main.tex:342-346`): if `(i j) ∈ H_k`, then `(i j)` and `(i+1, j+1)` are in
`H_{k+1}`. -/
theorem swap_mem_permSubgroup_succ {k : ℕ} {hk : 0 < k} {i j : Fin k}
    (hij : swap i j ∈ permSubgroup F A hk) :
    swap i.castSucc j.castSucc ∈ permSubgroup F A (Nat.succ_pos k) ∧
    swap i.succ j.succ ∈ permSubgroup F A (Nat.succ_pos k) := by
  have h1 : swap i.castSucc j.castSucc = permStep (Fin.last (k + 1)) (swap i j) := by
    ext x; refine Fin.lastCases ?_ (fun y ↦ ?_) x
    · rw [permStep_last_apply_last, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last i).symm
        (Fin.castSucc_ne_last j).symm]
    · rw [permStep_last_apply_castSucc]
      simp only [Equiv.swap_apply_def, Fin.castSucc_inj]; split_ifs <;> rfl
  have h2 : swap i.succ j.succ = permStep 0 (swap i j) := by
    ext x; refine Fin.cases ?_ (fun y ↦ ?_) x
    · rw [permStep_zero_apply_zero, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm
        (Fin.succ_ne_zero j).symm]
    · rw [permStep_zero_apply_succ]
      simp only [Equiv.swap_apply_def, Fin.succ_inj]; split_ifs <;> rfl
  exact ⟨h1 ▸ (mem_permSubgroup_iff _).mpr
      (satisfiesPermId_permStep hk (Fin.last (k + 1)) ((mem_permSubgroup_iff hk).mp hij)),
    h2 ▸ (mem_permSubgroup_iff _).mpr
      (satisfiesPermId_permStep hk 0 ((mem_permSubgroup_iff hk).mp hij))⟩

/-- A subgroup of `S_m` containing all adjacent transpositions `(i, i + 1)` with `i + 1 < a`
contains `firstBlockSubgroup m a`. -/
theorem firstBlockSubgroup_le_of_adj_swaps {m a : ℕ} (ha : a ≤ m) {H : Subgroup (Perm (Fin m))}
    (hsw : ∀ i : ℕ, (hi : i + 1 < a) → swap (⟨i, by omega⟩ : Fin m) ⟨i + 1, by omega⟩ ∈ H) :
    firstBlockSubgroup m a ≤ H := by
  rcases Nat.lt_or_ge a 2 with ha2 | ha2
  · intro τ hτ
    have h1 : τ = 1 := by
      apply Equiv.ext; intro x
      rcases eq_or_ne x.1 0 with hx0 | hx0
      · by_contra hne
        have hpos : 0 < (τ x).1 := Nat.pos_of_ne_zero (fun h ↦ hne (Fin.ext (by simp [h, hx0])))
        have hfix := hτ (τ x) (by omega)
        exact hne (τ.injective hfix)
      · exact hτ x (by omega)
    rw [h1]; exact H.one_mem
  · let e : Fin a ↪ Fin m := ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using h)⟩
    let f : Perm (Fin a) →* Perm (Fin m) := Equiv.Perm.viaEmbeddingHom e
    have hle : Subgroup.map f ⊤ ≤ H := by
      rintro _ ⟨σ, _, rfl⟩
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      have hσ : σ ∈ Submonoid.closure
          (Set.range fun i : Fin a' ↦ swap i.castSucc i.succ) := by
        rw [Equiv.Perm.mclosure_swap_castSucc_succ a']; trivial
      refine Submonoid.closure_induction ?_ (by rw [map_one]; exact H.one_mem)
        (fun x y _ _ hx hy ↦ by rw [map_mul]; exact H.mul_mem hx hy) hσ
      rintro _ ⟨i, rfl⟩
      have heq : f (swap i.castSucc i.succ) =
          swap (⟨i.1, by omega⟩ : Fin m) ⟨i.1 + 1, by omega⟩ := by
        ext x
        by_cases hx : x.1 < a' + 1
        · have hxeq : x = e ⟨x.1, hx⟩ := Fin.ext rfl
          rw [hxeq, Equiv.Perm.viaEmbeddingHom_apply, viaEmbedding_apply]
          by_cases h0 : x.1 = i.1
          · have h0' : (⟨x.1, hx⟩ : Fin (a' + 1)) = i.castSucc := Fin.ext h0
            have h0m : e i.castSucc = ⟨i.1, by omega⟩ := Fin.ext rfl
            rw [h0', h0m, Equiv.swap_apply_left, Equiv.swap_apply_left]; rfl
          · by_cases h1 : x.1 = i.1 + 1
            · have h1' : (⟨x.1, hx⟩ : Fin (a' + 1)) = i.succ := Fin.ext h1
              have h1m : e i.succ = ⟨i.1 + 1, by omega⟩ := Fin.ext rfl
              rw [h1', h1m, Equiv.swap_apply_right, Equiv.swap_apply_right]; rfl
            · rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff, h0])
                  (by simp [Fin.ext_iff, h1]),
                Equiv.swap_apply_of_ne_of_ne (fun h ↦ h0 (congrArg Fin.val h))
                  (fun h ↦ h1 (congrArg Fin.val h))]
        · have hnot : x ∉ Set.range e := by rintro ⟨y, rfl⟩; exact hx y.isLt
          rw [Equiv.Perm.viaEmbeddingHom_apply, viaEmbedding_apply_of_notMem _ _ _ hnot,
            Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
              (by simp [Fin.ext_iff]; omega)]
      rw [heq]; exact hsw i.1 (by omega)
    exact fun _ hτ ↦ firstBlock_mem_of_viaEmbedding_top ha hle hτ

private lemma lastBlock_le_of_adj_swaps {m b : ℕ} (hb : b ≤ m) {H : Subgroup (Perm (Fin m))}
    (hsw : ∀ i : ℕ, (hi1 : m - b ≤ i) → (hi2 : i + 1 < m) →
      swap (⟨i, by omega⟩ : Fin m) ⟨i + 1, by omega⟩ ∈ H) :
    lastBlockSubgroup m b ≤ H := by
  let H' : Subgroup (Perm (Fin m)) := H.comap (MulAut.conj (Fin.revPerm : Perm (Fin m))).toMonoidHom
  have hfirst : firstBlockSubgroup m b ≤ H' := by
    refine firstBlockSubgroup_le_of_adj_swaps hb fun i hi ↦ ?_
    change Fin.revPerm * swap (⟨i, by omega⟩ : Fin m) ⟨i + 1, by omega⟩ * Fin.revPerm⁻¹ ∈ H
    have hconj : Fin.revPerm * swap (⟨i, by omega⟩ : Fin m) ⟨i + 1, by omega⟩ * Fin.revPerm⁻¹ =
        swap (⟨m - 2 - i, by omega⟩ : Fin m) ⟨m - 2 - i + 1, by omega⟩ := by
      ext x
      have hri : (Fin.revPerm : Perm (Fin m))⁻¹ = Fin.revPerm := by ext y; simp
      rw [hri]
      simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply]
      by_cases h1 : x = ⟨m - 2 - i, by omega⟩
      · subst h1
        have hr : Fin.rev (⟨m - 2 - i, by omega⟩ : Fin m) = ⟨i + 1, by omega⟩ :=
          Fin.ext (by simp [Fin.val_rev]; omega)
        rw [hr, Equiv.swap_apply_right, Equiv.swap_apply_left]
        simp [Fin.val_rev]; omega
      · by_cases h2 : x = ⟨m - 2 - i + 1, by omega⟩
        · subst h2
          have hr : Fin.rev (⟨m - 2 - i + 1, by omega⟩ : Fin m) = ⟨i, by omega⟩ :=
            Fin.ext (by simp [Fin.val_rev]; omega)
          rw [hr, Equiv.swap_apply_left, Equiv.swap_apply_right]
          simp [Fin.val_rev]; omega
        · have hn1 : Fin.rev x ≠ ⟨i, by omega⟩ := by
            intro h; apply h2; have := congrArg Fin.val h; simp [Fin.val_rev] at this
            apply Fin.ext; simp; omega
          have hn2 : Fin.rev x ≠ ⟨i + 1, by omega⟩ := by
            intro h; apply h1; have := congrArg Fin.val h; simp [Fin.val_rev] at this
            apply Fin.ext; simp; omega
          rw [Equiv.swap_apply_of_ne_of_ne hn1 hn2, Equiv.swap_apply_of_ne_of_ne h1 h2, Fin.rev_rev]
    rw [hconj]; exact hsw (m - 2 - i) (by omega) (by omega)
  intro τ hτ
  have hmem : Fin.revPerm * τ * Fin.revPerm ∈ firstBlockSubgroup m b := fun x hx ↦ by
    simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply]
    have hlt : (Fin.rev x).1 < m - b := by rw [Fin.val_rev]; omega
    rw [hτ (Fin.rev x) hlt, Fin.rev_rev]
  have hH' := hfirst hmem
  change Fin.revPerm * (Fin.revPerm * τ * Fin.revPerm) * Fin.revPerm⁻¹ ∈ H at hH'
  have heq : Fin.revPerm * (Fin.revPerm * τ * Fin.revPerm) * Fin.revPerm⁻¹ = τ := by
    ext x; simp
  rwa [heq] at hH'

/-- Lemma `lem:increasing n` (`main.tex:348-353`, repaired with `k + 1` and `a ≠ 1`, `b ≠ 1`):
if `S(k; a, b) ≤ H_k` with `a ≠ 1`, `b ≠ 1`, `a ≤ k`, `b ≤ k`, then
`S(k + 1; a + 1, b + 1) ≤ H_{k + 1}`. -/
theorem blockGenSubgroup_succ_le_permSubgroup {k a b : ℕ} {hk : 0 < k}
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hak : a ≤ k) (hbk : b ≤ k)
    (hH : blockGenSubgroup k a b ≤ permSubgroup F A hk) :
    blockGenSubgroup (k + 1) (a + 1) (b + 1) ≤ permSubgroup F A (Nat.succ_pos k) := by
  rw [blockGenSubgroup_le_iff]
  refine ⟨firstBlockSubgroup_le_of_adj_swaps (by omega) fun i hi ↦ ?_,
    lastBlock_le_of_adj_swaps (by omega) fun i hi1 hi2 ↦ ?_⟩
  · have ha2 : 2 ≤ a := by omega
    by_cases hia : i + 1 < a
    · have hmem : swap (⟨i, by omega⟩ : Fin k) ⟨i + 1, by omega⟩ ∈ permSubgroup F A hk :=
        hH (firstBlockSubgroup_le_blockGenSubgroup k a b fun x hx ↦
          Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
            (by simp [Fin.ext_iff]; omega))
      exact (swap_mem_permSubgroup_succ hmem).1
    · have hieq : i = a - 1 := by omega
      have hmem : swap (⟨a - 2, by omega⟩ : Fin k) ⟨a - 1, by omega⟩ ∈ permSubgroup F A hk :=
        hH (firstBlockSubgroup_le_blockGenSubgroup k a b fun x hx ↦
          Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
            (by simp [Fin.ext_iff]; omega))
      have hsucc := (swap_mem_permSubgroup_succ hmem).2
      convert hsucc using 2 <;> (apply Fin.ext; simp; omega)
  · have hb2 : 2 ≤ b := by omega
    by_cases hik : i + 1 < k
    · have hmem : swap (⟨i, by omega⟩ : Fin k) ⟨i + 1, by omega⟩ ∈ permSubgroup F A hk :=
        hH (lastBlockSubgroup_le_blockGenSubgroup k a b fun x hx ↦
          Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
            (by simp [Fin.ext_iff]; omega))
      exact (swap_mem_permSubgroup_succ hmem).1
    · have hieq : i = k - 1 := by omega
      have hmem : swap (⟨k - 2, by omega⟩ : Fin k) ⟨k - 1, by omega⟩ ∈ permSubgroup F A hk :=
        hH (lastBlockSubgroup_le_blockGenSubgroup k a b fun x hx ↦
          Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
            (by simp [Fin.ext_iff]; omega))
      have hsucc := (swap_mem_permSubgroup_succ hmem).2
      convert hsucc using 2 <;> (apply Fin.ext; simp; omega)

end Lem213AndIncreasing

end BlockSubgroups

end Papers.arxiv_2407_09666
