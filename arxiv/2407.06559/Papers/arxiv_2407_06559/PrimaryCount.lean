module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan D. Farley, Murali K. Srinivasan,
   "Subspaces, subsets, and Motzkin paths", arXiv:2407.06559, https://arxiv.org/abs/2407.06559,
   DOI: https://doi.org/10.1016/j.ejc.2025.104173. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06559.MotzkinWeight
public import Papers.arxiv_2407_06559.PivotMap
public import Mathlib.Data.SetLike.Fintype

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Enumeration of Primary Subspaces by Motzkin Path

Formalization of the primary subspace counting theorem from Section 3 of Jonathan D. Farley and
Murali K. Srinivasan, *"Subspaces, subsets, and Motzkin paths"* (`arXiv:2407.06559`): for any
finite field $F$ of cardinality $q = |F|$ and any closed Motzkin path $P \in \mathcal{M}(n)$,
the number of primary subspaces $X \le F^n$ with $\Psi(X) = P$ equals $(q - 1)^{|P|} w(P, q)$.

## Main declarations

- `NormalizedLastOne`, `natCard_normalizedLastOne`, `card_normalizedLastOne`,
  `existsUnique_normalizedLastOne_of_finrank_eq_one`, `natCard_dotProduct_ne_zero`,
  `card_dotProduct_ne_zero`: normalized vectors in `Fin t → F` whose trailing nonzero coordinate
  equals `1`, their geometric-sum count, and complement-hyperplane count.
- `deleteStepLevel`, `step_deleteStepLevel`, `downCount_deleteStepLevel`,
  `motzkinWeight_deleteStepLevel`, `deleteStepUpDown`, `step_deleteStepUpDown`,
  `downCount_deleteStepUpDown`, `motzkinWeight_deleteStepUpDown`: step-deletion operations on
  closed Motzkin paths.
- `levelStepCardEq`: reduction of primary subspace counting at an initial level step `s_{t+1} = H`.

## Source correspondence (`bp.tex`, Section 3)

- Lines 1133–1161 (`\label{bpb}`, case (i)): `NormalizedLastOne`, `natCard_normalizedLastOne`,
  `card_normalizedLastOne`, `deleteStepLevel`, `deleteStepUpDown`, `levelStepCardEq`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_06559

open scoped Finset Matrix

/-! ### Normalized Trailing-One Vectors and Hyperplane Counting -/

section NormalizedLastOne

/-- Nonzero vectors `a : Fin t → F` whose rightmost nonzero entry equals `1`. -/
def NormalizedLastOne (F : Type*) [Zero F] [One F] (t : ℕ) : Type _ :=
  {a : Fin t → F // a ≠ 0 ∧ ∃ j : Fin t, a j = 1 ∧ ∀ i > j, a i = 0}

theorem normalizedLastOne_def (F : Type*) [Zero F] [One F] (t : ℕ) :
    NormalizedLastOne F t =
      {a : Fin t → F // a ≠ 0 ∧ ∃ j : Fin t, a j = 1 ∧ ∀ i > j, a i = 0} := rfl

/-- Every `a : NormalizedLastOne F t` has a unique rightmost nonzero index `j` where `a.1 j = 1`. -/
theorem existsUnique_lastOne_index {F : Type*} [Zero F] [One F] [NeZero (1 : F)]
    {t : ℕ} (a : NormalizedLastOne F t) :
    ∃! j : Fin t, a.1 j = 1 ∧ ∀ i > j, a.1 i = 0 := by
  obtain ⟨j, hj1, hj0⟩ := a.2.2
  refine ⟨j, ⟨hj1, hj0⟩, fun j' ⟨hj'1, hj'0⟩ ↦ ?_⟩
  rcases lt_trichotomy j j' with hlt | rfl | hgt
  · exact False.elim (one_ne_zero (hj'1.symm.trans (hj0 j' hlt)))
  · rfl
  · exact False.elim (one_ne_zero (hj1.symm.trans (hj'0 j hgt)))

private lemma not_lt_of_gt_fin {t : ℕ} {i j : Fin t} (hi : i > j) : ¬ i.val < j.val :=
  Nat.not_lt_of_ge (le_of_lt hi)

private noncomputable def mkNormalizedLastOne {F : Type*} [Field F] {t : ℕ}
    (j : Fin t) (u : Fin j.val → F) : NormalizedLastOne F t :=
  let _ := Classical.propDecidable
  let a : Fin t → F := fun i ↦
    if h : i.val < j.val then u ⟨i.val, h⟩ else if i = j then 1 else 0
  ⟨a, ⟨fun h0 ↦ (one_ne_zero (α := F)) (by
    have h1 := congrFun h0 j
    simp [a] at h1),
    ⟨j, by simp [a], fun i hi ↦ by
      dsimp only [a]
      rw [dite_eq_right (not_lt_of_gt_fin hi), ite_eq_right hi.ne']⟩⟩⟩

private noncomputable def normalizedLastOneEquivSigmaPrefix (F : Type*) [Field F] (t : ℕ) :
    NormalizedLastOne F t ≃ Σ j : Fin t, (Fin j.val → F) where
  toFun a :=
    let j := (existsUnique_lastOne_index a).exists.choose
    ⟨j, fun i ↦ a.1 ⟨i.val, lt_trans i.isLt j.isLt⟩⟩
  invFun p := mkNormalizedLastOne p.1 p.2
  left_inv a := by
    classical
    apply Subtype.ext
    ext i
    change (mkNormalizedLastOne _ _).1 i = a.1 i
    dsimp only [mkNormalizedLastOne]
    set j := (existsUnique_lastOne_index a).exists.choose
    have hj := (existsUnique_lastOne_index a).exists.choose_spec
    split_ifs with hlt heq
    · rfl
    · subst heq; exact hj.1.symm
    · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      exact (hj.2 i hgt).symm
  right_inv p := by
    classical
    rcases p with ⟨j, u⟩
    dsimp only
    let a := mkNormalizedLastOne j u
    have hj_eq : (existsUnique_lastOne_index a).exists.choose = j :=
      (existsUnique_lastOne_index a).unique
        (existsUnique_lastOne_index a).exists.choose_spec
        ⟨by dsimp only [a, mkNormalizedLastOne]; simp, fun i hi ↦ by
          dsimp only [a, mkNormalizedLastOne]
          rw [dite_eq_right (not_lt_of_gt_fin hi), ite_eq_right hi.ne']⟩
    have hheq : ∀ (c : Fin t) (_ : c = j),
        HEq (fun i : Fin c.val ↦ a.1 ⟨i.val, lt_trans i.isLt c.isLt⟩) u := by
      rintro c rfl
      refine heq_of_eq (funext fun i ↦ ?_)
      dsimp only [a, mkNormalizedLastOne]
      rw [dite_eq_left i.isLt]
    exact Sigma.ext hj_eq (hheq _ hj_eq)

/-- Over a finite field `F` of cardinality `q = Nat.card F`, the number of normalized trailing-one
vectors in `Fin t → F` is `∑ r ∈ Finset.range t, q ^ r`. -/
theorem natCard_normalizedLastOne (F : Type*) [Field F] [Finite F] (t : ℕ) :
    Nat.card (NormalizedLastOne F t) = ∑ r ∈ Finset.range t, Nat.card F ^ r := by
  cases nonempty_fintype F
  classical
  rw [Nat.card_congr (normalizedLastOneEquivSigmaPrefix F t), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  simp_rw [Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card]
  exact Fin.sum_univ_eq_sum_range (fun r ↦ Fintype.card F ^ r) t

/-- Over a finite field `F` with `[Fintype F]`, the `Fintype.card` of `NormalizedLastOne F t` is
`∑ r ∈ Finset.range t, Fintype.card F ^ r`. -/
theorem card_normalizedLastOne (F : Type*) [Field F] [Fintype F] (t : ℕ)
    [Fintype (NormalizedLastOne F t)] :
    Fintype.card (NormalizedLastOne F t) = ∑ r ∈ Finset.range t, Fintype.card F ^ r := by
  rw [← Nat.card_eq_fintype_card, natCard_normalizedLastOne, Nat.card_eq_fintype_card]

/-- Every one-dimensional subspace `K ≤ (Fin t → F)` contains a unique normalized trailing-one
vector `a : NormalizedLastOne F t`. -/
theorem existsUnique_normalizedLastOne_of_finrank_eq_one {F : Type*} [Field F] {t : ℕ}
    {K : Submodule F (Fin t → F)} (hK : Module.finrank F K = 1) :
    ∃! a : NormalizedLastOne F t, a.1 ∈ K := by
  have hne : K ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hK; exact one_ne_zero hK.symm
  obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨j, hjne, hjmax⟩ :=
    wellFounded_gt.has_min {i : Fin t | x i ≠ 0} (Function.ne_iff.mp hx0)
  let a₀ : Fin t → F := (x j)⁻¹ • x
  have ha₀K : a₀ ∈ K := K.smul_mem _ hxK
  have ha₀j : a₀ j = 1 := by simp [a₀, inv_mul_cancel₀ hjne]
  have ha₀gt : ∀ i > j, a₀ i = 0 := fun i hi ↦ by
    have hi0 : x i = 0 := Classical.not_not.mp fun hne' ↦ hjmax i hne' hi
    simp [a₀, hi0]
  have ha₀ne : a₀ ≠ 0 := fun h0 ↦ by simp [h0] at ha₀j
  let a : NormalizedLastOne F t := ⟨a₀, ha₀ne, j, ha₀j, ha₀gt⟩
  refine ⟨a, ha₀K, fun b hbK ↦ ?_⟩
  have hKspan : K = F ∙ a₀ := by
    refine (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ha₀K)) ?_).symm
    rw [finrank_span_singleton ha₀ne, hK]
  obtain ⟨c, hbc⟩ := Submodule.mem_span_singleton.mp (hKspan ▸ hbK)
  obtain ⟨j', hj'1, hj'0⟩ := b.2.2
  have hc_eq : b.1 = c • a₀ := hbc.symm
  rcases lt_trichotomy j j' with hlt | rfl | hgt
  · have h0 := congrFun hc_eq j'
    simp [hj'1, ha₀gt j' hlt] at h0
  · have h1 := congrFun hc_eq j
    simp only [hj'1, Pi.smul_apply, smul_eq_mul, ha₀j, mul_one] at h1
    subst h1
    exact Subtype.ext (by simp [a, hc_eq])
  · have h0 := congrFun hc_eq j
    simp only [hj'0 j hgt, Pi.smul_apply, smul_eq_mul, ha₀j, mul_one] at h0
    have hc0 : c = 0 := h0.symm
    rw [hc0, zero_smul] at hc_eq
    exact False.elim (b.2.1 hc_eq)

/-- Over a finite field `F` of cardinality `q = Fintype.card F`, the number of vectors
`v : Fin (t' + 1) → F` with `dotProduct a.1 v ≠ 0` is `q ^ t' * (q - 1)`. -/
theorem natCard_dotProduct_ne_zero {F : Type*} [Field F] [Fintype F] {t' : ℕ}
    (a : NormalizedLastOne F (t' + 1)) :
    Nat.card {v : Fin (t' + 1) → F // dotProduct a.1 v ≠ 0} =
      Fintype.card F ^ t' * (Fintype.card F - 1) := by
  classical
  obtain ⟨j, hj1, _⟩ := a.2.2
  let e : {v : Fin (t' + 1) → F // dotProduct a.1 v ≠ 0} ≃
      (Fin t' → F) × {c : F // c ≠ 0} :=
    { toFun := fun v ↦ (fun i ↦ v.1 (j.succAbove i), ⟨dotProduct a.1 v.1, v.2⟩)
      invFun := fun ⟨u, c⟩ ↦
        let s := ∑ i : Fin t', a.1 (j.succAbove i) * u i
        let v := Fin.insertNth j (c.1 - s) u
        ⟨v, by
          have hdot : dotProduct a.1 v = c.1 := by
            rw [dotProduct, Fin.sum_univ_succAbove _ j]
            simp only [v, Fin.insertNth_apply_same, hj1, one_mul,
              Fin.insertNth_apply_succAbove]
            ring
          rw [hdot]; exact c.2⟩
      left_inv := fun v ↦ by
        apply Subtype.ext
        ext k
        by_cases hk : k = j
        · subst hk
          have hdot : dotProduct a.1 v.1 =
              v.1 k + ∑ i : Fin t', a.1 (k.succAbove i) * v.1 (k.succAbove i) := by
            rw [dotProduct, Fin.sum_univ_succAbove _ k, hj1, one_mul]
          dsimp only
          rw [Fin.insertNth_apply_same, hdot]
          ring
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
          simp [Fin.insertNth_apply_succAbove]
      right_inv := fun ⟨u, c⟩ ↦ by
        apply Prod.ext
        · ext k; simp [Fin.insertNth_apply_succAbove]
        · apply Subtype.ext
          dsimp only
          rw [dotProduct, Fin.sum_univ_succAbove _ j]
          simp only [Fin.insertNth_apply_same, hj1, one_mul, Fin.insertNth_apply_succAbove]
          ring }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin]
  congr 1
  have h := Fintype.card_subtype_compl (fun c : F ↦ c = 0)
  simp only [Fintype.card_unique] at h
  convert h using 2

/-- `Fintype.card` form of `natCard_dotProduct_ne_zero`. -/
theorem card_dotProduct_ne_zero {F : Type*} [Field F] [Fintype F] {t' : ℕ}
    (a : NormalizedLastOne F (t' + 1))
    [Fintype {v : Fin (t' + 1) → F // dotProduct a.1 v ≠ 0}] :
    Fintype.card {v : Fin (t' + 1) → F // dotProduct a.1 v ≠ 0} =
      Fintype.card F ^ t' * (Fintype.card F - 1) := by
  rw [← Nat.card_eq_fintype_card, natCard_dotProduct_ne_zero]

end NormalizedLastOne

/-! ### Motzkin Path Step Deletions -/

section MotzkinDeletions

/-- Every nonempty closed Motzkin path has a first step different from `.up`. -/
theorem exists_first_step_ne_up {n : ℕ} (hn : 0 < n) (P : MotzkinPath n) :
    ∃ j₀ : Fin n, P.step j₀ ≠ .up ∧ ∀ j < j₀, P.step j = .up := by
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ P.step j ≠ .up
  have hS : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hemp' : ∀ j : Fin n, P.step j = .up := fun j ↦
      not_not.mp ((Finset.filter_eq_empty_iff.mp hemp) (Finset.mem_univ j))
    have hup : upCount P = n := by
      rw [upCount_def, Finset.filter_true_of_mem fun j _ ↦ hemp' j,
        Finset.card_univ, Fintype.card_fin]
    have h1 := upCount_eq_downCount P
    have h2 := two_mul_downCount_le P
    omega
  refine ⟨S.min' hS, (Finset.mem_filter.mp (S.min'_mem hS)).2, fun j hj ↦ ?_⟩
  by_contra hne
  exact absurd (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)) (not_le_of_gt hj)

/-- If the first `t` steps of `P : MotzkinPath n` are `.up`, then `P.height t = t`. -/
theorem height_eq_of_forall_lt_up {n : ℕ} (P : MotzkinPath n) :
    ∀ (t : ℕ) (ht : t ≤ n), (∀ j : Fin n, j.val < t → P.step j = .up) →
      P.height ⟨t, Nat.lt_succ_of_le ht⟩ = t
  | 0, _, _ => P.height_zero
  | t + 1, ht, hup => by
    have hprev := height_eq_of_forall_lt_up P t (Nat.le_of_succ_le ht)
      (fun j hj ↦ hup j (Nat.lt_succ_of_lt hj))
    have hstep := P.nextHeight?_height_castSucc ⟨t, ht⟩
    have hj : P.step ⟨t, ht⟩ = .up := hup ⟨t, ht⟩ (Nat.lt_succ_self t)
    rw [hj, Combinatorics.MotzkinStep.nextHeight?_up] at hstep
    change _ = some (P.height ⟨t + 1, Nat.lt_succ_of_le ht⟩) at hstep
    have hcast : (⟨t, ht⟩ : Fin n).castSucc = ⟨t, Nat.lt_succ_of_le (Nat.le_of_succ_le ht)⟩ :=
      rfl
    rw [hcast, hprev] at hstep
    exact (Option.some.inj hstep).symm

/-- Delete a level step at index `i` from a `MotzkinPath`. -/
def deleteStepLevel : ∀ {m j l : ℕ} (ω : Combinatorics.MotzkinPath (m + 1) j l)
    (i : Fin (m + 1)), ω.step i = .level → Combinatorics.MotzkinPath m j l
  | _, _, _, .cons .up _ _, ⟨0, _⟩, hi => False.elim (by cases hi)
  | _, _, _, .cons .down _ _, ⟨0, _⟩, hi => False.elim (by cases hi)
  | _, _, _, .cons .level hs tail, ⟨0, _⟩, _ => castPath (Option.some.inj hs).symm rfl tail
  | 0, _, _, .cons _ _ _, ⟨_ + 1, hlt⟩, _ => False.elim (by omega)
  | _ + 1, _, _, .cons s hs tail, ⟨i' + 1, hlt⟩, hi =>
    .cons s hs (deleteStepLevel tail ⟨i', Nat.lt_of_succ_lt_succ hlt⟩ hi)

private lemma step_castPath' {p j₁ j₂ l₁ l₂ : ℕ} (hj : j₁ = j₂) (hl : l₁ = l₂)
    (ω : Combinatorics.MotzkinPath p j₁ l₁) : (castPath hj hl ω).step = ω.step := by
  subst hj hl; rfl

private lemma weight_castPath' {R : Type*} [Mul R] [One R] (b lam : ℕ → R)
    {p j₁ j₂ l₁ l₂ : ℕ} (hj : j₁ = j₂) (hl : l₁ = l₂)
    (ω : Combinatorics.MotzkinPath p j₁ l₁) :
    (castPath hj hl ω).weight b lam = ω.weight b lam := by
  subst hj hl; rfl

/-- Step sequence of `deleteStepLevel ω i hi`. -/
@[simp] theorem step_deleteStepLevel : ∀ {m j l : ℕ}
    (ω : Combinatorics.MotzkinPath (m + 1) j l) (i : Fin (m + 1)) (hi : ω.step i = .level)
    (c : Fin m), (deleteStepLevel ω i hi).step c = ω.step (i.succAbove c)
  | _, _, _, .cons .up _ _, ⟨0, _⟩, hi, _ => False.elim (by cases hi)
  | _, _, _, .cons .down _ _, ⟨0, _⟩, hi, _ => False.elim (by cases hi)
  | _, _, _, .cons .level hs tail, ⟨0, _⟩, _, c => by
    simp only [deleteStepLevel, step_castPath']
    rfl
  | 0, _, _, .cons _ _ _, ⟨_ + 1, hlt⟩, _, _ => False.elim (by omega)
  | _ + 1, _, _, .cons s hs tail, ⟨i' + 1, hlt⟩, hi, c => by
    refine Fin.cases ?_ (fun c' ↦ ?_) c
    · simp [deleteStepLevel]
    · have ih := step_deleteStepLevel tail ⟨i', Nat.lt_of_succ_lt_succ hlt⟩ hi c'
      simp only [deleteStepLevel, Combinatorics.MotzkinPath.step_cons_succ, ih]
      change tail.step _ = _
      have heq : (⟨i' + 1, hlt⟩ : Fin (_ + 2)).succAbove c'.succ =
          (Fin.succAbove ⟨i', Nat.lt_of_succ_lt_succ hlt⟩ c').succ := by
        ext
        simp only [Fin.succAbove]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; rw [Fin.lt_def] at h1 h2; simp at h1 h2; omega
        · exfalso; rw [Fin.lt_def] at h1 h2; simp at h1 h2; omega
        · rfl
      rw [heq]; rfl

/-- Deleting a level step preserves `downCount`. -/
theorem downCount_deleteStepLevel {m : ℕ} (P : MotzkinPath (m + 1))
    (j₀ : Fin (m + 1)) (hj₀ : P.step j₀ = .level) :
    downCount (deleteStepLevel P j₀ hj₀) = downCount P := by
  classical
  rw [downCount_def, downCount_def]
  refine Finset.card_bij (fun c _ ↦ j₀.succAbove c) ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨Finset.mem_univ _, by rw [← step_deleteStepLevel P j₀ hj₀ c]; exact hc.2⟩
  · intro c₁ _ c₂ _ h
    exact Fin.succAbove_right_injective h
  · intro c hc
    rw [Finset.mem_filter] at hc
    have hne : c ≠ j₀ := fun heq ↦ by rw [heq, hj₀] at hc; cases hc.2
    obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hne
    refine ⟨c', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [step_deleteStepLevel P j₀ hj₀ c']
    exact hc.2

private lemma weight_deleteStepLevel {R : Type*} [CommSemiring R] (b lam : ℕ → R) :
    ∀ {m j l : ℕ} (ω : Combinatorics.MotzkinPath (m + 1) j l)
      (i : Fin (m + 1)) (hi : ω.step i = .level),
      ω.weight b lam = b (ω.height i.castSucc) * (deleteStepLevel ω i hi).weight b lam
  | _, _, _, .cons .up _ _, ⟨0, _⟩, hi => False.elim (by cases hi)
  | _, _, _, .cons .down _ _, ⟨0, _⟩, hi => False.elim (by cases hi)
  | _, _, _, .cons .level hs tail, ⟨0, _⟩, _ => by
    simp only [deleteStepLevel, weight_castPath', Combinatorics.MotzkinPath.weight_cons,
      Combinatorics.MotzkinStep.weight_level]
    rfl
  | 0, _, _, .cons _ _ _, ⟨_ + 1, hlt⟩, _ => False.elim (by omega)
  | _ + 1, j, _, .cons s hs tail, ⟨i' + 1, hlt⟩, hi => by
    have ih := weight_deleteStepLevel b lam tail ⟨i', Nat.lt_of_succ_lt_succ hlt⟩ hi
    rw [Combinatorics.MotzkinPath.weight_cons, ih, deleteStepLevel,
      Combinatorics.MotzkinPath.weight_cons]
    have hh : (Combinatorics.MotzkinPath.cons s hs tail).height
        (⟨i' + 1, hlt⟩ : Fin (_ + 2)).castSucc =
        tail.height (⟨i', Nat.lt_of_succ_lt_succ hlt⟩ : Fin (_ + 1)).castSucc := by
      change (Combinatorics.MotzkinPath.cons s hs tail).height
        (⟨i', Nat.lt_of_succ_lt_succ hlt⟩ : Fin (_ + 1)).castSucc.succ = _
      rw [Combinatorics.MotzkinPath.height_cons_succ]
    rw [hh, mul_left_comm]

/-- Weight factorization under `deleteStepLevel`. -/
theorem motzkinWeight_deleteStepLevel {R : Type*} [CommSemiring R] (q : R) {m : ℕ}
    (P : MotzkinPath (m + 1)) (j₀ : Fin (m + 1)) (hj₀ : P.step j₀ = .level) :
    motzkinWeight q P =
      q ^ (P.height j₀.castSucc) * motzkinWeight q (deleteStepLevel P j₀ hj₀) := by
  simpa [motzkinWeight_def, motzkinStepWeight_level] using
    weight_deleteStepLevel (fun y ↦ motzkinStepWeight q y .level)
      (fun y ↦ motzkinStepWeight q y .down) P j₀ hj₀

/-- Delete an adjacent `up`-`down` step pair at indices `t'` and `t' + 1` from a `MotzkinPath`. -/
def deleteStepUpDown : ∀ {m j l : ℕ} (ω : Combinatorics.MotzkinPath (m + 2) j l)
    (t' : ℕ) (ht' : t' + 1 < m + 2),
    ω.step ⟨t', by omega⟩ = .up → ω.step ⟨t' + 1, ht'⟩ = .down →
    Combinatorics.MotzkinPath m j l
  | _, _, _, .cons .level _ _, 0, _, h1, _ => False.elim (by cases h1)
  | _, _, _, .cons .down _ _, 0, _, h1, _ => False.elim (by cases h1)
  | _, _, _, .cons .up _ (.cons .up _ _), 0, _, _, h2 => False.elim (by cases h2)
  | _, _, _, .cons .up _ (.cons .level _ _), 0, _, _, h2 => False.elim (by cases h2)
  | _, j, _, .cons .up hs₁ (.cons .down hs₂ tail), 0, _, _, _ =>
    have hjk : _ = j := by
      have h1 := Option.some.inj hs₁
      subst h1
      exact (Option.some.inj hs₂).symm
    castPath hjk rfl tail
  | 0, _, _, .cons _ _ _, _ + 1, ht', _, _ => False.elim (by omega)
  | _ + 1, _, _, .cons s hs tail, t'' + 1, ht', h1, h2 =>
    .cons s hs (deleteStepUpDown tail t'' (by omega) h1 h2)

/-- Step sequence of `deleteStepUpDown ω t' ht' h1 h2`. -/
@[simp] theorem step_deleteStepUpDown : ∀ {m j l : ℕ}
    (ω : Combinatorics.MotzkinPath (m + 2) j l) (t' : ℕ) (ht' : t' + 1 < m + 2)
    (h1 : ω.step ⟨t', by omega⟩ = .up) (h2 : ω.step ⟨t' + 1, ht'⟩ = .down) (c : Fin m),
    (deleteStepUpDown ω t' ht' h1 h2).step c =
      if c.val < t' then ω.step ⟨c.val, by omega⟩ else ω.step ⟨c.val + 2, by omega⟩
  | _, _, _, .cons .level _ _, 0, _, h1, _, _ => False.elim (by cases h1)
  | _, _, _, .cons .down _ _, 0, _, h1, _, _ => False.elim (by cases h1)
  | _, _, _, .cons .up _ (.cons .up _ _), 0, _, _, h2, _ => False.elim (by cases h2)
  | _, _, _, .cons .up _ (.cons .level _ _), 0, _, _, h2, _ => False.elim (by cases h2)
  | _, j, _, .cons .up hs₁ (.cons .down hs₂ tail), 0, _, _, _, c => by
    simp only [deleteStepUpDown, step_castPath', Nat.not_lt_zero, ↓reduceIte]
    rfl
  | 0, _, _, .cons _ _ _, _ + 1, ht', _, _, _ => False.elim (by omega)
  | _ + 1, _, _, .cons s hs tail, t'' + 1, ht', h1, h2, c => by
    refine Fin.cases ?_ (fun c' ↦ ?_) c
    · simp [deleteStepUpDown]
    · have ih := step_deleteStepUpDown tail t'' (by omega) h1 h2 c'
      simp only [Fin.val_succ, deleteStepUpDown, Combinatorics.MotzkinPath.step_cons_succ, ih]
      split_ifs with hlt hlt'
      · rfl
      · exfalso; omega
      · exfalso; omega
      · rfl

/-- Deleting an adjacent `up`-`down` pair decreases `downCount` by `1`. -/
theorem downCount_deleteStepUpDown {m : ℕ} (P : MotzkinPath (m + 2))
    (t' : ℕ) (ht' : t' + 1 < m + 2)
    (h1 : P.step ⟨t', by omega⟩ = .up) (h2 : P.step ⟨t' + 1, ht'⟩ = .down) :
    downCount P = downCount (deleteStepUpDown P t' ht' h1 h2) + 1 := by
  classical
  let P' := deleteStepUpDown P t' ht' h1 h2
  let j₀ : Fin (m + 2) := ⟨t' + 1, ht'⟩
  have hj₀_mem : j₀ ∈ Finset.univ.filter fun j : Fin (m + 2) ↦ P.step j = .down :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
  rw [downCount_def, downCount_def, ← Finset.card_erase_add_one hj₀_mem]
  congr 1
  refine (Finset.card_bij
    (fun (c : Fin m) _ ↦ if c.val < t' then ⟨c.val, by omega⟩ else ⟨c.val + 2, by omega⟩)
    ?_ ?_ ?_).symm
  · intro c hc
    rw [Finset.mem_filter] at hc
    rw [Finset.mem_erase, Finset.mem_filter]
    have hstep := step_deleteStepUpDown P t' ht' h1 h2 c
    split_ifs with hlt
    · refine ⟨Fin.ne_of_lt (by change c.val < t' + 1; omega), Finset.mem_univ _, ?_⟩
      exact (hc.2.symm.trans (hstep.trans (ite_eq_left hlt))).symm
    · refine ⟨Fin.ne_of_gt (by change t' + 1 < c.val + 2; omega), Finset.mem_univ _, ?_⟩
      exact (hc.2.symm.trans (hstep.trans (ite_eq_right hlt))).symm
  · intro c₁ _ c₂ _ heq
    split_ifs at heq with h₁ h₂ <;> simp only [Fin.mk.injEq] at heq <;> exact Fin.ext (by omega)
  · intro j hj
    rw [Finset.mem_erase, Finset.mem_filter] at hj
    have hj_ne1 : j.val ≠ t' + 1 := Fin.val_ne_of_ne hj.1
    have hj_ne0 : j.val ≠ t' := fun heq ↦ by
      have : j = ⟨t', by omega⟩ := Fin.ext heq
      rw [this, h1] at hj
      cases hj.2.2
    rcases lt_or_gt_of_ne hj_ne0 with hlt | hgt
    · refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [step_deleteStepUpDown P t' ht' h1 h2]; simp [hlt, hj.2.2]
      · simp [hlt]
    · have hge : t' + 2 ≤ j.val := by omega
      have hlt_m : j.val - 2 < m := by omega
      refine ⟨⟨j.val - 2, hlt_m⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [step_deleteStepUpDown P t' ht' h1 h2]
        have hnot : ¬ (⟨j.val - 2, hlt_m⟩ : Fin m).val < t' := by simp; omega
        rw [ite_eq_right hnot]
        convert hj.2.2 using 2; exact Fin.ext (by simp; omega)
      · have hnot : ¬ (⟨j.val - 2, hlt_m⟩ : Fin m).val < t' := by simp; omega
        rw [ite_eq_right hnot]
        exact Fin.ext (by simp; omega)

private lemma weight_deleteStepUpDown {R : Type*} [CommSemiring R] (b lam : ℕ → R) :
    ∀ {m j l : ℕ} (ω : Combinatorics.MotzkinPath (m + 2) j l)
      (t' : ℕ) (ht' : t' + 1 < m + 2)
      (h1 : ω.step ⟨t', by omega⟩ = .up) (h2 : ω.step ⟨t' + 1, ht'⟩ = .down),
      ω.weight b lam =
        lam (ω.height ⟨t', by omega⟩ + 1) * (deleteStepUpDown ω t' ht' h1 h2).weight b lam
  | _, _, _, .cons .level _ _, 0, _, h1, _ => False.elim (by cases h1)
  | _, _, _, .cons .down _ _, 0, _, h1, _ => False.elim (by cases h1)
  | _, _, _, .cons .up _ (.cons .up _ _), 0, _, _, h2 => False.elim (by cases h2)
  | _, _, _, .cons .up _ (.cons .level _ _), 0, _, _, h2 => False.elim (by cases h2)
  | _, j, _, .cons .up hs₁ (.cons .down hs₂ tail), 0, _, _, _ => by
    have h1 := Option.some.inj hs₁
    subst h1
    simp only [deleteStepUpDown, weight_castPath', Combinatorics.MotzkinPath.weight_cons,
      Combinatorics.MotzkinStep.weight_up, Combinatorics.MotzkinStep.weight_down, one_mul]
    change lam (j + 1) * tail.weight b lam =
      lam ((Combinatorics.MotzkinPath.cons .up hs₁ (.cons .down hs₂ tail)).height 0 + 1) *
        tail.weight b lam
    rw [Combinatorics.MotzkinPath.height_cons_zero]
  | 0, _, _, .cons _ _ _, _ + 1, ht', _, _ => False.elim (by omega)
  | _ + 1, _, _, .cons s hs tail, t'' + 1, ht', h1, h2 => by
    have ih := weight_deleteStepUpDown b lam tail t'' (by omega) h1 h2
    rw [Combinatorics.MotzkinPath.weight_cons, ih, deleteStepUpDown,
      Combinatorics.MotzkinPath.weight_cons]
    have hh : (Combinatorics.MotzkinPath.cons s hs tail).height ⟨t'' + 1, by omega⟩ =
        tail.height ⟨t'', by omega⟩ := by
      change (Combinatorics.MotzkinPath.cons s hs tail).height
        (⟨t'', by omega⟩ : Fin (_ + 2)).succ = _
      rw [Combinatorics.MotzkinPath.height_cons_succ]
    rw [hh, mul_left_comm]

/-- Weight factorization under `deleteStepUpDown`. -/
theorem motzkinWeight_deleteStepUpDown {R : Type*} [CommSemiring R] (q : R) {m : ℕ}
    (P : MotzkinPath (m + 2)) (t' : ℕ) (ht' : t' + 1 < m + 2)
    (h1 : P.step ⟨t', by omega⟩ = .up) (h2 : P.step ⟨t' + 1, ht'⟩ = .down) :
    motzkinWeight q P =
      (∑ r ∈ Finset.range (P.height ⟨t', by omega⟩ + 1),
        q ^ (P.height ⟨t', by omega⟩ + r)) *
        motzkinWeight q (deleteStepUpDown P t' ht' h1 h2) := by
  simpa [motzkinWeight_def, motzkinStepWeight_down_succ] using
    weight_deleteStepUpDown (fun y ↦ motzkinStepWeight q y .level)
      (fun y ↦ motzkinStepWeight q y .down) P t' ht' h1 h2

end MotzkinDeletions

/-! ### Reduced Row-Echelon Section, Rank, and Kernel Helpers -/

section RrefHelpers

/-- Left pivots of the row space of an RREF matrix `M` with nonzero rows coincide with `IsPivotCol
M`. -/
theorem leftPivots_span_iff_isPivotCol {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0)
    (j : Fin n) :
    j ∈ leftPivots (Submodule.span F (Set.range M)) ↔ IsPivotCol M j := by
  rw [mem_leftPivots_iff_mem_range_pivotCol, isPivotCol_iff_mem_range hM.isRowEchelon hM0]
  simp only [Set.mem_range]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨i.cast (hM.finrank_span_range hM0), by
    rw [← hi, pivotCol_span_eq hM hM0]⟩,
    fun ⟨i, hi⟩ ↦ ⟨i.cast (hM.finrank_span_range hM0).symm, by
      rw [pivotCol_span_eq hM hM0, ← hi]; simp [Fin.cast_cast]⟩⟩

/-- Characterization of `psiStep (span M) j = .level` as `¬ IsEssential M j`. -/
theorem psiStep_span_eq_level_iff {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0)
    (j : Fin n) :
    psiStep (Submodule.span F (Set.range M)) j = .level ↔ ¬ IsEssential M j := by
  rw [psiStep_eq_level_iff, leftPivots_span_iff_isPivotCol hM hM0 j,
    mem_rightPivots_span_iff hM hM0 j]
  by_cases hp : IsPivotCol M j <;> by_cases he : IsEssential M j <;> simp [hp, he]

/-- Characterization of `psiStep (span M) j = .up` as `IsEssential M j ∧ IsPivotCol M j`. -/
theorem psiStep_span_eq_up_iff {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0)
    (j : Fin n) :
    psiStep (Submodule.span F (Set.range M)) j = .up ↔ IsEssential M j ∧ IsPivotCol M j := by
  rw [psiStep_eq_up_iff, leftPivots_span_iff_isPivotCol hM hM0 j,
    mem_rightPivots_span_iff hM hM0 j]
  by_cases hp : IsPivotCol M j <;> by_cases he : IsEssential M j <;> simp [hp, he]

/-- Characterization of `psiStep (span M) j = .down` as `IsEssential M j ∧ ¬ IsPivotCol M j`. -/
theorem psiStep_span_eq_down_iff {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0)
    (j : Fin n) :
    psiStep (Submodule.span F (Set.range M)) j = .down ↔
      IsEssential M j ∧ ¬ IsPivotCol M j := by
  rw [psiStep_eq_down_iff, leftPivots_span_iff_isPivotCol hM hM0 j,
    mem_rightPivots_span_iff hM hM0 j]
  by_cases hp : IsPivotCol M j <;> by_cases he : IsEssential M j <;> simp [hp, he]

/-- The row space of an RREF matrix `M` with nonzero rows is primary iff `IsPrimaryMatrix M`. -/
theorem isPrimary_span_iff_isPrimaryMatrix {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) :
    IsPrimary (Submodule.span F (Set.range M)) ↔ IsPrimaryMatrix M := by
  rw [isPrimary_iff_subsetCols_empty, Finset.eq_empty_iff_forall_notMem, isPrimaryMatrix_def]
  simp only [mem_subsetCols, psiStep_span_eq_level_iff hM hM0,
    leftPivots_span_iff_isPivotCol hM hM0]
  exact ⟨fun h j hne hp ↦ h j ⟨hne, hp⟩, fun h j ⟨hne, hp⟩ ↦ h j hne hp⟩


/-- Rank of `sectionMatrix` is invariant under `Fin.cast` reindexing of rows. -/
theorem rank_sectionMatrix_submatrix_finCast {F : Type*} [Field F] {k k' n : ℕ}
    (hkk' : k' = k) (M : Matrix (Fin k) (Fin n) F) (j : Fin n) :
    (sectionMatrix (M.submatrix (Fin.cast hkk') id) j).rank = (sectionMatrix M j).rank := by
  subst hkk'; rfl

/-- The rank of `sectionMatrix M j` equals `(psiPath (span M)).height j.succ`. -/
theorem rank_sectionMatrix_span {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0)
    (j : Fin n) :
    (sectionMatrix M j).rank = (psiPath (Submodule.span F (Set.range M))).height j.succ := by
  rw [psiPath_height_succ, rrefOfSubspace_span_eq hM hM0,
    rank_sectionMatrix_submatrix_finCast (hM.finrank_span_range hM0) M j]

/-- Any strictly increasing map `f : Fin k → Fin n` satisfies `i.val ≤ (f i).val`. -/
theorem strictMono_le_val {k n : ℕ} {f : Fin k → Fin n} (hf : StrictMono f) (i : Fin k) :
    i.val ≤ (f i).val := by
  cases k with
  | zero => exact i.elim0
  | succ _ =>
    refine Fin.induction (Nat.zero_le _) (fun {j} hj ↦ ?_) i
    have hlt : (f j.castSucc).val < (f j.succ).val :=
      hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.val) : j.castSucc < j.succ)
    rw [Fin.val_castSucc] at hj; rw [Fin.val_succ]; omega

/-- When the first `t` columns are pivotal in an RREF matrix `M` with nonzero rows, `t ≤ k` and
the first `t` leading pivots satisfy `matrixPivotCol _ _ r = r`. -/
theorem pivotCol_prefix_eq {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0)
    {t : ℕ} (htn : t ≤ n) (hpiv : ∀ j : Fin n, j.val < t → IsPivotCol M j) :
    t ≤ k ∧ ∀ r : Fin k, (hr : r.val < t) →
      matrixPivotCol hM.isRowEchelon hM0 r = ⟨r.val, lt_of_lt_of_le hr htn⟩ := by
  let p := matrixPivotCol hM.isRowEchelon hM0
  have hp_mono := strictMono_matrixPivotCol hM.isRowEchelon hM0
  have hp_range := isPivotCol_iff_mem_range hM.isRowEchelon hM0
  have htk : t ≤ k := by
    let g : Fin t → Fin k := fun i ↦
      Classical.choose ((hp_range ⟨i.val, lt_of_lt_of_le i.isLt htn⟩).mp
        (hpiv ⟨i.val, lt_of_lt_of_le i.isLt htn⟩ i.isLt))
    have hg : Function.Injective g := fun i₁ i₂ h ↦ by
      have h1 := Classical.choose_spec ((hp_range ⟨i₁.val, lt_of_lt_of_le i₁.isLt htn⟩).mp
        (hpiv ⟨i₁.val, lt_of_lt_of_le i₁.isLt htn⟩ i₁.isLt))
      have h2 := Classical.choose_spec ((hp_range ⟨i₂.val, lt_of_lt_of_le i₂.isLt htn⟩).mp
        (hpiv ⟨i₂.val, lt_of_lt_of_le i₂.isLt htn⟩ i₂.isLt))
      change p (g i₁) = _ at h1
      change p (g i₂) = _ at h2
      rw [h, h2] at h1
      exact Fin.ext (congrArg Fin.val h1).symm
    simpa using Fintype.card_le_of_injective g hg
  refine ⟨htk, ?_⟩
  have hval : ∀ (m : ℕ) (hmt : m < t) (r : Fin k), r.val = m →
      p r = ⟨m, lt_of_lt_of_le hmt htn⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hmt r hr
      subst hr
      obtain ⟨r', hr'⟩ := (hp_range ⟨r.val, lt_of_lt_of_le hmt htn⟩).mp
        (hpiv ⟨r.val, lt_of_lt_of_le hmt htn⟩ hmt)
      rcases lt_trichotomy r' r with hlt | rfl | hgt
      · have hprev := ih r'.val hlt (lt_trans hlt hmt) r' rfl
        change p r' = _ at hprev
        change p r' = _ at hr'
        rw [hprev] at hr'
        have heq : r'.val = r.val := by simpa using congrArg Fin.val hr'
        have hr_lt : r'.val < r.val := hlt
        omega
      · exact hr'
      · have hle : r.val ≤ (p r).val := strictMono_le_val hp_mono r
        have hflt : (p r).val < (p r').val := hp_mono hgt
        change p r' = _ at hr'
        rw [hr'] at hflt
        exact absurd (by simpa using hflt : (p r).val < r.val) (not_lt_of_ge hle)
  exact fun r hr ↦ hval r.val hr r rfl

/-- When columns `< t` are pivotal and column `t` is nonpivotal, rows `r ≥ t` have pivot columns
`> t`, `sectionRows M ⟨t, ht⟩ = t`, and `M r ⟨t, ht⟩ = 0` for all `r ≥ t`. -/
theorem pivotCol_ge_lt_and_sectionRows_eq {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0)
    {t : ℕ} (ht : t < n) (hpiv : ∀ j : Fin n, j.val < t → IsPivotCol M j)
    (hnp : ¬ IsPivotCol M ⟨t, ht⟩) :
    (∀ r : Fin k, t ≤ r.val → ⟨t, ht⟩ < matrixPivotCol hM.isRowEchelon hM0 r) ∧
      sectionRows M ⟨t, ht⟩ = t ∧
      (∀ r : Fin k, t ≤ r.val → M r ⟨t, ht⟩ = 0) := by
  obtain ⟨htk, hpref⟩ := pivotCol_prefix_eq hM hM0 (Nat.le_of_lt ht) hpiv
  let p := matrixPivotCol hM.isRowEchelon hM0
  have hp_mono := strictMono_matrixPivotCol hM.isRowEchelon hM0
  have hgt : ∀ r : Fin k, t ≤ r.val → ⟨t, ht⟩ < p r := fun r hr ↦ by
    have hne : p r ≠ ⟨t, ht⟩ := fun heq ↦
      hnp ((isPivotCol_iff_mem_range hM.isRowEchelon hM0 ⟨t, ht⟩).mpr ⟨r, heq⟩)
    cases t with
    | zero => exact lt_of_le_of_ne (Fin.mk_le_mk.mpr (Nat.zero_le _)) (Ne.symm hne)
    | succ t' =>
      have hr₀ : (⟨t', by omega⟩ : Fin k) < r := Fin.mk_lt_mk.mpr (by omega)
      have hlt : t' < (p r).val := by
        have hlt' : (p ⟨t', by omega⟩).val < (p r).val := hp_mono hr₀
        have hp0 : p ⟨t', by omega⟩ = ⟨t', by omega⟩ :=
          hpref ⟨t', by omega⟩ (Nat.lt_succ_self t')
        rw [hp0] at hlt'
        exact hlt'
      have hne_val : (p r).val ≠ t' + 1 := Fin.val_ne_of_ne hne
      have hlt_succ : t' + 1 < (p r).val := by omega
      exact Fin.mk_lt_mk.mpr hlt_succ
  have hrows : sectionRows M ⟨t, ht⟩ = t := by
    classical
    rw [sectionRows_eq_card_le hM.isRowEchelon hM0 ⟨t, ht⟩]
    have hfilt : (Finset.univ.filter fun r : Fin k ↦ p r ≤ ⟨t, ht⟩) =
        (Finset.univ.filter fun r : Fin k ↦ r.val < t) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hle
        by_contra! hge
        exact absurd ((hgt r hge).trans_le hle) (lt_irrefl _)
      · intro hr
        have hpr := hpref r hr
        change p r = _ at hpr
        rw [hpr]
        exact Fin.mk_le_mk.mpr (Nat.le_of_lt hr)
    rw [hfilt]
    have himg : (Finset.univ.filter fun r : Fin k ↦ r.val < t) =
        (Finset.univ : Finset (Fin t)).map ⟨Fin.castLE htk, Fin.castLE_injective htk⟩ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk, Fin.ext_iff, Fin.val_castLE]
      exact ⟨fun hr ↦ ⟨⟨r.val, hr⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
    rw [himg, Finset.card_map, Finset.card_fin]
  have hzero : ∀ r : Fin k, t ≤ r.val → M r ⟨t, ht⟩ = 0 := fun r hr ↦
    (isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0 r).1 ⟨t, ht⟩ (hgt r hr)
  exact ⟨hgt, hrows, hzero⟩

private lemma range_mulVecLin_eq_top_of_rank_eq {F : Type*} [Field F] {t c : ℕ}
    {A : Matrix (Fin t) (Fin c) F} (hA : A.rank = t) :
    LinearMap.range A.mulVecLin = ⊤ := by
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols, hA, Module.finrank_fin_fun]

/-- If a `(t' + 1) × c` matrix `A` has rank `t'`, its left nullspace `ker (Aᵀ).mulVecLin` has
dimension `1`. -/
theorem finrank_ker_transpose_mulVecLin {F : Type*} [Field F] {t' c : ℕ}
    {A : Matrix (Fin (t' + 1)) (Fin c) F} (hA : A.rank = t') :
    Module.finrank F (LinearMap.ker (Aᵀ).mulVecLin) = 1 := by
  have hnull := LinearMap.finrank_range_add_finrank_ker (Aᵀ).mulVecLin
  have hrange : Module.finrank F (LinearMap.range (Aᵀ).mulVecLin) = t' := by
    rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols, Matrix.rank_transpose, hA]
  rw [hrange, Module.finrank_fin_fun] at hnull
  omega

/-- For a rank-`t'` matrix `A` with `t' + 1` rows and nonzero left-null vector `a`, a vector `v`
lies outside the column space of `A` iff `dotProduct a v ≠ 0`. -/
theorem notMem_range_mulVecLin_iff_dotProduct_ne_zero {F : Type*} [Field F] {t' c : ℕ}
    {A : Matrix (Fin (t' + 1)) (Fin c) F} (hA : A.rank = t')
    {a : Fin (t' + 1) → F} (ha0 : a ≠ 0) (haA : (Aᵀ).mulVec a = 0) (v : Fin (t' + 1) → F) :
    v ∉ LinearMap.range A.mulVecLin ↔ dotProduct a v ≠ 0 := by
  let φ : (Fin (t' + 1) → F) →ₗ[F] F :=
    { toFun := fun x ↦ dotProduct a x
      map_add' := fun x y ↦ dotProduct_add a x y
      map_smul' := fun r x ↦ by simp [dotProduct_smul] }
  have hle : LinearMap.range A.mulVecLin ≤ LinearMap.ker φ := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    change dotProduct a (A *ᵥ y) = 0
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, haA, zero_dotProduct]
  have hrange_top : LinearMap.range φ = ⊤ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha0
    rw [eq_top_iff]
    intro y _
    refine ⟨(y * (a i)⁻¹) • Pi.single i 1, ?_⟩
    simp [φ, dotProduct_single, mul_assoc, inv_mul_cancel₀ hi]
  have hker_dim : Module.finrank F (LinearMap.ker φ) = t' := by
    have hnull := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange_top, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hnull
    omega
  have hrange_dim : Module.finrank F (LinearMap.range A.mulVecLin) = t' := by
    rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols, hA]
  have heq := Submodule.eq_of_le_of_finrank_eq hle (hrange_dim.trans hker_dim.symm)
  rw [heq, LinearMap.mem_ker]
  rfl

private lemma mem_span_earlier_rows_iff_of_colSpace {F : Type*} [Field F] {r₀ w w' : ℕ}
    (A : Matrix (Fin (r₀ + 1)) (Fin w) F) (B : Matrix (Fin (r₀ + 1)) (Fin w') F)
    (hB_sub : ∀ c' : Fin w', ∃ c : Fin w, ∀ r : Fin (r₀ + 1), B r c' = A r c)
    (hA_span : ∀ c : Fin w, ∃ y : Fin w' → F, ∀ r : Fin (r₀ + 1), A r c = (B *ᵥ y) r) :
    A (Fin.last r₀) ∈ Submodule.span F (Set.range fun i : Fin r₀ ↦ A i.castSucc) ↔
      B (Fin.last r₀) ∈ Submodule.span F (Set.range fun i : Fin r₀ ↦ B i.castSucc) := by
  rw [Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨β, hβ⟩
    refine ⟨β, funext fun c' ↦ ?_⟩
    obtain ⟨c, hc⟩ := hB_sub c'
    have hval := congrFun hβ c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval ⊢
    rw [hc (Fin.last r₀), ← hval]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hc i.castSucc]
  · rintro ⟨β, hβ⟩
    refine ⟨β, funext fun c ↦ ?_⟩
    obtain ⟨y, hy⟩ := hA_span c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hy (Fin.last r₀)]
    have hrow : ∀ c' : Fin w', B (Fin.last r₀) c' = ∑ i : Fin r₀, β i * B i.castSucc c' := by
      intro c'
      have hval := congrFun hβ c'
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
      exact hval.symm
    calc ∑ i : Fin r₀, β i * A i.castSucc c
        = ∑ i : Fin r₀, β i * (B *ᵥ y) i.castSucc :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hy i.castSucc]
      _ = ∑ i : Fin r₀, β i * (∑ c' : Fin w', B i.castSucc c' * y c') := rfl
      _ = ∑ c' : Fin w', (∑ i : Fin r₀, β i * B i.castSucc c') * y c' := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
      _ = ∑ c' : Fin w', B (Fin.last r₀) c' * y c' :=
          Finset.sum_congr rfl fun c' _ ↦ by rw [hrow c']
      _ = (B *ᵥ y) (Fin.last r₀) := rfl

/-- Column-space membership is preserved when deleting a row that is a linear combination of the
remaining rows (assuming `v` satisfies the same linear relation). -/
theorem mem_range_mulVecLin_deleteRow_iff {F : Type*} [Field F] {m k : ℕ}
    (r_del : Fin (m + 1)) (S : Matrix (Fin (m + 1)) (Fin k) F) (v : Fin (m + 1) → F)
    (α : Fin m → F)
    (hS_row : ∀ c : Fin k, S r_del c = ∑ i : Fin m, α i * S (r_del.succAbove i) c)
    (hv_row : v r_del = ∑ i : Fin m, α i * v (r_del.succAbove i)) :
    v ∈ LinearMap.range S.mulVecLin ↔
      (v ∘ r_del.succAbove) ∈ LinearMap.range (S.submatrix r_del.succAbove id).mulVecLin := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, funext fun i ↦ ?_⟩
    simpa [Matrix.mulVec, dotProduct] using congrFun hy (r_del.succAbove i)
  · rintro ⟨y, hy⟩
    refine ⟨y, funext fun r ↦ ?_⟩
    by_cases hr : r = r_del
    · subst hr
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      calc ∑ c : Fin k, S r c * y c
          = ∑ c : Fin k, (∑ i : Fin m, α i * S (r.succAbove i) c) * y c :=
            Finset.sum_congr rfl fun c _ ↦ by rw [hS_row c]
        _ = ∑ i : Fin m, α i * (∑ c : Fin k, S (r.succAbove i) c * y c) := by
            simp_rw [Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]
        _ = ∑ i : Fin m, α i * v (r.succAbove i) :=
            Finset.sum_congr rfl fun i _ ↦ by
              have hvi := congrFun hy i
              simpa [Matrix.mulVec, dotProduct] using congrArg (α i * ·) hvi
        _ = v r := hv_row.symm
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hr
      simpa [Matrix.mulVec, dotProduct] using congrFun hy i

private lemma succAbove_castSucc_eq {r₀ : ℕ} (r_del : Fin (r₀ + 1)) (i : Fin r₀) :
    r_del.castSucc.succAbove i.castSucc = (r_del.succAbove i).castSucc := by
  ext
  simp only [Fin.succAbove, Fin.val_castSucc]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; rw [Fin.lt_def] at h1 h2; simp at h1 h2; omega
  · exfalso; rw [Fin.lt_def] at h1 h2; simp at h1 h2; omega
  · rfl

private lemma succAbove_last_eq {r₀ : ℕ} (r_del : Fin (r₀ + 1)) :
    r_del.castSucc.succAbove (Fin.last r₀) = Fin.last (r₀ + 1) := by
  ext
  simp only [Fin.succAbove]
  split_ifs with h
  · exfalso; rw [Fin.lt_def] at h; simp at h; omega
  · rfl

/-- Last-row dependence on earlier rows is preserved when deleting an earlier row `r_del.castSucc`
that lies in the span of the other earlier rows. -/
theorem mem_span_earlier_rows_deleteRow_iff {F : Type*} [Field F] {r₀ k : ℕ}
    (S : Matrix (Fin (r₀ + 2)) (Fin k) F) (r_del : Fin (r₀ + 1)) (α : Fin r₀ → F)
    (hS_row : ∀ c : Fin k, S r_del.castSucc c =
      ∑ i : Fin r₀, α i * S (r_del.succAbove i).castSucc c) :
    let S' : Matrix (Fin (r₀ + 1)) (Fin k) F := S.submatrix r_del.castSucc.succAbove id
    S (Fin.last (r₀ + 1)) ∈ Submodule.span F (Set.range fun i : Fin (r₀ + 1) ↦ S i.castSucc) ↔
      S' (Fin.last r₀) ∈ Submodule.span F (Set.range fun i : Fin r₀ ↦ S' i.castSucc) := by
  intro S'
  have hS'_last : S' (Fin.last r₀) = S (Fin.last (r₀ + 1)) := by
    ext c; dsimp [S']; rw [succAbove_last_eq]
  have hS'_row : ∀ i : Fin r₀, S' i.castSucc = S (r_del.succAbove i).castSucc := by
    intro i; ext c; dsimp [S']; rw [succAbove_castSucc_eq]
  rw [Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨β, hβ⟩
    refine ⟨fun i ↦ β (r_del.succAbove i) + β r_del * α i, funext fun c ↦ ?_⟩
    have hval := congrFun hβ c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval ⊢
    rw [hS'_last, ← hval, Fin.sum_univ_succAbove _ r_del, hS_row c]
    simp_rw [hS'_row, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    ring
  · rintro ⟨β', hβ'⟩
    let β : Fin (r₀ + 1) → F := Fin.insertNth r_del 0 β'
    refine ⟨β, funext fun c ↦ ?_⟩
    have hval := congrFun hβ' c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval ⊢
    rw [← hS'_last, ← hval, Fin.sum_univ_succAbove _ r_del]
    simp [β, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hS'_row]

/-- Deleting a row `S r_del` in the span of the remaining rows preserves `Matrix.rank`. -/
theorem rank_submatrix_succAbove_of_mem_span {F : Type*} [Field F] {m k : ℕ}
    (S : Matrix (Fin (m + 1)) (Fin k) F) (r_del : Fin (m + 1))
    (hmem : S r_del ∈ Submodule.span F (Set.range fun i : Fin m ↦ S (r_del.succAbove i))) :
    (S.submatrix r_del.succAbove id).rank = S.rank := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  have hrange : Set.range S.row =
      insert (S r_del) (Set.range (S.submatrix r_del.succAbove id).row) := by
    ext w
    simp only [Set.mem_range, Set.mem_insert_iff, Matrix.row_def]
    constructor
    · rintro ⟨r, rfl⟩
      by_cases hr : r = r_del
      · exact Or.inl (by subst hr; rfl)
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hr
        exact Or.inr ⟨i, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨r_del, rfl⟩
      · exact ⟨r_del.succAbove i, rfl⟩
  rw [hrange, Submodule.span_insert, sup_of_le_right]
  rw [Submodule.span_le, Set.singleton_subset_iff]
  exact hmem


end RrefHelpers

/-! ### Case (i): Level Step Bijection -/

section LevelStepCase

private def predFin {m : ℕ} (j₀ c : Fin (m + 1)) (hc : c ≠ j₀) : Fin m :=
  if h : c.val < j₀.val then ⟨c.val, by omega⟩ else ⟨c.val - 1, by
    have := c.isLt; have := Fin.val_ne_of_ne hc; omega⟩

private lemma succAbove_predFin {m : ℕ} (j₀ c : Fin (m + 1)) (hc : c ≠ j₀) :
    j₀.succAbove (predFin j₀ c hc) = c := by
  ext; simp only [predFin, Fin.succAbove]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; rw [Fin.lt_def] at h2; simp at h2; omega
  · exfalso; rw [Fin.lt_def] at h2; simp at h2; omega
  · have := Fin.val_ne_of_ne hc; simp; omega

private lemma predFin_strictMono {m : ℕ} {j₀ a b : Fin (m + 1)} (ha : a ≠ j₀) (hb : b ≠ j₀)
    (hab : a < b) : predFin j₀ a ha < predFin j₀ b hb := by
  rw [← j₀.succAbove_lt_succAbove_iff, succAbove_predFin, succAbove_predFin]; exact hab

/-- Transport equality of `Submodule.span F (Set.range _)` across `Fin.cast` row reindexing. -/
theorem span_range_submatrix_finCast {F : Type*} [Field F] {k k' n : ℕ} (h : k' = k)
    (M : Matrix (Fin k) (Fin n) F) :
    Submodule.span F (Set.range (M.submatrix (Fin.cast h) id)) =
      Submodule.span F (Set.range M) := by
  subst h; rfl

/-- Equality of `Combinatorics.MotzkinStep` values from equivalences with `.up` and `.down`. -/
theorem motzkinStep_eq_of_iff {s₁ s₂ : Combinatorics.MotzkinStep}
    (hup : s₁ = .up ↔ s₂ = .up) (hdown : s₁ = .down ↔ s₂ = .down) : s₁ = s₂ := by
  cases s₁ <;> cases s₂ <;> simp_all

private def levelDelCol {F : Type*} {k m : ℕ} (j₀ : Fin (m + 1))
    (M : Matrix (Fin k) (Fin (m + 1)) F) : Matrix (Fin k) (Fin m) F :=
  M.submatrix id j₀.succAbove

private def levelInsCol {F : Type*} [Zero F] {k m : ℕ} (j₀ : Fin (m + 1))
    (v : Fin j₀.val → F) (M' : Matrix (Fin k) (Fin m) F) : Matrix (Fin k) (Fin (m + 1)) F :=
  Matrix.of fun r c ↦
    Fin.insertNth (α := fun _ ↦ F) j₀ (if hr : r.val < j₀.val then v ⟨r.val, hr⟩ else 0) (M' r) c

private lemma levelDelCol_levelInsCol {F : Type*} [Zero F] {k m : ℕ} (j₀ : Fin (m + 1))
    (v : Fin j₀.val → F) (M' : Matrix (Fin k) (Fin m) F) :
    levelDelCol j₀ (levelInsCol j₀ v M') = M' := by
  ext r c; simp [levelDelCol, levelInsCol]

private lemma levelInsCol_apply_same {F : Type*} [Zero F] {k m : ℕ} (j₀ : Fin (m + 1))
    (v : Fin j₀.val → F) (M' : Matrix (Fin k) (Fin m) F) (r : Fin k) :
    levelInsCol j₀ v M' r j₀ = if hr : r.val < j₀.val then v ⟨r.val, hr⟩ else 0 := by
  simp [levelInsCol]

private lemma levelInsCol_apply_succAbove {F : Type*} [Zero F] {k m : ℕ} (j₀ : Fin (m + 1))
    (v : Fin j₀.val → F) (M' : Matrix (Fin k) (Fin m) F) (r : Fin k) (c' : Fin m) :
    levelInsCol j₀ v M' r (j₀.succAbove c') = M' r c' := by
  simp [levelInsCol]

private lemma levelDelCol_rref {F : Type*} [Field F] {k m : ℕ} (j₀ : Fin (m + 1))
    {M : Matrix (Fin k) (Fin (m + 1)) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0)
    (hnp : ¬ IsPivotCol M j₀) :
    (levelDelCol j₀ M).IsReducedRowEchelon ∧ (∀ i, levelDelCol j₀ M i ≠ 0) ∧
      ∀ c' : Fin m, IsPivotCol (levelDelCol j₀ M) c' ↔ IsPivotCol M (j₀.succAbove c') := by
  let M' := levelDelCol j₀ M
  let p := matrixPivotCol hM.isRowEchelon hM0
  have hp_ne : ∀ r : Fin k, p r ≠ j₀ := fun r h ↦
    hnp ((isPivotCol_iff_mem_range hM.isRowEchelon hM0 j₀).mpr ⟨r, h⟩)
  let p' : Fin k → Fin m := fun r ↦ predFin j₀ (p r) (hp_ne r)
  have hp'_mono : StrictMono p' := fun r₁ r₂ hr ↦
    predFin_strictMono (hp_ne r₁) (hp_ne r₂) (strictMono_matrixPivotCol hM.isRowEchelon hM0 hr)
  have hp'_lead : ∀ r : Fin k, M'.IsLeadingEntry r (p' r) := fun r ↦ by
    refine ⟨fun c' hc' ↦ ?_, ?_⟩
    · have hc'' := j₀.succAbove_lt_succAbove_iff.mpr hc'
      rw [succAbove_predFin] at hc''
      exact (isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0 r).1 _ hc''
    · change M r (j₀.succAbove (p' r)) ≠ 0
      rw [succAbove_predFin]; exact (isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0 r).2
  have hM' : M'.IsReducedRowEchelon := by
    refine isReducedRowEchelon_of_isLeadingEntry p' hp'_mono hp'_lead
      (fun r ↦ ?_) (fun r₁ r₂ hr ↦ ?_)
    · change M r (j₀.succAbove (p' r)) = 1
      rw [succAbove_predFin]; exact hM.eq_one (isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0 r)
    · change M r₁ (j₀.succAbove (p' r₂)) = 0
      rw [succAbove_predFin]
      exact hM.eq_zero hr (isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0 r₂)
  have hM'0 : ∀ i, M' i ≠ 0 := fun i ↦ (hp'_lead i).row_ne_zero
  have hpiv : ∀ c' : Fin m, IsPivotCol M' c' ↔ IsPivotCol M (j₀.succAbove c') := fun c' ↦ by
    rw [isPivotCol_iff_mem_range hM'.isRowEchelon hM'0,
      isPivotCol_iff_mem_range hM.isRowEchelon hM0,
      ← eq_matrixPivotCol_of_isLeadingEntry hM'.isRowEchelon hM'0 hp'_lead]
    constructor
    · rintro ⟨r, rfl⟩; exact ⟨r, (succAbove_predFin j₀ (p r) (hp_ne r)).symm⟩
    · rintro ⟨r, hr⟩
      change p r = _ at hr
      refine ⟨r, j₀.succAbove_right_injective ?_⟩
      rw [succAbove_predFin, hr]
  exact ⟨hM', hM'0, hpiv⟩

private lemma levelInsCol_rref {F : Type*} [Field F] {k m : ℕ} (j₀ : Fin (m + 1))
    (v : Fin j₀.val → F) {M' : Matrix (Fin k) (Fin m) F}
    (hM' : M'.IsReducedRowEchelon) (hM'0 : ∀ i, M' i ≠ 0)
    (hpiv_lt : ∀ c' : Fin m, c'.val < j₀.val → IsPivotCol M' c') :
    (levelInsCol j₀ v M').IsReducedRowEchelon ∧ (∀ i, levelInsCol j₀ v M' i ≠ 0) ∧
      ¬ IsPivotCol (levelInsCol j₀ v M') j₀ := by
  let M := levelInsCol j₀ v M'
  let p' := matrixPivotCol hM'.isRowEchelon hM'0
  obtain ⟨htk, hpref⟩ := pivotCol_prefix_eq hM' hM'0 (by omega : j₀.val ≤ m) hpiv_lt
  let p : Fin k → Fin (m + 1) := fun r ↦ j₀.succAbove (p' r)
  have hp_mono : StrictMono p := fun r₁ r₂ hr ↦
    j₀.succAbove_lt_succAbove_iff.mpr (strictMono_matrixPivotCol hM'.isRowEchelon hM'0 hr)
  have hp_lead : ∀ r : Fin k, M.IsLeadingEntry r (p r) := fun r ↦ by
    refine ⟨fun c hc ↦ ?_, ?_⟩
    · by_cases hcj : c = j₀
      · rw [hcj]
        have hge : j₀.val ≤ r.val := by
          by_contra! hr
          have hp'r := hpref r hr
          change p' r = _ at hp'r
          have hlt_cast : (⟨r.val, lt_of_lt_of_le hr (by omega)⟩ : Fin m).castSucc < j₀ :=
            Fin.mk_lt_mk.mpr hr
          have hps : (p r).val = r.val := by
            dsimp [p]
            rw [hp'r, Fin.succAbove_of_castSucc_lt j₀ _ hlt_cast]
            rfl
          have hc' : c.val < (p r).val := hc
          have hc_eq : c.val = j₀.val := congrArg Fin.val hcj
          omega
        simp [M, levelInsCol_apply_same, Nat.not_lt_of_ge hge]
      · obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hcj
        dsimp [M]; rw [levelInsCol_apply_succAbove]
        exact (isLeadingEntry_matrixPivotCol hM'.isRowEchelon hM'0 r).1 c'
          (j₀.succAbove_lt_succAbove_iff.mp hc)
    · dsimp [M, p]; rw [levelInsCol_apply_succAbove]
      exact (isLeadingEntry_matrixPivotCol hM'.isRowEchelon hM'0 r).2
  have hM : M.IsReducedRowEchelon := by
    refine isReducedRowEchelon_of_isLeadingEntry p hp_mono hp_lead (fun r ↦ ?_) (fun r₁ r₂ hr ↦ ?_)
    · dsimp [M, p]; rw [levelInsCol_apply_succAbove]
      exact hM'.eq_one (isLeadingEntry_matrixPivotCol hM'.isRowEchelon hM'0 r)
    · dsimp [M, p]; rw [levelInsCol_apply_succAbove]
      exact hM'.eq_zero hr (isLeadingEntry_matrixPivotCol hM'.isRowEchelon hM'0 r₂)
  have hM0 : ∀ i, M i ≠ 0 := fun i ↦ (hp_lead i).row_ne_zero
  have hnp : ¬ IsPivotCol M j₀ := by
    rw [isPivotCol_iff_mem_range hM.isRowEchelon hM0,
      ← eq_matrixPivotCol_of_isLeadingEntry hM.isRowEchelon hM0 hp_lead]
    rintro ⟨r, hr⟩; exact Fin.succAbove_ne j₀ (p' r) hr
  exact ⟨hM, hM0, hnp⟩

private lemma isEssential_cast_mp {F : Type*} [Field F] {k₁ k₂ n₁ n₂ : ℕ}
    {M₁ : Matrix (Fin k₁) (Fin n₁) F} {M₂ : Matrix (Fin k₂) (Fin n₂) F}
    {c₁ : Fin n₁} {c₂ : Fin n₂} (hpiv : IsPivotCol M₁ c₁ ↔ IsPivotCol M₂ c₂)
    (hrows : sectionRows M₁ c₁ = sectionRows M₂ c₂)
    (hwidth : n₁ - 1 - c₁.val = n₂ - 1 - c₂.val)
    (hcol : ∀ r, sectionCol M₁ c₁ r = sectionCol M₂ c₂ (r.cast hrows))
    (hmat : ∀ r d, sectionMatrix M₁ c₁ r d = sectionMatrix M₂ c₂ (r.cast hrows) (d.cast hwidth))
    (hlast : ∀ d, sectionLastRow M₁ c₁ d = sectionLastRow M₂ c₂ (d.cast hwidth)) :
    IsEssential M₁ c₁ → IsEssential M₂ c₂ := by
  by_cases hp : IsPivotCol M₁ c₁
  · rw [isEssential_iff_of_isPivotCol hp, isEssential_iff_of_isPivotCol (hpiv.mp hp),
      not_imp_not, Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
    rintro ⟨β, hβ⟩; refine ⟨fun i ↦ β ⟨i.val, by omega⟩, funext fun d₁ ↦ ?_⟩
    have hval := congrFun hβ (d₁.cast hwidth)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval ⊢
    rw [hlast d₁, ← hval]
    refine Finset.sum_bij (fun i _ ↦ ⟨i.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun i _ ↦ ?_)
    have hm := hmat ⟨i.val, by omega⟩ d₁
    have hcast : (⟨i.val, by omega⟩ : Fin (sectionRows M₁ c₁)).cast hrows =
        ⟨(⟨i.val, by omega⟩ : Fin (sectionRows M₂ c₂ - 1)).val, by omega⟩ := Fin.ext rfl
    rw [hcast] at hm; rw [hm]
  · rw [isEssential_iff_of_not_isPivotCol hp, isEssential_iff_of_not_isPivotCol (hpiv.not.mp hp),
      not_imp_not]
    rintro ⟨y₂, hy₂⟩; refine ⟨fun d₁ ↦ y₂ (d₁.cast hwidth), funext fun r₁ ↦ ?_⟩
    have hr := congrFun hy₂ (r₁.cast hrows)
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at hr ⊢
    rw [hcol r₁, ← hr]
    refine Finset.sum_bij (fun d₁ _ ↦ d₁.cast hwidth) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun d₂ _ ↦ ⟨d₂.cast hwidth.symm, Finset.mem_univ _, Fin.ext rfl⟩) (fun d₁ _ ↦ ?_)
    rw [hmat r₁ d₁]

/-- Transfer of `IsEssential` between two matrices whose sections at `c₁` and `c₂` agree up to
explicit `Fin.cast` reindexings. -/
theorem isEssential_cast_eq {F : Type*} [Field F] {k₁ k₂ n₁ n₂ : ℕ}
    {M₁ : Matrix (Fin k₁) (Fin n₁) F} {M₂ : Matrix (Fin k₂) (Fin n₂) F}
    {c₁ : Fin n₁} {c₂ : Fin n₂} (hpiv : IsPivotCol M₁ c₁ ↔ IsPivotCol M₂ c₂)
    (hrows : sectionRows M₁ c₁ = sectionRows M₂ c₂)
    (hwidth : n₁ - 1 - c₁.val = n₂ - 1 - c₂.val)
    (hcol : ∀ r : Fin (sectionRows M₁ c₁),
      sectionCol M₁ c₁ r = sectionCol M₂ c₂ (r.cast hrows))
    (hmat : ∀ (r : Fin (sectionRows M₁ c₁)) (d : Fin (n₁ - 1 - c₁.val)),
      sectionMatrix M₁ c₁ r d = sectionMatrix M₂ c₂ (r.cast hrows) (d.cast hwidth))
    (hlast : ∀ d : Fin (n₁ - 1 - c₁.val),
      sectionLastRow M₁ c₁ d = sectionLastRow M₂ c₂ (d.cast hwidth)) :
    IsEssential M₁ c₁ ↔ IsEssential M₂ c₂ :=
  ⟨isEssential_cast_mp hpiv hrows hwidth hcol hmat hlast,
    isEssential_cast_mp hpiv.symm hrows.symm hwidth.symm
      (fun r ↦ (congrArg (sectionCol M₂ c₂) (Fin.ext rfl)).trans (hcol (r.cast hrows.symm)).symm)
      (fun r d ↦ (congrArg₂ (sectionMatrix M₂ c₂) (Fin.ext rfl) (Fin.ext rfl)).trans
        (hmat (r.cast hrows.symm) (d.cast hwidth.symm)).symm)
      (fun d ↦ (congrArg (sectionLastRow M₂ c₂) (Fin.ext rfl)).trans
        (hlast (d.cast hwidth.symm)).symm)⟩

private lemma isEssential_levelDelCol_iff {F : Type*} [Field F] {k m : ℕ} (j₀ : Fin (m + 1))
    {M : Matrix (Fin k) (Fin (m + 1)) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0)
    (hpiv_lt : ∀ j : Fin (m + 1), j.val < j₀.val → IsPivotCol M j)
    (hnp : ¬ IsPivotCol M j₀) (hness_j₀ : ¬ IsEssential M j₀) (c' : Fin m) :
    IsEssential (levelDelCol j₀ M) c' ↔ IsEssential M (j₀.succAbove c') := by
  let M' := levelDelCol j₀ M
  obtain ⟨hM', hM'0, hpiv_iff⟩ := levelDelCol_rref j₀ hM hM0 hnp
  let c := j₀.succAbove c'
  have hrows : sectionRows M' c' = sectionRows M c := by
    classical
    rw [sectionRows_eq_card_le hM'.isRowEchelon hM'0 c',
      sectionRows_eq_card_le hM.isRowEchelon hM0 c]
    congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    let p := matrixPivotCol hM.isRowEchelon hM0
    have hp_ne : ∀ r, p r ≠ j₀ := fun r h ↦
      hnp ((isPivotCol_iff_mem_range hM.isRowEchelon hM0 j₀).mpr ⟨r, h⟩)
    have hlead : ∀ r, M'.IsLeadingEntry r (predFin j₀ (p r) (hp_ne r)) := fun r ↦
      ⟨fun d hd ↦ by
        have hd' := j₀.succAbove_lt_succAbove_iff.mpr hd; rw [succAbove_predFin] at hd'
        exact (isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0 r).1 _ hd',
        by change M r (j₀.succAbove _) ≠ 0; rw [succAbove_predFin]
           exact (isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0 r).2⟩
    rw [← eq_matrixPivotCol_of_isLeadingEntry hM'.isRowEchelon hM'0 hlead]
    change predFin j₀ (p r) (hp_ne r) ≤ c' ↔ p r ≤ c
    rw [← j₀.succAbove_le_succAbove_iff, succAbove_predFin]
  rcases lt_or_gt_of_ne (Fin.succAbove_ne j₀ c') with hcj₀ | hj₀c
  · have hlt_j₀ : c.val < j₀.val := hcj₀
    have hc'_cast : c'.castSucc < j₀ := by
      by_contra! h; have hs := Fin.succAbove_of_le_castSucc j₀ c' h
      change j₀.succAbove c' < j₀ at hcj₀; rw [hs] at hcj₀
      exact absurd (lt_of_le_of_lt (Fin.le_trans h (Fin.castSucc_le_succ c')) hcj₀) (lt_irrefl _)
    have hpiv_c : IsPivotCol M c := hpiv_lt c hlt_j₀
    have hpiv_c' : IsPivotCol M' c' := (hpiv_iff c').mpr hpiv_c
    rw [isEssential_iff_of_isPivotCol hpiv_c', isEssential_iff_of_isPivotCol hpiv_c]
    have hm : sectionRows M c = c.val + 1 := by
      obtain ⟨r₀, hr₀⟩ := hpiv_c
      have hpr₀ := (isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0 r₀).unique hr₀
      have hpre := pivotCol_prefix_eq hM hM0 (by omega : j₀.val ≤ m + 1) hpiv_lt
      have hr₀_eq : r₀.val = c.val := by
        have hlt_r₀ : r₀.val < j₀.val := by
          by_contra! hge
          have hge' := (pivotCol_ge_lt_and_sectionRows_eq hM hM0 j₀.isLt hpiv_lt hnp).1 r₀ hge
          rw [hpr₀] at hge'; exact absurd (lt_trans hge' hcj₀) (lt_irrefl _)
        have := congrArg Fin.val (hpre.2 r₀ hlt_r₀); rw [hpr₀] at this; exact this.symm
      rw [sectionRows_eq_of_isLeadingEntry hM.isRowEchelon hM0 hpr₀, hr₀_eq]
    have hm' : sectionRows M' c' = c.val + 1 := hrows.trans hm
    have hjm : sectionRows M j₀ = j₀.val :=
      (pivotCol_ge_lt_and_sectionRows_eq hM hM0 j₀.isLt hpiv_lt hnp).2.1
    rw [isEssential_iff_of_not_isPivotCol hnp, not_not] at hness_j₀
    obtain ⟨y₀, hy₀⟩ := hness_j₀
    let A := (sectionMatrix M c).submatrix (Fin.cast hm.symm) id
    let B := (sectionMatrix M' c').submatrix (Fin.cast hm'.symm) id
    have hlastA : A (Fin.last c.val) = sectionLastRow M c := by
      ext d; rw [sectionLastRow_def, dite_eq_left (by omega)]
      simp only [A, Matrix.submatrix_apply, id_eq, sectionMatrix_apply]
      congr 1; exact Fin.ext (by simp [hm])
    have hlastB : B (Fin.last c.val) = sectionLastRow M' c' := by
      ext d; rw [sectionLastRow_def, dite_eq_left (by omega)]
      simp only [B, Matrix.submatrix_apply, id_eq, sectionMatrix_apply]
      congr 1; exact Fin.ext (by simp [hm'])
    have hearlyA : (Set.range fun i : Fin c.val ↦ A i.castSucc) =
        Set.range fun i : Fin (sectionRows M c - 1) ↦
          sectionMatrix M c ⟨i.val, by have := i.isLt; omega⟩ := by
      ext w; exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i.val, by omega⟩, hi⟩,
        fun ⟨i, hi⟩ ↦ ⟨⟨i.val, by omega⟩, hi⟩⟩
    have hearlyB : (Set.range fun i : Fin c.val ↦ B i.castSucc) =
        Set.range fun i : Fin (sectionRows M' c' - 1) ↦
          sectionMatrix M' c' ⟨i.val, by have := i.isLt; omega⟩ := by
      ext w; exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i.val, by omega⟩, hi⟩,
        fun ⟨i, hi⟩ ↦ ⟨⟨i.val, by omega⟩, hi⟩⟩
    rw [← hlastA, ← hearlyA, ← hlastB, ← hearlyB, not_iff_not]
    refine (mem_span_earlier_rows_iff_of_colSpace A B ?_ ?_).symm
    · intro d'
      have hgt_c' : c < j₀.succAbove (tailCol c' d') :=
        (j₀.succAbove_lt_succAbove_iff).mpr (lt_tailCol c' d')
      obtain ⟨d, hd⟩ := (lt_iff_exists_tailCol c _).mp hgt_c'
      refine ⟨d, fun r ↦ ?_⟩
      change sectionMatrix M' c' (r.cast hm'.symm) d' = sectionMatrix M c (r.cast hm.symm) d
      rw [sectionMatrix_apply, sectionMatrix_apply]
      change M ((r.cast hm'.symm).castLE (sectionRows_le M' c')) (j₀.succAbove (tailCol c' d')) =
        M ((r.cast hm.symm).castLE (sectionRows_le M c)) (tailCol c d)
      rw [← hd]; congr 1
    · intro d
      by_cases hdj : tailCol c d = j₀
      · refine ⟨fun d' ↦ if h : j₀ < j₀.succAbove (tailCol c' d') then
            y₀ ⟨(j₀.succAbove (tailCol c' d')).val - (j₀.val + 1),
              by have := (j₀.succAbove (tailCol c' d')).isLt; change j₀.val < _ at h; omega⟩
            else 0, fun r ↦ ?_⟩
        let rj : Fin (sectionRows M j₀) := ⟨r.val, by omega⟩
        have hcol_j₀ := congrFun hy₀ rj
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, sectionMatrix_apply,
          sectionCol_apply] at hcol_j₀
        have hr_eq : (r.cast hm.symm).castLE (sectionRows_le M c) =
            rj.castLE (sectionRows_le M j₀) := Fin.ext rfl
        change sectionMatrix M c (r.cast hm.symm) d = _
        rw [sectionMatrix_apply, hdj, hr_eq, ← hcol_j₀]
        have hsum_eq :
            (∑ x : Fin (m - 1 - c'.val), B r x *
              if h : j₀ < j₀.succAbove (tailCol c' x) then
                y₀ ⟨(j₀.succAbove (tailCol c' x)).val - (j₀.val + 1),
                  by have := (j₀.succAbove (tailCol c' x)).isLt; change j₀.val < _ at h; omega⟩
              else 0) =
            ∑ x : Fin ((m + 1) - 1 - j₀.val),
              M (rj.castLE (sectionRows_le M j₀)) (tailCol j₀ x) * y₀ x := by
          refine Finset.sum_bij_ne_zero (fun x _ hx ↦ ⟨(j₀.succAbove (tailCol c' x)).val -
              (j₀.val + 1), by
                have hlt : j₀ < j₀.succAbove (tailCol c' x) := by by_contra h; simp [h] at hx
                have := (j₀.succAbove (tailCol c' x)).isLt; change j₀.val < _ at hlt; omega⟩)
              (fun _ _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
          · intro x₁ _ h₁ x₂ _ h₂ heq
            have hx₁ : j₀ < j₀.succAbove (tailCol c' x₁) := by by_contra h; simp [h] at h₁
            have hx₂ : j₀ < j₀.succAbove (tailCol c' x₂) := by by_contra h; simp [h] at h₂
            exact (strictMono_tailCol c').injective (j₀.succAbove_right_injective (Fin.ext (by
              have := Fin.mk.inj heq; omega)))
          · intro y _ hy
            have hcy : c < tailCol j₀ y := lt_trans hcj₀ (lt_tailCol j₀ y)
            obtain ⟨x', hx'⟩ := Fin.exists_succAbove_eq (lt_tailCol j₀ y).ne'
            have hx'lt : c' < x' := by rw [← j₀.succAbove_lt_succAbove_iff, hx']; exact hcy
            obtain ⟨d', hd'⟩ := (lt_iff_exists_tailCol c' x').mp hx'lt
            refine ⟨d', Finset.mem_univ _, ?_, ?_⟩
            · have hlt_j : j₀ < j₀.succAbove (tailCol c' d') := by
                rw [hd', hx']; exact lt_tailCol j₀ y
              simp only [B, Matrix.submatrix_apply, sectionMatrix_apply, M', levelDelCol,
                id_eq, dite_eq_left hlt_j]
              simp only [hd', hx']; intro hmul; apply hy; rw [mul_eq_zero] at hmul ⊢
              rcases hmul with h1 | h2
              · exact Or.inl (by convert h1 using 2; exact Fin.ext rfl)
              · exact Or.inr (by convert h2 using 2; ext; simp)
            · ext; simp [hd', hx']
          · intro x _ hnz
            have hlt_j : j₀ < j₀.succAbove (tailCol c' x) := by by_contra h; simp [h] at hnz
            simp only [B, Matrix.submatrix_apply, sectionMatrix_apply, M', levelDelCol,
              id_eq, dite_eq_left hlt_j]
            have hval : j₀.val < (j₀.succAbove (tailCol c' x)).val := hlt_j
            refine congrArg₂ (· * ·) (by congr 1; ext; simp only [tailCol_val]; omega) rfl
        simpa [Matrix.mulVec, dotProduct] using hsum_eq.symm
      · obtain ⟨x', hx'⟩ := Fin.exists_succAbove_eq hdj
        have hx'_gt : c' < x' := by
          rw [← j₀.succAbove_lt_succAbove_iff, hx']; exact lt_tailCol c d
        obtain ⟨d', hd'⟩ := (lt_iff_exists_tailCol c' x').mp hx'_gt
        refine ⟨Pi.single d' 1, fun r ↦ ?_⟩
        change sectionMatrix M c (r.cast hm.symm) d =
          ((sectionMatrix M' c').submatrix (Fin.cast hm'.symm) id *ᵥ Pi.single d' 1) r
        rw [Matrix.mulVec, dotProduct_single, mul_one, Matrix.submatrix_apply, id_eq,
          sectionMatrix_apply, sectionMatrix_apply]
        change M _ (tailCol c d) = M _ (j₀.succAbove (tailCol c' d'))
        rw [← hx', hd']; congr 1
  · have hge_cast : j₀ ≤ c'.castSucc := by
      by_contra! h; have hs := Fin.succAbove_of_castSucc_lt j₀ c' h
      change j₀ < j₀.succAbove c' at hj₀c; rw [hs] at hj₀c
      exact absurd (lt_trans h hj₀c) (lt_irrefl _)
    have hcc' : c.val = c'.val + 1 := by
      have hc_eq : c = c'.succ := Fin.succAbove_of_le_castSucc j₀ c' hge_cast; rw [hc_eq]; rfl
    have hwidth : m - 1 - c'.val = (m + 1) - 1 - c.val := by omega
    have htail : ∀ d : Fin (m - 1 - c'.val),
        j₀.succAbove (tailCol c' d) = tailCol c (d.cast hwidth) := fun d ↦ by
      have hge_tail : j₀ ≤ (tailCol c' d).castSucc := le_trans hge_cast
        (Fin.castSucc_le_castSucc_iff.mpr (le_of_lt (lt_tailCol c' d)))
      rw [Fin.succAbove_of_le_castSucc j₀ (tailCol c' d) hge_tail]
      ext; simp only [Fin.val_succ, tailCol_val, Fin.val_cast, hcc']; omega
    refine isEssential_cast_eq (hpiv_iff c') hrows hwidth
      (fun r ↦ by
        change sectionCol M' c' r = sectionCol M c (r.cast hrows)
        rw [sectionCol_apply, sectionCol_apply]; congr 1)
      (fun r d ↦ by
        change sectionMatrix M' c' r d = sectionMatrix M c (r.cast hrows) (d.cast hwidth)
        rw [sectionMatrix_apply, sectionMatrix_apply]
        change M _ (j₀.succAbove (tailCol c' d)) = M _ (tailCol c (d.cast hwidth))
        rw [htail d]; congr 1)
      (fun d ↦ by
        change sectionLastRow M' c' d = sectionLastRow M c (d.cast hwidth)
        rw [sectionLastRow_def, sectionLastRow_def]
        split_ifs with h1 h2 h2
        · dsimp only; rw [sectionMatrix_apply, sectionMatrix_apply]
          change M _ (j₀.succAbove (tailCol c' d)) = M _ (tailCol c (d.cast hwidth))
          rw [htail d]; congr 1; exact Fin.ext (by simp [hrows])
        · omega
        · omega
        · rfl)

/-- Reduction of primary subspace counting at the first non-up step when that step is `.level`
(`s_{t+1} = H`). -/
theorem levelStepCardEq {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (P : MotzkinPath (m + 1)) (j₀ : Fin (m + 1)) (hj₀ : P.step j₀ = .level)
    (hup : ∀ j < j₀, P.step j = .up)
    [DecidablePred fun X : Submodule F (Fin (m + 1) → F) ↦ IsPrimary X ∧ psiPath X = P]
    [DecidablePred fun X' : Submodule F (Fin m → F) ↦
      IsPrimary X' ∧ psiPath X' = deleteStepLevel P j₀ hj₀] :
    (Finset.univ.filter fun X : Submodule F (Fin (m + 1) → F) ↦
        IsPrimary X ∧ psiPath X = P).card =
      Fintype.card F ^ j₀.val *
        (Finset.univ.filter fun X' : Submodule F (Fin m → F) ↦
          IsPrimary X' ∧ psiPath X' = deleteStepLevel P j₀ hj₀).card := by
  classical
  let P' := deleteStepLevel P j₀ hj₀
  have hP'_up : ∀ c' : Fin m, c'.val < j₀.val → P'.step c' = .up := fun c' hc' ↦ by
    rw [step_deleteStepLevel P j₀ hj₀ c']
    exact hup _ (by
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr hc')]; exact Fin.mk_lt_mk.mpr hc')
  let f : Submodule F (Fin (m + 1) → F) → Submodule F (Fin m → F) × (Fin j₀.val → F) := fun X ↦
    let M := rrefOfSubspace X
    let M' := levelDelCol j₀ M
    let v : Fin j₀.val → F := fun r ↦
      if hr : r.val < Module.finrank F X then M ⟨r.val, hr⟩ j₀ else 0
    (Submodule.span F (Set.range M'), v)
  let g : Submodule F (Fin m → F) × (Fin j₀.val → F) → Submodule F (Fin (m + 1) → F) :=
    fun ⟨X', v⟩ ↦ Submodule.span F (Set.range (levelInsCol j₀ v (rrefOfSubspace X')))
  have hpow : Fintype.card F ^ j₀.val = (Finset.univ : Finset (Fin j₀.val → F)).card := by simp
  rw [hpow, mul_comm, ← Finset.card_product]
  refine Finset.card_bij' (fun X _ ↦ f X) (fun p _ ↦ g p) ?_ ?_ ?_ ?_
  · intro X hX; rw [Finset.mem_filter] at hX; rcases hX with ⟨_, hprim, hpath⟩
    let M := rrefOfSubspace X; have hM := isReducedRowEchelon_rrefOfSubspace X
    have hM0 := row_ne_zero_rrefOfSubspace X
    have hspan : Submodule.span F (Set.range M) = X := span_range_rrefOfSubspace X
    have hpiv_lt : ∀ j : Fin (m + 1), j.val < j₀.val → IsPivotCol M j := fun j hj ↦
      (psiStep_eq_up_iff_isEssential_pivotal X j).mp
        (by rw [← psiPath_step X, hpath]; exact hup j hj) |>.2
    have hness_j₀ : ¬ IsEssential M j₀ :=
      (psiStep_eq_level_iff_not_isEssential X j₀).mp (by rw [← psiPath_step X, hpath]; exact hj₀)
    have hnp_j₀ : ¬ IsPivotCol M j₀ := hprim j₀ hness_j₀
    obtain ⟨hM', hM'0, hpiv_iff⟩ := levelDelCol_rref j₀ hM hM0 hnp_j₀
    rw [Finset.mem_product]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Finset.mem_univ _⟩
    · rw [isPrimary_span_iff_isPrimaryMatrix hM' hM'0]; intro c' hness' hpiv'
      rw [isEssential_levelDelCol_iff j₀ hM hM0 hpiv_lt hnp_j₀ hness_j₀] at hness'
      rw [hpiv_iff] at hpiv'; exact hprim _ hness' hpiv'
    · apply Combinatorics.MotzkinPath.step_injective; ext c'
      rw [psiPath_step, step_deleteStepLevel P j₀ hj₀ c', ← hpath, psiPath_step]
      refine motzkinStep_eq_of_iff ?_ ?_
      · rw [psiStep_span_eq_up_iff hM' hM'0]
        conv_rhs => rw [← hspan, psiStep_span_eq_up_iff hM hM0]
        rw [isEssential_levelDelCol_iff j₀ hM hM0 hpiv_lt hnp_j₀ hness_j₀, hpiv_iff]
      · rw [psiStep_span_eq_down_iff hM' hM'0]
        conv_rhs => rw [← hspan, psiStep_span_eq_down_iff hM hM0]
        rw [isEssential_levelDelCol_iff j₀ hM hM0 hpiv_lt hnp_j₀ hness_j₀, hpiv_iff]
  · rintro ⟨X', v⟩ hp; rw [Finset.mem_product, Finset.mem_filter] at hp
    rcases hp with ⟨⟨_, hprim', hpath'⟩, _⟩
    let M' := rrefOfSubspace X'; have hM' := isReducedRowEchelon_rrefOfSubspace X'
    have hM'0 := row_ne_zero_rrefOfSubspace X'
    have hspan' : Submodule.span F (Set.range M') = X' := span_range_rrefOfSubspace X'
    have hpiv'_lt : ∀ c' : Fin m, c'.val < j₀.val → IsPivotCol M' c' := fun c' hc' ↦
      (psiStep_eq_up_iff_isEssential_pivotal X' c').mp
        (by rw [← psiPath_step X', hpath']; exact hP'_up c' hc') |>.2
    let M := levelInsCol j₀ v M'
    obtain ⟨hM, hM0, hnp⟩ := levelInsCol_rref j₀ v hM' hM'0 hpiv'_lt
    have hdel : levelDelCol j₀ M = M' := levelDelCol_levelInsCol j₀ v M'
    have hpiv_iff : ∀ c' : Fin m, IsPivotCol M' c' ↔ IsPivotCol M (j₀.succAbove c') := by
      have := (levelDelCol_rref j₀ hM hM0 hnp).2.2; rwa [hdel] at this
    have hpiv_lt : ∀ j : Fin (m + 1), j.val < j₀.val → IsPivotCol M j := fun j hj ↦ by
      obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq (Fin.ne_of_lt hj)
      have hc' : c'.val < j₀.val := by
        dsimp [Fin.succAbove] at hj; split_ifs at hj with h <;> simp at * <;> omega
      exact (hpiv_iff c').mp (hpiv'_lt c' hc')
    have hness_j₀ : ¬ IsEssential M j₀ := by
      rw [isEssential_iff_of_not_isPivotCol hnp, not_not]
      have hrows := (pivotCol_ge_lt_and_sectionRows_eq hM hM0 j₀.isLt hpiv_lt hnp).2.1
      change sectionRows M j₀ = j₀.val at hrows
      rcases Nat.eq_zero_or_pos j₀.val with h0 | hpos
      · have hzero : sectionRows M j₀ = 0 := hrows.trans h0
        have hcol0 : sectionCol M j₀ = 0 := by ext r; exfalso; have := r.isLt; omega
        rw [hcol0]; exact (LinearMap.range _).zero_mem
      · let t' : ℕ := j₀.val - 1; have ht : j₀.val = t' + 1 := by omega
        let j'_last : Fin m := ⟨t', by omega⟩
        have hrank' : (sectionMatrix M' j'_last).rank = t' + 1 := by
          rw [rank_sectionMatrix_span hM' hM'0 j'_last, hspan', hpath']
          have hh := height_eq_of_forall_lt_up P' (t' + 1) (by omega)
            (fun j hj ↦ hP'_up j (by omega))
          simpa [j'_last] using hh
        have hrows' : sectionRows M' j'_last = t' + 1 := by
          obtain ⟨_, hpref'⟩ := pivotCol_prefix_eq hM' hM'0 (by omega : j₀.val ≤ m) hpiv'_lt
          exact sectionRows_eq_of_isLeadingEntry hM'.isRowEchelon hM'0
            (hpref' ⟨t', by omega⟩ (by simp [ht]))
        have hrows_eq : sectionRows M j₀ = sectionRows M' j'_last := by rw [hrows, hrows', ht]
        have heq_width : (m + 1) - 1 - j₀.val = m - 1 - j'_last.val := by
          simp only [j'_last]; omega
        have hS_sub : sectionMatrix M j₀ = (sectionMatrix M' j'_last).submatrix
            (Fin.castOrderIso hrows_eq).toEquiv (Fin.castOrderIso heq_width).toEquiv := by
          ext r d; rw [Matrix.submatrix_apply, sectionMatrix_apply, sectionMatrix_apply]
          change M _ (tailCol j₀ d) = M' _ (tailCol j'_last (d.cast heq_width))
          have hge : j₀ ≤ (tailCol j'_last (d.cast heq_width)).castSucc := Fin.le_def.mpr
            (by simp only [Fin.val_castSucc, tailCol_val, Fin.val_cast, j'_last, ht]; omega)
          have htail : tailCol j₀ d = j₀.succAbove (tailCol j'_last (d.cast heq_width)) := by
            rw [Fin.succAbove_of_le_castSucc j₀ _ hge]
            ext; simp only [Fin.val_succ, tailCol_val, Fin.val_cast, j'_last, ht]; omega
          rw [htail]; dsimp only [M]; rw [levelInsCol_apply_succAbove]; congr 1
        have hrank_S : (sectionMatrix M j₀).rank = sectionRows M j₀ := by
          rw [hS_sub, Matrix.rank_submatrix, hrank', ← ht, ← hrows]
        rw [range_mulVecLin_eq_top_of_rank_eq hrank_S]; trivial
    have hess_iff : ∀ c' : Fin m, IsEssential M' c' ↔ IsEssential M (j₀.succAbove c') := by
      have h := isEssential_levelDelCol_iff j₀ hM hM0 hpiv_lt hnp hness_j₀
      dsimp only [M, M'] at hdel; rwa [hdel] at h
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [isPrimary_span_iff_isPrimaryMatrix hM hM0]; intro j hness hpiv
      by_cases hjj₀ : j = j₀
      · subst hjj₀; exact hnp hpiv
      · obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hjj₀
        rw [← hess_iff c'] at hness; rw [← hpiv_iff c'] at hpiv; exact hprim' c' hness hpiv
    · apply Combinatorics.MotzkinPath.step_injective; ext j; rw [psiPath_step]
      by_cases hjj₀ : j = j₀
      · subst hjj₀; rw [hj₀, psiStep_span_eq_level_iff hM hM0]; exact hness_j₀
      · obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hjj₀
        rw [← step_deleteStepLevel P j₀ hj₀ c', ← hpath', psiPath_step]
        refine motzkinStep_eq_of_iff ?_ ?_
        · rw [psiStep_span_eq_up_iff hM hM0]
          conv_rhs => rw [← hspan', psiStep_span_eq_up_iff hM' hM'0]
          rw [hess_iff c', hpiv_iff c']
        · rw [psiStep_span_eq_down_iff hM hM0]
          conv_rhs => rw [← hspan', psiStep_span_eq_down_iff hM' hM'0]
          rw [hess_iff c', hpiv_iff c']
  · intro X hX; rw [Finset.mem_filter] at hX; rcases hX with ⟨_, hprim, hpath⟩
    let M := rrefOfSubspace X; have hM := isReducedRowEchelon_rrefOfSubspace X
    have hM0 := row_ne_zero_rrefOfSubspace X
    have hpiv_lt : ∀ j : Fin (m + 1), j.val < j₀.val → IsPivotCol M j := fun j hj ↦
      (psiStep_eq_up_iff_isEssential_pivotal X j).mp
        (by rw [← psiPath_step X, hpath]; exact hup j hj) |>.2
    have hness_j₀ : ¬ IsEssential M j₀ :=
      (psiStep_eq_level_iff_not_isEssential X j₀).mp (by rw [← psiPath_step X, hpath]; exact hj₀)
    have hnp_j₀ : ¬ IsPivotCol M j₀ := hprim j₀ hness_j₀
    obtain ⟨hM', hM'0, _⟩ := levelDelCol_rref j₀ hM hM0 hnp_j₀
    have htk := (pivotCol_prefix_eq hM hM0 (Nat.le_of_lt j₀.isLt) hpiv_lt).1
    have hzero := (pivotCol_ge_lt_and_sectionRows_eq hM hM0 j₀.isLt hpiv_lt hnp_j₀).2.2
    dsimp only [f, g]; rw [rrefOfSubspace_span_eq hM' hM'0]
    have hins : levelInsCol j₀ (fun r ↦ if hr : r.val < Module.finrank F X then
        M ⟨r.val, hr⟩ j₀ else 0) ((levelDelCol j₀ M).submatrix
          (Fin.cast (hM'.finrank_span_range hM'0)) id) =
        M.submatrix (Fin.cast (hM'.finrank_span_range hM'0)) id := by
      ext r c; by_cases hcj : c = j₀
      · subst hcj; rw [levelInsCol_apply_same]; simp only [Matrix.submatrix_apply, id_eq]
        split_ifs with h1 h2
        · rfl
        · exfalso; exact h2 (lt_of_lt_of_le h1 htk)
        · exact (hzero _ (by simp; omega)).symm
      · obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hcj; rw [levelInsCol_apply_succAbove]; rfl
    rw [hins, span_range_submatrix_finCast, span_range_rrefOfSubspace]
  · rintro ⟨X', v⟩ hp; rw [Finset.mem_product, Finset.mem_filter] at hp
    rcases hp with ⟨⟨_, _, hpath'⟩, _⟩
    let M' := rrefOfSubspace X'; have hM' := isReducedRowEchelon_rrefOfSubspace X'
    have hM'0 := row_ne_zero_rrefOfSubspace X'
    have hpiv'_lt : ∀ c' : Fin m, c'.val < j₀.val → IsPivotCol M' c' := fun c' hc' ↦
      (psiStep_eq_up_iff_isEssential_pivotal X' c').mp
        (by rw [← psiPath_step X', hpath']; exact hP'_up c' hc') |>.2
    obtain ⟨hM, hM0, _⟩ := levelInsCol_rref j₀ v hM' hM'0 hpiv'_lt
    have htk := (pivotCol_prefix_eq hM' hM'0 (by omega : j₀.val ≤ m) hpiv'_lt).1
    dsimp only [f, g]; rw [rrefOfSubspace_span_eq hM hM0]; ext1
    · have hdel : levelDelCol j₀ ((levelInsCol j₀ v M').submatrix
          (Fin.cast (hM.finrank_span_range hM0)) id) =
          M'.submatrix (Fin.cast (hM.finrank_span_range hM0)) id := by
        ext r c'; simp [levelDelCol, levelInsCol_apply_succAbove]
      rw [hdel, span_range_submatrix_finCast, span_range_rrefOfSubspace]
    · ext r; simp only [Matrix.submatrix_apply, Fin.val_cast, id_eq, levelInsCol_apply_same]
      have hr_lt : r.val < Module.finrank F
          (Submodule.span F (Set.range (levelInsCol j₀ v M'))) := by
        rw [hM.finrank_span_range hM0]; exact lt_of_lt_of_le r.isLt htk
      rw [dite_eq_left hr_lt, dite_eq_left r.isLt]

end LevelStepCase

end Papers.arxiv_2407_06559
