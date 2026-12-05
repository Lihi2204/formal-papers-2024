module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Weber, "Link patterns and elliptic
   Hecke algebra", arXiv:2404.08911, https://arxiv.org/abs/2404.08911, DOI:
   https://doi.org/10.1112/jlms.70648. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_08911.MainTheorems
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Relation with Elliptic Characteristic Classes of Schubert Varieties

Formalizes Sections 7 and 18 of Andrzej Weber, *Link patterns and elliptic Hecke algebra*
(`arXiv:2404.08911`):
1. Length- and reduced-word-preserving top-block permutation embeddings `embedTopPerm`,
   permutation link patterns `permLinkPattern`, and minimal-length representability
   `isMinLengthRep_permLinkPattern`.
2. Section 18 normalizing factors `euEllM`, `euEllFl`, `borelEllClass`, reduced and localized
   reduced elliptic classes `ellRed` and `ellLocRed`, the algebraic cancellation identity
   `ellLocRed_one_eq`, fixed-point specialization `ellLocRedSimplified_restrict` (`1` at `id`, `0`
   at `σ ≠ id`), the R-matrix recursion `ellLocRed_rMatrix_step`, and the Section 18 Theorem
   `schubertEll_eq_ellLocRed` identifying `ellLocRed` (under `μ_i ↦ -μ_i`, multiplicative `μ_i⁻¹`)
   with localized elliptic classes of Schubert varieties.
3. Section 7 dual Bott–Samelson vs. R-matrix recursion operator `bsRecursionOp` and verification
   `bs_eq_rmatrix_n2_fixedPoints` at both torus fixed points of $\mathcal{F}\ell_2$.

All theorems are proved under standard Lean axioms.
-/

public section

open Complex EllipticDynamicalRMatrix TauCeti TauCeti.BraidGroup
open scoped Real BigOperators Matrix

namespace Papers.arxiv_2404_08911

/-! ### 1. Top-Block Permutation Embedding and Permutation Link Patterns -/

section TopBlockPerm

/-- Embed a permutation `w : Equiv.Perm (Fin n)` into `Equiv.Perm (Fin m)` (`n ≤ m`) acting as `w`
on `{0, ..., n - 1}` and fixing `{n, ..., m - 1}`. -/
def embedTopPerm {n m : ℕ} (hnm : n ≤ m) (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin m) where
  toFun i := if hi : i.1 < n then ⟨(w ⟨i.1, hi⟩).1, by omega⟩ else i
  invFun i := if hi : i.1 < n then ⟨(w⁻¹ ⟨i.1, hi⟩).1, by omega⟩ else i
  left_inv i := by
    by_cases hi : i.1 < n
    · simp only [hi, dite_eq_left, show (w ⟨i.1, hi⟩).1 < n from (w ⟨i.1, hi⟩).2]
      exact Fin.ext (by simp)
    · simp only [hi, not_false_eq_true, dite_eq_right]
  right_inv i := by
    by_cases hi : i.1 < n
    · simp only [hi, dite_eq_left, show (w⁻¹ ⟨i.1, hi⟩).1 < n from (w⁻¹ ⟨i.1, hi⟩).2]
      exact Fin.ext (by simp)
    · simp only [hi, not_false_eq_true, dite_eq_right]

@[simp]
theorem embedTopPerm_apply_of_lt {n m : ℕ} (hnm : n ≤ m) (w : Equiv.Perm (Fin n))
    (i : Fin m) (hi : i.1 < n) :
    embedTopPerm hnm w i = ⟨(w ⟨i.1, hi⟩).1, by omega⟩ := by
  simp [embedTopPerm, hi]

@[simp]
theorem embedTopPerm_apply_of_ge {n m : ℕ} (hnm : n ≤ m) (w : Equiv.Perm (Fin n))
    (i : Fin m) (hi : n ≤ i.1) :
    embedTopPerm hnm w i = i := by
  simp [embedTopPerm, Nat.not_lt.mpr hi]

@[simp]
theorem embedTopPerm_one {n m : ℕ} (hnm : n ≤ m) :
    embedTopPerm hnm (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i
  by_cases hi : i.1 < n
  · simp [embedTopPerm_apply_of_lt hnm _ i hi]
  · simp [embedTopPerm_apply_of_ge hnm _ i (Nat.le_of_not_lt hi)]

@[simp]
theorem embedTopPerm_mul {n m : ℕ} (hnm : n ≤ m) (u v : Equiv.Perm (Fin n)) :
    embedTopPerm hnm (u * v) = embedTopPerm hnm u * embedTopPerm hnm v := by
  ext i
  by_cases hi : i.1 < n
  · simp only [Equiv.Perm.mul_apply, embedTopPerm_apply_of_lt hnm _ i hi]
    rw [embedTopPerm_apply_of_lt hnm u ⟨(v ⟨i.1, hi⟩).1, by omega⟩ (v ⟨i.1, hi⟩).2]
  · have hge : n ≤ i.1 := Nat.le_of_not_lt hi
    simp only [Equiv.Perm.mul_apply, embedTopPerm_apply_of_ge hnm _ i hge]

@[simp]
theorem embedTopPerm_inv {n m : ℕ} (hnm : n ≤ m) (w : Equiv.Perm (Fin n)) :
    embedTopPerm hnm w⁻¹ = (embedTopPerm hnm w)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← embedTopPerm_mul, inv_mul_cancel, embedTopPerm_one]

/-- Embed a simple-reflection index `i : Fin (n - 1)` into `Fin (m - 1)` when `n ≤ m`. -/
def embedTopIdx {n m : ℕ} (hnm : n ≤ m) (i : Fin (n - 1)) : Fin (m - 1) :=
  ⟨i.1, by omega⟩

@[simp]
theorem val_embedTopIdx {n m : ℕ} (hnm : n ≤ m) (i : Fin (n - 1)) :
    (embedTopIdx hnm i).1 = i.1 := by rfl

theorem embedTopPerm_transposition {n m : ℕ} (hnm : n ≤ m) (i : Fin (n - 1)) :
    embedTopPerm hnm (transposition i) = transposition (embedTopIdx hnm i) := by
  have hi := i.2
  ext a
  rw [val_transposition_apply]
  by_cases ha : a.1 < n
  · rw [embedTopPerm_apply_of_lt hnm _ a ha]
    change (transposition i ⟨a.1, ha⟩).1 = _
    rw [val_transposition_apply, val_embedTopIdx]
  · rw [embedTopPerm_apply_of_ge hnm _ a (Nat.le_of_not_lt ha), val_embedTopIdx]
    have h1 : a.1 ≠ i.1 := by omega
    have h2 : a.1 ≠ i.1 + 1 := by omega
    rw [ite_eq_right h1, ite_eq_right h2]

/-- `embedTopPerm` preserves Coxeter length (number of inversions). -/
theorem length_embedTopPerm {n m : ℕ} (hnm : n ≤ m) (w : Equiv.Perm (Fin n)) :
    (TauCeti.permCoxeterSystem m).length (embedTopPerm hnm w) =
      (TauCeti.permCoxeterSystem n).length w := by
  rw [TauCeti.permCoxeterSystem_length_eq_card_inversion,
    TauCeti.permCoxeterSystem_length_eq_card_inversion]
  have hlt_inv : ∀ p : Fin m × Fin m,
      p.1 < p.2 → embedTopPerm hnm w p.2 < embedTopPerm hnm w p.1 → p.1.1 < n ∧ p.2.1 < n := by
    intro p h12 hinv
    have hlt1 : p.1.1 < n := by
      by_contra hge
      have hge1 : n ≤ p.1.1 := Nat.le_of_not_lt hge
      have hge2 : n ≤ p.2.1 := le_trans hge1 (le_of_lt h12)
      rw [embedTopPerm_apply_of_ge hnm w p.1 hge1,
        embedTopPerm_apply_of_ge hnm w p.2 hge2] at hinv
      exact not_lt_of_gt h12 hinv
    have hlt2 : p.2.1 < n := by
      by_contra hge
      have hge2 : n ≤ p.2.1 := Nat.le_of_not_lt hge
      rw [embedTopPerm_apply_of_lt hnm w p.1 hlt1,
        embedTopPerm_apply_of_ge hnm w p.2 hge2] at hinv
      have := (w ⟨p.1.1, hlt1⟩).2
      exact absurd hinv (by simp only [Fin.lt_def]; omega)
    exact ⟨hlt1, hlt2⟩
  refine Finset.card_bij
    (fun p hp ↦ (⟨p.1.1, (hlt_inv p (Finset.mem_filter.mp hp).2.1
        (Finset.mem_filter.mp hp).2.2).1⟩,
      ⟨p.2.1, (hlt_inv p (Finset.mem_filter.mp hp).2.1
        (Finset.mem_filter.mp hp).2.2).2⟩))
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun q hq ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    obtain ⟨hlt1, hlt2⟩ := hlt_inv p hp.1 hp.2
    have hinv := hp.2
    rw [embedTopPerm_apply_of_lt hnm w p.1 hlt1,
      embedTopPerm_apply_of_lt hnm w p.2 hlt2] at hinv
    exact ⟨hp.1, hinv⟩
  · ext
    · exact congrArg (fun q : Fin n × Fin n ↦ q.1.1) h
    · exact congrArg (fun q : Fin n × Fin n ↦ q.2.1) h
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(⟨q.1.1, by omega⟩, ⟨q.2.1, by omega⟩), ?_, by ext <;> rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [embedTopPerm_apply_of_lt hnm w ⟨q.1.1, by omega⟩ q.1.2,
      embedTopPerm_apply_of_lt hnm w ⟨q.2.1, by omega⟩ q.2.2]
    exact ⟨hq.1, hq.2⟩

/-- `wordProd` of a word embedded via `embedTopIdx`. -/
theorem wordProd_map_embedTopIdx {n m : ℕ} (hnm : n ≤ m) (ω : List (Fin (n - 1))) :
    (TauCeti.permCoxeterSystem m).wordProd (ω.map (embedTopIdx hnm)) =
      embedTopPerm hnm ((TauCeti.permCoxeterSystem n).wordProd ω) := by
  induction ω with
  | nil => simp [embedTopPerm_one]
  | cons i ω ih =>
      simp only [List.map_cons, CoxeterSystem.wordProd_cons, TauCeti.permCoxeterSystem_simple,
        embedTopPerm_mul, embedTopPerm_transposition, ih]

/-- Embedding preserves reducedness of words. -/
theorem isReduced_map_embedTopIdx {n m : ℕ} (hnm : n ≤ m) {ω : List (Fin (n - 1))}
    (hred : (TauCeti.permCoxeterSystem n).IsReduced ω) :
    (TauCeti.permCoxeterSystem m).IsReduced (ω.map (embedTopIdx hnm)) := by
  rw [CoxeterSystem.IsReduced, wordProd_map_embedTopIdx, length_embedTopPerm, List.length_map]
  exact hred

/-- Link pattern of size `2n`, rank `n` associated to a permutation `w : Equiv.Perm (Fin n)`:
arrows map source `n + k` to target `w k` (Section 18). -/
def permLinkPattern {n : ℕ} (w : Equiv.Perm (Fin n)) : LabelledLinkPattern (2 * n) n :=
  embedTopPerm (by omega : n ≤ 2 * n) w • minLinkPattern (2 * n) n (by omega)

theorem permLinkPattern_source {n : ℕ} (w : Equiv.Perm (Fin n)) (k : Fin n) :
    (permLinkPattern w).source k = ⟨n + k.1, by omega⟩ := by
  simp only [permLinkPattern, perm_smul_source, minLinkPattern_source]
  rw [embedTopPerm_apply_of_ge (by omega : n ≤ 2 * n) w _ (by dsimp; omega)]
  exact Fin.ext (by dsimp; omega)

theorem permLinkPattern_target {n : ℕ} (w : Equiv.Perm (Fin n)) (k : Fin n) :
    (permLinkPattern w).target k = ⟨(w k).1, by omega⟩ := by
  simp only [permLinkPattern, perm_smul_target, minLinkPattern_target]
  rw [embedTopPerm_apply_of_lt (by omega : n ≤ 2 * n) w _ k.2]

/-- `(1, embedTopPerm w)` is a minimal-length representative of `permLinkPattern w` (Section 18). -/
theorem isMinLengthRep_permLinkPattern {n : ℕ} (w : Equiv.Perm (Fin n)) :
    IsMinLengthRep (2 * n) n (by omega) (permLinkPattern w) 1
      (embedTopPerm (by omega : n ≤ 2 * n) w) := by
  rw [isMinLengthRep_def]
  refine ⟨by rw [one_smul]; rfl, fun σ v hv ↦ ?_⟩
  have hloose_w : PreservesLooseOrder (2 * n) n (embedTopPerm (by omega : n ≤ 2 * n) w) := by
    rw [preservesLooseOrder_def]; intro i j hi _ hj; omega
  have hloose_v : PreservesLooseOrder (2 * n) n v := by
    rw [preservesLooseOrder_def]; intro i j hi _ hj; omega
  have hsmul : (1 : Equiv.Perm (Fin n)) • (embedTopPerm (by omega : n ≤ 2 * n) w •
      minLinkPattern (2 * n) n (by omega)) = σ • (v • minLinkPattern (2 * n) n (by omega)) := by
    rw [one_smul]; exact hv.symm
  obtain ⟨_, _, hpair⟩ := inv_mul_eq_pairedPerm_of_smul_eq hsmul hloose_w hloose_v
  have hv_eq : v = embedTopPerm (by omega : n ≤ 2 * n) w * pairedPerm (2 * n) n (by omega) σ := by
    have hmul := congrArg (fun g ↦ embedTopPerm (by omega : n ≤ 2 * n) w * g) hpair
    simpa [mul_assoc] using hmul
  have hv_lt : ∀ a : Fin n, v ⟨a.1, by omega⟩ = ⟨((w * σ) a).1, by omega⟩ := fun a ↦ by
    rw [hv_eq, Equiv.Perm.mul_apply, pairedPerm_apply_target (2 * n) n (by omega) σ a,
      embedTopPerm_apply_of_lt (by omega : n ≤ 2 * n) w _ (σ a).2]
    exact Fin.ext rfl
  have hv_ge : ∀ a : Fin n, v ⟨n + a.1, by omega⟩ = ⟨n + (σ a).1, by omega⟩ := fun a ↦ by
    rw [hv_eq, Equiv.Perm.mul_apply]
    have harg : (⟨n + a.1, by omega⟩ : Fin (2 * n)) = ⟨2 * n - n + a.1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [harg, pairedPerm_apply_source (2 * n) n (by omega) σ a,
      embedTopPerm_apply_of_ge (by omega : n ≤ 2 * n) w _ (by dsimp; omega)]
    exact Fin.ext (by dsimp; omega)
  have hlen_v : (TauCeti.permCoxeterSystem (2 * n)).length v =
      (TauCeti.permCoxeterSystem n).length (w * σ) + (TauCeti.permCoxeterSystem n).length σ := by
    rw [TauCeti.permCoxeterSystem_length_eq_card_inversion,
      TauCeti.permCoxeterSystem_length_eq_card_inversion,
      TauCeti.permCoxeterSystem_length_eq_card_inversion]
    let e₁ : Fin n × Fin n ↪ Fin (2 * n) × Fin (2 * n) :=
      ⟨fun p ↦ (⟨p.1.1, by omega⟩, ⟨p.2.1, by omega⟩), fun a b h ↦ by
        exact Prod.ext (Fin.ext (congrArg (fun q : Fin (2 * n) × Fin (2 * n) ↦ q.1.1) h))
          (Fin.ext (congrArg (fun q : Fin (2 * n) × Fin (2 * n) ↦ q.2.1) h))⟩
    let e₂ : Fin n × Fin n ↪ Fin (2 * n) × Fin (2 * n) :=
      ⟨fun p ↦ (⟨n + p.1.1, by omega⟩, ⟨n + p.2.1, by omega⟩), fun a b h ↦ by
        have h1 := congrArg (fun q : Fin (2 * n) × Fin (2 * n) ↦ q.1.1) h
        have h2 := congrArg (fun q : Fin (2 * n) × Fin (2 * n) ↦ q.2.1) h
        dsimp at h1 h2
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))⟩
    let S₁ : Finset (Fin (2 * n) × Fin (2 * n)) :=
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ (w * σ) p.2 < (w * σ) p.1).map e₁
    let S₂ : Finset (Fin (2 * n) × Fin (2 * n)) :=
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).map e₂
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      simp only [S₁, S₂, Finset.mem_map] at hp1 hp2
      rcases hp1 with ⟨a, _, rfl⟩
      rcases hp2 with ⟨b, _, hb⟩
      have h1 := congrArg (fun q : Fin (2 * n) × Fin (2 * n) ↦ q.1.1) hb
      change n + b.1.1 = a.1.1 at h1; omega
    have hunion : Finset.univ.filter (fun p : Fin (2 * n) × Fin (2 * n) ↦
        p.1 < p.2 ∧ v p.2 < v p.1) = S₁ ∪ S₂ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        S₁, S₂, Finset.mem_map]
      constructor
      · rintro ⟨h12, hinv⟩
        by_cases h1 : p.1.1 < n
        · by_cases h2 : p.2.1 < n
          · left
            refine ⟨(⟨p.1.1, h1⟩, ⟨p.2.1, h2⟩), ⟨h12, ?_⟩, by ext <;> rfl⟩
            have hv1 := hv_lt ⟨p.1.1, h1⟩
            have hv2 := hv_lt ⟨p.2.1, h2⟩
            simpa [hv1, hv2] using hinv
          · have hv1 := hv_lt ⟨p.1.1, h1⟩
            have hv2 := hv_ge ⟨p.2.1 - n, by omega⟩
            have hp2 : (⟨n + (p.2.1 - n), by omega⟩ : Fin (2 * n)) = p.2 :=
              Fin.ext (by dsimp; omega)
            rw [hp2] at hv2
            rw [show p.1 = ⟨p.1.1, by omega⟩ from rfl, hv1, hv2] at hinv
            have := ((w * σ) ⟨p.1.1, h1⟩).2
            exact absurd hinv (by simp only [Fin.lt_def]; omega)
        · have h2 : n ≤ p.2.1 := le_trans (Nat.le_of_not_lt h1) (le_of_lt h12)
          right
          refine ⟨(⟨p.1.1 - n, by omega⟩, ⟨p.2.1 - n, by omega⟩), ⟨?_, ?_⟩,
            Prod.ext (Fin.ext (by change n + (p.1.1 - n) = p.1.1; omega))
              (Fin.ext (by change n + (p.2.1 - n) = p.2.1; omega))⟩
          · exact Fin.lt_def.mpr (by change p.1.1 - n < p.2.1 - n; omega)
          · have hv1 := hv_ge ⟨p.1.1 - n, by omega⟩
            have hv2 := hv_ge ⟨p.2.1 - n, by omega⟩
            have hp1 : (⟨n + (p.1.1 - n), by omega⟩ : Fin (2 * n)) = p.1 :=
              Fin.ext (by dsimp; omega)
            have hp2 : (⟨n + (p.2.1 - n), by omega⟩ : Fin (2 * n)) = p.2 :=
              Fin.ext (by dsimp; omega)
            rw [hp1] at hv1; rw [hp2] at hv2; rw [hv1, hv2] at hinv
            have hlt : n + (σ ⟨p.2.1 - n, by omega⟩).1 < n + (σ ⟨p.1.1 - n, by omega⟩).1 := hinv
            exact Fin.lt_def.mpr (by
              change (σ ⟨p.2.1 - n, by omega⟩).1 < (σ ⟨p.1.1 - n, by omega⟩).1; omega)
      · rintro (⟨q, ⟨h12, hinv⟩, rfl⟩ | ⟨q, ⟨h12, hinv⟩, rfl⟩)
        · exact ⟨h12, by
            change v ⟨q.2.1, by omega⟩ < v ⟨q.1.1, by omega⟩
            rw [hv_lt, hv_lt]; exact hinv⟩
        · exact ⟨Fin.lt_def.mpr (by change n + q.1.1 < n + q.2.1; omega), by
            change v ⟨n + q.2.1, by omega⟩ < v ⟨n + q.1.1, by omega⟩
            rw [hv_ge, hv_ge]
            exact Fin.lt_def.mpr (by change n + (σ q.2).1 < n + (σ q.1).1; omega)⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  rw [length_embedTopPerm, hlen_v]
  have htri := (TauCeti.permCoxeterSystem n).length_mul_le (w * σ) σ⁻¹
  rw [mul_inv_cancel_right, (TauCeti.permCoxeterSystem n).length_inv] at htri
  exact htri

end TopBlockPerm

/-! ### 2. Sections 7 & 18: Relation with Elliptic Classes of Schubert Varieties -/

section SchubertVarieties

variable {K : Type*}

/-- Concatenate equivariant variables `x : Fin n → K` and tautological variables `y : Fin n → K`
into a single `Fin (2 * n) → K` vector (`x_i` for `i < n`, `y_j` for `j + n`, Section 18). -/
def xyVec {n : ℕ} (x y : Fin n → K) (i : Fin (2 * n)) : K :=
  if hi : i.1 < n then x ⟨i.1, hi⟩ else y ⟨i.1 - n, by omega⟩

private theorem xyVec_of_lt {n : ℕ} (x y : Fin n → K) (i : Fin (2 * n)) (hi : i.1 < n) :
    xyVec x y i = x ⟨i.1, hi⟩ := by simp [xyVec, hi]

private theorem xyVec_of_ge {n : ℕ} (x y : Fin n → K) (i : Fin (2 * n)) (hi : n ≤ i.1) :
    xyVec x y i = y ⟨i.1 - n, by omega⟩ := by simp [xyVec, Nat.not_lt.mpr hi]

theorem xyVec_comp_embedTopPerm {n : ℕ} (x y : Fin n → K) (w : Equiv.Perm (Fin n)) :
    xyVec x y ∘ embedTopPerm (by omega : n ≤ 2 * n) w = xyVec (x ∘ w) y := by
  funext i
  by_cases hi : i.1 < n
  · rw [Function.comp_apply, embedTopPerm_apply_of_lt (by omega : n ≤ 2 * n) w i hi,
      xyVec_of_lt x y _ (w ⟨i.1, hi⟩).2, xyVec_of_lt (x ∘ w) y i hi, Function.comp_apply]
  · have hge : n ≤ i.1 := Nat.le_of_not_lt hi
    rw [Function.comp_apply, embedTopPerm_apply_of_ge (by omega : n ≤ 2 * n) w i hge,
      xyVec_of_ge x y i hge, xyVec_of_ge (x ∘ w) y i hge]

variable [Field K]

/-- Equivariant elliptic Euler class of $M_{n \times n}$:
$eu^{ell}_M = \prod_{i=1}^n \prod_{j=1}^n \vartheta(x_i / y_j)$ (Section 18). -/
def euEllM (θ : K → K) {n : ℕ} (x y : Fin n → K) : K :=
  ∏ i : Fin n, ∏ j : Fin n, θ (x i - y j)

theorem euEllM_def (θ : K → K) {n : ℕ} (x y : Fin n → K) :
    euEllM θ x y = ∏ i : Fin n, ∏ j : Fin n, θ (x i - y j) := by rfl

/-- `euEllM` is symmetric under permutations of the `x` variables. -/
theorem euEllM_comp_perm (θ : K → K) {n : ℕ} (x y : Fin n → K) (w : Equiv.Perm (Fin n)) :
    euEllM θ (x ∘ w) y = euEllM θ x y := by
  rw [euEllM_def, euEllM_def]
  exact Equiv.prod_comp w fun i ↦ ∏ j : Fin n, θ (x i - y j)

/-- Equivariant elliptic Euler class of the tangent bundle to $\mathcal{F}\ell_n$:
$eu^{ell}_{\mathcal{F}\ell} = \prod_{n \ge i > j \ge 1} \vartheta(y_i / y_j)$ (Section 18). -/
def euEllFl (θ : K → K) {n : ℕ} (y : Fin n → K) : K :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1), θ (y i - y j)

theorem euEllFl_def (θ : K → K) {n : ℕ} (y : Fin n → K) :
    euEllFl θ y =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1), θ (y i - y j) := by rfl

/-- Elliptic Chern class of the unipotent part of the Borel group $B_n$:
$\mathcal{B} = \prod_{1 \le i < j \le n} \vartheta((y_i / y_j) h) / \vartheta(h)$ (Section 18). -/
def borelEllClass (θ : K → K) {n : ℕ} (h : K) (y : Fin n → K) : K :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 < j.1),
    (θ (y i - y j + h) / θ h)

theorem borelEllClass_def (θ : K → K) {n : ℕ} (h : K) (y : Fin n → K) :
    borelEllClass θ h y =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 < j.1),
        (θ (y i - y j + h) / θ h) := by rfl

/-- Reduced elliptic class $\mathcal{E}^{\mathrm{red}}(\mathcal{P}_w)$ on $m = 2n, r = n$
(Section 18). -/
noncomputable def ellRed (θ : K → K) {n : ℕ} (h : K) (μ : Fin n → K)
    (w : Equiv.Perm (Fin n)) (x y : Fin n → K) : K :=
  (euEllM θ x y / borelEllClass θ h y) *
    ellClassPerm θ (2 * n) n (by omega) h 0 μ
      (embedTopPerm (by omega : n ≤ 2 * n) w) (xyVec x y)

/-- Localized reduced elliptic class
$\mathcal{E}^{\mathrm{loc.red}}(\mathcal{P}_w) = \frac{eu^{ell}_M}{eu^{ell}_{\mathcal{F}\ell}
\mathcal{B}} \mathcal{E}(\mathcal{P}_w)$ (Section 18, `main.tex:1653`). -/
noncomputable def ellLocRed (θ : K → K) {n : ℕ} (h : K) (μ : Fin n → K)
    (w : Equiv.Perm (Fin n)) (x y : Fin n → K) : K :=
  ellRed θ h μ w x y / euEllFl θ y

theorem ellLocRed_def (θ : K → K) {n : ℕ} (h : K) (μ : Fin n → K)
    (w : Equiv.Perm (Fin n)) (x y : Fin n → K) :
    ellLocRed θ h μ w x y =
      ((euEllM θ x y / borelEllClass θ h y) *
        ellClassPerm θ (2 * n) n (by omega) h 0 μ
          (embedTopPerm (by omega : n ≤ 2 * n) w) (xyVec x y)) /
        euEllFl θ y := by rfl

/-- Simplified pole-cancelled formula for $\mathcal{E}^{\mathrm{loc.red}}(\pi^{\min}_{2n,n})$
(Section 18, `main.tex:1677–1680`). -/
def ellLocRedSimplified (θ : K → K) {n : ℕ} (h : K) (μ : Fin n → K)
    (x y : Fin n → K) : K :=
  (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1),
      (θ (x i - y j) / θ (y i - y j))) *
    (∏ i : Fin n, (θ (x i - y i + μ i) / θ (μ i))) *
    (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 < j.1),
      (θ (x i - y j + h) / θ (y i - y j + h)))

theorem ellLocRedSimplified_def (θ : K → K) {n : ℕ} (h : K) (μ : Fin n → K)
    (x y : Fin n → K) :
    ellLocRedSimplified θ h μ x y =
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1),
          (θ (x i - y j) / θ (y i - y j))) *
        (∏ i : Fin n, (θ (x i - y i + μ i) / θ (μ i))) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 < j.1),
          (θ (x i - y j + h) / θ (y i - y j + h))) := by rfl

/-- Algebraic cancellation identity for $\mathcal{E}^{\mathrm{loc.red}}(\pi^{\min}_{2n,n})$
(Section 18, `main.tex:1665–1682`). -/
theorem ellLocRed_one_eq {θ : K → K} {n : ℕ} {h : K} {μ x y : Fin n → K}
    (hxy : ∀ i j : Fin n, i.1 ≤ j.1 → θ (x i - y j) ≠ 0)
    (hh : θ h ≠ 0) :
    ellLocRed θ h μ 1 x y = ellLocRedSimplified θ h μ x y := by
  have hcl : ellClassPerm θ (2 * n) n (by omega) h 0 μ
      (embedTopPerm (by omega : n ≤ 2 * n) (1 : Equiv.Perm (Fin n))) (xyVec x y) =
      ellMinClass θ (2 * n) n (by omega) h 0 μ (xyVec x y) := by
    rw [embedTopPerm_one, ellClassPerm_def]
    have hspec := (exists_reduced_word (1 : Equiv.Perm (Fin (2 * n)))).choose_spec
    have hlen0 : (exists_reduced_word (1 : Equiv.Perm (Fin (2 * n)))).choose.length = 0 := by
      have hr := hspec.1
      rw [CoxeterSystem.IsReduced, hspec.2, CoxeterSystem.length_one] at hr
      exact hr.symm
    rw [List.eq_nil_of_length_eq_zero hlen0, ellDemazureWord_nil]
  rw [ellLocRed_def, hcl, ellMinClass_def, euEllM_def, euEllFl_def, borelEllClass_def,
    ellLocRedSimplified_def]
  have hM_split : (∏ i : Fin n, ∏ j : Fin n, θ (x i - y j)) =
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1), θ (x i - y j)) *
        (∏ i : Fin n, θ (x i - y i)) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 < j.1), θ (x i - y j)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hpart : (Finset.univ : Finset (Fin n)) =
        insert i ((Finset.univ.filter fun j : Fin n ↦ j.1 < i.1) ∪
          (Finset.univ.filter fun j : Fin n ↦ i.1 < j.1)) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff, Fin.ext_iff]
      omega
    have hni : i ∉ (Finset.univ.filter fun j : Fin n ↦ j.1 < i.1) ∪
        (Finset.univ.filter fun j : Fin n ↦ i.1 < j.1) := by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ j.1 < i.1)
        (Finset.univ.filter fun j : Fin n ↦ i.1 < j.1) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2; omega
    conv_lhs => rw [hpart]
    rw [Finset.prod_insert hni, Finset.prod_union hdisj]; ring
  have hmin_eq :
      (∏ i : Fin n,
        (ellDelta θ (0 + xyVec x y ⟨i.1, by omega⟩ - xyVec x y ⟨2 * n - n + i.1, by omega⟩) (μ i) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * n) ↦ 2 * n - n + i.1 < j.1),
            ellDelta θ (0 + xyVec x y ⟨i.1, by omega⟩ - xyVec x y j) h)) =
      (∏ i : Fin n, (θ (x i - y i + μ i) / (θ (x i - y i) * θ (μ i)))) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 < j.1),
          (θ (x i - y j + h) / (θ (x i - y j) * θ h))) := by
    rw [Finset.prod_mul_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [xyVec_of_lt x y _ i.2, xyVec_of_ge x y _ (by dsimp; omega), ellDelta_def]
      have hi_idx : (⟨2 * n - n + i.1 - n, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      simp only [zero_add, hi_idx]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      refine Finset.prod_bij (fun j _ ↦ ⟨j.1 - n, by omega⟩) (fun j hj ↦ ?_)
        (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨⟨n + j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [xyVec_of_lt x y _ i.2, xyVec_of_ge x y _ (by omega), ellDelta_def, zero_add]
  rw [hM_split, hmin_eq]
  have hne_diag : (∏ i : Fin n, θ (x i - y i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hxy i i le_rfl
  have hne_upper : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 < j.1),
      θ (x i - y j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
      hxy i j (le_of_lt (Finset.mem_filter.mp hj).2)
  have hne_h : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 < j.1), θ h) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hh
  simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib]
  set P_lo_x := ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1), θ (x i - y j)
  set P_lo_y := ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1), θ (y i - y j)
  set P_diag := ∏ i : Fin n, θ (x i - y i)
  set P_hi_x := ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 < j.1), θ (x i - y j)
  set P_mu_num := ∏ i : Fin n, θ (x i - y i + μ i)
  set P_mu_den := ∏ i : Fin n, θ (μ i)
  set P_h_num := ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 < j.1),
    θ (x i - y j + h)
  set P_h_y := ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 < j.1),
    θ (y i - y j + h)
  set P_h := ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 < j.1), θ h
  calc
    P_lo_x * P_diag * P_hi_x / (P_h_y / P_h) *
        (P_mu_num / (P_diag * P_mu_den) * (P_h_num / (P_hi_x * P_h))) / P_lo_y
      = (P_lo_x / P_lo_y) * (P_mu_num / P_mu_den) * (P_h_num / P_h_y) *
          ((P_diag / P_diag) * (P_hi_x / P_hi_x) * (P_h / P_h)) := by
            rw [div_div_eq_mul_div]; ring
    _ = (P_lo_x / P_lo_y) * (P_mu_num / P_mu_den) * (P_h_num / P_h_y) := by
          rw [div_self hne_diag, div_self hne_upper, div_self hne_h, mul_one, mul_one, mul_one]

/-- Fixed-point specialization of `ellLocRedSimplified` at `y = x ∘ σ` (Section 18,
`main.tex:1663, 1683`): equals `1` if `σ = 1` and `0` if `σ ≠ 1`. -/
theorem ellLocRedSimplified_restrict {θ : K → K} [IsOddRiemannTheta θ] {n : ℕ} {h : K}
    {μ x : Fin n → K} (σ : Equiv.Perm (Fin n))
    (hx : ∀ a b : Fin n, a ≠ b → θ (x a - x b) ≠ 0)
    (hμ : ∀ i : Fin n, θ (μ i) ≠ 0)
    (hxh : ∀ a b : Fin n, a ≠ b → θ (x a - x b + h) ≠ 0) :
    ellLocRedSimplified θ h μ x (x ∘ σ) = if σ = 1 then 1 else 0 := by
  rw [ellLocRedSimplified_def]
  split_ifs with hσ
  · subst hσ
    have h1 : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1),
        (θ (x i - (x ∘ (1 : Equiv.Perm (Fin n))) j) /
          θ ((x ∘ (1 : Equiv.Perm (Fin n))) i - (x ∘ (1 : Equiv.Perm (Fin n))) j))) = 1 :=
      Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j hj ↦ by
        simp only [Function.comp_apply, Equiv.Perm.one_apply]
        exact div_self (hx i j (by have := (Finset.mem_filter.mp hj).2; exact Fin.ne_of_gt this))
    have h2 : (∏ i : Fin n,
        (θ (x i - (x ∘ (1 : Equiv.Perm (Fin n))) i + μ i) / θ (μ i))) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by
        simp only [Function.comp_apply, Equiv.Perm.one_apply, sub_self, zero_add]
        exact div_self (hμ i)
    have h3 : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 < j.1),
        (θ (x i - (x ∘ (1 : Equiv.Perm (Fin n))) j + h) /
          θ ((x ∘ (1 : Equiv.Perm (Fin n))) i - (x ∘ (1 : Equiv.Perm (Fin n))) j + h))) = 1 :=
      Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j hj ↦ by
        simp only [Function.comp_apply, Equiv.Perm.one_apply]
        exact div_self (hxh i j (by have := (Finset.mem_filter.mp hj).2; exact Fin.ne_of_lt this))
    rw [h1, h2, h3, mul_one, mul_one]
  · have hex : ∃ j : Fin n, σ j ≠ j := by
      by_contra hall; push Not at hall
      exact hσ (Equiv.Perm.ext hall)
    let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ σ j ≠ j
    have hS : S.Nonempty := by
      rcases hex with ⟨j, hj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    let j₀ := S.min' hS
    have hj₀_mem : σ j₀ ≠ j₀ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hj₀_lt : j₀ < σ j₀ := by
      rcases lt_trichotomy j₀ (σ j₀) with hlt | heq | hgt
      · exact hlt
      · exact absurd heq.symm hj₀_mem
      · have hfix : σ (σ j₀) = σ j₀ := by
          by_contra hne
          have hmem : σ j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          exact not_le_of_gt hgt (Finset.min'_le S (σ j₀) hmem)
        exact absurd (σ.injective hfix) hj₀_mem
    have hprod0 : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1),
        (θ (x i - (x ∘ σ) j) / θ ((x ∘ σ) i - (x ∘ σ) j))) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (σ j₀)) ?_
      refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_lt⟩) ?_
      simp only [Function.comp_apply, sub_self, IsOddRiemannTheta.zero (θ := θ), zero_div]
    rw [hprod0, zero_mul, zero_mul]

/-- R-matrix recursion step for `ellLocRed` under the substitution `μ ↦ -μ` (`μ_i := μ_i⁻¹`,
Section 18, `main.tex:1654–1660`). -/
theorem ellLocRed_rMatrix_step {θ : K → K} [IsOddRiemannTheta θ] {n : ℕ} {h : K}
    {μ : Fin n → K} {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (hlen : (TauCeti.permCoxeterSystem n).length (transposition i * w) =
      (TauCeti.permCoxeterSystem n).length w + 1)
    {x y : Fin n → K}
    (hx : ∀ a b : Fin (2 * n), a ≠ b → θ (xyVec x y a - xyVec x y b) ≠ 0)
    (hh : θ h ≠ 0)
    (hinv : ∀ ν ∈ invWeightMultiset (2 * n) n h (-μ) 1
        (embedTopPerm (by omega : n ≤ 2 * n) (transposition i * w)), θ ν ≠ 0) :
    ellLocRed θ h (-μ) (transposition i * w) x y =
      ellDemazure θ h i (μ (w⁻¹ (strandSucc i)) - μ (w⁻¹ (strand i)))
        (fun x' ↦ ellLocRed θ h (-μ) w x' y) x := by
  obtain ⟨ω, hred, hprod⟩ := exists_reduced_word w
  have hred_cons : (TauCeti.permCoxeterSystem n).IsReduced (i :: ω) := by
    rw [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_cons, TauCeti.permCoxeterSystem_simple,
      hprod, hlen, List.length_cons, ← hprod, hred]
  have hprod_cons : (TauCeti.permCoxeterSystem n).wordProd (i :: ω) = transposition i * w := by
    rw [CoxeterSystem.wordProd_cons, TauCeti.permCoxeterSystem_simple, hprod]
  let i2 : Fin (2 * n - 1) := embedTopIdx (by omega : n ≤ 2 * n) i
  have hred_m : (TauCeti.permCoxeterSystem (2 * n)).IsReduced
      (i2 :: ω.map (embedTopIdx (by omega : n ≤ 2 * n))) := by
    simpa [i2] using isReduced_map_embedTopIdx (by omega : n ≤ 2 * n) hred_cons
  have hprod_m : (TauCeti.permCoxeterSystem (2 * n)).wordProd
      (i2 :: ω.map (embedTopIdx (by omega : n ≤ 2 * n))) =
      embedTopPerm (by omega : n ≤ 2 * n) (transposition i * w) := by
    rw [show i2 :: ω.map (embedTopIdx (by omega : n ≤ 2 * n)) =
        (i :: ω).map (embedTopIdx (by omega : n ≤ 2 * n)) from rfl,
      wordProd_map_embedTopIdx, hprod_cons]
  have hred_w : (TauCeti.permCoxeterSystem (2 * n)).IsReduced
      (ω.map (embedTopIdx (by omega : n ≤ 2 * n))) :=
    isReduced_map_embedTopIdx (by omega : n ≤ 2 * n) hred
  have hprod_w : (TauCeti.permCoxeterSystem (2 * n)).wordProd
      (ω.map (embedTopIdx (by omega : n ≤ 2 * n))) =
      embedTopPerm (by omega : n ≤ 2 * n) w := by
    rw [wordProd_map_embedTopIdx, hprod]
  have hinv_w : ∀ ν ∈ invWeightMultiset (2 * n) n h (-μ) 1
      (embedTopPerm (by omega : n ≤ 2 * n) w), θ ν ≠ 0 := by
    intro ν hν
    have hms_w := wordParams_multiset_eq_invWeightMultiset (m := 2 * n) n h (-μ) 1 hred_w
    rw [hprod_w] at hms_w
    have hms_c := wordParams_multiset_eq_invWeightMultiset (m := 2 * n) n h (-μ) 1 hred_m
    rw [hprod_m] at hms_c
    have hmem_l : ν ∈ wordParams (minNodeWeight (2 * n) n h ((-μ) ∘ (1 : Equiv.Perm (Fin n))))
        (ω.map (embedTopIdx (by omega : n ≤ 2 * n))) :=
      Multiset.mem_coe.mp (hms_w.symm ▸ hν)
    have hmem_c : ν ∈ wordParams (minNodeWeight (2 * n) n h ((-μ) ∘ (1 : Equiv.Perm (Fin n))))
        (i2 :: ω.map (embedTopIdx (by omega : n ≤ 2 * n))) := by
      rw [wordParams_cons]; exact List.mem_cons_of_mem _ hmem_l
    exact hinv ν (hms_c ▸ Multiset.mem_coe.mpr hmem_c)
  have hcl_c := ellClassPerm_eq_word (θ := θ) (by omega : 2 * n ≤ 2 * n) (h := h) (u := 0)
    (μ := -μ) hred_m hprod_m hx hh hinv
  have hcl_w := ellClassPerm_eq_word (θ := θ) (by omega : 2 * n ≤ 2 * n) (h := h) (u := 0)
    (μ := -μ) hred_w hprod_w hx hh hinv_w
  have hx_sw : ∀ a b : Fin (2 * n), a ≠ b →
      θ (xyVec (x ∘ transposition i) y a - xyVec (x ∘ transposition i) y b) ≠ 0 := by
    intro a b hab
    rw [← xyVec_comp_embedTopPerm]
    exact hx _ _ (fun h' ↦ hab
      ((embedTopPerm (by omega : n ≤ 2 * n) (transposition i)).injective h'))
  have hcl_w_sw := ellClassPerm_eq_word (θ := θ) (by omega : 2 * n ≤ 2 * n) (h := h) (u := 0)
    (μ := -μ) hred_w hprod_w hx_sw hh hinv_w
  have hν_eq :
      minNodeWeight (2 * n) n h (-μ) ((embedTopPerm (by omega : n ≤ 2 * n) w)⁻¹ (strand i2)) -
        minNodeWeight (2 * n) n h (-μ)
          ((embedTopPerm (by omega : n ≤ 2 * n) w)⁻¹ (strandSucc i2)) =
      μ (w⁻¹ (strandSucc i)) - μ (w⁻¹ (strand i)) := by
    rw [← embedTopPerm_inv]
    have hsi : (strand i2).1 < n := by rw [val_strand]; dsimp [i2, embedTopIdx]; omega
    have hssi : (strandSucc i2).1 < n := by rw [val_strandSucc]; dsimp [i2, embedTopIdx]; omega
    rw [embedTopPerm_apply_of_lt (by omega : n ≤ 2 * n) w⁻¹ _ hsi,
      embedTopPerm_apply_of_lt (by omega : n ≤ 2 * n) w⁻¹ _ hssi,
      minNodeWeight_of_lt (2 * n) n h (-μ) _ (w⁻¹ _).2,
      minNodeWeight_of_lt (2 * n) n h (-μ) _ (w⁻¹ _).2]
    have hs1 : (⟨(strand i2).1, hsi⟩ : Fin n) = strand i :=
      Fin.ext (by simp [val_strand, i2, embedTopIdx])
    have hs2 : (⟨(strandSucc i2).1, hssi⟩ : Fin n) = strandSucc i :=
      Fin.ext (by simp [val_strandSucc, i2, embedTopIdx])
    simp only [hs1, hs2, Pi.neg_apply]; ring
  rw [ellLocRed_def, hcl_c, ellDemazureWord_cons, hprod_w, hν_eq, ellDemazure_def,
    ellDemazure_def]
  have hxy_s : xyVec x y (strand i2) = x (strand i) := by
    rw [xyVec_of_lt x y _ (by rw [val_strand]; dsimp [i2, embedTopIdx]; omega)]
    exact congrArg x (Fin.ext (by simp [val_strand, i2, embedTopIdx]))
  have hxy_ss : xyVec x y (strandSucc i2) = x (strandSucc i) := by
    rw [xyVec_of_lt x y _ (by rw [val_strandSucc]; dsimp [i2, embedTopIdx]; omega)]
    exact congrArg x (Fin.ext (by simp [val_strandSucc, i2, embedTopIdx]))
  have hcomp : xyVec x y ∘ transposition i2 = xyVec (x ∘ transposition i) y := by
    rw [← embedTopPerm_transposition (by omega : n ≤ 2 * n) i, xyVec_comp_embedTopPerm]
  rw [hxy_s, hxy_ss, hcomp, ← hcl_w, ← hcl_w_sw, ellLocRed_def, ellLocRed_def,
    euEllM_comp_perm θ x y (transposition i)]
  ring

/-- **Theorem (Section 18, `main.tex:1649–1651`)**: any family of localized Schubert elliptic
classes `E w x y` satisfying the Rimányi–Weber R-matrix recursion (`main.tex:421–426`) and
matching the identity class `ellLocRed θ h (-μ) 1` equals `ellLocRed θ h (-μ) w` (i.e. with
substitution `μ_i := μ_i⁻¹` and `x_{i+n} := y_i`) for every `w : Equiv.Perm (Fin n)`. -/
theorem schubertEll_eq_ellLocRed {θ : K → K} [IsOddRiemannTheta θ] {n : ℕ} {h : K}
    {μ : Fin n → K}
    (E : Equiv.Perm (Fin n) → (Fin n → K) → (Fin n → K) → K)
    (hE_one : ∀ x y : Fin n → K, E 1 x y = ellLocRed θ h (-μ) 1 x y)
    (hE_step : ∀ (w : Equiv.Perm (Fin n)) (i : Fin (n - 1)),
      (TauCeti.permCoxeterSystem n).length (transposition i * w) =
        (TauCeti.permCoxeterSystem n).length w + 1 →
      ∀ x y : Fin n → K,
        E (transposition i * w) x y =
          ellDemazure θ h i (μ (w⁻¹ (strandSucc i)) - μ (w⁻¹ (strand i)))
            (fun x' ↦ E w x' y) x)
    (w : Equiv.Perm (Fin n)) (x y : Fin n → K)
    (hx : ∀ (u : Equiv.Perm (Fin n)) (a b : Fin (2 * n)), a ≠ b →
      θ (xyVec (x ∘ u) y a - xyVec (x ∘ u) y b) ≠ 0)
    (hh : θ h ≠ 0)
    (hμ : ∀ a b : Fin n, a ≠ b → θ (μ a - μ b) ≠ 0) :
    E w x y = ellLocRed θ h (-μ) w x y := by
  have hinv_all : ∀ (v : Equiv.Perm (Fin n)) (ν : K),
      ν ∈ invWeightMultiset (2 * n) n h (-μ) 1 (embedTopPerm (by omega : n ≤ 2 * n) v) →
      θ ν ≠ 0 := by
    intro v ν hν
    rw [invWeightMultiset_def, Multiset.mem_map] at hν
    rcases hν with ⟨p, hp, rfl⟩
    rw [Finset.mem_val, Finset.mem_filter] at hp
    have hp1 : p.1.1 < n := by
      by_contra hge
      have h1 : n ≤ p.1.1 := Nat.le_of_not_lt hge
      have h2 : n ≤ p.2.1 := le_trans h1 (le_of_lt hp.2.1)
      rw [embedTopPerm_apply_of_ge (by omega : n ≤ 2 * n) v p.1 h1,
        embedTopPerm_apply_of_ge (by omega : n ≤ 2 * n) v p.2 h2] at hp
      exact not_lt_of_gt hp.2.1 hp.2.2
    have hp2 : p.2.1 < n := by
      by_contra hge
      have h2 : n ≤ p.2.1 := Nat.le_of_not_lt hge
      rw [embedTopPerm_apply_of_lt (by omega : n ≤ 2 * n) v p.1 hp1,
        embedTopPerm_apply_of_ge (by omega : n ≤ 2 * n) v p.2 h2] at hp
      have := (v ⟨p.1.1, hp1⟩).2
      exact absurd hp.2.2 (by simp only [Fin.lt_def]; omega)
    simp only [Equiv.Perm.coe_one, Function.comp_id]
    rw [minNodeWeight_of_lt (2 * n) n h (-μ) p.1 hp1,
      minNodeWeight_of_lt (2 * n) n h (-μ) p.2 hp2]
    simp only [Pi.neg_apply,
      show (n : K) * h + -μ ⟨p.1.1, hp1⟩ - ((n : K) * h + -μ ⟨p.2.1, hp2⟩) =
        μ ⟨p.2.1, hp2⟩ - μ ⟨p.1.1, hp1⟩ by ring]
    exact hμ ⟨p.2.1, hp2⟩ ⟨p.1.1, hp1⟩
      (fun h' ↦ ne_of_lt hp.2.1 (Fin.ext (congrArg Fin.val h').symm))
  have hmain : ∀ (ℓ : ℕ) (v : Equiv.Perm (Fin n)),
      (TauCeti.permCoxeterSystem n).length v = ℓ →
      ∀ u : Equiv.Perm (Fin n), E v (x ∘ u) y = ellLocRed θ h (-μ) v (x ∘ u) y := by
    intro ℓ
    induction ℓ with
    | zero =>
        intro v hv u
        have hv1 : v = 1 := (TauCeti.permCoxeterSystem n).length_eq_zero_iff.mp hv
        subst hv1; exact hE_one (x ∘ u) y
    | succ k ih =>
        intro v hv u
        obtain ⟨ω, hred, hprod⟩ := exists_reduced_word v
        cases ω with
        | nil =>
            rw [CoxeterSystem.IsReduced, hprod, hv] at hred; exact absurd hred (by simp)
        | cons i ω' =>
            let cs := TauCeti.permCoxeterSystem n
            let v' := cs.wordProd ω'
            have hv_eq : v = transposition i * v' := by
              rw [← hprod, CoxeterSystem.wordProd_cons, TauCeti.permCoxeterSystem_simple]
            have hlen_t : ω'.length = k := by
              have hlen_c : (i :: ω').length = k + 1 := hred.symm.trans (hprod ▸ hv)
              simpa using hlen_c
            have hle1 : cs.length v' ≤ k := by
              rw [← hlen_t]; exact cs.length_wordProd_le ω'
            have hle2 : k + 1 ≤ 1 + cs.length v' := by
              have htri := cs.length_mul_le (cs.simple i) v'
              rw [cs.length_simple, TauCeti.permCoxeterSystem_simple, ← hv_eq, hv] at htri
              exact htri
            have hv'_len : cs.length v' = k := by omega
            have hstep : cs.length (transposition i * v') = cs.length v' + 1 := by
              rw [← hv_eq, hv, hv'_len]
            rw [hv_eq, hE_step v' i hstep (x ∘ u) y,
              ellLocRed_rMatrix_step hstep (hx u) hh (hinv_all (transposition i * v')),
              ellDemazure_def, ellDemazure_def, ih v' hv'_len u,
              show (x ∘ u) ∘ transposition i = x ∘ (u * transposition i) from rfl,
              ih v' hv'_len (u * transposition i)]
  simpa using hmain ((TauCeti.permCoxeterSystem n).length w) w rfl 1

/-- Bott–Samelson recursion operator (Section 7, `main.tex:414–419`):
$\delta(y_{i+1}/y_i, \mu_{i+1}/\mu_i) s_i^\mu f + \delta(y_{i+1}/y_i, h) s_i^y s_i^\mu f$. -/
def bsRecursionOp (θ : K → K) {n : ℕ} (h : K) (i : Fin (n - 1))
    (f : (Fin n → K) → (Fin n → K) → (Fin n → K) → K)
    (x y μ : Fin n → K) : K :=
  ellDelta θ (y (strandSucc i) - y (strand i)) (μ (strandSucc i) - μ (strand i)) *
      f x y (μ ∘ transposition i) +
    ellDelta θ (y (strandSucc i) - y (strand i)) h *
      f x (y ∘ transposition i) (μ ∘ transposition i)

/-- Verification of Section 7 dual recursions (`BSrecursion` vs `Rrecursion`) for `n = 2, w = 1`
at both fixed points `y = x` and `y = x ∘ s_1` of $\mathcal{F}\ell_2$. -/
theorem bs_eq_rmatrix_n2_fixedPoints {θ : K → K} [IsOddRiemannTheta θ] {h : K}
    {x μ : Fin 2 → K}
    (hx : θ (x 0 - x 1) ≠ 0) (hμ0 : θ (-μ 0) ≠ 0) (hμ1 : θ (-μ 1) ≠ 0)
    (hxh0 : θ (x 0 - x 1 + h) ≠ 0) (hxh1 : θ (x 1 - x 0 + h) ≠ 0) :
    let i0 : Fin (2 - 1) := ⟨0, by omega⟩
    let s0 : Equiv.Perm (Fin 2) := transposition i0
    let f := fun x' y' μ' ↦ ellLocRedSimplified θ h (-μ') x' y'
    bsRecursionOp θ h i0 f x x μ =
      ellDemazure θ h i0 (μ 1 - μ 0) (fun x' ↦ f x' x μ) x ∧
    bsRecursionOp θ h i0 f x (x ∘ s0) μ =
      ellDemazure θ h i0 (μ 1 - μ 0) (fun x' ↦ f x' (x ∘ s0) μ) x := by
  intro i0 s0 f
  have hst0 : strand i0 = 0 := Fin.ext (val_strand i0)
  have hst1 : strandSucc i0 = 1 := Fin.ext (val_strandSucc i0)
  have hs0_0 : s0 0 = 1 := by
    dsimp [s0]; rw [transposition_eq_swap, hst0, hst1, Equiv.swap_apply_left]
  have hs0_1 : s0 1 = 0 := by
    dsimp [s0]; rw [transposition_eq_swap, hst0, hst1, Equiv.swap_apply_right]
  have hs0_ne : s0 ≠ 1 := by
    intro h1
    have h0 := congrArg (fun g : Equiv.Perm (Fin 2) ↦ g 0) h1
    rw [hs0_0] at h0; exact absurd h0 (by decide)
  have hx_all : ∀ a b : Fin 2, a ≠ b → θ (x a - x b) ≠ 0 := by
    intro a b hab; fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact hx
    · change θ (x 1 - x 0) ≠ 0
      rw [IsOddRiemannTheta.map_sub_swap θ (x 1) (x 0)]; exact neg_ne_zero.mpr hx
    · exact absurd rfl hab
  have hxh_all : ∀ a b : Fin 2, a ≠ b → θ (x a - x b + h) ≠ 0 := by
    intro a b hab; fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact hxh0
    · exact hxh1
    · exact absurd rfl hab
  have hμ_all : ∀ σ : Equiv.Perm (Fin 2), ∀ k : Fin 2, θ ((-(μ ∘ σ)) k) ≠ 0 := by
    intro σ k
    simp only [Pi.neg_apply, Function.comp_apply]
    have := (σ k).2
    rcases Nat.lt_succ_iff_lt_or_eq.mp this with h' | h'
    · rw [show σ k = 0 from Fin.ext (by omega)]; exact hμ0
    · rw [show σ k = 1 from Fin.ext h']; exact hμ1
  have hf_id : ∀ σ : Equiv.Perm (Fin 2), f x x (μ ∘ σ) = 1 := fun σ ↦ by
    simpa [f] using ellLocRedSimplified_restrict (θ := θ) (h := h) (μ := -(μ ∘ σ)) (x := x) 1
      hx_all (hμ_all σ) hxh_all
  have hf_sw : ∀ σ : Equiv.Perm (Fin 2), f x (x ∘ s0) (μ ∘ σ) = 0 := fun σ ↦ by
    simpa [f, hs0_ne] using ellLocRedSimplified_restrict (θ := θ) (h := h) (μ := -(μ ∘ σ)) (x := x)
      s0 hx_all (hμ_all σ) hxh_all
  have hs0_mul : s0 * s0 = 1 := transposition_mul_self i0
  have hsw : x = (x ∘ s0) ∘ s0 := by
    funext a; simp only [Function.comp_apply]
    change x a = x ((s0 * s0) a); rw [hs0_mul]; rfl
  have hf_s0_x : f (x ∘ s0) x μ = 0 := by
    have hx' : ∀ a b : Fin 2, a ≠ b → θ ((x ∘ s0) a - (x ∘ s0) b) ≠ 0 := fun a b hab ↦
      hx_all (s0 a) (s0 b) (fun h' ↦ hab (s0.injective h'))
    have hxh' : ∀ a b : Fin 2, a ≠ b → θ ((x ∘ s0) a - (x ∘ s0) b + h) ≠ 0 := fun a b hab ↦
      hxh_all (s0 a) (s0 b) (fun h' ↦ hab (s0.injective h'))
    have hrew : f (x ∘ s0) x μ = f (x ∘ s0) ((x ∘ s0) ∘ s0) μ :=
      congrArg (fun y' ↦ f (x ∘ s0) y' μ) hsw
    rw [hrew]
    simpa [f, hs0_ne] using ellLocRedSimplified_restrict (θ := θ) (h := h) (μ := -μ)
      (x := x ∘ s0) s0 hx' (by simpa using hμ_all 1) hxh'
  have hf_s0_s0 : f (x ∘ s0) (x ∘ s0) μ = 1 := by
    have hx' : ∀ a b : Fin 2, a ≠ b → θ ((x ∘ s0) a - (x ∘ s0) b) ≠ 0 := fun a b hab ↦
      hx_all (s0 a) (s0 b) (fun h' ↦ hab (s0.injective h'))
    have hxh' : ∀ a b : Fin 2, a ≠ b → θ ((x ∘ s0) a - (x ∘ s0) b + h) ≠ 0 := fun a b hab ↦
      hxh_all (s0 a) (s0 b) (fun h' ↦ hab (s0.injective h'))
    simpa [f] using ellLocRedSimplified_restrict (θ := θ) (h := h) (μ := -μ)
      (x := x ∘ s0) 1 hx' (by simpa using hμ_all 1) hxh'
  constructor
  · rw [bsRecursionOp, ellDemazure_def, hst0, hst1]
    have h1 : f x x μ = 1 := by simpa using hf_id 1
    rw [hf_id s0, hf_sw s0, h1, hf_s0_x]; ring
  · rw [bsRecursionOp, ellDemazure_def, hst0, hst1]
    have h0 : f x (x ∘ s0) μ = 0 := by simpa using hf_sw 1
    rw [← hsw, hf_sw s0, hf_id s0, h0, hf_s0_s0]
    simp only [Function.comp_apply, hs0_0, hs0_1]; ring

end SchubertVarieties

end Papers.arxiv_2404_08911
