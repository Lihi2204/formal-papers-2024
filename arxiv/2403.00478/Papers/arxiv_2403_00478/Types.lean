module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Pebody, "Admissable sets do not exist
   for all parameters", arXiv:2403.00478, https://arxiv.org/abs/2403.00478. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00478.Basic
public import PaperLib.Combinatorics.Ramsey.HypergraphRamsey

import Mathlib.Tactic.FinCases

/-!
# Admissible Sets: Vector Types, Typed Clashes, and Nonexistence of $I(N, 4)$ Sets

This module formalizes Section 2 of Luke Pebody, *Admissible sets do not exist for all
parameters* (`arXiv:2403.00478`): prefix types of vectors in $\{0, 1, 2\}^m$, typed three-set
clashes, explicit clashes for types $11$, $211$, $1211$, and $1212$, invariance under the
coordinate involution $v \mapsto v^*$, nonexistence of monotype $I(5, 4)$ and $I(6, 4)$
admissible sets, and the $4$-uniform Ramsey upper bound showing that $I(N, 4)$ admissible sets
do not exist for $N \ge R^{(4)}(5, 5, 5, 5, 5, 5, 6, 6)$.

## Main declarations

- `Papers.arxiv_2403_00478.HasType`: prefix type predicate via `Finset.orderEmbOfFin`.
- `Papers.arxiv_2403_00478.IsTypeClash`,
  `Papers.arxiv_2403_00478.no_isIAdmissible_of_isTypeClash`: typed clash predicate and
  obstruction to monotype $I(m, w)$ admissible sets.
- `Papers.arxiv_2403_00478.type11`, `Papers.arxiv_2403_00478.type211`,
  `Papers.arxiv_2403_00478.type1211`, `Papers.arxiv_2403_00478.type1212` and their starred
  counterparts `type22`, `type122`, `type2122`, `type2121`.
- `Papers.arxiv_2403_00478.clashes_exist_11`, `Papers.arxiv_2403_00478.clashes_exist_211`,
  `Papers.arxiv_2403_00478.clashes_exist_1211`, `Papers.arxiv_2403_00478.clashes_exist_1212`,
  and `Papers.arxiv_2403_00478.IsTypeClash.star`.
- `Papers.arxiv_2403_00478.no_monotype_five_four`,
  `Papers.arxiv_2403_00478.no_monotype_six_four`,
  `Papers.arxiv_2403_00478.exists_prefix_type_of_four_le_card_supp`.
- `Papers.arxiv_2403_00478.ramseyFourTypeBound`,
  `Papers.arxiv_2403_00478.no_isIAdmissible_four_of_le_hypergraphRamsey`:
  nonexistence of $I(N, 4)$ admissible sets for $N \ge R^{(4)}(5, 5, 5, 5, 5, 5, 6, 6)$.

## Source correspondence

Corresponds to Section 2 (`admissable.tex:106-217`) of `arXiv:2403.00478`:
- `\label{C:clashes matter}`: `no_isIAdmissible_of_isTypeClash`.
- `\label{T:clashes exist}`: `clashes_exist_11`, `clashes_exist_211`, `clashes_exist_1211`,
  `clashes_exist_1212`.
- `\label{L:clashes can be starred}`: `IsTypeClash.star`.
- `\label{C:no monotype sets}`: `no_monotype_five_four`, `no_monotype_six_four`.
- `\label{C:boom}`: `ramseyFourTypeBound`, `no_isIAdmissible_four_of_le_hypergraphRamsey`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_00478

/-! ### 1. Prefix Types and Compatibility with Star and Restriction -/

section PrefixTypes

private lemma orderEmbOfFin_congr {α : Type*} [LinearOrder α] {s₁ s₂ : Finset α} {k₁ k₂ : ℕ}
    (hs : s₁ = s₂) (hk : k₁ = k₂) (h₁ : s₁.card = k₁) (h₂ : s₂.card = k₂) (i : Fin k₁) :
    s₁.orderEmbOfFin h₁ i = s₂.orderEmbOfFin h₂ (Fin.cast hk i) := by
  subst hs
  subst hk
  rfl

/-- A vector `v : Fin m → Fin 3` has type `t : Fin k → Fin 3` if its support has cardinality at
least `k` and its `i`-th nonzero coordinate in increasing order equals `t i` for every `i`. -/
def HasType {m k : ℕ} (t : Fin k → Fin 3) (v : Fin m → Fin 3) : Prop :=
  ∃ h : k ≤ (vecSupp v).card,
    ∀ i : Fin k, v ((vecSupp v).orderEmbOfFin rfl (Fin.castLE h i)) = t i

/-- Definitional equality for `HasType`. -/
lemma hasType_def {m k : ℕ} (t : Fin k → Fin 3) (v : Fin m → Fin 3) :
    HasType t v =
      (∃ h : k ≤ (vecSupp v).card,
        ∀ i : Fin k, v ((vecSupp v).orderEmbOfFin rfl (Fin.castLE h i)) = t i) := rfl

/-- Unfolding characterization of `HasType`. -/
@[simp, grind =]
lemma hasType_iff {m k : ℕ} {t : Fin k → Fin 3} {v : Fin m → Fin 3} :
    HasType t v ↔
      ∃ h : k ≤ (vecSupp v).card,
        ∀ i : Fin k, v ((vecSupp v).orderEmbOfFin rfl (Fin.castLE h i)) = t i := Iff.rfl

/-- A vector of type `t : Fin k → Fin 3` has support cardinality at least `k`. -/
lemma HasType.card_le {m k : ℕ} {t : Fin k → Fin 3} {v : Fin m → Fin 3}
    (hv : HasType t v) : k ≤ (vecSupp v).card :=
  hv.1

/-- Evaluation of `v` at its `i`-th nonzero coordinate when `HasType t v` holds. -/
lemma HasType.apply {m k : ℕ} {t : Fin k → Fin 3} {v : Fin m → Fin 3}
    (hv : HasType t v) (i : Fin k) (hi : i.1 < (vecSupp v).card) :
    v ((vecSupp v).orderEmbOfFin rfl ⟨i.1, hi⟩) = t i :=
  hv.2 i

/-- A starred vector `starVec v` has type `t` if and only if `v` has type `starVec t`. -/
theorem hasType_starVec_iff {m k : ℕ} (t : Fin k → Fin 3) (v : Fin m → Fin 3) :
    HasType t (starVec v) ↔ HasType (starVec t) v := by
  have hcard : (vecSupp (starVec v)).card = (vecSupp v).card := by
    rw [vecSupp_starVec]
  have hemb : ∀ i : Fin (vecSupp (starVec v)).card,
      (vecSupp (starVec v)).orderEmbOfFin rfl i =
        (vecSupp v).orderEmbOfFin rfl (Fin.cast hcard i) := fun i ↦
    orderEmbOfFin_congr (vecSupp_starVec v) hcard rfl rfl i
  simp only [hasType_iff]
  constructor
  · rintro ⟨hk, hval⟩
    refine ⟨hcard ▸ hk, fun i ↦ ?_⟩
    have h1 := hval i
    rw [starVec_apply, hemb] at h1
    have h2 : starFin3 (starFin3 (v ((vecSupp v).orderEmbOfFin rfl
        (Fin.castLE (hcard ▸ hk) i)))) = starFin3 (t i) := congrArg starFin3 h1
    rw [starFin3_starFin3] at h2
    exact h2.trans (starVec_apply t i).symm
  · rintro ⟨hk, hval⟩
    refine ⟨hcard.symm ▸ hk, fun i ↦ ?_⟩
    rw [starVec_apply, hemb]
    have h1 := hval i
    rw [starVec_apply] at h1
    exact (congrArg starFin3 h1).trans (starFin3_starFin3 (t i))

/-- `starVec v` has type `starVec t` if and only if `v` has type `t`. -/
theorem hasType_starVec_starVec_iff {m k : ℕ} (t : Fin k → Fin 3) (v : Fin m → Fin 3) :
    HasType (starVec t) (starVec v) ↔ HasType t v := by
  rw [hasType_starVec_iff, starVec_starVec]

/-- Restriction along an order embedding `e : Fin n ↪o Fin m` preserves `HasType` whenever
`vecSupp v ⊆ Finset.univ.map e.toEmbedding`. -/
theorem hasType_restrictVec_iff {n m k : ℕ} (e : Fin n ↪o Fin m) (t : Fin k → Fin 3)
    (v : Fin m → Fin 3) (hsub : vecSupp v ⊆ Finset.univ.map e.toEmbedding) :
    HasType t (restrictVec e v) ↔ HasType t v := by
  have hmap : (vecSupp (restrictVec e v)).map e.toEmbedding = vecSupp v := by
    rw [vecSupp_restrictVec, Finset.inter_eq_left.mpr hsub]
  have hcard : (vecSupp (restrictVec e v)).card = (vecSupp v).card := by
    rw [← Finset.card_map e.toEmbedding, hmap]
  let f : Fin (vecSupp (restrictVec e v)).card → Fin m :=
    fun i ↦ e ((vecSupp (restrictVec e v)).orderEmbOfFin rfl i)
  have hf_mem : ∀ i, f i ∈ vecSupp v := by
    intro i
    rw [← hmap]
    exact Finset.mem_map.mpr
      ⟨(vecSupp (restrictVec e v)).orderEmbOfFin rfl i, Finset.orderEmbOfFin_mem _ _ _, rfl⟩
  have hf_mono : StrictMono f :=
    e.strictMono.comp ((vecSupp (restrictVec e v)).orderEmbOfFin rfl).strictMono
  have hf_eq : f = (vecSupp v).orderEmbOfFin hcard.symm :=
    Finset.orderEmbOfFin_unique hcard.symm hf_mem hf_mono
  have hemb : ∀ i : Fin (vecSupp (restrictVec e v)).card,
      e ((vecSupp (restrictVec e v)).orderEmbOfFin rfl i) =
        (vecSupp v).orderEmbOfFin rfl (Fin.cast hcard i) := by
    intro i
    change f i = (vecSupp v).orderEmbOfFin rfl (Fin.cast hcard i)
    rw [hf_eq]
    exact orderEmbOfFin_congr rfl hcard hcard.symm rfl i
  simp only [hasType_iff]
  constructor
  · rintro ⟨hk, hval⟩
    refine ⟨hcard ▸ hk, fun i ↦ ?_⟩
    have h1 := hval i
    rw [restrictVec_apply, hemb] at h1
    exact h1
  · rintro ⟨hk, hval⟩
    refine ⟨hcard.symm ▸ hk, fun i ↦ ?_⟩
    rw [restrictVec_apply, hemb]
    exact hval i

/-- If `vecSupp v ⊆ Finset.univ.map e.toEmbedding` and `HasType t v`, then
`HasType t (restrictVec e v)`. -/
theorem hasType_restrictVec {n m k : ℕ} {e : Fin n ↪o Fin m} {t : Fin k → Fin 3}
    {v : Fin m → Fin 3} (hsub : vecSupp v ⊆ Finset.univ.map e.toEmbedding)
    (hv : HasType t v) : HasType t (restrictVec e v) :=
  (hasType_restrictVec_iff e t v hsub).mpr hv

end PrefixTypes

/-! ### 2. Typed Clashes and Nonexistence of Monotype $I(m, w)$ Admissible Sets -/

section TypeClashes

/-- Three pairwise distinct `w`-element subsets `S₁, S₂, S₃ ⊆ Fin m` form a type-`t` clash if
any `v₁ ∈ vecsWithSupp S₁`, `v₂ ∈ vecsWithSupp S₂`, `v₃ ∈ vecsWithSupp S₃` of type `t` form a
three-element clash. -/
def IsTypeClash {m k : ℕ} (w : ℕ) (t : Fin k → Fin 3)
    (S₁ S₂ S₃ : Finset (Fin m)) : Prop :=
  S₁.card = w ∧ S₂.card = w ∧ S₃.card = w ∧ S₁ ≠ S₂ ∧ S₁ ≠ S₃ ∧ S₂ ≠ S₃ ∧
    ∀ v₁ ∈ vecsWithSupp S₁, ∀ v₂ ∈ vecsWithSupp S₂, ∀ v₃ ∈ vecsWithSupp S₃,
      HasType t v₁ → HasType t v₂ → HasType t v₃ → IsThreeClash v₁ v₂ v₃

/-- Definitional equality for `IsTypeClash`. -/
lemma isTypeClash_def {m k : ℕ} (w : ℕ) (t : Fin k → Fin 3)
    (S₁ S₂ S₃ : Finset (Fin m)) :
    IsTypeClash w t S₁ S₂ S₃ =
      (S₁.card = w ∧ S₂.card = w ∧ S₃.card = w ∧ S₁ ≠ S₂ ∧ S₁ ≠ S₃ ∧ S₂ ≠ S₃ ∧
        ∀ v₁ ∈ vecsWithSupp S₁, ∀ v₂ ∈ vecsWithSupp S₂, ∀ v₃ ∈ vecsWithSupp S₃,
          HasType t v₁ → HasType t v₂ → HasType t v₃ → IsThreeClash v₁ v₂ v₃) := rfl

/-- Unfolding characterization of `IsTypeClash`. -/
@[simp, grind =]
lemma isTypeClash_iff {m k : ℕ} {w : ℕ} {t : Fin k → Fin 3}
    {S₁ S₂ S₃ : Finset (Fin m)} :
    IsTypeClash w t S₁ S₂ S₃ ↔
      S₁.card = w ∧ S₂.card = w ∧ S₃.card = w ∧ S₁ ≠ S₂ ∧ S₁ ≠ S₃ ∧ S₂ ≠ S₃ ∧
        ∀ v₁ ∈ vecsWithSupp S₁, ∀ v₂ ∈ vecsWithSupp S₂, ∀ v₃ ∈ vecsWithSupp S₃,
          HasType t v₁ → HasType t v₂ → HasType t v₃ → IsThreeClash v₁ v₂ v₃ := Iff.rfl

/-- If `S₁, S₂, S₃` form a type-`t` clash of weight `w`, then there is no `I(m, w)` admissible
set whose elements all have type `t`. -/
theorem no_isIAdmissible_of_isTypeClash {m k w : ℕ} {t : Fin k → Fin 3}
    {S₁ S₂ S₃ : Finset (Fin m)} (hclash : IsTypeClash w t S₁ S₂ S₃) :
    ¬ ∃ A : Finset (Fin m → Fin 3), IsIAdmissible m w A ∧ ∀ v ∈ A, HasType t v := by
  rintro ⟨A, hA, ht⟩
  rcases isTypeClash_iff.mp hclash with ⟨h1, h2, h3, -, -, -, hcl⟩
  have hI : IsI m w A := (isIAdmissible_iff.mp hA).1
  have hAdm : IsAdmissible A := (isIAdmissible_iff.mp hA).2
  let v₁ := vecOfSupp hI S₁ h1
  let v₂ := vecOfSupp hI S₂ h2
  let v₃ := vecOfSupp hI S₃ h3
  have hv₁A : v₁ ∈ A := vecOfSupp_mem hI h1
  have hv₂A : v₂ ∈ A := vecOfSupp_mem hI h2
  have hv₃A : v₃ ∈ A := vecOfSupp_mem hI h3
  have hv₁S : v₁ ∈ vecsWithSupp S₁ := mem_vecsWithSupp.mpr (vecSupp_vecOfSupp hI h1)
  have hv₂S : v₂ ∈ vecsWithSupp S₂ := mem_vecsWithSupp.mpr (vecSupp_vecOfSupp hI h2)
  have hv₃S : v₃ ∈ vecsWithSupp S₃ := mem_vecsWithSupp.mpr (vecSupp_vecOfSupp hI h3)
  exact (isAdmissible_iff.mp hAdm).2 v₁ hv₁A v₂ hv₂A v₃ hv₃A
    (hcl v₁ hv₁S v₂ hv₂S v₃ hv₃S (ht v₁ hv₁A) (ht v₂ hv₂A) (ht v₃ hv₃A))

/-- A type-`t` clash is also a type-`starVec t` clash. -/
theorem IsTypeClash.star {m k w : ℕ} {t : Fin k → Fin 3} {S₁ S₂ S₃ : Finset (Fin m)}
    (h : IsTypeClash w t S₁ S₂ S₃) :
    IsTypeClash w (starVec t) S₁ S₂ S₃ := by
  rcases isTypeClash_iff.mp h with ⟨h1, h2, h3, h12, h13, h23, hcl⟩
  rw [isTypeClash_iff]
  refine ⟨h1, h2, h3, h12, h13, h23, fun v₁ hv₁ v₂ hv₂ v₃ hv₃ ht₁ ht₂ ht₃ ↦ ?_⟩
  have hv₁' : starVec v₁ ∈ vecsWithSupp S₁ := by
    rw [mem_vecsWithSupp, vecSupp_starVec]
    exact mem_vecsWithSupp.mp hv₁
  have hv₂' : starVec v₂ ∈ vecsWithSupp S₂ := by
    rw [mem_vecsWithSupp, vecSupp_starVec]
    exact mem_vecsWithSupp.mp hv₂
  have hv₃' : starVec v₃ ∈ vecsWithSupp S₃ := by
    rw [mem_vecsWithSupp, vecSupp_starVec]
    exact mem_vecsWithSupp.mp hv₃
  have hthree : IsThreeClash (starVec v₁) (starVec v₂) (starVec v₃) :=
    hcl (starVec v₁) hv₁' (starVec v₂) hv₂' (starVec v₃) hv₃'
      ((hasType_starVec_iff t v₁).mpr ht₁)
      ((hasType_starVec_iff t v₂).mpr ht₂)
      ((hasType_starVec_iff t v₃).mpr ht₃)
  exact (isThreeClash_starVec_iff v₁ v₂ v₃).mp hthree

end TypeClashes

/-! ### 3. Concrete Prefix Types and Explicit Clashes -/

section ConcreteTypesAndClashes

/-- Prefix type `11`. -/
def type11 : Fin 2 → Fin 3 := ![1, 1]

/-- Prefix type `211`. -/
def type211 : Fin 3 → Fin 3 := ![2, 1, 1]

/-- Prefix type `1211`. -/
def type1211 : Fin 4 → Fin 3 := ![1, 2, 1, 1]

/-- Prefix type `1212`. -/
def type1212 : Fin 4 → Fin 3 := ![1, 2, 1, 2]

/-- Starred prefix type `22 = starVec type11`. -/
def type22 : Fin 2 → Fin 3 := starVec type11

/-- Starred prefix type `122 = starVec type211`. -/
def type122 : Fin 3 → Fin 3 := starVec type211

/-- Starred prefix type `2122 = starVec type1211`. -/
def type2122 : Fin 4 → Fin 3 := starVec type1211

/-- Starred prefix type `2121 = starVec type1212`. -/
def type2121 : Fin 4 → Fin 3 := starVec type1212

/-- Definitional equality for `type11`. -/
lemma type11_def : type11 = ![1, 1] := rfl

/-- Definitional equality for `type211`. -/
lemma type211_def : type211 = ![2, 1, 1] := rfl

/-- Definitional equality for `type1211`. -/
lemma type1211_def : type1211 = ![1, 2, 1, 1] := rfl

/-- Definitional equality for `type1212`. -/
lemma type1212_def : type1212 = ![1, 2, 1, 2] := rfl

/-- Definitional equality for `type22`. -/
lemma type22_def : type22 = starVec type11 := rfl

/-- Definitional equality for `type122`. -/
lemma type122_def : type122 = starVec type211 := rfl

/-- Definitional equality for `type2122`. -/
lemma type2122_def : type2122 = starVec type1211 := rfl

/-- Definitional equality for `type2121`. -/
lemma type2121_def : type2121 = starVec type1212 := rfl

/-- Explicit vector representation of `type22`. -/
lemma type22_eq : type22 = ![2, 2] := by
  funext i
  fin_cases i <;> simp [type22, type11]

/-- Explicit vector representation of `type122`. -/
lemma type122_eq : type122 = ![1, 2, 2] := by
  funext i
  fin_cases i <;> simp [type122, type211]

/-- Explicit vector representation of `type2122`. -/
lemma type2122_eq : type2122 = ![2, 1, 2, 2] := by
  funext i
  fin_cases i <;> simp [type2122, type1211]

/-- Explicit vector representation of `type2121`. -/
lemma type2121_eq : type2121 = ![2, 1, 2, 1] := by
  funext i
  fin_cases i <;> simp [type2121, type1212]

private lemma hasType_apply_of_strictMono {m k w : ℕ} {t : Fin k → Fin 3} {v : Fin m → Fin 3}
    {S : Finset (Fin m)} (hS : vecSupp v = S) (hSw : S.card = w)
    (ht : HasType t v) {f : Fin w → Fin m} (hf_mem : ∀ j, f j ∈ S) (hf_mono : StrictMono f)
    (i : Fin k) (hi : i.1 < w) {idx : Fin m} (hidx : f ⟨i.1, hi⟩ = idx)
    {val : Fin 3} (hval : t i = val) :
    v idx = val := by
  have hf_eq : f = S.orderEmbOfFin hSw := Finset.orderEmbOfFin_unique hSw hf_mem hf_mono
  have hk : (vecSupp v).card = w := by rw [hS, hSw]
  have hemb : S.orderEmbOfFin hSw ⟨i.1, hi⟩ =
      (vecSupp v).orderEmbOfFin rfl ⟨i.1, hk ▸ hi⟩ :=
    (orderEmbOfFin_congr hS hk rfl hSw ⟨i.1, hk ▸ hi⟩).symm
  rw [← hidx, ← hval, hf_eq, hemb]
  exact ht.apply i (hk ▸ hi)

private lemma hasType_of_strictMono {m k : ℕ} {t : Fin k → Fin 3} {v : Fin m → Fin 3}
    {S : Finset (Fin m)} (hS : vecSupp v = S) (hSk : S.card = k)
    {f : Fin k → Fin m} (hf_mem : ∀ j, f j ∈ S) (hf_mono : StrictMono f)
    (hval : ∀ i : Fin k, v (f i) = t i) : HasType t v := by
  have hk : (vecSupp v).card = k := by rw [hS, hSk]
  have hf_eq : f = S.orderEmbOfFin hSk := Finset.orderEmbOfFin_unique hSk hf_mem hf_mono
  refine ⟨hk.symm.le, fun i ↦ ?_⟩
  have hemb : (vecSupp v).orderEmbOfFin rfl (Fin.castLE hk.symm.le i) = f i := by
    rw [hf_eq]
    exact orderEmbOfFin_congr hS hk rfl hSk (Fin.castLE hk.symm.le i)
  rw [hemb]
  exact hval i

private lemma eq_zero_of_notMem_vecSupp {m : ℕ} {v : Fin m → Fin 3} {S : Finset (Fin m)}
    (hS : vecSupp v = S) {j : Fin m} (hj : j ∉ S) : v j = 0 := by
  by_contra hne
  exact hj (hS ▸ mem_vecSupp.mpr hne)

private lemma ne_zero_of_mem_vecSupp {m : ℕ} {v : Fin m → Fin 3} {S : Finset (Fin m)}
    (hS : vecSupp v = S) {j : Fin m} (hj : j ∈ S) : v j ≠ 0 :=
  mem_vecSupp.mp (hS ▸ hj)

private lemma ne_of_vecSupp_ne {m : ℕ} {v₁ v₂ : Fin m → Fin 3} {S₁ S₂ : Finset (Fin m)}
    (h₁ : vecSupp v₁ = S₁) (h₂ : vecSupp v₂ = S₂) (hne : S₁ ≠ S₂) : v₁ ≠ v₂ :=
  fun h ↦ hne (by rw [← h₁, ← h₂, h])

/-- Explicit type-`11` clash `{0134, 0234, 1234}` in `Fin 5`. -/
theorem clashes_exist_11 :
    IsTypeClash 4 type11
      ({0, 1, 3, 4} : Finset (Fin 5)) {0, 2, 3, 4} {1, 2, 3, 4} := by
  rw [isTypeClash_iff]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro v₁ hv₁ v₂ hv₂ v₃ hv₃ ht₁ ht₂ ht₃
  have hs₁ : vecSupp v₁ = ({0, 1, 3, 4} : Finset (Fin 5)) := mem_vecsWithSupp.mp hv₁
  have hs₂ : vecSupp v₂ = ({0, 2, 3, 4} : Finset (Fin 5)) := mem_vecsWithSupp.mp hv₂
  have hs₃ : vecSupp v₃ = ({1, 2, 3, 4} : Finset (Fin 5)) := mem_vecsWithSupp.mp hv₃
  have ha0 : v₁ 0 = 1 := hasType_apply_of_strictMono hs₁ (by decide) ht₁ (f := ![0, 1, 3, 4])
    (fun x ↦ by fin_cases x <;> decide) (by decide) 0 (by decide) (by decide) (by decide)
  have ha1 : v₁ 1 = 1 := hasType_apply_of_strictMono hs₁ (by decide) ht₁ (f := ![0, 1, 3, 4])
    (fun x ↦ by fin_cases x <;> decide) (by decide) 1 (by decide) (by decide) (by decide)
  have ha2 : v₁ 2 = 0 := eq_zero_of_notMem_vecSupp hs₁ (by decide)
  have ha3 : v₁ 3 ≠ 0 := ne_zero_of_mem_vecSupp hs₁ (by decide)
  have ha4 : v₁ 4 ≠ 0 := ne_zero_of_mem_vecSupp hs₁ (by decide)
  have hb0 : v₂ 0 = 1 := hasType_apply_of_strictMono hs₂ (by decide) ht₂ (f := ![0, 2, 3, 4])
    (fun x ↦ by fin_cases x <;> decide) (by decide) 0 (by decide) (by decide) (by decide)
  have hb1 : v₂ 1 = 0 := eq_zero_of_notMem_vecSupp hs₂ (by decide)
  have hb2 : v₂ 2 = 1 := hasType_apply_of_strictMono hs₂ (by decide) ht₂ (f := ![0, 2, 3, 4])
    (fun x ↦ by fin_cases x <;> decide) (by decide) 1 (by decide) (by decide) (by decide)
  have hb3 : v₂ 3 ≠ 0 := ne_zero_of_mem_vecSupp hs₂ (by decide)
  have hb4 : v₂ 4 ≠ 0 := ne_zero_of_mem_vecSupp hs₂ (by decide)
  have hc0 : v₃ 0 = 0 := eq_zero_of_notMem_vecSupp hs₃ (by decide)
  have hc1 : v₃ 1 = 1 := hasType_apply_of_strictMono hs₃ (by decide) ht₃ (f := ![1, 2, 3, 4])
    (fun x ↦ by fin_cases x <;> decide) (by decide) 0 (by decide) (by decide) (by decide)
  have hc2 : v₃ 2 = 1 := hasType_apply_of_strictMono hs₃ (by decide) ht₃ (f := ![1, 2, 3, 4])
    (fun x ↦ by fin_cases x <;> decide) (by decide) 1 (by decide) (by decide) (by decide)
  have hc3 : v₃ 3 ≠ 0 := ne_zero_of_mem_vecSupp hs₃ (by decide)
  have hc4 : v₃ 4 ≠ 0 := ne_zero_of_mem_vecSupp hs₃ (by decide)
  rw [isThreeClash_iff]
  refine ⟨ne_of_vecSupp_ne hs₁ hs₂ (by decide), ne_of_vecSupp_ne hs₁ hs₃ (by decide),
    ne_of_vecSupp_ne hs₂ hs₃ (by decide), fun j ↦ ?_⟩
  fin_cases j
  · change IsClashCoord (v₁ 0) (v₂ 0) (v₃ 0); rw [ha0, hb0, hc0]; decide
  · change IsClashCoord (v₁ 1) (v₂ 1) (v₃ 1); rw [ha1, hb1, hc1]; decide
  · change IsClashCoord (v₁ 2) (v₂ 2) (v₃ 2); rw [ha2, hb2, hc2]; decide
  · change IsClashCoord (v₁ 3) (v₂ 3) (v₃ 3)
    rw [isClashCoord_iff_cases]; exact Or.inr (Or.inl ⟨ha3, hb3, hc3⟩)
  · change IsClashCoord (v₁ 4) (v₂ 4) (v₃ 4)
    rw [isClashCoord_iff_cases]; exact Or.inr (Or.inl ⟨ha4, hb4, hc4⟩)

/-- Explicit type-`211` clash `{0124, 0134, 0234}` in `Fin 5`. -/
theorem clashes_exist_211 :
    IsTypeClash 4 type211
      ({0, 1, 2, 4} : Finset (Fin 5)) {0, 1, 3, 4} {0, 2, 3, 4} := by
  rw [isTypeClash_iff]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro v₁ hv₁ v₂ hv₂ v₃ hv₃ ht₁ ht₂ ht₃
  have hs₁ : vecSupp v₁ = ({0, 1, 2, 4} : Finset (Fin 5)) := mem_vecsWithSupp.mp hv₁
  have hs₂ : vecSupp v₂ = ({0, 1, 3, 4} : Finset (Fin 5)) := mem_vecsWithSupp.mp hv₂
  have hs₃ : vecSupp v₃ = ({0, 2, 3, 4} : Finset (Fin 5)) := mem_vecsWithSupp.mp hv₃
  have ha0 : v₁ 0 ≠ 0 := ne_zero_of_mem_vecSupp hs₁ (by decide)
  have ha1 : v₁ 1 = 1 := hasType_apply_of_strictMono hs₁ (by decide) ht₁ (f := ![0, 1, 2, 4])
    (fun x ↦ by fin_cases x <;> decide) (by decide) 1 (by decide) (by decide) (by decide)
  have ha2 : v₁ 2 = 1 := hasType_apply_of_strictMono hs₁ (by decide) ht₁ (f := ![0, 1, 2, 4])
    (fun x ↦ by fin_cases x <;> decide) (by decide) 2 (by decide) (by decide) (by decide)
  have ha3 : v₁ 3 = 0 := eq_zero_of_notMem_vecSupp hs₁ (by decide)
  have ha4 : v₁ 4 ≠ 0 := ne_zero_of_mem_vecSupp hs₁ (by decide)
  have hb0 : v₂ 0 ≠ 0 := ne_zero_of_mem_vecSupp hs₂ (by decide)
  have hb1 : v₂ 1 = 1 := hasType_apply_of_strictMono hs₂ (by decide) ht₂ (f := ![0, 1, 3, 4])
    (fun x ↦ by fin_cases x <;> decide) (by decide) 1 (by decide) (by decide) (by decide)
  have hb2 : v₂ 2 = 0 := eq_zero_of_notMem_vecSupp hs₂ (by decide)
  have hb3 : v₂ 3 = 1 := hasType_apply_of_strictMono hs₂ (by decide) ht₂ (f := ![0, 1, 3, 4])
    (fun x ↦ by fin_cases x <;> decide) (by decide) 2 (by decide) (by decide) (by decide)
  have hb4 : v₂ 4 ≠ 0 := ne_zero_of_mem_vecSupp hs₂ (by decide)
  have hc0 : v₃ 0 ≠ 0 := ne_zero_of_mem_vecSupp hs₃ (by decide)
  have hc1 : v₃ 1 = 0 := eq_zero_of_notMem_vecSupp hs₃ (by decide)
  have hc2 : v₃ 2 = 1 := hasType_apply_of_strictMono hs₃ (by decide) ht₃ (f := ![0, 2, 3, 4])
    (fun x ↦ by fin_cases x <;> decide) (by decide) 1 (by decide) (by decide) (by decide)
  have hc3 : v₃ 3 = 1 := hasType_apply_of_strictMono hs₃ (by decide) ht₃ (f := ![0, 2, 3, 4])
    (fun x ↦ by fin_cases x <;> decide) (by decide) 2 (by decide) (by decide) (by decide)
  have hc4 : v₃ 4 ≠ 0 := ne_zero_of_mem_vecSupp hs₃ (by decide)
  rw [isThreeClash_iff]
  refine ⟨ne_of_vecSupp_ne hs₁ hs₂ (by decide), ne_of_vecSupp_ne hs₁ hs₃ (by decide),
    ne_of_vecSupp_ne hs₂ hs₃ (by decide), fun j ↦ ?_⟩
  fin_cases j
  · change IsClashCoord (v₁ 0) (v₂ 0) (v₃ 0)
    rw [isClashCoord_iff_cases]; exact Or.inr (Or.inl ⟨ha0, hb0, hc0⟩)
  · change IsClashCoord (v₁ 1) (v₂ 1) (v₃ 1); rw [ha1, hb1, hc1]; decide
  · change IsClashCoord (v₁ 2) (v₂ 2) (v₃ 2); rw [ha2, hb2, hc2]; decide
  · change IsClashCoord (v₁ 3) (v₂ 3) (v₃ 3); rw [ha3, hb3, hc3]; decide
  · change IsClashCoord (v₁ 4) (v₂ 4) (v₃ 4)
    rw [isClashCoord_iff_cases]; exact Or.inr (Or.inl ⟨ha4, hb4, hc4⟩)

/-- Explicit type-`1211` clash `{0123, 0124, 0134}` in `Fin 5`. -/
theorem clashes_exist_1211 :
    IsTypeClash 4 type1211
      ({0, 1, 2, 3} : Finset (Fin 5)) {0, 1, 2, 4} {0, 1, 3, 4} := by
  rw [isTypeClash_iff]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro v₁ hv₁ v₂ hv₂ v₃ hv₃ ht₁ ht₂ ht₃
  have hs₁ : vecSupp v₁ = ({0, 1, 2, 3} : Finset (Fin 5)) := mem_vecsWithSupp.mp hv₁
  have hs₂ : vecSupp v₂ = ({0, 1, 2, 4} : Finset (Fin 5)) := mem_vecsWithSupp.mp hv₂
  have hs₃ : vecSupp v₃ = ({0, 1, 3, 4} : Finset (Fin 5)) := mem_vecsWithSupp.mp hv₃
  have ha0 : v₁ 0 ≠ 0 := ne_zero_of_mem_vecSupp hs₁ (by decide)
  have ha1 : v₁ 1 ≠ 0 := ne_zero_of_mem_vecSupp hs₁ (by decide)
  have ha2 : v₁ 2 = 1 := hasType_apply_of_strictMono hs₁ (by decide) ht₁ (f := ![0, 1, 2, 3])
    (fun x ↦ by fin_cases x <;> decide) (by decide) 2 (by decide) (by decide) (by decide)
  have ha3 : v₁ 3 = 1 := hasType_apply_of_strictMono hs₁ (by decide) ht₁ (f := ![0, 1, 2, 3])
    (fun x ↦ by fin_cases x <;> decide) (by decide) 3 (by decide) (by decide) (by decide)
  have ha4 : v₁ 4 = 0 := eq_zero_of_notMem_vecSupp hs₁ (by decide)
  have hb0 : v₂ 0 ≠ 0 := ne_zero_of_mem_vecSupp hs₂ (by decide)
  have hb1 : v₂ 1 ≠ 0 := ne_zero_of_mem_vecSupp hs₂ (by decide)
  have hb2 : v₂ 2 = 1 := hasType_apply_of_strictMono hs₂ (by decide) ht₂ (f := ![0, 1, 2, 4])
    (fun x ↦ by fin_cases x <;> decide) (by decide) 2 (by decide) (by decide) (by decide)
  have hb3 : v₂ 3 = 0 := eq_zero_of_notMem_vecSupp hs₂ (by decide)
  have hb4 : v₂ 4 = 1 := hasType_apply_of_strictMono hs₂ (by decide) ht₂ (f := ![0, 1, 2, 4])
    (fun x ↦ by fin_cases x <;> decide) (by decide) 3 (by decide) (by decide) (by decide)
  have hc0 : v₃ 0 ≠ 0 := ne_zero_of_mem_vecSupp hs₃ (by decide)
  have hc1 : v₃ 1 ≠ 0 := ne_zero_of_mem_vecSupp hs₃ (by decide)
  have hc2 : v₃ 2 = 0 := eq_zero_of_notMem_vecSupp hs₃ (by decide)
  have hc3 : v₃ 3 = 1 := hasType_apply_of_strictMono hs₃ (by decide) ht₃ (f := ![0, 1, 3, 4])
    (fun x ↦ by fin_cases x <;> decide) (by decide) 2 (by decide) (by decide) (by decide)
  have hc4 : v₃ 4 = 1 := hasType_apply_of_strictMono hs₃ (by decide) ht₃ (f := ![0, 1, 3, 4])
    (fun x ↦ by fin_cases x <;> decide) (by decide) 3 (by decide) (by decide) (by decide)
  rw [isThreeClash_iff]
  refine ⟨ne_of_vecSupp_ne hs₁ hs₂ (by decide), ne_of_vecSupp_ne hs₁ hs₃ (by decide),
    ne_of_vecSupp_ne hs₂ hs₃ (by decide), fun j ↦ ?_⟩
  fin_cases j
  · change IsClashCoord (v₁ 0) (v₂ 0) (v₃ 0)
    rw [isClashCoord_iff_cases]; exact Or.inr (Or.inl ⟨ha0, hb0, hc0⟩)
  · change IsClashCoord (v₁ 1) (v₂ 1) (v₃ 1)
    rw [isClashCoord_iff_cases]; exact Or.inr (Or.inl ⟨ha1, hb1, hc1⟩)
  · change IsClashCoord (v₁ 2) (v₂ 2) (v₃ 2); rw [ha2, hb2, hc2]; decide
  · change IsClashCoord (v₁ 3) (v₂ 3) (v₃ 3); rw [ha3, hb3, hc3]; decide
  · change IsClashCoord (v₁ 4) (v₂ 4) (v₃ 4); rw [ha4, hb4, hc4]; decide

/-- Explicit type-`1212` clash `{0123, 0145, 2345}` in `Fin 6`. -/
theorem clashes_exist_1212 :
    IsTypeClash 4 type1212
      ({0, 1, 2, 3} : Finset (Fin 6)) {0, 1, 4, 5} {2, 3, 4, 5} := by
  rw [isTypeClash_iff]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro v₁ hv₁ v₂ hv₂ v₃ hv₃ ht₁ ht₂ ht₃
  have hs₁ : vecSupp v₁ = ({0, 1, 2, 3} : Finset (Fin 6)) := mem_vecsWithSupp.mp hv₁
  have hs₂ : vecSupp v₂ = ({0, 1, 4, 5} : Finset (Fin 6)) := mem_vecsWithSupp.mp hv₂
  have hs₃ : vecSupp v₃ = ({2, 3, 4, 5} : Finset (Fin 6)) := mem_vecsWithSupp.mp hv₃
  have ha0 : v₁ 0 = 1 := hasType_apply_of_strictMono hs₁ (by decide) ht₁ (f := ![0, 1, 2, 3])
    (fun x ↦ by fin_cases x <;> decide) (by decide) 0 (by decide) (by decide) (by decide)
  have ha1 : v₁ 1 = 2 := hasType_apply_of_strictMono hs₁ (by decide) ht₁ (f := ![0, 1, 2, 3])
    (fun x ↦ by fin_cases x <;> decide) (by decide) 1 (by decide) (by decide) (by decide)
  have ha2 : v₁ 2 = 1 := hasType_apply_of_strictMono hs₁ (by decide) ht₁ (f := ![0, 1, 2, 3])
    (fun x ↦ by fin_cases x <;> decide) (by decide) 2 (by decide) (by decide) (by decide)
  have ha3 : v₁ 3 = 2 := hasType_apply_of_strictMono hs₁ (by decide) ht₁ (f := ![0, 1, 2, 3])
    (fun x ↦ by fin_cases x <;> decide) (by decide) 3 (by decide) (by decide) (by decide)
  have ha4 : v₁ 4 = 0 := eq_zero_of_notMem_vecSupp hs₁ (by decide)
  have ha5 : v₁ 5 = 0 := eq_zero_of_notMem_vecSupp hs₁ (by decide)
  have hb0 : v₂ 0 = 1 := hasType_apply_of_strictMono hs₂ (by decide) ht₂ (f := ![0, 1, 4, 5])
    (fun x ↦ by fin_cases x <;> decide) (by decide) 0 (by decide) (by decide) (by decide)
  have hb1 : v₂ 1 = 2 := hasType_apply_of_strictMono hs₂ (by decide) ht₂ (f := ![0, 1, 4, 5])
    (fun x ↦ by fin_cases x <;> decide) (by decide) 1 (by decide) (by decide) (by decide)
  have hb2 : v₂ 2 = 0 := eq_zero_of_notMem_vecSupp hs₂ (by decide)
  have hb3 : v₂ 3 = 0 := eq_zero_of_notMem_vecSupp hs₂ (by decide)
  have hb4 : v₂ 4 = 1 := hasType_apply_of_strictMono hs₂ (by decide) ht₂ (f := ![0, 1, 4, 5])
    (fun x ↦ by fin_cases x <;> decide) (by decide) 2 (by decide) (by decide) (by decide)
  have hb5 : v₂ 5 = 2 := hasType_apply_of_strictMono hs₂ (by decide) ht₂ (f := ![0, 1, 4, 5])
    (fun x ↦ by fin_cases x <;> decide) (by decide) 3 (by decide) (by decide) (by decide)
  have hc0 : v₃ 0 = 0 := eq_zero_of_notMem_vecSupp hs₃ (by decide)
  have hc1 : v₃ 1 = 0 := eq_zero_of_notMem_vecSupp hs₃ (by decide)
  have hc2 : v₃ 2 = 1 := hasType_apply_of_strictMono hs₃ (by decide) ht₃ (f := ![2, 3, 4, 5])
    (fun x ↦ by fin_cases x <;> decide) (by decide) 0 (by decide) (by decide) (by decide)
  have hc3 : v₃ 3 = 2 := hasType_apply_of_strictMono hs₃ (by decide) ht₃ (f := ![2, 3, 4, 5])
    (fun x ↦ by fin_cases x <;> decide) (by decide) 1 (by decide) (by decide) (by decide)
  have hc4 : v₃ 4 = 1 := hasType_apply_of_strictMono hs₃ (by decide) ht₃ (f := ![2, 3, 4, 5])
    (fun x ↦ by fin_cases x <;> decide) (by decide) 2 (by decide) (by decide) (by decide)
  have hc5 : v₃ 5 = 2 := hasType_apply_of_strictMono hs₃ (by decide) ht₃ (f := ![2, 3, 4, 5])
    (fun x ↦ by fin_cases x <;> decide) (by decide) 3 (by decide) (by decide) (by decide)
  rw [isThreeClash_iff]
  refine ⟨ne_of_vecSupp_ne hs₁ hs₂ (by decide), ne_of_vecSupp_ne hs₁ hs₃ (by decide),
    ne_of_vecSupp_ne hs₂ hs₃ (by decide), fun j ↦ ?_⟩
  fin_cases j
  · change IsClashCoord (v₁ 0) (v₂ 0) (v₃ 0); rw [ha0, hb0, hc0]; decide
  · change IsClashCoord (v₁ 1) (v₂ 1) (v₃ 1); rw [ha1, hb1, hc1]; decide
  · change IsClashCoord (v₁ 2) (v₂ 2) (v₃ 2); rw [ha2, hb2, hc2]; decide
  · change IsClashCoord (v₁ 3) (v₂ 3) (v₃ 3); rw [ha3, hb3, hc3]; decide
  · change IsClashCoord (v₁ 4) (v₂ 4) (v₃ 4); rw [ha4, hb4, hc4]; decide
  · change IsClashCoord (v₁ 5) (v₂ 5) (v₃ 5); rw [ha5, hb5, hc5]; decide

/-- There are no `I(5, 4)` admissible sets whose elements all have a single type from
`{11, 1211, 122, 211, 2122, 22}`. -/
theorem no_monotype_five_four :
    (¬ ∃ A : Finset (Fin 5 → Fin 3), IsIAdmissible 5 4 A ∧ ∀ v ∈ A, HasType type11 v) ∧
    (¬ ∃ A : Finset (Fin 5 → Fin 3), IsIAdmissible 5 4 A ∧ ∀ v ∈ A, HasType type1211 v) ∧
    (¬ ∃ A : Finset (Fin 5 → Fin 3), IsIAdmissible 5 4 A ∧ ∀ v ∈ A, HasType type122 v) ∧
    (¬ ∃ A : Finset (Fin 5 → Fin 3), IsIAdmissible 5 4 A ∧ ∀ v ∈ A, HasType type211 v) ∧
    (¬ ∃ A : Finset (Fin 5 → Fin 3), IsIAdmissible 5 4 A ∧ ∀ v ∈ A, HasType type2122 v) ∧
    (¬ ∃ A : Finset (Fin 5 → Fin 3), IsIAdmissible 5 4 A ∧ ∀ v ∈ A, HasType type22 v) :=
  ⟨no_isIAdmissible_of_isTypeClash clashes_exist_11,
   no_isIAdmissible_of_isTypeClash clashes_exist_1211,
   no_isIAdmissible_of_isTypeClash clashes_exist_211.star,
   no_isIAdmissible_of_isTypeClash clashes_exist_211,
   no_isIAdmissible_of_isTypeClash clashes_exist_1211.star,
   no_isIAdmissible_of_isTypeClash clashes_exist_11.star⟩

/-- There are no `I(6, 4)` admissible sets whose elements all have type `1212` or all have
type `2121`. -/
theorem no_monotype_six_four :
    (¬ ∃ A : Finset (Fin 6 → Fin 3), IsIAdmissible 6 4 A ∧ ∀ v ∈ A, HasType type1212 v) ∧
    (¬ ∃ A : Finset (Fin 6 → Fin 3), IsIAdmissible 6 4 A ∧ ∀ v ∈ A, HasType type2121 v) :=
  ⟨no_isIAdmissible_of_isTypeClash clashes_exist_1212,
   no_isIAdmissible_of_isTypeClash clashes_exist_1212.star⟩

end ConcreteTypesAndClashes

/-! ### 4. Exhaustive Prefix Classification and Nonexistence of $I(N, 4)$ Sets -/

section RamseyBound

private lemma fin3_ne_zero_cases {x : Fin 3} (hx : x ≠ 0) : x = 1 ∨ x = 2 := by
  fin_cases x
  · exact (hx rfl).elim
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma hasType_two {m : ℕ} {v : Fin m → Fin 3} {t : Fin 2 → Fin 3}
    (hv : 2 ≤ (vecSupp v).card)
    (h0 : v ((vecSupp v).orderEmbOfFin rfl ⟨0, by omega⟩) = t 0)
    (h1 : v ((vecSupp v).orderEmbOfFin rfl ⟨1, by omega⟩) = t 1) :
    HasType t v := by
  refine ⟨hv, fun i ↦ ?_⟩
  fin_cases i
  · exact h0
  · exact h1

private lemma hasType_three {m : ℕ} {v : Fin m → Fin 3} {t : Fin 3 → Fin 3}
    (hv : 3 ≤ (vecSupp v).card)
    (h0 : v ((vecSupp v).orderEmbOfFin rfl ⟨0, by omega⟩) = t 0)
    (h1 : v ((vecSupp v).orderEmbOfFin rfl ⟨1, by omega⟩) = t 1)
    (h2 : v ((vecSupp v).orderEmbOfFin rfl ⟨2, by omega⟩) = t 2) :
    HasType t v := by
  refine ⟨hv, fun i ↦ ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma hasType_four {m : ℕ} {v : Fin m → Fin 3} {t : Fin 4 → Fin 3}
    (hv : 4 ≤ (vecSupp v).card)
    (h0 : v ((vecSupp v).orderEmbOfFin rfl ⟨0, by omega⟩) = t 0)
    (h1 : v ((vecSupp v).orderEmbOfFin rfl ⟨1, by omega⟩) = t 1)
    (h2 : v ((vecSupp v).orderEmbOfFin rfl ⟨2, by omega⟩) = t 2)
    (h3 : v ((vecSupp v).orderEmbOfFin rfl ⟨3, by omega⟩) = t 3) :
    HasType t v := by
  refine ⟨hv, fun i ↦ ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Every vector `v : Fin m → Fin 3` with at least `4` nonzero coordinates has one of the eight
prefix types `11, 1211, 122, 211, 2122, 22, 1212, 2121`. -/
theorem exists_prefix_type_of_four_le_card_supp {m : ℕ} {v : Fin m → Fin 3}
    (hv : 4 ≤ (vecSupp v).card) :
    HasType type11 v ∨ HasType type1211 v ∨ HasType type122 v ∨ HasType type211 v ∨
      HasType type2122 v ∨ HasType type22 v ∨ HasType type1212 v ∨ HasType type2121 v := by
  have ha0 : v ((vecSupp v).orderEmbOfFin rfl ⟨0, by omega⟩) ≠ 0 :=
    mem_vecSupp.mp (Finset.orderEmbOfFin_mem (vecSupp v) rfl ⟨0, by omega⟩)
  have ha1 : v ((vecSupp v).orderEmbOfFin rfl ⟨1, by omega⟩) ≠ 0 :=
    mem_vecSupp.mp (Finset.orderEmbOfFin_mem (vecSupp v) rfl ⟨1, by omega⟩)
  have ha2 : v ((vecSupp v).orderEmbOfFin rfl ⟨2, by omega⟩) ≠ 0 :=
    mem_vecSupp.mp (Finset.orderEmbOfFin_mem (vecSupp v) rfl ⟨2, by omega⟩)
  have ha3 : v ((vecSupp v).orderEmbOfFin rfl ⟨3, by omega⟩) ≠ 0 :=
    mem_vecSupp.mp (Finset.orderEmbOfFin_mem (vecSupp v) rfl ⟨3, by omega⟩)
  rcases fin3_ne_zero_cases ha0 with h0 | h0 <;> rcases fin3_ne_zero_cases ha1 with h1 | h1
  · refine Or.inl (hasType_two (by omega) ?_ ?_)
    · rw [h0]; decide
    · rw [h1]; decide
  · rcases fin3_ne_zero_cases ha2 with h2 | h2
    · rcases fin3_ne_zero_cases ha3 with h3 | h3
      · refine Or.inr (Or.inl (hasType_four hv ?_ ?_ ?_ ?_))
        · rw [h0]; decide
        · rw [h1]; decide
        · rw [h2]; decide
        · rw [h3]; decide
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (hasType_four hv ?_ ?_ ?_ ?_)))))))
        · rw [h0]; decide
        · rw [h1]; decide
        · rw [h2]; decide
        · rw [h3]; decide
    · refine Or.inr (Or.inr (Or.inl (hasType_three (by omega) ?_ ?_ ?_)))
      · rw [h0]; decide
      · rw [h1]; decide
      · rw [h2, type122_eq]; decide
  · rcases fin3_ne_zero_cases ha2 with h2 | h2
    · refine Or.inr (Or.inr (Or.inr (Or.inl (hasType_three (by omega) ?_ ?_ ?_))))
      · rw [h0]; decide
      · rw [h1]; decide
      · rw [h2]; decide
    · rcases fin3_ne_zero_cases ha3 with h3 | h3
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (hasType_four hv ?_ ?_ ?_ ?_)))))))
        · rw [h0, type2121_eq]; decide
        · rw [h1, type2121_eq]; decide
        · rw [h2, type2121_eq]; decide
        · rw [h3, type2121_eq]; decide
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hasType_four hv ?_ ?_ ?_ ?_)))))
        · rw [h0, type2122_eq]; decide
        · rw [h1, type2122_eq]; decide
        · rw [h2, type2122_eq]; decide
        · rw [h3, type2122_eq]; decide
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hasType_two (by omega) ?_ ?_))))))
    · rw [h0, type22_eq]; decide
    · rw [h1, type22_eq]; decide

/-- Ramsey threshold `R^{(4)}(5, 5, 5, 5, 5, 5, 6, 6)` for eliminating `I(N, 4)` admissible
sets. -/
noncomputable def ramseyFourTypeBound : ℕ :=
  Finset.hypergraphRamsey 4 ![5, 5, 5, 5, 5, 5, 6, 6]

/-- Definitional equality for `ramseyFourTypeBound`. -/
lemma ramseyFourTypeBound_def :
    ramseyFourTypeBound = Finset.hypergraphRamsey 4 ![5, 5, 5, 5, 5, 5, 6, 6] := rfl

/-- Lower bound `5 ≤ ramseyFourTypeBound`. -/
theorem five_le_ramseyFourTypeBound : 5 ≤ ramseyFourTypeBound := by
  obtain ⟨i, hi⟩ := Finset.exists_le_of_isHypergraphRamsey
    (Finset.isHypergraphRamsey_hypergraphRamsey 4 ![5, 5, 5, 5, 5, 5, 6, 6])
  have h5 : 5 ≤ ![5, 5, 5, 5, 5, 5, 6, 6] i := by
    fin_cases i <;> decide
  exact h5.trans hi

/-- Sharper lower bound `6 ≤ ramseyFourTypeBound` (coloring all `4`-subsets of `Fin 5` with
color `6` avoids any monochromatic subset of the target size). -/
theorem six_le_ramseyFourTypeBound : 6 ≤ ramseyFourTypeBound := by
  by_contra! hlt
  have h5 : ramseyFourTypeBound ≤ 5 := Nat.lt_succ_iff.mp hlt
  have hRam : Finset.IsHypergraphRamsey 4 (Fin 5) ![5, 5, 5, 5, 5, 5, 6, 6] :=
    Finset.hypergraphRamsey_le_iff.mp h5
  obtain ⟨i, S, hScard, hSmono⟩ :=
    Finset.isHypergraphRamsey_iff.mp hRam (fun _ ↦ (6 : Fin 8))
  by_cases hi : i.1 < 6
  · have hi5 : ![5, 5, 5, 5, 5, 5, 6, 6] i = 5 := by
      fin_cases i <;> first | rfl | exact absurd hi (by decide)
    have hSuniv : S = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ S) (by simp [hScard, hi5])
    have hc : (6 : Fin 8) = i := Finset.isUniformMono_iff.mp hSmono
      ({0, 1, 2, 3} : Finset (Fin 5)) (by decide) (hSuniv ▸ Finset.subset_univ _)
    have hcval : (6 : ℕ) = i.1 := congrArg Fin.val hc
    omega
  · have hle : S.card ≤ 5 := by simpa using Finset.card_le_univ S
    have hi6 : ![5, 5, 5, 5, 5, 5, 6, 6] i = 6 := by
      fin_cases i <;> first | exact absurd (by decide : _ < 6) hi | rfl
    rw [hi6] at hScard
    omega

private noncomputable def fourTypeColor {N : ℕ} {A : Finset (Fin N → Fin 3)} (hI : IsI N 4 A)
    (e : {e : Finset (Fin N) // e.card = 4}) : Fin 8 := by
  classical
  let v := vecOfSupp hI e.1 e.2
  exact
    if HasType type11 v then 0
    else if HasType type1211 v then 1
    else if HasType type122 v then 2
    else if HasType type211 v then 3
    else if HasType type2122 v then 4
    else if HasType type22 v then 5
    else if HasType type1212 v then 6
    else 7

private lemma hasType_of_fourTypeColor {N : ℕ} {A : Finset (Fin N → Fin 3)} (hI : IsI N 4 A)
    (e : {e : Finset (Fin N) // e.card = 4}) :
    (fourTypeColor hI e = 0 → HasType type11 (vecOfSupp hI e.1 e.2)) ∧
    (fourTypeColor hI e = 1 → HasType type1211 (vecOfSupp hI e.1 e.2)) ∧
    (fourTypeColor hI e = 2 → HasType type122 (vecOfSupp hI e.1 e.2)) ∧
    (fourTypeColor hI e = 3 → HasType type211 (vecOfSupp hI e.1 e.2)) ∧
    (fourTypeColor hI e = 4 → HasType type2122 (vecOfSupp hI e.1 e.2)) ∧
    (fourTypeColor hI e = 5 → HasType type22 (vecOfSupp hI e.1 e.2)) ∧
    (fourTypeColor hI e = 6 → HasType type1212 (vecOfSupp hI e.1 e.2)) ∧
    (fourTypeColor hI e = 7 → HasType type2121 (vecOfSupp hI e.1 e.2)) := by
  classical
  dsimp only [fourTypeColor]
  split_ifs with h0 h1 h2 h3 h4 h5 h6
  · refine ⟨fun _ ↦ h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fun h ↦ absurd h (by decide)
  · refine ⟨?_, fun _ ↦ h1, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fun h ↦ absurd h (by decide)
  · refine ⟨?_, ?_, fun _ ↦ h2, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fun h ↦ absurd h (by decide)
  · refine ⟨?_, ?_, ?_, fun _ ↦ h3, ?_, ?_, ?_, ?_⟩ <;> exact fun h ↦ absurd h (by decide)
  · refine ⟨?_, ?_, ?_, ?_, fun _ ↦ h4, ?_, ?_, ?_⟩ <;> exact fun h ↦ absurd h (by decide)
  · refine ⟨?_, ?_, ?_, ?_, ?_, fun _ ↦ h5, ?_, ?_⟩ <;> exact fun h ↦ absurd h (by decide)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ ↦ h6, ?_⟩ <;> exact fun h ↦ absurd h (by decide)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ ↦ ?_⟩
    all_goals try exact fun h ↦ absurd h (by decide)
    have hcard4 : 4 ≤ (vecSupp (vecOfSupp hI e.1 e.2)).card := by
      rw [vecSupp_vecOfSupp, e.2]
    rcases exists_prefix_type_of_four_le_card_supp hcard4 with
      ht | ht | ht | ht | ht | ht | ht | ht
    · exact absurd ht h0
    · exact absurd ht h1
    · exact absurd ht h2
    · exact absurd ht h3
    · exact absurd ht h4
    · exact absurd ht h5
    · exact absurd ht h6
    · exact ht

private lemma hasType_restrictSub_of_fourTypeColor {N : ℕ} {A : Finset (Fin N → Fin 3)}
    (hI : IsI N 4 A) {i : Fin 8} {T : Finset (Fin N)}
    (hT : T.card = ![5, 5, 5, 5, 5, 5, 6, 6] i)
    (hTmono : Finset.IsUniformMono 4 (fourTypeColor hI) i T) {k : ℕ} {t : Fin k → Fin 3}
    (ht : ∀ e : {e : Finset (Fin N) // e.card = 4},
      fourTypeColor hI e = i → HasType t (vecOfSupp hI e.1 e.2))
    {u : Fin (![5, 5, 5, 5, 5, 5, 6, 6] i) → Fin 3}
    (hu : u ∈ restrictSub T hT A) : HasType t u := by
  obtain ⟨v, hvA, hvT, rfl⟩ := mem_restrictSub.mp hu
  have hvcard : (vecSupp v).card = 4 := (isI_iff.mp hI).1 v hvA
  have hvsub : vecSupp v ⊆ Finset.univ.map (T.orderEmbOfFin hT).toEmbedding := by
    rw [Finset.map_orderEmbOfFin_univ]
    exact hvT
  have hveq : v = vecOfSupp hI (vecSupp v) hvcard := eq_vecOfSupp hI hvcard hvA rfl
  have hc : fourTypeColor hI ⟨vecSupp v, hvcard⟩ = i :=
    Finset.isUniformMono_iff.mp hTmono (vecSupp v) hvcard hvT
  have htv := ht ⟨vecSupp v, hvcard⟩ hc
  rw [← hveq] at htv
  exact hasType_restrictVec hvsub htv

/-- For every `N ≥ ramseyFourTypeBound`, there is no `I(N, 4)` admissible set. -/
theorem no_isIAdmissible_four_of_le_hypergraphRamsey {N : ℕ}
    (hN : ramseyFourTypeBound ≤ N) :
    ¬ ∃ A : Finset (Fin N → Fin 3), IsIAdmissible N 4 A := by
  rintro ⟨A, hA⟩
  have hI : IsI N 4 A := (isIAdmissible_iff.mp hA).1
  have hRam : Finset.IsHypergraphRamsey 4 (Fin N) ![5, 5, 5, 5, 5, 5, 6, 6] :=
    Finset.hypergraphRamsey_le_iff.mp hN
  obtain ⟨i, T, hTcard, hTmono⟩ :=
    Finset.isHypergraphRamsey_iff.mp hRam (fourTypeColor hI)
  have hSubAdm :
      IsIAdmissible (![5, 5, 5, 5, 5, 5, 6, 6] i) 4 (restrictSub T hTcard A) :=
    isIAdmissible_restrictSub hTcard hA
  fin_cases i
  · exact no_monotype_five_four.1 ⟨restrictSub T hTcard A, hSubAdm, fun _ hu ↦
      hasType_restrictSub_of_fourTypeColor hI hTcard hTmono
        (fun e ↦ (hasType_of_fourTypeColor hI e).1) hu⟩
  · exact no_monotype_five_four.2.1 ⟨restrictSub T hTcard A, hSubAdm, fun _ hu ↦
      hasType_restrictSub_of_fourTypeColor hI hTcard hTmono
        (fun e ↦ (hasType_of_fourTypeColor hI e).2.1) hu⟩
  · exact no_monotype_five_four.2.2.1 ⟨restrictSub T hTcard A, hSubAdm, fun _ hu ↦
      hasType_restrictSub_of_fourTypeColor hI hTcard hTmono
        (fun e ↦ (hasType_of_fourTypeColor hI e).2.2.1) hu⟩
  · exact no_monotype_five_four.2.2.2.1 ⟨restrictSub T hTcard A, hSubAdm, fun _ hu ↦
      hasType_restrictSub_of_fourTypeColor hI hTcard hTmono
        (fun e ↦ (hasType_of_fourTypeColor hI e).2.2.2.1) hu⟩
  · exact no_monotype_five_four.2.2.2.2.1 ⟨restrictSub T hTcard A, hSubAdm, fun _ hu ↦
      hasType_restrictSub_of_fourTypeColor hI hTcard hTmono
        (fun e ↦ (hasType_of_fourTypeColor hI e).2.2.2.2.1) hu⟩
  · exact no_monotype_five_four.2.2.2.2.2 ⟨restrictSub T hTcard A, hSubAdm, fun _ hu ↦
      hasType_restrictSub_of_fourTypeColor hI hTcard hTmono
        (fun e ↦ (hasType_of_fourTypeColor hI e).2.2.2.2.2.1) hu⟩
  · exact no_monotype_six_four.1 ⟨restrictSub T hTcard A, hSubAdm, fun _ hu ↦
      hasType_restrictSub_of_fourTypeColor hI hTcard hTmono
        (fun e ↦ (hasType_of_fourTypeColor hI e).2.2.2.2.2.2.1) hu⟩
  · exact no_monotype_six_four.2 ⟨restrictSub T hTcard A, hSubAdm, fun _ hu ↦
      hasType_restrictSub_of_fourTypeColor hI hTcard hTmono
        (fun e ↦ (hasType_of_fourTypeColor hI e).2.2.2.2.2.2.2) hu⟩

end RamseyBound

/-! ### 5. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Positive and negative sanity check for `HasType`: `![1, 2, 0]`, `![1, 0, 2]`, and `![0, 1, 2]`
all have type `![1, 2]`, whereas `![1, 2, 0]` does not have type `type11`. -/
theorem hasType_separation :
    HasType ![1, 2] ![1, 2, 0] ∧ HasType ![1, 2] ![1, 0, 2] ∧ HasType ![1, 2] ![0, 1, 2] ∧
      ¬ HasType type11 ![1, 2, 0] := by
  have hS120 : vecSupp ![1, 2, 0] = ({0, 1} : Finset (Fin 3)) := by
    ext i; fin_cases i <;> decide
  have hS102 : vecSupp ![1, 0, 2] = ({0, 2} : Finset (Fin 3)) := by
    ext i; fin_cases i <;> decide
  have hS012 : vecSupp ![0, 1, 2] = ({1, 2} : Finset (Fin 3)) := by
    ext i; fin_cases i <;> decide
  refine ⟨?_, ?_, ?_, fun h ↦ ?_⟩
  · exact hasType_of_strictMono hS120 (by decide) (f := ![0, 1])
      (fun x ↦ by fin_cases x <;> decide) (by decide) (fun i ↦ by fin_cases i <;> decide)
  · exact hasType_of_strictMono hS102 (by decide) (f := ![0, 2])
      (fun x ↦ by fin_cases x <;> decide) (by decide) (fun i ↦ by fin_cases i <;> decide)
  · exact hasType_of_strictMono hS012 (by decide) (f := ![1, 2])
      (fun x ↦ by fin_cases x <;> decide) (by decide) (fun i ↦ by fin_cases i <;> decide)
  · have hval : (![1, 2, 0] : Fin 3 → Fin 3) 1 = 1 :=
      hasType_apply_of_strictMono hS120 (by decide) h (f := ![0, 1])
        (fun x ↦ by fin_cases x <;> decide) (by decide) 1 (by decide) (by decide) (by decide)
    exact absurd hval (by decide)

end NonVacuity

end Papers.arxiv_2403_00478
