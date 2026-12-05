module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malors Espinosa, "Zeta functions of certain
   quadratic orders", arXiv:2402.08007, https://arxiv.org/abs/2402.08007, DOI:
   https://doi.org/10.1016/j.jnt.2023.06.002. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08007.IdealRankQuotient
public import Papers.arxiv_2402_08007.ModulesUnits

import TauCeti.NumberTheory.LocalField.Monogenic

/-!
# Valuation Types, Minimal Representatives, and the Ideal Structure Theorem

This module formalizes element valuation types $\varepsilon(x)$, valuation-minimal ideal
representatives, existence and non-zero-divisor properties of representatives, and the ideal
structure theorem $I = x \mathcal{O}_i$ ($0 \le i \le n$) from Section 3 of Malors Espinosa,
*Zeta Functions of Certain Quadratic Orders* (`arXiv:2402.08007v1`).

## Main declarations

- `Papers.«arxiv-2402.08007».nonsplitElemType`,
  `Papers.«arxiv-2402.08007».IsNonsplitRepresentative`, `Papers.«arxiv-2402.08007».splitElemType`,
  `Papers.«arxiv-2402.08007».IsSplitRepresentative`: valuation types and minimal representatives.
- `Papers.«arxiv-2402.08007».exists_isNonsplitRepresentative`,
  `Papers.«arxiv-2402.08007».IsNonsplitRepresentative.mem_nonZeroDivisors`,
  `Papers.«arxiv-2402.08007».exists_isSplitRepresentative`,
  `Papers.«arxiv-2402.08007».IsSplitRepresentative.mem_nonZeroDivisors`: existence
  and non-zero-divisor properties of representatives.
- `Papers.«arxiv-2402.08007».nonsplit_ideal_eq_mul_mainOrder_of_representative`,
  `Papers.«arxiv-2402.08007».nonsplit_isPrincipal_iff_eq_of_representative`,
  `Papers.«arxiv-2402.08007».split_ideal_eq_mul_mainOrder_of_representative`,
  `Papers.«arxiv-2402.08007».split_isPrincipal_iff_eq_of_representative`: structure theorem $I = x
  \mathcal{O}_i$ and
  principality criterion $i = n$.

## Source correspondence

- Section 3 (`typedef`, `representativedef`): `nonsplitElemType`, `IsNonsplitRepresentative`,
  `splitElemType`, `IsSplitRepresentative`.
- Section 3 (`repsexist`): `exists_isNonsplitRepresentative`,
  `IsNonsplitRepresentative.coe_ne_zero`, `IsNonsplitRepresentative.mem_nonZeroDivisors`,
  `exists_isSplitRepresentative`, `IsSplitRepresentative.fst_ne_zero`,
  `IsSplitRepresentative.snd_ne_zero`, `IsSplitRepresentative.mem_nonZeroDivisors`.
- Section 3 (`reprentatives`): `nonsplit_existsUnique_ideal_eq_mul_mainOrder`,
  `nonsplit_ideal_eq_mul_mainOrder_of_representative`,
  `nonsplit_isPrincipal_iff_eq_of_representative`, `split_existsUnique_ideal_eq_mul_mainOrder`,
  `split_ideal_eq_mul_mainOrder_of_representative`, `split_isPrincipal_iff_eq_of_representative`.
-/

@[expose] public section

open ValuativeRel IsLocalRing

namespace Papers.arxiv_2402_08007

section NonsplitType

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- Valuation type `ε(x) = v_L(x) ∈ ℕ∞` of an element `x` of the integer ring `𝒪[L]` of a
nonarchimedean local field `L`. -/
noncomputable def nonsplitElemType (x : 𝒪[L]) : ℕ∞ :=
  IsDiscreteValuationRing.addVal 𝒪[L] x

lemma nonsplitElemType_def (x : 𝒪[L]) :
    nonsplitElemType x = IsDiscreteValuationRing.addVal 𝒪[L] x := rfl

@[simp]
lemma nonsplitElemType_zero : nonsplitElemType (0 : 𝒪[L]) = ⊤ :=
  IsDiscreteValuationRing.addVal_zero

@[simp]
lemma nonsplitElemType_one : nonsplitElemType (1 : 𝒪[L]) = 0 :=
  IsDiscreteValuationRing.addVal_one

lemma nonsplitElemType_mul (x y : 𝒪[L]) :
    nonsplitElemType (x * y) = nonsplitElemType x + nonsplitElemType y :=
  IsDiscreteValuationRing.addVal_mul

@[simp]
lemma nonsplitElemType_eq_top_iff {x : 𝒪[L]} :
    nonsplitElemType x = ⊤ ↔ x = 0 :=
  IsDiscreteValuationRing.addVal_eq_top_iff

lemma nonsplitElemType_ne_top_iff {x : 𝒪[L]} :
    nonsplitElemType x ≠ ⊤ ↔ x ≠ 0 :=
  not_congr nonsplitElemType_eq_top_iff

lemma nonsplitElemType_le_iff_dvd {x y : 𝒪[L]} :
    nonsplitElemType x ≤ nonsplitElemType y ↔ x ∣ y :=
  IsDiscreteValuationRing.addVal_le_iff_dvd

end NonsplitType

section NonsplitRepresentative

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

/-- An element `x` of `mainOrder K 𝒪[L] n` is a representative of an ideal `I` if `x ∈ I` and
`nonsplitElemType (x : 𝒪[L])` is minimal among all elements of `I`. -/
def IsNonsplitRepresentative {n : ℕ} (I : Ideal (mainOrder K 𝒪[L] n))
    (x : mainOrder K 𝒪[L] n) : Prop :=
  x ∈ I ∧ ∀ y ∈ I, nonsplitElemType (x : 𝒪[L]) ≤ nonsplitElemType (y : 𝒪[L])

lemma isNonsplitRepresentative_def {n : ℕ} (I : Ideal (mainOrder K 𝒪[L] n))
    (x : mainOrder K 𝒪[L] n) :
    IsNonsplitRepresentative I x =
      (x ∈ I ∧ ∀ y ∈ I, nonsplitElemType (x : 𝒪[L]) ≤ nonsplitElemType (y : 𝒪[L])) := rfl

@[simp, grind =]
lemma isNonsplitRepresentative_iff {n : ℕ} {I : Ideal (mainOrder K 𝒪[L] n)}
    {x : mainOrder K 𝒪[L] n} :
    IsNonsplitRepresentative I x ↔
      x ∈ I ∧ ∀ y ∈ I, nonsplitElemType (x : 𝒪[L]) ≤ nonsplitElemType (y : 𝒪[L]) := Iff.rfl

end NonsplitRepresentative

section SplitRepresentative

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Coordinatewise valuation type `ε(x₁, x₂) = (v_K(x₁), v_K(x₂)) ∈ ℕ∞ × ℕ∞` of an element of the
split quadratic integer algebra `𝒪[K] × 𝒪[K]`. -/
noncomputable def splitElemType (x : 𝒪[K] × 𝒪[K]) : ℕ∞ × ℕ∞ :=
  (IsDiscreteValuationRing.addVal 𝒪[K] x.1, IsDiscreteValuationRing.addVal 𝒪[K] x.2)

lemma splitElemType_def (x : 𝒪[K] × 𝒪[K]) :
    splitElemType x =
      (IsDiscreteValuationRing.addVal 𝒪[K] x.1, IsDiscreteValuationRing.addVal 𝒪[K] x.2) := rfl

@[simp]
lemma splitElemType_fst (x : 𝒪[K] × 𝒪[K]) :
    (splitElemType x).1 = IsDiscreteValuationRing.addVal 𝒪[K] x.1 := rfl

@[simp]
lemma splitElemType_snd (x : 𝒪[K] × 𝒪[K]) :
    (splitElemType x).2 = IsDiscreteValuationRing.addVal 𝒪[K] x.2 := rfl

@[simp]
lemma splitElemType_zero : splitElemType (0 : 𝒪[K] × 𝒪[K]) = (⊤, ⊤) :=
  Prod.ext IsDiscreteValuationRing.addVal_zero IsDiscreteValuationRing.addVal_zero

@[simp]
lemma splitElemType_one : splitElemType (1 : 𝒪[K] × 𝒪[K]) = (0, 0) :=
  Prod.ext IsDiscreteValuationRing.addVal_one IsDiscreteValuationRing.addVal_one

lemma splitElemType_mul (x y : 𝒪[K] × 𝒪[K]) :
    splitElemType (x * y) = splitElemType x + splitElemType y :=
  Prod.ext IsDiscreteValuationRing.addVal_mul IsDiscreteValuationRing.addVal_mul

lemma splitElemType_le_iff_dvd {x y : 𝒪[K] × 𝒪[K]} :
    splitElemType x ≤ splitElemType y ↔ x ∣ y := by
  rw [Prod.le_def, splitElemType_fst, splitElemType_snd, splitElemType_fst, splitElemType_snd,
    IsDiscreteValuationRing.addVal_le_iff_dvd, IsDiscreteValuationRing.addVal_le_iff_dvd]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨(a, b), Prod.ext ha hb⟩
  · rintro ⟨⟨a, b⟩, hab⟩
    exact ⟨⟨a, congrArg Prod.fst hab⟩, ⟨b, congrArg Prod.snd hab⟩⟩

/-- An element `x` of `mainOrder K (𝒪[K] × 𝒪[K]) n` is a representative of an ideal `I` if `x ∈ I`
and `splitElemType (x : 𝒪[K] × 𝒪[K])` is componentwise minimal among all elements of `I`. -/
def IsSplitRepresentative {n : ℕ} (I : Ideal (mainOrder K (𝒪[K] × 𝒪[K]) n))
    (x : mainOrder K (𝒪[K] × 𝒪[K]) n) : Prop :=
  x ∈ I ∧ ∀ y ∈ I, splitElemType (x : 𝒪[K] × 𝒪[K]) ≤ splitElemType (y : 𝒪[K] × 𝒪[K])

lemma isSplitRepresentative_def {n : ℕ} (I : Ideal (mainOrder K (𝒪[K] × 𝒪[K]) n))
    (x : mainOrder K (𝒪[K] × 𝒪[K]) n) :
    IsSplitRepresentative I x =
      (x ∈ I ∧ ∀ y ∈ I, splitElemType (x : 𝒪[K] × 𝒪[K]) ≤ splitElemType (y : 𝒪[K] × 𝒪[K])) := rfl

@[simp, grind =]
lemma isSplitRepresentative_iff {n : ℕ} {I : Ideal (mainOrder K (𝒪[K] × 𝒪[K]) n)}
    {x : mainOrder K (𝒪[K] × 𝒪[K]) n} :
    IsSplitRepresentative I x ↔
      x ∈ I ∧ ∀ y ∈ I, splitElemType (x : 𝒪[K] × 𝒪[K]) ≤ splitElemType (y : 𝒪[K] × 𝒪[K]) := Iff.rfl

end SplitRepresentative

/-! ### Part 2: Existence, divisibility, and non-zero-divisor property of representatives -/

section RepresentativeExistence

lemma exists_ne_zero_algebraMap_mem_of_finiteIndex
    {K O₀ : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [CommRing O₀] [Algebra 𝒪[K] O₀] {n : ℕ} {I : Ideal (mainOrder K O₀ n)}
    (hI : I ∈ Ideal.finiteIndexIdeals (mainOrder K O₀ n)) :
    ∃ c : 𝒪[K], c ≠ 0 ∧ algebraMap 𝒪[K] (mainOrder K O₀ n) c ∈ I := by
  rw [Ideal.mem_finiteIndexIdeals_iff] at hI
  let f : 𝒪[K] → mainOrder K O₀ n ⧸ I :=
    fun r ↦ Ideal.Quotient.mk I (algebraMap 𝒪[K] (mainOrder K O₀ n) r)
  obtain ⟨r₁, r₂, hne, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
  refine ⟨r₁ - r₂, sub_ne_zero.mpr hne, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, sub_eq_zero]
  exact hfeq

private lemma addVal_neg_eq {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (b : R) :
    IsDiscreteValuationRing.addVal R (-b) = IsDiscreteValuationRing.addVal R b := by
  have hneg1 : IsDiscreteValuationRing.addVal R (-1 : R) = 0 := by
    have hsq : IsDiscreteValuationRing.addVal R ((-1 : R) * (-1 : R)) =
        IsDiscreteValuationRing.addVal R (1 : R) := by ring_nf
    rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_one] at hsq
    exact (add_eq_zero.mp hsq).1
  calc
    IsDiscreteValuationRing.addVal R (-b) =
        IsDiscreteValuationRing.addVal R ((-1 : R) * b) := by rw [neg_one_mul]
    _ = IsDiscreteValuationRing.addVal R (-1 : R) + IsDiscreteValuationRing.addVal R b :=
        IsDiscreteValuationRing.addVal_mul
    _ = IsDiscreteValuationRing.addVal R b := by rw [hneg1, zero_add]

private lemma addVal_add_eq_of_lt {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {a b : R}
    (h : IsDiscreteValuationRing.addVal R a < IsDiscreteValuationRing.addVal R b) :
    IsDiscreteValuationRing.addVal R (a + b) = IsDiscreteValuationRing.addVal R a := by
  have hle : IsDiscreteValuationRing.addVal R a ≤ IsDiscreteValuationRing.addVal R (a + b) := by
    calc
      IsDiscreteValuationRing.addVal R a =
          min (IsDiscreteValuationRing.addVal R a) (IsDiscreteValuationRing.addVal R b) :=
        (min_eq_left h.le).symm
      _ ≤ IsDiscreteValuationRing.addVal R (a + b) := IsDiscreteValuationRing.addVal_add
  apply le_antisymm _ hle
  by_contra hnot
  have hlt : IsDiscreteValuationRing.addVal R a < IsDiscreteValuationRing.addVal R (a + b) :=
    not_le.mp hnot
  have hmin : IsDiscreteValuationRing.addVal R a <
      min (IsDiscreteValuationRing.addVal R (a + b)) (IsDiscreteValuationRing.addVal R (-b)) := by
    rw [addVal_neg_eq]
    exact lt_min hlt h
  have htri : min (IsDiscreteValuationRing.addVal R (a + b))
      (IsDiscreteValuationRing.addVal R (-b)) ≤ IsDiscreteValuationRing.addVal R a := by
    calc
      min (IsDiscreteValuationRing.addVal R (a + b)) (IsDiscreteValuationRing.addVal R (-b)) ≤
          IsDiscreteValuationRing.addVal R ((a + b) + (-b)) := IsDiscreteValuationRing.addVal_add
      _ = IsDiscreteValuationRing.addVal R a := by rw [add_neg_cancel_right]
  exact lt_irrefl _ (hmin.trans_le htri)

section NonsplitExistence

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

/-- Every ideal `I` of `mainOrder K 𝒪[L] n` admits a valuation-minimal representative. -/
theorem exists_isNonsplitRepresentative {n : ℕ} (I : Ideal (mainOrder K 𝒪[L] n)) :
    ∃ x, IsNonsplitRepresentative I x := by
  let S : Set ℕ∞ := (fun y : I ↦ nonsplitElemType (y.1 : 𝒪[L])) '' Set.univ
  have hne : S.Nonempty := ⟨nonsplitElemType (0 : 𝒪[L]), ⟨⟨0, I.zero_mem⟩, Set.mem_univ _, rfl⟩⟩
  have hm := wellFounded_lt.has_min S hne
  rcases hm with ⟨v, ⟨⟨x, hxI⟩, _, rfl⟩, hmin⟩
  refine ⟨x, hxI, fun y hyI ↦ ?_⟩
  exact not_lt.mp (hmin (nonsplitElemType (y : 𝒪[L])) ⟨⟨y, hyI⟩, Set.mem_univ _, rfl⟩)

/-- Every nonsplit representative `x` of `I` divides every element of `I` in `𝒪[L]`. -/
theorem IsNonsplitRepresentative.dvd {n : ℕ} {I : Ideal (mainOrder K 𝒪[L] n)}
    {x : mainOrder K 𝒪[L] n} (hx : IsNonsplitRepresentative I x)
    (y : mainOrder K 𝒪[L] n) (hy : y ∈ I) :
    (x : 𝒪[L]) ∣ (y : 𝒪[L]) :=
  nonsplitElemType_le_iff_dvd.mp (hx.2 y hy)

/-- Every nonsplit representative of a finite-index ideal of `mainOrder K 𝒪[L] n` is nonzero in
`𝒪[L]`. -/
theorem IsNonsplitRepresentative.coe_ne_zero {n : ℕ} {I : Ideal (mainOrder K 𝒪[L] n)}
    {x : mainOrder K 𝒪[L] n} (hx : IsNonsplitRepresentative I x)
    (hI : I ∈ Ideal.finiteIndexIdeals (mainOrder K 𝒪[L] n)) :
    (x : 𝒪[L]) ≠ 0 := by
  obtain ⟨c, hc_ne, hc_mem⟩ := exists_ne_zero_algebraMap_mem_of_finiteIndex hI
  have hcL : (algebraMap 𝒪[K] (mainOrder K 𝒪[L] n) c : 𝒪[L]) ≠ 0 := by
    change algebraMap 𝒪[K] 𝒪[L] c ≠ 0
    intro h0
    exact hc_ne (FaithfulSMul.algebraMap_injective 𝒪[K] 𝒪[L] (by simpa using h0))
  have hle := hx.2 _ hc_mem
  rw [← nonsplitElemType_ne_top_iff] at hcL ⊢
  intro hx_top
  rw [hx_top, top_le_iff] at hle
  exact hcL hle

/-- Every nonsplit representative of a finite-index ideal of `mainOrder K 𝒪[L] n` is a
non-zero-divisor in `𝒪[L]`. -/
theorem IsNonsplitRepresentative.mem_nonZeroDivisors {n : ℕ} {I : Ideal (mainOrder K 𝒪[L] n)}
    {x : mainOrder K 𝒪[L] n} (hx : IsNonsplitRepresentative I x)
    (hI : I ∈ Ideal.finiteIndexIdeals (mainOrder K 𝒪[L] n)) :
    (x : 𝒪[L]) ∈ nonZeroDivisors 𝒪[L] :=
  mem_nonZeroDivisors_of_ne_zero (hx.coe_ne_zero hI)

end NonsplitExistence

section SplitExistence

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField
K]

/-- Every ideal `I` of `mainOrder K (𝒪[K] × 𝒪[K]) n` admits a componentwise valuation-minimal
representative. -/
theorem exists_isSplitRepresentative {n : ℕ} (I : Ideal (mainOrder K (𝒪[K] × 𝒪[K]) n)) :
    ∃ x, IsSplitRepresentative I x := by
  let S₁ : Set ℕ∞ := (fun y : I ↦ (splitElemType (y.1 : 𝒪[K] × 𝒪[K])).1) '' Set.univ
  let S₂ : Set ℕ∞ := (fun y : I ↦ (splitElemType (y.1 : 𝒪[K] × 𝒪[K])).2) '' Set.univ
  have hne₁ : S₁.Nonempty := ⟨_, ⟨⟨0, I.zero_mem⟩, Set.mem_univ _, rfl⟩⟩
  have hne₂ : S₂.Nonempty := ⟨_, ⟨⟨0, I.zero_mem⟩, Set.mem_univ _, rfl⟩⟩
  obtain ⟨_, ⟨⟨x₁, hx₁I⟩, _, rfl⟩, hmin₁⟩ := wellFounded_lt.has_min S₁ hne₁
  obtain ⟨_, ⟨⟨x₂, hx₂I⟩, _, rfl⟩, hmin₂⟩ := wellFounded_lt.has_min S₂ hne₂
  have hle₁ : ∀ y ∈ I, (splitElemType (x₁ : 𝒪[K] × 𝒪[K])).1 ≤
      (splitElemType (y : 𝒪[K] × 𝒪[K])).1 :=
    fun y hy ↦ not_lt.mp (hmin₁ _ ⟨⟨y, hy⟩, Set.mem_univ _, rfl⟩)
  have hle₂ : ∀ y ∈ I, (splitElemType (x₂ : 𝒪[K] × 𝒪[K])).2 ≤
      (splitElemType (y : 𝒪[K] × 𝒪[K])).2 :=
    fun y hy ↦ not_lt.mp (hmin₂ _ ⟨⟨y, hy⟩, Set.mem_univ _, rfl⟩)
  by_cases h₁₂ : (splitElemType (x₁ : 𝒪[K] × 𝒪[K])).2 ≤ (splitElemType (x₂ : 𝒪[K] × 𝒪[K])).2
  · exact ⟨x₁, hx₁I, fun y hy ↦ ⟨hle₁ y hy, h₁₂.trans (hle₂ y hy)⟩⟩
  by_cases h₂₁ : (splitElemType (x₂ : 𝒪[K] × 𝒪[K])).1 ≤ (splitElemType (x₁ : 𝒪[K] × 𝒪[K])).1
  · exact ⟨x₂, hx₂I, fun y hy ↦ ⟨h₂₁.trans (hle₁ y hy), hle₂ y hy⟩⟩
  · refine ⟨x₁ + x₂, I.add_mem hx₁I hx₂I, fun y hy ↦ ?_⟩
    have hlt₁ : IsDiscreteValuationRing.addVal 𝒪[K] (x₁ : 𝒪[K] × 𝒪[K]).1 <
        IsDiscreteValuationRing.addVal 𝒪[K] (x₂ : 𝒪[K] × 𝒪[K]).1 := not_le.mp h₂₁
    have hlt₂ : IsDiscreteValuationRing.addVal 𝒪[K] (x₂ : 𝒪[K] × 𝒪[K]).2 <
        IsDiscreteValuationRing.addVal 𝒪[K] (x₁ : 𝒪[K] × 𝒪[K]).2 := not_le.mp h₁₂
    constructor
    · change IsDiscreteValuationRing.addVal 𝒪[K]
          ((x₁ : 𝒪[K] × 𝒪[K]).1 + (x₂ : 𝒪[K] × 𝒪[K]).1) ≤ _
      rw [addVal_add_eq_of_lt hlt₁]
      exact hle₁ y hy
    · change IsDiscreteValuationRing.addVal 𝒪[K]
          ((x₁ : 𝒪[K] × 𝒪[K]).2 + (x₂ : 𝒪[K] × 𝒪[K]).2) ≤ _
      rw [add_comm, addVal_add_eq_of_lt hlt₂]
      exact hle₂ y hy

/-- Every split representative `x` of `I` divides every element of `I` in `𝒪[K] × 𝒪[K]`. -/
theorem IsSplitRepresentative.dvd {n : ℕ} {I : Ideal (mainOrder K (𝒪[K] × 𝒪[K]) n)}
    {x : mainOrder K (𝒪[K] × 𝒪[K]) n} (hx : IsSplitRepresentative I x)
    (y : mainOrder K (𝒪[K] × 𝒪[K]) n) (hy : y ∈ I) :
    (x : 𝒪[K] × 𝒪[K]) ∣ (y : 𝒪[K] × 𝒪[K]) :=
  splitElemType_le_iff_dvd.mp (hx.2 y hy)

/-- The first coordinate of any split representative of a finite-index ideal of
`mainOrder K (𝒪[K] × 𝒪[K]) n` is nonzero. -/
theorem IsSplitRepresentative.fst_ne_zero {n : ℕ} {I : Ideal (mainOrder K (𝒪[K] × 𝒪[K]) n)}
    {x : mainOrder K (𝒪[K] × 𝒪[K]) n} (hx : IsSplitRepresentative I x)
    (hI : I ∈ Ideal.finiteIndexIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n)) :
    (x : 𝒪[K] × 𝒪[K]).1 ≠ 0 := by
  obtain ⟨c, hc_ne, hc_mem⟩ := exists_ne_zero_algebraMap_mem_of_finiteIndex hI
  have hle := (hx.2 _ hc_mem).1
  change IsDiscreteValuationRing.addVal 𝒪[K] (x : 𝒪[K] × 𝒪[K]).1 ≤
    IsDiscreteValuationRing.addVal 𝒪[K] c at hle
  intro h0
  rw [h0, IsDiscreteValuationRing.addVal_zero, top_le_iff,
    IsDiscreteValuationRing.addVal_eq_top_iff] at hle
  exact hc_ne hle

/-- The second coordinate of any split representative of a finite-index ideal of
`mainOrder K (𝒪[K] × 𝒪[K]) n` is nonzero. -/
theorem IsSplitRepresentative.snd_ne_zero {n : ℕ} {I : Ideal (mainOrder K (𝒪[K] × 𝒪[K]) n)}
    {x : mainOrder K (𝒪[K] × 𝒪[K]) n} (hx : IsSplitRepresentative I x)
    (hI : I ∈ Ideal.finiteIndexIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n)) :
    (x : 𝒪[K] × 𝒪[K]).2 ≠ 0 := by
  obtain ⟨c, hc_ne, hc_mem⟩ := exists_ne_zero_algebraMap_mem_of_finiteIndex hI
  have hle := (hx.2 _ hc_mem).2
  change IsDiscreteValuationRing.addVal 𝒪[K] (x : 𝒪[K] × 𝒪[K]).2 ≤
    IsDiscreteValuationRing.addVal 𝒪[K] c at hle
  intro h0
  rw [h0, IsDiscreteValuationRing.addVal_zero, top_le_iff,
    IsDiscreteValuationRing.addVal_eq_top_iff] at hle
  exact hc_ne hle

/-- Every split representative of a finite-index ideal of `mainOrder K (𝒪[K] × 𝒪[K]) n` is a
non-zero-divisor in `𝒪[K] × 𝒪[K]`. -/
theorem IsSplitRepresentative.mem_nonZeroDivisors {n : ℕ}
    {I : Ideal (mainOrder K (𝒪[K] × 𝒪[K]) n)} {x : mainOrder K (𝒪[K] × 𝒪[K]) n}
    (hx : IsSplitRepresentative I x)
    (hI : I ∈ Ideal.finiteIndexIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n)) :
    (x : 𝒪[K] × 𝒪[K]) ∈ nonZeroDivisors (𝒪[K] × 𝒪[K]) := by
  rw [mem_nonZeroDivisors_iff]
  have hright : ∀ z : 𝒪[K] × 𝒪[K], z * (x : 𝒪[K] × 𝒪[K]) = 0 → z = 0 := by
    rintro ⟨a, b⟩ hab
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_zero, Prod.snd_zero, mul_eq_zero] at h1 h2
    exact Prod.ext (h1.resolve_right (hx.fst_ne_zero hI)) (h2.resolve_right (hx.snd_ne_zero hI))
  exact ⟨fun z hz ↦ hright z (mul_comm (x : 𝒪[K] × 𝒪[K]) z ▸ hz), hright⟩

end SplitExistence

end RepresentativeExistence

/-! ### Part 3: Ideal structure `I = x 𝒪_i` via representatives -/

section IdealStructureEngine

private lemma nonsplit_exists_powerBasis {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    (hdeg : Module.finrank K L = 2) :
    ∃ pb : PowerBasis 𝒪[K] 𝒪[L], pb.dim = 2 := by
  obtain ⟨pb, _, hdim⟩ :=
    TauCeti.exists_integerRing_powerBasis_intermediateField_adjoin_eq_top_and_dim_eq_finrank K L
  exact ⟨pb, hdim.trans hdeg⟩

section GeneralEngine

variable {K O₀ : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CommRing O₀] [Algebra 𝒪[K] O₀]

/-- Pointwise membership criterion for an ideal `I` of `mainOrder K O₀ n` satisfying the ambient
set identity `I = x 𝒪_i` in `O₀`. -/
theorem mem_ideal_iff_exists_mem_mainOrder_of_image_eq {n i : ℕ}
    {I : Ideal (mainOrder K O₀ n)} {x : mainOrder K O₀ n}
    (hEq : Subtype.val '' (I : Set (mainOrder K O₀ n)) =
      ((x : O₀) * ·) '' (mainOrder K O₀ i : Set O₀))
    (z : mainOrder K O₀ n) :
    z ∈ I ↔ ∃ w ∈ mainOrder K O₀ i, (z : O₀) = (x : O₀) * w := by
  have hmem := Set.ext_iff.mp hEq (z : O₀)
  simp only [Set.mem_image, SetLike.mem_coe, Subtype.coe_inj, exists_eq_right] at hmem
  rw [hmem]
  exact ⟨fun ⟨w, hw, hwz⟩ ↦ ⟨w, hw, hwz.symm⟩, fun ⟨w, hw, hwz⟩ ↦ ⟨w, hw, hwz.symm⟩⟩

private def quotientSubmoduleOfRep {n : ℕ} (I : Ideal (mainOrder K O₀ n))
    (x : mainOrder K O₀ n) : Submodule (mainOrder K O₀ n) O₀ where
  carrier := {w : O₀ | ∃ y ∈ I, (y : O₀) = (x : O₀) * w}
  zero_mem' := ⟨0, I.zero_mem, (mul_zero _).symm⟩
  add_mem' := by
    rintro w₁ w₂ ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩
    exact ⟨y₁ + y₂, I.add_mem hy₁ hy₂, by rw [Subalgebra.coe_add, h₁, h₂, mul_add]⟩
  smul_mem' := by
    rintro r w ⟨y, hy, hw⟩
    refine ⟨r * y, I.mul_mem_left r hy, ?_⟩
    change ((r * y : mainOrder K O₀ n) : O₀) = (x : O₀) * ((r : O₀) * w)
    rw [Subalgebra.coe_mul, hw, mul_left_comm]

private lemma image_eq_iff_quotientSubmodule_eq {n i : ℕ} {I : Ideal (mainOrder K O₀ n)}
    {x : mainOrder K O₀ n} (hx_nzd : (x : O₀) ∈ nonZeroDivisors O₀)
    (hx_dvd : ∀ y ∈ I, (x : O₀) ∣ (y : O₀)) :
    Subtype.val '' (I : Set (mainOrder K O₀ n)) =
        ((x : O₀) * ·) '' (mainOrder K O₀ i : Set O₀) ↔
      (quotientSubmoduleOfRep I x : Set O₀) = (mainOrder K O₀ i : Set O₀) := by
  constructor
  · intro hEq
    ext w
    simp only [SetLike.mem_coe, quotientSubmoduleOfRep, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, hyw⟩
      have hmem : (y : O₀) ∈ Subtype.val '' (I : Set (mainOrder K O₀ n)) := ⟨y, hy, rfl⟩
      rw [hEq] at hmem
      rcases hmem with ⟨w', hw', hw'eq⟩
      dsimp only at hw'eq
      have hmul : (w - w') * (x : O₀) = 0 := by
        calc
          (w - w') * (x : O₀) = (x : O₀) * w - (x : O₀) * w' := by ring
          _ = (y : O₀) - (y : O₀) := by rw [← hyw, hw'eq]
          _ = 0 := sub_self _
      have hsub := (mem_nonZeroDivisors_iff.mp hx_nzd).2 (w - w') hmul
      rwa [sub_eq_zero.mp hsub]
    · intro hw
      have hmem : (x : O₀) * w ∈ ((x : O₀) * ·) '' (mainOrder K O₀ i : Set O₀) := ⟨w, hw, rfl⟩
      rw [← hEq] at hmem
      rcases hmem with ⟨y, hy, hyw⟩
      exact ⟨y, hy, hyw⟩
  · intro hM
    ext z
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨w, hw⟩ := hx_dvd y hy
      have hwM : w ∈ (quotientSubmoduleOfRep I x : Set O₀) := ⟨y, hy, hw⟩
      rw [hM] at hwM
      exact ⟨w, hwM, hw.symm⟩
    · rintro ⟨w, hw, rfl⟩
      have hwM : w ∈ (quotientSubmoduleOfRep I x : Set O₀) := by rwa [hM]
      rcases hwM with ⟨y, hy, hyw⟩
      exact ⟨y, hy, hyw⟩

lemma existsUnique_ideal_eq_mul_mainOrder_of_dvd (pb : PowerBasis 𝒪[K] O₀)
    (hdim : pb.dim = 2) {n : ℕ} {I : Ideal (mainOrder K O₀ n)} {x : mainOrder K O₀ n}
    (hxI : x ∈ I) (hx_nzd : (x : O₀) ∈ nonZeroDivisors O₀)
    (hx_dvd : ∀ y ∈ I, (x : O₀) ∣ (y : O₀)) :
    ∃! i : ℕ, i ≤ n ∧
      Subtype.val '' (I : Set (mainOrder K O₀ n)) =
        ((x : O₀) * ·) '' (mainOrder K O₀ i : Set O₀) := by
  have h1 : (1 : O₀) ∈ quotientSubmoduleOfRep I x := ⟨x, hxI, (mul_one _).symm⟩
  obtain ⟨i, ⟨hi_le, hi_eq⟩, huniq⟩ :=
    intermediate_submodule_eq_mainOrder pb hdim n (quotientSubmoduleOfRep I x) h1
  refine ⟨i, ⟨hi_le, (image_eq_iff_quotientSubmodule_eq hx_nzd hx_dvd).mpr hi_eq⟩, ?_⟩
  rintro j ⟨hj_le, hj_eq⟩
  exact huniq j ⟨hj_le, (image_eq_iff_quotientSubmodule_eq hx_nzd hx_dvd).mp hj_eq⟩

private lemma ideal_eq_mul_mainOrder_index_eq_of_le {n i₁ i₂ : ℕ} (hle : i₁ ≤ i₂)
    {I : Ideal (mainOrder K O₀ n)} {x₁ x₂ : mainOrder K O₀ n}
    (hx₁I : x₁ ∈ I) (hx₂I : x₂ ∈ I) (hx₁_nzd : (x₁ : O₀) ∈ nonZeroDivisors O₀)
    (h₁ : Subtype.val '' (I : Set (mainOrder K O₀ n)) =
      ((x₁ : O₀) * ·) '' (mainOrder K O₀ i₁ : Set O₀))
    (h₂ : Subtype.val '' (I : Set (mainOrder K O₀ n)) =
      ((x₂ : O₀) * ·) '' (mainOrder K O₀ i₂ : Set O₀)) :
    Subtype.val '' (I : Set (mainOrder K O₀ n)) =
      ((x₂ : O₀) * ·) '' (mainOrder K O₀ i₁ : Set O₀) := by
  have hx₁_mem : (x₁ : O₀) ∈ ((x₂ : O₀) * ·) '' (mainOrder K O₀ i₂ : Set O₀) := by
    rw [← h₂]; exact ⟨x₁, hx₁I, rfl⟩
  have hx₂_mem : (x₂ : O₀) ∈ ((x₁ : O₀) * ·) '' (mainOrder K O₀ i₁ : Set O₀) := by
    rw [← h₁]; exact ⟨x₂, hx₂I, rfl⟩
  rcases hx₁_mem with ⟨o₂, ho₂, ho₂_eq⟩
  rcases hx₂_mem with ⟨o₁, ho₁, ho₁_eq⟩
  dsimp only at ho₁_eq ho₂_eq
  have ho₂_in_i₁ : o₂ ∈ mainOrder K O₀ i₁ := mainOrder_antitone K O₀ hle ho₂
  have hprod_zero : (o₁ * o₂ - 1) * (x₁ : O₀) = 0 := by
    calc
      (o₁ * o₂ - 1) * (x₁ : O₀) = ((x₁ : O₀) * o₁) * o₂ - (x₁ : O₀) := by ring
      _ = (x₂ : O₀) * o₂ - (x₁ : O₀) := by rw [ho₁_eq]
      _ = (x₁ : O₀) - (x₁ : O₀) := by rw [ho₂_eq]
      _ = 0 := sub_self _
  have hmul1 : o₁ * o₂ = 1 :=
    sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hx₁_nzd).2 (o₁ * o₂ - 1) hprod_zero)
  rw [h₁]
  ext z
  simp only [Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨o₂ * w, (mainOrder K O₀ i₁).mul_mem ho₂_in_i₁ hw, ?_⟩
    rw [← mul_assoc, ho₂_eq]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨o₁ * w, (mainOrder K O₀ i₁).mul_mem ho₁ hw, ?_⟩
    calc
      (x₁ : O₀) * (o₁ * w) = ((x₂ : O₀) * o₂) * (o₁ * w) := by rw [ho₂_eq]
      _ = (x₂ : O₀) * ((o₁ * o₂) * w) := by ring
      _ = (x₂ : O₀) * w := by rw [hmul1, one_mul]

private lemma ideal_eq_mul_mainOrder_index_eq_of_dvd (pb : PowerBasis 𝒪[K] O₀)
    (hdim : pb.dim = 2) {n i₁ i₂ : ℕ} (hi₁ : i₁ ≤ n) (hi₂ : i₂ ≤ n)
    {I : Ideal (mainOrder K O₀ n)} {x₁ x₂ : mainOrder K O₀ n}
    (hx₁I : x₁ ∈ I) (hx₁_nzd : (x₁ : O₀) ∈ nonZeroDivisors O₀)
    (hx₁_dvd : ∀ y ∈ I, (x₁ : O₀) ∣ (y : O₀))
    (hx₂I : x₂ ∈ I) (hx₂_nzd : (x₂ : O₀) ∈ nonZeroDivisors O₀)
    (hx₂_dvd : ∀ y ∈ I, (x₂ : O₀) ∣ (y : O₀))
    (h₁ : Subtype.val '' (I : Set (mainOrder K O₀ n)) =
      ((x₁ : O₀) * ·) '' (mainOrder K O₀ i₁ : Set O₀))
    (h₂ : Subtype.val '' (I : Set (mainOrder K O₀ n)) =
      ((x₂ : O₀) * ·) '' (mainOrder K O₀ i₂ : Set O₀)) :
    i₁ = i₂ := by
  rcases le_total i₁ i₂ with hle | hle
  · have h₂' := ideal_eq_mul_mainOrder_index_eq_of_le hle hx₁I hx₂I hx₁_nzd h₁ h₂
    exact (existsUnique_ideal_eq_mul_mainOrder_of_dvd pb hdim hx₂I hx₂_nzd hx₂_dvd).unique
      ⟨hi₁, h₂'⟩ ⟨hi₂, h₂⟩
  · have h₁' := ideal_eq_mul_mainOrder_index_eq_of_le hle hx₂I hx₁I hx₂_nzd h₂ h₁
    exact ((existsUnique_ideal_eq_mul_mainOrder_of_dvd pb hdim hx₁I hx₁_nzd hx₁_dvd).unique
      ⟨hi₂, h₁'⟩ ⟨hi₁, h₁⟩).symm

lemma isPrincipal_iff_eq_of_ideal_eq_mul_mainOrder (pb : PowerBasis 𝒪[K] O₀)
    (hdim : pb.dim = 2) {n i : ℕ} (hi : i ≤ n) {I : Ideal (mainOrder K O₀ n)}
    {x : mainOrder K O₀ n} (hxI : x ∈ I) (hx_nzd : (x : O₀) ∈ nonZeroDivisors O₀)
    (hx_dvd : ∀ y ∈ I, (x : O₀) ∣ (y : O₀))
    (hEq : Subtype.val '' (I : Set (mainOrder K O₀ n)) =
      ((x : O₀) * ·) '' (mainOrder K O₀ i : Set O₀)) :
    I.IsPrincipal ↔ i = n := by
  constructor
  · rintro ⟨⟨g, hg⟩⟩
    rw [Ideal.submodule_span_eq] at hg
    have hgI : g ∈ I := hg ▸ Ideal.mem_span_singleton_self g
    have hg_mem : (g : O₀) ∈ ((x : O₀) * ·) '' (mainOrder K O₀ i : Set O₀) := by
      rw [← hEq]; exact ⟨g, hgI, rfl⟩
    rcases hg_mem with ⟨u, _, hu_eq⟩
    dsimp only at hu_eq
    have hx_span : x ∈ Ideal.span {g} := hg ▸ hxI
    rw [Ideal.mem_span_singleton] at hx_span
    rcases hx_span with ⟨r, hr⟩
    have hprod_zero : (u * (r : O₀) - 1) * (x : O₀) = 0 := by
      calc
        (u * (r : O₀) - 1) * (x : O₀) = ((x : O₀) * u) * (r : O₀) - (x : O₀) := by ring
        _ = (g : O₀) * (r : O₀) - (x : O₀) := by rw [hu_eq]
        _ = (x : O₀) - (x : O₀) := by rw [← Subalgebra.coe_mul, ← hr]
        _ = 0 := sub_self _
    have hmul1 : (r : O₀) * u = 1 := by
      rw [mul_comm]
      exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hx_nzd).2 _ hprod_zero)
    have hr_unit : IsUnit r :=
      (isUnit_mainOrder_iff_isUnit_ambient pb hdim n r).mpr (IsUnit.of_mul_eq_one u hmul1)
    obtain ⟨ur, hur⟩ := hr_unit
    have hg_eq : g = x * ↑(ur⁻¹) := by
      calc
        g = g * 1 := (mul_one g).symm
        _ = g * (ur * ↑(ur⁻¹)) := by rw [Units.mul_inv]
        _ = (g * r) * ↑(ur⁻¹) := by rw [hur, mul_assoc]
        _ = x * ↑(ur⁻¹) := by rw [← hr]
    have hI_span_x : I = Ideal.span {x} := by
      rw [hg]
      apply le_antisymm
      · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton]
        exact ⟨↑(ur⁻¹), hg_eq⟩
      · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton]
        exact ⟨r, hr⟩
    have hEq_n : Subtype.val '' (I : Set (mainOrder K O₀ n)) =
        ((x : O₀) * ·) '' (mainOrder K O₀ n : Set O₀) := by
      ext z
      simp only [Set.mem_image, SetLike.mem_coe, hI_span_x, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨y, ⟨w, rfl⟩, rfl⟩
        exact ⟨w.1, w.2, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨x * ⟨w, hw⟩, ⟨⟨w, hw⟩, rfl⟩, rfl⟩
    exact (existsUnique_ideal_eq_mul_mainOrder_of_dvd pb hdim hxI hx_nzd hx_dvd).unique
      ⟨hi, hEq⟩ ⟨le_rfl, hEq_n⟩
  · rintro rfl
    refine ⟨⟨x, ?_⟩⟩
    rw [Ideal.submodule_span_eq]
    ext z
    rw [Ideal.mem_span_singleton, mem_ideal_iff_exists_mem_mainOrder_of_image_eq hEq]
    constructor
    · rintro ⟨w, hw, hzw⟩
      exact ⟨⟨w, hw⟩, Subtype.ext hzw⟩
    · rintro ⟨w, rfl⟩
      exact ⟨w.1, w.2, rfl⟩

end GeneralEngine

section NonsplitStructure

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

/-- For a quadratic extension `L / K` and any representative `x` of a finite-index ideal `I` of
`mainOrder K 𝒪[L] n`, there is a unique `i ≤ n` such that `I = x 𝒪_i` in `𝒪[L]`. -/
theorem nonsplit_existsUnique_ideal_eq_mul_mainOrder (hdeg : Module.finrank K L = 2) {n : ℕ}
    {I : Ideal (mainOrder K 𝒪[L] n)} (hI : I ∈ Ideal.finiteIndexIdeals (mainOrder K 𝒪[L] n))
    {x : mainOrder K 𝒪[L] n} (hx : IsNonsplitRepresentative I x) :
    ∃! i : ℕ, i ≤ n ∧
      Subtype.val '' (I : Set (mainOrder K 𝒪[L] n)) =
        ((x : 𝒪[L]) * ·) '' (mainOrder K 𝒪[L] i : Set 𝒪[L]) := by
  obtain ⟨pb, hdim⟩ := nonsplitExistsPowerBasis K L hdeg
  exact existsUnique_ideal_eq_mul_mainOrder_of_dvd pb hdim hx.1 (hx.mem_nonZeroDivisors hI)
    hx.dvd

/-- For a quadratic extension `L / K` and any finite-index ideal `I` of `mainOrder K 𝒪[L] n`,
there is a unique `i ≤ n` such that `I = x 𝒪_i` in `𝒪[L]` simultaneously for every nonsplit
representative `x` of `I`. -/
theorem nonsplit_ideal_eq_mul_mainOrder_of_representative (hdeg : Module.finrank K L = 2) {n : ℕ}
    {I : Ideal (mainOrder K 𝒪[L] n)} (hI : I ∈ Ideal.finiteIndexIdeals (mainOrder K 𝒪[L] n)) :
    ∃! i : ℕ, i ≤ n ∧ ∀ x, IsNonsplitRepresentative I x →
      Subtype.val '' (I : Set (mainOrder K 𝒪[L] n)) =
        ((x : 𝒪[L]) * ·) '' (mainOrder K 𝒪[L] i : Set 𝒪[L]) := by
  obtain ⟨pb, hdim⟩ := nonsplitExistsPowerBasis K L hdeg
  obtain ⟨x₀, hx₀⟩ := exists_isNonsplitRepresentative I
  obtain ⟨i, ⟨hi_le, hi_eq⟩, huniq⟩ :=
    nonsplit_existsUnique_ideal_eq_mul_mainOrder hdeg hI hx₀
  refine ⟨i, ⟨hi_le, fun x hx ↦ ?_⟩, fun j ⟨hj_le, hj_all⟩ ↦ huniq j ⟨hj_le, hj_all x₀ hx₀⟩⟩
  obtain ⟨j, ⟨hj_le, hj_eq⟩, _⟩ := nonsplit_existsUnique_ideal_eq_mul_mainOrder hdeg hI hx
  have hji : j = i :=
    ideal_eq_mul_mainOrder_index_eq_of_dvd pb hdim hj_le hi_le
      hx.1 (hx.mem_nonZeroDivisors hI) hx.dvd
      hx₀.1 (hx₀.mem_nonZeroDivisors hI) hx₀.dvd hj_eq hi_eq
  rwa [hji] at hj_eq

/-- A finite-index ideal `I = x 𝒪_i` of `mainOrder K 𝒪[L] n` (with `x` a nonsplit representative
and `i ≤ n`) is principal if and only if `i = n`. -/
theorem nonsplit_isPrincipal_iff_eq_of_representative (hdeg : Module.finrank K L = 2) {n i : ℕ}
    (hi : i ≤ n) {I : Ideal (mainOrder K 𝒪[L] n)}
    (hI : I ∈ Ideal.finiteIndexIdeals (mainOrder K 𝒪[L] n))
    {x : mainOrder K 𝒪[L] n} (hx : IsNonsplitRepresentative I x)
    (hEq : Subtype.val '' (I : Set (mainOrder K 𝒪[L] n)) =
      ((x : 𝒪[L]) * ·) '' (mainOrder K 𝒪[L] i : Set 𝒪[L])) :
    I.IsPrincipal ↔ i = n := by
  obtain ⟨pb, hdim⟩ := nonsplitExistsPowerBasis K L hdeg
  exact isPrincipal_iff_eq_of_ideal_eq_mul_mainOrder pb hdim hi hx.1
    (hx.mem_nonZeroDivisors hI) hx.dvd hEq

end NonsplitStructure

section SplitStructure

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField
K]

/-- For any representative `x` of a finite-index ideal `I` of `mainOrder K (𝒪[K] × 𝒪[K]) n`,
there is a unique `i ≤ n` such that `I = x 𝒪_i` in `𝒪[K] × 𝒪[K]`. -/
theorem split_existsUnique_ideal_eq_mul_mainOrder {n : ℕ}
    {I : Ideal (mainOrder K (𝒪[K] × 𝒪[K]) n)}
    (hI : I ∈ Ideal.finiteIndexIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n))
    {x : mainOrder K (𝒪[K] × 𝒪[K]) n} (hx : IsSplitRepresentative I x) :
    ∃! i : ℕ, i ≤ n ∧
      Subtype.val '' (I : Set (mainOrder K (𝒪[K] × 𝒪[K]) n)) =
        ((x : 𝒪[K] × 𝒪[K]) * ·) '' (mainOrder K (𝒪[K] × 𝒪[K]) i : Set (𝒪[K] × 𝒪[K])) :=
  existsUnique_ideal_eq_mul_mainOrder_of_dvd (splitPowerBasis K) (splitPowerBasis_dim K)
    hx.1 (hx.mem_nonZeroDivisors hI) hx.dvd

/-- For any finite-index ideal `I` of `mainOrder K (𝒪[K] × 𝒪[K]) n`, there is a unique `i ≤ n`
such that `I = x 𝒪_i` in `𝒪[K] × 𝒪[K]` simultaneously for every split representative `x` of `I`.
-/
theorem split_ideal_eq_mul_mainOrder_of_representative {n : ℕ}
    {I : Ideal (mainOrder K (𝒪[K] × 𝒪[K]) n)}
    (hI : I ∈ Ideal.finiteIndexIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n)) :
    ∃! i : ℕ, i ≤ n ∧ ∀ x, IsSplitRepresentative I x →
      Subtype.val '' (I : Set (mainOrder K (𝒪[K] × 𝒪[K]) n)) =
        ((x : 𝒪[K] × 𝒪[K]) * ·) '' (mainOrder K (𝒪[K] × 𝒪[K]) i : Set (𝒪[K] × 𝒪[K])) := by
  obtain ⟨x₀, hx₀⟩ := exists_isSplitRepresentative I
  obtain ⟨i, ⟨hi_le, hi_eq⟩, huniq⟩ := split_existsUnique_ideal_eq_mul_mainOrder hI hx₀
  refine ⟨i, ⟨hi_le, fun x hx ↦ ?_⟩, fun j ⟨hj_le, hj_all⟩ ↦ huniq j ⟨hj_le, hj_all x₀ hx₀⟩⟩
  obtain ⟨j, ⟨hj_le, hj_eq⟩, _⟩ := split_existsUnique_ideal_eq_mul_mainOrder hI hx
  have hji : j = i :=
    ideal_eq_mul_mainOrder_index_eq_of_dvd (splitPowerBasis K) (splitPowerBasis_dim K)
      hj_le hi_le hx.1 (hx.mem_nonZeroDivisors hI) hx.dvd
      hx₀.1 (hx₀.mem_nonZeroDivisors hI) hx₀.dvd hj_eq hi_eq
  rwa [hji] at hj_eq

/-- A finite-index ideal `I = x 𝒪_i` of `mainOrder K (𝒪[K] × 𝒪[K]) n` (with `x` a split
representative and `i ≤ n`) is principal if and only if `i = n`. -/
theorem split_isPrincipal_iff_eq_of_representative {n i : ℕ} (hi : i ≤ n)
    {I : Ideal (mainOrder K (𝒪[K] × 𝒪[K]) n)}
    (hI : I ∈ Ideal.finiteIndexIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n))
    {x : mainOrder K (𝒪[K] × 𝒪[K]) n} (hx : IsSplitRepresentative I x)
    (hEq : Subtype.val '' (I : Set (mainOrder K (𝒪[K] × 𝒪[K]) n)) =
      ((x : 𝒪[K] × 𝒪[K]) * ·) '' (mainOrder K (𝒪[K] × 𝒪[K]) i : Set (𝒪[K] × 𝒪[K]))) :
    I.IsPrincipal ↔ i = n :=
  isPrincipal_iff_eq_of_ideal_eq_mul_mainOrder (splitPowerBasis K) (splitPowerBasis_dim K) hi
    hx.1 (hx.mem_nonZeroDivisors hI) hx.dvd hEq

end SplitStructure

end IdealStructureEngine

end Papers.arxiv_2402_08007
