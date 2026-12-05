module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roswitha Rissner, Nicholas J. Werner,
   "Counting core sets in matrix rings over finite fields", arXiv:2405.04106,
   https://arxiv.org/abs/2405.04106, DOI: https://doi.org/10.1016/j.laa.2025.04.006. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04106.Defs
public import Papers.arxiv_2405_04106.SingleClass
public import Papers.arxiv_2405_04106.ClassSizes
public import Papers.arxiv_2405_04106.SQR
public import Papers.arxiv_2405_04106.SQD
public import Papers.arxiv_2405_04106.LModules
public import Papers.arxiv_2405_04106.LModuleTheory
public import Papers.arxiv_2405_04106.LModuleCounts
public import Mathlib.Algebra.Field.ZMod

import Mathlib.SetTheory.Cardinal.Finite

/-!
# Core set enumeration examples in `M_2(F_3)`

This module formalizes `Example \ref{M_2(3) SQD example}` and `Example \ref{M_2(3) example}`
from `section-examples.tex` of Rissner and Werner, "Counting core sets in matrix rings over finite
fields" (`arXiv:2405.04106`), together with the disproof and sharp repair of the missing
`S_0 = ∅` summand in `Example \ref{M_2(3) example}`, working under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2405_04106.m3C0`, `m3C1`, `m3C2`, `m3CSQD`, `m3CMix`: the SQR and SQD minimal
  polynomial classes in `M_2(F_3)` considered in the two examples.
* `Papers.arxiv_2405_04106.m2_3_sqd_natCard_isPurelyCore` and
  `Papers.arxiv_2405_04106.m2_3_sqd_natCard_core_not_purelyCore`: purely core count `4052^2`
  and core-not-purely-core count `2 * 4051 * 16 + 12 * 4^2 = 129824` for
  `Example \ref{M_2(3) SQD example}`.
* `Papers.arxiv_2405_04106.m2_3_mix_natCard_isPurelyCore`,
  `Papers.arxiv_2405_04106.m2_3_mix_natCard_core_not_purelyCore_empty`,
  `Papers.arxiv_2405_04106.m2_3_mix_natCard_core_not_purelyCore_nonempty`,
  `Papers.arxiv_2405_04106.m2_3_mix_natCard_core_not_purelyCore`, and
  `Papers.arxiv_2405_04106.m2_3_mix_example_disproof`: purely core count `244 * 4052^2`,
  disproof of the omitted-`S_0 = ∅` total, and sharp count `129824 + 59211324 = 59341148` for
  `Example \ref{M_2(3) example}`.

## Source correspondence

* `section-examples.tex:239-347`: `Example \ref{M_2(3) SQD example}`.
* `section-examples.tex:352-501`: `Example \ref{M_2(3) example}` (disproved and repaired).

## Formalization Notes

* `Example \ref{M_2(3) example}` (`section-examples.tex:498`, `arXiv:2405.04106`): omits the
  `S_0 = ∅` term `2 * 4051 * 16 + 12 * 4^2 = 129824` (already computed at
  `section-examples.tex:364-368`) from the final count of core-not-purely-core subsets,
  reporting `243 * (4051 * 16 + 16 + 44 * 4051 + 16^2 + 12 * 7 * 4) = 59211324` instead of
  `129824 + 59211324 = 59341148`. Disproved in `m2_3_mix_example_disproof` and repaired in
  `m2_3_mix_natCard_core_not_purelyCore`.
-/

public section

namespace Papers.arxiv_2405_04106

open Matrix Polynomial

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

local instance instFiniteSetM23 {α : Type*} [Finite α] : Finite (Set α) := by
  classical
  exact Finite.of_equiv (α → Bool)
    { toFun := fun f => { a | f a = true }
      invFun := fun S a => decide (a ∈ S)
      left_inv := fun f => funext fun a => by cases h : f a <;> simp [h]
      right_inv := fun S => Set.ext fun a => by simp }

local instance instFiniteAtomIdealZMod3 :
    Finite { L : Ideal (Matrix (Fin 2) (Fin 2) (ZMod 3)) // IsAtom L } :=
  Finite.of_equiv (Option (ZMod 3)) isAtomEquivOption

section M23Setup

/-- The SQR class `C(X^2)` in `M_2(F_3)`. -/
noncomputable def m3C0 : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
  minpolyClass (ZMod 3) (X ^ 2)

/-- The SQD class `C(X(X - 1))` in `M_2(F_3)`. -/
noncomputable def m3C1 : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
  minpolyClass (ZMod 3) (X * (X - 1))

/-- The SQD class `C((X - 1)(X - 2))` in `M_2(F_3)`. -/
noncomputable def m3C2 : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
  minpolyClass (ZMod 3) ((X - 1) * (X - 2))

/-- The union `C(X(X - 1)) ∪ C((X - 1)(X - 2))` in `M_2(F_3)`. -/
noncomputable def m3CSQD : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
  m3C1 ∪ m3C2

/-- The union `C(X^2) ∪ C(X(X - 1)) ∪ C((X - 1)(X - 2))` in `M_2(F_3)`. -/
noncomputable def m3CMix : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
  m3C0 ∪ m3C1 ∪ m3C2

theorem m3C0_def : m3C0 = minpolyClass (ZMod 3) (X ^ 2) := by rw [m3C0]
theorem m3C1_def : m3C1 = minpolyClass (ZMod 3) (X * (X - 1)) := by rw [m3C1]
theorem m3C2_def : m3C2 = minpolyClass (ZMod 3) ((X - 1) * (X - 2)) := by rw [m3C2]
theorem m3CSQD_def : m3CSQD = m3C1 ∪ m3C2 := by rw [m3CSQD]
theorem m3CMix_def : m3CMix = m3C0 ∪ m3C1 ∪ m3C2 := by rw [m3CMix]

@[simp]
theorem mem_m3C0_iff {A : Matrix (Fin 2) (Fin 2) (ZMod 3)} :
    A ∈ m3C0 ↔ A ∈ minpolyClass (ZMod 3) (X ^ 2) := by rw [m3C0_def]

@[simp]
theorem mem_m3C1_iff {A : Matrix (Fin 2) (Fin 2) (ZMod 3)} :
    A ∈ m3C1 ↔ A ∈ minpolyClass (ZMod 3) (X * (X - 1)) := by rw [m3C1_def]

@[simp]
theorem mem_m3C2_iff {A : Matrix (Fin 2) (Fin 2) (ZMod 3)} :
    A ∈ m3C2 ↔ A ∈ minpolyClass (ZMod 3) ((X - 1) * (X - 2)) := by rw [m3C2_def]

@[simp]
theorem mem_m3CSQD_iff {A : Matrix (Fin 2) (Fin 2) (ZMod 3)} :
    A ∈ m3CSQD ↔ A ∈ m3C1 ∨ A ∈ m3C2 := by rw [m3CSQD_def]; rfl

@[simp]
theorem mem_m3CMix_iff {A : Matrix (Fin 2) (Fin 2) (ZMod 3)} :
    A ∈ m3CMix ↔ A ∈ m3C0 ∨ A ∈ m3C1 ∨ A ∈ m3C2 := by
  rw [m3CMix_def]; simp only [Set.mem_union, or_assoc]

private lemma m3_ne_01 : (0 : ZMod 3) ≠ 1 := by decide
private lemma m3_ne_12 : (1 : ZMod 3) ≠ 2 := by decide
private lemma m3_ne_02 : (0 : ZMod 3) ≠ 2 := by decide

private lemma m3_p1_eq : (X : (ZMod 3)[X]) * (X - 1) = (X - C 0) * (X - C 1) := by simp
private lemma m3_p2_eq : ((X : (ZMod 3)[X]) - 1) * (X - 2) = (X - C 1) * (X - C 2) := by
  rw [show (2 : (ZMod 3)[X]) = C 2 from (map_ofNat C 2).symm]; simp

private lemma m3_p0_sqr : IsSQR ((X : (ZMod 3)[X]) ^ 2) := isSQR_iff.mpr ⟨0, by simp⟩
private lemma m3_p1_sqd : IsSQD ((X : (ZMod 3)[X]) * (X - 1)) :=
  isSQD_iff.mpr ⟨0, 1, m3_ne_01, m3_p1_eq⟩
private lemma m3_p2_sqd : IsSQD (((X : (ZMod 3)[X]) - 1) * (X - 2)) :=
  isSQD_iff.mpr ⟨1, 2, m3_ne_12, m3_p2_eq⟩

private lemma m3_p0_ne_p1 : (X : (ZMod 3)[X]) ^ 2 ≠ X * (X - 1) := fun h => by
  have hev := congrArg (eval 1) h
  simp only [eval_pow, eval_mul, eval_sub, eval_X, eval_one, one_pow, sub_self, mul_zero] at hev
  exact one_ne_zero hev

private lemma m3_p0_ne_p2 : (X : (ZMod 3)[X]) ^ 2 ≠ (X - 1) * (X - 2) := fun h => by
  have hev := congrArg (eval 1) h
  simp only [eval_pow, eval_mul, eval_sub, eval_X, eval_one, one_pow, sub_self, zero_mul] at hev
  exact one_ne_zero hev

private lemma m3_p1_ne_p2 : (X : (ZMod 3)[X]) * (X - 1) ≠ (X - 1) * (X - 2) := fun h => by
  rw [m3_p1_eq, m3_p2_eq] at h
  have hev := congrArg (eval 0) h
  simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul] at hev
  exact absurd hev (by decide)

theorem disjoint_m3C0_m3C1 : Disjoint m3C0 m3C1 := Set.disjoint_left.mpr fun _ h0 h1 =>
  m3_p0_ne_p1 ((mem_minpolyClass_iff.mp (mem_m3C0_iff.mp h0)).symm.trans
    (mem_minpolyClass_iff.mp (mem_m3C1_iff.mp h1)))

theorem disjoint_m3C0_m3C2 : Disjoint m3C0 m3C2 := Set.disjoint_left.mpr fun _ h0 h2 =>
  m3_p0_ne_p2 ((mem_minpolyClass_iff.mp (mem_m3C0_iff.mp h0)).symm.trans
    (mem_minpolyClass_iff.mp (mem_m3C2_iff.mp h2)))

theorem disjoint_m3C1_m3C2 : Disjoint m3C1 m3C2 := Set.disjoint_left.mpr fun _ h1 h2 =>
  m3_p1_ne_p2 ((mem_minpolyClass_iff.mp (mem_m3C1_iff.mp h1)).symm.trans
    (mem_minpolyClass_iff.mp (mem_m3C2_iff.mp h2)))

private lemma natCard_nonempty_of_empty {α : Type*} [Finite α] (P : Set α → Prop)
    (h0 : P ∅) :
    Nat.card { S : Set α // P S ∧ S.Nonempty } = Nat.card { S : Set α // P S } - 1 := by
  classical
  let e : { S : Set α // P S } ≃ { S : Set α // P S ∧ S.Nonempty } ⊕ Unit :=
    { toFun := fun ⟨S, hS⟩ => if hne : S.Nonempty then .inl ⟨S, hS, hne⟩ else .inr ()
      invFun := Sum.elim (fun ⟨S, hS, _⟩ => ⟨S, hS⟩) (fun _ => ⟨∅, h0⟩)
      left_inv := fun ⟨S, hS⟩ => by
        dsimp only; split_ifs with hne
        · rfl
        · exact Subtype.ext (Set.not_nonempty_iff_eq_empty.mp hne).symm
      right_inv := fun | .inl ⟨_, _, hne⟩ => by simp [hne] | .inr () => by simp }
  have hsum := Nat.card_congr e
  rw [Nat.card_sum, Nat.card_unique (α := Unit)] at hsum
  omega

/-- `C(X^2)` in `M_2(F_3)` has `244` core subsets. -/
theorem m2_3_natCard_core_c0 :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // S ⊆ m3C0 ∧ IsCore S } = 244 := by
  simp only [m3C0_def, natCard_core_subsets_isSQR m3_p0_sqr, ZMod.card 3]; norm_num

/-- `C(X^2)` in `M_2(F_3)` has `243` nonempty core subsets. -/
theorem m2_3_natCard_nonempty_core_c0 :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
      (S ⊆ m3C0 ∧ IsCore S) ∧ S.Nonempty } = 243 := by
  rw [natCard_nonempty_of_empty (fun S => S ⊆ m3C0 ∧ IsCore S) ⟨Set.empty_subset _, isCore_empty⟩,
    m2_3_natCard_core_c0]

/-- `C(X(X - 1))` in `M_2(F_3)` has `4052` core subsets. -/
theorem m2_3_natCard_core_c1 :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // S ⊆ m3C1 ∧ IsCore S } = 4052 := by
  simp only [m3C1_def, natCard_core_subsets_isSQD m3_p1_sqd, ZMod.card 3]; norm_num

/-- `C((X - 1)(X - 2))` in `M_2(F_3)` has `4052` core subsets. -/
theorem m2_3_natCard_core_c2 :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // S ⊆ m3C2 ∧ IsCore S } = 4052 := by
  simp only [m3C2_def, natCard_core_subsets_isSQD m3_p2_sqd, ZMod.card 3]; norm_num

/-- `C(X(X - 1))` in `M_2(F_3)` has `4051` nonempty core subsets. -/
theorem m2_3_natCard_nonempty_core_c1 :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
      (S ⊆ m3C1 ∧ IsCore S) ∧ S.Nonempty } = 4051 := by
  rw [natCard_nonempty_of_empty (fun S => S ⊆ m3C1 ∧ IsCore S) ⟨Set.empty_subset _, isCore_empty⟩,
    m2_3_natCard_core_c1]

/-- `C((X - 1)(X - 2))` in `M_2(F_3)` has `4051` nonempty core subsets. -/
theorem m2_3_natCard_nonempty_core_c2 :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
      (S ⊆ m3C2 ∧ IsCore S) ∧ S.Nonempty } = 4051 := by
  rw [natCard_nonempty_of_empty (fun S => S ⊆ m3C2 ∧ IsCore S) ⟨Set.empty_subset _, isCore_empty⟩,
    m2_3_natCard_core_c2]

/-- `C(X(X - 1))` in `M_2(F_3)` has `44` noncore subsets. -/
theorem m2_3_natCard_noncore_c1 :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // S ⊆ m3C1 ∧ ¬ IsCore S } = 44 := by
  simp only [m3C1_def, natCard_noncore_subsets_isSQD m3_p1_sqd, ZMod.card 3]; norm_num

/-- `C(X(X - 1))` has `16` subsets `T` with `L(T, 0) = ⊥` and `L(T, 1) ≠ ⊥`. -/
theorem m2_3_natCard_lModule_c1_fst_eq_bot :
    Nat.card { T : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
      T ⊆ m3C1 ∧ lModule T 0 = ⊥ ∧ lModule T 1 ≠ ⊥ } = 16 := by
  simp only [m3C1_def, m3_p1_eq, natCard_subsets_lModule_fst_eq_bot_snd_ne_bot m3_ne_01,
    ZMod.card 3]; norm_num

/-- `C(X(X - 1))` has `16` subsets `T` with `L(T, 1) = ⊥` and `L(T, 0) ≠ ⊥`. -/
theorem m2_3_natCard_lModule_c1_snd_eq_bot :
    Nat.card { T : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
      T ⊆ m3C1 ∧ lModule T 1 = ⊥ ∧ lModule T 0 ≠ ⊥ } = 16 := by
  simp only [m3C1_def, m3_p1_eq, natCard_subsets_lModule_snd_eq_bot_fst_ne_bot m3_ne_01,
    ZMod.card 3]; norm_num

/-- `C((X - 1)(X - 2))` has `16` subsets `T` with `L(T, 1) = ⊥` and `L(T, 2) ≠ ⊥`. -/
theorem m2_3_natCard_lModule_c2_fst_eq_bot :
    Nat.card { T : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
      T ⊆ m3C2 ∧ lModule T 1 = ⊥ ∧ lModule T 2 ≠ ⊥ } = 16 := by
  simp only [m3C2_def, m3_p2_eq, natCard_subsets_lModule_fst_eq_bot_snd_ne_bot m3_ne_12,
    ZMod.card 3]; norm_num

end M23Setup

section StructuralHelpers

private lemma nonempty_of_not_isCore {S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))}
    (hnc : ¬ IsCore S) : S.Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty; subst hempty
  exact hnc isCore_empty

private lemma subset_m3C0_eq {T : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))} :
    T ⊆ m3C0 ↔ T ⊆ minpolyClass (ZMod 3) (X ^ 2) := by rw [m3C0_def]

private lemma subset_m3C1_eq {T : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))} :
    T ⊆ m3C1 ↔ T ⊆ minpolyClass (ZMod 3) ((X - C 0) * (X - C 1)) := by
  rw [m3C1_def, m3_p1_eq]

private lemma subset_m3C2_eq {T : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))} :
    T ⊆ m3C2 ↔ T ⊆ minpolyClass (ZMod 3) ((X - C 1) * (X - C 2)) := by
  rw [m3C2_def, m3_p2_eq]

private lemma deg_sqd_pair (a b : ZMod 3) :
    ((X - C a) * (X - C b)).natDegree = 2 := by
  rw [natDegree_mul (monic_X_sub_C a).ne_zero (monic_X_sub_C b).ne_zero,
    natDegree_X_sub_C, natDegree_X_sub_C]

private lemma deg_sqd_triple (a b c : ZMod 3) :
    ((X - C a) * (X - C b) * (X - C c)).natDegree = 3 := by
  rw [natDegree_mul ((monic_X_sub_C a).mul (monic_X_sub_C b)).ne_zero
      (monic_X_sub_C c).ne_zero, deg_sqd_pair, natDegree_X_sub_C]

private lemma isCoprime_X_sub_C {a b : ZMod 3} (hab : a ≠ b) :
    IsCoprime (X - C a) (X - C b) := by
  refine ⟨C (b - a)⁻¹, -C (b - a)⁻¹, ?_⟩
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  calc
    C (b - a)⁻¹ * (X - C a) + -C (b - a)⁻¹ * (X - C b) =
        C (b - a)⁻¹ * C (b - a) := by rw [C_sub]; ring
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hba, C_1]

private lemma C_mul_scalarPoly_mem_nullIdeal_of_dvd
    {T : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))} {m p : (ZMod 3)[X]}
    (hT : T ⊆ minpolyClass (ZMod 3) m) (hdvd : m ∣ p)
    (α : Matrix (Fin 2) (Fin 2) (ZMod 3)) :
    C α * scalarPoly (Fin 2) p ∈ nullIdeal T := by
  have hp_null : scalarPoly (Fin 2) p ∈ nullIdeal T := by
    rw [mem_nullIdeal_iff]; intro A hA; obtain ⟨q, rfl⟩ := hdvd
    rw [eval_scalarPoly, map_mul, ← mem_minpolyClass_iff.mp (hT hA), minpoly.aeval, zero_mul]
  exact (nullIdeal T).smul_mem (C α) hp_null

private lemma lModule_eq_bot_of_core_poly {S T : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))}
    {r : ZMod 3} {p : (ZMod 3)[X]} (hcore : IsCore S) (hp : p.Monic)
    (hlt : p.natDegree < (phiPoly (ZMod 3) S).natDegree)
    (hkill : ∀ α, α ∈ lModule T r → C α * scalarPoly (Fin 2) p ∈ nullIdeal S) :
    lModule T r = ⊥ := by
  by_contra hne
  obtain ⟨α, hα, hα0⟩ := (Submodule.ne_bot_iff _).mp hne
  obtain ⟨hf0, hfdeg⟩ := natDegree_C_mul_scalarPoly (n := Fin 2) hα0 hp
  have hge := (isCore_iff_forall_natDegree_ge S).mp hcore _ (hkill α hα) hf0
  omega

private lemma isCore_of_dvd_and_phiPoly_dvd {S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))}
    {p : (ZMod 3)[X]} (hp : p.Monic)
    (hdvd : ∀ f ∈ nullIdeal S, scalarPoly (Fin 2) p ∣ f)
    (hphi : ∀ A ∈ S, minpoly (ZMod 3) A ∣ p) : IsCore S := by
  rw [isCore_iff_forall_natDegree_ge]
  intro f hf hf0
  obtain ⟨q, hq⟩ := hdvd f hf
  have hq0 : q ≠ 0 := fun h => hf0 (by rw [hq, h, mul_zero])
  have hdeg_f : p.natDegree ≤ f.natDegree := by
    rw [hq, (scalarPoly_monic (Fin 2) hp).natDegree_mul' hq0, scalarPoly_natDegree]; omega
  have hphi_le := Polynomial.natDegree_le_of_dvd (phiPoly_dvd_iff.mpr hphi) hp.ne_zero
  omega

private lemma sqd_union_inter_left {T₁ T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))}
    (hT₂ : T₂ ⊆ m3C2) : (T₁ ∪ T₂) ∩ m3C1 = T₁ ∩ m3C1 := by
  ext A; refine ⟨?_, fun ⟨hA, h1⟩ => ⟨.inl hA, h1⟩⟩
  rintro ⟨hA | hA, h1⟩
  · exact ⟨hA, h1⟩
  · exact absurd h1 (Set.disjoint_right.mp disjoint_m3C1_m3C2 (hT₂ hA))

private lemma sqd_union_inter_right {T₁ T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))}
    (hT₁ : T₁ ⊆ m3C1) : (T₁ ∪ T₂) ∩ m3C2 = T₂ ∩ m3C2 := by
  ext A; refine ⟨?_, fun ⟨hA, h2⟩ => ⟨.inr hA, h2⟩⟩
  rintro ⟨hA | hA, h2⟩
  · exact absurd h2 (Set.disjoint_left.mp disjoint_m3C1_m3C2 (hT₁ hA))
  · exact ⟨hA, h2⟩

private lemma isPurelyCore_sqd_union_iff {T₁ T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))}
    (hT₁ : T₁ ⊆ m3C1) (hT₂ : T₂ ⊆ m3C2) :
    IsPurelyCore (T₁ ∪ T₂) ↔ IsCore T₁ ∧ IsCore T₂ := by
  have hinter1 : (T₁ ∪ T₂) ∩ m3C1 = T₁ := by
    rw [sqd_union_inter_left hT₂, Set.inter_eq_left.mpr hT₁]
  have hinter2 : (T₁ ∪ T₂) ∩ m3C2 = T₂ := by
    rw [sqd_union_inter_right hT₁, Set.inter_eq_left.mpr hT₂]
  constructor
  · intro hpc
    rw [isPurelyCore_def] at hpc
    exact ⟨hinter1 ▸ (m3C1_def ▸ hpc (X * (X - 1))),
      hinter2 ▸ (m3C2_def ▸ hpc ((X - 1) * (X - 2)))⟩
  · rintro ⟨hc1, hc2⟩; rw [isPurelyCore_def]; intro m
    by_cases hm1 : m = X * (X - 1)
    · subst hm1; rw [← m3C1_def, hinter1]; exact hc1
    · by_cases hm2 : m = (X - 1) * (X - 2)
      · subst hm2; rw [← m3C2_def, hinter2]; exact hc2
      · have hempty : (T₁ ∪ T₂) ∩ minpolyClass (ZMod 3) m = ∅ := by
          ext A; simp only [Set.mem_inter_iff, Set.mem_union, mem_minpolyClass_iff,
            Set.mem_empty_iff_false, iff_false, not_and]
          rintro (hA | hA) hAm
          · exact hm1 (hAm.symm.trans (mem_minpolyClass_iff.mp (hT₁ hA)))
          · exact hm2 (hAm.symm.trans (mem_minpolyClass_iff.mp (hT₂ hA)))
        rw [hempty]; exact isCore_empty

private lemma sqd_decomp_eq {S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))} (hS : S ⊆ m3CSQD) :
    S = (S ∩ m3C1) ∪ (S ∩ m3C2) := by
  rw [← Set.inter_union_distrib_left, ← m3CSQD_def, Set.inter_eq_left.mpr hS]

private lemma sqd_union_eq_inj {T₁ T₁' T₂ T₂' : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))}
    (h1 : T₁ ⊆ m3C1) (h1' : T₁' ⊆ m3C1) (h2 : T₂ ⊆ m3C2) (h2' : T₂' ⊆ m3C2)
    (heq : T₁ ∪ T₂ = T₁' ∪ T₂') : T₁ = T₁' ∧ T₂ = T₂' := by
  constructor
  · have hi := congrArg (· ∩ m3C1) heq
    rwa [sqd_union_inter_left h2, sqd_union_inter_left h2',
      Set.inter_eq_left.mpr h1, Set.inter_eq_left.mpr h1'] at hi
  · have hi := congrArg (· ∩ m3C2) heq
    rwa [sqd_union_inter_right h1, sqd_union_inter_right h1',
      Set.inter_eq_left.mpr h2, Set.inter_eq_left.mpr h2'] at hi

private lemma sqd_union_subset {T₁ T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))}
    (h1 : T₁ ⊆ m3C1) (h2 : T₂ ⊆ m3C2) : T₁ ∪ T₂ ⊆ m3CSQD := by
  rw [m3CSQD_def]
  exact Set.union_subset (h1.trans Set.subset_union_left) (h2.trans Set.subset_union_right)

end StructuralHelpers

section SQDExample

/-- In `M_2(F_3)`, `C(X(X - 1)) ∪ C((X - 1)(X - 2))` contains `4052^2` purely core subsets
(`Example \ref{M_2(3) SQD example}`). -/
theorem m2_3_sqd_natCard_isPurelyCore :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // S ⊆ m3CSQD ∧ IsPurelyCore S } =
      4052 ^ 2 := by
  let f : { T₁ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // T₁ ⊆ m3C1 ∧ IsCore T₁ } ×
        { T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // T₂ ⊆ m3C2 ∧ IsCore T₂ } →
      { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // S ⊆ m3CSQD ∧ IsPurelyCore S } :=
    fun ⟨⟨T₁, h1, hc1⟩, ⟨T₂, h2, hc2⟩⟩ =>
      ⟨T₁ ∪ T₂, sqd_union_subset h1 h2, (isPurelyCore_sqd_union_iff h1 h2).mpr ⟨hc1, hc2⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨T₁, h1, _⟩, ⟨T₂, h2, _⟩⟩ ⟨⟨T₁', h1', _⟩, ⟨T₂', h2', _⟩⟩ heq
      obtain ⟨rfl, rfl⟩ := sqd_union_eq_inj h1 h1' h2 h2' (congrArg Subtype.val heq)
      rfl
    · rintro ⟨S, hS, hpc⟩
      have hdeq := sqd_decomp_eq hS
      have hcs := (isPurelyCore_sqd_union_iff Set.inter_subset_right
        Set.inter_subset_right).mp (hdeq ▸ hpc)
      exact ⟨(⟨S ∩ m3C1, Set.inter_subset_right, hcs.1⟩,
        ⟨S ∩ m3C2, Set.inter_subset_right, hcs.2⟩), Subtype.ext hdeq.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod,
    m2_3_natCard_core_c1, m2_3_natCard_core_c2, sq]

private lemma lModule_c2_fst_eq_bot_of_isCore_union
    {T₁ T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))}
    (hT₁ : T₁ ⊆ m3C1) (hT₁ne : T₁.Nonempty) (hT₂ : T₂ ⊆ m3C2) (hT₂ne : T₂.Nonempty)
    (hcore : IsCore (T₁ ∪ T₂)) : lModule T₂ 1 = ⊥ := by
  have hT₁' := subset_m3C1_eq.mp hT₁
  have hphi := phiPoly_union_two_sqd m3_ne_12 m3_ne_02 hT₁' hT₁ne (subset_m3C2_eq.mp hT₂) hT₂ne
  refine lModule_eq_bot_of_core_poly hcore ((monic_X_sub_C 0).mul (monic_X_sub_C 1))
    (by rw [hphi, deg_sqd_triple, deg_sqd_pair]; omega) fun α hα => ?_
  rw [nullIdeal_union, Ideal.mem_inf]
  exact ⟨C_mul_scalarPoly_mem_nullIdeal_of_dvd hT₁' dvd_rfl α,
    C_mul_scalarPoly_mem_nullIdeal_of_lModule hα (dvd_mul_left _ _)⟩

private lemma lModule_c1_snd_eq_bot_of_isCore_union
    {T₁ T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))}
    (hT₁ : T₁ ⊆ m3C1) (hT₁ne : T₁.Nonempty) (hT₂ : T₂ ⊆ m3C2) (hT₂ne : T₂.Nonempty)
    (hcore : IsCore (T₁ ∪ T₂)) : lModule T₁ 1 = ⊥ := by
  have hT₂' := subset_m3C2_eq.mp hT₂
  have hphi := phiPoly_union_two_sqd m3_ne_12 m3_ne_02 (subset_m3C1_eq.mp hT₁) hT₁ne hT₂' hT₂ne
  refine lModule_eq_bot_of_core_poly hcore ((monic_X_sub_C 1).mul (monic_X_sub_C 2))
    (by rw [hphi, deg_sqd_triple, deg_sqd_pair]; omega) fun α hα => ?_
  rw [nullIdeal_union, Ideal.mem_inf]
  exact ⟨C_mul_scalarPoly_mem_nullIdeal_of_lModule hα (dvd_mul_right _ _),
    C_mul_scalarPoly_mem_nullIdeal_of_dvd hT₂' dvd_rfl α⟩

private lemma sqd_case1_isCore_iff {T₁ T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))}
    (hT₁ : T₁ ⊆ m3C1) (hc1 : IsCore T₁) (hT₂ : T₂ ⊆ m3C2) (hnc2 : ¬ IsCore T₂) :
    IsCore (T₁ ∪ T₂) ↔ T₁.Nonempty ∧ lModule T₂ 1 = ⊥ ∧ lModule T₂ 2 ≠ ⊥ := by
  have hT₂ne := nonempty_of_not_isCore hnc2
  have hT₁' := subset_m3C1_eq.mp hT₁; have hT₂' := subset_m3C2_eq.mp hT₂
  constructor
  · intro hcore
    have hT₁ne : T₁.Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty; subst hempty
      rw [Set.empty_union] at hcore; exact hnc2 hcore
    have hL1 := lModule_c2_fst_eq_bot_of_isCore_union hT₁ hT₁ne hT₂ hT₂ne hcore
    exact ⟨hT₁ne, hL1, fun h => hnc2 ((isCore_iff_lModule_eq_bot_of_isSQD m3_ne_12 hT₂' hT₂ne).mpr
      ⟨hL1, h⟩)⟩
  · rintro ⟨hT₁ne, hL1, _⟩
    refine isCore_of_dvd_and_phiPoly_dvd
      (((monic_X_sub_C (0 : ZMod 3)).mul (monic_X_sub_C 1)).mul (monic_X_sub_C 2))
      (fun f hf => ?_) fun A hA => ?_
    · rw [nullIdeal_union, Ideal.mem_inf] at hf
      have hd1 : scalarPoly (Fin 2) ((X - C 0) * (X - C 1)) ∣ f := by
        rw [← phiPoly_eq_of_subset_minpolyClass ((monic_X_sub_C 0).mul (monic_X_sub_C 1)) hT₁'
          hT₁ne]
        exact scalarPoly_phiPoly_dvd_of_subset_of_isCore Set.Subset.rfl hc1 hf.1
      have hd2 := scalarPoly_X_sub_snd_dvd_of_lModule_eq_bot m3_ne_12 hT₂' hL1 hf.2
      exact scalarPoly_mul_dvd_of_isCoprime
        ((isCoprime_X_sub_C m3_ne_02).mul_left (isCoprime_X_sub_C m3_ne_12)) hd1 hd2
    · rcases hA with hA | hA
      · rw [mem_minpolyClass_iff.mp (hT₁' hA)]; exact dvd_mul_right _ _
      · rw [mem_minpolyClass_iff.mp (hT₂' hA), mul_assoc]; exact dvd_mul_left _ _

private lemma sqd_case2_isCore_iff {T₁ T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))}
    (hT₁ : T₁ ⊆ m3C1) (hnc1 : ¬ IsCore T₁) (hT₂ : T₂ ⊆ m3C2) (hc2 : IsCore T₂) :
    IsCore (T₁ ∪ T₂) ↔ T₂.Nonempty ∧ lModule T₁ 1 = ⊥ ∧ lModule T₁ 0 ≠ ⊥ := by
  have hT₁ne := nonempty_of_not_isCore hnc1
  have hT₁' := subset_m3C1_eq.mp hT₁; have hT₂' := subset_m3C2_eq.mp hT₂
  constructor
  · intro hcore
    have hT₂ne : T₂.Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty; subst hempty
      rw [Set.union_empty] at hcore; exact hnc1 hcore
    have hL1 := lModule_c1_snd_eq_bot_of_isCore_union hT₁ hT₁ne hT₂ hT₂ne hcore
    exact ⟨hT₂ne, hL1, fun h => hnc1 ((isCore_iff_lModule_eq_bot_of_isSQD m3_ne_01 hT₁' hT₁ne).mpr
      ⟨h, hL1⟩)⟩
  · rintro ⟨hT₂ne, hL1, _⟩
    refine isCore_of_dvd_and_phiPoly_dvd
      ((monic_X_sub_C (0 : ZMod 3)).mul ((monic_X_sub_C 1).mul (monic_X_sub_C 2)))
      (fun f hf => ?_) fun A hA => ?_
    · rw [nullIdeal_union, Ideal.mem_inf] at hf
      have hd1 := scalarPoly_X_sub_fst_dvd_of_lModule_eq_bot m3_ne_01 hT₁' hL1 hf.1
      have hd2 : scalarPoly (Fin 2) ((X - C 1) * (X - C 2)) ∣ f := by
        rw [← phiPoly_eq_of_subset_minpolyClass ((monic_X_sub_C 1).mul (monic_X_sub_C 2)) hT₂'
          hT₂ne]
        exact scalarPoly_phiPoly_dvd_of_subset_of_isCore Set.Subset.rfl hc2 hf.2
      exact scalarPoly_mul_dvd_of_isCoprime
        ((isCoprime_X_sub_C m3_ne_01).mul_right (isCoprime_X_sub_C m3_ne_02)) hd1 hd2
    · rcases hA with hA | hA
      · rw [mem_minpolyClass_iff.mp (hT₁' hA)]; exact mul_dvd_mul_left _ (dvd_mul_right _ _)
      · rw [mem_minpolyClass_iff.mp (hT₂' hA)]; exact dvd_mul_left _ _

private lemma sqd_case3_isCore_iff {T₁ T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))}
    (hT₁ : T₁ ⊆ m3C1) (hnc1 : ¬ IsCore T₁) (hT₂ : T₂ ⊆ m3C2) (hnc2 : ¬ IsCore T₂) :
    IsCore (T₁ ∪ T₂) ↔ (lModule T₁ 1 = ⊥ ∧ lModule T₁ 0 ≠ ⊥) ∧
      (lModule T₂ 1 = ⊥ ∧ lModule T₂ 2 ≠ ⊥) ∧ lModule T₁ 0 ≠ lModule T₂ 2 := by
  have hT₁ne := nonempty_of_not_isCore hnc1; have hT₂ne := nonempty_of_not_isCore hnc2
  have hT₁' := subset_m3C1_eq.mp hT₁; have hT₂' := subset_m3C2_eq.mp hT₂
  constructor
  · intro hcore
    have hT₁b := lModule_c1_snd_eq_bot_of_isCore_union hT₁ hT₁ne hT₂ hT₂ne hcore
    have hT₂b := lModule_c2_fst_eq_bot_of_isCore_union hT₁ hT₁ne hT₂ hT₂ne hcore
    have hT₁a : lModule T₁ 0 ≠ ⊥ := fun h =>
      hnc1 ((isCore_iff_lModule_eq_bot_of_isSQD m3_ne_01 hT₁' hT₁ne).mpr ⟨h, hT₁b⟩)
    have hT₂c : lModule T₂ 2 ≠ ⊥ := fun h =>
      hnc2 ((isCore_iff_lModule_eq_bot_of_isSQD m3_ne_12 hT₂' hT₂ne).mpr ⟨hT₂b, h⟩)
    have hne := (isCore_union_two_sqd_iff_lModule_ne m3_ne_01 m3_ne_12 m3_ne_02 hT₁' hT₁ne hT₁b
      (isAtom_lModule_of_ne_bot rfl (.inl rfl) hT₁' hT₁ne hT₁a) hT₂' hT₂ne hT₂b
      (isAtom_lModule_of_ne_bot rfl (.inr rfl) hT₂' hT₂ne hT₂c)).mp hcore
    exact ⟨⟨hT₁b, hT₁a⟩, ⟨hT₂b, hT₂c⟩, hne⟩
  · rintro ⟨⟨hT₁b, hT₁a⟩, ⟨hT₂b, hT₂c⟩, hne⟩
    exact (isCore_union_two_sqd_iff_lModule_ne m3_ne_01 m3_ne_12 m3_ne_02 hT₁' hT₁ne hT₁b
      (isAtom_lModule_of_ne_bot rfl (.inl rfl) hT₁' hT₁ne hT₁a) hT₂' hT₂ne hT₂b
      (isAtom_lModule_of_ne_bot rfl (.inr rfl) hT₂' hT₂ne hT₂c)).mpr hne

/-- Case 1 of `Example \ref{M_2(3) SQD example}`: `4051 * 16` core subsets where `T₁` is core
and `T₂` is noncore. -/
theorem m2_3_sqd_case1_natCard :
    Nat.card { p : { T₁ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // T₁ ⊆ m3C1 } ×
        { T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // T₂ ⊆ m3C2 } //
        IsCore p.1.1 ∧ ¬ IsCore p.2.1 ∧ IsCore (p.1.1 ∪ p.2.1) } = 4051 * 16 := by
  let e : { p : { T₁ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // T₁ ⊆ m3C1 } ×
        { T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // T₂ ⊆ m3C2 } //
        IsCore p.1.1 ∧ ¬ IsCore p.2.1 ∧ IsCore (p.1.1 ∪ p.2.1) } ≃
      { T₁ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // (T₁ ⊆ m3C1 ∧ IsCore T₁) ∧ T₁.Nonempty } ×
        { T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
          T₂ ⊆ m3C2 ∧ lModule T₂ 1 = ⊥ ∧ lModule T₂ 2 ≠ ⊥ } :=
    { toFun := fun ⟨⟨⟨T₁, hT₁⟩, ⟨T₂, hT₂⟩⟩, hc1, hnc2, hcore⟩ =>
        have h := (sqd_case1_isCore_iff hT₁ hc1 hT₂ hnc2).mp hcore
        (⟨T₁, ⟨hT₁, hc1⟩, h.1⟩, ⟨T₂, hT₂, h.2⟩)
      invFun := fun ⟨⟨T₁, ⟨hT₁, hc1⟩, hT₁ne⟩, ⟨T₂, hT₂, hL1, hL2⟩⟩ =>
        have hnc2 : ¬ IsCore T₂ := fun hc2 =>
          hL2 ((isCore_iff_lModule_eq_bot_of_isSQD m3_ne_12 (subset_m3C2_eq.mp hT₂)
            (lModule_eq_bot_nonempty hL1)).mp hc2).2
        ⟨(⟨T₁, hT₁⟩, ⟨T₂, hT₂⟩), hc1, hnc2,
          (sqd_case1_isCore_iff hT₁ hc1 hT₂ hnc2).mpr ⟨hT₁ne, hL1, hL2⟩⟩
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, ⟨_, _⟩, _⟩, ⟨_, _, _, _⟩⟩ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, m2_3_natCard_nonempty_core_c1,
    m2_3_natCard_lModule_c2_fst_eq_bot]

/-- Case 2 of `Example \ref{M_2(3) SQD example}`: `4051 * 16` core subsets where `T₁` is noncore
and `T₂` is core. -/
theorem m2_3_sqd_case2_natCard :
    Nat.card { p : { T₁ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // T₁ ⊆ m3C1 } ×
        { T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // T₂ ⊆ m3C2 } //
        ¬ IsCore p.1.1 ∧ IsCore p.2.1 ∧ IsCore (p.1.1 ∪ p.2.1) } = 4051 * 16 := by
  let e : { p : { T₁ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // T₁ ⊆ m3C1 } ×
        { T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // T₂ ⊆ m3C2 } //
        ¬ IsCore p.1.1 ∧ IsCore p.2.1 ∧ IsCore (p.1.1 ∪ p.2.1) } ≃
      { T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // (T₂ ⊆ m3C2 ∧ IsCore T₂) ∧ T₂.Nonempty } ×
        { T₁ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
          T₁ ⊆ m3C1 ∧ lModule T₁ 1 = ⊥ ∧ lModule T₁ 0 ≠ ⊥ } :=
    { toFun := fun ⟨⟨⟨T₁, hT₁⟩, ⟨T₂, hT₂⟩⟩, hnc1, hc2, hcore⟩ =>
        have h := (sqd_case2_isCore_iff hT₁ hnc1 hT₂ hc2).mp hcore
        (⟨T₂, ⟨hT₂, hc2⟩, h.1⟩, ⟨T₁, hT₁, h.2⟩)
      invFun := fun ⟨⟨T₂, ⟨hT₂, hc2⟩, hT₂ne⟩, ⟨T₁, hT₁, hL1, hL0⟩⟩ =>
        have hnc1 : ¬ IsCore T₁ := fun hc1 =>
          hL0 ((isCore_iff_lModule_eq_bot_of_isSQD m3_ne_01 (subset_m3C1_eq.mp hT₁)
            (lModule_eq_bot_nonempty hL1)).mp hc1).1
        ⟨(⟨T₁, hT₁⟩, ⟨T₂, hT₂⟩), hnc1, hc2,
          (sqd_case2_isCore_iff hT₁ hnc1 hT₂ hc2).mpr ⟨hT₂ne, hL1, hL0⟩⟩
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, ⟨_, _⟩, _⟩, ⟨_, _, _, _⟩⟩ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, m2_3_natCard_nonempty_core_c2,
    m2_3_natCard_lModule_c1_snd_eq_bot]

/-- Case 3 of `Example \ref{M_2(3) SQD example}`: `12 * 4^2` core subsets where both `T₁` and `T₂`
are noncore. -/
theorem m2_3_sqd_case3_natCard :
    Nat.card { p : { T₁ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // T₁ ⊆ m3C1 } ×
        { T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // T₂ ⊆ m3C2 } //
        ¬ IsCore p.1.1 ∧ ¬ IsCore p.2.1 ∧ IsCore (p.1.1 ∪ p.2.1) } = 12 * 4 ^ 2 := by
  classical
  let Atom := { L : Ideal (Matrix (Fin 2) (Fin 2) (ZMod 3)) // IsAtom L }
  let PairNe := { q : Atom × Atom // q.1.1 ≠ q.2.1 }
  have : Fintype PairNe := Fintype.ofFinite PairNe
  let e : { p : { T₁ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // T₁ ⊆ m3C1 } ×
        { T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // T₂ ⊆ m3C2 } //
        ¬ IsCore p.1.1 ∧ ¬ IsCore p.2.1 ∧ IsCore (p.1.1 ∪ p.2.1) } ≃
      Σ q : PairNe,
        { T₁ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
          T₁ ⊆ m3C1 ∧ lModule T₁ 1 = ⊥ ∧ lModule T₁ 0 = q.1.1.1 } ×
        { T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
          T₂ ⊆ m3C2 ∧ lModule T₂ 1 = ⊥ ∧ lModule T₂ 2 = q.1.2.1 } :=
    { toFun := fun ⟨⟨⟨T₁, hT₁⟩, ⟨T₂, hT₂⟩⟩, hnc1, hnc2, hcore⟩ =>
        have h := (sqd_case3_isCore_iff hT₁ hnc1 hT₂ hnc2).mp hcore
        ⟨⟨(⟨lModule T₁ 0, isAtom_lModule_of_ne_bot rfl (.inl rfl) (subset_m3C1_eq.mp hT₁)
            (nonempty_of_not_isCore hnc1) h.1.2⟩,
          ⟨lModule T₂ 2, isAtom_lModule_of_ne_bot rfl (.inr rfl) (subset_m3C2_eq.mp hT₂)
            (nonempty_of_not_isCore hnc2) h.2.1.2⟩), h.2.2⟩,
          ⟨T₁, hT₁, h.1.1, rfl⟩, ⟨T₂, hT₂, h.2.1.1, rfl⟩⟩
      invFun := fun ⟨⟨⟨⟨L₁, hL₁⟩, ⟨L₂, hL₂⟩⟩, hne⟩,
          ⟨T₁, hT₁, hT₁b, hT₁a⟩, ⟨T₂, hT₂, hT₂b, hT₂c⟩⟩ =>
        have hnc1 : ¬ IsCore T₁ := fun hc1 =>
          hL₁.1 (hT₁a.symm.trans ((isCore_iff_lModule_eq_bot_of_isSQD m3_ne_01
            (subset_m3C1_eq.mp hT₁) (lModule_eq_bot_nonempty hT₁b)).mp hc1).1)
        have hnc2 : ¬ IsCore T₂ := fun hc2 =>
          hL₂.1 (hT₂c.symm.trans ((isCore_iff_lModule_eq_bot_of_isSQD m3_ne_12
            (subset_m3C2_eq.mp hT₂) (lModule_eq_bot_nonempty hT₂b)).mp hc2).2)
        ⟨(⟨T₁, hT₁⟩, ⟨T₂, hT₂⟩), hnc1, hnc2, (sqd_case3_isCore_iff hT₁ hnc1 hT₂ hnc2).mpr
          ⟨⟨hT₁b, hT₁a.symm ▸ hL₁.1⟩, ⟨hT₂b, hT₂c.symm ▸ hL₂.1⟩,
            hT₁a.symm ▸ hT₂c.symm ▸ hne⟩⟩
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _, _, _⟩ => rfl
      right_inv := by
        rintro ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩, ⟨_, _, _, h1⟩, ⟨_, _, _, h2⟩⟩
        dsimp only at h1 h2 ⊢; subst h1; subst h2; rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  have hterm : ∀ q : PairNe,
      Nat.card ({ T₁ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
        T₁ ⊆ m3C1 ∧ lModule T₁ 1 = ⊥ ∧ lModule T₁ 0 = q.1.1.1 } ×
      { T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
        T₂ ⊆ m3C2 ∧ lModule T₂ 1 = ⊥ ∧ lModule T₂ 2 = q.1.2.1 }) = 4 ^ 2 := fun q => by
    rw [Nat.card_prod]
    have h1 : Nat.card { T₁ // T₁ ⊆ m3C1 ∧ lModule T₁ 1 = ⊥ ∧ lModule T₁ 0 = q.1.1.1 } = 4 := by
      simp only [m3C1_def, m3_p1_eq,
        natCard_subsets_lModule_snd_eq_bot_fst_eq_isAtom m3_ne_01 q.1.1.2, ZMod.card 3]; norm_num
    have h2 : Nat.card { T₂ // T₂ ⊆ m3C2 ∧ lModule T₂ 1 = ⊥ ∧ lModule T₂ 2 = q.1.2.1 } = 4 := by
      simp only [m3C2_def, m3_p2_eq,
        natCard_subsets_lModule_fst_eq_bot_snd_eq_isAtom m3_ne_12 q.1.2.2, ZMod.card 3]; norm_num
    rw [h1, h2, sq]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  rw [show Nat.card PairNe = 12 by
    dsimp only [PairNe, Atom]; rw [natCard_isAtom_pair_ne, ZMod.card 3]; norm_num]

/-- In `M_2(F_3)`, `C(X(X - 1)) ∪ C((X - 1)(X - 2))` contains
`2 * 4051 * 16 + 12 * 4^2 = 129824` core subsets that are not purely core
(`Example \ref{M_2(3) SQD example}`). -/
theorem m2_3_sqd_natCard_core_not_purelyCore :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
      S ⊆ m3CSQD ∧ IsCore S ∧ ¬ IsPurelyCore S } = 2 * 4051 * 16 + 12 * 4 ^ 2 := by
  let g :
      ({ p : { T₁ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // T₁ ⊆ m3C1 } ×
          { T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // T₂ ⊆ m3C2 } //
          IsCore p.1.1 ∧ ¬ IsCore p.2.1 ∧ IsCore (p.1.1 ∪ p.2.1) } ⊕
       { p : { T₁ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // T₁ ⊆ m3C1 } ×
          { T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // T₂ ⊆ m3C2 } //
          ¬ IsCore p.1.1 ∧ IsCore p.2.1 ∧ IsCore (p.1.1 ∪ p.2.1) }) ⊕
       { p : { T₁ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // T₁ ⊆ m3C1 } ×
          { T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // T₂ ⊆ m3C2 } //
          ¬ IsCore p.1.1 ∧ ¬ IsCore p.2.1 ∧ IsCore (p.1.1 ∪ p.2.1) } →
      { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
        S ⊆ m3CSQD ∧ IsCore S ∧ ¬ IsPurelyCore S } :=
    Sum.elim
      (Sum.elim
        (fun ⟨⟨⟨T₁, h1⟩, ⟨T₂, h2⟩⟩, _, hnc2, hc⟩ =>
          ⟨T₁ ∪ T₂, sqd_union_subset h1 h2,
            hc, fun hpc => hnc2 ((isPurelyCore_sqd_union_iff h1 h2).mp hpc).2⟩)
        (fun ⟨⟨⟨T₁, h1⟩, ⟨T₂, h2⟩⟩, hnc1, _, hc⟩ =>
          ⟨T₁ ∪ T₂, sqd_union_subset h1 h2,
            hc, fun hpc => hnc1 ((isPurelyCore_sqd_union_iff h1 h2).mp hpc).1⟩))
      (fun ⟨⟨⟨T₁, h1⟩, ⟨T₂, h2⟩⟩, hnc1, _, hc⟩ =>
        ⟨T₁ ∪ T₂, sqd_union_subset h1 h2,
          hc, fun hpc => hnc1 ((isPurelyCore_sqd_union_iff h1 h2).mp hpc).1⟩)
  have hg : Function.Bijective g := by
    refine ⟨?_, ?_⟩
    · intro x y heq
      rcases x with (⟨⟨⟨T₁, h1⟩, ⟨T₂, h2⟩⟩, hx1, hx2, _⟩ |
          ⟨⟨⟨T₁, h1⟩, ⟨T₂, h2⟩⟩, hx1, hx2, _⟩) | ⟨⟨⟨T₁, h1⟩, ⟨T₂, h2⟩⟩, hx1, hx2, _⟩ <;>
        rcases y with (⟨⟨⟨T₁', h1'⟩, ⟨T₂', h2'⟩⟩, hy1, hy2, _⟩ |
            ⟨⟨⟨T₁', h1'⟩, ⟨T₂', h2'⟩⟩, hy1, hy2, _⟩) |
          ⟨⟨⟨T₁', h1'⟩, ⟨T₂', h2'⟩⟩, hy1, hy2, _⟩ <;>
        obtain ⟨rfl, rfl⟩ := sqd_union_eq_inj h1 h1' h2 h2' (congrArg Subtype.val heq) <;>
        first | rfl | exact absurd hx1 hy1 | exact absurd hy1 hx1 | exact absurd hx2 hy2 |
          exact absurd hy2 hx2
    · rintro ⟨S, hS, hcore, hnpc⟩
      have hdeq := sqd_decomp_eq hS
      have h1 : S ∩ m3C1 ⊆ m3C1 := Set.inter_subset_right
      have h2 : S ∩ m3C2 ⊆ m3C2 := Set.inter_subset_right
      have hcore' : IsCore ((S ∩ m3C1) ∪ (S ∩ m3C2)) := hdeq ▸ hcore
      have hnot : ¬ (IsCore (S ∩ m3C1) ∧ IsCore (S ∩ m3C2)) := fun hc =>
        hnpc (hdeq ▸ (isPurelyCore_sqd_union_iff h1 h2).mpr hc)
      by_cases hc1 : IsCore (S ∩ m3C1)
      · exact ⟨.inl (.inl ⟨(⟨_, h1⟩, ⟨_, h2⟩), hc1, fun hc2 => hnot ⟨hc1, hc2⟩, hcore'⟩),
          Subtype.ext hdeq.symm⟩
      · by_cases hc2 : IsCore (S ∩ m3C2)
        · exact ⟨.inl (.inr ⟨(⟨_, h1⟩, ⟨_, h2⟩), hc1, hc2, hcore'⟩), Subtype.ext hdeq.symm⟩
        · exact ⟨.inr ⟨(⟨_, h1⟩, ⟨_, h2⟩), hc1, hc2, hcore'⟩, Subtype.ext hdeq.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_sum, Nat.card_sum,
    m2_3_sqd_case1_natCard, m2_3_sqd_case2_natCard, m2_3_sqd_case3_natCard]

end SQDExample

section MixHelpers

private lemma mix_union_subset {S₀ T₁ T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))}
    (h0 : S₀ ⊆ m3C0) (h1 : T₁ ⊆ m3C1) (h2 : T₂ ⊆ m3C2) : S₀ ∪ (T₁ ∪ T₂) ⊆ m3CMix := by
  rw [m3CMix_def]
  exact Set.union_subset
    (h0.trans (Set.subset_union_left.trans Set.subset_union_left))
    (Set.union_subset (h1.trans (Set.subset_union_right.trans Set.subset_union_left))
      (h2.trans Set.subset_union_right))

private lemma mix_union_inter_c0 {S₀ T₁ T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))}
    (h0 : S₀ ⊆ m3C0) (h1 : T₁ ⊆ m3C1) (h2 : T₂ ⊆ m3C2) :
    (S₀ ∪ (T₁ ∪ T₂)) ∩ m3C0 = S₀ := by
  ext A; refine ⟨?_, fun h => ⟨.inl h, h0 h⟩⟩
  rintro ⟨hA | hA | hA, h⟩
  · exact hA
  · exact absurd h (Set.disjoint_right.mp disjoint_m3C0_m3C1 (h1 hA))
  · exact absurd h (Set.disjoint_right.mp disjoint_m3C0_m3C2 (h2 hA))

private lemma mix_union_inter_c1 {S₀ T₁ T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))}
    (h0 : S₀ ⊆ m3C0) (h1 : T₁ ⊆ m3C1) (h2 : T₂ ⊆ m3C2) :
    (S₀ ∪ (T₁ ∪ T₂)) ∩ m3C1 = T₁ := by
  ext A; refine ⟨?_, fun h => ⟨.inr (.inl h), h1 h⟩⟩
  rintro ⟨hA | hA | hA, h⟩
  · exact absurd h (Set.disjoint_left.mp disjoint_m3C0_m3C1 (h0 hA))
  · exact hA
  · exact absurd h (Set.disjoint_right.mp disjoint_m3C1_m3C2 (h2 hA))

private lemma mix_union_inter_c2 {S₀ T₁ T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))}
    (h0 : S₀ ⊆ m3C0) (h1 : T₁ ⊆ m3C1) (h2 : T₂ ⊆ m3C2) :
    (S₀ ∪ (T₁ ∪ T₂)) ∩ m3C2 = T₂ := by
  ext A; refine ⟨?_, fun h => ⟨.inr (.inr h), h2 h⟩⟩
  rintro ⟨hA | hA | hA, h⟩
  · exact absurd h (Set.disjoint_left.mp disjoint_m3C0_m3C2 (h0 hA))
  · exact absurd h (Set.disjoint_left.mp disjoint_m3C1_m3C2 (h1 hA))
  · exact hA

private lemma mix_decomp_eq {S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))} (hS : S ⊆ m3CMix) :
    S = (S ∩ m3C0) ∪ ((S ∩ m3C1) ∪ (S ∩ m3C2)) := by
  rw [← Set.inter_union_distrib_left, ← Set.inter_union_distrib_left, ← Set.union_assoc,
    ← m3CMix_def, Set.inter_eq_left.mpr hS]

private lemma mix_union_eq_inj {S₀ S₀' T₁ T₁' T₂ T₂' : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))}
    (h0 : S₀ ⊆ m3C0) (h0' : S₀' ⊆ m3C0) (h1 : T₁ ⊆ m3C1) (h1' : T₁' ⊆ m3C1)
    (h2 : T₂ ⊆ m3C2) (h2' : T₂' ⊆ m3C2) (heq : S₀ ∪ (T₁ ∪ T₂) = S₀' ∪ (T₁' ∪ T₂')) :
    S₀ = S₀' ∧ T₁ = T₁' ∧ T₂ = T₂' := by
  refine ⟨?_, ?_, ?_⟩
  · have hi := congrArg (· ∩ m3C0) heq
    rwa [mix_union_inter_c0 h0 h1 h2, mix_union_inter_c0 h0' h1' h2'] at hi
  · have hi := congrArg (· ∩ m3C1) heq
    rwa [mix_union_inter_c1 h0 h1 h2, mix_union_inter_c1 h0' h1' h2'] at hi
  · have hi := congrArg (· ∩ m3C2) heq
    rwa [mix_union_inter_c2 h0 h1 h2, mix_union_inter_c2 h0' h1' h2'] at hi

private lemma isPurelyCore_mix_union_iff {S₀ T₁ T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))}
    (h0 : S₀ ⊆ m3C0) (h1 : T₁ ⊆ m3C1) (h2 : T₂ ⊆ m3C2) :
    IsPurelyCore (S₀ ∪ (T₁ ∪ T₂)) ↔ IsCore S₀ ∧ IsCore T₁ ∧ IsCore T₂ := by
  have hi0 := mix_union_inter_c0 h0 h1 h2
  have hi1 := mix_union_inter_c1 h0 h1 h2
  have hi2 := mix_union_inter_c2 h0 h1 h2
  constructor
  · intro hpc
    rw [isPurelyCore_def] at hpc
    exact ⟨hi0 ▸ (m3C0_def ▸ hpc (X ^ 2)), hi1 ▸ (m3C1_def ▸ hpc (X * (X - 1))),
      hi2 ▸ (m3C2_def ▸ hpc ((X - 1) * (X - 2)))⟩
  · rintro ⟨hc0, hc1, hc2⟩
    rw [isPurelyCore_def]; intro m
    by_cases hm0 : m = X ^ 2
    · subst hm0; rw [← m3C0_def, hi0]; exact hc0
    · by_cases hm1 : m = X * (X - 1)
      · subst hm1; rw [← m3C1_def, hi1]; exact hc1
      · by_cases hm2 : m = (X - 1) * (X - 2)
        · subst hm2; rw [← m3C2_def, hi2]; exact hc2
        · have hempty : (S₀ ∪ (T₁ ∪ T₂)) ∩ minpolyClass (ZMod 3) m = ∅ := by
            ext A; simp only [Set.mem_inter_iff, Set.mem_union, mem_minpolyClass_iff,
              Set.mem_empty_iff_false, iff_false, not_and]
            rintro (hA | hA | hA) hAm
            · exact hm0 (hAm.symm.trans (mem_minpolyClass_iff.mp (h0 hA)))
            · exact hm1 (hAm.symm.trans (mem_minpolyClass_iff.mp (h1 hA)))
            · exact hm2 (hAm.symm.trans (mem_minpolyClass_iff.mp (h2 hA)))
          rw [hempty]; exact isCore_empty

private lemma phiPoly_mix_s0_t2 {S₀ T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))}
    (h0 : S₀ ⊆ m3C0) (h0ne : S₀.Nonempty) (h2 : T₂ ⊆ m3C2) (h2ne : T₂.Nonempty) :
    phiPoly (ZMod 3) (S₀ ∪ T₂) = X ^ 2 * ((X - C 1) * (X - C 2)) := by
  have hm4 : ((X : (ZMod 3)[X]) ^ 2 * ((X - C 1) * (X - C 2))).Monic :=
    (monic_X.pow 2).mul ((monic_X_sub_C 1).mul (monic_X_sub_C 2))
  apply Polynomial.eq_of_monic_of_associated (phiPoly_monic _) hm4
  rw [← dvd_dvd_iff_associated]
  refine ⟨phiPoly_dvd_iff.mpr fun A hA => ?_, ?_⟩
  · rcases hA with hA | hA
    · rw [mem_minpolyClass_iff.mp (subset_m3C0_eq.mp h0 hA)]; exact dvd_mul_right _ _
    · rw [mem_minpolyClass_iff.mp (subset_m3C2_eq.mp h2 hA)]; exact dvd_mul_left _ _
  · obtain ⟨A₀, hA₀⟩ := h0ne; obtain ⟨A₂, hA₂⟩ := h2ne
    have hd0 : (X : (ZMod 3)[X]) ^ 2 ∣ phiPoly (ZMod 3) (S₀ ∪ T₂) := by
      simpa [mem_minpolyClass_iff.mp (subset_m3C0_eq.mp h0 hA₀)] using
        minpoly_dvd_phiPoly (S := S₀ ∪ T₂) (Set.mem_union_left T₂ hA₀)
    have hd2 : ((X : (ZMod 3)[X]) - C 1) * (X - C 2) ∣ phiPoly (ZMod 3) (S₀ ∪ T₂) := by
      simpa [mem_minpolyClass_iff.mp (subset_m3C2_eq.mp h2 hA₂)] using
        minpoly_dvd_phiPoly (S := S₀ ∪ T₂) (Set.mem_union_right S₀ hA₂)
    have hcop : IsCoprime ((X : (ZMod 3)[X]) ^ 2) ((X - C 1) * (X - C 2)) := by
      have h1 : IsCoprime (X - C (0 : ZMod 3)) ((X - C 1) * (X - C 2)) :=
        (isCoprime_X_sub_C m3_ne_01).mul_right (isCoprime_X_sub_C m3_ne_02)
      rw [C_0, sub_zero] at h1; exact h1.pow_left
    exact hcop.mul_dvd hd0 hd2

private lemma phiPoly_mix_all {S₀ T₁ T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))}
    (h0 : S₀ ⊆ m3C0) (h0ne : S₀.Nonempty) (h1 : T₁ ⊆ m3C1)
    (h2 : T₂ ⊆ m3C2) (h2ne : T₂.Nonempty) :
    phiPoly (ZMod 3) (S₀ ∪ (T₁ ∪ T₂)) = X ^ 2 * ((X - C 1) * (X - C 2)) := by
  have hm4 : ((X : (ZMod 3)[X]) ^ 2 * ((X - C 1) * (X - C 2))).Monic :=
    (monic_X.pow 2).mul ((monic_X_sub_C 1).mul (monic_X_sub_C 2))
  apply Polynomial.eq_of_monic_of_associated (phiPoly_monic _) hm4
  rw [← dvd_dvd_iff_associated]
  refine ⟨phiPoly_dvd_iff.mpr fun A hA => ?_, ?_⟩
  · rcases hA with hA | hA | hA
    · rw [mem_minpolyClass_iff.mp (subset_m3C0_eq.mp h0 hA)]; exact dvd_mul_right _ _
    · rw [mem_minpolyClass_iff.mp (subset_m3C1_eq.mp h1 hA), C_0, sub_zero]
      exact ⟨X * (X - C 2), by ring⟩
    · rw [mem_minpolyClass_iff.mp (subset_m3C2_eq.mp h2 hA)]; exact dvd_mul_left _ _
  · obtain ⟨A₀, hA₀⟩ := h0ne; obtain ⟨A₂, hA₂⟩ := h2ne
    have hd0 : (X : (ZMod 3)[X]) ^ 2 ∣ phiPoly (ZMod 3) (S₀ ∪ (T₁ ∪ T₂)) := by
      simpa [mem_minpolyClass_iff.mp (subset_m3C0_eq.mp h0 hA₀)] using
        minpoly_dvd_phiPoly (S := S₀ ∪ (T₁ ∪ T₂)) (.inl hA₀)
    have hd2 : ((X : (ZMod 3)[X]) - C 1) * (X - C 2) ∣ phiPoly (ZMod 3) (S₀ ∪ (T₁ ∪ T₂)) := by
      simpa [mem_minpolyClass_iff.mp (subset_m3C2_eq.mp h2 hA₂)] using
        minpoly_dvd_phiPoly (S := S₀ ∪ (T₁ ∪ T₂)) (.inr (.inr hA₂))
    have hcop : IsCoprime ((X : (ZMod 3)[X]) ^ 2) ((X - C 1) * (X - C 2)) := by
      have h1 : IsCoprime (X - C (0 : ZMod 3)) ((X - C 1) * (X - C 2)) :=
        (isCoprime_X_sub_C m3_ne_01).mul_right (isCoprime_X_sub_C m3_ne_02)
      rw [C_0, sub_zero] at h1; exact h1.pow_left
    exact hcop.mul_dvd hd0 hd2

private lemma phiPoly_mix_s0_t1 {S₀ T₁ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))}
    (h0 : S₀ ⊆ m3C0) (h0ne : S₀.Nonempty) (h1 : T₁ ⊆ m3C1) (h1ne : T₁.Nonempty) :
    phiPoly (ZMod 3) (S₀ ∪ T₁) = X ^ 2 * (X - C 1) := by
  have hm3 : ((X : (ZMod 3)[X]) ^ 2 * (X - C 1)).Monic :=
    (monic_X.pow 2).mul (monic_X_sub_C 1)
  apply Polynomial.eq_of_monic_of_associated (phiPoly_monic _) hm3
  rw [← dvd_dvd_iff_associated]
  refine ⟨phiPoly_dvd_iff.mpr fun A hA => ?_, ?_⟩
  · rcases hA with hA | hA
    · rw [mem_minpolyClass_iff.mp (subset_m3C0_eq.mp h0 hA)]; exact dvd_mul_right _ _
    · rw [mem_minpolyClass_iff.mp (subset_m3C1_eq.mp h1 hA), C_0, sub_zero, sq, mul_assoc]
      exact dvd_mul_left _ _
  · obtain ⟨A₀, hA₀⟩ := h0ne; obtain ⟨A₁, hA₁⟩ := h1ne
    have hd0 : (X : (ZMod 3)[X]) ^ 2 ∣ phiPoly (ZMod 3) (S₀ ∪ T₁) := by
      simpa [mem_minpolyClass_iff.mp (subset_m3C0_eq.mp h0 hA₀)] using
        minpoly_dvd_phiPoly (S := S₀ ∪ T₁) (Set.mem_union_left T₁ hA₀)
    have hd1 : (X : (ZMod 3)[X]) - C 1 ∣ phiPoly (ZMod 3) (S₀ ∪ T₁) := by
      have hm := minpoly_dvd_phiPoly (S := S₀ ∪ T₁) (Set.mem_union_right S₀ hA₁)
      rw [mem_minpolyClass_iff.mp (subset_m3C1_eq.mp h1 hA₁)] at hm
      exact (dvd_mul_left _ _).trans hm
    have hcop : IsCoprime ((X : (ZMod 3)[X]) ^ 2) (X - C 1) := by
      have hc := isCoprime_X_sub_C m3_ne_01; rw [C_0, sub_zero] at hc; exact hc.pow_left
    exact hcop.mul_dvd hd0 hd1

private lemma deg_mix_4 : ((X : (ZMod 3)[X]) ^ 2 * ((X - C 1) * (X - C 2))).natDegree = 4 := by
  rw [natDegree_mul (pow_ne_zero 2 X_ne_zero)
      ((monic_X_sub_C 1).mul (monic_X_sub_C 2)).ne_zero, natDegree_X_pow, deg_sqd_pair]

private lemma deg_mix_3 (a : ZMod 3) : ((X : (ZMod 3)[X]) ^ 2 * (X - C a)).natDegree = 3 := by
  rw [natDegree_mul (pow_ne_zero 2 X_ne_zero) (monic_X_sub_C a).ne_zero, natDegree_X_pow,
    natDegree_X_sub_C]

private lemma lModule_c2_fst_eq_bot_of_isCore_mix
    {S₀ T₁ T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))}
    (h0 : S₀ ⊆ m3C0) (h0ne : S₀.Nonempty) (h1 : T₁ ⊆ m3C1) (h2 : T₂ ⊆ m3C2) (h2ne : T₂.Nonempty)
    (hcore : IsCore (S₀ ∪ (T₁ ∪ T₂))) : lModule T₂ 1 = ⊥ := by
  have hphi := phiPoly_mix_all h0 h0ne h1 h2 h2ne
  refine lModule_eq_bot_of_core_poly hcore ((monic_X.pow 2).mul (monic_X_sub_C 1))
    (by rw [hphi, deg_mix_4, deg_mix_3]; omega) fun α hα => ?_
  rw [nullIdeal_union, nullIdeal_union, Ideal.mem_inf, Ideal.mem_inf]
  refine ⟨C_mul_scalarPoly_mem_nullIdeal_of_dvd (subset_m3C0_eq.mp h0) (dvd_mul_right _ _) α,
    C_mul_scalarPoly_mem_nullIdeal_of_dvd (subset_m3C1_eq.mp h1)
      (by rw [C_0, sub_zero, sq, mul_assoc]; exact dvd_mul_left _ _) α,
    C_mul_scalarPoly_mem_nullIdeal_of_lModule hα (dvd_mul_left _ _)⟩

private lemma mix_case1_isCore_iff {S₀ T₁ T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))}
    (h0 : S₀ ⊆ m3C0) (hc0 : IsCore S₀) (h0ne : S₀.Nonempty)
    (h1 : T₁ ⊆ m3C1) (hc1 : IsCore T₁) (h2 : T₂ ⊆ m3C2) (hnc2 : ¬ IsCore T₂) :
    IsCore (S₀ ∪ (T₁ ∪ T₂)) ↔ T₁.Nonempty ∧ lModule T₂ 1 = ⊥ ∧ lModule T₂ 2 ≠ ⊥ := by
  have h2ne := nonempty_of_not_isCore hnc2
  have h0' := subset_m3C0_eq.mp h0; have h1' := subset_m3C1_eq.mp h1
  have h2' := subset_m3C2_eq.mp h2
  constructor
  · intro hcore
    have h1ne : T₁.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty; subst hempty; rw [Set.empty_union] at hcore
      have hphi := phiPoly_mix_s0_t2 h0 h0ne h2 h2ne
      obtain ⟨g, hg, hg1⟩ := (not_isCore_iff_exists_natDegree_eq_one
        ((monic_X_sub_C 1).mul (monic_X_sub_C 2)) (deg_sqd_pair 1 2) h2' h2ne).mp hnc2
      have hg0 : g ≠ 0 := fun h => by simp [h] at hg1
      have hcomm : g * scalarPoly (Fin 2) ((X : (ZMod 3)[X]) ^ 2) =
          scalarPoly (Fin 2) (X ^ 2) * g := (commute_scalarPoly (Fin 2) (X ^ 2) g).eq.symm
      have hf_mem : g * scalarPoly (Fin 2) ((X : (ZMod 3)[X]) ^ 2) ∈ nullIdeal (S₀ ∪ T₂) := by
        rw [nullIdeal_union, Ideal.mem_inf]
        refine ⟨(nullIdeal S₀).smul_mem g ?_, ?_⟩
        · rw [← phiPoly_eq_of_subset_minpolyClass (monic_X.pow 2) h0' h0ne]
          exact scalarPoly_phiPoly_mem_nullIdeal S₀
        · rw [hcomm]; exact (nullIdeal T₂).smul_mem _ hg
      have hm2 : (scalarPoly (Fin 2) ((X : (ZMod 3)[X]) ^ 2)).Monic :=
        scalarPoly_monic (Fin 2) (monic_X.pow 2)
      have hf0 : g * scalarPoly (Fin 2) ((X : (ZMod 3)[X]) ^ 2) ≠ 0 := fun h =>
        hg0 (hm2.isRegular.right (h.trans (zero_mul _).symm))
      have hfdeg : (g * scalarPoly (Fin 2) ((X : (ZMod 3)[X]) ^ 2)).natDegree = 3 := by
        rw [hcomm, hm2.natDegree_mul' hg0, scalarPoly_natDegree, natDegree_X_pow, hg1]
      have hge := (isCore_iff_forall_natDegree_ge (S₀ ∪ T₂)).mp hcore _ hf_mem hf0
      rw [hphi, deg_mix_4, hfdeg] at hge; omega
    have hL1 := lModule_c2_fst_eq_bot_of_isCore_mix h0 h0ne h1 h2 h2ne hcore
    exact ⟨h1ne, hL1, fun h => hnc2 ((isCore_iff_lModule_eq_bot_of_isSQD m3_ne_12 h2' h2ne).mpr
      ⟨hL1, h⟩)⟩
  · rintro ⟨h1ne, hL1, _⟩
    refine isCore_of_dvd_and_phiPoly_dvd
      ((monic_X.pow 2).mul ((monic_X_sub_C 1).mul (monic_X_sub_C 2)))
      (fun f hf => ?_) fun A hA => ?_
    · rw [nullIdeal_union, nullIdeal_union, Ideal.mem_inf, Ideal.mem_inf] at hf
      have hd0 : scalarPoly (Fin 2) ((X : (ZMod 3)[X]) ^ 2) ∣ f := by
        rw [← phiPoly_eq_of_subset_minpolyClass (monic_X.pow 2) h0' h0ne]
        exact scalarPoly_phiPoly_dvd_of_subset_of_isCore Set.Subset.rfl hc0 hf.1
      have hd1' : scalarPoly (Fin 2) ((X - C (0 : ZMod 3)) * (X - C 1)) ∣ f := by
        rw [← phiPoly_eq_of_subset_minpolyClass ((monic_X_sub_C 0).mul (monic_X_sub_C 1)) h1'
          h1ne]
        exact scalarPoly_phiPoly_dvd_of_subset_of_isCore Set.Subset.rfl hc1 hf.2.1
      have hd1 : scalarPoly (Fin 2) (X - C (1 : ZMod 3)) ∣ f :=
        dvd_trans ⟨scalarPoly (Fin 2) (X - C 0),
          by rw [← scalarPoly_mul, mul_comm]⟩ hd1'
      have hd2 := scalarPoly_X_sub_snd_dvd_of_lModule_eq_bot m3_ne_12 h2' hL1 hf.2.2
      have hcop12 := isCoprime_X_sub_C m3_ne_12
      have hcop012 : IsCoprime ((X : (ZMod 3)[X]) ^ 2) ((X - C 1) * (X - C 2)) := by
        have hc := (isCoprime_X_sub_C m3_ne_01).mul_right (isCoprime_X_sub_C m3_ne_02)
        rw [C_0, sub_zero] at hc; exact hc.pow_left
      exact scalarPoly_mul_dvd_of_isCoprime hcop012 hd0
        (scalarPoly_mul_dvd_of_isCoprime hcop12 hd1 hd2)
    · rcases hA with hA | hA | hA
      · rw [mem_minpolyClass_iff.mp (h0' hA)]; exact dvd_mul_right _ _
      · rw [mem_minpolyClass_iff.mp (h1' hA), C_0, sub_zero]; exact ⟨X * (X - C 2), by ring⟩
      · rw [mem_minpolyClass_iff.mp (h2' hA)]; exact dvd_mul_left _ _

private lemma mix_case2_empty_isCore_iff {S₀ T₁ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))}
    (h0 : S₀ ⊆ m3C0) (hc0 : IsCore S₀) (h0ne : S₀.Nonempty)
    (h1 : T₁ ⊆ m3C1) (hnc1 : ¬ IsCore T₁) :
    IsCore (S₀ ∪ (T₁ ∪ ∅)) ↔ lModule T₁ 0 = ⊥ ∧ lModule T₁ 1 ≠ ⊥ := by
  rw [Set.union_empty]
  have h1ne := nonempty_of_not_isCore hnc1
  have h0' := subset_m3C0_eq.mp h0; have h1' := subset_m3C1_eq.mp h1
  constructor
  · intro hcore
    have hphi := phiPoly_mix_s0_t1 h0 h0ne h1 h1ne
    have hL0 : lModule T₁ 0 = ⊥ := by
      refine lModule_eq_bot_of_core_poly hcore (monic_X.pow 2)
        (by rw [hphi, deg_mix_3, natDegree_X_pow]; omega) fun α hα => ?_
      rw [nullIdeal_union, Ideal.mem_inf]
      exact ⟨C_mul_scalarPoly_mem_nullIdeal_of_dvd h0' dvd_rfl α,
        C_mul_scalarPoly_mem_nullIdeal_of_lModule hα
          (by rw [C_0, sub_zero, sq]; exact dvd_mul_left _ _)⟩
    exact ⟨hL0, fun h => hnc1
      ((isCore_iff_lModule_eq_bot_of_isSQD m3_ne_01 h1' h1ne).mpr ⟨hL0, h⟩)⟩
  · rintro ⟨hL0, _⟩
    refine isCore_of_dvd_and_phiPoly_dvd ((monic_X.pow 2).mul (monic_X_sub_C 1))
      (fun f hf => ?_) fun A hA => ?_
    · rw [nullIdeal_union, Ideal.mem_inf] at hf
      have hd0 : scalarPoly (Fin 2) ((X : (ZMod 3)[X]) ^ 2) ∣ f := by
        rw [← phiPoly_eq_of_subset_minpolyClass (monic_X.pow 2) h0' h0ne]
        exact scalarPoly_phiPoly_dvd_of_subset_of_isCore Set.Subset.rfl hc0 hf.1
      have hd1 := scalarPoly_X_sub_snd_dvd_of_lModule_eq_bot m3_ne_01 h1' hL0 hf.2
      have hcop : IsCoprime ((X : (ZMod 3)[X]) ^ 2) (X - C 1) := by
        have hc := isCoprime_X_sub_C m3_ne_01; rw [C_0, sub_zero] at hc; exact hc.pow_left
      exact scalarPoly_mul_dvd_of_isCoprime hcop hd0 hd1
    · rcases hA with hA | hA
      · rw [mem_minpolyClass_iff.mp (h0' hA)]; exact dvd_mul_right _ _
      · rw [mem_minpolyClass_iff.mp (h1' hA), C_0, sub_zero, sq, mul_assoc]
        exact dvd_mul_left _ _

private lemma mix_case2_nonempty_isCore {S₀ T₁ T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))}
    (h0 : S₀ ⊆ m3C0) (hc0 : IsCore S₀) (h0ne : S₀.Nonempty) (h1 : T₁ ⊆ m3C1)
    (h2 : T₂ ⊆ m3C2) (hc2 : IsCore T₂) (h2ne : T₂.Nonempty) :
    IsCore (S₀ ∪ (T₁ ∪ T₂)) := by
  have h0' := subset_m3C0_eq.mp h0; have h1' := subset_m3C1_eq.mp h1
  have h2' := subset_m3C2_eq.mp h2
  refine isCore_of_dvd_and_phiPoly_dvd
    ((monic_X.pow 2).mul ((monic_X_sub_C 1).mul (monic_X_sub_C 2)))
    (fun f hf => ?_) fun A hA => ?_
  · rw [nullIdeal_union, nullIdeal_union, Ideal.mem_inf, Ideal.mem_inf] at hf
    have hd0 : scalarPoly (Fin 2) ((X : (ZMod 3)[X]) ^ 2) ∣ f := by
      rw [← phiPoly_eq_of_subset_minpolyClass (monic_X.pow 2) h0' h0ne]
      exact scalarPoly_phiPoly_dvd_of_subset_of_isCore Set.Subset.rfl hc0 hf.1
    have hd2 : scalarPoly (Fin 2) ((X - C (1 : ZMod 3)) * (X - C 2)) ∣ f := by
      rw [← phiPoly_eq_of_subset_minpolyClass ((monic_X_sub_C 1).mul (monic_X_sub_C 2)) h2' h2ne]
      exact scalarPoly_phiPoly_dvd_of_subset_of_isCore Set.Subset.rfl hc2 hf.2.2
    have hcop : IsCoprime ((X : (ZMod 3)[X]) ^ 2) ((X - C 1) * (X - C 2)) := by
      have hc := (isCoprime_X_sub_C m3_ne_01).mul_right (isCoprime_X_sub_C m3_ne_02)
      rw [C_0, sub_zero] at hc; exact hc.pow_left
    exact scalarPoly_mul_dvd_of_isCoprime hcop hd0 hd2
  · rcases hA with hA | hA | hA
    · rw [mem_minpolyClass_iff.mp (h0' hA)]; exact dvd_mul_right _ _
    · rw [mem_minpolyClass_iff.mp (h1' hA), C_0, sub_zero]; exact ⟨X * (X - C 2), by ring⟩
    · rw [mem_minpolyClass_iff.mp (h2' hA)]; exact dvd_mul_left _ _

private lemma mix_case3_isCore_iff {S₀ T₁ T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))}
    (h0 : S₀ ⊆ m3C0) (hc0 : IsCore S₀) (h0ne : S₀.Nonempty)
    (h1 : T₁ ⊆ m3C1) (hnc1 : ¬ IsCore T₁) (h2 : T₂ ⊆ m3C2) (hnc2 : ¬ IsCore T₂) :
    IsCore (S₀ ∪ (T₁ ∪ T₂)) ↔ lModule T₂ 1 = ⊥ ∧ lModule T₂ 2 ≠ ⊥ ∧
      (lModule T₁ 0 = ⊥ ∨ (lModule T₁ 0 ≠ ⊥ ∧ lModule T₁ 0 ≠ lModule T₂ 2)) := by
  have h1ne := nonempty_of_not_isCore hnc1; have h2ne := nonempty_of_not_isCore hnc2
  have h0' := subset_m3C0_eq.mp h0; have h1' := subset_m3C1_eq.mp h1
  have h2' := subset_m3C2_eq.mp h2
  have hphi := phiPoly_mix_all h0 h0ne h1 h2 h2ne
  constructor
  · intro hcore
    have hT₂b := lModule_c2_fst_eq_bot_of_isCore_mix h0 h0ne h1 h2 h2ne hcore
    have hT₂c : lModule T₂ 2 ≠ ⊥ := fun h =>
      hnc2 ((isCore_iff_lModule_eq_bot_of_isSQD m3_ne_12 h2' h2ne).mpr ⟨hT₂b, h⟩)
    refine ⟨hT₂b, hT₂c, ?_⟩
    by_cases hT₁a : lModule T₁ 0 = ⊥
    · exact .inl hT₁a
    · refine .inr ⟨hT₁a, fun heq => ?_⟩
      obtain ⟨α, hα, hα0⟩ := (Submodule.ne_bot_iff _).mp hT₂c
      have hα1 : α ∈ lModule T₁ 0 := heq ▸ hα
      have hm3 : ((X : (ZMod 3)[X]) ^ 2 * (X - C 2)).Monic :=
        (monic_X.pow 2).mul (monic_X_sub_C 2)
      have hf_mem : C α * scalarPoly (Fin 2) ((X : (ZMod 3)[X]) ^ 2 * (X - C 2)) ∈
          nullIdeal (S₀ ∪ (T₁ ∪ T₂)) := by
        rw [nullIdeal_union, nullIdeal_union, Ideal.mem_inf, Ideal.mem_inf]
        exact ⟨C_mul_scalarPoly_mem_nullIdeal_of_dvd h0' (dvd_mul_right _ _) α,
          C_mul_scalarPoly_mem_nullIdeal_of_lModule hα1
            (by rw [C_0, sub_zero, sq, mul_assoc]; exact dvd_mul_right _ _),
          C_mul_scalarPoly_mem_nullIdeal_of_lModule hα (dvd_mul_left _ _)⟩
      obtain ⟨hf0, hfdeg⟩ := natDegree_C_mul_scalarPoly (n := Fin 2) hα0 hm3
      have hge := (isCore_iff_forall_natDegree_ge (S₀ ∪ (T₁ ∪ T₂))).mp hcore _ hf_mem hf0
      rw [hphi, deg_mix_4, hfdeg, deg_mix_3] at hge; omega
  · rintro ⟨hT₂b, hT₂c, hbranch⟩
    have hAt2 := isAtom_lModule_of_ne_bot rfl (.inr rfl) h2' h2ne hT₂c
    have hinf : lModule T₁ 0 ⊓ lModule T₂ 2 = ⊥ := by
      rcases hbranch with hbot | ⟨hT₁a, hne⟩
      · rw [hbot, bot_inf_eq]
      · have hAt1 := isAtom_lModule_of_ne_bot rfl (.inl rfl) h1' h1ne hT₁a
        rcases hAt1.le_iff.mp (inf_le_left : lModule T₁ 0 ⊓ lModule T₂ 2 ≤ lModule T₁ 0) with
          h | h
        · exact h
        · exact absurd ((hAt2.le_iff.mp (h ▸ inf_le_right)).resolve_left hAt1.1) hne
    by_contra hnc
    rw [isCore_iff_forall_natDegree_ge, hphi, deg_mix_4] at hnc
    push Not at hnc
    obtain ⟨f, hf, hf0, hflt⟩ := hnc
    rw [nullIdeal_union, nullIdeal_union, Ideal.mem_inf, Ideal.mem_inf] at hf
    have hd0 : scalarPoly (Fin 2) ((X : (ZMod 3)[X]) ^ 2) ∣ f := by
      rw [← phiPoly_eq_of_subset_minpolyClass (monic_X.pow 2) h0' h0ne]
      exact scalarPoly_phiPoly_dvd_of_subset_of_isCore Set.Subset.rfl hc0 hf.1
    have hd2 := scalarPoly_X_sub_snd_dvd_of_lModule_eq_bot m3_ne_12 h2' hT₂b hf.2.2
    have hcop : IsCoprime ((X : (ZMod 3)[X]) ^ 2) (X - C 2) := by
      have hc := isCoprime_X_sub_C m3_ne_02; rw [C_0, sub_zero] at hc; exact hc.pow_left
    obtain ⟨q, hq⟩ := scalarPoly_mul_dvd_of_isCoprime hcop hd0 hd2
    have hq0 : q ≠ 0 := fun h => hf0 (by rw [hq, h, mul_zero])
    have hm3 : ((X : (ZMod 3)[X]) ^ 2 * (X - C 2)).Monic :=
      (monic_X.pow 2).mul (monic_X_sub_C 2)
    have hdeg_eq : f.natDegree = 3 + q.natDegree := by
      rw [hq, (scalarPoly_monic (Fin 2) hm3).natDegree_mul' hq0, scalarPoly_natDegree, deg_mix_3]
    have hq0_deg : q.natDegree = 0 := by omega
    let α := q.coeff 0
    have hq_eq : q = C α := Polynomial.eq_C_of_natDegree_eq_zero hq0_deg
    have hα0 : α ≠ 0 := fun h => hq0 (by rw [hq_eq, h, C_0])
    have hf_eq : f = C α * scalarPoly (Fin 2) ((X : (ZMod 3)[X]) ^ 2 * (X - C 2)) := by
      rw [hq, hq_eq]
      exact (commute_scalarPoly (Fin 2) ((X : (ZMod 3)[X]) ^ 2 * (X - C 2)) (C α)).eq
    have hα1 : α ∈ lModule T₁ 0 := mem_lModule_iff.mpr fun A hA => by
      have hev := mem_nullIdeal_iff.mp hf.2.1 A hA
      rw [hf_eq, eval_C_mul, eval_scalarPoly] at hev
      have hid : (X : (ZMod 3)[X]) ^ 2 * (X - C 2) = (X - C 1) * ((X - C 0) * (X - C 1)) - X := by
        rw [C_0, C_1, show C (2 : ZMod 3) = (2 : (ZMod 3)[X]) from map_ofNat C 2]
        ring
      have hmin : aeval A ((X - C (0 : ZMod 3)) * (X - C 1)) = 0 := by
        rw [← mem_minpolyClass_iff.mp (h1' hA), minpoly.aeval]
      rw [hid, map_sub, map_mul, hmin, mul_zero, zero_sub, aeval_X, mul_neg, neg_eq_zero] at hev
      rwa [zero_smul, sub_zero]
    have hα2 : α ∈ lModule T₂ 2 := mem_lModule_iff.mpr fun B hB => by
      have hev := mem_nullIdeal_iff.mp hf.2.2 B hB
      rw [hf_eq, eval_C_mul, eval_scalarPoly] at hev
      have hid : (X : (ZMod 3)[X]) ^ 2 * (X - C 2) =
          (X + C 1) * ((X - C 1) * (X - C 2)) + (X - C 2) := by
        rw [C_1, show C (2 : ZMod 3) = (2 : (ZMod 3)[X]) from map_ofNat C 2]; ring
      have hmin : aeval B ((X - C (1 : ZMod 3)) * (X - C 2)) = 0 := by
        rw [← mem_minpolyClass_iff.mp (h2' hB), minpoly.aeval]
      rw [hid, map_add, map_mul, hmin, mul_zero, zero_add, map_sub, aeval_X, aeval_C,
        Algebra.algebraMap_eq_smul_one] at hev
      exact hev
    exact hα0 (Ideal.mem_bot.mp (hinf ▸ Ideal.mem_inf.mpr ⟨hα1, hα2⟩))

end MixHelpers

section MixExample

/-- In `M_2(F_3)`, `C(X^2) ∪ C(X(X - 1)) ∪ C((X - 1)(X - 2))` contains `244 * 4052^2` purely
core subsets (`Example \ref{M_2(3) example}`). -/
theorem m2_3_mix_natCard_isPurelyCore :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // S ⊆ m3CMix ∧ IsPurelyCore S } =
      244 * 4052 ^ 2 := by
  let f : { S₀ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // S₀ ⊆ m3C0 ∧ IsCore S₀ } ×
        ({ T₁ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // T₁ ⊆ m3C1 ∧ IsCore T₁ } ×
          { T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // T₂ ⊆ m3C2 ∧ IsCore T₂ }) →
      { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // S ⊆ m3CMix ∧ IsPurelyCore S } :=
    fun ⟨⟨S₀, h0, hc0⟩, ⟨T₁, h1, hc1⟩, ⟨T₂, h2, hc2⟩⟩ =>
      ⟨S₀ ∪ (T₁ ∪ T₂), mix_union_subset h0 h1 h2,
        (isPurelyCore_mix_union_iff h0 h1 h2).mpr ⟨hc0, hc1, hc2⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨S₀, h0, _⟩, ⟨T₁, h1, _⟩, ⟨T₂, h2, _⟩⟩
        ⟨⟨S₀', h0', _⟩, ⟨T₁', h1', _⟩, ⟨T₂', h2', _⟩⟩ heq
      obtain ⟨rfl, rfl, rfl⟩ := mix_union_eq_inj h0 h0' h1 h1' h2 h2' (congrArg Subtype.val heq)
      rfl
    · rintro ⟨S, hS, hpc⟩
      have hdeq := mix_decomp_eq hS
      have hcs := (isPurelyCore_mix_union_iff Set.inter_subset_right
        Set.inter_subset_right Set.inter_subset_right).mp (hdeq ▸ hpc)
      exact ⟨(⟨S ∩ m3C0, Set.inter_subset_right, hcs.1⟩,
        ⟨S ∩ m3C1, Set.inter_subset_right, hcs.2.1⟩,
        ⟨S ∩ m3C2, Set.inter_subset_right, hcs.2.2⟩), Subtype.ext hdeq.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod, Nat.card_prod,
    m2_3_natCard_core_c0, m2_3_natCard_core_c1, m2_3_natCard_core_c2, sq]

/-- In `M_2(F_3)`, the `S_0 = ∅` contribution to core-not-purely-core subsets of `m3CMix` is
`2 * 4051 * 16 + 12 * 4^2 = 129824` (`Example \ref{M_2(3) example}`). -/
theorem m2_3_mix_natCard_core_not_purelyCore_empty :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
      S ⊆ m3CMix ∧ IsCore S ∧ ¬ IsPurelyCore S ∧ S ∩ m3C0 = ∅ } =
      2 * 4051 * 16 + 12 * 4 ^ 2 := by
  let e : { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
        S ⊆ m3CMix ∧ IsCore S ∧ ¬ IsPurelyCore S ∧ S ∩ m3C0 = ∅ } ≃
      { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
        S ⊆ m3CSQD ∧ IsCore S ∧ ¬ IsPurelyCore S } :=
    { toFun := fun ⟨S, hS, hcore, hnpc, hempty⟩ =>
        ⟨S, fun A hA => by
          rcases mem_m3CMix_iff.mp (hS hA) with h0 | h1 | h2
          · exact False.elim (by
              have : A ∈ (∅ : Set _) := hempty ▸ ⟨hA, h0⟩
              exact this)
          · exact mem_m3CSQD_iff.mpr (.inl h1)
          · exact mem_m3CSQD_iff.mpr (.inr h2), hcore, hnpc⟩
      invFun := fun ⟨S, hS, hcore, hnpc⟩ =>
        ⟨S, fun A hA => by
          rcases mem_m3CSQD_iff.mp (hS hA) with h1 | h2
          · exact mem_m3CMix_iff.mpr (.inr (.inl h1))
          · exact mem_m3CMix_iff.mpr (.inr (.inr h2)),
          hcore, hnpc, by
            ext A; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
            intro hA h0
            rcases mem_m3CSQD_iff.mp (hS hA) with h1 | h2
            · exact Set.disjoint_left.mp disjoint_m3C0_m3C1 h0 h1
            · exact Set.disjoint_left.mp disjoint_m3C0_m3C2 h0 h2⟩
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  rw [Nat.card_congr e, m2_3_sqd_natCard_core_not_purelyCore]

private lemma m2_3_mix_case3b_natCard :
    Nat.card ({ S₀ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
        (S₀ ⊆ m3C0 ∧ IsCore S₀) ∧ S₀.Nonempty } ×
      { p : { T₁ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // T₁ ⊆ m3C1 } ×
          { T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // T₂ ⊆ m3C2 } //
        ¬ IsCore p.1.1 ∧ ¬ IsCore p.2.1 ∧ lModule p.1.1 0 ≠ ⊥ ∧
          lModule p.2.1 1 = ⊥ ∧ lModule p.2.1 2 ≠ ⊥ ∧ lModule p.1.1 0 ≠ lModule p.2.1 2 }) =
      243 * (12 * 7 * 4) := by
  classical
  let Atom := { L : Ideal (Matrix (Fin 2) (Fin 2) (ZMod 3)) // IsAtom L }
  let PairNe := { q : Atom × Atom // q.1.1 ≠ q.2.1 }
  have : Fintype PairNe := Fintype.ofFinite PairNe
  let e : { p : { T₁ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // T₁ ⊆ m3C1 } ×
        { T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // T₂ ⊆ m3C2 } //
        ¬ IsCore p.1.1 ∧ ¬ IsCore p.2.1 ∧ lModule p.1.1 0 ≠ ⊥ ∧
          lModule p.2.1 1 = ⊥ ∧ lModule p.2.1 2 ≠ ⊥ ∧ lModule p.1.1 0 ≠ lModule p.2.1 2 } ≃
      Σ q : PairNe,
        { T₁ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // T₁ ⊆ m3C1 ∧ lModule T₁ 0 = q.1.1.1 } ×
        { T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
          T₂ ⊆ m3C2 ∧ lModule T₂ 1 = ⊥ ∧ lModule T₂ 2 = q.1.2.1 } :=
    { toFun := fun ⟨⟨⟨T₁, h1⟩, ⟨T₂, h2⟩⟩, hnc1, hnc2, h10, h21, h22, hne⟩ =>
        ⟨⟨(⟨lModule T₁ 0, isAtom_lModule_of_ne_bot rfl (.inl rfl) (subset_m3C1_eq.mp h1)
            (nonempty_of_not_isCore hnc1) h10⟩,
          ⟨lModule T₂ 2, isAtom_lModule_of_ne_bot rfl (.inr rfl) (subset_m3C2_eq.mp h2)
            (nonempty_of_not_isCore hnc2) h22⟩), hne⟩,
          ⟨T₁, h1, rfl⟩, ⟨T₂, h2, h21, rfl⟩⟩
      invFun := fun ⟨⟨⟨⟨L₁, hL₁⟩, ⟨L₂, hL₂⟩⟩, hne⟩,
          ⟨T₁, h1, hT₁a⟩, ⟨T₂, h2, hT₂b, hT₂c⟩⟩ =>
        have h1ne : T₁.Nonempty := by
          by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty; subst hempty
          rw [lModule_empty] at hT₁a
          have h0 : IsAtom (lModuleVec (![1, 0] : Fin 2 → ZMod 3)) :=
            isAtom_lModuleVec (fun h => one_ne_zero (α := ZMod 3) (by simpa using congrFun h 0))
          have h1' : IsAtom (lModuleVec (![0, 1] : Fin 2 → ZMod 3)) :=
            isAtom_lModuleVec (fun h => one_ne_zero (α := ZMod 3) (by simpa using congrFun h 1))
          have htop : (⊤ : Ideal (Matrix (Fin 2) (Fin 2) (ZMod 3))) = L₁ := hT₁a
          have heq0 : lModuleVec (![1, 0] : Fin 2 → ZMod 3) = L₁ := by
            have hle : lModuleVec (![1, 0] : Fin 2 → ZMod 3) ≤ L₁ := htop ▸ le_top
            exact (hL₁.le_iff.mp hle).resolve_left h0.1
          have heq1 : lModuleVec (![0, 1] : Fin 2 → ZMod 3) = L₁ := by
            have hle : lModuleVec (![0, 1] : Fin 2 → ZMod 3) ≤ L₁ := htop ▸ le_top
            exact (hL₁.le_iff.mp hle).resolve_left h1'.1
          exact absurd (heq1.trans heq0.symm) (lModuleVec_e1_ne_e0_add (0 : ZMod 3))
        have hnc1 : ¬ IsCore T₁ := fun hc1 =>
          hL₁.1 (hT₁a.symm.trans ((isCore_iff_lModule_eq_bot_of_isSQD m3_ne_01
            (subset_m3C1_eq.mp h1) h1ne).mp hc1).1)
        have hnc2 : ¬ IsCore T₂ := fun hc2 =>
          hL₂.1 (hT₂c.symm.trans ((isCore_iff_lModule_eq_bot_of_isSQD m3_ne_12
            (subset_m3C2_eq.mp h2) (lModule_eq_bot_nonempty hT₂b)).mp hc2).2)
        ⟨(⟨T₁, h1⟩, ⟨T₂, h2⟩), hnc1, hnc2, hT₁a.symm ▸ hL₁.1, hT₂b, hT₂c.symm ▸ hL₂.1,
          hT₁a.symm ▸ hT₂c.symm ▸ hne⟩
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _, _, _, _, _, _⟩ => rfl
      right_inv := by
        rintro ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩, ⟨_, _, h1⟩, ⟨_, _, _, h2⟩⟩
        dsimp only at h1 h2 ⊢; subst h1; subst h2; rfl }
  rw [Nat.card_prod, m2_3_natCard_nonempty_core_c0, Nat.card_congr e, Nat.card_sigma]
  have hterm : ∀ q : PairNe,
      Nat.card ({ T₁ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
        T₁ ⊆ m3C1 ∧ lModule T₁ 0 = q.1.1.1 } ×
      { T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
        T₂ ⊆ m3C2 ∧ lModule T₂ 1 = ⊥ ∧ lModule T₂ 2 = q.1.2.1 }) = 7 * 4 := fun q => by
    rw [Nat.card_prod]
    have h1 : Nat.card { T₁ // T₁ ⊆ m3C1 ∧ lModule T₁ 0 = q.1.1.1 } = 7 := by
      simp only [m3C1_def, m3_p1_eq, natCard_subsets_lModule_fst_eq_isAtom m3_ne_01 q.1.1.2,
        ZMod.card 3]; norm_num
    have h2 : Nat.card { T₂ // T₂ ⊆ m3C2 ∧ lModule T₂ 1 = ⊥ ∧ lModule T₂ 2 = q.1.2.1 } = 4 := by
      simp only [m3C2_def, m3_p2_eq,
        natCard_subsets_lModule_fst_eq_bot_snd_eq_isAtom m3_ne_12 q.1.2.2, ZMod.card 3]; norm_num
    rw [h1, h2]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  rw [show Nat.card PairNe = 12 by
    dsimp only [PairNe, Atom]; rw [natCard_isAtom_pair_ne, ZMod.card 3]; norm_num]

/-- In `M_2(F_3)`, the `S_0.Nonempty` contribution to core-not-purely-core subsets of `m3CMix` is
`243 * (4051 * 16 + 16 + 44 * 4051 + 16^2 + 12 * 7 * 4) = 59211324`
(`Example \ref{M_2(3) example}`). -/
theorem m2_3_mix_natCard_core_not_purelyCore_nonempty :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
      S ⊆ m3CMix ∧ IsCore S ∧ ¬ IsPurelyCore S ∧ (S ∩ m3C0).Nonempty } =
      243 * (4051 * 16 + 16 + 44 * 4051 + 16 ^ 2 + 12 * 7 * 4) := by
  let S0T := { S₀ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
    (S₀ ⊆ m3C0 ∧ IsCore S₀) ∧ S₀.Nonempty }
  let Pair := { T₁ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // T₁ ⊆ m3C1 } ×
    { T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // T₂ ⊆ m3C2 }
  let C1 := { p : Pair // IsCore p.1.1 ∧ ¬ IsCore p.2.1 ∧
    p.1.1.Nonempty ∧ lModule p.2.1 1 = ⊥ ∧ lModule p.2.1 2 ≠ ⊥ }
  let C2a := { p : Pair // ¬ IsCore p.1.1 ∧ IsCore p.2.1 ∧
    p.2.1 = ∅ ∧ lModule p.1.1 0 = ⊥ ∧ lModule p.1.1 1 ≠ ⊥ }
  let C2b := { p : Pair // ¬ IsCore p.1.1 ∧ IsCore p.2.1 ∧ p.2.1.Nonempty }
  let C3a := { p : Pair // ¬ IsCore p.1.1 ∧ ¬ IsCore p.2.1 ∧
    lModule p.1.1 0 = ⊥ ∧ lModule p.1.1 1 ≠ ⊥ ∧ lModule p.2.1 1 = ⊥ ∧ lModule p.2.1 2 ≠ ⊥ }
  let C3b := { p : Pair // ¬ IsCore p.1.1 ∧ ¬ IsCore p.2.1 ∧
    lModule p.1.1 0 ≠ ⊥ ∧ lModule p.2.1 1 = ⊥ ∧ lModule p.2.1 2 ≠ ⊥ ∧
      lModule p.1.1 0 ≠ lModule p.2.1 2 }
  have : Finite S0T := Subtype.finite
  have : Finite Pair := by dsimp only [Pair]; infer_instance
  have : Finite C1 := Subtype.finite
  have : Finite C2a := Subtype.finite
  have : Finite C2b := Subtype.finite
  have : Finite C3a := Subtype.finite
  have : Finite C3b := Subtype.finite
  let mk : ∀ (S₀ : S0T) (T₁ : { T₁ // T₁ ⊆ m3C1 }) (T₂ : { T₂ // T₂ ⊆ m3C2 }),
      IsCore (S₀.1 ∪ (T₁.1 ∪ T₂.1)) → ¬ IsCore T₁.1 ∨ ¬ IsCore T₂.1 →
      { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
        S ⊆ m3CMix ∧ IsCore S ∧ ¬ IsPurelyCore S ∧ (S ∩ m3C0).Nonempty } :=
    fun ⟨S₀, ⟨h0, _⟩, h0ne⟩ ⟨T₁, h1⟩ ⟨T₂, h2⟩ hcore hnot =>
      ⟨S₀ ∪ (T₁ ∪ T₂), mix_union_subset h0 h1 h2, hcore, fun hpc => by
        have hcs := ((isPurelyCore_mix_union_iff h0 h1 h2).mp hpc).2
        exact hnot.elim (fun h => h hcs.1) (fun h => h hcs.2),
        (mix_union_inter_c0 h0 h1 h2).symm ▸ h0ne⟩
  let g : (S0T × C1 ⊕ S0T × C2a ⊕ S0T × C2b ⊕ S0T × C3a ⊕ S0T × C3b) →
      { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
        S ⊆ m3CMix ∧ IsCore S ∧ ¬ IsPurelyCore S ∧ (S ∩ m3C0).Nonempty }
    | .inl ⟨s0, ⟨⟨t1, t2⟩, hc1, hnc2, h1ne, h21, h22⟩⟩ =>
      mk s0 t1 t2 ((mix_case1_isCore_iff s0.2.1.1 s0.2.1.2 s0.2.2 t1.2 hc1 t2.2 hnc2).mpr
        ⟨h1ne, h21, h22⟩) (.inr hnc2)
    | .inr (.inl ⟨s0, ⟨⟨t1, t2⟩, hnc1, _, h2e, h10, h11⟩⟩) =>
      mk s0 t1 t2 (by
        have he : t2.1 = ∅ := h2e
        have hcore := (mix_case2_empty_isCore_iff s0.2.1.1 s0.2.1.2 s0.2.2 t1.2 hnc1).mpr
          ⟨h10, h11⟩
        simpa [he] using hcore) (.inl hnc1)
    | .inr (.inr (.inl ⟨s0, ⟨⟨t1, t2⟩, hnc1, hc2, h2ne⟩⟩)) =>
      mk s0 t1 t2 (mix_case2_nonempty_isCore s0.2.1.1 s0.2.1.2 s0.2.2 t1.2 t2.2 hc2 h2ne)
        (.inl hnc1)
    | .inr (.inr (.inr (.inl ⟨s0, ⟨⟨t1, t2⟩, hnc1, hnc2, h10, _, h21, h22⟩⟩))) =>
      mk s0 t1 t2 ((mix_case3_isCore_iff s0.2.1.1 s0.2.1.2 s0.2.2 t1.2 hnc1 t2.2 hnc2).mpr
        ⟨h21, h22, .inl h10⟩) (.inl hnc1)
    | .inr (.inr (.inr (.inr ⟨s0, ⟨⟨t1, t2⟩, hnc1, hnc2, h10, h21, h22, hne⟩⟩))) =>
      mk s0 t1 t2 ((mix_case3_isCore_iff s0.2.1.1 s0.2.1.2 s0.2.2 t1.2 hnc1 t2.2 hnc2).mpr
        ⟨h21, h22, .inr ⟨h10, hne⟩⟩) (.inl hnc1)
  have hg : Function.Bijective g := by
    refine ⟨?_, ?_⟩
    · intro x y heq
      rcases x with (⟨⟨S₀, ⟨h0, _⟩, _⟩, ⟨⟨⟨T₁, h1⟩, ⟨T₂, h2⟩⟩, hx1, hx2, hx3⟩⟩ |
          ⟨⟨S₀, ⟨h0, _⟩, _⟩, ⟨⟨⟨T₁, h1⟩, ⟨T₂, h2⟩⟩, hx1, hx2, hx3, _⟩⟩ |
          ⟨⟨S₀, ⟨h0, _⟩, _⟩, ⟨⟨⟨T₁, h1⟩, ⟨T₂, h2⟩⟩, hx1, hx2, hx3⟩⟩ |
          ⟨⟨S₀, ⟨h0, _⟩, _⟩, ⟨⟨⟨T₁, h1⟩, ⟨T₂, h2⟩⟩, hx1, hx2, hx3, _⟩⟩ |
          ⟨⟨S₀, ⟨h0, _⟩, _⟩, ⟨⟨⟨T₁, h1⟩, ⟨T₂, h2⟩⟩, hx1, hx2, hx3, _⟩⟩) <;>
        rcases y with (⟨⟨S₀', ⟨h0', _⟩, _⟩, ⟨⟨⟨T₁', h1'⟩, ⟨T₂', h2'⟩⟩, hy1, hy2, hy3⟩⟩ |
            ⟨⟨S₀', ⟨h0', _⟩, _⟩, ⟨⟨⟨T₁', h1'⟩, ⟨T₂', h2'⟩⟩, hy1, hy2, hy3, _⟩⟩ |
            ⟨⟨S₀', ⟨h0', _⟩, _⟩, ⟨⟨⟨T₁', h1'⟩, ⟨T₂', h2'⟩⟩, hy1, hy2, hy3⟩⟩ |
            ⟨⟨S₀', ⟨h0', _⟩, _⟩, ⟨⟨⟨T₁', h1'⟩, ⟨T₂', h2'⟩⟩, hy1, hy2, hy3, _⟩⟩ |
            ⟨⟨S₀', ⟨h0', _⟩, _⟩, ⟨⟨⟨T₁', h1'⟩, ⟨T₂', h2'⟩⟩, hy1, hy2, hy3, _⟩⟩) <;>
        obtain ⟨rfl, rfl, rfl⟩ :=
          mix_union_eq_inj h0 h0' h1 h1' h2 h2' (congrArg Subtype.val heq) <;>
        first | rfl | exact absurd hx1 hy1 | exact absurd hy1 hx1 |
          exact absurd hx2 hy2 | exact absurd hy2 hx2 |
          exact absurd (hx3 ▸ hy3) Set.not_nonempty_empty |
          exact absurd (hy3 ▸ hx3) Set.not_nonempty_empty |
          exact absurd hx3 hy3 | exact absurd hy3 hx3
    · rintro ⟨S, hS, hcore, hnpc, h0ne⟩
      have hdeq := mix_decomp_eq hS
      have h0 : S ∩ m3C0 ⊆ m3C0 := Set.inter_subset_right
      have h1 : S ∩ m3C1 ⊆ m3C1 := Set.inter_subset_right
      have h2 : S ∩ m3C2 ⊆ m3C2 := Set.inter_subset_right
      have hc0 : IsCore (S ∩ m3C0) :=
        m3C0_def ▸ isCore_inter_minpolyClass_of_isCore_of_not_isSQD hcore
          fun h => not_isSQR_of_isSQD h m3_p0_sqr
      have hcore' : IsCore ((S ∩ m3C0) ∪ ((S ∩ m3C1) ∪ (S ∩ m3C2))) := hdeq ▸ hcore
      have hnot : ¬ (IsCore (S ∩ m3C1) ∧ IsCore (S ∩ m3C2)) := fun hc =>
        hnpc (hdeq ▸ (isPurelyCore_mix_union_iff h0 h1 h2).mpr ⟨hc0, hc.1, hc.2⟩)
      let s0 : S0T := ⟨S ∩ m3C0, ⟨h0, hc0⟩, h0ne⟩
      by_cases hc1 : IsCore (S ∩ m3C1)
      · have hnc2 : ¬ IsCore (S ∩ m3C2) := fun hc2 => hnot ⟨hc1, hc2⟩
        have h := (mix_case1_isCore_iff h0 hc0 h0ne h1 hc1 h2 hnc2).mp hcore'
        exact ⟨.inl ⟨s0, ⟨(⟨_, h1⟩, ⟨_, h2⟩), hc1, hnc2, h.1, h.2.1, h.2.2⟩⟩,
          Subtype.ext hdeq.symm⟩
      · by_cases hc2 : IsCore (S ∩ m3C2)
        · by_cases h2e : S ∩ m3C2 = ∅
          · have hcore'' : IsCore ((S ∩ m3C0) ∪ ((S ∩ m3C1) ∪ ∅)) := h2e ▸ hcore'
            have h := (mix_case2_empty_isCore_iff h0 hc0 h0ne h1 hc1).mp hcore''
            exact ⟨.inr (.inl ⟨s0, ⟨(⟨_, h1⟩, ⟨_, h2⟩), hc1, hc2, h2e, h.1, h.2⟩⟩),
              Subtype.ext hdeq.symm⟩
          · have h2ne : (S ∩ m3C2).Nonempty := Set.nonempty_iff_ne_empty.mpr h2e
            exact ⟨.inr (.inr (.inl ⟨s0, ⟨(⟨_, h1⟩, ⟨_, h2⟩), hc1, hc2, h2ne⟩⟩)),
              Subtype.ext hdeq.symm⟩
        · have h := (mix_case3_isCore_iff h0 hc0 h0ne h1 hc1 h2 hc2).mp hcore'
          rcases h.2.2 with h10 | ⟨h10, hne⟩
          · have h11 : lModule (S ∩ m3C1) 1 ≠ ⊥ := fun hbot =>
              hc1 ((isCore_iff_lModule_eq_bot_of_isSQD m3_ne_01 (subset_m3C1_eq.mp h1)
                (nonempty_of_not_isCore hc1)).mpr ⟨h10, hbot⟩)
            exact ⟨.inr (.inr (.inr (.inl ⟨s0,
              ⟨(⟨_, h1⟩, ⟨_, h2⟩), hc1, hc2, h10, h11, h.1, h.2.1⟩⟩))), Subtype.ext hdeq.symm⟩
          · exact ⟨.inr (.inr (.inr (.inr ⟨s0,
              ⟨(⟨_, h1⟩, ⟨_, h2⟩), hc1, hc2, h10, h.1, h.2.1, hne⟩⟩))), Subtype.ext hdeq.symm⟩
  have hC1 : Nat.card C1 = 4051 * 16 := by
    let e1 : C1 ≃
        { T₁ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // (T₁ ⊆ m3C1 ∧ IsCore T₁) ∧ T₁.Nonempty } ×
        { T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
          T₂ ⊆ m3C2 ∧ lModule T₂ 1 = ⊥ ∧ lModule T₂ 2 ≠ ⊥ } :=
      { toFun := fun ⟨⟨⟨T₁, h1⟩, ⟨T₂, h2⟩⟩, hc1, _, h1ne, h21, h22⟩ =>
          (⟨T₁, ⟨h1, hc1⟩, h1ne⟩, ⟨T₂, h2, h21, h22⟩)
        invFun := fun ⟨⟨T₁, ⟨h1, hc1⟩, h1ne⟩, ⟨T₂, h2, h21, h22⟩⟩ =>
          have hnc2 : ¬ IsCore T₂ := fun hc2 =>
            h22 ((isCore_iff_lModule_eq_bot_of_isSQD m3_ne_12 (subset_m3C2_eq.mp h2)
              (lModule_eq_bot_nonempty h21)).mp hc2).2
          ⟨(⟨T₁, h1⟩, ⟨T₂, h2⟩), hc1, hnc2, h1ne, h21, h22⟩
        left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _, _, _, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, ⟨_, _⟩, _⟩, ⟨_, _, _, _⟩⟩ => rfl }
    rw [Nat.card_congr e1, Nat.card_prod, m2_3_natCard_nonempty_core_c1,
      m2_3_natCard_lModule_c2_fst_eq_bot]
  have hC2a : Nat.card C2a = 16 := by
    let e2a : C2a ≃ { T₁ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
        T₁ ⊆ m3C1 ∧ lModule T₁ 0 = ⊥ ∧ lModule T₁ 1 ≠ ⊥ } :=
      { toFun := fun ⟨⟨⟨T₁, h1⟩, _⟩, _, _, _, h10, h11⟩ => ⟨T₁, h1, h10, h11⟩
        invFun := fun ⟨T₁, h1, h10, h11⟩ =>
          have hnc1 : ¬ IsCore T₁ := fun hc1 =>
            h11 ((isCore_iff_lModule_eq_bot_of_isSQD m3_ne_01 (subset_m3C1_eq.mp h1)
              (lModule_eq_bot_nonempty h10)).mp hc1).2
          ⟨(⟨T₁, h1⟩, ⟨∅, Set.empty_subset _⟩), hnc1, isCore_empty, rfl, h10, h11⟩
        left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _, _, h2e, _, _⟩ => by
          dsimp only at h2e; subst h2e; rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    rw [Nat.card_congr e2a, m2_3_natCard_lModule_c1_fst_eq_bot]
  have hC2b : Nat.card C2b = 44 * 4051 := by
    let e2b : C2b ≃
        { T₁ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // T₁ ⊆ m3C1 ∧ ¬ IsCore T₁ } ×
        { T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) // (T₂ ⊆ m3C2 ∧ IsCore T₂) ∧ T₂.Nonempty } :=
      { toFun := fun ⟨⟨⟨T₁, h1⟩, ⟨T₂, h2⟩⟩, hnc1, hc2, h2ne⟩ =>
          (⟨T₁, h1, hnc1⟩, ⟨T₂, ⟨h2, hc2⟩, h2ne⟩)
        invFun := fun ⟨⟨T₁, h1, hnc1⟩, ⟨T₂, ⟨h2, hc2⟩, h2ne⟩⟩ =>
          ⟨(⟨T₁, h1⟩, ⟨T₂, h2⟩), hnc1, hc2, h2ne⟩
        left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _, _⟩, ⟨_, ⟨_, _⟩, _⟩⟩ => rfl }
    rw [Nat.card_congr e2b, Nat.card_prod, m2_3_natCard_noncore_c1,
      m2_3_natCard_nonempty_core_c2]
  have hC3a : Nat.card C3a = 16 ^ 2 := by
    let e3a : C3a ≃
        { T₁ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
          T₁ ⊆ m3C1 ∧ lModule T₁ 0 = ⊥ ∧ lModule T₁ 1 ≠ ⊥ } ×
        { T₂ : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
          T₂ ⊆ m3C2 ∧ lModule T₂ 1 = ⊥ ∧ lModule T₂ 2 ≠ ⊥ } :=
      { toFun := fun ⟨⟨⟨T₁, h1⟩, ⟨T₂, h2⟩⟩, _, _, h10, h11, h21, h22⟩ =>
          (⟨T₁, h1, h10, h11⟩, ⟨T₂, h2, h21, h22⟩)
        invFun := fun ⟨⟨T₁, h1, h10, h11⟩, ⟨T₂, h2, h21, h22⟩⟩ =>
          have hnc1 : ¬ IsCore T₁ := fun hc1 =>
            h11 ((isCore_iff_lModule_eq_bot_of_isSQD m3_ne_01 (subset_m3C1_eq.mp h1)
              (lModule_eq_bot_nonempty h10)).mp hc1).2
          have hnc2 : ¬ IsCore T₂ := fun hc2 =>
            h22 ((isCore_iff_lModule_eq_bot_of_isSQD m3_ne_12 (subset_m3C2_eq.mp h2)
              (lModule_eq_bot_nonempty h21)).mp hc2).2
          ⟨(⟨T₁, h1⟩, ⟨T₂, h2⟩), hnc1, hnc2, h10, h11, h21, h22⟩
        left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _, _, _, _, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ => rfl }
    rw [Nat.card_congr e3a, Nat.card_prod, m2_3_natCard_lModule_c1_fst_eq_bot,
      m2_3_natCard_lModule_c2_fst_eq_bot, sq]
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_sum, Nat.card_sum, Nat.card_sum,
    Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod,
    m2_3_mix_case3b_natCard, m2_3_natCard_nonempty_core_c0, hC1, hC2a, hC2b, hC3a]
  ring

/-- Sharp repair of `Example \ref{M_2(3) example}` (`section-examples.tex:498`):
`C(X^2) ∪ C(X(X - 1)) ∪ C((X - 1)(X - 2))` in `M_2(F_3)` contains
`(2 * 4051 * 16 + 12 * 4^2) + 243 * (4051 * 16 + 16 + 44 * 4051 + 16^2 + 12 * 7 * 4) = 59341148`
core subsets that are not purely core. -/
theorem m2_3_mix_natCard_core_not_purelyCore :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
      S ⊆ m3CMix ∧ IsCore S ∧ ¬ IsPurelyCore S } =
      (2 * 4051 * 16 + 12 * 4 ^ 2) +
        243 * (4051 * 16 + 16 + 44 * 4051 + 16 ^ 2 + 12 * 7 * 4) := by
  classical
  let e : { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
        S ⊆ m3CMix ∧ IsCore S ∧ ¬ IsPurelyCore S } ≃
      { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
        S ⊆ m3CMix ∧ IsCore S ∧ ¬ IsPurelyCore S ∧ S ∩ m3C0 = ∅ } ⊕
      { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
        S ⊆ m3CMix ∧ IsCore S ∧ ¬ IsPurelyCore S ∧ (S ∩ m3C0).Nonempty } :=
    { toFun := fun ⟨S, hS, hc, hnpc⟩ =>
        if hne : (S ∩ m3C0).Nonempty then .inr ⟨S, hS, hc, hnpc, hne⟩
        else .inl ⟨S, hS, hc, hnpc, Set.not_nonempty_iff_eq_empty.mp hne⟩
      invFun := Sum.elim (fun ⟨S, hS, hc, hnpc, _⟩ => ⟨S, hS, hc, hnpc⟩)
        (fun ⟨S, hS, hc, hnpc, _⟩ => ⟨S, hS, hc, hnpc⟩)
      left_inv := fun ⟨S, hS, hc, hnpc⟩ => by dsimp only; split_ifs <;> rfl
      right_inv := fun
        | .inl ⟨S, _, _, _, hempty⟩ => by simp [hempty]
        | .inr ⟨S, _, _, _, hne⟩ => by simp [hne] }
  rw [Nat.card_congr e, Nat.card_sum, m2_3_mix_natCard_core_not_purelyCore_empty,
    m2_3_mix_natCard_core_not_purelyCore_nonempty]

/-- Disproof of the literal final count in `Example \ref{M_2(3) example}`
(`section-examples.tex:498`), which omits the `S_0 = ∅` term
`2 * 4051 * 16 + 12 * 4^2 = 129824`. -/
theorem m2_3_mix_example_disproof :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)) //
      S ⊆ m3CMix ∧ IsCore S ∧ ¬ IsPurelyCore S } ≠
      243 * (4051 * 16 + 16 + 44 * 4051 + 16 ^ 2 + 12 * 7 * 4) := by
  rw [m2_3_mix_natCard_core_not_purelyCore]
  omega

end MixExample

end Papers.arxiv_2405_04106

