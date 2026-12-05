module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Camps-Moreno, Gretchen L. Matthews,
   Welington Santos, "Fractional decoding of algebraic geometry codes over extension fields",
   arXiv:2404.07201 (v1), https://arxiv.org/abs/2404.07201. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2404_07201.DirectDecoding
public import Papers.arxiv_2404_07201.InterleavedVP

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finiteness
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic

/-!
# Probabilistic BMS Analysis for Interleaved Virtual Projections

This module formalizes the finite-field counting and probabilistic failure-probability analysis
of the Brown–Minder–Shokrollahi (BMS) interleaved algebraic geometry decoder applied to virtual
projections (Section 3.3, `\label{s:decoding_interleaved}`, Proposition `\label{P:interleaved}` of
`arXiv:2404.07201v1`), under standard Lean axioms. For symbol-level error projection uniformity
and complete `F`-error failure bounds, see
`Papers/arxiv-2404.07201/InterleavedErrorProjection.lean`.

## Main declarations

- `Papers.«arxiv-2404.07201».dim_le_max_zero_degree_add_one`: Riemann–Roch dimension bound
  `dim D ≤ max 0 (deg D + 1)` over an exact constant field.
- `Papers.«arxiv-2404.07201».bmsSpuriousDivisor`,
  `Papers.«arxiv-2404.07201».bmsSpuriousSpace`,
  `Papers.«arxiv-2404.07201».finrank_bmsSpuriousSpace_le`: the space `L_S(S)` of numerator
  differences `N_t - Λ T_t(f)` vanishing outside `S`.
- `Papers.«arxiv-2404.07201».HasSpuriousBMSSolution`,
  `Papers.«arxiv-2404.07201».extendArrayByZero`,
  `Papers.«arxiv-2404.07201».badBMSErrors`,
  `Papers.«arxiv-2404.07201».card_badBMSErrors_le`: spurious BMS kernel characterization and
  exact finite-field counting surjection for bad error arrays of weight `e`.
- `Papers.«arxiv-2404.07201».sum_choose_bound_le`,
  `Papers.«arxiv-2404.07201».sum_choose_bound_le_of_le`,
  `Papers.«arxiv-2404.07201».vpBmsRatioLog`, `Papers.«arxiv-2404.07201».vpBmsSlope`,
  `Papers.«arxiv-2404.07201».vpBms_sum_le_threshold_of_le`,
  `Papers.«arxiv-2404.07201».prob_badBMSErrors_le_threshold`,
  `Papers.«arxiv-2404.07201».bms_recovers_of_not_hasSpuriousBMSSolution`,
  `Papers.«arxiv-2404.07201».bms_recovers_of_notMem_badBMSErrors`: closed-form real failure
  probability bound, repaired Proposition `\label{P:interleaved}`, and deterministic recovery when
  no spurious BMS solution exists.

## Source correspondence

- `FDONTC.tex` (`arXiv:2404.07201v1`), Section 3.3
  (`\label{s:decoding_interleaved}`, lines 550–606):
  - BMS failure probability bound and Proposition `\label{P:interleaved}` (repaired):
    `card_badBMSErrors_le`, `sum_choose_bound_le`, `vpBmsRatioLog`, `vpBmsSlope`,
    `prob_badBMSErrors_le_threshold`, `bms_recovers_of_not_hasSpuriousBMSSolution`,
    `bms_recovers_of_notMem_badBMSErrors`.
-/

public section

namespace Papers.arxiv_2404_07201

open TauCeti TauCeti.AlgebraicGeometry

section RiemannRochDimensionBound

/-- Over an exact constant field `B`, any divisor `D` satisfies `dim D ≤ max 0 (deg D + 1)`. -/
theorem dim_le_max_zero_degree_add_one {B K : Type*} [Field B] [Field K] [Algebra B K]
    (hK : IsFunctionField B K) (hexK : IsIntegrallyClosedIn B K) (D : Divisor B K) :
    Divisor.dim D ≤ Int.toNat (max 0 (Divisor.degree D + 1)) := by
  by_cases hneg : Divisor.degree D < 0
  · rw [Divisor.dim_eq_zero_of_degree_neg hK hneg]
    exact Nat.zero_le _
  · by_cases hbot : riemannRochSpace D = ⊥
    · rw [(Divisor.dim_eq_zero_iff_riemannRochSpace_eq_bot hK D).mpr hbot]
      exact Nat.zero_le _
    · have hle := Divisor.dim_le_degree_add_finrank_of_riemannRochSpace_ne_bot hK hbot
      have hfin : Module.finrank B (algebraicClosure B K) = 1 := by
        rw [← Divisor.dim_zero hK, Divisor.dim_zero_of_isIntegrallyClosedIn hK hexK]
      rw [hfin, Nat.cast_one] at hle
      have hmax : (Divisor.dim D : ℤ) ≤ max 0 (Divisor.degree D + 1) :=
        hle.trans (le_max_right _ _)
      rw [← Int.toNat_of_nonneg (le_max_left 0 (Divisor.degree D + 1))] at hmax
      exact Int.ofNat_le.mp hmax

private theorem coeff_zsmul_ofPoint_eq_zero_of_ne {B K : Type*} [Field B] [Field K] [Algebra B K]
    {P Q : Place B K} (hPQ : P ≠ Q) (n : ℤ) :
    (n • WeilDivisor.ofPoint Q).coeff P = 0 := by
  rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hPQ, mul_zero]

private noncomputable def evalAtPoint {B K : Type*} [Field B] [Field K] [Algebra B K]
    {P_inf P : Place B K} (hP : P.degree = 1) (hPne : P ≠ P_inf) {d : ℕ}
    (g : riemannRochSpace ((d : ℤ) • WeilDivisor.ofPoint P_inf)) : B :=
  P.evalAtRational hP
    ⟨(g : K), Divisor.mem_integers_of_mem_riemannRochSpace
      (coeff_zsmul_ofPoint_eq_zero_of_ne hPne _) g.2⟩

private theorem card_ne_zero_eq (α : Type*) [Fintype α] [DecidableEq α] [Zero α] :
    Fintype.card {x : α // x ≠ (0 : α)} = Fintype.card α - 1 := by
  have h1 : Fintype.card {x : α // x = 0} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun x ↦ Subtype.ext x.2⟩
  rw [Fintype.card_subtype_compl (fun x : α ↦ x = 0), h1]

/-- The divisor `((g + e + α) P_∞) - ∑_{j ∉ S} P_j` associated with spurious BMS numerator
differences `Q_t = N_t - Λ * T_t(f)` vanishing outside `S`. -/
noncomputable def bmsSpuriousDivisor {B K ι : Type*} [Field B] [Field K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] (P_inf : Place B K) (P : ι → Place B K)
    (e α : ℕ) (S : Finset ι) : Divisor B K :=
  ((genus B K + e + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf -
    ∑ j ∈ Finset.univ \ S, WeilDivisor.ofPoint (P j)

theorem bmsSpuriousDivisor_def {B K ι : Type*} [Field B] [Field K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] (P_inf : Place B K) (P : ι → Place B K) (e α : ℕ)
    (S : Finset ι) :
    bmsSpuriousDivisor P_inf P e α S =
      ((genus B K + e + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf -
        ∑ j ∈ Finset.univ \ S, WeilDivisor.ofPoint (P j) := by rfl

theorem degree_bmsSpuriousDivisor {B K ι : Type*} [Field B] [Field K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] {P_inf : Place B K} (hPinf : P_inf.degree = 1)
    {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1) (e α : ℕ) (S : Finset ι) :
    Divisor.degree (bmsSpuriousDivisor P_inf P e α S) =
      (genus B K + e + α : ℤ) - Fintype.card ι + S.card := by
  rw [bmsSpuriousDivisor_def, Divisor.degree_sub, Divisor.degree_zsmul, Divisor.degree_ofPoint,
    hPinf, Nat.cast_one, mul_one, map_sum]
  have hsum : (∑ j ∈ Finset.univ \ S, Divisor.degree (WeilDivisor.ofPoint (P j))) =
      ((Fintype.card ι - S.card : ℕ) : ℤ) := by
    simp only [Divisor.degree_ofPoint, hP, Nat.cast_one, Finset.sum_const, nsmul_eq_mul,
      mul_one, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
  rw [hsum, Nat.cast_sub (Finset.card_le_univ S)]; push_cast; ring

/-- The Riemann–Roch space `L_S(S) = L((g + e + α) P_∞ - ∑_{j ∉ S} P_j)` of spurious BMS
differences vanishing outside `S`. -/
noncomputable def bmsSpuriousSpace {B K ι : Type*} [Field B] [Field K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] (P_inf : Place B K) (P : ι → Place B K)
    (e α : ℕ) (S : Finset ι) : Submodule B K :=
  riemannRochSpace (bmsSpuriousDivisor P_inf P e α S)

theorem bmsSpuriousSpace_def {B K ι : Type*} [Field B] [Field K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] (P_inf : Place B K) (P : ι → Place B K) (e α : ℕ)
    (S : Finset ι) :
    bmsSpuriousSpace P_inf P e α S =
      riemannRochSpace (((genus B K + e + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf -
        ∑ j ∈ Finset.univ \ S, WeilDivisor.ofPoint (P j)) := by rfl

theorem bmsSpuriousSpace_le_ambient {B K ι : Type*} [Field B] [Field K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] (P_inf : Place B K) (P : ι → Place B K)
    (e α : ℕ) (S : Finset ι) :
    bmsSpuriousSpace P_inf P e α S ≤
      riemannRochSpace (((genus B K + e + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf) := by
  rw [bmsSpuriousSpace_def]
  exact riemannRochSpace_mono (sub_le_self _
    (Finset.sum_nonneg fun j _ ↦ WeilDivisor.ofPoint_nonneg (P j)))

theorem finrank_bmsSpuriousSpace_le {B K ι : Type*} [Field B] [Field K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] (hK : IsFunctionField B K) (hexK : IsIntegrallyClosedIn B K)
    {P_inf : Place B K} (hPinf : P_inf.degree = 1)
    {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1) (e α : ℕ) (S : Finset ι) :
    Module.finrank B (bmsSpuriousSpace P_inf P e α S) ≤
      Int.toNat (max 0 ((genus B K + e + α : ℤ) - Fintype.card ι + S.card + 1)) := by
  change Module.finrank B (riemannRochSpace (bmsSpuriousDivisor P_inf P e α S)) ≤ _
  rw [← Divisor.dim_def]
  have hdim := dim_le_max_zero_degree_add_one hK hexK (bmsSpuriousDivisor P_inf P e α S)
  rwa [degree_bmsSpuriousDivisor hPinf hP e α S] at hdim

theorem bmsSpuriousSpace_empty_eq_bot {B K ι : Type*} [Field B] [Field K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] (hK : IsFunctionField B K) {P_inf : Place B K}
    (hPinf : P_inf.degree = 1) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {e α : ℕ} (hdeg : (genus B K + e + α : ℤ) < Fintype.card ι) :
    bmsSpuriousSpace P_inf P e α ∅ = ⊥ := by
  apply riemannRochSpace_eq_bot_of_degree_neg hK
  rw [degree_bmsSpuriousDivisor hPinf hP e α ∅, Finset.card_empty, Nat.cast_zero, add_zero]
  omega

private theorem coeff_sum_ofPoint_sdiff {B K ι : Type*} [Field B] [Field K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] {P : ι → Place B K} (hPinj : Function.Injective P)
    (S : Finset ι) (R : Place B K) :
    (∑ j ∈ Finset.univ \ S, WeilDivisor.ofPoint (P j)).coeff R =
      @ite _ (∃ j ∈ Finset.univ \ S, P j = R) (Classical.propDecidable _) 1 0 := by
  classical
  rw [WeilDivisor.coeff, Finsupp.finsetSum_apply]
  split_ifs with hR
  · obtain ⟨j₀, hj₀, rfl⟩ := hR
    rw [Finset.sum_eq_single j₀]
    · exact WeilDivisor.coeff_ofPoint_self (P j₀)
    · intro j _ hjj₀; exact WeilDivisor.coeff_ofPoint_of_ne fun h ↦ hjj₀ (hPinj h.symm)
    · intro hmem; exact absurd hj₀ hmem
  · exact Finset.sum_eq_zero fun j hj ↦ WeilDivisor.coeff_ofPoint_of_ne fun h ↦ hR ⟨j, hj, h.symm⟩

theorem mem_bmsSpuriousSpace_of_eval_eq_zero {B K ι : Type*} [Field B] [Field K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] {P_inf : Place B K} {P : ι → Place B K}
    (hPinj : Function.Injective P) (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {e α : ℕ} {S : Finset ι} {q : K}
    (hq : q ∈ riemannRochSpace (((genus B K + e + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf))
    (hzero : ∀ j ∉ S, (P j).evalAtRational (hP j)
      ⟨q, Divisor.mem_integers_of_mem_riemannRochSpace
        (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j), mul_zero])
        hq⟩ = 0) :
    q ∈ bmsSpuriousSpace P_inf P e α S := by
  classical
  by_cases hq0 : q = 0
  · subst hq0; exact zero_mem _
  · rw [bmsSpuriousSpace_def, ← bmsSpuriousDivisor_def, mem_riemannRochSpace_iff_neg_le_ord hq0]
    intro R
    rw [bmsSpuriousDivisor_def, WeilDivisor.coeff_sub, coeff_sum_ofPoint_sdiff hPinj S R]
    split_ifs with hR
    · obtain ⟨j, hj, rfl⟩ := hR
      have hev0 := hzero j (Finset.mem_sdiff.mp hj).2
      rw [(P j).evalAtRational_eq_zero_iff_valuation_lt_one (hP j),
        (P j).valuation_eq_exp_neg_ord hq0, WithZero.exp_lt_one_iff] at hev0
      rw [coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j)]; omega
    · rw [sub_zero]; exact (mem_riemannRochSpace_iff_neg_le_ord hq0).mp hq R

end RiemannRochDimensionBound

section SpuriousBMSSolutions

variable {B K F K_l ι : Type*} [Field B] [Field K] [Field F] [Field K_l]
  [Algebra B K] [Algebra B F] [Algebra F K_l] [Algebra B K_l] [Algebra K K_l]
  [IsScalarTower B F K_l] [IsScalarTower B K K_l] [Algebra.IsSeparable B F]
  [Algebra.IsIntegral K K_l]
  [∀ P : Place B K, Finite {P' : Place F K_l // P'.restrict B K = P}]

/-- Existence of a spurious BMS solution `(Λ, N)` for a column error array `y : ι → (Fin m → B)`
at parameters `e, α`: there exist `Λ ∈ L((g + e) P_∞)` (`Λ ≠ 0`) and
`N : Fin m → L((g + e + α) P_∞)` satisfying `N_t(P_j) = (T_t(f)(P_j) + y j t) Λ(P_j)` for all
`t, j`, while `N_t ≠ Λ * T_t(f)` for some `t`. -/
def HasSpuriousBMSSolution
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (f : riemannRochSpace (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)))
    (e α : ℕ) (y : ι → (Fin m → B)) : Prop :=
  ∃ (Λ : riemannRochSpace (((genus B K + e : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf))
    (N : Fin m → riemannRochSpace (((genus B K + e + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)),
    (Λ : K) ≠ 0 ∧
    (∀ (t : Fin m) (j : ι),
      (P j).evalAtRational (hP j)
        ⟨(N t : K), Divisor.mem_integers_of_mem_riemannRochSpace
          (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j), mul_zero])
          (N t).2⟩ =
        ((P j).evalAtRational (hP j)
          ⟨virtualProjFun hexK hcc hK hm ζ p t f,
            virtualProjFun_mem_integers hexK hcc hK hm ζ p t f
              (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j),
                mul_zero])
              (hpP t j)⟩ + y j t) *
        (P j).evalAtRational (hP j)
          ⟨(Λ : K), Divisor.mem_integers_of_mem_riemannRochSpace
            (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j), mul_zero])
            Λ.2⟩) ∧
    (∃ t : Fin m, (N t : K) ≠ (Λ : K) * virtualProjFun hexK hcc hK hm ζ p t f)

theorem hasSpuriousBMSSolution_iff
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (f : riemannRochSpace (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)))
    (e α : ℕ) (y : ι → (Fin m → B)) :
    HasSpuriousBMSSolution hexK hcc hK hP hPne hm ζ p hpP f e α y ↔
      ∃ (Λ : riemannRochSpace (((genus B K + e : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf))
        (N : Fin m →
          riemannRochSpace (((genus B K + e + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)),
        (Λ : K) ≠ 0 ∧
        (∀ (t : Fin m) (j : ι),
          (P j).evalAtRational (hP j)
            ⟨(N t : K), Divisor.mem_integers_of_mem_riemannRochSpace
              (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j),
                mul_zero]) (N t).2⟩ =
            ((P j).evalAtRational (hP j)
              ⟨virtualProjFun hexK hcc hK hm ζ p t f,
                virtualProjFun_mem_integers hexK hcc hK hm ζ p t f
                  (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j),
                    mul_zero]) (hpP t j)⟩ + y j t) *
            (P j).evalAtRational (hP j)
              ⟨(Λ : K), Divisor.mem_integers_of_mem_riemannRochSpace
                (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j),
                  mul_zero]) Λ.2⟩) ∧
        (∃ t : Fin m, (N t : K) ≠ (Λ : K) * virtualProjFun hexK hcc hK hm ζ p t f) := by
  rfl

/-- Extension by zero of an arbitrary `B'`-valued error array `y : ↥E → Fin m → B'` (possibly
zero at some `j ∈ E`) from support `E` to `ι`. -/
noncomputable def extendArrayByZero {B' ι' : Type*} [Zero B'] {m : ℕ}
    (E : Finset ι') (y : ↥E → Fin m → B') (j : ι') : Fin m → B' :=
  @dite _ (j ∈ E) (Classical.propDecidable _) (fun hj ↦ y ⟨j, hj⟩) (fun _ ↦ 0)

theorem extendArrayByZero_def {B' ι' : Type*} [Zero B'] {m : ℕ}
    (E : Finset ι') (y : ↥E → Fin m → B') (j : ι') :
    extendArrayByZero E y j =
      @dite _ (j ∈ E) (Classical.propDecidable _) (fun hj ↦ y ⟨j, hj⟩) (fun _ ↦ 0) := by
  rfl

@[simp]
theorem extendArrayByZero_of_mem {B' ι' : Type*} [Zero B'] {m : ℕ}
    {E : Finset ι'} (y : ↥E → Fin m → B') {j : ι'} (hj : j ∈ E) :
    extendArrayByZero E y j = y ⟨j, hj⟩ := by
  rw [extendArrayByZero_def, dite_eq_left hj]

@[simp]
theorem extendArrayByZero_of_notMem {B' ι' : Type*} [Zero B'] {m : ℕ}
    {E : Finset ι'} (y : ↥E → Fin m → B') {j : ι'} (hj : j ∉ E) :
    extendArrayByZero E y j = 0 := by
  rw [extendArrayByZero_def, dite_eq_right hj]

/-- Extension by zero of an error array `y : ↥E → {v : Fin m → B // v ≠ 0}` from support `E`
to `ι`. -/
noncomputable def extendErrorByZero {B' ι' : Type*} [Zero B'] {m : ℕ}
    (E : Finset ι') (y : ↥E → {v : Fin m → B' // v ≠ 0}) (j : ι') : Fin m → B' :=
  @dite _ (j ∈ E) (Classical.propDecidable _) (fun hj ↦ (y ⟨j, hj⟩).1) (fun _ ↦ 0)

theorem extendErrorByZero_def {B' ι' : Type*} [Zero B'] {m : ℕ}
    (E : Finset ι') (y : ↥E → {v : Fin m → B' // v ≠ 0}) (j : ι') :
    extendErrorByZero E y j =
      @dite _ (j ∈ E) (Classical.propDecidable _) (fun hj ↦ (y ⟨j, hj⟩).1) (fun _ ↦ 0) := by
  rfl

@[simp]
theorem extendErrorByZero_of_mem {B' ι' : Type*} [Zero B'] {m : ℕ}
    {E : Finset ι'} (y : ↥E → {v : Fin m → B' // v ≠ 0}) {j : ι'} (hj : j ∈ E) :
    extendErrorByZero E y j = (y ⟨j, hj⟩).1 := by
  rw [extendErrorByZero_def, dite_eq_left hj]

@[simp]
theorem extendErrorByZero_of_notMem {B' ι' : Type*} [Zero B'] {m : ℕ}
    {E : Finset ι'} (y : ↥E → {v : Fin m → B' // v ≠ 0}) {j : ι'} (hj : j ∉ E) :
    extendErrorByZero E y j = 0 := by
  rw [extendErrorByZero_def, dite_eq_right hj]

/-- Finset of nonzero error arrays on support `E` admitting a spurious BMS solution. -/
noncomputable def badBMSErrors [Fintype B]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (f : riemannRochSpace (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)))
    (e α : ℕ) (E : Finset ι) :
    Finset (↥E → {v : Fin m → B // v ≠ 0}) := by
  classical
  exact Finset.univ.filter fun y ↦
    HasSpuriousBMSSolution hexK hcc hK hP hPne hm ζ p hpP f e α (extendErrorByZero E y)

theorem mem_badBMSErrors_iff [Fintype B]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (f : riemannRochSpace (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)))
    (e α : ℕ) (E : Finset ι) (y : ↥E → {v : Fin m → B // v ≠ 0}) :
    y ∈ badBMSErrors hexK hcc hK hP hPne hm ζ p hpP f e α E ↔
      HasSpuriousBMSSolution hexK hcc hK hP hPne hm ζ p hpP f e α
        (extendErrorByZero E y) := by
  classical
  simp only [badBMSErrors, Finset.mem_filter, Finset.mem_univ, true_and]

section BMSKernelBridge

/-- When `g + t' + α < |ι|`, any nonzero vector in `ker A` has nonzero denominator `Λ`. -/
theorem bmsDenSection_ne_zero_of_mem_ker [Fintype ι] (hK : IsFunctionField B K)
    {P_inf : Place B K} (hPinf : P_inf.degree = 1) {P : ι → Place B K}
    (hPinj : Function.Injective P) (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {l m t' α s s' : ℕ} (hdeg : genus B K + t' + α < Fintype.card ι)
    (bN : Module.Basis (Fin s) B
      (riemannRochSpace (((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (w : Fin m → ι → B) {v : (Fin l × Fin s ⊕ Fin s') → B}
    (hv : v ∈ LinearMap.ker (bmsFullMatrix hP hPne bN bD w).mulVecLin) (hv0 : v ≠ 0) :
    (bmsDenSection (l := l) (s := s) bD v : K) ≠ 0 := by
  intro hΛ0
  apply hv0
  have hden_sec : bmsDenSection (l := l) (s := s) bD v = 0 := Subtype.ext hΛ0
  have hv_inr : ∀ c : Fin s', v (Sum.inr c) = 0 := by
    rw [bmsDenSection_def] at hden_sec
    exact Fintype.linearIndependent_iff.mp bD.linearIndependent
      (fun c ↦ v (Sum.inr c)) hden_sec
  have hdegG : Divisor.degree (((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf) <
      Fintype.card ι := by
    rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, hPinf, Nat.cast_one, mul_one]
    exact Int.ofNat_lt.mpr hdeg
  have hinj := Divisor.goppaEvalLinearMap_injective_of_degree_lt hK hPinj hP
    (fun j ↦ coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) hdegG
  have hker := (mem_ker_bmsFullMatrix_iff hP hPne bN bD w v).mp hv
  have hv_inl : ∀ (t : Fin l) (c : Fin s), v (Sum.inl (t, c)) = 0 := by
    intro t c
    by_cases ht : t.1 < m
    · have hN0 : bmsNumSection (s' := s') bN t v = 0 := by
        apply hinj; ext j
        rw [map_zero, Pi.zero_apply, Divisor.goppaEvalLinearMap_apply]
        have hΛj : (P j).evalAtRational (hP j)
            ⟨(bmsDenSection (l := l) (s := s) bD v : K),
              Divisor.mem_integers_of_mem_riemannRochSpace
                (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _)
                (bmsDenSection bD v).2⟩ = 0 := by
          have hsub0 : (⟨(bmsDenSection (l := l) (s := s) bD v : K),
              Divisor.mem_integers_of_mem_riemannRochSpace
                (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _)
                (bmsDenSection bD v).2⟩ : (P j).integers) = 0 := Subtype.ext hΛ0
          rw [hsub0, map_zero]
        rw [hker.1 t ht j, hΛj, mul_zero]
      rw [bmsNumSection_def] at hN0
      exact Fintype.linearIndependent_iff.mp bN.linearIndependent
        (fun c' ↦ v (Sum.inl (t, c'))) hN0 c
    · exact (bms_unused_rows_eq_zero hK hPinf hPinj hP hPne hdeg bN bD w hv t
        (Nat.le_of_not_lt ht)).2 c
  ext x; rcases x with ⟨t, c⟩ | c
  · exact hv_inl t c
  · exact hv_inr c

/-- Equivalence between `HasSpuriousBMSSolution` and the existence of a nonzero BMS kernel vector
`v ∈ ker A` with `bmsRecoveredProj v ≠ T_t(f)`. -/
theorem hasSpuriousBMSSolution_iff_exists_bms_kernel_failure [Fintype ι]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} (hPinf : P_inf.degree = 1)
    {P : ι → Place B K} (hPinj : Function.Injective P)
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m t' α s s' : ℕ} (hm : m ≤ l) (hdeg : genus B K + t' + α < Fintype.card ι)
    (ζ : Fin l → F) (p : Fin m → K) (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (bN : Module.Basis (Fin s) B
      (riemannRochSpace (((genus B K + t' + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + t' : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (f : riemannRochSpace (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)))
    (y : ι → (Fin m → B)) :
    HasSpuriousBMSSolution hexK hcc hK hP hPne hm ζ p hpP f t' α y ↔
      ∃ v ∈ LinearMap.ker (bmsFullMatrix hP hPne bN bD
          (fun t j ↦ (P j).evalAtRational (hP j)
            ⟨virtualProjFun hexK hcc hK hm ζ p t f,
              virtualProjFun_mem_integers hexK hcc hK hm ζ p t f
                (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j),
                  mul_zero])
                (hpP t j)⟩ + y j t)).mulVecLin,
        v ≠ 0 ∧ ∃ t : Fin m, bmsRecoveredProj hm bN bD v t ≠
          virtualProjFun hexK hcc hK hm ζ p t f := by
  let w : Fin m → ι → B := fun t j ↦ (P j).evalAtRational (hP j)
    ⟨virtualProjFun hexK hcc hK hm ζ p t f,
      virtualProjFun_mem_integers hexK hcc hK hm ζ p t f
        (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) (hpP t j)⟩ + y j t
  constructor
  · rw [hasSpuriousBMSSolution_iff]
    rintro ⟨Λ, N, hΛ0, hrel, t0, ht0⟩
    let v : (Fin l × Fin s ⊕ Fin s') → B := Sum.elim
      (fun q ↦ if hq : q.1.1 < m then bN.repr (N ⟨q.1.1, hq⟩) q.2 else 0)
      (fun c ↦ bD.repr Λ c)
    have hΛ_eq : bmsDenSection (l := l) (s := s) bD v = Λ := by
      rw [bmsDenSection_def]; symm
      conv_lhs => rw [← bD.linearCombination_repr Λ, Finsupp.linearCombination_apply]
      exact Finsupp.sum_fintype _ _ (fun _ ↦ zero_smul _ _)
    have hN_eq : ∀ (t : Fin l) (ht : t.1 < m), bmsNumSection (s' := s') bN t v = N ⟨t.1, ht⟩ := by
      intro t ht; rw [bmsNumSection_def]
      have hs : (∑ c : Fin s, v (Sum.inl (t, c)) • bN c) =
          ∑ c : Fin s, bN.repr (N ⟨t.1, ht⟩) c • bN c :=
        Finset.sum_congr rfl fun c _ ↦ by simp [v, ht]
      rw [hs]; symm
      conv_lhs => rw [← bN.linearCombination_repr (N ⟨t.1, ht⟩), Finsupp.linearCombination_apply]
      exact Finsupp.sum_fintype _ _ (fun _ ↦ zero_smul _ _)
    have hv_ker : v ∈ LinearMap.ker (bmsFullMatrix hP hPne bN bD w).mulVecLin := by
      rw [mem_ker_bmsFullMatrix_iff]
      refine ⟨fun t ht j ↦ ?_, fun t ht j ↦ ?_⟩
      · have hNcoe : (⟨(bmsNumSection (s' := s') bN t v : K),
            Divisor.mem_integers_of_mem_riemannRochSpace
              (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) (bmsNumSection bN t v).2⟩ :
            (P j).integers) =
            ⟨(N ⟨t.1, ht⟩ : K), Divisor.mem_integers_of_mem_riemannRochSpace
              (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) (N ⟨t.1, ht⟩).2⟩ :=
          Subtype.ext (by rw [hN_eq t ht])
        have hΛcoe : (⟨(bmsDenSection (l := l) (s := s) bD v : K),
            Divisor.mem_integers_of_mem_riemannRochSpace
              (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) (bmsDenSection bD v).2⟩ :
            (P j).integers) =
            ⟨(Λ : K), Divisor.mem_integers_of_mem_riemannRochSpace
              (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) Λ.2⟩ :=
          Subtype.ext (by rw [hΛ_eq])
        rw [hNcoe, hΛcoe]; exact hrel ⟨t.1, ht⟩ j
      · have hN0 : bmsNumSection (s' := s') bN t v = 0 := by
          rw [bmsNumSection_def]
          exact Finset.sum_eq_zero fun c _ ↦ by simp [v, Nat.not_lt.mpr ht]
        have h0 : (⟨(bmsNumSection (s' := s') bN t v : K),
            Divisor.mem_integers_of_mem_riemannRochSpace
              (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) (bmsNumSection bN t v).2⟩ :
            (P j).integers) = 0 := Subtype.ext (by simp [hN0])
        rw [h0, map_zero]
    have hv0 : v ≠ 0 := by
      intro hvz; apply hΛ0
      have hden0 : bmsDenSection (l := l) (s := s) bD v = 0 := by
        rw [bmsDenSection_def]
        exact Finset.sum_eq_zero fun c _ ↦ by
          rw [congrFun hvz (Sum.inr c), Pi.zero_apply, zero_smul]
      rw [← hΛ_eq, hden0, ZeroMemClass.coe_zero]
    refine ⟨v, hv_ker, hv0, t0, fun hdiv ↦ ht0 ?_⟩
    rw [bmsRecoveredProj_def, hΛ_eq, hN_eq ⟨t0.1, Nat.lt_of_lt_of_le t0.2 hm⟩ t0.2] at hdiv
    exact ((div_eq_iff hΛ0).mp hdiv).trans (mul_comm _ _)
  · rintro ⟨v, hv_ker, hv0, t0, ht0⟩
    have hΛ0 : (bmsDenSection (l := l) (s := s) bD v : K) ≠ 0 :=
      bmsDenSection_ne_zero_of_mem_ker hK hPinf hPinj hP hPne hdeg bN bD w hv_ker hv0
    rw [hasSpuriousBMSSolution_iff]
    refine ⟨bmsDenSection (l := l) (s := s) bD v,
      fun t ↦ bmsNumSection (s' := s') bN ⟨t.1, Nat.lt_of_lt_of_le t.2 hm⟩ v,
      hΛ0, fun t j ↦ ((mem_ker_bmsFullMatrix_iff hP hPne bN bD w v).mp hv_ker).1
        ⟨t.1, Nat.lt_of_lt_of_le t.2 hm⟩ t.2 j, t0, fun heq ↦ ht0 ?_⟩
    rw [bmsRecoveredProj_def, heq, mul_div_cancel_left₀ _ hΛ0]

end BMSKernelBridge

section CountingSurjection

private theorem evalAtPoint_smul {P_inf P : Place B K} (hP : P.degree = 1) (hPne : P ≠ P_inf)
    {d : ℕ} (a : B) (g : riemannRochSpace ((d : ℤ) • WeilDivisor.ofPoint P_inf)) :
    evalAtPoint hP hPne (a • g) = a * evalAtPoint hP hPne g := by
  have hsub : (⟨((a • g : riemannRochSpace ((d : ℤ) • WeilDivisor.ofPoint P_inf)) : K),
      Divisor.mem_integers_of_mem_riemannRochSpace
        (coeff_zsmul_ofPoint_eq_zero_of_ne hPne _) (a • g).2⟩ : P.integers) =
      a • ⟨(g : K), Divisor.mem_integers_of_mem_riemannRochSpace
        (coeff_zsmul_ofPoint_eq_zero_of_ne hPne _) g.2⟩ :=
    Subtype.ext (by simp [Algebra.smul_def])
  rw [evalAtPoint, hsub, AlgHom.map_smul_of_tower, smul_eq_mul, evalAtPoint]

private theorem spuriousWitness [Fintype B]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (f : riemannRochSpace (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)))
    (e α : ℕ) (E : Finset ι) {y : ↥E → {v : Fin m → B // v ≠ 0}}
    (hy : y ∈ badBMSErrors hexK hcc hK hP hPne hm ζ p hpP f e α E) :
    ∃ (Λ : riemannRochSpace (((genus B K + e : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf))
      (N : Fin m →
        riemannRochSpace (((genus B K + e + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)),
      (Λ : K) ≠ 0 ∧
      (∀ (t : Fin m) (j : ι), evalAtPoint (hP j) (hPne j) (N t) =
        ((P j).evalAtRational (hP j)
          ⟨virtualProjFun hexK hcc hK hm ζ p t f,
            virtualProjFun_mem_integers hexK hcc hK hm ζ p t f
              (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) (hpP t j)⟩ +
          extendErrorByZero E y j t) * evalAtPoint (hP j) (hPne j) Λ) ∧
      (∃ t : Fin m, (N t : K) ≠ (Λ : K) * virtualProjFun hexK hcc hK hm ζ p t f) :=
  (hasSpuriousBMSSolution_iff hexK hcc hK hP hPne hm ζ p hpP f e α _).mp
    ((mem_badBMSErrors_iff hexK hcc hK hP hPne hm ζ p hpP f e α E y).mp hy)

private noncomputable def spuriousSupport [Fintype B]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (f : riemannRochSpace (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)))
    (e α : ℕ) (E : Finset ι) (y : ↥E → {v : Fin m → B // v ≠ 0}) : Finset ι := by
  classical
  exact if hy : y ∈ badBMSErrors hexK hcc hK hP hPne hm ζ p hpP f e α E then
    let Λ := (spuriousWitness hexK hcc hK hP hPne hm ζ p hpP f e α E hy).choose
    E.filter fun j ↦ evalAtPoint (hP j) (hPne j) Λ ≠ 0
  else ∅

private theorem mem_spuriousSupport_iff [Fintype B]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (f : riemannRochSpace (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)))
    (e α : ℕ) (E : Finset ι) {y : ↥E → {v : Fin m → B // v ≠ 0}}
    (hy : y ∈ badBMSErrors hexK hcc hK hP hPne hm ζ p hpP f e α E) (j : ι) :
    j ∈ spuriousSupport hexK hcc hK hP hPne hm ζ p hpP f e α E y ↔
      j ∈ E ∧ evalAtPoint (hP j) (hPne j)
        (spuriousWitness hexK hcc hK hP hPne hm ζ p hpP f e α E hy).choose ≠ 0 := by
  classical
  rw [spuriousSupport, dite_eq_left hy, Finset.mem_filter]

private theorem qt_mem_ambient_and_eval [Fintype B]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (f : riemannRochSpace (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)))
    {e α : ℕ} (hTt : ∀ t : Fin m, virtualProjFun hexK hcc hK hm ζ p t f ∈
      riemannRochSpace ((α : ℤ) • WeilDivisor.ofPoint P_inf))
    (E : Finset ι) {y : ↥E → {v : Fin m → B // v ≠ 0}}
    (hy : y ∈ badBMSErrors hexK hcc hK hP hPne hm ζ p hpP f e α E) (t : Fin m) :
    let hsp := (spuriousWitness hexK hcc hK hP hPne hm ζ p hpP f e α E hy).choose_spec
    let Λ := (spuriousWitness hexK hcc hK hP hPne hm ζ p hpP f e α E hy).choose
    let N := Classical.choose hsp
    let Q : K := (N t : K) - (Λ : K) * virtualProjFun hexK hcc hK hm ζ p t f
    ∃ hQ : Q ∈ riemannRochSpace (((genus B K + e + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf),
      ∀ j : ι, evalAtPoint (hP j) (hPne j) ⟨Q, hQ⟩ =
        extendErrorByZero E y j t * evalAtPoint (hP j) (hPne j) Λ := by
  intro hsp Λ N Q
  have hQ : Q ∈ riemannRochSpace (((genus B K + e + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf) := by
    have hdiv : (((genus B K + e : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf +
        (α : ℤ) • WeilDivisor.ofPoint P_inf) =
        ((genus B K + e + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf := by
      rw [← add_smul, ← Nat.cast_add]
    exact sub_mem (N t).2 (hdiv ▸ mul_mem_riemannRochSpace_add Λ.2 (hTt t))
  refine ⟨hQ, fun j ↦ ?_⟩
  have hrel : evalAtPoint (hP j) (hPne j) (N t) =
      ((P j).evalAtRational (hP j)
        ⟨virtualProjFun hexK hcc hK hm ζ p t f,
          virtualProjFun_mem_integers hexK hcc hK hm ζ p t f
            (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) (hpP t j)⟩ +
        extendErrorByZero E y j t) * evalAtPoint (hP j) (hPne j) Λ :=
    (Classical.choose_spec hsp).2.1 t j
  have hsplit : (⟨Q, Divisor.mem_integers_of_mem_riemannRochSpace
      (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) hQ⟩ : (P j).integers) =
      ⟨(N t : K), Divisor.mem_integers_of_mem_riemannRochSpace
        (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) (N t).2⟩ -
      ⟨(Λ : K), Divisor.mem_integers_of_mem_riemannRochSpace
        (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) Λ.2⟩ *
      ⟨virtualProjFun hexK hcc hK hm ζ p t f,
        virtualProjFun_mem_integers hexK hcc hK hm ζ p t f
          (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) (hpP t j)⟩ := Subtype.ext rfl
  change (P j).evalAtRational (hP j) ⟨Q, _⟩ = _
  rw [hsplit, map_sub, map_mul]
  change evalAtPoint (hP j) (hPne j) (N t) - evalAtPoint (hP j) (hPne j) Λ * _ = _
  rw [hrel]; dsimp [evalAtPoint]; ring

private theorem spuriousSupport_subset_and_nonempty [Fintype B] [Fintype ι]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} (hPinf : P_inf.degree = 1)
    {P : ι → Place B K} (hPinj : Function.Injective P)
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m e α : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (f : riemannRochSpace (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)))
    (hTt : ∀ t : Fin m, virtualProjFun hexK hcc hK hm ζ p t f ∈
      riemannRochSpace ((α : ℤ) • WeilDivisor.ofPoint P_inf))
    (hdeg : (genus B K + e + α : ℤ) < Fintype.card ι) (E : Finset ι)
    {y : ↥E → {v : Fin m → B // v ≠ 0}}
    (hy : y ∈ badBMSErrors hexK hcc hK hP hPne hm ζ p hpP f e α E) :
    let S := spuriousSupport hexK hcc hK hP hPne hm ζ p hpP f e α E y
    S ⊆ E ∧ S.Nonempty := by
  classical
  intro S
  refine ⟨fun j hj ↦ ((mem_spuriousSupport_iff hexK hcc hK hP hPne hm ζ p hpP f e α E hy j).mp
    hj).1, ?_⟩
  by_contra hSempty
  rw [Finset.not_nonempty_iff_eq_empty] at hSempty
  have hw := spuriousWitness hexK hcc hK hP hPne hm ζ p hpP f e α E hy
  obtain ⟨t0, ht0⟩ := hw.choose_spec.choose_spec.2.2
  obtain ⟨hQ0_amb, hQ0_eval⟩ := qt_mem_ambient_and_eval hexK hcc hK hP hPne hm ζ p hpP f hTt
    E hy t0
  have hQ0_zero : ∀ j ∉ (∅ : Finset ι), (P j).evalAtRational (hP j)
      ⟨_, Divisor.mem_integers_of_mem_riemannRochSpace
        (coeff_zsmul_ofPoint_eq_zero_of_ne (hPne j) _) hQ0_amb⟩ = 0 := by
    intro j _
    change evalAtPoint (hP j) (hPne j) ⟨_, hQ0_amb⟩ = 0
    rw [hQ0_eval j]
    by_cases hjE : j ∈ E
    · have hjS : j ∉ S := hSempty ▸ Finset.notMem_empty j
      have hΛj0 : evalAtPoint (hP j) (hPne j) hw.choose = 0 := by
        by_contra hne
        exact hjS ((mem_spuriousSupport_iff hexK hcc hK hP hPne hm ζ p hpP f e α E hy j).mpr
          ⟨hjE, hne⟩)
      rw [hΛj0, mul_zero]
    · rw [extendErrorByZero_of_notMem y hjE, Pi.zero_apply, zero_mul]
  have hQ0_space := mem_bmsSpuriousSpace_of_eval_eq_zero (S := ∅) hPinj hP hPne hQ0_amb hQ0_zero
  rw [bmsSpuriousSpace_empty_eq_bot hK hPinf hP hdeg, Submodule.mem_bot] at hQ0_space
  exact ht0 (sub_eq_zero.mp hQ0_space)

private noncomputable def encodeSpurious [Fintype B] [Fintype ι] [DecidableEq ι]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} {P : ι → Place B K}
    (hPinj : Function.Injective P) (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m : ℕ} (e α : ℕ) (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (f : riemannRochSpace (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)))
    (hTt : ∀ t : Fin m, virtualProjFun hexK hcc hK hm ζ p t f ∈
      riemannRochSpace ((α : ℤ) • WeilDivisor.ofPoint P_inf))
    (E S : Finset ι) (j0 : ι) (hj0 : j0 ∈ S)
    (y : {y : ↥E → {v : Fin m → B // v ≠ 0} //
      y ∈ (badBMSErrors hexK hcc hK hP hPne hm ζ p hpP f e α E).filter
        fun z ↦ spuriousSupport hexK hcc hK hP hPne hm ζ p hpP f e α E z = S}) :
    (↥(S.erase j0) → Bˣ) × {Q : Fin m → bmsSpuriousSpace P_inf P e α S // Q ≠ 0} ×
      (↥(E \ S) → {v : Fin m → B // v ≠ 0}) :=
  have hyBad : y.1 ∈ badBMSErrors hexK hcc hK hP hPne hm ζ p hpP f e α E :=
    (Finset.mem_filter.mp y.2).1
  have hySup : spuriousSupport hexK hcc hK hP hPne hm ζ p hpP f e α E y.1 = S :=
    (Finset.mem_filter.mp y.2).2
  let hw := spuriousWitness hexK hcc hK hP hPne hm ζ p hpP f e α E hyBad
  let Λ := hw.choose
  let N := hw.choose_spec.choose
  let c : B := evalAtPoint (hP j0) (hPne j0) Λ
  have hc0 : c ≠ 0 := ((mem_spuriousSupport_iff hexK hcc hK hP hPne hm ζ p hpP f e α E hyBad
    j0).mp (by rwa [hySup])).2
  let μ : ↥(S.erase j0) → Bˣ := fun j ↦
    have hj_mem := (mem_spuriousSupport_iff hexK hcc hK hP hPne hm ζ p hpP f e α E hyBad
      j.1).mp (by rw [hySup]; exact Finset.mem_of_mem_erase j.2)
    Units.mk0 (c⁻¹ * evalAtPoint (hP j.1) (hPne j.1) Λ) (mul_ne_zero (inv_ne_zero hc0) hj_mem.2)
  let Qfun : Fin m → K := fun t ↦
    c⁻¹ • ((N t : K) - (Λ : K) * virtualProjFun hexK hcc hK hm ζ p t f)
  have hQmem : ∀ t : Fin m, Qfun t ∈ bmsSpuriousSpace P_inf P e α S := fun t ↦ by
    obtain ⟨hQt_amb, hQt_eval⟩ := qt_mem_ambient_and_eval hexK hcc hK hP hPne hm ζ p hpP f hTt
      E hyBad t
    refine Submodule.smul_mem _ c⁻¹ (mem_bmsSpuriousSpace_of_eval_eq_zero hPinj hP hPne hQt_amb
      fun j hjS ↦ ?_)
    change evalAtPoint (hP j) (hPne j) ⟨_, hQt_amb⟩ = 0
    rw [hQt_eval j]
    by_cases hjE : j ∈ E
    · have hj_not_sup : j ∉ spuriousSupport hexK hcc hK hP hPne hm ζ p hpP f e α E y.1 := by
        rwa [hySup]
      have hΛj0 : evalAtPoint (hP j) (hPne j) Λ = 0 := by
        by_contra hne
        exact hj_not_sup ((mem_spuriousSupport_iff hexK hcc hK hP hPne hm ζ p hpP f e α E hyBad
          j).mpr ⟨hjE, hne⟩)
      rw [hΛj0, mul_zero]
    · rw [extendErrorByZero_of_notMem y.1 hjE, Pi.zero_apply, zero_mul]
  have hQne : (fun t ↦ (⟨Qfun t, hQmem t⟩ : bmsSpuriousSpace P_inf P e α S)) ≠ 0 := by
    obtain ⟨t0, ht0⟩ := hw.choose_spec.choose_spec.2.2
    intro h0
    have ht0_eq := congrArg (fun g : Fin m → bmsSpuriousSpace P_inf P e α S ↦ (g t0 : K)) h0
    dsimp [Qfun] at ht0_eq
    rw [Algebra.smul_def, mul_eq_zero, map_eq_zero, inv_eq_zero] at ht0_eq
    exact ht0_eq.elim hc0 (fun hdiff ↦ ht0 (sub_eq_zero.mp hdiff))
  (μ, ⟨fun t ↦ ⟨Qfun t, hQmem t⟩, hQne⟩, fun j ↦ y.1 ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩)

private noncomputable def decodeSpurious [Fintype ι] [DecidableEq ι]
    (P_inf : Place B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    (hPne : ∀ j, P j ≠ P_inf) (m e α : ℕ) (E S : Finset ι) (j0 : ι)
    (d : (↥(S.erase j0) → Bˣ) × {Q : Fin m → bmsSpuriousSpace P_inf P e α S // Q ≠ 0} ×
      (↥(E \ S) → {v : Fin m → B // v ≠ 0})) :
    ↥E → Fin m → B := fun j ↦
  if hjS : j.1 ∈ S then
    let qEval : Fin m → B := fun t ↦ evalAtPoint (hP j.1) (hPne j.1)
      ⟨(d.2.1.1 t : K), bmsSpuriousSpace_le_ambient P_inf P e α S (d.2.1.1 t).2⟩
    if hj0' : j.1 = j0 then qEval
    else fun t ↦ qEval t * ((d.1 ⟨j.1, Finset.mem_erase.mpr ⟨hj0', hjS⟩⟩ : Bˣ) : B)⁻¹
  else (d.2.2 ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, hjS⟩⟩).1

private theorem encodeSpurious_injective [Fintype B] [Fintype ι] [DecidableEq ι]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} {P : ι → Place B K}
    (hPinj : Function.Injective P) (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m : ℕ} (e α : ℕ) (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (f : riemannRochSpace (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)))
    (hTt : ∀ t : Fin m, virtualProjFun hexK hcc hK hm ζ p t f ∈
      riemannRochSpace ((α : ℤ) • WeilDivisor.ofPoint P_inf))
    (E S : Finset ι) (j0 : ι) (hj0 : j0 ∈ S) :
    Function.Injective
      (encodeSpurious hexK hcc hK hPinj hP hPne e α hm ζ p hpP f hTt E S j0 hj0) := by
  have hdec : ∀ y,
      decodeSpurious P_inf hP hPne m e α E S j0
        (encodeSpurious hexK hcc hK hPinj hP hPne e α hm ζ p hpP f hTt E S j0 hj0 y) =
      fun j : ↥E ↦ (y.1 j).1 := by
    intro y; ext j t
    have hyBad : y.1 ∈ badBMSErrors hexK hcc hK hP hPne hm ζ p hpP f e α E :=
      (Finset.mem_filter.mp y.2).1
    have hySup : spuriousSupport hexK hcc hK hP hPne hm ζ p hpP f e α E y.1 = S :=
      (Finset.mem_filter.mp y.2).2
    set hw := spuriousWitness hexK hcc hK hP hPne hm ζ p hpP f e α E hyBad
    set Λ := hw.choose
    set N := hw.choose_spec.choose
    set c : B := evalAtPoint (hP j0) (hPne j0) Λ
    have hc0 : c ≠ 0 := ((mem_spuriousSupport_iff hexK hcc hK hP hPne hm ζ p hpP f e α E hyBad
      j0).mp (by rwa [hySup])).2
    dsimp only [decodeSpurious, encodeSpurious]
    by_cases hjS : j.1 ∈ S
    · rw [dite_eq_left hjS]
      have hQ_eval : ∀ hmem :
          c⁻¹ • ((N t : K) - (Λ : K) * virtualProjFun hexK hcc hK hm ζ p t f) ∈
            riemannRochSpace (((genus B K + e + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf),
          evalAtPoint (hP j.1) (hPne j.1)
            ⟨c⁻¹ • ((N t : K) - (Λ : K) * virtualProjFun hexK hcc hK hm ζ p t f), hmem⟩ =
          (y.1 j).1 t * (c⁻¹ * evalAtPoint (hP j.1) (hPne j.1) Λ) := by
        intro hmem
        obtain ⟨hQt_amb, hQt_eval⟩ := qt_mem_ambient_and_eval hexK hcc hK hP hPne hm ζ p hpP f
          hTt E hyBad t
        have hsec : (⟨c⁻¹ • ((N t : K) - (Λ : K) * virtualProjFun hexK hcc hK hm ζ p t f),
            hmem⟩ :
            riemannRochSpace (((genus B K + e + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)) =
            c⁻¹ • ⟨(N t : K) - (Λ : K) * virtualProjFun hexK hcc hK hm ζ p t f, hQt_amb⟩ :=
          Subtype.ext rfl
        rw [hsec, evalAtPoint_smul, hQt_eval j.1, extendErrorByZero_of_mem y.1 j.2]; ring
      by_cases hj0' : j.1 = j0
      · rw [dite_eq_left hj0', hQ_eval _]
        have hc_eq : evalAtPoint (hP j.1) (hPne j.1) Λ = c := by subst hj0'; rfl
        rw [hc_eq, inv_mul_cancel₀ hc0, mul_one]
      · rw [dite_eq_right hj0', hQ_eval _]
        set v_j : B := evalAtPoint (hP j.1) (hPne j.1) Λ
        have hv_j0 : v_j ≠ 0 := ((mem_spuriousSupport_iff hexK hcc hK hP hPne hm ζ p hpP f e α E
          hyBad j.1).mp (by rwa [hySup])).2
        have hcv0 : c⁻¹ * v_j ≠ 0 := mul_ne_zero (inv_ne_zero hc0) hv_j0
        change (y.1 j).1 t * (c⁻¹ * v_j) * (c⁻¹ * v_j)⁻¹ = (y.1 j).1 t
        rw [mul_assoc, mul_inv_cancel₀ hcv0, mul_one]
    · rw [dite_eq_right hjS]
  intro y₁ y₂ heq
  have hd := congrArg (decodeSpurious P_inf hP hPne m e α E S j0) heq
  rw [hdec y₁, hdec y₂] at hd
  exact Subtype.ext (funext fun j ↦ Subtype.ext (congrFun hd j))

/-- Exact finite-field upper bound on the number of nonzero error arrays on `E` of size `e`
that produce a spurious BMS solution (`card_badBMSErrors_le`). -/
theorem card_badBMSErrors_le [Fintype B] [Fintype ι]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} (hPinf : P_inf.degree = 1)
    {P : ι → Place B K} (hPinj : Function.Injective P)
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m e α : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (f : riemannRochSpace (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)))
    (hTt : ∀ t : Fin m, virtualProjFun hexK hcc hK hm ζ p t f ∈
      riemannRochSpace ((α : ℤ) • WeilDivisor.ofPoint P_inf))
    (hdeg : (genus B K + e + α : ℤ) < Fintype.card ι)
    (E : Finset ι) (hEcard : E.card = e) :
    (badBMSErrors hexK hcc hK hP hPne hm ζ p hpP f e α E).card ≤
      ∑ k ∈ Finset.Icc 1 e,
        e.choose k * (Fintype.card B - 1) ^ (k - 1) *
          (Fintype.card B ^ m - 1) ^ (e - k) *
          (Fintype.card B ^ (m * Int.toNat (max 0
            ((genus B K + e + α : ℤ) - Fintype.card ι + k + 1))) - 1) := by
  classical
  let Bad := badBMSErrors hexK hcc hK hP hPne hm ζ p hpP f e α E
  let sup := spuriousSupport hexK hcc hK hP hPne hm ζ p hpP f e α E
  let q := Fintype.card B
  have hcover : Bad ⊆ (Finset.Icc 1 e).biUnion fun k ↦
      (E.powersetCard k).biUnion fun S ↦ Bad.filter fun y ↦ sup y = S := by
    intro y hy
    obtain ⟨hSE, hSne⟩ := spuriousSupport_subset_and_nonempty hexK hcc hK hPinf hPinj hP hPne
      hm ζ p hpP f hTt hdeg E hy
    exact Finset.mem_biUnion.mpr ⟨(sup y).card,
      Finset.mem_Icc.mpr ⟨hSne.card_pos, hEcard ▸ Finset.card_le_card hSE⟩,
      Finset.mem_biUnion.mpr ⟨sup y, Finset.mem_powersetCard.mpr ⟨hSE, rfl⟩,
        Finset.mem_filter.mpr ⟨hy, rfl⟩⟩⟩
  refine (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans ?_)
  refine Finset.sum_le_sum fun k hk ↦ Finset.card_biUnion_le.trans ?_
  have hterm : ∀ S ∈ E.powersetCard k,
      (Bad.filter fun y ↦ sup y = S).card ≤
        (q - 1) ^ (k - 1) * (q ^ m - 1) ^ (e - k) *
          (q ^ (m * Int.toNat (max 0 ((genus B K + e + α : ℤ) - Fintype.card ι + k + 1))) -
            1) := by
    intro S hS; rw [Finset.mem_powersetCard] at hS; rcases hS with ⟨hSE, hSk⟩
    have hSne : S.Nonempty := Finset.card_pos.mp (by have := (Finset.mem_Icc.mp hk).1; omega)
    let j0 := Classical.choose hSne; have hj0 : j0 ∈ S := Classical.choose_spec hSne
    let L := bmsSpuriousSpace P_inf P e α S
    have _ : Module.Finite B L := finiteDimensional_riemannRochSpace hK _
    have _ : Finite L := Module.finite_of_finite B
    let _ : Fintype L := Fintype.ofFinite L
    have hcard_le := Fintype.card_le_of_injective _ (encodeSpurious_injective hexK hcc hK hPinj
      hP hPne e α hm ζ p hpP f hTt E S j0 hj0)
    rw [Fintype.card_coe] at hcard_le; refine hcard_le.trans ?_
    have hμ : Fintype.card (↥(S.erase j0) → Bˣ) = (q - 1) ^ (k - 1) := by
      rw [Fintype.card_fun, Fintype.card_units, Fintype.card_coe, Finset.card_erase_of_mem hj0,
        hSk]
    have hRest : Fintype.card (↥(E \ S) → {v : Fin m → B // v ≠ 0}) =
        (q ^ m - 1) ^ (e - k) := by
      rw [Fintype.card_fun, Fintype.card_coe, Finset.card_sdiff_of_subset hSE, hEcard, hSk,
        card_ne_zero_eq, Fintype.card_fun, Fintype.card_fin]
    have hQcard : Fintype.card {Q : Fin m → L // Q ≠ 0} ≤
        q ^ (m * Int.toNat (max 0 ((genus B K + e + α : ℤ) - Fintype.card ι + k + 1))) - 1 := by
      rw [card_ne_zero_eq, Fintype.card_fun, Fintype.card_fin,
        Module.card_eq_pow_finrank (K := B) (V := L)]
      have hfin_le := finrank_bmsSpuriousSpace_le hK hexK hPinf hP e α S; rw [hSk] at hfin_le
      have hpow_le : q ^ (Module.finrank B L * m) ≤
          q ^ (m * Int.toNat (max 0 ((genus B K + e + α : ℤ) - Fintype.card ι + k + 1))) := by
        rw [mul_comm (Module.finrank B L) m]
        exact Nat.pow_le_pow_right Fintype.card_pos (Nat.mul_le_mul_left m hfin_le)
      rw [← pow_mul]; exact Nat.sub_le_sub_right hpow_le 1
    rw [Fintype.card_prod, Fintype.card_prod, hμ, hRest, mul_comm (Fintype.card _), ← mul_assoc]
    exact Nat.mul_le_mul_left _ hQcard
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [Finset.sum_const, Finset.card_powersetCard, hEcard, smul_eq_mul]; ring

end CountingSurjection

end SpuriousBMSSolutions

section FailureProbabilityBound

/-- Generalized binomial algebra bound converting the counting sum over `k ∈ Icc 1 e'`
(with spurious-space ambient parameter `e ≥ e'`) into
`((q^(m+1) - 1) / (q^m - 1))^e / ((q - 1) * q^(m * D))` for `D := (n : ℤ) - g - e - α - 1`. -/
theorem sum_choose_bound_le_of_le {q m e' e n g α : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m)
    (hle : e' ≤ e) :
    ((∑ k ∈ Finset.Icc 1 e',
        e'.choose k * (q - 1) ^ (k - 1) * (q ^ m - 1) ^ (e' - k) *
          (q ^ (m * Int.toNat (max 0 ((g + e + α : ℤ) - n + k + 1))) - 1) : ℕ) : ℝ) /
        ((q : ℝ) ^ m - 1) ^ e' ≤
      (((q : ℝ) ^ (m + 1) - 1) / ((q : ℝ) ^ m - 1)) ^ e /
        (((q : ℝ) - 1) * (q : ℝ) ^ ((m : ℝ) * (((n : ℤ) - g - e - α - 1 : ℤ) : ℝ))) := by
  let D : ℤ := (n : ℤ) - g - e - α - 1
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hqm_gt1 : (1 : ℝ) < (q : ℝ) ^ m :=
    one_lt_pow₀ (by exact_mod_cast (by omega : 1 < q)) (by omega)
  have hqmm1_pos : (0 : ℝ) < (q : ℝ) ^ m - 1 := by linarith
  have hqm1_nat : 1 ≤ q := by omega
  have hqmm1_nat : 1 ≤ q ^ m := Nat.one_le_pow m q hqm1_nat
  let r : ℝ := ((q : ℝ) - 1) * (q : ℝ) ^ m / ((q : ℝ) ^ m - 1)
  have hr_pos : 0 < r := div_pos (mul_pos hqm1_pos (pow_pos hq_pos m)) hqmm1_pos
  have hterm_le : ∀ k ∈ Finset.Icc 1 e',
      ((e'.choose k * (q - 1) ^ (k - 1) * (q ^ m - 1) ^ (e' - k) *
          (q ^ (m * Int.toNat (max 0 ((g + e + α : ℤ) - n + k + 1))) - 1) : ℕ) : ℝ) /
        ((q : ℝ) ^ m - 1) ^ e' ≤
      (e'.choose k : ℝ) * r ^ k / (((q : ℝ) - 1) * (q : ℝ) ^ ((m : ℝ) * (D : ℝ))) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hke : k ≤ e' := (Finset.mem_Icc.mp hk).2
    let d_k : ℕ := Int.toNat (max 0 ((g + e + α : ℤ) - n + k + 1))
    have hpow_nat : 1 ≤ q ^ (m * d_k) := Nat.one_le_pow _ _ hqm1_nat
    have hcast_term : ((e'.choose k * (q - 1) ^ (k - 1) * (q ^ m - 1) ^ (e' - k) *
          (q ^ (m * d_k) - 1) : ℕ) : ℝ) =
        (e'.choose k : ℝ) * ((q : ℝ) - 1) ^ (k - 1) * ((q : ℝ) ^ m - 1) ^ (e' - k) *
          ((q : ℝ) ^ (m * d_k) - 1) := by
      push_cast [Nat.cast_sub hqm1_nat, Nat.cast_sub hqmm1_nat, Nat.cast_sub hpow_nat]; ring
    rw [hcast_term]
    by_cases hkD : (k : ℤ) ≤ D
    · have hdk0 : d_k = 0 := by
        dsimp only [d_k, D] at *
        rw [max_eq_left (by omega : (g + e + α : ℤ) - n + k + 1 ≤ 0)]; rfl
      rw [hdk0, mul_zero, pow_zero, sub_self, mul_zero, zero_div]
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr_pos.le k))
        (mul_nonneg hqm1_pos.le (Real.rpow_nonneg hq_pos.le _))
    · have hDlt : D < k := Int.lt_of_not_ge hkD
      have hdiff_pos : 0 ≤ (g + e + α : ℤ) - n + k + 1 := by dsimp [D] at hDlt; omega
      have hdk_int : (d_k : ℤ) = (k : ℤ) - D := by
        dsimp only [d_k, D] at *
        rw [max_eq_right hdiff_pos, Int.toNat_of_nonneg hdiff_pos]; omega
      have hdk_sub1 : (q : ℝ) ^ (m * d_k) - 1 ≤
          (q : ℝ) ^ (m * k) / (q : ℝ) ^ ((m : ℝ) * (D : ℝ)) := by
        refine (sub_le_self _ zero_le_one).trans_eq ?_
        have hexp : ((m * d_k : ℕ) : ℝ) = (m : ℝ) * (k : ℝ) - (m : ℝ) * (D : ℝ) := by
          have := congrArg (fun z : ℤ ↦ ((m : ℝ) * (z : ℝ))) hdk_int
          push_cast at this ⊢; linarith
        rw [← Real.rpow_natCast (q : ℝ) (m * d_k), hexp, Real.rpow_sub hq_pos,
          ← Nat.cast_mul, Real.rpow_natCast]
      have hleft_nn : 0 ≤ (e'.choose k : ℝ) * ((q : ℝ) - 1) ^ (k - 1) *
          ((q : ℝ) ^ m - 1) ^ (e' - k) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hqm1_pos.le _))
          (pow_nonneg hqmm1_pos.le _)
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdk_sub1 hleft_nn)
        (pow_nonneg hqmm1_pos.le e')).trans_eq ?_
      have hk_split : ((q : ℝ) - 1) ^ k = ((q : ℝ) - 1) ^ (k - 1) * ((q : ℝ) - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
      have he_split : ((q : ℝ) ^ m - 1) ^ e' =
          ((q : ℝ) ^ m - 1) ^ (e' - k) * ((q : ℝ) ^ m - 1) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hke]
      have hqD_ne : (q : ℝ) ^ ((m : ℝ) * (D : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hq_pos _).ne'
      dsimp only [r]; rw [div_pow, mul_pow, hk_split, he_split, pow_mul (q : ℝ) m k]
      field_simp [hqm1_pos.ne', hqmm1_pos.ne', hqD_ne]
  have hr_add_one : r + 1 = ((q : ℝ) ^ (m + 1) - 1) / ((q : ℝ) ^ m - 1) := by
    dsimp only [r]; rw [div_add_one hqmm1_pos.ne', pow_succ']; ring
  have hsum_bin : ∑ k ∈ Finset.Icc 1 e', (e'.choose k : ℝ) * r ^ k ≤ (r + 1) ^ e := by
    have hsub : Finset.Icc 1 e' ⊆ Finset.range (e' + 1) := fun k hk ↦
      Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega)
    have hle' : ∑ k ∈ Finset.Icc 1 e', (e'.choose k : ℝ) * r ^ k ≤
        ∑ k ∈ Finset.range (e' + 1), (e'.choose k : ℝ) * r ^ k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr_pos.le k)
    have hpow_e' : (r + 1) ^ e' ≤ (r + 1) ^ e := pow_le_pow_right₀ (by linarith) hle
    refine hle'.trans (le_trans (le_of_eq ?_) hpow_e')
    rw [add_pow]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one, mul_comm]
  have hsum_eq :
      ((∑ k ∈ Finset.Icc 1 e', e'.choose k * (q - 1) ^ (k - 1) * (q ^ m - 1) ^ (e' - k) *
          (q ^ (m * Int.toNat (max 0 ((g + e + α : ℤ) - n + k + 1))) - 1) : ℕ) : ℝ) /
        ((q : ℝ) ^ m - 1) ^ e' =
      ∑ k ∈ Finset.Icc 1 e',
        ((e'.choose k * (q - 1) ^ (k - 1) * (q ^ m - 1) ^ (e' - k) *
          (q ^ (m * Int.toNat (max 0 ((g + e + α : ℤ) - n + k + 1))) - 1) : ℕ) : ℝ) /
          ((q : ℝ) ^ m - 1) ^ e' := by push_cast; rw [Finset.sum_div]
  rw [hsum_eq]
  refine (Finset.sum_le_sum hterm_le).trans ?_
  rw [← Finset.sum_div, ← hr_add_one]
  exact div_le_div_of_nonneg_right hsum_bin
    (mul_nonneg hqm1_pos.le (Real.rpow_nonneg hq_pos.le _))

/-- Binomial algebra bound converting the exact counting sum over `k ∈ Icc 1 e` into the
closed-form ratio `((q^(m+1) - 1) / (q^m - 1))^e / ((q - 1) * q^(m * D))` for
`D := (n : ℤ) - g - e - α - 1`. -/
theorem sum_choose_bound_le {q m e n g α : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    ((∑ k ∈ Finset.Icc 1 e,
        e.choose k * (q - 1) ^ (k - 1) * (q ^ m - 1) ^ (e - k) *
          (q ^ (m * Int.toNat (max 0 ((g + e + α : ℤ) - n + k + 1))) - 1) : ℕ) : ℝ) /
        ((q : ℝ) ^ m - 1) ^ e ≤
      (((q : ℝ) ^ (m + 1) - 1) / ((q : ℝ) ^ m - 1)) ^ e /
        (((q : ℝ) - 1) * (q : ℝ) ^ ((m : ℝ) * (((n : ℤ) - g - e - α - 1 : ℤ) : ℝ))) :=
  sum_choose_bound_le_of_le hq hm le_rfl

/-- Virtual-projection BMS logarithmic ratio
`log ((q^{m+1} - 1) / (q^m - 1)) / log q` for `m` virtual projections over `𝔽_q`. -/
noncomputable def vpBmsRatioLog (q m : ℕ) : ℝ :=
  Real.log (((q : ℝ) ^ (m + 1) - 1) / ((q : ℝ) ^ m - 1)) / Real.log (q : ℝ)

theorem vpBmsRatioLog_def (q m : ℕ) :
    vpBmsRatioLog q m =
      Real.log (((q : ℝ) ^ (m + 1) - 1) / ((q : ℝ) ^ m - 1)) / Real.log (q : ℝ) := by rfl

/-- Virtual-projection BMS error-rate slope `m / (m + vpBmsRatioLog q m)`. -/
noncomputable def vpBmsSlope (q m : ℕ) : ℝ :=
  (m : ℝ) / ((m : ℝ) + vpBmsRatioLog q m)

theorem vpBmsSlope_def (q m : ℕ) :
    vpBmsSlope q m = (m : ℝ) / ((m : ℝ) + vpBmsRatioLog q m) := by rfl

theorem one_lt_vpBmsRatioLog {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    1 < vpBmsRatioLog q m := by
  have hq_gt1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hqm_gt1 : (1 : ℝ) < (q : ℝ) ^ m := one_lt_pow₀ hq_gt1 (by omega)
  have hq_lt_ratio : (q : ℝ) < ((q : ℝ) ^ (m + 1) - 1) / ((q : ℝ) ^ m - 1) := by
    rw [lt_div_iff₀ (by linarith), pow_succ']; linarith
  rw [vpBmsRatioLog_def, one_lt_div (Real.log_pos hq_gt1)]
  exact Real.log_lt_log (by linarith) hq_lt_ratio

theorem vpBmsSlope_pos {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) : 0 < vpBmsSlope q m :=
  div_pos (by exact_mod_cast hm) (by have := one_lt_vpBmsRatioLog hq hm; linarith)

theorem rpow_vpBmsRatioLog {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    (q : ℝ) ^ vpBmsRatioLog q m = ((q : ℝ) ^ (m + 1) - 1) / ((q : ℝ) ^ m - 1) := by
  have hq_gt1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hqm_gt1 : (1 : ℝ) < (q : ℝ) ^ m := one_lt_pow₀ hq_gt1 (by omega)
  have hqm1_gt1 : (1 : ℝ) < (q : ℝ) ^ (m + 1) := one_lt_pow₀ hq_gt1 (by omega)
  have hratio_pos : 0 < ((q : ℝ) ^ (m + 1) - 1) / ((q : ℝ) ^ m - 1) :=
    div_pos (by linarith) (by linarith)
  rw [vpBmsRatioLog_def, Real.rpow_def_of_pos (by linarith),
    mul_div_cancel₀ _ (Real.log_pos hq_gt1).ne', Real.exp_log hratio_pos]

/-- Closed-form numeric bound from the generalized binomial sum (`e' ≤ e`) to
`q / (q^c * (q - 1))`. -/
theorem vpBms_sum_le_threshold_of_le {q m e' e n g α : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m)
    (hle : e' ≤ e) (c : ℝ)
    (hc : (e : ℝ) ≤
      ((n : ℤ) - g - α - 1 : ℤ) * vpBmsSlope q m -
        (c - 1) / ((m : ℝ) + vpBmsRatioLog q m)) :
    ((∑ k ∈ Finset.Icc 1 e',
        e'.choose k * (q - 1) ^ (k - 1) * (q ^ m - 1) ^ (e' - k) *
          (q ^ (m * Int.toNat (max 0 ((g + e + α : ℤ) - n + k + 1))) - 1) : ℕ) : ℝ) /
        ((q : ℝ) ^ m - 1) ^ e' ≤
      (q : ℝ) / ((q : ℝ) ^ c * ((q : ℝ) - 1)) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hstep1 := sum_choose_bound_le_of_le (n := n) (g := g) (α := α) hq hm hle
  let a : ℝ := vpBmsRatioLog q m
  have ha1 : 1 < a := one_lt_vpBmsRatioLog hq hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hma_pos : 0 < (m : ℝ) + a := by linarith
  have hrpow_a : (q : ℝ) ^ a = ((q : ℝ) ^ (m + 1) - 1) / ((q : ℝ) ^ m - 1) :=
    rpow_vpBmsRatioLog hq hm
  have hc_mul : (e : ℝ) * ((m : ℝ) + a) ≤
      (((n : ℤ) - g - α - 1 : ℤ) : ℝ) * (m : ℝ) - (c - 1) := by
    have hmul := mul_le_mul_of_nonneg_right hc hma_pos.le; rw [sub_mul] at hmul
    have h1 : (((n : ℤ) - g - α - 1 : ℤ) : ℝ) * vpBmsSlope q m * ((m : ℝ) + a) =
        (((n : ℤ) - g - α - 1 : ℤ) : ℝ) * (m : ℝ) := by
      rw [vpBmsSlope_def]; dsimp only [a] at hma_pos ⊢
      rw [mul_assoc, div_mul_cancel₀ _ hma_pos.ne']
    dsimp only [a] at hmul hma_pos; rwa [h1, div_mul_cancel₀ _ hma_pos.ne'] at hmul
  let D : ℤ := (n : ℤ) - g - α - e - 1
  have hD_eq : (D : ℝ) = (((n : ℤ) - g - α - 1 : ℤ) : ℝ) - (e : ℝ) := by
    dsimp only [D]; push_cast; ring
  have hD_match : (((n : ℤ) - g - e - α - 1 : ℤ) : ℝ) = (D : ℝ) := by
    dsimp only [D]; congr 1; omega
  have hexp_le : (e : ℝ) * a - (m : ℝ) * (D : ℝ) ≤ 1 - c := by rw [hD_eq]; linarith
  have hrpow_eq : (((q : ℝ) ^ (m + 1) - 1) / ((q : ℝ) ^ m - 1)) ^ e /
      (((q : ℝ) - 1) * (q : ℝ) ^ ((m : ℝ) * (((n : ℤ) - g - e - α - 1 : ℤ) : ℝ))) =
      (q : ℝ) ^ ((e : ℝ) * a - (m : ℝ) * (D : ℝ)) / ((q : ℝ) - 1) := by
    rw [← hrpow_a, hD_match, ← Real.rpow_natCast ((q : ℝ) ^ a) e,
      ← Real.rpow_mul hq_pos.le, mul_comm a (e : ℝ), Real.rpow_sub hq_pos]
    have hqD_ne : (q : ℝ) ^ ((m : ℝ) * (D : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hq_pos _).ne'
    field_simp [hqm1_pos.ne', hqD_ne]
  have hrpow_bound : (q : ℝ) ^ ((e : ℝ) * a - (m : ℝ) * (D : ℝ)) / ((q : ℝ) - 1) ≤
      (q : ℝ) / ((q : ℝ) ^ c * ((q : ℝ) - 1)) := by
    refine (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp_le)
      hqm1_pos.le).trans_eq ?_
    rw [Real.rpow_sub hq_pos, Real.rpow_one]
    have hqc_ne : (q : ℝ) ^ c ≠ 0 := (Real.rpow_pos_of_pos hq_pos _).ne'
    field_simp [hqm1_pos.ne', hqc_ne]
  exact hstep1.trans (hrpow_eq ▸ hrpow_bound)

variable {B K F K_l ι : Type*} [Field B] [Field K] [Field F] [Field K_l]
  [Algebra B K] [Algebra B F] [Algebra F K_l] [Algebra B K_l] [Algebra K K_l]
  [IsScalarTower B F K_l] [IsScalarTower B K K_l] [Algebra.IsSeparable B F]
  [Algebra.IsIntegral K K_l]
  [∀ P : Place B K, Finite {P' : Place F K_l // P'.restrict B K = P}]

/-- Closed-form failure-probability bound and repaired Proposition `\label{P:interleaved}`:
for any `c : ℝ` satisfying
`(e : ℝ) ≤ ((n - g - α - 1 : ℤ) : ℝ) * vpBmsSlope q m - (c - 1) / (m + vpBmsRatioLog q m)`,
the fraction of bad nonzero error arrays on `E` of size `e` is at most
`q / (q^c * (q - 1))`. -/
theorem prob_badBMSErrors_le_threshold [Fintype B] [Fintype ι]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} (hPinf : P_inf.degree = 1)
    {P : ι → Place B K} (hPinj : Function.Injective P)
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m e α : ℕ} (hm0 : 0 < m) (hm : m ≤ l)
    (ζ : Fin l → F) (p : Fin m → K) (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (f : riemannRochSpace (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)))
    (hTt : ∀ t : Fin m, virtualProjFun hexK hcc hK hm ζ p t f ∈
      riemannRochSpace ((α : ℤ) • WeilDivisor.ofPoint P_inf))
    (hdeg : (genus B K + e + α : ℤ) < Fintype.card ι)
    (E : Finset ι) (hEcard : E.card = e) (c : ℝ)
    (hc : (e : ℝ) ≤
      ((Fintype.card ι : ℤ) - genus B K - α - 1 : ℤ) * vpBmsSlope (Fintype.card B) m -
        (c - 1) / ((m : ℝ) + vpBmsRatioLog (Fintype.card B) m)) :
    ((badBMSErrors hexK hcc hK hP hPne hm ζ p hpP f e α E).card : ℝ) /
        ((Fintype.card B : ℝ) ^ m - 1) ^ e ≤
      (Fintype.card B : ℝ) / ((Fintype.card B : ℝ) ^ c * ((Fintype.card B : ℝ) - 1)) := by
  let q := Fintype.card B
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hqm_gt1 : (1 : ℝ) < (q : ℝ) ^ m :=
    one_lt_pow₀ (by exact_mod_cast (by omega : 1 < q)) (by omega)
  have hqmm1_pos : (0 : ℝ) < (q : ℝ) ^ m - 1 := by linarith
  have hcard := card_badBMSErrors_le hexK hcc hK hPinf hPinj hP hPne hm ζ p hpP f hTt hdeg E
    hEcard
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (pow_nonneg hqmm1_pos.le e)).trans
    (vpBms_sum_le_threshold_of_le hq2 hm0 le_rfl c hc)

/-- General deterministic BMS recovery guarantee for any `B`-error array `y : ι → Fin m → B`
supported on at most `e` coordinates (allowing zero entries inside `E`): whenever
`¬ HasSpuriousBMSSolution ... y`, a nonzero BMS kernel solution exists and every nonzero kernel
vector `v` uniquely recovers `f` and `ev(f)`. -/
theorem bms_recovers_of_not_hasSpuriousBMSSolution [Fintype ι] [DecidableEq B]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} (hPinf : P_inf.degree = 1)
    {P : ι → Place B K} (hPinj : Function.Injective P)
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m e α s s' : ℕ} (hβ : β < Fintype.card ι) (hm0 : 0 < m) (hm : m ≤ l)
    (hdeg : genus B K + e + α < Fintype.card ι)
    {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (p : Fin m → K) (hpt0 : ∀ t : Fin m, p t ≠ 0)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (A : Fin m → Set ι)
    (hAnn : ∀ t : Fin m, ∀ j ∈ A t, (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ = 0)
    {I : Set ι} (hIsub : I ⊆ ⋃ t : Fin m, A t)
    (hI : IsInformationSet (extensionAGCode hK hexK hcc hP
      (G := (β : ℤ) • WeilDivisor.ofPoint P_inf)
      (fun j ↦ by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j),
        mul_zero])) I)
    (bN : Module.Basis (Fin s) B
      (riemannRochSpace (((genus B K + e + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + e : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (f : riemannRochSpace (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)))
    (hTt : ∀ t : Fin m, virtualProjFun hexK hcc hK hm ζ p t f ∈
      riemannRochSpace ((α : ℤ) • WeilDivisor.ofPoint P_inf))
    {y : ι → Fin m → B}
    (hySupp : (Finset.univ.filter (fun j : ι ↦ ∃ t : Fin m, y j t ≠ 0)).card ≤ e)
    (hy : ¬ HasSpuriousBMSSolution hexK hcc hK hP hPne hm ζ p hpP f e α y) :
    let w : Fin m → ι → B := fun t j ↦ (P j).evalAtRational (hP j)
      ⟨virtualProjFun hexK hcc hK hm ζ p t f,
        virtualProjFun_mem_integers hexK hcc hK hm ζ p t f
          (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j), mul_zero])
          (hpP t j)⟩ +
      y j t
    (∃ v ∈ LinearMap.ker (bmsFullMatrix (l := l) hP hPne bN bD w).mulVecLin, v ≠ 0) ∧
    (∀ v ∈ LinearMap.ker (bmsFullMatrix (l := l) hP hPne bN bD w).mulVecLin, v ≠ 0 →
      bmsRecoverSection hexK hcc hK ((β : ℤ) • WeilDivisor.ofPoint P_inf) hm ζ p bN bD v = f ∧
      bmsRecoverEval hexK hcc hK hP (G := (β : ℤ) • WeilDivisor.ofPoint P_inf)
        (fun j ↦ by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j),
          mul_zero]) hm ζ p bN bD v =
        Divisor.goppaEvalLinearMap
          (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
          (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j)
            (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j),
              mul_zero])) f) := by
  intro w
  have hnot_ker := (hasSpuriousBMSSolution_iff_exists_bms_kernel_failure hexK hcc hK hPinf
    hPinj hP hPne hm hdeg ζ p hpP bN bD f y).not.mp hy
  push Not at hnot_ker
  refine ⟨?_, fun v hv hv0 ↦ ?_⟩
  · obtain ⟨v, hv_ker, hvinr, _, _⟩ :=
      exists_bms_true_solution_filter hexK hcc hK hPinf hP hPne hm ζ p bN bD f hTt w
        (fun t j ↦ y j t) (fun _ _ ↦ rfl) hySupp
    exact ⟨v, hv_ker, fun hvz ↦ hvinr (funext fun c ↦ congrFun hvz (Sum.inr c))⟩
  · have hΛ0 : (bmsDenSection (l := l) (s := s) bD v : K) ≠ 0 :=
      bmsDenSection_ne_zero_of_mem_ker hK hPinf hPinj hP hPne hdeg bN bD w hv hv0
    obtain ⟨hsec, hev, _, _⟩ := recover_of_bms_unique_ratio hK hexK hcc hPinf hPinj hP hPne
      hβ hm0 hm hDual p hpt0 hpP A hAnn hIsub hI bN bD w hv hΛ0 f (hnot_ker v hv hv0)
    exact ⟨hsec, hev⟩

/-- Deterministic BMS decoding guarantee on the complement of `badBMSErrors`: whenever
`y ∉ badBMSErrors`, a nonzero BMS kernel solution exists and every nonzero kernel vector `v`
uniquely recovers `f` and `ev(f)` via `bmsRecoverSection` and `bmsRecoverEval`. -/
theorem bms_recovers_of_notMem_badBMSErrors [Fintype B] [Fintype ι]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} (hPinf : P_inf.degree = 1)
    {P : ι → Place B K} (hPinj : Function.Injective P)
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m e α s s' : ℕ} (hβ : β < Fintype.card ι) (hm0 : 0 < m) (hm : m ≤ l)
    (hdeg : genus B K + e + α < Fintype.card ι)
    {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (p : Fin m → K) (hpt0 : ∀ t : Fin m, p t ≠ 0)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (A : Fin m → Set ι)
    (hAnn : ∀ t : Fin m, ∀ j ∈ A t, (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ = 0)
    {I : Set ι} (hIsub : I ⊆ ⋃ t : Fin m, A t)
    (hI : IsInformationSet (extensionAGCode hK hexK hcc hP
      (G := (β : ℤ) • WeilDivisor.ofPoint P_inf)
      (fun j ↦ by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j),
        mul_zero])) I)
    (bN : Module.Basis (Fin s) B
      (riemannRochSpace (((genus B K + e + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (bD : Module.Basis (Fin s') B
      (riemannRochSpace (((genus B K + e : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
    (f : riemannRochSpace (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)))
    (hTt : ∀ t : Fin m, virtualProjFun hexK hcc hK hm ζ p t f ∈
      riemannRochSpace ((α : ℤ) • WeilDivisor.ofPoint P_inf))
    (E : Finset ι) (hEcard : E.card = e)
    {y : ↥E → {v : Fin m → B // v ≠ 0}}
    (hy : y ∉ badBMSErrors hexK hcc hK hP hPne hm ζ p hpP f e α E) :
    let w : Fin m → ι → B := fun t j ↦ (P j).evalAtRational (hP j)
      ⟨virtualProjFun hexK hcc hK hm ζ p t f,
        virtualProjFun_mem_integers hexK hcc hK hm ζ p t f
          (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j), mul_zero])
          (hpP t j)⟩ +
      extendErrorByZero E y j t
    (∃ v ∈ LinearMap.ker (bmsFullMatrix (l := l) hP hPne bN bD w).mulVecLin, v ≠ 0) ∧
    (∀ v ∈ LinearMap.ker (bmsFullMatrix (l := l) hP hPne bN bD w).mulVecLin, v ≠ 0 →
      bmsRecoverSection hexK hcc hK ((β : ℤ) • WeilDivisor.ofPoint P_inf) hm ζ p bN bD v = f ∧
      bmsRecoverEval hexK hcc hK hP (G := (β : ℤ) • WeilDivisor.ofPoint P_inf)
        (fun j ↦ by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j),
          mul_zero]) hm ζ p bN bD v =
        Divisor.goppaEvalLinearMap
          (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
          (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j)
            (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j),
              mul_zero])) f) := by
  classical
  have hySupp :
      (Finset.univ.filter (fun j : ι ↦ ∃ t : Fin m, extendErrorByZero E y j t ≠ 0)).card ≤ e := by
    refine hEcard ▸ Finset.card_le_card fun j hj ↦ ?_
    obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hj).2
    by_contra hjE
    exact ht (by simp [extendErrorByZero_of_notMem y hjE])
  exact bms_recovers_of_not_hasSpuriousBMSSolution hexK hcc hK hPinf hPinj hP hPne hβ hm0 hm hdeg
    hDual p hpt0 hpP A hAnn hIsub hI bN bD f hTt hySupp
    ((mem_badBMSErrors_iff hexK hcc hK hP hPne hm ζ p hpP f e α E y).not.mp hy)

end FailureProbabilityBound

end Papers.arxiv_2404_07201
