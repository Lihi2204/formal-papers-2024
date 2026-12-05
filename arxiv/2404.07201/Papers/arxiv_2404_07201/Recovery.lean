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

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2404_07201.VirtualProjection
public import TauCeti.FieldTheory.FunctionField.Hermitian.Basic

import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.Hermitian.Existence
import TauCeti.FieldTheory.FunctionField.Hermitian.Genus
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Radical
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.Radical.Basic
import TauCeti.FieldTheory.Kummer.Extension
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Recovery from Virtual Projections and Hermitian Curve Example

This module formalizes the inductive recovery of sections in `L_l(G)` from their `t`-virtual
projections (Section 2.2 of `arXiv:2404.07201v1`), together with the repaired recovery theorems
and the Section 2.2 Hermitian curve non-information-set example over `𝔽_4`.

## Main declarations

- `Papers.«arxiv-2404.07201».virtualProjIterFun`,
  `Papers.«arxiv-2404.07201».virtualProjRemainder`: the inductive quotient functions
  `T_t^{(i)}(f) = (T_t(f) - ∑_{s < i} f_s p_t^s) / p_t^i` and their polynomial remainder form.
- `Papers.«arxiv-2404.07201».sProj_lt_sub_eq_of_virtualProjFun_eq`,
  `Papers.«arxiv-2404.07201».eq_of_virtualProjFun_eq`: repaired Theorem `\label{T:recover1}`
  (function-level recovery of `f ∈ L_l(G)` from `{T_t(f) : t ∈ Fin m}` when `m < l`, `p_t ≠ 0`,
  `I ⊆ ⋃ t, A t` is an information set for `C_l(G, D)`, and `deg G < n`).
- `Papers.«arxiv-2404.07201».goppaEval_eq_of_evalAtRational_virtualProjFun_eq_of_succ`:
  pointwise recovery from `{T_t(f)(P) : t ∈ Fin m, P ∈ S}` when each `S \ A_t` has injective
  evaluation for `C(G, D)` and `p_t(P) ≠ 0` on `S \ A_t`.
- `Papers.«arxiv-2404.07201».eq_of_virtualProjFun_eq_of_not_principal`,
  `Papers.«arxiv-2404.07201».goppaEval_eq_of_evalAtRational_virtualProjFun_eq_of_not_principal`:
  repaired Corollary `\label{C:recover2}` via non-principality.
- `Papers.«arxiv-2404.07201».hermitianQ2_exists_places_and_not_isInformationSet`: formalization
  of the Section 2.2 example on the Hermitian curve `x^3 = y^2 + y` over `𝔽_4` showing that
  `{(0,0), (0,1)}` fails to form an information set for `C((0,0) + (0,1), 2 P_∞)`.

## Source correspondence

- `FDONTC.tex` (`arXiv:2404.07201v1`), Section 2.2:
  - Proof of Theorem `\label{T:recover1}` (`T_t^{(i)}(f)`): `virtualProjIterFun`,
    `virtualProjIterFun_eq_virtualProjRemainder`, `evalAtRational_virtualProjIterFun_eq_sProj`.
  - Theorem `\label{T:recover1}` (repaired): `eq_of_virtualProjFun_eq` and
    `goppaEval_eq_of_evalAtRational_virtualProjFun_eq_of_succ`.
  - Corollary `\label{C:recover2}` (repaired): `eq_of_virtualProjFun_eq_of_not_principal` and
    `goppaEval_eq_of_evalAtRational_virtualProjFun_eq_of_not_principal`.
  - Section 2.2 Example (`q = 2` Hermitian curve over `𝔽_4`):
    `hermitianQ2_exists_places_and_not_isInformationSet`.
-/

public section

namespace Papers.arxiv_2404_07201

open scoped IntermediateField
open TauCeti TauCeti.AlgebraicGeometry

section InductiveRemainder

variable {B K F K_l : Type*} [Field B] [Field K] [Field F] [Field K_l]
  [Algebra B K] [Algebra B F] [Algebra F K_l] [Algebra B K_l] [Algebra K K_l]
  [IsScalarTower B F K_l] [IsScalarTower B K K_l] [Algebra.IsSeparable B F]
  [Algebra.IsIntegral K K_l]
  [∀ P : Place B K, Finite {P' : Place F K_l // P'.restrict B K = P}]

/-- The `i`-th inductive quotient `T_t^{(i)}(f) = (T_t(f) - ∑_{s < i} f_s p_t^s) / p_t^i` from
the proof of Theorem `\label{T:recover1}` (using `0`-indexed `i : ℕ`). -/
@[expose] noncomputable def virtualProjIterFun (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {G : Divisor B K} {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K) (t : Fin m)
    (i : ℕ) (f : riemannRochSpace (Divisor.conorm F K_l G)) : K :=
  (virtualProjFun hexK hcc hK hm ζ p t f -
    ∑ s : Fin i, if hs : s.1 < l then
      (sProj hexK hcc hK ζ ⟨s.1, hs⟩ f : K) * p t ^ s.1 else 0) / p t ^ i

theorem virtualProjIterFun_def (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {G : Divisor B K} {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K) (t : Fin m)
    (i : ℕ) (f : riemannRochSpace (Divisor.conorm F K_l G)) :
    virtualProjIterFun hexK hcc hK hm ζ p t i f =
      (virtualProjFun hexK hcc hK hm ζ p t f -
        ∑ s : Fin i, if hs : s.1 < l then
          (sProj hexK hcc hK ζ ⟨s.1, hs⟩ f : K) * p t ^ s.1 else 0) / p t ^ i :=
  rfl

/-- Polynomial remainder expression for `T_t^{(i)}(f)` (`i ≤ l - m`):
`f_{l - m + t} p_t^{l - m - i} + ∑_{s < l - m - i} f_{i + s} p_t^s`. -/
@[expose] noncomputable def virtualProjRemainder (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {G : Divisor B K} {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K) (t : Fin m)
    (i : ℕ) (hi : i ≤ l - m) (f : riemannRochSpace (Divisor.conorm F K_l G)) : K :=
  (sProj hexK hcc hK ζ ⟨l - m + t.1, by omega⟩ f : K) * p t ^ (l - m - i) +
    ∑ s : Fin (l - m - i),
      (sProj hexK hcc hK ζ
        ⟨i + s.1, lt_of_lt_of_le (Nat.add_lt_add_left s.isLt i)
          (by rw [Nat.add_sub_of_le hi]; exact Nat.sub_le l m)⟩ f : K) * p t ^ s.1

theorem virtualProjRemainder_def (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {G : Divisor B K} {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K) (t : Fin m)
    (i : ℕ) (hi : i ≤ l - m) (f : riemannRochSpace (Divisor.conorm F K_l G)) :
    virtualProjRemainder hexK hcc hK hm ζ p t i hi f =
      (sProj hexK hcc hK ζ ⟨l - m + t.1, by omega⟩ f : K) * p t ^ (l - m - i) +
        ∑ s : Fin (l - m - i),
          (sProj hexK hcc hK ζ
            ⟨i + s.1, lt_of_lt_of_le (Nat.add_lt_add_left s.isLt i)
              (by rw [Nat.add_sub_of_le hi]; exact Nat.sub_le l m)⟩ f : K) * p t ^ s.1 :=
  rfl

/-- Algebraic splitting `T_t(f) - ∑_{s < i} f_s p_t^s = p_t^i · R_t^{(i)}(f)` for `i ≤ l - m`. -/
theorem virtualProjFun_sub_sum_eq_pow_mul_remainder (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {G : Divisor B K} {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K) (t : Fin m)
    (i : ℕ) (hi : i ≤ l - m) (f : riemannRochSpace (Divisor.conorm F K_l G)) :
    virtualProjFun hexK hcc hK hm ζ p t f -
        (∑ s : Fin i, if hs : s.1 < l then
          (sProj hexK hcc hK ζ ⟨s.1, hs⟩ f : K) * p t ^ s.1 else 0) =
      p t ^ i * virtualProjRemainder hexK hcc hK hm ζ p t i hi f := by
  let fK : ℕ → K := fun n ↦
    if hn : n < l then (sProj hexK hcc hK ζ ⟨n, hn⟩ f : K) else 0
  have hpref : (∑ s : Fin i, if hs : s.1 < l then
      (sProj hexK hcc hK ζ ⟨s.1, hs⟩ f : K) * p t ^ s.1 else 0) =
      ∑ s ∈ Finset.range i, fK s * p t ^ s := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : s.1 < l
    · simp [fK, hs]
    · simp [fK, hs]
  have hlow : (∑ s : Fin (l - m),
      (sProj hexK hcc hK ζ ⟨s.1, by omega⟩ f : K) * p t ^ s.1) =
      ∑ s ∈ Finset.range (l - m), fK s * p t ^ s := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs : s.1 < l := by omega
    simp [fK, hs]
  have hrem_sum : (∑ s : Fin (l - m - i),
      (sProj hexK hcc hK ζ
        ⟨i + s.1, lt_of_lt_of_le (Nat.add_lt_add_left s.isLt i)
          (by rw [Nat.add_sub_of_le hi]; exact Nat.sub_le l m)⟩ f : K) * p t ^ s.1) =
      ∑ s ∈ Finset.range (l - m - i), fK (i + s) * p t ^ s := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs : i + s.1 < l := by omega
    simp [fK, hs]
  have hsplit_range : (∑ s ∈ Finset.range (l - m), fK s * p t ^ s) =
      (∑ s ∈ Finset.range i, fK s * p t ^ s) +
        p t ^ i * (∑ s ∈ Finset.range (l - m - i), fK (i + s) * p t ^ s) := by
    have hadd : l - m = i + (l - m - i) := by omega
    conv_lhs => rw [hadd, Finset.sum_range_add]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [pow_add]
    ring
  rw [virtualProjFun_def, virtualProjRemainder_def, hpref, hlow, hrem_sum, hsplit_range]
  have htop_pow : p t ^ (l - m) = p t ^ i * p t ^ (l - m - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  rw [htop_pow]
  ring

/-- When `p_t ≠ 0` and `i ≤ l - m`, `T_t^{(i)}(f)` equals `virtualProjRemainder`. -/
theorem virtualProjIterFun_eq_virtualProjRemainder (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {G : Divisor B K} {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K) (t : Fin m)
    (hpt : p t ≠ 0) (i : ℕ) (hi : i ≤ l - m)
    (f : riemannRochSpace (Divisor.conorm F K_l G)) :
    virtualProjIterFun hexK hcc hK hm ζ p t i f =
      virtualProjRemainder hexK hcc hK hm ζ p t i hi f := by
  rw [virtualProjIterFun_def,
    virtualProjFun_sub_sum_eq_pow_mul_remainder hexK hcc hK hm ζ p t i hi f,
    mul_div_cancel_left₀ _ (pow_ne_zero i hpt)]

/-- `virtualProjRemainder` is regular at any place `Q` where `G` vanishes and `p_t` is regular. -/
theorem virtualProjRemainder_mem_integers (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {G : Divisor B K} {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K) (t : Fin m)
    (i : ℕ) (hi : i ≤ l - m) (f : riemannRochSpace (Divisor.conorm F K_l G))
    {Q : Place B K} (hG : G.coeff Q = 0) (hpQ : p t ∈ Q.integers) :
    virtualProjRemainder hexK hcc hK hm ζ p t i hi f ∈ Q.integers := by
  rw [virtualProjRemainder_def]
  refine add_mem (mul_mem (Divisor.mem_integers_of_mem_riemannRochSpace hG
    (sProj hexK hcc hK ζ ⟨l - m + t.1, by omega⟩ f).2) (pow_mem hpQ _)) ?_
  exact sum_mem fun s _ ↦ mul_mem (Divisor.mem_integers_of_mem_riemannRochSpace hG
    (sProj hexK hcc hK ζ _ f).2) (pow_mem hpQ _)

/-- At any rational place `P` outside `supp G` where `p_t(P) = 0`, for `i < l - m` the remainder
`R_t^{(i)}(f)` evaluates to `f_i(P)`. -/
theorem evalAtRational_virtualProjRemainder_eq_sProj (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {G : Divisor B K} {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K) (t : Fin m)
    (i : ℕ) (hi : i < l - m) (f : riemannRochSpace (Divisor.conorm F K_l G))
    {P : Place B K} (hP : P.degree = 1) (hG : G.coeff P = 0) (hpP : p t ∈ P.integers)
    (hp0 : P.evalAtRational hP ⟨p t, hpP⟩ = 0) :
    P.evalAtRational hP ⟨virtualProjRemainder hexK hcc hK hm ζ p t i hi.le f,
        virtualProjRemainder_mem_integers hexK hcc hK hm ζ p t i hi.le f hG hpP⟩ =
      P.evalAtRational hP ⟨(sProj hexK hcc hK ζ ⟨i, by omega⟩ f : K),
        Divisor.mem_integers_of_mem_riemannRochSpace hG
          (sProj hexK hcc hK ζ ⟨i, by omega⟩ f).2⟩ := by
  let ptInt : P.integers := ⟨p t, hpP⟩
  have htop : (⟨(sProj hexK hcc hK ζ ⟨l - m + t.1, by omega⟩ f : K) * p t ^ (l - m - i),
      mul_mem (Divisor.mem_integers_of_mem_riemannRochSpace hG
        (sProj hexK hcc hK ζ ⟨l - m + t.1, by omega⟩ f).2) (pow_mem hpP _)⟩ : P.integers) =
      ⟨(sProj hexK hcc hK ζ ⟨l - m + t.1, by omega⟩ f : K),
        Divisor.mem_integers_of_mem_riemannRochSpace hG
          (sProj hexK hcc hK ζ ⟨l - m + t.1, by omega⟩ f).2⟩ * ptInt ^ (l - m - i) := rfl
  have hterm : ∀ s : Fin (l - m - i),
      (⟨(sProj hexK hcc hK ζ
        ⟨i + s.1, lt_of_lt_of_le (Nat.add_lt_add_left s.isLt i)
          (by rw [Nat.add_sub_of_le hi.le]; exact Nat.sub_le l m)⟩ f : K) * p t ^ s.1,
        mul_mem (Divisor.mem_integers_of_mem_riemannRochSpace hG
          (sProj hexK hcc hK ζ _ f).2) (pow_mem hpP _)⟩ : P.integers) =
      ⟨(sProj hexK hcc hK ζ
        ⟨i + s.1, lt_of_lt_of_le (Nat.add_lt_add_left s.isLt i)
          (by rw [Nat.add_sub_of_le hi.le]; exact Nat.sub_le l m)⟩ f : K),
        Divisor.mem_integers_of_mem_riemannRochSpace hG
          (sProj hexK hcc hK ζ _ f).2⟩ * ptInt ^ s.1 := fun s ↦ rfl
  have hsplit : (⟨virtualProjRemainder hexK hcc hK hm ζ p t i hi.le f,
      virtualProjRemainder_mem_integers hexK hcc hK hm ζ p t i hi.le f hG hpP⟩ : P.integers) =
      ⟨(sProj hexK hcc hK ζ ⟨l - m + t.1, by omega⟩ f : K) * p t ^ (l - m - i),
        mul_mem (Divisor.mem_integers_of_mem_riemannRochSpace hG
          (sProj hexK hcc hK ζ ⟨l - m + t.1, by omega⟩ f).2) (pow_mem hpP _)⟩ +
      ∑ s : Fin (l - m - i),
        ⟨(sProj hexK hcc hK ζ
          ⟨i + s.1, lt_of_lt_of_le (Nat.add_lt_add_left s.isLt i)
            (by rw [Nat.add_sub_of_le hi.le]; exact Nat.sub_le l m)⟩ f : K) * p t ^ s.1,
          mul_mem (Divisor.mem_integers_of_mem_riemannRochSpace hG
            (sProj hexK hcc hK ζ _ f).2) (pow_mem hpP _)⟩ := by
    apply Subtype.ext
    simp [virtualProjRemainder_def]
  rw [hsplit, map_add, htop, map_mul, map_pow, hp0]
  have hpos : l - m - i ≠ 0 := by omega
  rw [zero_pow hpos, mul_zero, zero_add, map_sum]
  let s0 : Fin (l - m - i) := ⟨0, by omega⟩
  rw [Finset.sum_eq_single s0]
  · rw [hterm s0, map_mul, map_pow, pow_zero, mul_one]
    simp [s0]
  · intro s _ hs0
    have hsne : s.1 ≠ 0 := fun h ↦ hs0 (Fin.ext h)
    rw [hterm s, map_mul, map_pow, hp0, zero_pow hsne, mul_zero]
  · intro hs0mem
    exact absurd (Finset.mem_univ s0) hs0mem

/-- When `p_t ≠ 0` and `i < l - m`, the inductive quotient `T_t^{(i)}(f)` is regular at `P` and
evaluates to `f_i(P)` whenever `p_t(P) = 0`. -/
theorem evalAtRational_virtualProjIterFun_eq_sProj (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {G : Divisor B K} {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K) (t : Fin m)
    (hpt : p t ≠ 0) (i : ℕ) (hi : i < l - m)
    (f : riemannRochSpace (Divisor.conorm F K_l G))
    {P : Place B K} (hP : P.degree = 1) (hG : G.coeff P = 0) (hpP : p t ∈ P.integers)
    (hp0 : P.evalAtRational hP ⟨p t, hpP⟩ = 0) :
    P.evalAtRational hP ⟨virtualProjIterFun hexK hcc hK hm ζ p t i f,
        by rw [virtualProjIterFun_eq_virtualProjRemainder hexK hcc hK hm ζ p t hpt i hi.le f]
           exact virtualProjRemainder_mem_integers hexK hcc hK hm ζ p t i hi.le f hG hpP⟩ =
      P.evalAtRational hP ⟨(sProj hexK hcc hK ζ ⟨i, by omega⟩ f : K),
        Divisor.mem_integers_of_mem_riemannRochSpace hG
          (sProj hexK hcc hK ζ ⟨i, by omega⟩ f).2⟩ := by
  have heq : (⟨virtualProjIterFun hexK hcc hK hm ζ p t i f,
      by rw [virtualProjIterFun_eq_virtualProjRemainder hexK hcc hK hm ζ p t hpt i hi.le f]
         exact virtualProjRemainder_mem_integers hexK hcc hK hm ζ p t i hi.le f hG hpP⟩ :
      P.integers) =
      ⟨virtualProjRemainder hexK hcc hK hm ζ p t i hi.le f,
        virtualProjRemainder_mem_integers hexK hcc hK hm ζ p t i hi.le f hG hpP⟩ :=
    Subtype.ext (virtualProjIterFun_eq_virtualProjRemainder hexK hcc hK hm ζ p t hpt i hi.le f)
  rw [heq]
  exact evalAtRational_virtualProjRemainder_eq_sProj hexK hcc hK hm ζ p t i hi f hP hG hpP hp0

end InductiveRemainder

section RecoveryTheorems

variable {B K F K_l : Type*} [Field B] [Field K] [Field F] [Field K_l]
  [Algebra B K] [Algebra B F] [Algebra F K_l] [Algebra B K_l] [Algebra K K_l]
  [IsScalarTower B F K_l] [IsScalarTower B K K_l] [Algebra.IsSeparable B F]
  [Algebra.IsIntegral K K_l]
  [∀ P : Place B K, Finite {P' : Place F K_l // P'.restrict B K = P}]

private theorem goppaEval_eq_of_eq_on_isInformationSet (hK : IsFunctionField B K)
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    {ι : Type*} {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0) {I : Set ι}
    (hI : IsInformationSet (extensionAGCode hK hexK hcc hP hG) I)
    {g₁ g₂ : riemannRochSpace G}
    (hagree : ∀ j ∈ I,
      Divisor.goppaEvalLinearMap hP hG g₁ j = Divisor.goppaEvalLinearMap hP hG g₂ j) :
    Divisor.goppaEvalLinearMap hP hG g₁ = Divisor.goppaEvalLinearMap hP hG g₂ := by
  have hIB : IsInformationSet (Divisor.goppaEvalCode hP hG) I :=
    (isInformationSet_extensionAGCode_iff hK hexK hcc hP hG I).mp hI
  let c₁ : Divisor.goppaEvalCode hP hG :=
    ⟨Divisor.goppaEvalLinearMap hP hG g₁, Divisor.mem_goppaEvalCode_iff.mpr ⟨g₁, rfl⟩⟩
  let c₂ : Divisor.goppaEvalCode hP hG :=
    ⟨Divisor.goppaEvalLinearMap hP hG g₂, Divisor.mem_goppaEvalCode_iff.mpr ⟨g₂, rfl⟩⟩
  have hceq : c₁ = c₂ := hIB.ext fun j ↦ hagree j.1 j.2
  exact congrArg Subtype.val hceq

/-- Inductive recovery of the lower `s`-projections `f_0, ..., f_{l - m - 1}` from the rational
functions `{T_t(f) : t ∈ Fin m}` (repaired Theorem `\label{T:recover1}`, inductive step). -/
theorem sProj_lt_sub_eq_of_virtualProjFun_eq (hK : IsFunctionField B K)
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    {ι : Type*} {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    (hinjEval : Function.Injective (Divisor.goppaEvalLinearMap hP hG))
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K)
    (hpt0 : ∀ t : Fin m, p t ≠ 0) (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (A : Fin m → Set ι)
    (hAnn : ∀ t : Fin m, ∀ j ∈ A t, (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ = 0)
    {I : Set ι} (hIsub : I ⊆ ⋃ t : Fin m, A t)
    (hI : IsInformationSet (extensionAGCode hK hexK hcc hP hG) I)
    {f f' : riemannRochSpace (Divisor.conorm F K_l G)}
    (hT : ∀ t : Fin m, virtualProjFun hexK hcc hK hm ζ p t f =
      virtualProjFun hexK hcc hK hm ζ p t f') :
    ∀ i : ℕ, (hi : i < l - m) →
      sProj hexK hcc hK ζ ⟨i, by omega⟩ f = sProj hexK hcc hK ζ ⟨i, by omega⟩ f' := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    apply hinjEval
    refine goppaEval_eq_of_eq_on_isInformationSet hK hexK hcc hP hG hI fun j hjI ↦ ?_
    obtain ⟨t, hjAt⟩ := Set.mem_iUnion.mp (hIsub hjI)
    have hiter : virtualProjIterFun hexK hcc hK hm ζ p t i f =
        virtualProjIterFun hexK hcc hK hm ζ p t i f' := by
      rw [virtualProjIterFun_def, virtualProjIterFun_def, hT t]
      congr 2
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hs : s.1 < l
      · have hs_lt : s.1 < l - m := by omega
        rw [dite_eq_left hs, dite_eq_left hs, ih s.1 s.isLt hs_lt]
      · rw [dite_eq_right hs, dite_eq_right hs]
    have h1 := evalAtRational_virtualProjIterFun_eq_sProj hexK hcc hK hm ζ p t (hpt0 t) i hi
      f (hP j) (hG j) (hpP t j) (hAnn t j hjAt)
    have h2 := evalAtRational_virtualProjIterFun_eq_sProj hexK hcc hK hm ζ p t (hpt0 t) i hi
      f' (hP j) (hG j) (hpP t j) (hAnn t j hjAt)
    rw [Divisor.goppaEvalLinearMap_apply, Divisor.goppaEvalLinearMap_apply, ← h1, ← h2]
    congr 1
    exact Subtype.ext hiter

/-- Function-level recovery of `f ∈ L_l(G)` from `{T_t(f) : t ∈ Fin m}` (repaired Theorem
`\label{T:recover1}` when `0 < m < l`, `p_t ≠ 0`, and `ev_D : L(G) → B^n` is injective). -/
theorem eq_of_virtualProjFun_eq (hK : IsFunctionField B K)
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    {ι : Type*} {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    (hinjEval : Function.Injective (Divisor.goppaEvalLinearMap hP hG))
    {l m : ℕ} (hm0 : 0 < m) (hm : m ≤ l) {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (p : Fin m → K) (hpt0 : ∀ t : Fin m, p t ≠ 0)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (A : Fin m → Set ι)
    (hAnn : ∀ t : Fin m, ∀ j ∈ A t, (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ = 0)
    {I : Set ι} (hIsub : I ⊆ ⋃ t : Fin m, A t)
    (hI : IsInformationSet (extensionAGCode hK hexK hcc hP hG) I)
    {f f' : riemannRochSpace (Divisor.conorm F K_l G)}
    (hT : ∀ t : Fin m, virtualProjFun hexK hcc hK hm ζ p t f =
      virtualProjFun hexK hcc hK hm ζ p t f') :
    f = f' := by
  have hlow : ∀ i : ℕ, (hi : i < l - m) →
      sProj hexK hcc hK ζ ⟨i, by omega⟩ f = sProj hexK hcc hK ζ ⟨i, by omega⟩ f' :=
    sProj_lt_sub_eq_of_virtualProjFun_eq hK hexK hcc hP hG hinjEval hm ζ p hpt0 hpP A hAnn
      hIsub hI hT
  have hhigh : ∀ t : Fin m,
      sProj hexK hcc hK ζ ⟨l - m + t.1, by omega⟩ f =
        sProj hexK hcc hK ζ ⟨l - m + t.1, by omega⟩ f' := by
    intro t
    apply Subtype.ext
    have hrem : virtualProjRemainder hexK hcc hK hm ζ p t (l - m) le_rfl f =
        virtualProjRemainder hexK hcc hK hm ζ p t (l - m) le_rfl f' := by
      rw [← virtualProjIterFun_eq_virtualProjRemainder hexK hcc hK hm ζ p t (hpt0 t)
          (l - m) le_rfl f,
        ← virtualProjIterFun_eq_virtualProjRemainder hexK hcc hK hm ζ p t (hpt0 t)
          (l - m) le_rfl f',
        virtualProjIterFun_def, virtualProjIterFun_def, hT t]
      congr 2
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hs : s.1 < l := by omega
      rw [dite_eq_left hs, dite_eq_left hs, hlow s.1 s.isLt]
    rw [virtualProjRemainder_def, virtualProjRemainder_def] at hrem
    have hempty : ∀ s : Fin (l - m - (l - m)), False := fun s ↦ by
      have hs := s.isLt
      omega
    rw [Finset.sum_eq_zero (fun s _ ↦ (hempty s).elim),
      Finset.sum_eq_zero (fun s _ ↦ (hempty s).elim), add_zero, add_zero] at hrem
    have hpow0 : p t ^ (l - m - (l - m)) = 1 := by rw [Nat.sub_self, pow_zero]
    simpa [hpow0] using hrem
  apply Subtype.ext
  rw [eq_sum_sProj hexK hcc hK hDual f, eq_sum_sProj hexK hcc hK hDual f']
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : s.1 < l - m
  · have hfs := hlow s.1 hs
    have hidx : (⟨s.1, by omega⟩ : Fin l) = s := Fin.ext rfl
    rw [hidx] at hfs
    rw [hfs]
  · let t : Fin m := ⟨s.1 - (l - m), by omega⟩
    have hft := hhigh t
    have hidx : (⟨l - m + t.1, by omega⟩ : Fin l) = s := Fin.ext (by dsimp [t]; omega)
    rw [hidx] at hft
    rw [hft]

/-- Pointwise recovery of `ev(f)` (and `f` when `ev_D` is injective) from
`{T_t(f)(P_j) : t ∈ Fin m, j ∈ S}` when `S ⊆ ⋃ t, A t` contains an information set for `C_l(G, D)`
and each `S \ A_t` (or a subset `J_t ⊆ S` where `p_t(P_j) ≠ 0`) supports injective evaluation of
`C(G, D)` (repaired pointwise Theorem `\label{T:recover1}` for `m + 1 = l`, and in general when
`T_t(f)` values on `S` determine `sProj`). -/
theorem goppaEval_eq_of_evalAtRational_virtualProjFun_eq_of_succ (hK : IsFunctionField B K)
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    {ι : Type*} {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    {m : ℕ} (hm0 : 0 < m) {ζ ν : Fin (m + 1) → F} (hDual : IsTraceDualPair B ζ ν)
    (p : Fin m → K) (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (A : Fin m → Set ι)
    (hAnn : ∀ t : Fin m, ∀ j ∈ A t, (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ = 0)
    {S I : Set ι} (hIS : I ⊆ S) (hSsub : S ⊆ ⋃ t : Fin m, A t)
    (hI : IsInformationSet (extensionAGCode hK hexK hcc hP hG) I)
    (J : Fin m → Set ι) (hJS : ∀ t, J t ⊆ S)
    (hpJ : ∀ t : Fin m, ∀ j ∈ J t, (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ ≠ 0)
    (hJinj : ∀ t : Fin m, ∀ g₁ g₂ : riemannRochSpace G,
      (∀ j ∈ J t, Divisor.goppaEvalLinearMap hP hG g₁ j =
        Divisor.goppaEvalLinearMap hP hG g₂ j) →
      Divisor.goppaEvalLinearMap hP hG g₁ = Divisor.goppaEvalLinearMap hP hG g₂)
    {f f' : riemannRochSpace (Divisor.conorm F K_l G)}
    (hTpt : ∀ t : Fin m, ∀ j ∈ S,
      (P j).evalAtRational (hP j) ⟨virtualProjFun hexK hcc hK (Nat.le_succ m) ζ p t f,
          virtualProjFun_mem_integers hexK hcc hK (Nat.le_succ m) ζ p t f (hG j) (hpP t j)⟩ =
        (P j).evalAtRational (hP j) ⟨virtualProjFun hexK hcc hK (Nat.le_succ m) ζ p t f',
          virtualProjFun_mem_integers hexK hcc hK (Nat.le_succ m) ζ p t f' (hG j) (hpP t j)⟩) :
    Divisor.goppaEvalLinearMap
        (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
        (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f =
      Divisor.goppaEvalLinearMap
        (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
        (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f' := by
  have hm : m < m + 1 := Nat.lt_succ_self m
  have hf0 : Divisor.goppaEvalLinearMap hP hG
      (sProj hexK hcc hK ζ ⟨0, by omega⟩ f) =
      Divisor.goppaEvalLinearMap hP hG (sProj hexK hcc hK ζ ⟨0, by omega⟩ f') := by
    refine goppaEval_eq_of_eq_on_isInformationSet hK hexK hcc hP hG hI fun j hjI ↦ ?_
    obtain ⟨t, hjAt⟩ := Set.mem_iUnion.mp (hSsub (hIS hjI))
    have h1 := evalAtRational_virtualProjFun_of_eval_eq_zero hexK hcc hK hm ζ p t f
      (hP j) (hG j) (hpP t j) (hAnn t j hjAt)
    have h2 := evalAtRational_virtualProjFun_of_eval_eq_zero hexK hcc hK hm ζ p t f'
      (hP j) (hG j) (hpP t j) (hAnn t j hjAt)
    rw [Divisor.goppaEvalLinearMap_apply, Divisor.goppaEvalLinearMap_apply, ← h1, ← h2]
    exact hTpt t j (hIS hjI)
  have hft : ∀ t : Fin m,
      Divisor.goppaEvalLinearMap hP hG (sProj hexK hcc hK ζ ⟨m + 1 - m + t.1, by omega⟩ f) =
        Divisor.goppaEvalLinearMap hP hG (sProj hexK hcc hK ζ ⟨m + 1 - m + t.1, by omega⟩ f') := by
    intro t
    refine hJinj t _ _ fun j hjJ ↦ ?_
    have hev1 := evalAtRational_virtualProjFun hexK hcc hK hm.le ζ p t f (hP j) (hG j) (hpP t j)
    have hev2 := evalAtRational_virtualProjFun hexK hcc hK hm.le ζ p t f' (hP j) (hG j) (hpP t j)
    have hsub : m + 1 - m = 1 := by omega
    have hsum1 : (∑ s : Fin (m + 1 - m),
        (P j).evalAtRational (hP j) ⟨(sProj hexK hcc hK ζ ⟨s.1, by omega⟩ f : K),
          Divisor.mem_integers_of_mem_riemannRochSpace (hG j)
            (sProj hexK hcc hK ζ ⟨s.1, by omega⟩ f).2⟩ *
          ((P j).evalAtRational (hP j) ⟨p t, hpP t j⟩) ^ s.1) =
        Divisor.goppaEvalLinearMap hP hG (sProj hexK hcc hK ζ ⟨0, by omega⟩ f) j := by
      let s0 : Fin (m + 1 - m) := ⟨0, by omega⟩
      rw [Finset.sum_eq_single s0]
      · simp [s0, Divisor.goppaEvalLinearMap_apply]
      · intro s _ hs0
        exact absurd (Fin.ext (by omega : s.1 = s0.1)) hs0
      · intro hs0mem
        exact absurd (Finset.mem_univ s0) hs0mem
    have hsum2 : (∑ s : Fin (m + 1 - m),
        (P j).evalAtRational (hP j) ⟨(sProj hexK hcc hK ζ ⟨s.1, by omega⟩ f' : K),
          Divisor.mem_integers_of_mem_riemannRochSpace (hG j)
            (sProj hexK hcc hK ζ ⟨s.1, by omega⟩ f').2⟩ *
          ((P j).evalAtRational (hP j) ⟨p t, hpP t j⟩) ^ s.1) =
        Divisor.goppaEvalLinearMap hP hG (sProj hexK hcc hK ζ ⟨0, by omega⟩ f') j := by
      let s0 : Fin (m + 1 - m) := ⟨0, by omega⟩
      rw [Finset.sum_eq_single s0]
      · simp [s0, Divisor.goppaEvalLinearMap_apply]
      · intro s _ hs0
        exact absurd (Fin.ext (by omega : s.1 = s0.1)) hs0
      · intro hs0mem
        exact absurd (Finset.mem_univ s0) hs0mem
    have hp_pow : (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ ^ (m + 1 - m) =
        (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ := by
      rw [hsub, pow_one]
    have h1_eval : (P j).evalAtRational (hP j)
        ⟨virtualProjFun hexK hcc hK hm.le ζ p t f,
          virtualProjFun_mem_integers hexK hcc hK hm.le ζ p t f (hG j) (hpP t j)⟩ =
        Divisor.goppaEvalLinearMap hP hG
          (sProj hexK hcc hK ζ ⟨m + 1 - m + t.1, by omega⟩ f) j *
          (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ +
        Divisor.goppaEvalLinearMap hP hG (sProj hexK hcc hK ζ ⟨0, by omega⟩ f) j := by
      rw [hev1, hp_pow, hsum1, ← Divisor.goppaEvalLinearMap_apply]
    have h2_eval : (P j).evalAtRational (hP j)
        ⟨virtualProjFun hexK hcc hK hm.le ζ p t f',
          virtualProjFun_mem_integers hexK hcc hK hm.le ζ p t f' (hG j) (hpP t j)⟩ =
        Divisor.goppaEvalLinearMap hP hG
          (sProj hexK hcc hK ζ ⟨m + 1 - m + t.1, by omega⟩ f') j *
          (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ +
        Divisor.goppaEvalLinearMap hP hG (sProj hexK hcc hK ζ ⟨0, by omega⟩ f') j := by
      rw [hev2, hp_pow, hsum2, ← Divisor.goppaEvalLinearMap_apply]
    have h0j : Divisor.goppaEvalLinearMap hP hG (sProj hexK hcc hK ζ ⟨0, by omega⟩ f) j =
        Divisor.goppaEvalLinearMap hP hG (sProj hexK hcc hK ζ ⟨0, by omega⟩ f') j :=
      congrFun hf0 j
    have hmul : Divisor.goppaEvalLinearMap hP hG
        (sProj hexK hcc hK ζ ⟨m + 1 - m + t.1, by omega⟩ f) j *
          (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ =
        Divisor.goppaEvalLinearMap hP hG
          (sProj hexK hcc hK ζ ⟨m + 1 - m + t.1, by omega⟩ f') j *
          (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ := by
      have hT := hTpt t j (hJS t hjJ)
      rw [h1_eval, h2_eval, h0j] at hT
      exact add_right_cancel hT
    exact mul_right_cancel₀ (hpJ t j hjJ) hmul
  funext j
  have hs_ev : ∀ s : Fin (m + 1),
      Divisor.goppaEvalLinearMap hP hG (sProj hexK hcc hK ζ s f) j =
        Divisor.goppaEvalLinearMap hP hG (sProj hexK hcc hK ζ s f') j := by
    intro s
    rcases eq_or_ne s.1 0 with hs0 | hsne
    · have hs' : s = ⟨0, by omega⟩ := Fin.ext hs0
      rw [hs']
      exact congrFun hf0 j
    · let t : Fin m := ⟨s.1 - 1, by omega⟩
      have hs' : s = ⟨m + 1 - m + t.1, by omega⟩ := Fin.ext (by dsimp [t]; omega)
      rw [hs']
      exact congrFun (hft t) j
  have hrec1 : Divisor.goppaEvalLinearMap
      (fun i ↦ degree_liftRationalPlace hK hexK hcc (hP i))
      (fun i ↦ coeff_conorm_liftRationalPlace hK hcc (hP i) (hG i)) f j =
      ∑ s : Fin (m + 1), algebraMap B F
        (Divisor.goppaEvalLinearMap hP hG (sProj hexK hcc hK ζ s f) j) * ν s := by
    rw [Divisor.goppaEvalLinearMap_apply]
    simpa [Divisor.goppaEvalLinearMap_apply] using
      evalAtRational_eq_sum_sProj hexK hcc hK hDual (hP j) (hG j) f
  have hrec2 : Divisor.goppaEvalLinearMap
      (fun i ↦ degree_liftRationalPlace hK hexK hcc (hP i))
      (fun i ↦ coeff_conorm_liftRationalPlace hK hcc (hP i) (hG i)) f' j =
      ∑ s : Fin (m + 1), algebraMap B F
        (Divisor.goppaEvalLinearMap hP hG (sProj hexK hcc hK ζ s f') j) * ν s := by
    rw [Divisor.goppaEvalLinearMap_apply]
    simpa [Divisor.goppaEvalLinearMap_apply] using
      evalAtRational_eq_sum_sProj hexK hcc hK hDual (hP j) (hG j) f'
  rw [hrec1, hrec2]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hs_ev s]

/-- Repaired Corollary `\label{C:recover2}` (function-level version): if
`I = ⋃ t, A t` has `deg G ≤ |I|` and `(∑ j ∈ I, P_j) - G` is not principal, `0 < m < l`, `p_t ≠ 0`,
and `deg G < |ι|`, then `{T_t(f) : t ∈ Fin m}` uniquely determines `f ∈ L_l(G)`. -/
theorem eq_of_virtualProjFun_eq_of_not_principal (hK : IsFunctionField B K)
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    {ι : Type*} [Fintype ι] {P : ι → Place B K} (hPinj : Function.Injective P)
    (hP : ∀ j, (P j).degree = 1) {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    (hdegG : Divisor.degree G < Fintype.card ι)
    {l m : ℕ} (hm0 : 0 < m) (hm : m ≤ l) {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (p : Fin m → K) (hpt0 : ∀ t : Fin m, p t ≠ 0)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (A : Fin m → Set ι)
    (hAnn : ∀ t : Fin m, ∀ j ∈ A t, (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ = 0)
    (S : Finset ι) (hSsub : (S : Set ι) ⊆ ⋃ t : Fin m, A t)
    (hdegS : Divisor.degree G ≤ S.card)
    (hnp : ¬ (Place.orderSystem hK).LinearlyEquivalent
      (∑ j ∈ S, WeilDivisor.ofPoint (P j)) G)
    {f f' : riemannRochSpace (Divisor.conorm F K_l G)}
    (hT : ∀ t : Fin m, virtualProjFun hexK hcc hK hm ζ p t f =
      virtualProjFun hexK hcc hK hm ζ p t f') :
    f = f' := by
  obtain ⟨I, hIS, hIinfo⟩ :=
    exists_isInformationSet_extension_subset_of_not_principal hK hexK hcc hPinj hP hG S hdegS hnp
  have hinjEval : Function.Injective (Divisor.goppaEvalLinearMap hP hG) :=
    Divisor.goppaEvalLinearMap_injective_of_degree_lt hK hPinj hP hG hdegG
  exact eq_of_virtualProjFun_eq hK hexK hcc hP hG hinjEval hm0 hm hDual p hpt0 hpP A hAnn
    (fun j hj ↦ hSsub (hIS hj)) hIinfo hT

/-- Repaired Corollary `\label{C:recover2}` (pointwise version for `m + 1 = l`): when
`S ⊆ ⋃ t, A t` and each `S \ A_t` has `deg G ≤ |S \ A_t|`, non-principal difference with `G`, and
`p_t(P_j) ≠ 0` on `S \ A_t`, `{T_t(f)(P_j) : t ∈ Fin m, j ∈ S}` uniquely determines `ev(f)`. -/
theorem goppaEval_eq_of_evalAtRational_virtualProjFun_eq_of_not_principal (hK : IsFunctionField B K)
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    {ι : Type*} [DecidableEq ι] {P : ι → Place B K} (hPinj : Function.Injective P)
    (hP : ∀ j, (P j).degree = 1) {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    {m : ℕ} (hm0 : 0 < m) {ζ ν : Fin (m + 1) → F} (hDual : IsTraceDualPair B ζ ν)
    (p : Fin m → K) (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (A : Fin m → Finset ι)
    (hAnn : ∀ t : Fin m, ∀ j ∈ A t, (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ = 0)
    (S : Finset ι) (hSsub : (S : Set ι) ⊆ ⋃ t : Fin m, (A t : Set ι))
    (hpOff : ∀ t : Fin m, ∀ j ∈ S \ A t, (P j).evalAtRational (hP j) ⟨p t, hpP t j⟩ ≠ 0)
    (hdegComp : ∀ t : Fin m, Divisor.degree G ≤ (S \ A t).card)
    (hnpComp : ∀ t : Fin m, ¬ (Place.orderSystem hK).LinearlyEquivalent
      (∑ j ∈ S \ A t, WeilDivisor.ofPoint (P j)) G)
    {f f' : riemannRochSpace (Divisor.conorm F K_l G)}
    (hTpt : ∀ t : Fin m, ∀ j ∈ (S : Set ι),
      (P j).evalAtRational (hP j) ⟨virtualProjFun hexK hcc hK (Nat.le_succ m) ζ p t f,
          virtualProjFun_mem_integers hexK hcc hK (Nat.le_succ m) ζ p t f (hG j) (hpP t j)⟩ =
        (P j).evalAtRational (hP j) ⟨virtualProjFun hexK hcc hK (Nat.le_succ m) ζ p t f',
          virtualProjFun_mem_integers hexK hcc hK (Nat.le_succ m) ζ p t f' (hG j) (hpP t j)⟩) :
    Divisor.goppaEvalLinearMap
        (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
        (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f =
      Divisor.goppaEvalLinearMap
        (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
        (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) f' := by
  let t0 : Fin m := ⟨0, hm0⟩
  have hdegS : Divisor.degree G ≤ S.card :=
    (hdegComp t0).trans (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset))
  have hnpS : ¬ (Place.orderSystem hK).LinearlyEquivalent
      (∑ j ∈ S, WeilDivisor.ofPoint (P j)) G := by
    intro hlin
    obtain ⟨I, hIS, hIinfo⟩ := exists_isInformationSet_subset_of_not_principal hK hPinj hP hG
      (S \ A t0) (hdegComp t0) (hnpComp t0)
    obtain ⟨z, hz⟩ := (Divisor.linearlyEquivalent_iff hK).mp hlin
    have hzmem : (z : K) ∈ riemannRochSpace (G - ∑ j ∈ S, WeilDivisor.ofPoint (P j)) := by
      rw [mem_riemannRochSpace_iff_neg_le_ord z.ne_zero]
      intro Q
      have hcoeff := WeilDivisor.ext_iff.mp hz Q
      rw [Divisor.coeff_principal, WeilDivisor.coeff_sub] at hcoeff
      rw [WeilDivisor.coeff_sub]
      omega
    have hsub_le : G - ∑ j ∈ S, WeilDivisor.ofPoint (P j) ≤
        G - ∑ j ∈ S \ A t0, WeilDivisor.ofPoint (P j) := by
      intro Q
      change (G - ∑ j ∈ S, WeilDivisor.ofPoint (P j)).coeff Q ≤
        (G - ∑ j ∈ S \ A t0, WeilDivisor.ofPoint (P j)).coeff Q
      rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_sub]
      have hle : (∑ j ∈ S \ A t0, WeilDivisor.ofPoint (P j)).coeff Q ≤
          (∑ j ∈ S, WeilDivisor.ofPoint (P j)).coeff Q := by
        simp only [WeilDivisor.coeff, Finsupp.finsetSum_apply]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun j _ _ ↦
          WeilDivisor.ofPoint_nonneg (P j) Q
      omega
    have hzmem2 : (z : K) ∈ riemannRochSpace (G - ∑ j ∈ S \ A t0, WeilDivisor.ofPoint (P j)) :=
      riemannRochSpace_mono hsub_le hzmem
    rw [riemannRochSpace_sub_sum_eq_bot_of_not_principal hK hP (S \ A t0) (hdegComp t0)
      (hnpComp t0), Submodule.mem_bot] at hzmem2
    exact z.ne_zero hzmem2
  obtain ⟨I, hIS, hIinfo⟩ :=
    exists_isInformationSet_extension_subset_of_not_principal hK hexK hcc hPinj hP hG S hdegS hnpS
  refine goppaEval_eq_of_evalAtRational_virtualProjFun_eq_of_succ hK hexK hcc hP hG hm0 hDual
    p hpP (fun t ↦ (A t : Set ι)) (fun t j hj ↦ hAnn t j hj) hIS hSsub hIinfo
    (fun t ↦ ((S \ A t : Finset ι) : Set ι)) (fun t j hj ↦ (Finset.mem_sdiff.mp hj).1)
    (fun t j hj ↦ hpOff t j hj) (fun t g₁ g₂ hag ↦ ?_) hTpt
  obtain ⟨Jt, hJtSub, hJtInfo⟩ := exists_isInformationSet_subset_of_not_principal hK hPinj hP hG
    (S \ A t) (hdegComp t) (hnpComp t)
  let c₁ : Divisor.goppaEvalCode hP hG :=
    ⟨Divisor.goppaEvalLinearMap hP hG g₁, Divisor.mem_goppaEvalCode_iff.mpr ⟨g₁, rfl⟩⟩
  let c₂ : Divisor.goppaEvalCode hP hG :=
    ⟨Divisor.goppaEvalLinearMap hP hG g₂, Divisor.mem_goppaEvalCode_iff.mpr ⟨g₂, rfl⟩⟩
  have hceq : c₁ = c₂ := hJtInfo.ext fun j ↦ hag j.1 (hJtSub j.2)
  exact congrArg Subtype.val hceq

end RecoveryTheorems

section HermitianExampleSection22

open Polynomial

/-- Helper on Hermitian coordinates `y^q + y = x^(q+1)` over a field `K` with `1 < q`:
constructs a rational place `P_∞` at infinity together with its order values
`ord_{P_∞}(x) = -q` and `ord_{P_∞}(y) = -(q + 1)`. -/
theorem exists_hermitian_inftyPlace {K F : Type*} [Field K] [Field F] [Algebra K F]
    {q : ℕ} (hq : 1 < q) {x y : F} (hHerm : IsHermitianCoordinates K q x y) :
    ∃ P_inf : Place K F, P_inf.degree = 1 ∧
      P_inf.ord x = -(q : ℤ) ∧ P_inf.ord y = -((q + 1 : ℕ) : ℤ) := by
  let _ := ratFuncAlgebraOfTranscendental hHerm.transcendental_y
  have hst := isScalarTower_ratFuncAlgebraOfTranscendental hHerm.transcendental_y
  have htop : (RatFunc K)⟮x⟯ = ⊤ :=
    adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top hHerm.transcendental_y hHerm.adjoin_eq_top
  let u : RatFunc K := algebraMap K[X] (RatFunc K) (X ^ q + X)
  have hu_eq : x ^ (q + 1) = algebraMap (RatFunc K) F u := by
    simpa [u, map_add, map_pow, RatFunc.algebraMap_X] using hHerm.equation.symm
  have hu0 : u ≠ 0 := by
    intro h0
    have hpow0 : x ^ (q + 1) = 0 := by rw [hu_eq, h0, map_zero]
    exact pow_ne_zero (q + 1) hHerm.transcendental_x.ne_zero hpow0
  have hdeg_poly : (X ^ q + X : K[X]).natDegree = q := by
    rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
    simpa using hq
  have hord_u : (Place.infty K).ord u = -(q : ℤ) := by
    rw [Place.ord_infty, RatFunc.intDegree_polynomial, hdeg_poly]
  have hcop : Int.gcd (q + 1 : ℕ) ((Place.infty K).ord u) = 1 := by
    rw [hord_u, Int.gcd_neg, Int.gcd_natCast_natCast]
    simp
  have hfr : Module.finrank (RatFunc K) F = q + 1 :=
    (Place.infty K).valuation.finrank_eq_of_pow_eq_of_gcd_ord_eq_one htop hu_eq
      (by rwa [Place.ord_valuation])
  have hF : IsFunctionField K F := hHerm.isFunctionField
  have hRF : IsFunctionField K (RatFunc K) := IsFunctionField.ratFunc K
  have hfin : FiniteDimensional (RatFunc K) F := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨P_inf, hP_res⟩ := Place.restrict_surjective_of_finiteDimensional hRF hF (Place.infty K)
  change P_inf.restrict K (RatFunc K) = Place.infty K at hP_res
  have htot : Place.IsTotallyRamified (RatFunc K) P_inf :=
    Place.isTotallyRamified_of_pow_eq_of_gcd_ord_eq_one K (RatFunc K) hfr hu_eq
      (Nat.succ_ne_zero q) (by rw [hP_res]; exact hcop)
  have hrel : Place.relativeDegree K (RatFunc K) P_inf = 1 :=
    Place.relativeDegree_eq_one_of_isTotallyRamified K (RatFunc K) htot
  have hdeg : P_inf.degree = 1 := by
    have hmul := Place.degree_eq_degree_restrict_mul_relativeDegree K (RatFunc K) P_inf
    rw [hrel, mul_one, hP_res, Place.degree_infty] at hmul
    exact hmul
  have hordx : P_inf.ord x = -(q : ℤ) := by
    rw [Place.ord_eq_of_pow_eq_of_gcd_ord_eq_one K (RatFunc K) hfr hu_eq
      (Nat.succ_ne_zero q) (by rw [hP_res]; exact hcop), hP_res, hord_u]
  have hordy : P_inf.ord y = -((q + 1 : ℕ) : ℤ) := by
    have hy_alg : y = algebraMap (RatFunc K) F RatFunc.X :=
      (algebraMap_ratFuncAlgebraOfTranscendental_X hHerm.transcendental_y).symm
    rw [hy_alg, Place.ord_algebraMap_restrict K (RatFunc K) P_inf, hP_res,
      (Place.isTotallyRamified_iff (RatFunc K)).mp htot, hfr, Place.ord_infty,
      RatFunc.intDegree_X]
    ring
  exact ⟨P_inf, hdeg, hordx, hordy⟩

/-- Section 2.2 Example (lines 272–276 of `FDONTC.tex`): on the Hermitian curve
`x^3 = y^2 + y` over `𝔽_4`, with `G = 2 P_∞` and `A_1 ∪ A_2 = {(0,0), (0,1)}`, the divisor
`P_{00} + P_{01} - 2 P_∞ = div(x)` is principal, the sections `1, x ∈ L(2 P_∞)` evaluate to
`(1, 1)` and `(0, 0)` on `(P_{00}, P_{01})`, and `{P_{00}, P_{01}}` does NOT form an information
set of `C((0,0) + (0,1), 2 P_∞)`. -/
theorem hermitianQ2_exists_places_and_not_isInformationSet :
    ∃ (K : Type) (_ : Field K) (_ : Algebra (GaloisField 2 2) K)
      (x y : K) (hK : IsFunctionField (GaloisField 2 2) K)
      (P_inf P_00 P_01 : Place (GaloisField 2 2) K),
      IsHermitianCoordinates (GaloisField 2 2) 2 x y ∧
      P_inf.degree = 1 ∧ P_00.degree = 1 ∧ P_01.degree = 1 ∧
      P_00 ≠ P_01 ∧ P_00 ≠ P_inf ∧ P_01 ≠ P_inf ∧
      (∀ hx0 : x ≠ 0, Divisor.principal hK (Units.mk0 x hx0) =
        WeilDivisor.ofPoint P_00 + WeilDivisor.ofPoint P_01 -
          (2 : ℤ) • WeilDivisor.ofPoint P_inf) ∧
      (1 : K) ∈ riemannRochSpace ((2 : ℤ) • WeilDivisor.ofPoint P_inf) ∧
      x ∈ riemannRochSpace ((2 : ℤ) • WeilDivisor.ofPoint P_inf) ∧
      (∀ (hP : ∀ j : Fin 2, (![P_00, P_01] j).degree = 1)
         (hG : ∀ j : Fin 2, ((2 : ℤ) • WeilDivisor.ofPoint P_inf).coeff (![P_00, P_01] j) = 0),
        ¬ IsInformationSet (Divisor.goppaEvalCode hP hG) Set.univ) := by
  let F4 : Type := GaloisField 2 2
  have hchar : (2 : F4) = 0 := CharP.cast_eq_zero F4 2
  obtain ⟨K, _, _, x, y, hHerm⟩ := TauCeti.exists_isHermitianCoordinates F4 (q := 2) (by decide)
  have hK : IsFunctionField F4 K := hHerm.isFunctionField
  have hexK : IsIntegrallyClosedIn F4 K := hHerm.isIntegrallyClosedIn (by decide : 1 < 2) hchar
  obtain ⟨P_inf, hP_inf_deg, hP_inf_ordx, _⟩ :=
    exists_hermitian_inftyPlace (by decide : 1 < 2) hHerm
  let _ := ratFuncAlgebraOfTranscendental hHerm.transcendental_y
  have hst := isScalarTower_ratFuncAlgebraOfTranscendental hHerm.transcendental_y
  have htop : (RatFunc F4)⟮x⟯ = ⊤ :=
    adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top hHerm.transcendental_y hHerm.adjoin_eq_top
  let u : RatFunc F4 := RatFunc.X * (RatFunc.X - 1)
  have hu_eq : x ^ 3 = algebraMap (RatFunc F4) K u := by
    have hneg1 : (-1 : F4[X]) = 1 := by
      have h2 : (2 : F4[X]) = 0 := by
        simpa [map_ofNat] using congrArg (C : F4 → F4[X]) hchar
      have h11 : (1 : F4[X]) + 1 = 0 := by rwa [one_add_one_eq_two]
      exact neg_eq_iff_add_eq_zero.mpr h11
    have hu_fac : (X ^ 2 + X : F4[X]) = X * (X - C (1 : F4)) := by
      rw [map_one, mul_sub, mul_one, ← sq, sub_eq_add_neg, ← neg_one_mul (X : F4[X]), hneg1,
        one_mul]
    have hu_map : algebraMap F4[X] (RatFunc F4) (X ^ 2 + X) = u := by
      rw [hu_fac, map_mul, RatFunc.algebraMap_X, map_sub, RatFunc.algebraMap_X,
        map_one, RingHom.map_one]
    rw [← hu_map]
    simpa [map_add, map_pow, RatFunc.algebraMap_X] using hHerm.equation.symm
  have hRF : IsFunctionField F4 (RatFunc F4) := IsFunctionField.ratFunc F4
  let Q0 : Place F4 (RatFunc F4) := Place.adicOfIrreducible (irreducible_X (R := F4))
  let Q1 : Place F4 (RatFunc F4) := Place.adicOfIrreducible (irreducible_X_sub_C (1 : F4))
  have hna01 : ¬ Associated (X : F4[X]) (X - C 1) := fun h ↦ by
    simpa using congrArg (eval 0) (eq_of_monic_of_associated monic_X (monic_X_sub_C 1) h)
  have hna10 : ¬ Associated (X - C (1 : F4)) X := fun h ↦ hna01 h.symm
  have hX1_ne : (RatFunc.X - 1 : RatFunc F4) ≠ 0 := by
    simpa using RatFunc.X_sub_C_ne_zero (1 : F4)
  have hQ0_ord : Q0.ord u = 1 := by
    have hX1 : Q0.ord (RatFunc.X - 1 : RatFunc F4) = 0 := by
      simpa [Q0] using Place.ord_adicOfIrreducible_X_sub_C_of_not_associated
        (irreducible_X (R := F4)) hna01
    rw [Q0.ord_mul RatFunc.X_ne_zero hX1_ne, Place.ord_adicOfIrreducible_X_self, hX1, add_zero]
  have hQ1_ord : Q1.ord u = 1 := by
    have hX : Q1.ord (RatFunc.X : RatFunc F4) = 0 := by
      simpa [Q1] using Place.ord_adicOfIrreducible_X_of_not_associated
        (irreducible_X_sub_C (1 : F4)) hna10
    have hX1 : Q1.ord (RatFunc.X - 1 : RatFunc F4) = 1 := by
      simpa [Q1] using Place.ord_adicOfIrreducible_X_sub_C_self (1 : F4)
    rw [Q1.ord_mul RatFunc.X_ne_zero hX1_ne, hX, hX1, zero_add]
  have hfr : Module.finrank (RatFunc F4) K = 3 :=
    Q0.valuation.finrank_eq_of_pow_eq_of_gcd_ord_eq_one htop hu_eq
      (by rw [Place.ord_valuation, hQ0_ord]; simp)
  have hfin : FiniteDimensional (RatFunc F4) K := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨P_00, hP_00_res⟩ := Place.restrict_surjective_of_finiteDimensional hRF hK Q0
  obtain ⟨P_01, hP_01_res⟩ := Place.restrict_surjective_of_finiteDimensional hRF hK Q1
  change P_00.restrict F4 (RatFunc F4) = Q0 at hP_00_res
  change P_01.restrict F4 (RatFunc F4) = Q1 at hP_01_res
  have htot0 : Place.IsTotallyRamified (RatFunc F4) P_00 :=
    Place.isTotallyRamified_of_pow_eq_of_gcd_ord_eq_one F4 (RatFunc F4) hfr hu_eq
      (by decide) (by rw [hP_00_res, hQ0_ord]; simp)
  have htot1 : Place.IsTotallyRamified (RatFunc F4) P_01 :=
    Place.isTotallyRamified_of_pow_eq_of_gcd_ord_eq_one F4 (RatFunc F4) hfr hu_eq
      (by decide) (by rw [hP_01_res, hQ1_ord]; simp)
  have hP_00_deg : P_00.degree = 1 := by
    have hmul := Place.degree_eq_degree_restrict_mul_relativeDegree F4 (RatFunc F4) P_00
    rw [Place.relativeDegree_eq_one_of_isTotallyRamified F4 (RatFunc F4) htot0, mul_one,
      hP_00_res, Place.degree_adicOfIrreducible, natDegree_X] at hmul
    exact hmul
  have hP_01_deg : P_01.degree = 1 := by
    have hmul := Place.degree_eq_degree_restrict_mul_relativeDegree F4 (RatFunc F4) P_01
    rw [Place.relativeDegree_eq_one_of_isTotallyRamified F4 (RatFunc F4) htot1, mul_one,
      hP_01_res, Place.degree_adicOfIrreducible, natDegree_X_sub_C] at hmul
    exact hmul
  have hP_00_ordx : P_00.ord x = 1 := by
    rw [Place.ord_eq_of_pow_eq_of_gcd_ord_eq_one F4 (RatFunc F4) hfr hu_eq
      (by decide) (by rw [hP_00_res, hQ0_ord]; simp), hP_00_res, hQ0_ord]
  have hP_01_ordx : P_01.ord x = 1 := by
    rw [Place.ord_eq_of_pow_eq_of_gcd_ord_eq_one F4 (RatFunc F4) hfr hu_eq
      (by decide) (by rw [hP_01_res, hQ1_ord]; simp), hP_01_res, hQ1_ord]
  have hne01 : P_00 ≠ P_01 := by
    intro heq
    have hord : Q0.ord RatFunc.X = Q1.ord RatFunc.X := by
      rw [← hP_00_res, ← hP_01_res, heq]
    rw [Place.ord_adicOfIrreducible_X_self,
      Place.ord_adicOfIrreducible_X_of_not_associated (irreducible_X_sub_C (1 : F4)) hna10] at hord
    omega
  have hne0inf : P_00 ≠ P_inf := fun h ↦ by
    have := hP_00_ordx.symm.trans (h ▸ hP_inf_ordx)
    omega
  have hne1inf : P_01 ≠ P_inf := fun h ↦ by
    have := hP_01_ordx.symm.trans (h ▸ hP_inf_ordx)
    omega
  have hprinc : ∀ hx0 : x ≠ 0, Divisor.principal hK (Units.mk0 x hx0) =
      WeilDivisor.ofPoint P_00 + WeilDivisor.ofPoint P_01 -
        (2 : ℤ) • WeilDivisor.ofPoint P_inf := by
    classical
    intro hx0
    let xu := Units.mk0 x hx0
    have hpoles : Divisor.poles hK xu = (2 : ℤ) • WeilDivisor.ofPoint P_inf := by
      refine Divisor.poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg hK hP_inf_ordx fun Q hQ ↦ ?_
      by_contra hneg
      push Not at hneg
      dsimp [xu] at hneg
      have hle : ({P_inf, Q} : Finset (Place F4 K)).sum
          (fun P ↦ (Divisor.poles hK xu).coeff P * (P.degree : ℤ)) ≤
          (Divisor.poles hK xu).degree := by
        rw [Divisor.degree_apply, Finsupp.sum]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun P hPmem ↦ ?_) (fun P _ _ ↦ ?_)
        · rw [Divisor.mem_support_poles_iff]
          rcases Finset.mem_insert.mp hPmem with rfl | hPQ
          · exact hP_inf_ordx ▸ by omega
          · rw [Finset.mem_singleton.mp hPQ]
            exact hneg
        · exact mul_nonneg (WeilDivisor.coeff_nonneg (Divisor.poles_nonneg hK xu) P)
            (Nat.cast_nonneg _)
      have hdeg_poles : (Divisor.poles hK xu).degree = 2 := by
        have hfinx : FiniteDimensional F4⟮x⟯ K := hHerm.finiteDimensional_adjoin_x
        have hdeg := Divisor.degree_poles hK xu hHerm.transcendental_x
        rw [Units.val_mk0, hHerm.finrank_adjoin_x (by decide : 1 < 2)] at hdeg
        exact hdeg
      rw [Finset.sum_pair hQ.symm, Divisor.coeff_poles, Divisor.coeff_poles, Units.val_mk0,
        hP_inf_ordx, hP_inf_deg, hdeg_poles] at hle
      have hQdeg : (1 : ℤ) ≤ Q.degree := by exact_mod_cast Q.one_le_degree_of_isFunctionField hK
      have hQord : 1 ≤ -Q.ord x := by omega
      have hmax : (-Q.ord x ⊔ 0) = -Q.ord x := max_eq_left (by omega)
      rw [hmax] at hle
      norm_num at hle
      have hprod : 1 ≤ -Q.ord x * (Q.degree : ℤ) := by nlinarith
      linarith
    have hzeros : Divisor.zeros hK xu = WeilDivisor.ofPoint P_00 + WeilDivisor.ofPoint P_01 := by
      have hdeg_zeros : (Divisor.zeros hK xu).degree = 2 := by
        have hsum := Divisor.degree_principal hK xu
        rw [← Divisor.zeros_sub_poles, Divisor.degree_sub,
          Divisor.degree_poles hK xu hHerm.transcendental_x, Units.val_mk0,
          hHerm.finrank_adjoin_x (by decide : 1 < 2)] at hsum
        omega
      have hsub : WeilDivisor.ofPoint P_00 + WeilDivisor.ofPoint P_01 ≤ Divisor.zeros hK xu := by
        intro Q
        change (WeilDivisor.ofPoint P_00 + WeilDivisor.ofPoint P_01).coeff Q ≤
          (Divisor.zeros hK xu).coeff Q
        rw [WeilDivisor.coeff_add, Divisor.coeff_zeros, Units.val_mk0]
        rcases eq_or_ne Q P_00 with rfl | h0
        · rw [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hne01, hP_00_ordx]
          norm_num
        · rcases eq_or_ne Q P_01 with rfl | h1
          · rw [WeilDivisor.coeff_ofPoint_of_ne hne01.symm, WeilDivisor.coeff_ofPoint_self,
              hP_01_ordx]
            norm_num
          · rw [WeilDivisor.coeff_ofPoint_of_ne h0, WeilDivisor.coeff_ofPoint_of_ne h1, zero_add]
            exact le_max_right _ _
      have hdiff0 : Divisor.zeros hK xu -
          (WeilDivisor.ofPoint P_00 + WeilDivisor.ofPoint P_01) = 0 := by
        apply WeilDivisor.ext
        intro Q
        by_contra hne0
        have hge : 1 ≤ (Divisor.zeros hK xu -
            (WeilDivisor.ofPoint P_00 + WeilDivisor.ofPoint P_01)).coeff Q := by
          have hleQ : (WeilDivisor.ofPoint P_00 + WeilDivisor.ofPoint P_01).coeff Q ≤
              (Divisor.zeros hK xu).coeff Q := hsub Q
          rw [WeilDivisor.coeff_sub]
          change (Divisor.zeros hK xu).coeff Q -
            (WeilDivisor.ofPoint P_00 + WeilDivisor.ofPoint P_01).coeff Q ≠ 0 at hne0
          omega
        have hle_deg : (1 : ℤ) ≤ (Divisor.zeros hK xu -
            (WeilDivisor.ofPoint P_00 + WeilDivisor.ofPoint P_01)).degree := by
          rw [Divisor.degree_apply, Finsupp.sum]
          have hmem : Q ∈ (Divisor.zeros hK xu -
              (WeilDivisor.ofPoint P_00 + WeilDivisor.ofPoint P_01)).support :=
            WeilDivisor.mem_support_iff.mpr hne0
          have hqdeg : (1 : ℤ) ≤ Q.degree := by exact_mod_cast Q.one_le_degree_of_isFunctionField hK
          have hterm : (1 : ℤ) ≤ (Divisor.zeros hK xu -
              (WeilDivisor.ofPoint P_00 + WeilDivisor.ofPoint P_01)).coeff Q * Q.degree := by
            nlinarith
          refine hterm.trans
            (Finset.single_le_sum (fun R _ ↦ mul_nonneg ?_ (Nat.cast_nonneg _)) hmem)
          have hleR : (WeilDivisor.ofPoint P_00 + WeilDivisor.ofPoint P_01).coeff R ≤
              (Divisor.zeros hK xu).coeff R := hsub R
          rw [WeilDivisor.coeff_sub]
          omega
        rw [Divisor.degree_sub, Divisor.degree_add, Divisor.degree_ofPoint, Divisor.degree_ofPoint,
          hP_00_deg, hP_01_deg, hdeg_zeros] at hle_deg
        omega
      exact (sub_eq_zero.mp hdiff0)
    rw [← Divisor.zeros_sub_poles hK xu, hzeros, hpoles]
  have hx0 : x ≠ 0 := hHerm.transcendental_x.ne_zero
  have h1mem : (1 : K) ∈ riemannRochSpace ((2 : ℤ) • WeilDivisor.ofPoint P_inf) := by
    rw [one_mem_riemannRochSpace_iff]
    exact zsmul_nonneg (WeilDivisor.ofPoint_nonneg P_inf) (by decide)
  have hxmem : x ∈ riemannRochSpace ((2 : ℤ) • WeilDivisor.ofPoint P_inf) := by
    rw [mem_riemannRochSpace_zsmul_ofPoint_iff hx0]
    refine ⟨by omega, fun Q hQ ↦ ?_⟩
    have hcoeff : Q.ord x = (WeilDivisor.ofPoint P_00).coeff Q +
        (WeilDivisor.ofPoint P_01).coeff Q := by
      have hc := WeilDivisor.ext_iff.mp (hprinc hx0) Q
      rw [Divisor.coeff_principal, WeilDivisor.coeff_sub, WeilDivisor.coeff_add,
        WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hQ, mul_zero, sub_zero] at hc
      exact hc
    have h0_nn : 0 ≤ (WeilDivisor.ofPoint P_00).coeff Q :=
      WeilDivisor.coeff_nonneg (WeilDivisor.ofPoint_nonneg P_00) Q
    have h1_nn : 0 ≤ (WeilDivisor.ofPoint P_01).coeff Q :=
      WeilDivisor.coeff_nonneg (WeilDivisor.ofPoint_nonneg P_01) Q
    omega
  refine ⟨K, inferInstance, inferInstance, x, y, hK, P_inf, P_00, P_01, hHerm,
    hP_inf_deg, hP_00_deg, hP_01_deg, hne01, hne0inf, hne1inf, hprinc, h1mem, hxmem, ?_⟩
  intro hP hG hinfo
  let Gdiv : Divisor F4 K := (2 : ℤ) • WeilDivisor.ofPoint P_inf
  let hx_sec : riemannRochSpace Gdiv := ⟨x, hxmem⟩
  have hx_sec_coe : (hx_sec : K) = x := rfl
  have hx_eval : Divisor.goppaEvalLinearMap hP hG hx_sec = 0 := by
    ext j
    rw [Divisor.goppaEvalLinearMap_apply, Pi.zero_apply, Place.evalAtRational_eq_zero_iff,
      Place.mem_maximalIdeal_iff_ord_pos]
    · fin_cases j
      · rw [hx_sec_coe]; change 0 < P_00.ord x; rw [hP_00_ordx]; decide
      · rw [hx_sec_coe]; change 0 < P_01.ord x; rw [hP_01_ordx]; decide
    · change (hx_sec : K) ≠ 0
      rwa [hx_sec_coe]
  have hgenus2 : 2 * genus F4 K = 2 := by
    have := hHerm.two_mul_genus_eq (by decide : 1 < 2) hchar
    simpa using this
  have hgenus1 : genus F4 K = 1 := by omega
  have hdimL : Module.finrank F4 (riemannRochSpace Gdiv) = 2 := by
    have hdim := Divisor.dim_single_of_genus_eq_one hK hgenus1 hP_inf_deg (n := 2) (by decide)
    rw [Divisor.dim_def, WeilDivisor.single_eq_zsmul_ofPoint] at hdim
    exact hdim
  have hdim_code_lt : Module.finrank (GaloisField 2 2) (Divisor.goppaEvalCode hP hG) < 2 := by
    have _ : FiniteDimensional F4 (riemannRochSpace Gdiv) :=
      finiteDimensional_riemannRochSpace hK Gdiv
    have hker : LinearMap.ker (Divisor.goppaEvalLinearMap hP hG) ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      exact ⟨hx_sec, LinearMap.mem_ker.mpr hx_eval,
        fun h ↦ hx0 (by rw [← hx_sec_coe]; exact congrArg Subtype.val h)⟩
    have _ : Nontrivial (LinearMap.ker (Divisor.goppaEvalLinearMap hP hG)) :=
      Submodule.nontrivial_iff_ne_bot.mpr hker
    have hker_pos : 0 < Module.finrank F4 (LinearMap.ker (Divisor.goppaEvalLinearMap hP hG)) :=
      Module.finrank_pos
    have hrn : Module.finrank F4 (LinearMap.range (Divisor.goppaEvalLinearMap hP hG)) +
        Module.finrank F4 (LinearMap.ker (Divisor.goppaEvalLinearMap hP hG)) =
        Module.finrank F4 (riemannRochSpace Gdiv) :=
      LinearMap.finrank_range_add_finrank_ker (Divisor.goppaEvalLinearMap hP hG)
    rw [← Divisor.goppaEvalCode_def, hdimL] at hrn
    dsimp [F4] at hrn hker_pos
    omega
  have hdim_info := hinfo.ncard_eq_finrank
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hdim_info
  omega

end HermitianExampleSection22

end Papers.arxiv_2404_07201
