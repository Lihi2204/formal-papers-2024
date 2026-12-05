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

public import Papers.arxiv_2404_07201.DirectErrorProjection

import Mathlib.FieldTheory.Finiteness
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic

/-!
# Complete Support-Conditioned `F`-Error BMS Failure Bounds

This module formalizes `spuriousErrorsOn`, the full set of nonzero `F`-error vectors supported on
a set `E` of size `E.card ≤ e` whose downloaded `B^m`-projection array (explicitly allowing zero
columns inside `E`) triggers `HasSpuriousBMSSolution`, and proves the sharp `ℕ`-counting bound
and closed-form threshold probability `q / (q^c * (q - 1))` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

For global weight-`= e` and weight-`≤ e` bounds over `ι → F` and deterministic BMS recovery, see
`Papers/arxiv-2404.07201/InterleavedGlobalRecovery.lean`.

## Main declarations

- `Papers.«arxiv-2404.07201».spuriousErrorsOn`,
  `Papers.«arxiv-2404.07201».mem_spuriousErrorsOn_iff`: finset of all nonzero `F`-errors on `E`
  triggering a spurious BMS solution after `directErrorProjection`.
- `Papers.«arxiv-2404.07201».card_spuriousErrorsOn_mul_le`: exact `ℕ`-arithmetic counting
  bound allowing zero projected error columns inside `E`.
- `Papers.«arxiv-2404.07201».prob_spuriousErrorsOn_le_threshold_of_le`,
  `Papers.«arxiv-2404.07201».prob_spuriousErrorsOn_le_threshold`: closed-form failure-probability
  bounds on support `E` (`E.card ≤ e` and `E.card = e`).

## Source correspondence

- `FDONTC.tex` (`arXiv:2404.07201v1`), Section 3.3
  (`\label{s:decoding_interleaved}`, Proposition `\label{P:interleaved}`, lines 600–606).
-/

public section

namespace Papers.arxiv_2404_07201

open TauCeti TauCeti.AlgebraicGeometry

section CompleteErrorProjectionFailure

variable {B K F K_l ι : Type*} [Field B] [Field K] [Field F] [Field K_l]
  [Algebra B K] [Algebra B F] [Algebra F K_l] [Algebra B K_l] [Algebra K K_l]
  [IsScalarTower B F K_l] [IsScalarTower B K K_l] [Algebra.IsSeparable B F]
  [Algebra.IsIntegral K K_l]
  [∀ P : Place B K, Finite {P' : Place F K_l // P'.restrict B K = P}]

private theorem coeff_zsmul_ofPoint_eq_zero_of_ne' {P Q : Place B K} (hPQ : P ≠ Q) (n : ℤ) :
    (n • WeilDivisor.ofPoint Q).coeff P = 0 := by
  rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hPQ, mul_zero]

private noncomputable def evalAtPoint' {P_inf P : Place B K} (hP : P.degree = 1) (hPne : P ≠ P_inf)
    {d : ℕ} (g : riemannRochSpace ((d : ℤ) • WeilDivisor.ofPoint P_inf)) : B :=
  P.evalAtRational hP
    ⟨(g : K), Divisor.mem_integers_of_mem_riemannRochSpace
      (coeff_zsmul_ofPoint_eq_zero_of_ne' hPne _) g.2⟩

private theorem evalAtPoint'_smul {P_inf P : Place B K} (hP : P.degree = 1) (hPne : P ≠ P_inf)
    {d : ℕ} (a : B) (g : riemannRochSpace ((d : ℤ) • WeilDivisor.ofPoint P_inf)) :
    evalAtPoint' hP hPne (a • g) = a * evalAtPoint' hP hPne g := by
  have hsub : (⟨((a • g : riemannRochSpace ((d : ℤ) • WeilDivisor.ofPoint P_inf)) : K),
      Divisor.mem_integers_of_mem_riemannRochSpace
        (coeff_zsmul_ofPoint_eq_zero_of_ne' hPne _) (a • g).2⟩ : P.integers) =
      a • ⟨(g : K), Divisor.mem_integers_of_mem_riemannRochSpace
        (coeff_zsmul_ofPoint_eq_zero_of_ne' hPne _) g.2⟩ :=
    Subtype.ext (by simp [Algebra.smul_def])
  rw [evalAtPoint', hsub, AlgHom.map_smul_of_tower, smul_eq_mul, evalAtPoint']

private theorem card_ne_zero_eq' (γ : Type*) [Fintype γ] [DecidableEq γ] [Zero γ] :
    Fintype.card {x : γ // x ≠ (0 : γ)} = Fintype.card γ - 1 := by
  have h1 : Fintype.card {x : γ // x = 0} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun x ↦ Subtype.ext x.2⟩
  rw [Fintype.card_subtype_compl (fun x : γ ↦ x = 0), h1]

/-- Finset of all nonzero `F`-error vectors supported on `E` whose downloaded `B^m`-projection
array `extendArrayByZero E (fun j ↦ directErrorProjection ... (err j).1)` (explicitly allowing
zero columns inside `E`) produces a spurious BMS solution. -/
noncomputable def spuriousErrorsOn [Fintype F]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (f : riemannRochSpace (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)))
    (e α : ℕ) (E : Finset ι) :
    Finset (↥E → {x : F // x ≠ 0}) := by
  classical
  exact Finset.univ.filter fun err ↦
    HasSpuriousBMSSolution hexK hcc hK hP hPne hm ζ p hpP f e α
      (extendArrayByZero E fun j ↦
        directErrorProjection hm ζ
          (fun t ↦ (P j.1).evalAtRational (hP j.1) ⟨p t, hpP t j.1⟩) (err j).1)

theorem mem_spuriousErrorsOn_iff [Fintype F]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} {P : ι → Place B K}
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K)
    (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (f : riemannRochSpace (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)))
    (e α : ℕ) (E : Finset ι) (err : ↥E → {x : F // x ≠ 0}) :
    err ∈ spuriousErrorsOn hexK hcc hK hP hPne hm ζ p hpP f e α E ↔
      HasSpuriousBMSSolution hexK hcc hK hP hPne hm ζ p hpP f e α
        (extendArrayByZero E fun j ↦
          directErrorProjection hm ζ
            (fun t ↦ (P j.1).evalAtRational (hP j.1) ⟨p t, hpP t j.1⟩) (err j).1) := by
  classical
  simp only [spuriousErrorsOn, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem exists_bmsSpuriousData [Fintype ι] [DecidableEq ι]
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
    (y : ι → Fin m → B) (hyE : ∀ j ∉ E, y j = 0)
    (hy : HasSpuriousBMSSolution hexK hcc hK hP hPne hm ζ p hpP f e α y) :
    ∃ S : Finset ι, S ⊆ E ∧ S.Nonempty ∧
      ∀ j0 ∈ S, ∃ (μ : ↥(S.erase j0) → Bˣ)
        (Q : Fin m → bmsSpuriousSpace P_inf P e α S),
        Q ≠ 0 ∧ ∀ (j : ↥S) (t : Fin m),
          (if hj0 : j.1 = j0 then (1 : B)
            else (μ ⟨j.1, Finset.mem_erase.mpr ⟨hj0, j.2⟩⟩ : B)) * y j.1 t =
            evalAtPoint' (hP j.1) (hPne j.1)
              ⟨(Q t : K), bmsSpuriousSpace_le_ambient P_inf P e α S (Q t).2⟩ := by
  classical
  obtain ⟨Λ, N, _, hrel, t0, ht0⟩ := (hasSpuriousBMSSolution_iff hexK hcc hK hP hPne hm ζ p hpP
    f e α y).mp hy
  have hQ_eval : ∀ (t : Fin m),
      ∃ hQ : ((N t : K) - (Λ : K) * virtualProjFun hexK hcc hK hm ζ p t f) ∈
          riemannRochSpace (((genus B K + e + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf),
        ∀ j : ι, evalAtPoint' (hP j) (hPne j) ⟨_, hQ⟩ =
          y j t * evalAtPoint' (hP j) (hPne j) Λ := by
    intro t
    have hdiv : (((genus B K + e : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf +
        (α : ℤ) • WeilDivisor.ofPoint P_inf) =
        ((genus B K + e + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf := by
      rw [← add_smul, ← Nat.cast_add]
    have hQ : (N t : K) - (Λ : K) * virtualProjFun hexK hcc hK hm ζ p t f ∈
        riemannRochSpace (((genus B K + e + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf) :=
      sub_mem (N t).2 (hdiv ▸ mul_mem_riemannRochSpace_add Λ.2 (hTt t))
    refine ⟨hQ, fun j ↦ ?_⟩
    have hsplit : (⟨(N t : K) - (Λ : K) * virtualProjFun hexK hcc hK hm ζ p t f,
        Divisor.mem_integers_of_mem_riemannRochSpace
          (coeff_zsmul_ofPoint_eq_zero_of_ne' (hPne j) _) hQ⟩ : (P j).integers) =
        ⟨(N t : K), Divisor.mem_integers_of_mem_riemannRochSpace
          (coeff_zsmul_ofPoint_eq_zero_of_ne' (hPne j) _) (N t).2⟩ -
        ⟨(Λ : K), Divisor.mem_integers_of_mem_riemannRochSpace
          (coeff_zsmul_ofPoint_eq_zero_of_ne' (hPne j) _) Λ.2⟩ *
        ⟨virtualProjFun hexK hcc hK hm ζ p t f,
          virtualProjFun_mem_integers hexK hcc hK hm ζ p t f
            (coeff_zsmul_ofPoint_eq_zero_of_ne' (hPne j) _) (hpP t j)⟩ := Subtype.ext rfl
    change (P j).evalAtRational (hP j) ⟨_, _⟩ = _
    rw [hsplit, map_sub, map_mul]
    change (P j).evalAtRational (hP j) ⟨(N t : K), _⟩ -
      (P j).evalAtRational (hP j) ⟨(Λ : K), _⟩ * _ = _
    rw [hrel t j]; dsimp [evalAtPoint']; ring
  let S : Finset ι := E.filter fun j ↦ evalAtPoint' (hP j) (hPne j) Λ ≠ 0
  have hSE : S ⊆ E := Finset.filter_subset _ _
  have hSne : S.Nonempty := by
    by_contra hSempty
    rw [Finset.not_nonempty_iff_eq_empty] at hSempty
    obtain ⟨hQ0_amb, hQ0_eval⟩ := hQ_eval t0
    have hQ0_zero : ∀ j ∉ (∅ : Finset ι), (P j).evalAtRational (hP j)
        ⟨_, Divisor.mem_integers_of_mem_riemannRochSpace
          (coeff_zsmul_ofPoint_eq_zero_of_ne' (hPne j) _) hQ0_amb⟩ = 0 := by
      intro j _
      change evalAtPoint' (hP j) (hPne j) ⟨_, hQ0_amb⟩ = 0
      rw [hQ0_eval j]
      by_cases hjE : j ∈ E
      · have hjS : j ∉ S := hSempty ▸ Finset.notMem_empty j
        have hΛj0 : evalAtPoint' (hP j) (hPne j) Λ = 0 := by
          by_contra hne; exact hjS (Finset.mem_filter.mpr ⟨hjE, hne⟩)
        rw [hΛj0, mul_zero]
      · rw [hyE j hjE, Pi.zero_apply, zero_mul]
    have hQ0_space := mem_bmsSpuriousSpace_of_eval_eq_zero (S := ∅) hPinj hP hPne hQ0_amb hQ0_zero
    rw [bmsSpuriousSpace_empty_eq_bot hK hPinf hP hdeg, Submodule.mem_bot] at hQ0_space
    exact ht0 (sub_eq_zero.mp hQ0_space)
  refine ⟨S, hSE, hSne, fun j0 hj0 ↦ ?_⟩
  let c : B := evalAtPoint' (hP j0) (hPne j0) Λ
  have hc0 : c ≠ 0 := (Finset.mem_filter.mp hj0).2
  let μ : ↥(S.erase j0) → Bˣ := fun j ↦
    Units.mk0 (c⁻¹ * evalAtPoint' (hP j.1) (hPne j.1) Λ)
      (mul_ne_zero (inv_ne_zero hc0) (Finset.mem_filter.mp (Finset.mem_of_mem_erase j.2)).2)
  have hQmem : ∀ t : Fin m,
      c⁻¹ • ((N t : K) - (Λ : K) * virtualProjFun hexK hcc hK hm ζ p t f) ∈
        bmsSpuriousSpace P_inf P e α S := fun t ↦ by
    obtain ⟨hQt_amb, hQt_eval⟩ := hQ_eval t
    refine Submodule.smul_mem _ c⁻¹ (mem_bmsSpuriousSpace_of_eval_eq_zero hPinj hP hPne hQt_amb
      fun j hjS ↦ ?_)
    change evalAtPoint' (hP j) (hPne j) ⟨_, hQt_amb⟩ = 0
    rw [hQt_eval j]
    by_cases hjE : j ∈ E
    · have hΛj0 : evalAtPoint' (hP j) (hPne j) Λ = 0 := by
        by_contra hne; exact hjS (Finset.mem_filter.mpr ⟨hjE, hne⟩)
      rw [hΛj0, mul_zero]
    · rw [hyE j hjE, Pi.zero_apply, zero_mul]
  let Q : Fin m → bmsSpuriousSpace P_inf P e α S := fun t ↦ ⟨_, hQmem t⟩
  have hQne : Q ≠ 0 := by
    intro h0
    have ht0_eq := congrArg (fun g : Fin m → bmsSpuriousSpace P_inf P e α S ↦ (g t0 : K)) h0
    dsimp [Q] at ht0_eq
    rw [Algebra.smul_def, mul_eq_zero, map_eq_zero, inv_eq_zero] at ht0_eq
    exact ht0_eq.elim hc0 (fun hdiff ↦ ht0 (sub_eq_zero.mp hdiff))
  refine ⟨μ, Q, hQne, fun j t ↦ ?_⟩
  obtain ⟨hQt_amb, hQt_eval⟩ := hQ_eval t
  have hsec : (⟨(Q t : K), bmsSpuriousSpace_le_ambient P_inf P e α S (Q t).2⟩ :
      riemannRochSpace (((genus B K + e + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)) =
      c⁻¹ • ⟨(N t : K) - (Λ : K) * virtualProjFun hexK hcc hK hm ζ p t f, hQt_amb⟩ :=
    Subtype.ext rfl
  rw [hsec, evalAtPoint'_smul, hQt_eval j.1]
  by_cases hj0' : j.1 = j0
  · rw [dite_eq_left hj0', one_mul]
    have hΛj0 : evalAtPoint' (hP j.1) (hPne j.1) Λ = c := by subst hj0'; rfl
    rw [hΛj0, mul_left_comm, inv_mul_cancel₀ hc0, mul_one]
  · rw [dite_eq_right hj0']
    change c⁻¹ * evalAtPoint' (hP j.1) (hPne j.1) Λ * y j.1 t =
      c⁻¹ * (y j.1 t * evalAtPoint' (hP j.1) (hPne j.1) Λ)
    ring

private theorem spuriousData_of_eq [Fintype ι] [DecidableEq ι]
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
    (y : ι → Fin m → B) (hyE : ∀ j ∉ E, y j = 0)
    (hy : HasSpuriousBMSSolution hexK hcc hK hP hPne hm ζ p hpP f e α y)
    {S : Finset ι} (j0 : ι)
    (hS : (exists_bmsSpuriousData hexK hcc hK hPinf hPinj hP hPne hm ζ p hpP f hTt hdeg E y hyE
      hy).choose = S)
    (hj0 : j0 ∈ S) :
    ∃ (μ : ↥(S.erase j0) → Bˣ) (Q : Fin m → bmsSpuriousSpace P_inf P e α S),
      Q ≠ 0 ∧ ∀ (j : ↥S) (t : Fin m),
        (if hj0' : j.1 = j0 then (1 : B)
          else (μ ⟨j.1, Finset.mem_erase.mpr ⟨hj0', j.2⟩⟩ : B)) * y j.1 t =
          evalAtPoint' (hP j.1) (hPne j.1)
            ⟨(Q t : K), bmsSpuriousSpace_le_ambient P_inf P e α S (Q t).2⟩ := by
  subst hS
  exact (exists_bmsSpuriousData hexK hcc hK hPinf hPinj hP hPne hm ζ p hpP f hTt hdeg E y hyE
    hy).choose_spec.2.2 j0 hj0

/-- Exact `ℕ`-arithmetic counting bound for `spuriousErrorsOn`: multiplying by `(q^m - 1)^e'`
(where `e' := E.card ≤ e`) yields the standard interleaved BMS binomial sum multiplied by
`(q^l - 1)^e'`. Covers ALL nonzero `F`-errors on `E`, including those whose projection vanishes
at one or more coordinates of `E`. -/
theorem card_spuriousErrorsOn_mul_le [Fintype B] [Fintype F] [Fintype ι]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} (hPinf : P_inf.degree = 1)
    {P : ι → Place B K} (hPinj : Function.Injective P)
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m e α : ℕ} (hml : m < l) {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (p : Fin m → K) (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (f : riemannRochSpace (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)))
    (hTt : ∀ t : Fin m, virtualProjFun hexK hcc hK hml.le ζ p t f ∈
      riemannRochSpace ((α : ℤ) • WeilDivisor.ofPoint P_inf))
    (hdeg : (genus B K + e + α : ℤ) < Fintype.card ι) (E : Finset ι)
    (hp0 : ∀ j ∈ E, ∀ t₁ t₂ : Fin m,
      (P j).evalAtRational (hP j) ⟨p t₁, hpP t₁ j⟩ = 0 →
      (P j).evalAtRational (hP j) ⟨p t₂, hpP t₂ j⟩ = 0 → t₁ = t₂) :
    (spuriousErrorsOn hexK hcc hK hP hPne hml.le ζ p hpP f e α E).card *
        (Fintype.card B ^ m - 1) ^ E.card ≤
      (∑ k ∈ Finset.Icc 1 E.card,
        E.card.choose k * (Fintype.card B - 1) ^ (k - 1) *
          (Fintype.card B ^ m - 1) ^ (E.card - k) *
          (Fintype.card B ^ (m * Int.toNat (max 0
            ((genus B K + e + α : ℤ) - Fintype.card ι + k + 1))) - 1)) *
        (Fintype.card B ^ l - 1) ^ E.card := by
  classical
  let q := Fintype.card B
  let Bad := spuriousErrorsOn hexK hcc hK hP hPne hml.le ζ p hpP f e α E
  let proj : (↥E → {x : F // x ≠ 0}) → ι → Fin m → B := fun err ↦ extendArrayByZero E fun j ↦
    directErrorProjection hml.le ζ (fun t ↦ (P j.1).evalAtRational (hP j.1) ⟨p t, hpP t j.1⟩)
      (err j).1
  have hproj_notMem : ∀ err (j : ι), j ∉ E → proj err j = 0 := fun err j hj ↦
    extendArrayByZero_of_notMem _ hj
  let sup : (↥E → {x : F // x ≠ 0}) → Finset ι := fun err ↦
    if hy : HasSpuriousBMSSolution hexK hcc hK hP hPne hml.le ζ p hpP f e α (proj err) then
      (exists_bmsSpuriousData hexK hcc hK hPinf hPinj hP hPne hml.le ζ p hpP f hTt hdeg E
        (proj err) (hproj_notMem err) hy).choose
    else ∅
  have hFcard : Fintype.card F = q ^ l := by
    have _ : Module.Finite B F := Module.Finite.of_basis hDual.basisLeft
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := B) (V := F),
      Nat.card_eq_fintype_card, hDual.finrank_eq]
  have hFne0 : Fintype.card {x : F // x ≠ 0} = q ^ l - 1 := by
    rw [card_ne_zero_eq', hFcard]
  have hcover : Bad ⊆ (Finset.Icc 1 E.card).biUnion fun k ↦
      (E.powersetCard k).biUnion fun S ↦ Bad.filter fun err ↦ sup err = S := by
    intro err herr
    have hy := (mem_spuriousErrorsOn_iff hexK hcc hK hP hPne hml.le ζ p hpP f e α E err).mp herr
    have hsp := (exists_bmsSpuriousData hexK hcc hK hPinf hPinj hP hPne hml.le ζ p hpP f hTt
      hdeg E (proj err) (hproj_notMem err) hy).choose_spec
    have hsup_eq : sup err = (exists_bmsSpuriousData hexK hcc hK hPinf hPinj hP hPne hml.le ζ p
        hpP f hTt hdeg E (proj err) (hproj_notMem err) hy).choose := by
      dsimp only [sup]; exact dite_eq_left hy
    exact Finset.mem_biUnion.mpr ⟨(sup err).card,
      Finset.mem_Icc.mpr ⟨(hsup_eq ▸ hsp.2.1).card_pos,
        Finset.card_le_card (hsup_eq ▸ hsp.1)⟩,
      Finset.mem_biUnion.mpr ⟨sup err,
        Finset.mem_powersetCard.mpr ⟨hsup_eq ▸ hsp.1, rfl⟩,
        Finset.mem_filter.mpr ⟨herr, rfl⟩⟩⟩
  have hS_bound : ∀ k ∈ Finset.Icc 1 E.card, ∀ S ∈ E.powersetCard k,
      (Bad.filter fun err ↦ sup err = S).card ≤
        (q - 1) ^ (k - 1) *
          (q ^ (m * Int.toNat (max 0 ((genus B K + e + α : ℤ) - Fintype.card ι + k + 1))) - 1) *
          (q ^ (l - m)) ^ k * (q ^ l - 1) ^ (E.card - k) := by
    intro k hk S hS
    rw [Finset.mem_powersetCard] at hS; rcases hS with ⟨hSE, hSk⟩
    have hSne : S.Nonempty := Finset.card_pos.mp (by have := (Finset.mem_Icc.mp hk).1; omega)
    let j0 := Classical.choose hSne; have hj0 : j0 ∈ S := Classical.choose_spec hSne
    let BadFS := Bad.filter fun err ↦ sup err = S
    let L := bmsSpuriousSpace P_inf P e α S
    have _ : Module.Finite B
        (riemannRochSpace (((genus B K + e + α : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)) :=
      finiteDimensional_riemannRochSpace hK _
    have _ : Module.Finite B L := Module.Finite.of_injective
      (Submodule.inclusion (bmsSpuriousSpace_le_ambient P_inf P e α S))
      (Submodule.inclusion_injective _)
    have _ : Finite L := Module.finite_of_finite B
    let _ : Fintype L := Fintype.ofFinite L
    let Data := (↥(S.erase j0) → Bˣ) × {Q : Fin m → L // Q ≠ 0} ×
      (↥(E \ S) → {x : F // x ≠ 0})
    let encodeF : ↥BadFS → Data := fun err ↦
      have hy : HasSpuriousBMSSolution hexK hcc hK hP hPne hml.le ζ p hpP f e α
          (proj err.1) :=
        (mem_spuriousErrorsOn_iff hexK hcc hK hP hPne hml.le ζ p hpP f e α E err.1).mp
          (Finset.mem_filter.mp err.2).1
      have hS_eq : (exists_bmsSpuriousData hexK hcc hK hPinf hPinj hP hPne hml.le ζ p hpP f hTt
          hdeg E (proj err.1) (hproj_notMem err.1) hy).choose = S := by
        have hsup := (Finset.mem_filter.mp err.2).2
        dsimp only [sup] at hsup; rwa [dite_eq_left hy] at hsup
      let hw := spuriousData_of_eq hexK hcc hK hPinf hPinj hP hPne hml.le ζ p hpP f hTt hdeg E
        (proj err.1) (hproj_notMem err.1) hy j0 hS_eq hj0
      (hw.choose, ⟨hw.choose_spec.choose, hw.choose_spec.choose_spec.1⟩,
        fun j ↦ err.1 ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩)
    let yRec : Data → ↥S → Fin m → B := fun d j t ↦
      (if hj0' : j.1 = j0 then (1 : B)
        else ((d.1 ⟨j.1, Finset.mem_erase.mpr ⟨hj0', j.2⟩⟩ : Bˣ) : B)⁻¹) *
      evalAtPoint' (hP j.1) (hPne j.1)
        ⟨(d.2.1.1 t : K), bmsSpuriousSpace_le_ambient P_inf P e α S (d.2.1.1 t).2⟩
    have hfiber_sum := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset ↥BadFS)) (t := (Finset.univ : Finset Data)) (f := encodeF)
      (fun _ _ ↦ Finset.mem_univ _)
    have hfiber_le : ∀ d : Data,
        (Finset.univ.filter fun err : ↥BadFS ↦ encodeF err = d).card ≤
          (q ^ (l - m)) ^ k := by
      intro d
      let restrictS : ↥BadFS → ↥S → {x : F // x ≠ 0} := fun err j ↦ err.1 ⟨j.1, hSE j.2⟩
      let target : Finset (↥S → {x : F // x ≠ 0}) :=
        Fintype.piFinset fun j : ↥S ↦ Finset.univ.filter fun x : {x : F // x ≠ 0} ↦
          directErrorProjection hml.le ζ
            (fun t ↦ (P j.1).evalAtRational (hP j.1) ⟨p t, hpP t j.1⟩) x.1 = yRec d j
      have hinj_on : Set.InjOn restrictS
          (Finset.univ.filter fun err : ↥BadFS ↦ encodeF err = d) := by
        intro e1 he1 e2 he2 heq
        have hd1 := (Finset.mem_filter.mp he1).2
        have hd2 := (Finset.mem_filter.mp he2).2
        refine Subtype.ext (funext fun j ↦ ?_)
        by_cases hjS : j.1 ∈ S
        · exact congrFun heq ⟨j.1, hjS⟩
        · have hjDiff : j.1 ∈ E \ S := Finset.mem_sdiff.mpr ⟨j.2, hjS⟩
          have hr1 := congrArg (fun x : Data ↦ x.2.2 ⟨j.1, hjDiff⟩) hd1
          have hr2 := congrArg (fun x : Data ↦ x.2.2 ⟨j.1, hjDiff⟩) hd2
          exact hr1.trans hr2.symm
      have hmaps : ∀ err ∈ (Finset.univ.filter fun err : ↥BadFS ↦ encodeF err = d),
          restrictS err ∈ target := by
        intro err herr
        have hd : encodeF err = d := (Finset.mem_filter.mp herr).2
        simp only [target, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        intro j
        ext t
        have hy : HasSpuriousBMSSolution hexK hcc hK hP hPne hml.le ζ p hpP f e α
            (proj err.1) :=
          (mem_spuriousErrorsOn_iff hexK hcc hK hP hPne hml.le ζ p hpP f e α E err.1).mp
            (Finset.mem_filter.mp err.2).1
        have hS_eq : (exists_bmsSpuriousData hexK hcc hK hPinf hPinj hP hPne hml.le ζ p hpP f hTt
            hdeg E (proj err.1) (hproj_notMem err.1) hy).choose = S := by
          have hsup := (Finset.mem_filter.mp err.2).2
          dsimp only [sup] at hsup; rwa [dite_eq_left hy] at hsup
        let hw := spuriousData_of_eq hexK hcc hK hPinf hPinj hP hPne hml.le ζ p hpP f hTt hdeg
          E (proj err.1) (hproj_notMem err.1) hy j0 hS_eq hj0
        have heq_w := hw.choose_spec.choose_spec.2 j t
        have hproj_j : proj err.1 j.1 t = directErrorProjection hml.le ζ
            (fun s ↦ (P j.1).evalAtRational (hP j.1) ⟨p s, hpP s j.1⟩)
            (restrictS err j).1 t := by
          dsimp only [proj, restrictS]
          rw [extendArrayByZero_of_mem _ (hSE j.2)]
        have hμ_eq : hw.choose = d.1 := congrArg Prod.fst hd
        have hQ_eq : hw.choose_spec.choose = d.2.1.1 :=
          congrArg (fun x : Data ↦ x.2.1.1) hd
        rw [hproj_j] at heq_w
        dsimp only [yRec]
        rw [← hμ_eq, ← hQ_eq, ← heq_w]
        by_cases hj0' : j.1 = j0
        · rw [dite_eq_left hj0', dite_eq_left hj0', one_mul, one_mul]
        · rw [dite_eq_right hj0', dite_eq_right hj0', ← mul_assoc,
            inv_mul_cancel₀ (Units.ne_zero _), one_mul]
      have hcard_target : target.card ≤ (q ^ (l - m)) ^ k := by
        rw [Fintype.card_piFinset]
        have hfac : ∀ j : ↥S, (Finset.univ.filter fun x : {x : F // x ≠ 0} ↦
            directErrorProjection hml.le ζ
              (fun t ↦ (P j.1).evalAtRational (hP j.1) ⟨p t, hpP t j.1⟩) x.1 =
              yRec d j).card ≤ q ^ (l - m) := by
          intro j
          refine (Finset.card_le_card_of_injOn
            (t := Finset.univ.filter fun x : F ↦ directErrorProjection hml.le ζ
              (fun t ↦ (P j.1).evalAtRational (hP j.1) ⟨p t, hpP t j.1⟩) x = yRec d j)
            Subtype.val
            (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)).trans_eq ?_
          exact card_fiber_directErrorProjection hml hDual _ (hp0 j.1 (hSE j.2)) (yRec d j)
        refine (Finset.prod_le_prod (fun j _ ↦ hfac j)).trans_eq ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hSk]
      exact (Finset.card_le_card_of_injOn restrictS hmaps hinj_on).trans hcard_target
    have hBadFS_le : BadFS.card ≤ Fintype.card Data * (q ^ (l - m)) ^ k := by
      rw [← Fintype.card_coe BadFS, ← Finset.card_univ, hfiber_sum]
      refine (Finset.sum_le_sum fun d _ ↦ hfiber_le d).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hμ_card : Fintype.card (↥(S.erase j0) → Bˣ) = (q - 1) ^ (k - 1) := by
      rw [Fintype.card_fun, Fintype.card_units, Fintype.card_coe, Finset.card_erase_of_mem hj0,
        hSk]
    have hRest_card : Fintype.card (↥(E \ S) → {x : F // x ≠ 0}) = (q ^ l - 1) ^ (E.card - k) := by
      rw [Fintype.card_fun, Fintype.card_coe, Finset.card_sdiff_of_subset hSE, hSk, hFne0]
    have hQ_card : Fintype.card {Q : Fin m → L // Q ≠ 0} ≤
        q ^ (m * Int.toNat (max 0 ((genus B K + e + α : ℤ) - Fintype.card ι + k + 1))) - 1 := by
      rw [card_ne_zero_eq', Fintype.card_fun, Fintype.card_fin,
        Module.card_eq_pow_finrank (K := B) (V := L)]
      have hfin_le := finrank_bmsSpuriousSpace_le hK hexK hPinf hP e α S; rw [hSk] at hfin_le
      have hpow_le : q ^ (Module.finrank B L * m) ≤
          q ^ (m * Int.toNat (max 0 ((genus B K + e + α : ℤ) - Fintype.card ι + k + 1))) := by
        rw [mul_comm (Module.finrank B L) m]
        exact Nat.pow_le_pow_right Fintype.card_pos (Nat.mul_le_mul_left m hfin_le)
      rw [← pow_mul]; exact Nat.sub_le_sub_right hpow_le 1
    have hData_le : Fintype.card Data ≤ (q - 1) ^ (k - 1) *
        (q ^ (m * Int.toNat (max 0 ((genus B K + e + α : ℤ) - Fintype.card ι + k + 1))) - 1) *
        (q ^ l - 1) ^ (E.card - k) := by
      dsimp only [Data]
      rw [Fintype.card_prod, Fintype.card_prod, hμ_card, hRest_card, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hQ_card)
    refine hBadFS_le.trans ?_
    calc
      Fintype.card Data * (q ^ (l - m)) ^ k ≤
          ((q - 1) ^ (k - 1) *
            (q ^ (m * Int.toNat (max 0 ((genus B K + e + α : ℤ) - Fintype.card ι + k + 1))) - 1) *
            (q ^ l - 1) ^ (E.card - k)) * (q ^ (l - m)) ^ k :=
        Nat.mul_le_mul_right _ hData_le
      _ = (q - 1) ^ (k - 1) *
          (q ^ (m * Int.toNat (max 0 ((genus B K + e + α : ℤ) - Fintype.card ι + k + 1))) - 1) *
          (q ^ (l - m)) ^ k * (q ^ l - 1) ^ (E.card - k) := by ring
  have hBad_card : Bad.card ≤ ∑ k ∈ Finset.Icc 1 E.card,
      E.card.choose k * (q - 1) ^ (k - 1) *
        (q ^ (m * Int.toNat (max 0 ((genus B K + e + α : ℤ) - Fintype.card ι + k + 1))) - 1) *
        (q ^ (l - m)) ^ k * (q ^ l - 1) ^ (E.card - k) := by
    refine (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans ?_)
    refine Finset.sum_le_sum fun k hk ↦ Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_sum fun S hS ↦ hS_bound k hk S hS).trans_eq ?_
    rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]; ring
  have hq_pos : 0 < q := Fintype.card_pos
  have hq_pow_le : q ^ (l - m) * (q ^ m - 1) ≤ q ^ l - 1 := by
    have hmul : q ^ (l - m) * q ^ m = q ^ l := by
      rw [← pow_add, Nat.sub_add_cancel hml.le]
    have h1 : 1 ≤ q ^ (l - m) := Nat.one_le_pow _ _ hq_pos
    have h2 : 1 ≤ q ^ m := Nat.one_le_pow _ _ hq_pos
    zify [h1, h2, Nat.one_le_pow l q hq_pos] at hmul ⊢
    nlinarith
  calc
    Bad.card * (q ^ m - 1) ^ E.card ≤
        (∑ k ∈ Finset.Icc 1 E.card,
          E.card.choose k * (q - 1) ^ (k - 1) *
            (q ^ (m * Int.toNat (max 0 ((genus B K + e + α : ℤ) - Fintype.card ι + k + 1))) - 1) *
            (q ^ (l - m)) ^ k * (q ^ l - 1) ^ (E.card - k)) * (q ^ m - 1) ^ E.card :=
      Nat.mul_le_mul_right _ hBad_card
    _ = ∑ k ∈ Finset.Icc 1 E.card,
          E.card.choose k * (q - 1) ^ (k - 1) *
            (q ^ (m * Int.toNat (max 0 ((genus B K + e + α : ℤ) - Fintype.card ι + k + 1))) - 1) *
            ((q ^ (l - m) * (q ^ m - 1)) ^ k * (q ^ l - 1) ^ (E.card - k) *
              (q ^ m - 1) ^ (E.card - k)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hke : k ≤ E.card := (Finset.mem_Icc.mp hk).2
      have hsplit : (q ^ m - 1) ^ E.card = (q ^ m - 1) ^ k * (q ^ m - 1) ^ (E.card - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hke]
      rw [hsplit, mul_pow]; ring
    _ ≤ ∑ k ∈ Finset.Icc 1 E.card,
          E.card.choose k * (q - 1) ^ (k - 1) *
            (q ^ (m * Int.toNat (max 0 ((genus B K + e + α : ℤ) - Fintype.card ι + k + 1))) - 1) *
            ((q ^ l - 1) ^ k * (q ^ l - 1) ^ (E.card - k) * (q ^ m - 1) ^ (E.card - k)) := by
      refine Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq_pow_le k)))
    _ = (∑ k ∈ Finset.Icc 1 E.card,
          E.card.choose k * (q - 1) ^ (k - 1) * (q ^ m - 1) ^ (E.card - k) *
            (q ^ (m * Int.toNat (max 0
              ((genus B K + e + α : ℤ) - Fintype.card ι + k + 1))) - 1)) *
          (q ^ l - 1) ^ E.card := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hke : k ≤ E.card := (Finset.mem_Icc.mp hk).2
      have hsplit : (q ^ l - 1) ^ E.card = (q ^ l - 1) ^ k * (q ^ l - 1) ^ (E.card - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hke]
      rw [hsplit]; ring

/-- Full failure-probability bound over all nonzero `F`-errors on `E` of size `E.card ≤ e`
(including errors whose projection vanishes at one or more coordinates of `E`). -/
theorem prob_spuriousErrorsOn_le_threshold_of_le [Fintype B] [Fintype F] [Fintype ι]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} (hPinf : P_inf.degree = 1)
    {P : ι → Place B K} (hPinj : Function.Injective P)
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m e α : ℕ} (hm0 : 0 < m) (hml : m < l)
    {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (p : Fin m → K) (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (E : Finset ι) (hEcard : E.card ≤ e)
    (hp0 : ∀ j ∈ E, ∀ t₁ t₂ : Fin m,
      (P j).evalAtRational (hP j) ⟨p t₁, hpP t₁ j⟩ = 0 →
      (P j).evalAtRational (hP j) ⟨p t₂, hpP t₂ j⟩ = 0 → t₁ = t₂)
    (f : riemannRochSpace (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)))
    (hTt : ∀ t : Fin m, virtualProjFun hexK hcc hK hml.le ζ p t f ∈
      riemannRochSpace ((α : ℤ) • WeilDivisor.ofPoint P_inf))
    (hdeg : (genus B K + e + α : ℤ) < Fintype.card ι) (c : ℝ)
    (hc : (e : ℝ) ≤
      ((Fintype.card ι : ℤ) - genus B K - α - 1 : ℤ) * vpBmsSlope (Fintype.card B) m -
        (c - 1) / ((m : ℝ) + vpBmsRatioLog (Fintype.card B) m)) :
    ((spuriousErrorsOn hexK hcc hK hP hPne hml.le ζ p hpP f e α E).card : ℝ) /
        ((Fintype.card B : ℝ) ^ l - 1) ^ E.card ≤
      (Fintype.card B : ℝ) / ((Fintype.card B : ℝ) ^ c * ((Fintype.card B : ℝ) - 1)) := by
  let q := Fintype.card B
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hqm_gt1 : (1 : ℝ) < (q : ℝ) ^ m :=
    one_lt_pow₀ (by exact_mod_cast (by omega : 1 < q)) (by omega)
  have hql_gt1 : (1 : ℝ) < (q : ℝ) ^ l :=
    one_lt_pow₀ (by exact_mod_cast (by omega : 1 < q)) (by omega)
  have hqmm1_pos : (0 : ℝ) < (q : ℝ) ^ m - 1 := by linarith
  have hqlm1_pos : (0 : ℝ) < (q : ℝ) ^ l - 1 := by linarith
  have hqm1_nat : 1 ≤ q ^ m := Nat.one_le_pow m q Fintype.card_pos
  have hql1_nat : 1 ≤ q ^ l := Nat.one_le_pow l q Fintype.card_pos
  have hnat := card_spuriousErrorsOn_mul_le hexK hcc hK hPinf hPinj hP hPne hml hDual p hpP f hTt
    hdeg E hp0
  have hreal : ((spuriousErrorsOn hexK hcc hK hP hPne hml.le ζ p hpP f e α E).card : ℝ) *
        ((q : ℝ) ^ m - 1) ^ E.card ≤
      ((∑ k ∈ Finset.Icc 1 E.card,
          E.card.choose k * (q - 1) ^ (k - 1) * (q ^ m - 1) ^ (E.card - k) *
            (q ^ (m * Int.toNat (max 0
              ((genus B K + e + α : ℤ) - Fintype.card ι + k + 1))) - 1) : ℕ) : ℝ) *
        ((q : ℝ) ^ l - 1) ^ E.card := by
    change ((spuriousErrorsOn hexK hcc hK hP hPne hml.le ζ p hpP f e α E).card *
        (q ^ m - 1) ^ E.card : ℕ) ≤ _ at hnat
    have hR := (Nat.cast_le (α := ℝ)).mpr hnat
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hqm1_nat,
      Nat.cast_sub hql1_nat, Nat.cast_pow, Nat.cast_pow, Nat.cast_one] at hR
  have hdiv : ((spuriousErrorsOn hexK hcc hK hP hPne hml.le ζ p hpP f e α E).card : ℝ) /
        ((q : ℝ) ^ l - 1) ^ E.card ≤
      ((∑ k ∈ Finset.Icc 1 E.card,
          E.card.choose k * (q - 1) ^ (k - 1) * (q ^ m - 1) ^ (E.card - k) *
            (q ^ (m * Int.toNat (max 0
              ((genus B K + e + α : ℤ) - Fintype.card ι + k + 1))) - 1) : ℕ) : ℝ) /
        ((q : ℝ) ^ m - 1) ^ E.card := by
    rw [div_le_div_iff₀ (pow_pos hqlm1_pos _) (pow_pos hqmm1_pos _)]
    exact hreal
  exact hdiv.trans (vpBms_sum_le_threshold_of_le hq2 hm0 hEcard c hc)

/-- Full failure-probability bound over all `(q^l - 1)^e` nonzero `F`-errors supported on `E`
(of exact size `E.card = e`), covering every `err` regardless of whether `directErrorProjection`
vanishes at some coordinates of `E`. -/
theorem prob_spuriousErrorsOn_le_threshold [Fintype B] [Fintype F] [Fintype ι]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P_inf : Place B K} (hPinf : P_inf.degree = 1)
    {P : ι → Place B K} (hPinj : Function.Injective P)
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
    {β l m e α : ℕ} (hm0 : 0 < m) (hml : m < l)
    {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (p : Fin m → K) (hpP : ∀ t : Fin m, ∀ j : ι, p t ∈ (P j).integers)
    (E : Finset ι) (hEcard : E.card = e)
    (hp0 : ∀ j ∈ E, ∀ t₁ t₂ : Fin m,
      (P j).evalAtRational (hP j) ⟨p t₁, hpP t₁ j⟩ = 0 →
      (P j).evalAtRational (hP j) ⟨p t₂, hpP t₂ j⟩ = 0 → t₁ = t₂)
    (f : riemannRochSpace (Divisor.conorm F K_l ((β : ℤ) • WeilDivisor.ofPoint P_inf)))
    (hTt : ∀ t : Fin m, virtualProjFun hexK hcc hK hml.le ζ p t f ∈
      riemannRochSpace ((α : ℤ) • WeilDivisor.ofPoint P_inf))
    (hdeg : (genus B K + e + α : ℤ) < Fintype.card ι) (c : ℝ)
    (hc : (e : ℝ) ≤
      ((Fintype.card ι : ℤ) - genus B K - α - 1 : ℤ) * vpBmsSlope (Fintype.card B) m -
        (c - 1) / ((m : ℝ) + vpBmsRatioLog (Fintype.card B) m)) :
    ((spuriousErrorsOn hexK hcc hK hP hPne hml.le ζ p hpP f e α E).card : ℝ) /
        ((Fintype.card B : ℝ) ^ l - 1) ^ e ≤
      (Fintype.card B : ℝ) / ((Fintype.card B : ℝ) ^ c * ((Fintype.card B : ℝ) - 1)) :=
  hEcard ▸ prob_spuriousErrorsOn_le_threshold_of_le hexK hcc hK hPinf hPinj hP hPne hm0 hml hDual
    p hpP E hEcard.le hp0 f hTt hdeg c hc

end CompleteErrorProjectionFailure

end Papers.arxiv_2404_07201
