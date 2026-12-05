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

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ZetaSchmidt
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

/-!
# Genuine-Carrier Counterexamples to Source Erratum 5 in `arXiv:2404.07201v1`

Concrete, genuine-carrier counterexamples (over `RatFunc`, with constant field extensions built
via `TauCeti.finiteField_exists_constantCompositum_finrank_eq`) showing falsity of the unrepaired
interleaved decoding proposition `\label{P:interleaved}` (`FDONTC.tex` lines 600–606) under all
standing hypotheses, using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2404.07201».erratum_interleaved_deterministic_l_vs_m_counterexample`: deterministic
  and `l`-vs-`m` rate counterexample to `\label{P:interleaved}`.
- `Papers.«arxiv-2404.07201».erratum_interleaved_minus_one_counterexample`: probabilistic `- 1`
  and `l`-vs-`m` counterexample to `\label{P:interleaved}` (`card_preimage_badBMSErrors_eq`).

## Source correspondence & errata

See `FDONTC.tex` (`arXiv:2404.07201v1`) and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_07201

open Polynomial TauCeti TauCeti.AlgebraicGeometry

section InterleavedErrataHelpers

private theorem exists_constantExt_traceDualPair (B K : Type) [Field B] [Finite B] [Field K]
    [Algebra B K] (hK : IsFunctionField B K) {l : ℕ} (hl : 0 < l) :
    ∃ (F K_l : Type) (_ : Field F) (_ : Field K_l) (_ : Algebra B F) (_ : Algebra F K_l)
      (_ : Algebra B K_l) (_ : Algebra K K_l) (_ : IsScalarTower B F K_l)
      (_ : IsScalarTower B K K_l) (_ : Algebra.IsIntegral K K_l) (_ : Algebra.IsSeparable B F)
      (_ : ∀ P : Place B K, Finite {P' : Place F K_l // P'.restrict B K = P})
      (_ : Finite F) (_ : FiniteDimensional B F),
      constantCompositum K F K_l = ⊤ ∧ Module.finrank B F = l ∧
      ∃ ζ ν : Fin l → F, IsTraceDualPair B ζ ν := by
  obtain ⟨K_l, F, hfin, _, hcc, hrank⟩ :=
    TauCeti.finiteField_exists_constantCompositum_finrank_eq (k := B) (F := K) hl
  have _ := hfin; have _ := finiteDimensional_of_constantCompositum_eq_top (k := B) hcc
  obtain ⟨ζ₀, ν₀, hDual₀⟩ := exists_isTraceDualPair B F
  let e : Fin l ≃ Fin (Module.finrank B F) := finCongr hrank.symm
  refine ⟨F, K_l, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, Algebra.IsIntegral.of_finite K K_l,
    Algebra.IsAlgebraic.isSeparable_of_perfectField,
    fun P ↦ (Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hK hcc P).to_subtype,
    Module.finite_of_finite B, hfin, hcc, hrank, ζ₀ ∘ e, ν₀ ∘ e,
    IsTraceDualPair.of_finrank_eq hrank fun s j ↦ ?_⟩
  dsimp; rw [hDual₀.trace_mul_eq (e s) (e j)]; simp [e.injective.eq_iff]

private theorem dual_basis_ne_zero {B F : Type*} [Field B] [Field F] [Algebra B F]
    {l : ℕ} {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν) (k : Fin l) : ν k ≠ 0 :=
  fun h0 ↦ zero_ne_one (α := B) (by simpa [h0] using hDual.trace_mul_eq k k)

private theorem evalAtRational_eq_zero_of_eq {B K : Type*} [Field B] [Field K] [Algebra B K]
    {P : Place B K} (hP : P.degree = 1) {x : K} (hx0 : x = 0) (hx : x ∈ P.integers) :
    P.evalAtRational hP ⟨x, hx⟩ = 0 :=
  (congrArg (P.evalAtRational hP) (Subtype.ext hx0)).trans (map_zero _)

private theorem virtualProjFun_zero {B K F K_l : Type*} [Field B] [Field K] [Field F] [Field K_l]
    [Algebra B K] [Algebra B F] [Algebra F K_l] [Algebra B K_l] [Algebra K K_l]
    [IsScalarTower B F K_l] [IsScalarTower B K K_l] [Algebra.IsSeparable B F]
    [Algebra.IsIntegral K K_l] [∀ P : Place B K, Finite {P' : Place F K_l // P'.restrict B K = P}]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {G : Divisor B K} {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F)
    (p : Fin m → K) (t : Fin m) :
    virtualProjFun hexK hcc hK hm ζ p t (0 : riemannRochSpace (Divisor.conorm F K_l G)) = 0 := by
  rw [← zero_smul B (0 : _), virtualProjFun_smul, zero_smul]

private theorem evalAtRational_virtualProjFun_zero {B K F K_l : Type*} [Field B] [Field K]
    [Field F] [Field K_l] [Algebra B K] [Algebra B F] [Algebra F K_l] [Algebra B K_l]
    [Algebra K K_l] [IsScalarTower B F K_l] [IsScalarTower B K K_l] [Algebra.IsSeparable B F]
    [Algebra.IsIntegral K K_l] [∀ P : Place B K, Finite {P' : Place F K_l // P'.restrict B K = P}]
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {G : Divisor B K} {Pj : Place B K} (hPj : Pj.degree = 1)
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K) (t : Fin m)
    (hmem : virtualProjFun hexK hcc hK hm ζ p t
      (0 : riemannRochSpace (Divisor.conorm F K_l G)) ∈ Pj.integers) :
    Pj.evalAtRational hPj ⟨virtualProjFun hexK hcc hK hm ζ p t
      (0 : riemannRochSpace (Divisor.conorm F K_l G)), hmem⟩ = 0 :=
  evalAtRational_eq_zero_of_eq hPj (virtualProjFun_zero hexK hcc hK hm ζ p t) hmem

private theorem ratFunc_poly_mem_riemannRochSpace {B : Type*} [Field B] (p : B[X]) {d : ℕ}
    (hp : p.natDegree ≤ d) : algebraMap B[X] (RatFunc B) p ∈
      riemannRochSpace ((d : ℤ) • WeilDivisor.ofPoint (Place.infty B)) := by
  classical
  rw [mem_riemannRochSpace_zsmul_ofPoint_infty_iff]; refine ⟨p, ?_, rfl⟩
  by_cases hp0 : p = 0 <;>
    [simp [hp0]; exact Polynomial.degree_le_natDegree.trans (by exact_mod_cast hp)]

private theorem ratFunc_poly_mem_rrGenus {B : Type*} [Field B] (p : B[X]) {d : ℕ}
    (hp : p.natDegree ≤ d) : algebraMap B[X] (RatFunc B) p ∈ riemannRochSpace
      (((genus B (RatFunc B) + d : ℕ) : ℤ) • WeilDivisor.ofPoint (Place.infty B)) := by
  rw [TauCeti.genus_ratFunc, zero_add]; exact ratFunc_poly_mem_riemannRochSpace p hp

private theorem evalAtRational_ratFunc_poly_eq {B : Type*} [Field B] (a : B) (p : B[X])
    {P : Place B (RatFunc B)} (hPa : P = Place.adicOfIrreducible (irreducible_X_sub_C a))
    (hP : P.degree = 1) {x : RatFunc B} (hx : x = algebraMap B[X] (RatFunc B) p)
    (hmem : x ∈ P.integers) : P.evalAtRational hP ⟨x, hmem⟩ = p.eval a := by
  subst hPa hx; exact Place.evalAtRational_algebraMap_polynomial_adicOfIrreducible_X_sub_C a p

private theorem ratFunc_algebraMap_ne_zero {B : Type*} [Field B] {p : B[X]} (hp : p ≠ 0) :
    algebraMap B[X] (RatFunc B) p ≠ 0 :=
  fun h ↦ hp (RatFunc.algebraMap_injective B (h.trans (map_zero _).symm))

private theorem evalAtRational_ratFunc_finPlace {B : Type*} [Field B] {n : ℕ}
    {P : Fin n → Place B (RatFunc B)}
    (hP_eq : ∀ j, P j = Place.adicOfIrreducible (irreducible_X_sub_C (j.1 : B)))
    (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ Place.infty B) (q : B[X]) {d : ℕ}
    (hq : q.natDegree ≤ d) (j : Fin n) :
    (P j).evalAtRational (hP j) ⟨algebraMap B[X] (RatFunc B) q,
      Divisor.mem_integers_of_mem_riemannRochSpace (by rw [WeilDivisor.coeff_zsmul,
        WeilDivisor.coeff_ofPoint_of_ne (hPne j), mul_zero]) (ratFunc_poly_mem_rrGenus q hq)⟩ =
      q.eval (j.1 : B) :=
  evalAtRational_ratFunc_poly_eq (j.1 : B) q (hP_eq j) (hP j) rfl _

private theorem ratFunc_poly_mem_integers_adic {B : Type*} [Field B] (a : B) (p : B[X]) :
    algebraMap B[X] (RatFunc B) p ∈ (Place.adicOfIrreducible (irreducible_X_sub_C a)).integers :=
  (Place.adicOfIrreducible (irreducible_X_sub_C a)).algebraMap_polynomial_mem_integers
    (Place.X_mem_integers_adicOfIrreducible (irreducible_X_sub_C a)) RatFunc.algebraMap_X.symm p

private theorem fin_natCast_zmod_inj {p n : ℕ} (hnp : n ≤ p) :
    Function.Injective (fun j : Fin n ↦ (j.1 : ZMod p)) := fun i j hij ↦ Fin.ext (by
  have hv := congrArg ZMod.val hij
  rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.2 hnp),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le j.2 hnp)] at hv)

private theorem ratFunc_finPlace_specs (p n : ℕ) [Fact (Nat.Prime p)] (hn : n ≤ p) :
    let P : Fin n → Place (ZMod p) (RatFunc (ZMod p)) :=
      fun j ↦ Place.adicOfIrreducible (irreducible_X_sub_C (j.1 : ZMod p))
    Function.Injective P ∧ (∀ j, (P j).degree = 1) ∧ (∀ j, P j ≠ Place.infty (ZMod p)) :=
  ⟨Place.adicOfIrreducible_X_sub_C_injective.comp (fin_natCast_zmod_inj hn),
    fun _ ↦ Place.degree_adicOfIrreducible_X_sub_C _, fun _ ↦ Place.adicOfIrreducible_ne_infty _⟩

end InterleavedErrataHelpers

section Erratum5Interleaved

private def interleavedDir11 (k : Fin 12) : Fin 2 → ZMod 11 :=
  if k.1 < 11 then ![1, (k.1 : ZMod 11)] else ![0, 1]

private theorem interleavedDir11_ne_zero (k : Fin 12) : interleavedDir11 k ≠ 0 := fun h ↦ by
  dsimp only [interleavedDir11] at h; split_ifs at h
  exacts [(by decide : (1 : ZMod 11) ≠ 0) (congrFun h 0),
    (by decide : (1 : ZMod 11) ≠ 0) (congrFun h 1)]

private theorem interleavedDir11_eq_of_smul_eq {k k' : Fin 12} {a b : ZMod 11} (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a • interleavedDir11 k = b • interleavedDir11 k') : k = k' := by
  have _ : Fact (Nat.Prime 11) := ⟨by decide⟩; dsimp only [interleavedDir11] at hab
  split_ifs at hab with hk hk'
  · have h0 : a = b := by simpa using congrFun hab 0
    have h1 : a * (k.1 : ZMod 11) = b * (k'.1 : ZMod 11) := by simpa using congrFun hab 1
    rw [← h0] at h1; have hv := congrArg ZMod.val (mul_left_cancel₀ ha h1)
    rw [ZMod.val_natCast_of_lt hk, ZMod.val_natCast_of_lt hk'] at hv; exact Fin.ext hv
  · exact absurd (by simpa using congrFun hab 0 : a = 0) ha
  · exact absurd (by simpa using congrFun hab 0 : 0 = b) hb.symm
  · exact Fin.ext (by omega)

private theorem card_subtype_ne_eq {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype_compl (fun x : α ↦ x = a), (Fintype.card_eq_one_iff.mpr
    ⟨⟨a, rfl⟩, fun x ↦ Subtype.ext x.2⟩ : Fintype.card {x : α // x = a} = 1)]

private theorem ratFunc_vanishingPoly_specs {p n e : ℕ} [Fact (Nat.Prime p)] (hn : n ≤ p)
    (E : Finset (Fin n)) (hE : E.card = e) :
    let h : (ZMod p)[X] := ∏ j ∈ Finset.univ \ E, (X - C (j.1 : ZMod p))
    h ≠ 0 ∧ h.natDegree ≤ n - e ∧ (∀ j ∈ E, h.eval (j.1 : ZMod p) ≠ 0) ∧
      (∀ j ∉ E, h.eval (j.1 : ZMod p) = 0) := by
  intro h; refine ⟨Finset.prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _,
    (natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun j _ ↦
      (natDegree_X_sub_C (j.1 : ZMod p)).le).trans
      (by simp [Finset.card_sdiff_of_subset (Finset.subset_univ _), hE])),
    fun j hj ↦ by
      rw [eval_prod, Finset.prod_ne_zero_iff]; intro i hi; rw [Finset.mem_sdiff] at hi
      rw [eval_sub, eval_X, eval_C, sub_ne_zero]
      exact (fin_natCast_zmod_inj hn).ne fun heq ↦ hi.2 (heq ▸ hj),
    fun j hj ↦ by
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩) (by simp)⟩

/-- Counterexample to Proposition `\label{P:interleaved}` (`FDONTC.tex` lines 600–606,
deterministic decoding and `l` vs `m` rate threshold): on `B = ZMod 13`, `K = RatFunc B`,
`l = 5, m = 1, n = 12`, `β = 0, α = 2, g = 0, e = 6`, `p 0 = RatFunc.X`, `E = {0..5}`, the
uniform all-ones `B`-error `y0` (lifted to `errF _ = ν 0` over `F`) lies in `badBMSErrors` and
produces a spurious BMS kernel vector while satisfying BOTH the `vpBmsSlope 13 5` threshold and
the literal `l = 5` BMS threshold `(12 - 2 - 0) * b - 1 / (5 * a + 1)`. -/
theorem erratum_interleaved_deterministic_l_vs_m_counterexample :
    let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
    let B : Type := ZMod 13
    let K : Type := RatFunc B
    let hK : IsFunctionField B K := IsFunctionField.ratFunc B
    let P_inf : Place B K := Place.infty B
    let P : Fin 12 → Place B K := fun j ↦ Place.adicOfIrreducible (irreducible_X_sub_C (j.1 : B))
    let p : Fin 1 → K := ![RatFunc.X]
    let E : Finset (Fin 12) := Finset.univ.filter (fun j : Fin 12 ↦ j.1 < 6)
    ∃ (F K_l : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (_ : Field K_l)
      (_ : Algebra B F) (_ : Algebra F K_l) (_ : Algebra B K_l) (_ : Algebra K K_l)
      (_ : IsScalarTower B F K_l) (_ : IsScalarTower B K K_l) (_ : Algebra.IsIntegral K K_l)
      (_ : Algebra.IsSeparable B F)
      (_ : ∀ Q : Place B K, Finite {Q' : Place F K_l // Q'.restrict B K = Q})
      (hcc : constantCompositum K F K_l = ⊤) (_ : Module.finrank B F = 5) (ζ ν : Fin 5 → F),
      IsTraceDualPair B ζ ν ∧
      ∃ (hexK : IsIntegrallyClosedIn B K)
        (hPinj : Function.Injective P) (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
        (hpP : ∀ t j, p t ∈ (P j).integers)
        (f : riemannRochSpace (Divisor.conorm F K_l ((0 : ℤ) • WeilDivisor.ofPoint P_inf))),
        (∀ t : Fin 1, virtualProjFun hexK hcc hK (by decide : 1 ≤ 5) ζ p t f ∈
          riemannRochSpace ((2 : ℤ) • WeilDivisor.ofPoint P_inf)) ∧
        E.card = 6 ∧
        (genus B K + 6 + 2 : ℤ) < Fintype.card (Fin 12) ∧
        ∃ (y0 : ↥E → {v : Fin 1 → B // v ≠ 0}) (errF : ↥E → {x : F // x ≠ 0}),
          (∀ j : ↥E, directErrorProjection (by decide : 1 ≤ 5) ζ
            (fun t ↦ (P j.1).evalAtRational (hP j.1) ⟨p t, hpP t j.1⟩) (errF j).1 = (y0 j).1) ∧
          HasSpuriousBMSSolution hexK hcc hK hP hPne (by decide : 1 ≤ 5) ζ p hpP f 6 2
            (extendErrorByZero E y0) ∧
          y0 ∈ badBMSErrors hexK hcc hK hP hPne (by decide : 1 ≤ 5) ζ p hpP f 6 2 E ∧
          errF ∈ Finset.univ.filter (fun err : ↥E → {x : F // x ≠ 0} ↦
            ∃ y ∈ badBMSErrors hexK hcc hK hP hPne (by decide : 1 ≤ 5) ζ p hpP f 6 2 E,
              ∀ j : ↥E, directErrorProjection (by decide : 1 ≤ 5) ζ
                (fun t ↦ (P j.1).evalAtRational (hP j.1) ⟨p t, hpP t j.1⟩) (err j).1 =
                (y j).1) ∧
          (∃ (s s' : ℕ)
            (bN : Module.Basis (Fin s) B
              (riemannRochSpace (((genus B K + 6 + 2 : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
            (bD : Module.Basis (Fin s') B
              (riemannRochSpace (((genus B K + 6 : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf)))
            (v : (Fin 5 × Fin s ⊕ Fin s') → B),
            v ∈ LinearMap.ker (bmsFullMatrix (l := 5) hP hPne bN bD (fun t j ↦
              (P j).evalAtRational (hP j)
                ⟨virtualProjFun hexK hcc hK (by decide : 1 ≤ 5) ζ p t f,
                  virtualProjFun_mem_integers hexK hcc hK (by decide : 1 ≤ 5) ζ p t f
                    (by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne j),
                      mul_zero]) (hpP t j)⟩ +
                extendErrorByZero E y0 j t)).mulVecLin ∧
            v ≠ 0 ∧
            ∃ t : Fin 1, bmsRecoveredProj (by decide : 1 ≤ 5) bN bD v t ≠
              virtualProjFun hexK hcc hK (by decide : 1 ≤ 5) ζ p t f) ∧
          (6 : ℝ) ≤ (((12 : ℤ) - genus B K - (2 : ℕ) : ℤ) : ℝ) * vpBmsSlope 13 5 -
            1 / (5 * vpBmsRatioLog 13 5 + 1) ∧
          (let a_lit : ℝ := Real.log ((13 : ℝ) ^ 5 - 1) / Real.log ((13 : ℝ) ^ 5)
           let b_lit : ℝ := 5 * a_lit / (5 * a_lit + 1)
           (6 : ℝ) ≤ (((12 : ℤ) - genus B K - (2 : ℕ) : ℤ) : ℝ) * b_lit -
            1 / (a_lit * 5 + 1)) := by
  intro _ B K hK P_inf P p E
  classical
  obtain ⟨F, K_l, _, _, _, _, _, _, _, _, hint, hsep, hplace, _, _, hcc, hrank, ζ, ν, hDual⟩ :=
    exists_constantExt_traceDualPair B K hK (by decide : 0 < 5)
  let _ := Fintype.ofFinite F; have hexK := isIntegrallyClosedIn_ratFunc (k := B)
  obtain ⟨hPinj, hP, hPne⟩ := ratFunc_finPlace_specs 13 12 (by decide)
  have hpP : ∀ (t : Fin 1) (j : Fin 12), p t ∈ (P j).integers :=
    fun t _ ↦ Fin.eq_zero t ▸ Place.X_mem_integers_adicOfIrreducible _
  let f : riemannRochSpace (Divisor.conorm F K_l ((0 : ℤ) • WeilDivisor.ofPoint P_inf)) := 0
  have hTt (t : Fin 1) : virtualProjFun hexK hcc hK (by decide : 1 ≤ 5) ζ p t f ∈
      riemannRochSpace ((2 : ℤ) • WeilDivisor.ofPoint P_inf) :=
    (virtualProjFun_zero hexK hcc hK (by decide : 1 ≤ 5) ζ p t).symm ▸ zero_mem _
  have hEcard : E.card = 6 := by decide
  have hdeg : (genus B K + 6 + 2 : ℤ) < Fintype.card (Fin 12) := by
    rw [TauCeti.genus_ratFunc, Fintype.card_fin]; decide
  let y0 : ↥E → {v : Fin 1 → B // v ≠ 0} := fun _ ↦ ⟨![1], by simp⟩
  let errF : ↥E → {x : F // x ≠ 0} := fun _ ↦ ⟨ν 0, dual_basis_ne_zero hDual 0⟩
  have herr_proj (j : ↥E) : directErrorProjection (by decide : 1 ≤ 5) ζ
      (fun t ↦ (P j.1).evalAtRational (hP j.1) ⟨p t, hpP t j.1⟩) (errF j).1 = (y0 j).1 := by
    ext t; obtain rfl := Fin.eq_zero t
    rw [directErrorProjection_apply, directDownloadEntry_def, Fin.sum_univ_four]
    simp [errF, y0, hDual.trace_mul_eq]
  let h_not_E : B[X] := ∏ j ∈ Finset.univ \ E, (X - C (j.1 : B))
  obtain ⟨hh_ne, hh_deg6, _, hh_ev_not⟩ :=
    ratFunc_vanishingPoly_specs (by decide : 12 ≤ 13) E hEcard
  have hSpur : HasSpuriousBMSSolution hexK hcc hK hP hPne (by decide : 1 ≤ 5) ζ p hpP f 6 2
      (extendErrorByZero E y0) := by
    rw [hasSpuriousBMSSolution_iff]
    refine ⟨⟨algebraMap B[X] K h_not_E, ratFunc_poly_mem_rrGenus h_not_E hh_deg6⟩,
      fun _ ↦ ⟨algebraMap B[X] K h_not_E, Nat.add_assoc _ _ _ ▸ ratFunc_poly_mem_rrGenus h_not_E
        (hh_deg6.trans (by decide))⟩, ratFunc_algebraMap_ne_zero hh_ne, fun t j ↦ ?_,
      ⟨0, by rw [show f = 0 from rfl, virtualProjFun_zero, mul_zero]
             exact ratFunc_algebraMap_ne_zero hh_ne⟩⟩
    rw [evalAtRational_virtualProjFun_zero hexK hcc hK (hP j) _ ζ p t,
      evalAtRational_ratFunc_finPlace (fun _ ↦ rfl) hP hPne h_not_E hh_deg6 j, zero_add]
    by_cases hjE : j ∈ E
    · rw [extendErrorByZero_of_mem y0 hjE]; simp [y0]
    · rw [extendErrorByZero_of_notMem y0 hjE, Pi.zero_apply, zero_mul]; exact hh_ev_not j hjE
  have hy0_bad := (mem_badBMSErrors_iff hexK hcc hK hP hPne (by decide : 1 ≤ 5) ζ p hpP f 6 2
    E y0).mpr hSpur
  let GN := ((genus B K + 6 + 2 : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf
  let GD := ((genus B K + 6 : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf
  have _ := finiteDimensional_riemannRochSpace hK GN
  have _ := finiteDimensional_riemannRochSpace hK GD
  let bN := Module.finBasis B (riemannRochSpace GN)
  let bD := Module.finBasis B (riemannRochSpace GD)
  refine ⟨F, K_l, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hint, hsep, hplace,
    hcc, hrank, ζ, ν, hDual, hexK, hPinj, hP, hPne, hpP, f, hTt, hEcard, hdeg, y0, errF,
    herr_proj, hSpur, hy0_bad,
    by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨y0, hy0_bad, herr_proj⟩,
    ⟨_, _, bN, bD, (hasSpuriousBMSSolution_iff_exists_bms_kernel_failure hexK hcc hK
      (Place.degree_infty B) hPinj hP hPne (by decide : 1 ≤ 5) (by exact_mod_cast hdeg)
      ζ p hpP bN bD f _).mp hSpur⟩, ?_, ?_⟩
  · have hr1 := one_lt_vpBmsRatioLog (q := 13) (m := 5) (by decide) (by decide)
    have hr2 : vpBmsRatioLog 13 5 < 2 := by
      rw [vpBmsRatioLog_def, div_lt_iff₀ (Real.log_pos (by norm_num)),
        show (2 : ℝ) * Real.log ((13 : ℕ) : ℝ) = Real.log ((13 : ℝ) ^ 2) by
          rw [Real.log_pow]; norm_num]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    have hsl : (5 : ℝ) / 7 < vpBmsSlope 13 5 := by
      rw [vpBmsSlope_def]; push_cast
      exact div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
    have hinv : 1 / (5 * vpBmsRatioLog 13 5 + 1) < (1 : ℝ) / 6 :=
      div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
    rw [TauCeti.genus_ratFunc]; push_cast; norm_num; rw [← one_div]; linarith
  · intro a_lit b_lit
    have h2log : Real.log ((13 : ℝ) ^ 5) < 2 * Real.log ((13 : ℝ) ^ 5 - 1) := by
      simpa [Real.log_pow] using
        Real.log_lt_log (by norm_num) (by norm_num : (13 : ℝ) ^ 5 < ((13 : ℝ) ^ 5 - 1) ^ 2)
    have ha_half : (1 : ℝ) / 2 < a_lit := by
      dsimp only [a_lit]; rw [lt_div_iff₀ (Real.log_pos (by norm_num))]
      norm_num at h2log ⊢; linarith
    rw [TauCeti.genus_ratFunc]; push_cast; norm_num; rw [← one_div]; dsimp only [b_lit]
    rw [show 10 * (5 * a_lit / (5 * a_lit + 1)) - 1 / (a_lit * 5 + 1) =
        (50 * a_lit - 1) / (5 * a_lit + 1) by
      field_simp [show 5 * a_lit + 1 ≠ 0 by linarith]; ring, le_div_iff₀ (by linarith)]; linarith

/-- Counterexample to Proposition `\label{P:interleaved}` (`FDONTC.tex` lines 600–606, missing
`- 1` in `(n - g - α - 1)` and `l` vs `m`): on `B = ZMod 11`, `K = RatFunc B`, `l = 3, m = 2`,
`n = 11`, `p = ![RatFunc.X, RatFunc.X - 1]`, `β = 0, α = 0, g = 0, e = 6`, `E = {0..5}`, `f = 0`,
we construct an explicit injective family of size `792,000,000` inside `badBMSErrors`, giving
`B^2`-bad fraction `≥ 11 / 41472` and `F`-error preimage bad fraction
`≥ (11 / 41472) * (132 / 133)^6` (`card_preimage_badBMSErrors_eq`). This beats BOTH the
un-decremented `m = 2` bounds (with `c - 1` and with `c`) AND the `l = 3` BMS bound, while the
repaired threshold `prob_badBMSErrors_le_threshold` (with `n - g - α - 1`) holds cleanly. -/
theorem erratum_interleaved_minus_one_counterexample :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let B : Type := ZMod 11
    let K : Type := RatFunc B
    let hK : IsFunctionField B K := IsFunctionField.ratFunc B
    let P_inf : Place B K := Place.infty B
    let P : Fin 11 → Place B K := fun j ↦ Place.adicOfIrreducible (irreducible_X_sub_C (j.1 : B))
    let p : Fin 2 → K := ![RatFunc.X, RatFunc.X - 1]
    let E : Finset (Fin 11) := Finset.univ.filter (fun j : Fin 11 ↦ j.1 < 6)
    ∃ (F K_l : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (_ : Field K_l)
      (_ : Algebra B F) (_ : Algebra F K_l) (_ : Algebra B K_l) (_ : Algebra K K_l)
      (_ : IsScalarTower B F K_l) (_ : IsScalarTower B K K_l) (_ : Algebra.IsIntegral K K_l)
      (_ : Algebra.IsSeparable B F)
      (_ : ∀ Q : Place B K, Finite {Q' : Place F K_l // Q'.restrict B K = Q})
      (hcc : constantCompositum K F K_l = ⊤) (_ : Module.finrank B F = 3) (ζ ν : Fin 3 → F),
      IsTraceDualPair B ζ ν ∧
      ∃ (hexK : IsIntegrallyClosedIn B K)
        (hPinj : Function.Injective P) (hP : ∀ j, (P j).degree = 1) (hPne : ∀ j, P j ≠ P_inf)
        (hpP : ∀ t j, p t ∈ (P j).integers)
        (hp0 : ∀ j ∈ E, ∀ t₁ t₂ : Fin 2,
          (P j).evalAtRational (hP j) ⟨p t₁, hpP t₁ j⟩ = 0 →
          (P j).evalAtRational (hP j) ⟨p t₂, hpP t₂ j⟩ = 0 → t₁ = t₂)
        (f : riemannRochSpace (Divisor.conorm F K_l ((0 : ℤ) • WeilDivisor.ofPoint P_inf))),
        (∀ t : Fin 2, virtualProjFun hexK hcc hK (by decide : 2 ≤ 3) ζ p t f ∈
          riemannRochSpace ((0 : ℤ) • WeilDivisor.ofPoint P_inf)) ∧
        E.card = 6 ∧
        (genus B K + 6 + 0 : ℤ) < Fintype.card (Fin 11) ∧
        (let badB := badBMSErrors hexK hcc hK hP hPne (by decide : 2 ≤ 3) ζ p hpP f 6 0 E
         let badF := Finset.univ.filter (fun err : ↥E → {x : F // x ≠ 0} ↦
           ∃ y ∈ badB, ∀ j : ↥E, directErrorProjection (by decide : 2 ≤ 3) ζ
             (fun t ↦ (P j.1).evalAtRational (hP j.1) ⟨p t, hpP t j.1⟩) (err j).1 = (y j).1)
         let fracB : ℝ := (badB.card : ℝ) / ((Fintype.card B : ℝ) ^ 2 - 1) ^ 6
         let fracF : ℝ := (badF.card : ℝ) / ((Fintype.card B : ℝ) ^ 3 - 1) ^ 6
         792000000 ≤ badB.card ∧
         (11 / 41472 : ℝ) ≤ fracB ∧
         792000000 * 11 ^ 6 ≤ badF.card ∧
         (11 / 41472 : ℝ) * (132 / 133 : ℝ) ^ 6 ≤ fracF ∧
         (let c₁ : ℝ := 11 - 6 * vpBmsRatioLog 11 2
          0 < c₁ ∧
          (6 : ℝ) = (((11 : ℤ) - genus B K - (0 : ℕ) : ℤ) : ℝ) * vpBmsSlope 11 2 -
            (c₁ - 1) / (2 + vpBmsRatioLog 11 2) ∧
          (11 : ℝ) / ((11 : ℝ) ^ c₁ * ((11 : ℝ) - 1)) < fracF ∧
          (11 : ℝ) / ((11 : ℝ) ^ c₁ * ((11 : ℝ) - 1)) < fracB) ∧
         (let c₂ : ℝ := 10 - 6 * vpBmsRatioLog 11 2
          0 < c₂ ∧
          (6 : ℝ) = (((11 : ℤ) - genus B K - (0 : ℕ) : ℤ) : ℝ) * vpBmsSlope 11 2 -
            c₂ / (2 + vpBmsRatioLog 11 2) ∧
          (11 : ℝ) / ((11 : ℝ) ^ c₂ * ((11 : ℝ) - 1)) < fracF ∧
          (11 : ℝ) / ((11 : ℝ) ^ c₂ * ((11 : ℝ) - 1)) < fracB) ∧
         (let a_lit : ℝ := Real.log ((11 : ℝ) ^ 3 - 1) / Real.log ((11 : ℝ) ^ 3)
          let b_lit : ℝ := 3 * a_lit / (3 * a_lit + 1)
          (6 : ℝ) ≤ (((11 : ℤ) - genus B K - (0 : ℕ) : ℤ) : ℝ) * b_lit -
            (7 : ℝ) / (a_lit * 3 + 1) ∧
          (11 : ℝ) / ((11 : ℝ) ^ (7 : ℝ) * ((11 : ℝ) - 1)) < fracF ∧
          (11 : ℝ) / ((11 : ℝ) ^ (7 : ℝ) * ((11 : ℝ) - 1)) < fracB) ∧
         (let c_rep : ℝ := 9 - 6 * vpBmsRatioLog 11 2
          0 < c_rep ∧
          (6 : ℝ) = (((11 : ℤ) - genus B K - (0 : ℕ) - 1 : ℤ) : ℝ) * vpBmsSlope 11 2 -
            (c_rep - 1) / (2 + vpBmsRatioLog 11 2) ∧
          fracB ≤ (11 : ℝ) / ((11 : ℝ) ^ c_rep * ((11 : ℝ) - 1)) ∧
          fracF ≤ (11 : ℝ) / ((11 : ℝ) ^ c_rep * ((11 : ℝ) - 1)))) := by
  intro _ B K hK P_inf P p E
  classical
  obtain ⟨F, K_l, _, _, _, _, _, _, _, _, hint, hsep, hplace, _, _, hcc, hrank, ζ, ν, hDual⟩ :=
    exists_constantExt_traceDualPair B K hK (by decide : 0 < 3)
  let _ := Fintype.ofFinite F; have hexK := isIntegrallyClosedIn_ratFunc (k := B)
  obtain ⟨hPinj, hP, hPne⟩ := ratFunc_finPlace_specs 11 11 (by decide)
  have hx1_alg : (RatFunc.X - 1 : K) = algebraMap B[X] (RatFunc B) (X - 1) := by
    rw [map_sub, map_one, RatFunc.algebraMap_X]
  have hpP (t : Fin 2) (j : Fin 11) : p t ∈ (P j).integers := by
    rcases (by fin_cases t <;> simp : t = 0 ∨ t = 1) with rfl | rfl
    · exact Place.X_mem_integers_adicOfIrreducible _
    · change RatFunc.X - 1 ∈ (P j).integers; exact hx1_alg ▸ ratFunc_poly_mem_integers_adic _ _
  have hp0 : ∀ j ∈ E, ∀ t₁ t₂ : Fin 2, (P j).evalAtRational (hP j) ⟨p t₁, hpP t₁ j⟩ = 0 →
      (P j).evalAtRational (hP j) ⟨p t₂, hpP t₂ j⟩ = 0 → t₁ = t₂ := fun j _ t₁ t₂ h1 h2 ↦ by
    have h0j : (P j).evalAtRational (hP j) ⟨p 0, hpP 0 j⟩ = (j.1 : B) :=
      Place.evalAtRational_X_adicOfIrreducible_X_sub_C _
    have h1j : (P j).evalAtRational (hP j) ⟨p 1, hpP 1 j⟩ = (j.1 : B) - 1 :=
      (evalAtRational_ratFunc_poly_eq (j.1 : B) (X - 1) rfl (hP j) hx1_alg _).trans (by simp)
    rcases (by fin_cases t₁ <;> simp : t₁ = 0 ∨ t₁ = 1) with rfl | rfl <;>
      rcases (by fin_cases t₂ <;> simp : t₂ = 0 ∨ t₂ = 1) with rfl | rfl <;> first
      | rfl | (rw [h0j] at h1; rw [h1j, h1] at h2; exact absurd h2 (by decide))
      | (rw [h0j] at h2; rw [h1j, h2] at h1; exact absurd h1 (by decide))
  let f : riemannRochSpace (Divisor.conorm F K_l ((0 : ℤ) • WeilDivisor.ofPoint P_inf)) := 0
  have hTt (t : Fin 2) : virtualProjFun hexK hcc hK (by decide : 2 ≤ 3) ζ p t f ∈
      riemannRochSpace ((0 : ℤ) • WeilDivisor.ofPoint P_inf) :=
    (virtualProjFun_zero hexK hcc hK (by decide : 2 ≤ 3) ζ p t).symm ▸ zero_mem _
  have hEcard : E.card = 6 := by decide
  have hdeg : (genus B K + 6 + 0 : ℤ) < Fintype.card (Fin 11) := by
    rw [TauCeti.genus_ratFunc, Fintype.card_fin]; decide
  refine ⟨F, K_l, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hint, hsep, hplace,
    hcc, hrank, ζ, ν, hDual, hexK, hPinj, hP, hPne, hpP, hp0, f, hTt, hEcard, hdeg, ?_⟩
  intro badB badF fracB fracF
  let Dom := Σ j₁ : ↥E, Σ k : Fin 12, ({j : ↥E // j ≠ j₁} → {x : B // x ≠ 0}) ×
    {v : Fin 2 → B // ∀ a : B, v ≠ a • interleavedDir11 k}
  let toErr : Dom → ↥E → {v : Fin 2 → B // v ≠ 0} := fun ⟨j₁, k, c, v₁⟩ j ↦
    if hj : j = j₁ then ⟨v₁.1, fun h0 ↦ v₁.2 0 (by simpa using h0)⟩
    else ⟨(c ⟨j, hj⟩).1 • interleavedDir11 k,
      smul_ne_zero (c ⟨j, hj⟩).2 (interleavedDir11_ne_zero k)⟩
  have htoErr_inj : Function.Injective toErr := fun ⟨j₁, k, c, v₁⟩ ⟨j₁', k', c', v₁'⟩ heq ↦ by
    have hk_eq : k = k' := by
      obtain ⟨j₀, hj₀⟩ : (Finset.univ \ ({j₁, j₁'} : Finset ↥E)).Nonempty := by
        by_contra h0; rw [Finset.not_nonempty_iff_eq_empty,
          Finset.sdiff_eq_empty_iff_subset] at h0
        have := Finset.card_le_card h0; have := Finset.card_le_two (a := j₁) (b := j₁')
        rw [Finset.card_univ, Fintype.card_coe, hEcard] at *; omega
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hj₀
      have h0 := congrArg Subtype.val (congrFun heq j₀)
      dsimp only [toErr] at h0; rw [dite_eq_right hj₀.1, dite_eq_right hj₀.2] at h0
      exact interleavedDir11_eq_of_smul_eq (c ⟨j₀, hj₀.1⟩).2 (c' ⟨j₀, hj₀.2⟩).2 h0
    subst hk_eq; obtain rfl : j₁ = j₁' := by_contra fun hne ↦ by
      have h1 := congrArg Subtype.val (congrFun heq j₁)
      dsimp only [toErr] at h1; rw [dite_eq_left rfl, dite_eq_right hne] at h1; exact v₁.2 _ h1
    obtain ⟨t, ht⟩ := Function.ne_iff.mp (interleavedDir11_ne_zero k)
    obtain rfl : v₁ = v₁' := Subtype.ext (by
      simpa [toErr] using congrArg Subtype.val (congrFun heq j₁))
    have hc : c = c' := funext fun ⟨j, hj⟩ ↦ Subtype.ext <| by
      have hj' := congrArg Subtype.val (congrFun heq j)
      dsimp only [toErr] at hj'; rw [dite_eq_right hj, dite_eq_right hj] at hj'
      exact mul_right_cancel₀ ht (congrFun hj' t)
    subst hc; rfl
  have htoErr_mem (d : Dom) : toErr d ∈ badB := by
    rcases d with ⟨j₁, k, c, v₁⟩; rw [mem_badBMSErrors_iff, hasSpuriousBMSSolution_iff]
    let h_poly : B[X] := ∏ j ∈ Finset.univ \ E, (X - C (j.1 : B))
    obtain ⟨hh_ne, hh_deg, hh_ev_mem, hh_ev_not⟩ :=
      ratFunc_vanishingPoly_specs (by decide : 11 ≤ 11) E hEcard
    let S_er : Finset ↥E := Finset.univ.erase j₁
    have hS_card : S_er.card = 5 := by simp [S_er, hEcard]
    let node : ↥E → B := fun j ↦ (j.1.1 : B)
    have hnode_inj : Set.InjOn node S_er :=
      fun a _ b _ hab ↦ Subtype.ext (fin_natCast_zmod_inj (by decide : 11 ≤ 11) hab)
    let val : ↥E → B := fun j ↦ if hj : j = j₁ then 0 else h_poly.eval (node j) / (c ⟨j, hj⟩).1
    let g_poly : B[X] := Lagrange.interpolate S_er node val
    have hg_ne : g_poly ≠ 0 := fun hg0 ↦ by
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by rw [hS_card]; decide : 0 < S_er.card)
      have hj₀_ne : j₀ ≠ j₁ := (Finset.mem_erase.mp hj₀).1
      have hev := Lagrange.eval_interpolate_at_node (r := val) hnode_inj hj₀
      dsimp only [val] at hev; rw [dite_eq_right hj₀_ne] at hev
      have h0 : g_poly.eval (node j₀) = 0 := by rw [hg0, eval_zero]
      exact div_ne_zero (hh_ev_mem j₀.1 j₀.2) (c ⟨j₀, hj₀_ne⟩).2 (hev.symm.trans h0)
    let Λ_poly : B[X] := (X - C (node j₁)) * g_poly
    have hΛ_deg : Λ_poly.natDegree ≤ 6 := by
      have hg_deg : g_poly.natDegree ≤ 4 := natDegree_le_of_degree_le
        ((Lagrange.degree_interpolate_le val hnode_inj).trans (by rw [hS_card]))
      exact natDegree_mul_le.trans (by rw [natDegree_X_sub_C]; omega)
    let N_poly : Fin 2 → B[X] := fun t ↦ C (interleavedDir11 k t) * ((X - C (node j₁)) * h_poly)
    have hN_deg (t) : (N_poly t).natDegree ≤ 6 := (natDegree_C_mul_le _ _).trans
      (natDegree_mul_le.trans (by rw [natDegree_X_sub_C]; exact Nat.add_le_add_left hh_deg 1))
    refine ⟨⟨algebraMap B[X] K Λ_poly, ratFunc_poly_mem_rrGenus Λ_poly hΛ_deg⟩,
      fun t ↦ ⟨algebraMap B[X] K (N_poly t), ratFunc_poly_mem_rrGenus (N_poly t) (hN_deg t)⟩,
      ratFunc_algebraMap_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) hg_ne), fun t j ↦ ?_,
      let ⟨t₀, ht₀⟩ := Function.ne_iff.mp (interleavedDir11_ne_zero k)
      ⟨t₀, by rw [show f = 0 from rfl, virtualProjFun_zero, mul_zero]; exact
        ratFunc_algebraMap_ne_zero (mul_ne_zero (C_ne_zero.mpr ht₀)
          (mul_ne_zero (X_sub_C_ne_zero _) hh_ne))⟩⟩
    rw [evalAtRational_virtualProjFun_zero hexK hcc hK (hP j) _ ζ p t,
      evalAtRational_ratFunc_finPlace (fun _ ↦ rfl) hP hPne (N_poly t) (hN_deg t) j,
      evalAtRational_ratFunc_finPlace (fun _ ↦ rfl) hP hPne Λ_poly hΛ_deg j, zero_add]
    by_cases hjE : j ∈ E
    · by_cases hjj₁ : (⟨j, hjE⟩ : ↥E) = j₁
      · subst hjj₁; simp [N_poly, Λ_poly, node]
      · rw [extendErrorByZero_of_mem _ hjE]; dsimp only [toErr]; rw [dite_eq_right hjj₁]
        have hg_ev := Lagrange.eval_interpolate_at_node (r := val) hnode_inj
          (Finset.mem_erase.mpr ⟨hjj₁, Finset.mem_univ _⟩)
        dsimp only [val, node] at hg_ev; rw [dite_eq_right hjj₁] at hg_ev
        simp only [N_poly, Λ_poly, eval_mul, eval_C, eval_sub, eval_X, Pi.smul_apply,
          smul_eq_mul, node]; rw [hg_ev]; field_simp [(c ⟨⟨j, hjE⟩, hjj₁⟩).2]
    · rw [extendErrorByZero_of_notMem _ hjE, Pi.zero_apply, zero_mul]
      simp only [N_poly, eval_mul, eval_C, eval_sub, eval_X, mul_eq_zero]
      exact Or.inr (Or.inr (hh_ev_not j hjE))
  have hcard_noncol (k : Fin 12) :
      Fintype.card {v : Fin 2 → B // ∀ a : B, v ≠ a • interleavedDir11 k} = 110 := by
    have e1 : {v : Fin 2 → B // ∀ a : B, v ≠ a • interleavedDir11 k} ≃
        {v : Fin 2 → B // v ∉ Set.range (fun a : B ↦ a • interleavedDir11 k)} :=
      Equiv.subtypeEquivRight fun v ↦ by simp [Set.mem_range, eq_comm]
    have e2 : B ≃ {v : Fin 2 → B // v ∈ Set.range (fun a : B ↦ a • interleavedDir11 k)} :=
      Equiv.ofBijective (fun a ↦ ⟨a • interleavedDir11 k, a, rfl⟩)
        ⟨fun _ _ h ↦ let ⟨t, ht⟩ := Function.ne_iff.mp (interleavedDir11_ne_zero k)
          mul_right_cancel₀ ht (congrFun (congrArg Subtype.val h) t),
          fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩
    rw [Fintype.card_congr e1, Fintype.card_subtype_compl, ← Fintype.card_congr e2,
      Fintype.card_fun, Fintype.card_fin, ZMod.card]; decide
  have hcard_dom : Fintype.card Dom = 792000000 := by
    have h1 (j₁ : ↥E) : Fintype.card {j : ↥E // j ≠ j₁} = 5 := by
      rw [card_subtype_ne_eq, Fintype.card_coe, hEcard]
    have h2 : Fintype.card {x : B // x ≠ 0} = 10 := by rw [card_subtype_ne_eq, ZMod.card]
    simp [Dom, Fintype.card_sigma, Fintype.card_prod, h1, h2, hcard_noncol, hEcard]
  have hbadB_ge : 792000000 ≤ badB.card := by
    simpa [hcard_dom, Fintype.card_coe] using Fintype.card_le_of_injective
      (fun d : Dom ↦ (⟨toErr d, htoErr_mem d⟩ : ↥badB))
      fun _ _ h ↦ htoErr_inj (congrArg Subtype.val h)
  have hbadF_ge : 792000000 * 11 ^ 6 ≤ badF.card := by
    have hc := card_preimage_badBMSErrors_eq hexK hcc hK hP hPne (α := 0) (by decide : 2 < 3)
      hDual p hpP E hEcard hp0 f
    dsimp only [badF]; rw [hc, ZMod.card]; exact Nat.mul_le_mul_right _ hbadB_ge
  have hB_ge : (11 / 41472 : ℝ) ≤ fracB := by
    have : (792000000 : ℝ) ≤ badB.card := by exact_mod_cast hbadB_ge
    dsimp only [fracB]; rw [ZMod.card]; norm_num; linarith
  have hF_ge : (11 / 41472 : ℝ) * (132 / 133) ^ 6 ≤ fracF := by
    have : (792000000 * 11 ^ 6 : ℝ) ≤ badF.card := by exact_mod_cast hbadF_ge
    dsimp only [fracF]; rw [ZMod.card]; norm_num; linarith
  have ha_lt : vpBmsRatioLog 11 2 < 3 / 2 := by
    have h2 := Real.log_lt_log (by norm_num)
      (by norm_num : (((11 : ℝ) ^ 3 - 1) / ((11 : ℝ) ^ 2 - 1)) ^ 2 < (11 : ℝ) ^ 3)
    rw [Real.log_pow, Real.log_pow] at h2; push_cast at h2
    rw [vpBmsRatioLog_def, div_lt_div_iff₀ (Real.log_pos (by norm_num)) (by norm_num)]; linarith
  have ha_pos :=
    zero_lt_one.trans (one_lt_vpBmsRatioLog (q := 11) (m := 2) (by decide) (by decide))
  have h6_rpow : (11 : ℝ) ^ (6 * vpBmsRatioLog 11 2) = (133 / 12) ^ 6 := by
    have hrp : ((11 : ℕ) : ℝ) ^ vpBmsRatioLog 11 2 = 133 / 12 :=
      (rpow_vpBmsRatioLog (by decide : 2 ≤ 11) (by decide : 1 ≤ 2)).trans (by norm_num)
    rw [mul_comm, Real.rpow_mul (by norm_num), show (6 : ℝ) = ((6 : ℕ) : ℝ) by rfl,
      Real.rpow_natCast]; exact congrArg (· ^ 6) hrp
  have hval (k : ℕ) (m : ℝ) (hm : m = (k : ℝ) + 1) : (11 : ℝ) /
      ((11 : ℝ) ^ (m - 6 * vpBmsRatioLog 11 2) * ((11 : ℝ) - 1)) =
      133 ^ 6 / (10 * 12 ^ 6 * 11 ^ k) := by
    rw [hm, Real.rpow_sub (by norm_num), Real.rpow_add (by norm_num), Real.rpow_natCast,
      Real.rpow_one, h6_rpow]; have hk : (11 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp; ring
  have h11_eq : (6 : ℝ) = (((11 : ℤ) - genus B K - (0 : ℕ) : ℤ) : ℝ) * vpBmsSlope 11 2 -
      (10 - 6 * vpBmsRatioLog 11 2) / (2 + vpBmsRatioLog 11 2) := by
    rw [TauCeti.genus_ratFunc]; norm_num; rw [vpBmsSlope_def]
    field_simp [show (2 : ℝ) + vpBmsRatioLog 11 2 ≠ 0 by linarith]; ring
  have hc_rep_eq : (6 : ℝ) = (((11 : ℤ) - genus B K - (0 : ℕ) - 1 : ℤ) : ℝ) * vpBmsSlope 11 2 -
      ((9 - 6 * vpBmsRatioLog 11 2) - 1) / (2 + vpBmsRatioLog 11 2) := by
    rw [TauCeti.genus_ratFunc]; norm_num; rw [vpBmsSlope_def]
    field_simp [show (2 : ℝ) + vpBmsRatioLog 11 2 ≠ 0 by linarith]; ring
  refine ⟨hbadB_ge, hB_ge, hbadF_ge, hF_ge, ⟨by linarith, by
      rw [show (11 - 6 * vpBmsRatioLog 11 2 - 1 : ℝ) = 10 - 6 * vpBmsRatioLog 11 2 by ring]
      exact h11_eq, by rw [hval 10 11 (by norm_num)]; exact lt_of_lt_of_le (by norm_num) hF_ge,
      by rw [hval 10 11 (by norm_num)]; exact lt_of_lt_of_le (by norm_num) hB_ge⟩,
    ⟨by linarith, h11_eq,
      by rw [hval 9 10 (by norm_num)]; exact lt_of_lt_of_le (by norm_num) hF_ge,
      by rw [hval 9 10 (by norm_num)]; exact lt_of_lt_of_le (by norm_num) hB_ge⟩, ?_,
    ⟨by linarith, hc_rep_eq, by
        have hb := prob_badBMSErrors_le_threshold hexK hcc hK (Place.degree_infty B) hPinj hP hPne
          (by decide : 0 < 2) (by decide : 2 ≤ 3) ζ p hpP f hTt (by exact_mod_cast hdeg) E hEcard
          (9 - 6 * vpBmsRatioLog 11 2) (by rw [Fintype.card_fin, ZMod.card]; exact hc_rep_eq.le)
        dsimp only [fracB, badB]; rw [ZMod.card] at hb ⊢; exact hb, by
        have hf := prob_preimage_badBMSErrors_le_threshold hexK hcc hK (Place.degree_infty B)
          hPinj hP hPne (by decide : 0 < 2) (by decide : 2 < 3) hDual p hpP E hEcard hp0 f hTt
          (by exact_mod_cast hdeg) (9 - 6 * vpBmsRatioLog 11 2)
          (by rw [Fintype.card_fin, ZMod.card]; exact hc_rep_eq.le)
        dsimp only [fracF, badF, badB]; rw [ZMod.card] at hf ⊢; exact hf⟩⟩
  intro a_lit b_lit
  have h910 : (9 : ℝ) / 10 < a_lit := by
    have hcmp := Real.log_lt_log (by norm_num)
      (by norm_num : ((11 : ℝ) ^ 3) ^ 9 < ((11 : ℝ) ^ 3 - 1) ^ 10)
    rw [Real.log_pow ((11 : ℝ) ^ 3) 9, Real.log_pow ((11 : ℝ) ^ 3 - 1) 10] at hcmp
    dsimp only [a_lit]; rw [lt_div_iff₀ (Real.log_pos (by norm_num))]
    norm_num at hcmp ⊢; linarith
  refine ⟨?_,
    by rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by rfl, Real.rpow_natCast]
       exact lt_of_lt_of_le (by norm_num) hF_ge,
    by rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by rfl, Real.rpow_natCast]
       exact lt_of_lt_of_le (by norm_num) hB_ge⟩
  rw [TauCeti.genus_ratFunc]; norm_num; dsimp only [b_lit]
  rw [show 11 * (3 * a_lit / (3 * a_lit + 1)) - 7 / (a_lit * 3 + 1) = (33 * a_lit - 7) /
      (3 * a_lit + 1) by field_simp [show 3 * a_lit + 1 ≠ 0 by linarith]; ring,
    le_div_iff₀ (by linarith)]; linarith

end Erratum5Interleaved

end Papers.arxiv_2404_07201
