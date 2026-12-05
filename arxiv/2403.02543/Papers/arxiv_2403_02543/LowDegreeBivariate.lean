module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Algebra.Polynomial.BivariateSwap
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2403_02543.LineError

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bivariate Polishchuk–Spielman Theorem and Bivariate Friedl–Sudan Low-Degree Test

This module proves the subset bivariate (`n = 2`) Polishchuk–Spielman interpolation theorem via
Sylvester resultant divisibility (`bivariate_polishchuk_spielman_subset`, with sharp degree
condition `2 * e + 2 * d < min |S_X| |S_Y|`) and derives the bivariate Friedl–Sudan low-degree
test (`bivariate_ldt`) up to line-point error `2 / 21`.

## Main results

* `Papers.arxiv_2403_02543.bivariate_polishchuk_spielman_subset`: subset bivariate interpolation
  returning explicit bad-row and bad-column sets of cardinality `≤ e`.
* `Papers.arxiv_2403_02543.bivariate_polishchuk_spielman`: full-grid bivariate interpolation.
* `Papers.arxiv_2403_02543.bivariate_ldt`: bivariate Friedl–Sudan test for `δ ≤ 2 / 21` and
  `30000 * d < |F|`.
-/

public section

namespace Papers.arxiv_2403_02543

open Finset Polynomial
open scoped Polynomial.Bivariate BigOperators

section PolishchukSpielman

variable {F : Type*} [Field F]

private lemma eval_map_evalRingHom (P : F[X][Y]) (x y : F) :
    (P.map (Polynomial.evalRingHom x)).eval y = P.evalEval x y := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, Polynomial.eval_add, Polynomial.evalEval_add, hp, hq]
  | monomial n p =>
    rw [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.coe_evalRingHom]
    simp [Polynomial.evalEval, Polynomial.eval_monomial]

private lemma swap_swap (p : F[X][Y]) :
    Polynomial.Bivariate.swap (Polynomial.Bivariate.swap p) = p := by
  ext a b
  simp [Polynomial.Bivariate.coeff_coeff_swap]

private lemma evalEval_swap (P : F[X][Y]) (x y : F) :
    (Polynomial.Bivariate.swap P).evalEval y x = P.evalEval x y := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.evalEval_add, Polynomial.evalEval_add, hp, hq]
  | monomial n p =>
    rw [Polynomial.Bivariate.swap_monomial]
    induction p using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [Polynomial.map_add, add_mul, Polynomial.evalEval_add, ha, hb, map_add,
        Polynomial.evalEval_add]
    | monomial m c =>
      simp only [Polynomial.map_monomial, Polynomial.evalEval, Polynomial.eval_mul,
        Polynomial.eval_monomial, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

private lemma natDegree_det_le_sum {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ F[X]) (d : κ → ℕ) (hM : ∀ i j, (M i j).natDegree ≤ d j) :
    M.det.natDegree ≤ ∑ j, d j := by
  rw [Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
  rw [Function.comp_apply, Units.smul_def, zsmul_eq_mul]
  refine Polynomial.natDegree_mul_le.trans ?_
  have hunit : ((Equiv.Perm.sign σ : ℤ) : F[X]).natDegree = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hunit, zero_add]
  exact (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => hM (σ i) i)

private lemma isCoprime_map_fractionRing_of_isRelPrime {f g : F[X][Y]} (hfg : IsRelPrime f g) :
    IsCoprime (f.map (algebraMap F[X] (FractionRing F[X])))
      (g.map (algebraMap F[X] (FractionRing F[X]))) := by
  classical
  let K := FractionRing F[X]
  let i : F[X] →+* K := algebraMap F[X] K
  set d : K[X] := EuclideanDomain.gcd (f.map i) (g.map i)
  have hd_left : d ∣ f.map i := EuclideanDomain.gcd_dvd_left _ _
  have hd_right : d ∣ g.map i := EuclideanDomain.gcd_dvd_right _ _
  have hd_unit : IsUnit d := by
    by_cases hd0 : d = 0
    · have h0 : ∀ {p : F[X][Y]}, d ∣ p.map i → p = 0 := fun hp =>
        Polynomial.map_injective i (IsFractionRing.injective F[X] K) <| by
          simpa only [Polynomial.map_zero] using zero_dvd_iff.1 (hd0 ▸ hp)
      exact absurd (hfg (by rw [h0 hd_left]) (by rw [h0 hd_right])) not_isUnit_zero
    · let d₁ : F[X][Y] := IsLocalization.integerNormalization (nonZeroDivisors F[X]) d
      obtain ⟨c, hc0, hc⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors F[X]) d
      have hc_ne : i c ≠ 0 :=
        ((injective_iff_map_eq_zero i).1 (IsFractionRing.injective F[X] K) c).mt
          (nonZeroDivisors.ne_zero hc0)
      have hd_dvd : d₁.primPart.map i ∣ d := ⟨C ((i c)⁻¹ * i d₁.content), by
        have hmap : C (i c) * d = C (i d₁.content) * d₁.primPart.map i := by
          have h1 : d₁.map i = C (i c) * d := by
            simpa only [Algebra.smul_def, algebraMap_apply] using hc
          rw [← h1]; conv_lhs => rw [d₁.eq_C_content_mul_primPart]
          rw [Polynomial.map_mul, Polynomial.map_C]
        calc d = C (i c)⁻¹ * (C (i c) * d) := by
              rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc_ne, C_1, one_mul]
          _ = d₁.primPart.map i * C ((i c)⁻¹ * i d₁.content) := by
              rw [hmap, C_mul]; ring⟩
      exact isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart hd0
        (hfg (d₁.isPrimitive_primPart.dvd_of_fraction_map_dvd_fraction_map (hd_dvd.trans hd_left))
          (d₁.isPrimitive_primPart.dvd_of_fraction_map_dvd_fraction_map (hd_dvd.trans hd_right)))
  obtain ⟨u, hu⟩ := hd_unit
  refine ⟨↑u⁻¹ * EuclideanDomain.gcdA (f.map i) (g.map i),
    ↑u⁻¹ * EuclideanDomain.gcdB (f.map i) (g.map i), ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab (f.map i) (g.map i)
  calc _ = (↑u⁻¹ : K[X]) * (f.map i * EuclideanDomain.gcdA (f.map i) (g.map i) +
            g.map i * EuclideanDomain.gcdB (f.map i) (g.map i)) := by ring
    _ = ↑u⁻¹ * (u : K[X]) := by rw [← hbez, hu]
    _ = 1 := Units.inv_mul u

private lemma resultant_ne_zero_of_isRelPrime {f g : F[X][Y]} {M : ℕ}
    (hfg : IsRelPrime f g) (hg0 : g ≠ 0) (hfM : f.natDegree ≤ M) :
    Polynomial.resultant f g M g.natDegree ≠ 0 := by
  let i : F[X] →+* FractionRing F[X] := algebraMap F[X] _
  have hinj : Function.Injective i := IsFractionRing.injective F[X] _
  have hbase : Polynomial.resultant f g f.natDegree g.natDegree ≠ 0 := fun h0 => by
    have h1 := congrArg i h0
    rw [map_zero, ← Polynomial.resultant_map_map,
      ← Polynomial.natDegree_map_eq_of_injective hinj f,
      ← Polynomial.natDegree_map_eq_of_injective hinj g] at h1
    exact Polynomial.resultant_ne_zero _ _ (isCoprime_map_fractionRing_of_isRelPrime hfg) h1
  rw [← Nat.add_sub_of_le hfM, Polynomial.resultant_add_left_deg _ _ _ _ _ le_rfl]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.2 hg0))) hbase

private lemma C_X_sub_C_dvd_of_map_evalRingHom_eq_zero {H : F[X][Y]} {w : F}
    (hH : H.map (Polynomial.evalRingHom w) = 0) : C (X - C w) ∣ H := by
  rw [Polynomial.C_dvd_iff_dvd_coeff]
  intro t
  rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
  simpa only [Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coe_evalRingHom] using
    congrArg (fun p : F[X] => p.coeff t) hH

private lemma X_sub_C_pow_dvd_resultant_of_map_eq_mul {f g : F[X][Y]} {M : ℕ} {w : F} {p : F[X]}
    (hpM : p.natDegree + g.natDegree ≤ M)
    (hmap : f.map (Polynomial.evalRingHom w) = g.map (Polynomial.evalRingHom w) * p) :
    (X - C w) ^ g.natDegree ∣ Polynomial.resultant f g M g.natDegree := by
  let pC : F[X][Y] := p.map C
  have hneg_deg : (-pC).natDegree + g.natDegree ≤ M := by
    rw [Polynomial.natDegree_neg]
    exact (Nat.add_le_add_right Polynomial.natDegree_map_le _).trans hpM
  let H : F[X][Y] := f + g * (-pC)
  have hH_map : H.map (Polynomial.evalRingHom w) = 0 := by
    have hcomp : (Polynomial.evalRingHom w).comp C = RingHom.id F := by
      ext x; simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        RingHom.id_apply]
    have hpC_map : pC.map (Polynomial.evalRingHom w) = p := by
      rw [Polynomial.map_map, hcomp, Polynomial.map_id]
    simp only [H, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_neg, hpC_map, hmap,
      mul_neg, add_neg_cancel]
  obtain ⟨H', hH'⟩ := C_X_sub_C_dvd_of_map_evalRingHom_eq_zero hH_map
  refine ⟨Polynomial.resultant H' g M g.natDegree, ?_⟩
  calc Polynomial.resultant f g M g.natDegree
      = Polynomial.resultant H g M g.natDegree :=
        (Polynomial.resultant_add_mul_left f g (-pC) M g.natDegree hneg_deg le_rfl).symm
    _ = Polynomial.resultant (C (X - C w) * H') g M g.natDegree := by rw [hH']
    _ = (X - C w) ^ g.natDegree * Polynomial.resultant H' g M g.natDegree :=
        Polynomial.resultant_C_mul_left H' g M g.natDegree (X - C w)

private lemma natDegree_resultant_le {f g : F[X][Y]} {M n a_T b_T : ℕ}
    (hf : ∀ t, (f.coeff t).natDegree ≤ a_T) (hg : ∀ t, (g.coeff t).natDegree ≤ b_T) :
    (Polynomial.resultant f g M n).natDegree ≤ M * b_T + n * a_T := by
  classical
  let d : Fin (M + n) → ℕ := Fin.addCases (fun _ => b_T) (fun _ => a_T)
  refine (natDegree_det_le_sum (f.sylvester g M n) d fun i j => ?_).trans_eq ?_
  · induction j using Fin.addCases with
    | left j =>
      simp only [d, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs <;> [exact hg _; exact Nat.zero_le _]
    | right j =>
      simp only [d, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs <;> [exact hf _; exact Nat.zero_le _]
  · simp [d, Fin.sum_univ_add]

private lemma card_mul_natDegree_le_of_isRelPrime_resultant {f g : F[X][Y]} {M a_T b_T : ℕ}
    {W : Finset F} (hfg : IsRelPrime f g) (hg0 : g ≠ 0) (hfM : f.natDegree ≤ M)
    (hfT : ∀ t, (f.coeff t).natDegree ≤ a_T) (hgT : ∀ t, (g.coeff t).natDegree ≤ b_T)
    (hW : ∀ w ∈ W, ∃ p : F[X], p.natDegree + g.natDegree ≤ M ∧
      f.map (Polynomial.evalRingHom w) = g.map (Polynomial.evalRingHom w) * p) :
    g.natDegree * W.card ≤ g.natDegree * a_T + M * b_T := by
  classical
  let R : F[X] := Polynomial.resultant f g M g.natDegree
  have hprod_dvd : (∏ w ∈ W, (X - C w) ^ g.natDegree) ∣ R :=
    Finset.prod_dvd_of_coprime
      (fun _ _ _ _ hne => (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.2 hne).isUnit).pow)
      fun w hw => let ⟨_, hpM, hmap⟩ := hW w hw; X_sub_C_pow_dvd_resultant_of_map_eq_mul hpM hmap
  have hprod_deg : (∏ w ∈ W, (X - C w) ^ g.natDegree).natDegree = g.natDegree * W.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun w _ => (Polynomial.monic_X_sub_C w).pow _]
    simp only [(Polynomial.monic_X_sub_C _).natDegree_pow, Polynomial.natDegree_X_sub_C, one_mul,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hle1 : g.natDegree * W.card ≤ R.natDegree :=
    hprod_deg ▸
      Polynomial.natDegree_le_of_dvd hprod_dvd (resultant_ne_zero_of_isRelPrime hfg hg0 hfM)
  have hle2 : R.natDegree ≤ M * b_T + g.natDegree * a_T := natDegree_resultant_le hfT hgT
  omega

private lemma natDegree_coeff_le_swap_natDegree (P : F[X][Y]) (t : ℕ) :
    (P.coeff t).natDegree ≤ (Polynomial.Bivariate.swap P).natDegree := by
  by_cases h0 : P.coeff t = 0
  · simp [h0]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    intro hzero
    have hc := congrArg (fun q : F[X] => q.coeff t) hzero
    rw [Polynomial.Bivariate.coeff_coeff_swap, Polynomial.coeff_zero] at hc
    exact Polynomial.leadingCoeff_ne_zero.mpr h0 hc

private lemma swap_natDegree_le_of_forall_coeff {P : F[X][Y]} {k : ℕ}
    (h : ∀ t, (P.coeff t).natDegree ≤ k) :
    (Polynomial.Bivariate.swap P).natDegree ≤ k := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
  ext t
  rw [Polynomial.Bivariate.coeff_coeff_swap, Polynomial.coeff_zero]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt ((h t).trans_lt hm)

private lemma natDegree_swap_mul {p q : F[X][Y]} (hp : p ≠ 0) (hq : q ≠ 0) :
    (Polynomial.Bivariate.swap (p * q)).natDegree =
      (Polynomial.Bivariate.swap p).natDegree + (Polynomial.Bivariate.swap q).natDegree := by
  rw [map_mul, Polynomial.natDegree_mul
    ((map_ne_zero_iff Polynomial.Bivariate.swap Polynomial.Bivariate.swap.injective).2 hp)
    ((map_ne_zero_iff Polynomial.Bivariate.swap Polynomial.Bivariate.swap.injective).2 hq)]

/-- Convert a bivariate polynomial `P : F[X][Y]` of bidegree `(d, d)` into
`MvPolynomial (Fin 2) F`. -/
noncomputable def bivariateToMv (d : ℕ) (P : F[X][Y]) : MvPolynomial (Fin 2) F :=
  ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
    MvPolynomial.C ((P.coeff j).coeff i) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j

theorem eval_bivariateToMv {d : ℕ} {P : F[X][Y]}
    (hY : P.natDegree ≤ d) (hX : ∀ j, (P.coeff j).natDegree ≤ d) (z : Fin 2 → F) :
    MvPolynomial.eval z (bivariateToMv d P) = P.evalEval (z 0) (z 1) := by
  unfold bivariateToMv
  simp only [map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [Finset.sum_comm, ← eval_map_evalRingHom]
  have hmap_deg : (P.map (Polynomial.evalRingHom (z 0))).natDegree ≤ d :=
    Polynomial.natDegree_map_le.trans hY
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hmap_deg)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hX j)), Finset.sum_mul]

theorem totalDegree_bivariateToMv_le {d : ℕ} (P : F[X][Y]) :
    (bivariateToMv d P).totalDegree ≤ 2 * d := by
  unfold bivariateToMv
  refine MvPolynomial.totalDegree_finsetSum_le fun i hi =>
    MvPolynomial.totalDegree_finsetSum_le fun j hj => ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hX0 : (MvPolynomial.X (0 : Fin 2) ^ i : MvPolynomial (Fin 2) F).totalDegree ≤ i :=
    (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
  have hX1 : (MvPolynomial.X (1 : Fin 2) ^ j : MvPolynomial (Fin 2) F).totalDegree ≤ j :=
    (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
  have h0 :
      (MvPolynomial.C ((P.coeff j).coeff i) * MvPolynomial.X (0 : Fin 2) ^ i).totalDegree ≤ i := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact hX0
  have h1 : (MvPolynomial.C ((P.coeff j).coeff i) * MvPolynomial.X (0 : Fin 2) ^ i *
      MvPolynomial.X (1 : Fin 2) ^ j).totalDegree ≤ i + j :=
    (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add h0 hX1)
  omega

/-- Evaluating `MvPolynomial.aeval L Q` at `z` equals evaluating `Q` at `i ↦ eval z (L i)`. -/
theorem eval_aeval_mv {m : ℕ} (L : Fin m → MvPolynomial (Fin m) F)
    (Q : MvPolynomial (Fin m) F) (z : Fin m → F) :
    MvPolynomial.eval z (MvPolynomial.aeval L Q) =
      MvPolynomial.eval (fun i => MvPolynomial.eval z (L i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Linear substitution preserves `totalDegree ≤ d`. -/
theorem totalDegree_aeval_linear_le {m : ℕ} (L : Fin m → MvPolynomial (Fin m) F)
    (hL : ∀ i, (L i).totalDegree ≤ 1) (Q : MvPolynomial (Fin m) F) :
    (MvPolynomial.aeval L Q).totalDegree ≤ Q.totalDegree := by
  conv_lhs => rw [MvPolynomial.as_sum Q]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs => ?_
  rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul,
    mul_one]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ s.support, (L i ^ s i).totalDegree
      ≤ ∑ i ∈ s.support, s i * 1 := Finset.sum_le_sum fun i _ =>
        (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hL i))
    _ = s.sum (fun _ e => e) := by simp [Finsupp.sum]
    _ ≤ Q.totalDegree := by
        rw [MvPolynomial.totalDegree]
        exact Finset.le_sup (f := fun s' : Fin m →₀ ℕ => s'.sum fun _ e => e) hs

/-- **Subset Polishchuk–Spielman Bivariate Interpolation Theorem**: given row polynomials `R y`
(`y ∈ S_Y`) and column polynomials `C_poly x` (`x ∈ S_X`) of degree `≤ d` over a field `F`
agreeing on `(S_X ×ˢ S_Y) \ B` with `|B| < (e + 1)^2` and `2 * e + 2 * d < min |S_X| |S_Y|`, there
exists a bivariate polynomial `P : F[X][Y]` of bidegree `(d, d)` and bad-row / bad-column sets
`badRows ⊆ S_Y`, `badCols ⊆ S_X` of cardinality `≤ e` such that `P` agrees identically with `R y`
for all `y ∈ S_Y \ badRows` and with `C_poly x` for all `x ∈ S_X \ badCols`. -/
theorem bivariate_polishchuk_spielman_subset {d e : ℕ}
    (S_X S_Y : Finset F) (R C_poly : F → Polynomial F)
    (hR : ∀ y ∈ S_Y, (R y).natDegree ≤ d) (hC : ∀ x ∈ S_X, (C_poly x).natDegree ≤ d)
    (B : Finset (F × F))
    (hB : ∀ x ∈ S_X, ∀ y ∈ S_Y, (x, y) ∉ B → (R y).eval x = (C_poly x).eval y)
    (hBcard : B.card < (e + 1) ^ 2)
    (hSX : 2 * e + 2 * d < S_X.card) (hSY : 2 * e + 2 * d < S_Y.card) :
    ∃ (P : F[X][Y]) (badRows badCols : Finset F),
      P.natDegree ≤ d ∧ (∀ j, (P.coeff j).natDegree ≤ d) ∧
      badRows ⊆ S_Y ∧ badRows.card ≤ e ∧
      badCols ⊆ S_X ∧ badCols.card ≤ e ∧
      (∀ y ∈ S_Y, y ∉ badRows → ∀ x, P.evalEval x y = (R y).eval x) ∧
      (∀ x ∈ S_X, x ∉ badCols → ∀ y, P.evalEval x y = (C_poly x).eval y) := by
  classical
  let L : (Fin (e + 1) × Fin (e + 1) → F) →ₗ[F] (B → F) :=
    { toFun := fun c p => ∑ ij : Fin (e + 1) × Fin (e + 1),
        c ij * p.1.1 ^ ij.1.val * p.1.2 ^ ij.2.val
      map_add' := fun c₁ c₂ => by
        ext p; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        ext p
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ij _ => by ring }
  have hfin_lt : Module.finrank F (B → F) < Module.finrank F (Fin (e + 1) × Fin (e + 1) → F) := by
    simp only [Module.finrank_pi, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin]
    simpa [sq] using hBcard
  have hnot_inj : ¬ Function.Injective L := fun hinj =>
    not_lt_of_ge (LinearMap.finrank_le_finrank_of_injective hinj) hfin_lt
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj
  push Not at hnot_inj
  obtain ⟨c, hc_ker, hc_ne⟩ := hnot_inj
  let E : F[X][Y] :=
    ∑ j : Fin (e + 1), Polynomial.monomial j.val
      (∑ i : Fin (e + 1), Polynomial.monomial i.val (c (i, j)))
  have hE_coeff : ∀ i j : ℕ,
      (E.coeff j).coeff i = if h : i < e + 1 ∧ j < e + 1 then c (⟨i, h.1⟩, ⟨j, h.2⟩) else 0 := by
    intro i j
    simp only [E, Polynomial.finsetSum_coeff]
    by_cases hj : j < e + 1
    · rw [Finset.sum_eq_single ⟨j, hj⟩]
      · rw [Polynomial.coeff_monomial, Finsupp.single_eq_same, Polynomial.finsetSum_coeff]
        by_cases hi : i < e + 1
        · rw [Finset.sum_eq_single ⟨i, hi⟩]
          · rw [Polynomial.coeff_monomial, Finsupp.single_eq_same, dite_eq_left ⟨hi, hj⟩]
          · intro b _ hb
            rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (fun h => hb (Fin.ext h.symm))]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero, dite_eq_right (by omega)]
          intro b _
          rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne]
          omega
      · intro b _ hb
        rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (fun h => hb (Fin.ext h.symm)),
          Polynomial.coeff_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero, dite_eq_right (by omega)]
      intro b _
      rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (by omega), Polynomial.coeff_zero]
  have hE_ne : E ≠ 0 := by
    intro h0
    apply hc_ne
    ext ⟨i, j⟩
    have := congrArg (fun p : F[X][Y] => (p.coeff j.val).coeff i.val) h0
    rw [hE_coeff, dite_eq_left ⟨i.isLt, j.isLt⟩, Polynomial.coeff_zero,
      Polynomial.coeff_zero] at this
    exact this
  have hE_Y : E.natDegree ≤ e := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    ext i; rw [hE_coeff, dite_eq_right (by omega), Polynomial.coeff_zero]
  have hE_X : ∀ j, (E.coeff j).natDegree ≤ e := fun j =>
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
      rw [hE_coeff, dite_eq_right (by omega)]
  have hE_eval (x y : F) :
      E.evalEval x y = ∑ ij : Fin (e + 1) × Fin (e + 1), c ij * x ^ ij.1.val * y ^ ij.2.val := by
    rw [← eval_map_evalRingHom]
    dsimp only [E]
    rw [Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum]
    have hterm (j : Fin (e + 1)) :
        Polynomial.evalRingHom y ((Polynomial.monomial j.val
          (∑ i : Fin (e + 1), Polynomial.monomial i.val (c (i, j)))).map
            (Polynomial.evalRingHom x)) =
        ∑ i : Fin (e + 1), c (i, j) * x ^ i.val * y ^ j.val := by
      rw [Polynomial.map_monomial, Polynomial.coe_evalRingHom, Polynomial.eval_monomial,
        map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  have hE_vanish : ∀ p ∈ B, E.evalEval p.1 p.2 = 0 := fun p hp => by
    rw [hE_eval]
    exact congrFun (LinearMap.mem_ker.mp hc_ker) ⟨p, hp⟩
  let qx (x : F) : Polynomial F := E.map (Polynomial.evalRingHom x) * C_poly x
  have hqx_deg (x : F) (hx : x ∈ S_X) : (qx x).natDegree ≤ e + d :=
    Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (Polynomial.natDegree_map_le.trans hE_Y) (hC x hx))
  let N : F[X][Y] :=
    ∑ j ∈ Finset.range (e + d + 1),
      Polynomial.monomial j (Lagrange.interpolate S_X id fun x => (qx x).coeff j)
  have hN_Y : N.natDegree ≤ e + d := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    simp only [N, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne]
    have := Finset.mem_range.mp hm; omega
  have hN_map_x (x : F) (hx : x ∈ S_X) : N.map (Polynomial.evalRingHom x) = qx x := by
    ext j
    rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom]
    simp only [N, Polynomial.finsetSum_coeff]
    by_cases hj : j < e + d + 1
    · rw [Finset.sum_eq_single j]
      · rw [Polynomial.coeff_monomial, Finsupp.single_eq_same]
        exact Lagrange.eval_interpolate_at_node (fun x => (qx x).coeff j) (fun _ _ _ _ h => h) hx
      · intro m _ hm
        rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hm.symm]
      · intro h; exact absurd (Finset.mem_range.mpr hj) h
    · rw [Finset.sum_eq_zero, Polynomial.eval_zero,
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hqx_deg x hx) (by omega))]
      intro m hm
      rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne]
      have := Finset.mem_range.mp hm; omega
  have hN_eval (x : F) (hx : x ∈ S_X) (y : F) (hy : y ∈ S_Y) :
      N.evalEval x y = E.evalEval x y * (R y).eval x := by
    rw [← eval_map_evalRingHom, hN_map_x x hx, Polynomial.eval_mul, eval_map_evalRingHom]
    by_cases hmem : (x, y) ∈ B
    · rw [hE_vanish (x, y) hmem, zero_mul, zero_mul]
    · rw [hB x hx y hy hmem]
  have hN_swap_map_y (y : F) (hy : y ∈ S_Y) :
      (Polynomial.Bivariate.swap N).map (Polynomial.evalRingHom y) =
        (Polynomial.Bivariate.swap E).map (Polynomial.evalRingHom y) * R y := by
    have hdeg1 : ((Polynomial.Bivariate.swap N).map (Polynomial.evalRingHom y)).natDegree <
        S_X.card := by
      refine Polynomial.natDegree_map_le.trans_lt ?_
      have hcoef : ∀ j, (N.coeff j).natDegree < S_X.card := fun j => by
        simp only [N, Polynomial.finsetSum_coeff]
        by_cases hj : j < e + d + 1
        · rw [Finset.sum_eq_single j]
          · rw [Polynomial.coeff_monomial, Finsupp.single_eq_same]
            have hlt := Lagrange.degree_interpolate_lt (r := fun x : F => (qx x).coeff j)
              (s := S_X) (v := id) (fun _ _ _ _ h => h)
            by_cases h0 : Lagrange.interpolate S_X id (fun x => (qx x).coeff j) = 0
            · rw [h0, Polynomial.natDegree_zero]; omega
            · rw [Polynomial.degree_eq_natDegree h0] at hlt
              exact WithBot.coe_lt_coe.mp hlt
          · intro m _ hm
            rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hm.symm]
          · intro h; exact absurd (Finset.mem_range.mpr hj) h
        · rw [Finset.sum_eq_zero]
          · rw [Polynomial.natDegree_zero]; omega
          · intro m hm
            rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne]
            have := Finset.mem_range.mp hm; omega
      have hcard_pos : 0 < S_X.card := by omega
      exact (swap_natDegree_le_of_forall_coeff (k := S_X.card - 1) fun j =>
        Nat.le_sub_one_of_lt (hcoef j)).trans_lt (Nat.sub_lt hcard_pos Nat.one_pos)
    have hdeg2 : ((Polynomial.Bivariate.swap E).map (Polynomial.evalRingHom y) * R y).natDegree <
        S_X.card :=
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add
        (Polynomial.natDegree_map_le.trans (swap_natDegree_le_of_forall_coeff hE_X))
          (hR y hy))).trans_lt
        (by omega)
    by_contra hne
    have hsub_ne : (Polynomial.Bivariate.swap N).map (Polynomial.evalRingHom y) -
        (Polynomial.Bivariate.swap E).map (Polynomial.evalRingHom y) * R y ≠ 0 :=
          sub_ne_zero.mpr hne
    have hsub_deg : ((Polynomial.Bivariate.swap N).map (Polynomial.evalRingHom y) -
        (Polynomial.Bivariate.swap E).map (Polynomial.evalRingHom y) * R y).natDegree <
        S_X.card :=
      (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt hdeg1 hdeg2)
    have hall : S_X.card ≤ ((Polynomial.Bivariate.swap N).map (Polynomial.evalRingHom y) -
        (Polynomial.Bivariate.swap E).map (Polynomial.evalRingHom y) * R y).natDegree := by
      refine Polynomial.card_le_degree_of_subset_roots fun x hx => ?_
      rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_mul, sub_eq_zero, eval_map_evalRingHom, eval_map_evalRingHom,
        evalEval_swap, evalEval_swap, hN_eval x hx y hy]
    omega
  have hN_X : ∀ j, (N.coeff j).natDegree ≤ e + d := by
    have hswapN_le : (Polynomial.Bivariate.swap N).natDegree ≤ e + d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
      have hdeg_m : ((Polynomial.Bivariate.swap N).coeff m).natDegree ≤ e + d := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
        rw [Polynomial.Bivariate.coeff_coeff_swap,
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hN_Y hj), Polynomial.coeff_zero]
      by_contra hm0
      have hroots : S_Y.card ≤ ((Polynomial.Bivariate.swap N).coeff m).natDegree := by
        refine Polynomial.card_le_degree_of_subset_roots fun y hy => ?_
        rw [Polynomial.mem_roots hm0, Polynomial.IsRoot.def]
        have := congrArg (fun p : Polynomial F => p.coeff m) (hN_swap_map_y y hy)
        rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom] at this
        rw [this]
        refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
        exact (Polynomial.natDegree_mul_le.trans (Nat.add_le_add
          (Polynomial.natDegree_map_le.trans (swap_natDegree_le_of_forall_coeff hE_X))
            (hR y hy))).trans_lt
          hm
      omega
    exact fun j => (natDegree_coeff_le_swap_natDegree N j).trans hswapN_le
  let _ : NormalizedGCDMonoid F[X][Y] := UniqueFactorizationMonoid.toNormalizedGCDMonoid F[X][Y]
  set G : F[X][Y] := gcd N E
  obtain ⟨N₀, hN_eq0⟩ := gcd_dvd_left N E
  obtain ⟨E₀, hE_eq0⟩ := gcd_dvd_right N E
  have hN_eq : N = G * N₀ := hN_eq0
  have hE_eq : E = G * E₀ := hE_eq0
  have hG_ne : G ≠ 0 := fun h0 => hE_ne (by rw [hE_eq, h0, zero_mul])
  have hE₀_ne : E₀ ≠ 0 := fun h0 => hE_ne (by rw [hE_eq, h0, mul_zero])
  have hrel : IsRelPrime N₀ E₀ := by
    intro u huN huE
    have hGuN : G * u ∣ N := by obtain ⟨a, ha⟩ := huN; exact ⟨a, by rw [hN_eq, ha, mul_assoc]⟩
    have hGuE : G * u ∣ E := by obtain ⟨b, hb⟩ := huE; exact ⟨b, by rw [hE_eq, hb, mul_assoc]⟩
    obtain ⟨w, hw⟩ := dvd_gcd hGuN hGuE
    have h1 : G * (u * w) = G * 1 := by rw [← mul_assoc, ← hw, mul_one]
    exact isUnit_iff_exists_inv.mpr ⟨w, mul_left_cancel₀ hG_ne h1⟩
  have hE_Y_split : G.natDegree + E₀.natDegree ≤ e := by
    rw [← Polynomial.natDegree_mul hG_ne hE₀_ne, ← hE_eq]; exact hE_Y
  have hE_X_split :
      (Polynomial.Bivariate.swap G).natDegree + (Polynomial.Bivariate.swap E₀).natDegree ≤ e := by
    rw [← natDegree_swap_mul hG_ne hE₀_ne, ← hE_eq]
    exact swap_natDegree_le_of_forall_coeff hE_X
  have hN₀_Y_split : G.natDegree + N₀.natDegree ≤ e + d := by
    by_cases hN₀0 : N₀ = 0
    · simp only [hN₀0, Polynomial.natDegree_zero, add_zero]; omega
    · rw [← Polynomial.natDegree_mul hG_ne hN₀0, ← hN_eq]; exact hN_Y
  have hN₀_X_split :
      (Polynomial.Bivariate.swap G).natDegree + (Polynomial.Bivariate.swap N₀).natDegree ≤
        e + d := by
    by_cases hN₀0 : N₀ = 0
    · simp only [hN₀0, map_zero, Polynomial.natDegree_zero, add_zero]; omega
    · rw [← natDegree_swap_mul hG_ne hN₀0, ← hN_eq]
      exact swap_natDegree_le_of_forall_coeff hN_X
  have hN₀_Y : N₀.natDegree ≤ e + d - G.natDegree := by omega
  have hN₀_X : (Polynomial.Bivariate.swap N₀).natDegree ≤
      e + d - (Polynomial.Bivariate.swap G).natDegree := by omega
  have hdegY_bound :
      E₀.natDegree * S_X.card ≤
      E₀.natDegree * (e + d) + (e + d) * (Polynomial.Bivariate.swap E₀).natDegree := by
    let W : Finset F := S_X.filter fun x => G.map (Polynomial.evalRingHom x) ≠ 0
    have hW_card : S_X.card - (Polynomial.Bivariate.swap G).natDegree ≤ W.card := by
      have hk_ne : G.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hG_ne
      have hbad_le : (S_X.filter fun x => G.map (Polynomial.evalRingHom x) = 0).card ≤
          (Polynomial.Bivariate.swap G).natDegree := by
        refine (Polynomial.card_le_degree_of_subset_roots (p := G.leadingCoeff) ?_).trans
          (natDegree_coeff_le_swap_natDegree G G.natDegree)
        intro x hx
        rw [Polynomial.mem_roots hk_ne, Polynomial.IsRoot.def]
        have h0 := congrArg (fun p : Polynomial F => p.coeff G.natDegree)
          (Finset.mem_filter.mp hx).2
        rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.coeff_zero] at h0
        exact h0
      have htot := Finset.card_filter_add_card_filter_not (s := S_X)
        (fun x => G.map (Polynomial.evalRingHom x) = 0)
      change (S_X.filter fun x => G.map (Polynomial.evalRingHom x) = 0).card + W.card =
        S_X.card at htot
      omega
    have hres := card_mul_natDegree_le_of_isRelPrime_resultant (W := W)
      (M := e + d - G.natDegree) (a_T := e + d - (Polynomial.Bivariate.swap G).natDegree)
      (b_T := (Polynomial.Bivariate.swap E₀).natDegree)
      hrel hE₀_ne hN₀_Y
      (fun t => (natDegree_coeff_le_swap_natDegree N₀ t).trans hN₀_X)
      (fun t => natDegree_coeff_le_swap_natDegree E₀ t)
      fun x hx => ⟨C_poly x, by
        have hxS : x ∈ S_X := (Finset.mem_filter.mp hx).1
        have := hC x hxS; omega, by
        have hxS : x ∈ S_X := (Finset.mem_filter.mp hx).1
        have hGx : G.map (Polynomial.evalRingHom x) ≠ 0 := (Finset.mem_filter.mp hx).2
        have h1 : G.map (Polynomial.evalRingHom x) * N₀.map (Polynomial.evalRingHom x) =
            G.map (Polynomial.evalRingHom x) * (E₀.map (Polynomial.evalRingHom x) * C_poly x) := by
          rw [← Polynomial.map_mul, ← hN_eq, hN_map_x x hxS, ← mul_assoc, ← Polynomial.map_mul,
            ← hE_eq]
        exact mul_left_cancel₀ hGx h1⟩
    have hstep : E₀.natDegree * (S_X.card - (Polynomial.Bivariate.swap G).natDegree) ≤
        E₀.natDegree * (e + d - (Polynomial.Bivariate.swap G).natDegree) +
          (e + d) * (Polynomial.Bivariate.swap E₀).natDegree :=
      ((Nat.mul_le_mul_left _ hW_card).trans hres).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)
    have h1 : E₀.natDegree * (S_X.card - (Polynomial.Bivariate.swap G).natDegree) +
        E₀.natDegree * (Polynomial.Bivariate.swap G).natDegree = E₀.natDegree * S_X.card := by
      rw [← mul_add, Nat.sub_add_cancel (by omega)]
    have h2 : E₀.natDegree * (e + d - (Polynomial.Bivariate.swap G).natDegree) +
        E₀.natDegree * (Polynomial.Bivariate.swap G).natDegree = E₀.natDegree * (e + d) := by
      rw [← mul_add, Nat.sub_add_cancel (by omega)]
    omega
  have hdegX_bound :
      (Polynomial.Bivariate.swap E₀).natDegree * S_Y.card ≤
      (Polynomial.Bivariate.swap E₀).natDegree * (e + d) + (e + d) * E₀.natDegree := by
    let W : Finset F := S_Y.filter fun y =>
      (Polynomial.Bivariate.swap G).map (Polynomial.evalRingHom y) ≠ 0
    have hG_swap_ne : Polynomial.Bivariate.swap G ≠ 0 :=
      (map_ne_zero_iff Polynomial.Bivariate.swap Polynomial.Bivariate.swap.injective).2 hG_ne
    have hE₀_swap_ne : Polynomial.Bivariate.swap E₀ ≠ 0 :=
      (map_ne_zero_iff Polynomial.Bivariate.swap Polynomial.Bivariate.swap.injective).2 hE₀_ne
    have hW_card : S_Y.card - G.natDegree ≤ W.card := by
      have hk_ne : (Polynomial.Bivariate.swap G).leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr hG_swap_ne
      have hbad_le : (S_Y.filter fun y =>
          (Polynomial.Bivariate.swap G).map (Polynomial.evalRingHom y) = 0).card ≤
          G.natDegree := by
        have hswap_inv : Polynomial.Bivariate.swap (Polynomial.Bivariate.swap G) = G := swap_swap G
        refine (Polynomial.card_le_degree_of_subset_roots
          (p := (Polynomial.Bivariate.swap G).leadingCoeff) ?_).trans ?_
        · intro y hy
          rw [Polynomial.mem_roots hk_ne, Polynomial.IsRoot.def]
          have h0 := congrArg
            (fun p : Polynomial F => p.coeff (Polynomial.Bivariate.swap G).natDegree)
            (Finset.mem_filter.mp hy).2
          rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.coeff_zero] at h0
          exact h0
        · rw [Polynomial.leadingCoeff]
          simpa only [hswap_inv] using
            natDegree_coeff_le_swap_natDegree (Polynomial.Bivariate.swap G)
              (Polynomial.Bivariate.swap G).natDegree
      have htot := Finset.card_filter_add_card_filter_not (s := S_Y)
        (fun y => (Polynomial.Bivariate.swap G).map (Polynomial.evalRingHom y) = 0)
      change (S_Y.filter fun y =>
          (Polynomial.Bivariate.swap G).map (Polynomial.evalRingHom y) = 0).card + W.card =
        S_Y.card at htot
      omega
    have hrel_swap : IsRelPrime (Polynomial.Bivariate.swap N₀) (Polynomial.Bivariate.swap E₀) := by
      intro u huN huE
      have huN' : Polynomial.Bivariate.swap u ∣ N₀ := by
        obtain ⟨a, ha⟩ := huN
        exact ⟨Polynomial.Bivariate.swap a, by
          have := congrArg Polynomial.Bivariate.swap ha
          simpa [swap_swap, map_mul] using this⟩
      have huE' : Polynomial.Bivariate.swap u ∣ E₀ := by
        obtain ⟨b, hb⟩ := huE
        exact ⟨Polynomial.Bivariate.swap b, by
          have := congrArg Polynomial.Bivariate.swap hb
          simpa [swap_swap, map_mul] using this⟩
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp (hrel huN' huE')
      refine isUnit_iff_exists_inv.mpr ⟨Polynomial.Bivariate.swap v, ?_⟩
      have := congrArg Polynomial.Bivariate.swap hv
      simpa [swap_swap, map_mul] using this
    have hres := card_mul_natDegree_le_of_isRelPrime_resultant (W := W)
      (M := e + d - (Polynomial.Bivariate.swap G).natDegree) (a_T := e + d - G.natDegree)
      (b_T := E₀.natDegree)
      hrel_swap hE₀_swap_ne hN₀_X
      (fun t => by
        simpa [swap_swap] using
          (natDegree_coeff_le_swap_natDegree (Polynomial.Bivariate.swap N₀) t).trans
            (by simpa [swap_swap] using hN₀_Y))
      (fun t => by
        simpa [swap_swap] using
          natDegree_coeff_le_swap_natDegree (Polynomial.Bivariate.swap E₀) t)
      fun y hy => ⟨R y, by
        have hyS : y ∈ S_Y := (Finset.mem_filter.mp hy).1
        have := hR y hyS; omega, by
        have hyS : y ∈ S_Y := (Finset.mem_filter.mp hy).1
        have hGy : (Polynomial.Bivariate.swap G).map (Polynomial.evalRingHom y) ≠ 0 :=
          (Finset.mem_filter.mp hy).2
        have h1 : (Polynomial.Bivariate.swap G).map (Polynomial.evalRingHom y) *
            (Polynomial.Bivariate.swap N₀).map (Polynomial.evalRingHom y) =
            (Polynomial.Bivariate.swap G).map (Polynomial.evalRingHom y) *
              ((Polynomial.Bivariate.swap E₀).map (Polynomial.evalRingHom y) * R y) := by
          rw [← Polynomial.map_mul, ← map_mul, ← hN_eq, hN_swap_map_y y hyS, ← mul_assoc,
            ← Polynomial.map_mul, ← map_mul, ← hE_eq]
        exact mul_left_cancel₀ hGy h1⟩
    have hstep : (Polynomial.Bivariate.swap E₀).natDegree * (S_Y.card - G.natDegree) ≤
        (Polynomial.Bivariate.swap E₀).natDegree * (e + d - G.natDegree) +
          (e + d) * E₀.natDegree :=
      ((Nat.mul_le_mul_left _ hW_card).trans hres).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)
    have h1 : (Polynomial.Bivariate.swap E₀).natDegree * (S_Y.card - G.natDegree) +
        (Polynomial.Bivariate.swap E₀).natDegree * G.natDegree =
        (Polynomial.Bivariate.swap E₀).natDegree * S_Y.card := by
      rw [← mul_add, Nat.sub_add_cancel (by omega)]
    have h2 : (Polynomial.Bivariate.swap E₀).natDegree * (e + d - G.natDegree) +
        (Polynomial.Bivariate.swap E₀).natDegree * G.natDegree =
        (Polynomial.Bivariate.swap E₀).natDegree * (e + d) := by
      rw [← mul_add, Nat.sub_add_cancel (by omega)]
    omega
  have hE₀_const : E₀.natDegree = 0 ∧ (Polynomial.Bivariate.swap E₀).natDegree = 0 := by
    by_cases hle : (Polynomial.Bivariate.swap E₀).natDegree ≤ E₀.natDegree
    · have hY0 : E₀.natDegree = 0 := by
        by_contra hpos
        have h1 : E₀.natDegree * S_X.card ≤
            E₀.natDegree * (e + d) + (e + d) * E₀.natDegree :=
          hdegY_bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hle) _)
        have h2 : E₀.natDegree * S_X.card ≤ E₀.natDegree * (2 * e + 2 * d) := by linarith
        have h3 : S_X.card ≤ 2 * e + 2 * d :=
          Nat.le_of_mul_le_mul_left h2 (Nat.pos_of_ne_zero hpos)
        omega
      exact ⟨hY0, by omega⟩
    · push Not at hle
      have hX0 : (Polynomial.Bivariate.swap E₀).natDegree = 0 := by
        by_contra hpos
        have h1 : (Polynomial.Bivariate.swap E₀).natDegree * S_Y.card ≤
            (Polynomial.Bivariate.swap E₀).natDegree * (e + d) +
              (e + d) * (Polynomial.Bivariate.swap E₀).natDegree :=
          hdegX_bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hle.le) _)
        have h2 : (Polynomial.Bivariate.swap E₀).natDegree * S_Y.card ≤
            (Polynomial.Bivariate.swap E₀).natDegree * (2 * e + 2 * d) := by linarith
        have h3 : S_Y.card ≤ 2 * e + 2 * d :=
          Nat.le_of_mul_le_mul_left h2 (Nat.pos_of_ne_zero hpos)
        omega
      omega
  have hE₀_eq_CC : E₀ = C (C ((E₀.coeff 0).coeff 0)) := by
    have h1 : E₀ = C (E₀.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hE₀_const.1
    have h2 : E₀.coeff 0 = C ((E₀.coeff 0).coeff 0) :=
      Polynomial.eq_C_of_natDegree_le_zero
        ((natDegree_coeff_le_swap_natDegree E₀ 0).trans hE₀_const.2.le)
    calc E₀ = C (E₀.coeff 0) := h1
      _ = C (C ((E₀.coeff 0).coeff 0)) := congrArg C h2
  set c₀ : F := (E₀.coeff 0).coeff 0
  have hc₀_ne : c₀ ≠ 0 := fun hc0 => hE₀_ne (by rw [hE₀_eq_CC, hc0, map_zero, map_zero])
  let P : F[X][Y] := C (C c₀⁻¹) * N₀
  have hN_eq_EP : N = E * P := by
    calc N = G * N₀ := hN_eq
      _ = G * ((C (C c₀) * C (C c₀⁻¹)) * N₀) := by
          rw [← C_mul, ← C_mul, mul_inv_cancel₀ hc₀_ne, C_1, C_1, one_mul]
      _ = (G * E₀) * P := by rw [← hE₀_eq_CC]; dsimp only [P]; ring
      _ = E * P := by rw [← hE_eq]
  let badCols : Finset F := S_X.filter fun x => E.map (Polynomial.evalRingHom x) = 0
  have hbadCols_card : badCols.card ≤ e := by
    have hlc : E.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hE_ne
    refine (Polynomial.card_le_degree_of_subset_roots (p := E.leadingCoeff) ?_).trans
      (hE_X E.natDegree)
    intro x hx
    rw [Polynomial.mem_roots hlc, Polynomial.IsRoot.def]
    have h0 := congrArg (fun q : Polynomial F => q.coeff E.natDegree) (Finset.mem_filter.mp hx).2
    rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.coeff_zero] at h0
    exact h0
  let badRows : Finset F :=
    S_Y.filter fun y => (Polynomial.Bivariate.swap E).map (Polynomial.evalRingHom y) = 0
  have hbadRows_card : badRows.card ≤ e := by
    have hE_swap_ne : Polynomial.Bivariate.swap E ≠ 0 :=
      (map_ne_zero_iff Polynomial.Bivariate.swap Polynomial.Bivariate.swap.injective).2 hE_ne
    have hlc : (Polynomial.Bivariate.swap E).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hE_swap_ne
    refine (Polynomial.card_le_degree_of_subset_roots
      (p := (Polynomial.Bivariate.swap E).leadingCoeff) ?_).trans ?_
    · intro y hy
      rw [Polynomial.mem_roots hlc, Polynomial.IsRoot.def]
      have h0 := congrArg (fun q : Polynomial F => q.coeff (Polynomial.Bivariate.swap E).natDegree)
        (Finset.mem_filter.mp hy).2
      rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.coeff_zero] at h0
      exact h0
    · rw [Polynomial.leadingCoeff]
      simpa [swap_swap] using
        (natDegree_coeff_le_swap_natDegree (Polynomial.Bivariate.swap E)
          (Polynomial.Bivariate.swap E).natDegree).trans
          (by simpa [swap_swap] using hE_Y)
  have hP_Y : P.natDegree ≤ d := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    have hdeg_j : (P.coeff j).natDegree ≤ e + d := by
      have hswapP : (Polynomial.Bivariate.swap P).natDegree ≤ e + d := by
        have : Polynomial.Bivariate.swap P = C (C c₀⁻¹) * Polynomial.Bivariate.swap N₀ := by
          simp [P, map_mul, Polynomial.Bivariate.swap_C]
        rw [this]
        exact Polynomial.natDegree_mul_le.trans (by simp; omega)
      exact (natDegree_coeff_le_swap_natDegree P j).trans hswapP
    by_contra hj0
    have hroots : S_X.card - e ≤ (P.coeff j).natDegree := by
      have hgood_le :
          (S_X.filter fun x : F => E.map (Polynomial.evalRingHom x) ≠ 0).card ≤
            (P.coeff j).natDegree := by
        refine Polynomial.card_le_degree_of_subset_roots fun x hx => ?_
        rw [Polynomial.mem_roots hj0, Polynomial.IsRoot.def]
        have hxS : x ∈ S_X := (Finset.mem_filter.mp hx).1
        have hEx : E.map (Polynomial.evalRingHom x) ≠ 0 := (Finset.mem_filter.mp hx).2
        have hmap : E.map (Polynomial.evalRingHom x) * P.map (Polynomial.evalRingHom x) =
            E.map (Polynomial.evalRingHom x) * C_poly x := by
          rw [← Polynomial.map_mul, ← hN_eq_EP, hN_map_x x hxS]
        have hPx : P.map (Polynomial.evalRingHom x) = C_poly x := mul_left_cancel₀ hEx hmap
        have h0 := congrArg (fun q : Polynomial F => q.coeff j) hPx
        rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom,
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hC x hxS) hj)] at h0
        exact h0
      have htot := Finset.card_filter_add_card_filter_not (s := S_X)
        (fun x => E.map (Polynomial.evalRingHom x) = 0)
      change badCols.card + (S_X.filter fun x => E.map (Polynomial.evalRingHom x) ≠ 0).card =
        S_X.card at htot
      omega
    omega
  have hP_X : ∀ j, (P.coeff j).natDegree ≤ d := by
    have hswapP_le : (Polynomial.Bivariate.swap P).natDegree ≤ d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
      have hdeg_m : ((Polynomial.Bivariate.swap P).coeff m).natDegree ≤ d := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
        rw [Polynomial.Bivariate.coeff_coeff_swap,
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP_Y hj), Polynomial.coeff_zero]
      by_contra hm0
      have hroots : S_Y.card - e ≤ ((Polynomial.Bivariate.swap P).coeff m).natDegree := by
        have hgood_le :
            (S_Y.filter fun y : F =>
              (Polynomial.Bivariate.swap E).map (Polynomial.evalRingHom y) ≠ 0).card ≤
              ((Polynomial.Bivariate.swap P).coeff m).natDegree := by
          refine Polynomial.card_le_degree_of_subset_roots fun y hy => ?_
          rw [Polynomial.mem_roots hm0, Polynomial.IsRoot.def]
          have hyS : y ∈ S_Y := (Finset.mem_filter.mp hy).1
          have hEy : (Polynomial.Bivariate.swap E).map (Polynomial.evalRingHom y) ≠ 0 :=
            (Finset.mem_filter.mp hy).2
          have hmap : (Polynomial.Bivariate.swap E).map (Polynomial.evalRingHom y) *
              (Polynomial.Bivariate.swap P).map (Polynomial.evalRingHom y) =
              (Polynomial.Bivariate.swap E).map (Polynomial.evalRingHom y) * R y := by
            rw [← Polynomial.map_mul, ← map_mul, ← hN_eq_EP, hN_swap_map_y y hyS]
          have hPy : (Polynomial.Bivariate.swap P).map (Polynomial.evalRingHom y) = R y :=
            mul_left_cancel₀ hEy hmap
          have h0 := congrArg (fun q : Polynomial F => q.coeff m) hPy
          rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom,
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hR y hyS) hm)] at h0
          exact h0
        have htot := Finset.card_filter_add_card_filter_not (s := S_Y)
          (fun y => (Polynomial.Bivariate.swap E).map (Polynomial.evalRingHom y) = 0)
        change badRows.card + (S_Y.filter fun y =>
            (Polynomial.Bivariate.swap E).map (Polynomial.evalRingHom y) ≠ 0).card =
          S_Y.card at htot
        omega
      omega
    exact fun j => (natDegree_coeff_le_swap_natDegree P j).trans hswapP_le
  refine ⟨P, badRows, badCols, hP_Y, hP_X, Finset.filter_subset _ _, hbadRows_card,
    Finset.filter_subset _ _, hbadCols_card, fun y hy hynot x => ?_, fun x hx hxnot y => ?_⟩
  · have hEy : (Polynomial.Bivariate.swap E).map (Polynomial.evalRingHom y) ≠ 0 :=
      fun h0 => hynot (Finset.mem_filter.mpr ⟨hy, h0⟩)
    have hmap : (Polynomial.Bivariate.swap E).map (Polynomial.evalRingHom y) *
        (Polynomial.Bivariate.swap P).map (Polynomial.evalRingHom y) =
        (Polynomial.Bivariate.swap E).map (Polynomial.evalRingHom y) * R y := by
      rw [← Polynomial.map_mul, ← map_mul, ← hN_eq_EP, hN_swap_map_y y hy]
    have hPy : (Polynomial.Bivariate.swap P).map (Polynomial.evalRingHom y) = R y :=
      mul_left_cancel₀ hEy hmap
    rw [← evalEval_swap, ← eval_map_evalRingHom, hPy]
  · have hEx : E.map (Polynomial.evalRingHom x) ≠ 0 :=
      fun h0 => hxnot (Finset.mem_filter.mpr ⟨hx, h0⟩)
    have hmap : E.map (Polynomial.evalRingHom x) * P.map (Polynomial.evalRingHom x) =
        E.map (Polynomial.evalRingHom x) * C_poly x := by
      rw [← Polynomial.map_mul, ← hN_eq_EP, hN_map_x x hx]
    have hPx : P.map (Polynomial.evalRingHom x) = C_poly x := mul_left_cancel₀ hEx hmap
    rw [← eval_map_evalRingHom, hPx]

/-- **Polishchuk–Spielman Bivariate Interpolation Theorem** on the full grid `F × F`. -/
theorem bivariate_polishchuk_spielman [Fintype F] [DecidableEq F] {d e : ℕ}
    (R C_poly : F → Polynomial F)
    (hR : ∀ y, (R y).natDegree ≤ d) (hC : ∀ x, (C_poly x).natDegree ≤ d)
    (B : Finset (F × F)) (hB : ∀ p : F × F, p ∉ B → (R p.2).eval p.1 = (C_poly p.1).eval p.2)
    (hBcard : B.card < (e + 1) ^ 2) (hq : 2 * e + 2 * d < Fintype.card F) :
    ∃ P : F[X][Y],
      P.natDegree ≤ d ∧ (∀ j, (P.coeff j).natDegree ≤ d) ∧
      (Finset.univ.filter fun p : F × F => P.evalEval p.1 p.2 ≠ (R p.2).eval p.1).card ≤
        e * Fintype.card F := by
  obtain ⟨P, badRows, _, hPY, hPX, _, hbr, _, _, hagreeR, _⟩ :=
    bivariate_polishchuk_spielman_subset (Finset.univ : Finset F) Finset.univ R C_poly
      (fun y _ => hR y) (fun x _ => hC x) B (fun x _ y _ hp => hB (x, y) hp) hBcard
      (by simpa using hq) (by simpa using hq)
  refine ⟨P, hPY, hPX, ?_⟩
  have hsub : (Finset.univ.filter fun p : F × F => P.evalEval p.1 p.2 ≠ (R p.2).eval p.1) ⊆
      Finset.univ ×ˢ badRows := by
    intro ⟨x, y⟩ hp
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hynot
    exact (Finset.mem_filter.mp hp).2 (hagreeR y (Finset.mem_univ _) hynot x)
  calc _ ≤ (Finset.univ ×ˢ badRows).card := Finset.card_le_card hsub
    _ = Fintype.card F * badRows.card := by simp [Finset.card_product]
    _ ≤ e * Fintype.card F := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hbr

end PolishchukSpielman

/-! ### Bivariate Friedl–Sudan Low-Degree Test (`n = 2`, `δ ≤ 2 / 21`) -/

private theorem bivariate_min_indep_dirs {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : (Fin 2 → F) → F) (G : (Fin 2 → F) → (Fin 2 → F) → Polynomial F)
    (hq_big : 30000 < Fintype.card F) :
    ∃ v₁ v₂ : Fin 2 → F,
      v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 ∧
      ((∑ u : Fin 2 → F, (Finset.univ.filter fun t : F =>
        f (u + t • v₁) ≠ (G u v₁).eval t).card : ℕ) : ℝ) ≤
        linePointError f G * (Fintype.card F ^ 3 : ℝ) ∧
      ((∑ u : Fin 2 → F, (Finset.univ.filter fun t : F =>
        f (u + t • v₂) ≠ (G u v₂).eval t).card : ℕ) : ℝ) ≤
        (((Fintype.card F : ℝ) + 1) / (Fintype.card F : ℝ)) *
          linePointError f G * (Fintype.card F ^ 3 : ℝ) := by
  set q := Fintype.card F
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  let errDir (v : Fin 2 → F) : ℕ :=
    ∑ u : Fin 2 → F, (Finset.univ.filter fun t : F => f (u + t • v) ≠ (G u v).eval t).card
  have hsum_errDir :
      (∑ v ∈ nonzeroDirs 2 F, (errDir v : ℝ)) =
      linePointError f G * ((q ^ 2 : ℝ) * ((nonzeroDirs 2 F).card : ℝ) * (q : ℝ)) := by
    rw [linePointError_eq_sum_div]
    rw [Finset.sum_comm]
    have hnd_pos : (0 : ℝ) < ((nonzeroDirs 2 F).card : ℝ) := by
      rw [card_nonzeroDirs]
      exact_mod_cast Nat.sub_pos_of_lt (by nlinarith : 1 < q ^ 2)
    have : (∑ v ∈ nonzeroDirs 2 F, (errDir v : ℝ)) =
        ∑ v ∈ nonzeroDirs 2 F, ∑ u : Fin 2 → F,
          ((Finset.univ.filter fun t : F => f (u + t • v) ≠ (G u v).eval t).card : ℝ) :=
      Finset.sum_congr rfl fun _ _ => by simp [errDir]
    rw [this, div_mul_cancel₀ _ (by positivity)]
  have hnd_ne : (nonzeroDirs 2 F).Nonempty := by
    refine ⟨fun i => if i = 0 then 1 else 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro h0; exact one_ne_zero (congrFun h0 0)
  obtain ⟨v₁, hv₁_mem, hv₁_min⟩ := Finset.exists_min_image (nonzeroDirs 2 F) errDir hnd_ne
  let nonCol : Finset (Fin 2 → F) := (nonzeroDirs 2 F).filter fun v => v 0 * v₁ 1 - v 1 * v₁ 0 ≠ 0
  have hcol_card : ((nonzeroDirs 2 F).filter fun v => v 0 * v₁ 1 - v 1 * v₁ 0 = 0).card =
    q - 1 := by
    have hv₁_ne : v₁ ≠ 0 := (Finset.mem_filter.mp hv₁_mem).2
    have hbij : ((nonzeroDirs 2 F).filter fun v => v 0 * v₁ 1 - v 1 * v₁ 0 = 0) =
        (Finset.univ.filter fun c : F => c ≠ 0).image (fun c => c • v₁) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_nonzeroDirs, Finset.mem_image]
      constructor
      · rintro ⟨hv, hdet⟩
        have h01 : v₁ 0 ≠ 0 ∨ v₁ 1 ≠ 0 := by
          by_contra h; push Not at h
          apply hv₁_ne; ext i; fin_cases i <;> [exact h.1; exact h.2]
        rcases h01 with h0 | h1
        · refine ⟨v 0 * (v₁ 0)⁻¹, ?_, ?_⟩
          · intro hc
            have hv0 : v 0 = 0 := (mul_eq_zero.mp hc).resolve_right (inv_ne_zero h0)
            have hv1 : v 1 = 0 := by
              rw [hv0, zero_mul, zero_sub, neg_eq_zero] at hdet
              exact (mul_eq_zero.mp hdet).resolve_right h0
            apply hv; ext i; fin_cases i <;> assumption
          · ext i; fin_cases i
            · simp [mul_assoc, inv_mul_cancel₀ h0]
            · change (v 0 * (v₁ 0)⁻¹) * v₁ 1 = v 1
              have : v 0 * v₁ 1 = v 1 * v₁ 0 := sub_eq_zero.mp hdet
              calc v 0 * (v₁ 0)⁻¹ * v₁ 1 = (v 0 * v₁ 1) * (v₁ 0)⁻¹ := by ring
                _ = (v 1 * v₁ 0) * (v₁ 0)⁻¹ := by rw [this]
                _ = v 1 := by rw [mul_assoc, mul_inv_cancel₀ h0, mul_one]
        · refine ⟨v 1 * (v₁ 1)⁻¹, ?_, ?_⟩
          · intro hc
            have hv1 : v 1 = 0 := (mul_eq_zero.mp hc).resolve_right (inv_ne_zero h1)
            have hv0 : v 0 = 0 := by
              rw [hv1, zero_mul, sub_zero] at hdet
              exact (mul_eq_zero.mp hdet).resolve_right h1
            apply hv; ext i; fin_cases i <;> assumption
          · ext i; fin_cases i
            · change (v 1 * (v₁ 1)⁻¹) * v₁ 0 = v 0
              have : v 0 * v₁ 1 = v 1 * v₁ 0 := sub_eq_zero.mp hdet
              calc v 1 * (v₁ 1)⁻¹ * v₁ 0 = (v 1 * v₁ 0) * (v₁ 1)⁻¹ := by ring
                _ = (v 0 * v₁ 1) * (v₁ 1)⁻¹ := by rw [this]
                _ = v 0 := by rw [mul_assoc, mul_inv_cancel₀ h1, mul_one]
            · simp [mul_assoc, inv_mul_cancel₀ h1]
      · rintro ⟨c, hc, rfl⟩
        refine ⟨smul_ne_zero hc hv₁_ne, ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hbij, Finset.card_image_of_injective _ (fun a b hab => by
      have : (a - b) • v₁ = 0 := by rw [sub_smul, hab, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hv₁_ne))]
    have h1 : (Finset.univ.filter fun c : F => c = 0).card = 1 := by
      rw [Finset.filter_eq', ite_eq_left (Finset.mem_univ _), Finset.card_singleton]
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
      (fun c => c = 0)
    rw [Finset.card_univ, h1] at htot
    change 1 + (Finset.univ.filter fun c : F => c ≠ 0).card = q at htot
    omega
  have hnonCol_card : nonCol.card = q * (q - 1) := by
    have htot := Finset.card_filter_add_card_filter_not (s := nonzeroDirs 2 F)
      (fun v => v 0 * v₁ 1 - v 1 * v₁ 0 = 0)
    rw [card_nonzeroDirs, hcol_card] at htot
    change (q - 1) + nonCol.card = q ^ 2 - 1 at htot
    have : q ^ 2 - 1 = (q - 1) + q * (q - 1) := by
      zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
    omega
  have hnonCol_ne : nonCol.Nonempty :=
    Finset.card_pos.mp (by rw [hnonCol_card]; exact Nat.mul_pos (by omega) (by omega))
  obtain ⟨v₂, hv₂_mem, hv₂_min⟩ := Finset.exists_min_image nonCol errDir hnonCol_ne
  have hv₁_bound : (errDir v₁ : ℝ) ≤ linePointError f G * (q ^ 3 : ℝ) := by
    have h1 : ((nonzeroDirs 2 F).card : ℝ) * (errDir v₁ : ℝ) ≤
        ∑ v ∈ nonzeroDirs 2 F, (errDir v : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun v hv => by exact_mod_cast hv₁_min v hv
    rw [hsum_errDir] at h1
    have hnd_pos : (0 : ℝ) < ((nonzeroDirs 2 F).card : ℝ) := by
      rw [card_nonzeroDirs]
      exact_mod_cast Nat.sub_pos_of_lt (by nlinarith : 1 < q ^ 2)
    nlinarith
  have hv₂_bound : (errDir v₂ : ℝ) ≤
    ((q + 1 : ℝ) / (q : ℝ)) * linePointError f G * (q ^ 3 : ℝ) := by
    have h1 : (nonCol.card : ℝ) * (errDir v₂ : ℝ) ≤ ∑ v ∈ nonCol, (errDir v : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun v hv => by exact_mod_cast hv₂_min v hv
    have h2 : ∑ v ∈ nonCol, (errDir v : ℝ) ≤ ∑ v ∈ nonzeroDirs 2 F, (errDir v : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        Nat.cast_nonneg _
    rw [hnonCol_card] at h1
    rw [hsum_errDir, card_nonzeroDirs] at h2
    have h3 : (q * (q - 1) : ℝ) * (errDir v₂ : ℝ) ≤
        linePointError f G * ((q ^ 2 : ℝ) * ((q ^ 2 - 1 : ℝ)) * (q : ℝ)) := by
      have hcast1 : ((q * (q - 1) : ℕ) : ℝ) = (q : ℝ) * ((q : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
      have hcast2 : ((q ^ 2 - 1 : ℕ) : ℝ) = (q : ℝ) ^ 2 - 1 := by
        rw [Nat.cast_sub (by nlinarith), Nat.cast_pow, Nat.cast_one]
      rw [hcast1] at h1; rw [hcast2] at h2; linarith
    have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (30000 : ℝ) < (q : ℝ) := by exact_mod_cast hq_big
      linarith
    have h3' : ((q : ℝ) * ((q : ℝ) - 1)) * (errDir v₂ : ℝ) ≤
        ((q : ℝ) * ((q : ℝ) - 1)) * (((q : ℝ) + 1) * (q : ℝ) ^ 2 * linePointError f G) := by
      have hfac : (q : ℝ) ^ 2 - 1 = ((q : ℝ) - 1) * ((q : ℝ) + 1) := by ring
      rw [hfac] at h3; linarith
    have h4 := le_of_mul_le_mul_left h3' (mul_pos hq_pos hq1_pos)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hq_pos]
    nlinarith
  have hdet_ne : v₂ 0 * v₁ 1 - v₂ 1 * v₁ 0 ≠ 0 := (Finset.mem_filter.mp hv₂_mem).2
  exact ⟨v₁, v₂, fun h0 => hdet_ne (by linear_combination -h0), hv₁_bound, hv₂_bound⟩

/-- **Bivariate Friedl–Sudan Low-Degree Test**: for `f : F^2 → F` and degree-`≤ d` line table `G`
with `linePointError f G ≤ 2 / 21`, `1 ≤ d`, and `30000 * d < |F|`, there exists a bivariate
polynomial `h : MvPolynomial (Fin 2) F` of total degree `≤ d` such that
`pointError f h ≤ (21 / 20) * linePointError f G`. -/
theorem bivariate_ldt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd : 1 ≤ d) (f : (Fin 2 → F) → F)
    (G : (Fin 2 → F) → (Fin 2 → F) → Polynomial F) (hG : ∀ u v, (G u v).natDegree ≤ d)
    (hδ : linePointError f G ≤ 2 / 21) (hq : 30000 * d < Fintype.card F) :
    ∃ h : MvPolynomial (Fin 2) F,
      h.totalDegree ≤ d ∧
      pointError f (fun z => MvPolynomial.eval z h) ≤ (21 / 20 : ℝ) * linePointError f G := by
  set q := Fintype.card F
  have hq_big : 30000 < q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  let errDir (v : Fin 2 → F) : ℕ :=
    ∑ u : Fin 2 → F, (Finset.univ.filter fun t : F => f (u + t • v) ≠ (G u v).eval t).card
  obtain ⟨v₁, v₂, hdet₀_ne_raw, hv₁_bound, hv₂_bound⟩ := bivariate_min_indep_dirs f G hq_big
  let det₀ := v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0
  have hdet₀_ne : det₀ ≠ 0 := hdet₀_ne_raw
  let φ : F × F ≃ (Fin 2 → F) :=
    { toFun := fun xy => xy.1 • v₁ + xy.2 • v₂
      invFun := fun z =>
        (det₀⁻¹ * (z 0 * v₂ 1 - z 1 * v₂ 0), det₀⁻¹ * (v₁ 0 * z 1 - v₁ 1 * z 0))
      left_inv := fun ⟨x, y⟩ => by
        ext1
        · change det₀⁻¹ * ((x * v₁ 0 + y * v₂ 0) * v₂ 1 - (x * v₁ 1 + y * v₂ 1) * v₂ 0) = x
          have h1 : (x * v₁ 0 + y * v₂ 0) * v₂ 1 - (x * v₁ 1 + y * v₂ 1) * v₂ 0 = det₀ * x := by
            dsimp only [det₀]; ring
          rw [h1, ← mul_assoc, inv_mul_cancel₀ hdet₀_ne, one_mul]
        · change det₀⁻¹ * (v₁ 0 * (x * v₁ 1 + y * v₂ 1) - v₁ 1 * (x * v₁ 0 + y * v₂ 0)) = y
          have h1 : v₁ 0 * (x * v₁ 1 + y * v₂ 1) - v₁ 1 * (x * v₁ 0 + y * v₂ 0) = det₀ * y := by
            dsimp only [det₀]; ring
          rw [h1, ← mul_assoc, inv_mul_cancel₀ hdet₀_ne, one_mul]
      right_inv := fun z => by
        ext i; fin_cases i
        · change (det₀⁻¹ * (z 0 * v₂ 1 - z 1 * v₂ 0)) * v₁ 0 +
            (det₀⁻¹ * (v₁ 0 * z 1 - v₁ 1 * z 0)) * v₂ 0 = z 0
          have h1 : (z 0 * v₂ 1 - z 1 * v₂ 0) * v₁ 0 + (v₁ 0 * z 1 - v₁ 1 * z 0) * v₂ 0 =
              det₀ * z 0 := by dsimp only [det₀]; ring
          calc _ = det₀⁻¹ * ((z 0 * v₂ 1 - z 1 * v₂ 0) * v₁ 0 +
                    (v₁ 0 * z 1 - v₁ 1 * z 0) * v₂ 0) := by ring
            _ = det₀⁻¹ * (det₀ * z 0) := by rw [h1]
            _ = z 0 := by rw [← mul_assoc, inv_mul_cancel₀ hdet₀_ne, one_mul]
        · change (det₀⁻¹ * (z 0 * v₂ 1 - z 1 * v₂ 0)) * v₁ 1 +
            (det₀⁻¹ * (v₁ 0 * z 1 - v₁ 1 * z 0)) * v₂ 1 = z 1
          have h1 : (z 0 * v₂ 1 - z 1 * v₂ 0) * v₁ 1 + (v₁ 0 * z 1 - v₁ 1 * z 0) * v₂ 1 =
              det₀ * z 1 := by dsimp only [det₀]; ring
          calc _ = det₀⁻¹ * ((z 0 * v₂ 1 - z 1 * v₂ 0) * v₁ 1 +
                    (v₁ 0 * z 1 - v₁ 1 * z 0) * v₂ 1) := by ring
            _ = det₀⁻¹ * (det₀ * z 1) := by rw [h1]
            _ = z 1 := by rw [← mul_assoc, inv_mul_cancel₀ hdet₀_ne, one_mul] }
  have hrow_best (y : F) :
      ∃ r : Polynomial F, r.natDegree ≤ d ∧
        q * (Finset.univ.filter fun x : F => f (φ (x, y)) ≠ r.eval x).card ≤
          ∑ s : F, (Finset.univ.filter fun t : F =>
            f (φ (s, y) + t • v₁) ≠ (G (φ (s, y)) v₁).eval t).card := by
    obtain ⟨s₀, -, hs₀⟩ := Finset.exists_min_image (Finset.univ : Finset F)
      (fun s : F => (Finset.univ.filter fun t : F =>
        f (φ (s, y) + t • v₁) ≠ (G (φ (s, y)) v₁).eval t).card) Finset.univ_nonempty
    let r : Polynomial F := (G (φ (s₀, y)) v₁).comp (Polynomial.X - Polynomial.C s₀)
    refine ⟨r, ?_, ?_⟩
    · calc r.natDegree ≤
      (G (φ (s₀, y)) v₁).natDegree * (Polynomial.X - Polynomial.C s₀).natDegree :=
            Polynomial.natDegree_comp_le
        _ ≤ d * 1 := Nat.mul_le_mul (hG _ _) (by simp)
        _ = d := mul_one d
    · have hcard_eq :
          (Finset.univ.filter fun x : F => f (φ (x, y)) ≠ r.eval x).card =
          (Finset.univ.filter fun t : F =>
            f (φ (s₀, y) + t • v₁) ≠ (G (φ (s₀, y)) v₁).eval t).card := by
        refine Finset.card_bij (fun x _ => x - s₀) (fun x hx => ?_)
          (fun _ _ _ _ h => sub_left_inj.mp h) (fun t ht => ⟨t + s₀, ?_, by ring⟩)
        · rw [Finset.mem_filter] at hx ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have hφ : φ (s₀, y) + (x - s₀) • v₁ = φ (x, y) := by
            simp only [φ, Equiv.coe_fn_mk, sub_smul]; abel
          rw [hφ]; simpa [r, Polynomial.eval_comp] using hx.2
        · rw [Finset.mem_filter] at ht ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have hφ : φ (t + s₀, y) = φ (s₀, y) + t • v₁ := by
            simp only [φ, Equiv.coe_fn_mk, add_smul]; abel
          rw [hφ]; simpa [r, Polynomial.eval_comp] using ht.2
      rw [hcard_eq]
      calc q * (Finset.univ.filter fun t : F =>
              f (φ (s₀, y) + t • v₁) ≠ (G (φ (s₀, y)) v₁).eval t).card
          = ∑ _s : F, (Finset.univ.filter fun t : F =>
              f (φ (s₀, y) + t • v₁) ≠ (G (φ (s₀, y)) v₁).eval t).card := by
            simp [q, Finset.sum_const]
        _ ≤ _ := Finset.sum_le_sum fun s _ => hs₀ s (Finset.mem_univ s)
  have hcol_best (x : F) :
      ∃ c_p : Polynomial F, c_p.natDegree ≤ d ∧
        q * (Finset.univ.filter fun y : F => f (φ (x, y)) ≠ c_p.eval y).card ≤
          ∑ s : F, (Finset.univ.filter fun t : F =>
            f (φ (x, s) + t • v₂) ≠ (G (φ (x, s)) v₂).eval t).card := by
    obtain ⟨s₀, -, hs₀⟩ := Finset.exists_min_image (Finset.univ : Finset F)
      (fun s : F => (Finset.univ.filter fun t : F =>
        f (φ (x, s) + t • v₂) ≠ (G (φ (x, s)) v₂).eval t).card) Finset.univ_nonempty
    let c_p : Polynomial F := (G (φ (x, s₀)) v₂).comp (Polynomial.X - Polynomial.C s₀)
    refine ⟨c_p, ?_, ?_⟩
    · calc c_p.natDegree ≤
      (G (φ (x, s₀)) v₂).natDegree * (Polynomial.X - Polynomial.C s₀).natDegree :=
            Polynomial.natDegree_comp_le
        _ ≤ d * 1 := Nat.mul_le_mul (hG _ _) (by simp)
        _ = d := mul_one d
    · have hcard_eq :
          (Finset.univ.filter fun y : F => f (φ (x, y)) ≠ c_p.eval y).card =
          (Finset.univ.filter fun t : F =>
            f (φ (x, s₀) + t • v₂) ≠ (G (φ (x, s₀)) v₂).eval t).card := by
        refine Finset.card_bij (fun y _ => y - s₀) (fun y hy => ?_)
          (fun _ _ _ _ h => sub_left_inj.mp h) (fun t ht => ⟨t + s₀, ?_, by ring⟩)
        · rw [Finset.mem_filter] at hy ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have hφ : φ (x, s₀) + (y - s₀) • v₂ = φ (x, y) := by
            simp only [φ, Equiv.coe_fn_mk, sub_smul]; abel
          rw [hφ]; simpa [c_p, Polynomial.eval_comp] using hy.2
        · rw [Finset.mem_filter] at ht ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have hφ : φ (x, t + s₀) = φ (x, s₀) + t • v₂ := by
            simp only [φ, Equiv.coe_fn_mk, add_smul]; abel
          rw [hφ]; simpa [c_p, Polynomial.eval_comp] using ht.2
      rw [hcard_eq]
      calc q * (Finset.univ.filter fun t : F =>
              f (φ (x, s₀) + t • v₂) ≠ (G (φ (x, s₀)) v₂).eval t).card
          = ∑ _s : F, (Finset.univ.filter fun t : F =>
              f (φ (x, s₀) + t • v₂) ≠ (G (φ (x, s₀)) v₂).eval t).card := by
            simp [q, Finset.sum_const]
        _ ≤ _ := Finset.sum_le_sum fun s _ => hs₀ s (Finset.mem_univ s)
  choose R hR_deg hR_err using hrow_best
  choose C_poly hC_deg hC_err using hcol_best
  have hR_tot :
      q * (Finset.univ.filter fun p : F × F => f (φ p) ≠ (R p.2).eval p.1).card ≤ errDir v₁ := by
    have hsplit :
        (Finset.univ.filter fun p : F × F => f (φ p) ≠ (R p.2).eval p.1).card =
        ∑ y : F, (Finset.univ.filter fun x : F => f (φ (x, y)) ≠ (R y).eval x).card := by
      simp only [Finset.card_filter, Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [hsplit, Finset.mul_sum]
    calc ∑ y : F, q * (Finset.univ.filter fun x : F => f (φ (x, y)) ≠ (R y).eval x).card
        ≤ ∑ y : F, ∑ s : F, (Finset.univ.filter fun t : F =>
            f (φ (s, y) + t • v₁) ≠ (G (φ (s, y)) v₁).eval t).card :=
          Finset.sum_le_sum fun y _ => hR_err y
      _ = ∑ xy : F × F, (Finset.univ.filter fun t : F =>
            f (φ xy + t • v₁) ≠ (G (φ xy) v₁).eval t).card := by
          rw [Finset.sum_comm]
          exact (Fintype.sum_prod_type (fun xy : F × F =>
            (Finset.univ.filter fun t : F =>
              f (φ xy + t • v₁) ≠ (G (φ xy) v₁).eval t).card)).symm
      _ = errDir v₁ :=
          Fintype.sum_equiv φ
            (fun xy : F × F => (Finset.univ.filter fun t : F =>
              f (φ xy + t • v₁) ≠ (G (φ xy) v₁).eval t).card)
            (fun u : Fin 2 → F => (Finset.univ.filter fun t : F =>
              f (u + t • v₁) ≠ (G u v₁).eval t).card)
            (fun _ => rfl)
  have hC_tot :
      q * (Finset.univ.filter fun p : F × F => f (φ p) ≠ (C_poly p.1).eval p.2).card ≤
        errDir v₂ := by
    have hsplit :
        (Finset.univ.filter fun p : F × F => f (φ p) ≠ (C_poly p.1).eval p.2).card =
        ∑ x : F, (Finset.univ.filter fun y : F => f (φ (x, y)) ≠ (C_poly x).eval y).card := by
      simp only [Finset.card_filter, Fintype.sum_prod_type]
    rw [hsplit, Finset.mul_sum]
    calc ∑ x : F, q * (Finset.univ.filter fun y : F => f (φ (x, y)) ≠ (C_poly x).eval y).card
        ≤ ∑ x : F, ∑ s : F, (Finset.univ.filter fun t : F =>
            f (φ (x, s) + t • v₂) ≠ (G (φ (x, s)) v₂).eval t).card :=
          Finset.sum_le_sum fun x _ => hC_err x
      _ = ∑ xy : F × F, (Finset.univ.filter fun t : F =>
            f (φ xy + t • v₂) ≠ (G (φ xy) v₂).eval t).card :=
          (Fintype.sum_prod_type (fun xy : F × F =>
            (Finset.univ.filter fun t : F =>
              f (φ xy + t • v₂) ≠ (G (φ xy) v₂).eval t).card)).symm
      _ = errDir v₂ :=
          Fintype.sum_equiv φ
            (fun xy : F × F => (Finset.univ.filter fun t : F =>
              f (φ xy + t • v₂) ≠ (G (φ xy) v₂).eval t).card)
            (fun u : Fin 2 → F => (Finset.univ.filter fun t : F =>
              f (u + t • v₂) ≠ (G u v₂).eval t).card)
            (fun _ => rfl)
  let B : Finset (F × F) := Finset.univ.filter fun p => (R p.2).eval p.1 ≠ (C_poly p.1).eval p.2
  have hB_le :
      B.card ≤ (Finset.univ.filter fun p : F × F => f (φ p) ≠ (R p.2).eval p.1).card +
        (Finset.univ.filter fun p : F × F => f (φ p) ≠ (C_poly p.1).eval p.2).card := by
    calc B.card
        ≤ ((Finset.univ.filter fun p : F × F => f (φ p) ≠ (R p.2).eval p.1) ∪
            (Finset.univ.filter fun p : F × F => f (φ p) ≠ (C_poly p.1).eval p.2)).card := by
          refine Finset.card_le_card fun p hp => ?_
          have hne := (Finset.mem_filter.mp hp).2
          by_cases h1 : f (φ p) = (R p.2).eval p.1
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            h1.symm ▸ hne⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      _ ≤ _ := Finset.card_union_le _ _
  let e : ℕ := 44 * q / 100
  have hB_card_lt : B.card < (e + 1) ^ 2 := by
    have hB_real : (q : ℝ) * (B.card : ℝ) ≤ (2.01 * (2 / 21) : ℝ) * (q : ℝ) ^ 3 := by
      have hnat : q * B.card ≤ errDir v₁ + errDir v₂ :=
        (Nat.mul_le_mul_left q hB_le).trans (by rw [mul_add]; exact Nat.add_le_add hR_tot hC_tot)
      have hcast : (q : ℝ) * (B.card : ℝ) ≤ (errDir v₁ : ℝ) + (errDir v₂ : ℝ) := by
        exact_mod_cast hnat
      have hq30 : (30000 : ℝ) < (q : ℝ) := by exact_mod_cast hq_big
      have hqratio : ((q : ℝ) + 1) / (q : ℝ) ≤ 1.01 := by rw [div_le_iff₀ hq_pos]; linarith
      have h2 : (errDir v₂ : ℝ) ≤ 1.01 * (2 / 21 : ℝ) * (q : ℝ) ^ 3 := by
        calc (errDir v₂ : ℝ) ≤ ((q + 1 : ℝ) / (q : ℝ)) * linePointError f G * (q ^ 3 : ℝ) :=
              hv₂_bound
          _ ≤ 1.01 * (2 / 21 : ℝ) * (q : ℝ) ^ 3 := by
              have hnn := linePointError_nonneg f G
              have hle : ((q : ℝ) + 1) / (q : ℝ) * linePointError f G ≤ 1.01 * (2 / 21 : ℝ) :=
                mul_le_mul hqratio hδ hnn (by norm_num)
              nlinarith [pow_pos hq_pos 3]
      have h1 : (errDir v₁ : ℝ) ≤ (2 / 21 : ℝ) * (q : ℝ) ^ 3 :=
        hv₁_bound.trans (by nlinarith [pow_pos hq_pos 3])
      linarith
    have hB_le_sq : (B.card : ℝ) ≤ (2.01 * (2 / 21) : ℝ) * (q : ℝ) ^ 2 := by
      have : (q : ℝ) * (B.card : ℝ) ≤ (q : ℝ) * ((2.01 * (2 / 21) : ℝ) * (q : ℝ) ^ 2) := by
        linarith
      exact le_of_mul_le_mul_left this hq_pos
    have he_gt : (44 / 100 : ℝ) * (q : ℝ) < (e : ℝ) + 1 := by
      have : 44 * q < 100 * (e + 1) := by omega
      have hcast : ((44 * q : ℕ) : ℝ) < ((100 * (e + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr this
      push_cast at hcast; linarith
    have hsq_gt : (2.01 * (2 / 21) : ℝ) * (q : ℝ) ^ 2 < (((e + 1) ^ 2 : ℕ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast (hB_le_sq.trans_lt hsq_gt)
  have h2e2d : 2 * e + 2 * d < q := by omega
  obtain ⟨P, badRows, badCols, hP_Y, hP_X, _, hbr_card, _, hbc_card, hagreeR, hagreeC⟩ :=
    bivariate_polishchuk_spielman_subset (Finset.univ : Finset F) Finset.univ R C_poly
      (fun y _ => hR_deg y) (fun x _ => hC_deg x) B
      (fun x _ y _ hp => by by_contra hne; exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hne⟩))
      hB_card_lt (by simpa [q] using h2e2d) (by simpa [q] using h2e2d)
  let L₀ : MvPolynomial (Fin 2) F :=
    MvPolynomial.C (det₀⁻¹ * v₂ 1) * MvPolynomial.X 0 -
      MvPolynomial.C (det₀⁻¹ * v₂ 0) * MvPolynomial.X 1
  let L₁ : MvPolynomial (Fin 2) F :=
    MvPolynomial.C (det₀⁻¹ * v₁ 0) * MvPolynomial.X 1 -
      MvPolynomial.C (det₀⁻¹ * v₁ 1) * MvPolynomial.X 0
  let Lmap : Fin 2 → MvPolynomial (Fin 2) F := fun i => if i = 0 then L₀ else L₁
  let h : MvPolynomial (Fin 2) F := MvPolynomial.aeval Lmap (bivariateToMv d P)
  have h_eval (z : Fin 2 → F) :
      MvPolynomial.eval z h = P.evalEval (φ.symm z).1 (φ.symm z).2 := by
    rw [show h = MvPolynomial.aeval Lmap (bivariateToMv d P) from rfl, eval_aeval_mv,
      eval_bivariateToMv hP_Y hP_X]
    congr 1
    · change MvPolynomial.eval z L₀ = det₀⁻¹ * (z 0 * v₂ 1 - z 1 * v₂ 0)
      simp only [L₀, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      ring
    · change MvPolynomial.eval z L₁ = det₀⁻¹ * (v₁ 0 * z 1 - v₁ 1 * z 0)
      simp only [L₁, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      ring
  have h_deg2d : h.totalDegree ≤ 2 * d := by
    have hL_deg (i : Fin 2) : (Lmap i).totalDegree ≤ 1 := by
      fin_cases i
      · change L₀.totalDegree ≤ 1
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · exact (MvPolynomial.totalDegree_mul _ _).trans
            (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add])
        · exact (MvPolynomial.totalDegree_mul _ _).trans
            (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add])
      · change L₁.totalDegree ≤ 1
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · exact (MvPolynomial.totalDegree_mul _ _).trans
            (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add])
        · exact (MvPolynomial.totalDegree_mul _ _).trans
            (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add])
    exact (totalDegree_aeval_linear_le Lmap hL_deg _).trans (totalDegree_bivariateToMv_le P)
  have hcoarse : pointError f (fun z => MvPolynomial.eval z h) ≤ 2 / 5 := by
    have hcard_eq :
        (Finset.univ.filter fun z : Fin 2 → F => f z ≠ MvPolynomial.eval z h).card =
        (Finset.univ.filter fun p : F × F => f (φ p) ≠ P.evalEval p.1 p.2).card := by
      refine Finset.card_bij (fun z _ => φ.symm z) (fun z hz => ?_)
        (fun _ _ _ _ heq => φ.symm.injective heq)
        (fun p hp => ⟨φ p, ?_, φ.symm_apply_apply p⟩)
      · rw [Finset.mem_filter] at hz ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa [φ.apply_symm_apply, h_eval] using hz.2
      · rw [Finset.mem_filter] at hp ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa [h_eval, φ.symm_apply_apply] using hp.2
    have hcard_le :
        (Finset.univ.filter fun p : F × F => f (φ p) ≠ P.evalEval p.1 p.2).card ≤
        (Finset.univ.filter fun p : F × F => f (φ p) ≠ (R p.2).eval p.1).card +
          (Finset.univ.filter fun p : F × F => f (φ p) ≠ (C_poly p.1).eval p.2).card +
          e * e := by
      have hsub :
          (Finset.univ.filter fun p : F × F => f (φ p) ≠ P.evalEval p.1 p.2) ⊆
            (Finset.univ.filter fun p : F × F => f (φ p) ≠ (R p.2).eval p.1) ∪
            (Finset.univ.filter fun p : F × F => f (φ p) ≠ (C_poly p.1).eval p.2) ∪
            (badCols ×ˢ badRows) := by
        intro ⟨x, y⟩ hp
        have hne : f (φ (x, y)) ≠ P.evalEval x y := (Finset.mem_filter.mp hp).2
        by_cases hy : y ∈ badRows
        · by_cases hx : x ∈ badCols
          · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hx, hy⟩)
          · refine Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩))
            rwa [← hagreeC x (Finset.mem_univ _) hx y]
        · refine Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩))
          rwa [← hagreeR y (Finset.mem_univ _) hy x]
      calc _ ≤ _ := Finset.card_le_card hsub
        _ ≤ ((Finset.univ.filter fun p : F × F => f (φ p) ≠ (R p.2).eval p.1) ∪
              (Finset.univ.filter fun p : F × F => f (φ p) ≠ (C_poly p.1).eval p.2)).card +
              (badCols ×ˢ badRows).card := Finset.card_union_le _ _
        _ ≤ _ := Nat.add_le_add (Finset.card_union_le _ _) (by
              rw [Finset.card_product]
              exact Nat.mul_le_mul hbc_card hbr_card)
    have hR_real :
        ((Finset.univ.filter fun p : F × F => f (φ p) ≠ (R p.2).eval p.1).card : ℝ) ≤
        (2 / 21 : ℝ) * (q : ℝ) ^ 2 := by
      have h1 : (q : ℝ) * ((Finset.univ.filter fun p : F × F =>
            f (φ p) ≠ (R p.2).eval p.1).card : ℝ) ≤
          (2 / 21 : ℝ) * (q : ℝ) ^ 3 := by
        have hc : (q : ℝ) * ((Finset.univ.filter fun p : F × F =>
              f (φ p) ≠ (R p.2).eval p.1).card : ℝ) ≤
            (errDir v₁ : ℝ) := by exact_mod_cast hR_tot
        exact hc.trans (hv₁_bound.trans (by nlinarith [pow_pos hq_pos 3]))
      have : (q : ℝ) * ((Finset.univ.filter fun p : F × F =>
            f (φ p) ≠ (R p.2).eval p.1).card : ℝ) ≤
          (q : ℝ) * ((2 / 21 : ℝ) * (q : ℝ) ^ 2) := by linarith
      exact le_of_mul_le_mul_left this hq_pos
    have hC_real :
        ((Finset.univ.filter fun p : F × F => f (φ p) ≠ (C_poly p.1).eval p.2).card : ℝ) ≤
        1.01 * (2 / 21 : ℝ) * (q : ℝ) ^ 2 := by
      have hq30 : (30000 : ℝ) < (q : ℝ) := by exact_mod_cast hq_big
      have hqratio : ((q : ℝ) + 1) / (q : ℝ) ≤ 1.01 := by rw [div_le_iff₀ hq_pos]; linarith
      have h1 : (q : ℝ) * ((Finset.univ.filter fun p : F × F =>
            f (φ p) ≠ (C_poly p.1).eval p.2).card : ℝ) ≤
          1.01 * (2 / 21 : ℝ) * (q : ℝ) ^ 3 := by
        have hc : (q : ℝ) * ((Finset.univ.filter fun p : F × F =>
              f (φ p) ≠ (C_poly p.1).eval p.2).card : ℝ) ≤
            (errDir v₂ : ℝ) := by exact_mod_cast hC_tot
        have hnn := linePointError_nonneg f G
        have hle : ((q : ℝ) + 1) / (q : ℝ) * linePointError f G ≤ 1.01 * (2 / 21 : ℝ) :=
          mul_le_mul hqratio hδ hnn (by norm_num)
        exact hc.trans (hv₂_bound.trans (by nlinarith [pow_pos hq_pos 3]))
      have : (q : ℝ) * ((Finset.univ.filter fun p : F × F =>
            f (φ p) ≠ (C_poly p.1).eval p.2).card : ℝ) ≤
          (q : ℝ) * (1.01 * (2 / 21 : ℝ) * (q : ℝ) ^ 2) := by linarith
      exact le_of_mul_le_mul_left this hq_pos
    have he_le : (e : ℝ) ≤ (44 / 100 : ℝ) * (q : ℝ) := by
      have : 100 * e ≤ 44 * q := by omega
      have hcast : ((100 * e : ℕ) : ℝ) ≤ ((44 * q : ℕ) : ℝ) := Nat.cast_le.mpr this
      push_cast at hcast; linarith
    rw [pointError_eq_card_div]
    rw [hcard_eq, div_le_iff₀ (by positivity)]
    have hc : ((Finset.univ.filter fun p : F × F => f (φ p) ≠ P.evalEval p.1 p.2).card : ℝ) ≤
        ((Finset.univ.filter fun p : F × F => f (φ p) ≠ (R p.2).eval p.1).card : ℝ) +
          ((Finset.univ.filter fun p : F × F => f (φ p) ≠ (C_poly p.1).eval p.2).card : ℝ) +
          (e : ℝ) * (e : ℝ) := by exact_mod_cast hcard_le
    nlinarith [sq_nonneg ((e : ℝ) - (44 / 100 : ℝ) * (q : ℝ))]
  have h_deg_d : h.totalDegree ≤ d :=
    totalDegree_le_of_close_to_line_table (by norm_num) f G hG h h_deg2d
      (by linarith) (by omega)
  exact ⟨h, h_deg_d, chebyshev_bootstrap_error (by norm_num) f G hG h h_deg_d
    (by linarith) (by omega) (by omega)⟩

end Papers.arxiv_2403_02543
