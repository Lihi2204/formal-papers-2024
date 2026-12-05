module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kreuzer, Florian Walsh, "Computing
   the unit group of a commutative finite $\mathbb{Z}$-algebra", arXiv:2405.07002,
   https://arxiv.org/abs/2405.07002v2, DOI: https://doi.org/10.46298/jgcc.2024.16.1.13875.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
public import PaperLib.RingTheory.Ideal.Colon
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Mathlib.RingTheory.Nilpotent.Basic
public import Papers.arxiv_2405_07002.ExponentLattice
public import Papers.arxiv_2405_07002.NilradicalUnits
public import Papers.arxiv_2405_07002.Preliminaries
public import Papers.arxiv_2405_07002.UnitStructure
public import TauCeti.RingTheory.Idempotents.Primitive.Basic
public import TauCeti.RingTheory.IntegralOrder.Basic

import PaperLib.RingTheory.Huber.Kaehler
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FinCases

/-!
# Counterexamples for Refined Statements (`arXiv:2405.07002`)

Formalizes six counterexamples on genuine carriers satisfying every standing and local hypothesis
of Martin Kreuzer and Florian Walsh, *Computing the unit group of a commutative finite
$\mathbb{Z}$-algebra* (`arXiv:2405.07002`), demonstrating why the refined formulations adopted in
this formalization are necessary.

## Main declarations

* **Counterexample 1** (`\label{prop:gb_lcm}`, `\label{alg:exp_lattice_z-algebra}`):
  `gbLcmCounterexampleIdeal`, `gbLcmCounterexampleBasis`,
  `gbLcmCounterexample_finite`, `gbLcmCounterexample_inter_int`,
  `gbLcmCounterexample_minimalStrongGroebnerBasis`, `gbLcmCounterexample_leadingCoeffLcm`,
  `gbLcmCounterexample_not_colon_inf_sup`, `gbLcmCounterexample_not_rat_eq_colon`,
  `gbLcmCounterexample_expLattice_split_fails`.
* **Counterexample 2** (`\label{prop:hensel_lifting}`, `\label{alg:exp_lattice_z-algebra}`):
  `henselCounterexampleIdeal`, `henselCounterexample_finite`,
  `henselCounterexample_inter_int`, `henselCounterexample_witness_not_unique`,
  `henselCounterexample_lifting_fails`.
* **Counterexample 3** (`\label{alg:unit_group_order}`):
  `orderAlgoCounterexample`, `orderAlgoCounterexample_isOrder`,
  `orderAlgoIdempotents`, `orderAlgoCounterexample_idempotents`,
  `orderAlgoCounterexample_glue_fails`.
* **Counterexample 4** (`\label{lemma:reduction_to_torsion_free}`):
  `reductionToTorsionFree_counterexample`.
* **Counterexample 5** (`\label{lemma:rad_Macaulay}`):
  `radMacaulayCounterexampleIdeal`, `radMacaulayCounterexample_finite`,
  `radMacaulayCounterexample_macaulayOrderIdeal`, `radMacaulayCounterexample_nilradical`,
  `radMacaulayCounterexample_not_generated`.
* **Counterexample 6** (`\label{corollary:type}`):
  `typeCorollaryCounterexampleIdeal`, `typeCorollaryCounterexample_finite`,
  `typeCorollaryCounterexample_rank_discrepancy`.

## Source correspondence

* `unit_group_paper.tex` (`arXiv:2405.07002`):
  * Proposition (`\label{prop:gb_lcm}`, lines 350–361) and Algorithm
    (`\label{alg:exp_lattice_z-algebra}`, lines 469–476): Counterexample 1.
  * Proposition (`\label{prop:hensel_lifting}`, lines 393–415) and Algorithm
    (`\label{alg:exp_lattice_z-algebra}`, lines 484–493): Counterexample 2.
  * Algorithm (`\label{alg:unit_group_order}`, lines 697–707): Counterexample 3.
  * Lemma (`\label{lemma:reduction_to_torsion_free}`, lines 888–893): Counterexample 4.
  * Lemma (`\label{lemma:rad_Macaulay}`, lines 1087–1103): Counterexample 5.
  * Corollary (`\label{corollary:type}`, lines 1139–1152): Counterexample 6.

## Formalization notes

Documents and formally verifies all six statement discrepancies in `arXiv:2405.07002` listed in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2405_07002

open MvPolynomial
open scoped MonomialOrder TensorProduct

/-! ### Shared helpers for linear-truncation quotients -/

private abbrev P2 := MvPolynomial (Fin 2) ℤ
private abbrev P1 := MvPolynomial (Fin 1) ℤ

private lemma sub_linear_mem_of_quad {I : Ideal P2}
    (hx2 : (X 0 : P2) ^ 2 ∈ I) (hxy : (X 0 * X 1 : P2) ∈ I) (hy2 : (X 1 : P2) ^ 2 ∈ I) (f : P2) :
    f - (C (f.coeff 0) + C (f.coeff (Finsupp.single 0 1)) * X 0 +
      C (f.coeff (Finsupp.single 1 1)) * X 1) ∈ I := by
  have h10 : (Finsupp.single (0 : Fin 2) 1) ≠ 0 := by simp
  have h11 : (Finsupp.single (1 : Fin 2) 1) ≠ 0 := by simp
  have hlin : ∀ p : P2, ∃ a b c : ℤ, p - (C a + C b * X 0 + C c * X 1) ∈ I ∧
      p.coeff 0 = a ∧ p.coeff (Finsupp.single 0 1) = b ∧ p.coeff (Finsupp.single 1 1) = c := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
      refine ⟨r, 0, 0, by simp, by rw [coeff_C]; simp, ?_, ?_⟩
      · rw [coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm h10)]
      · rw [coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm h11)]
    | add p q ihp ihq =>
      rcases ihp with ⟨a1, b1, c1, hp, ha1, hb1, hc1⟩
      rcases ihq with ⟨a2, b2, c2, hq, ha2, hb2, hc2⟩
      refine ⟨a1 + a2, b1 + b2, c1 + c2, ?_,
        by rw [AddMonoidAlgebra.coeff_add]; simp [ha1, ha2],
        by rw [AddMonoidAlgebra.coeff_add]; simp [hb1, hb2],
        by rw [AddMonoidAlgebra.coeff_add]; simp [hc1, hc2]⟩
      have heq : p + q - (C (a1 + a2) + C (b1 + b2) * X 0 + C (c1 + c2) * X 1) =
          (p - (C a1 + C b1 * X 0 + C c1 * X 1)) + (q - (C a2 + C b2 * X 0 + C c2 * X 1)) := by
        simp only [map_add]; ring
      rw [heq]; exact I.add_mem hp hq
    | mul_X p i ih =>
      rcases ih with ⟨a, b, c, hp, ha, _, _⟩
      fin_cases i
      · refine ⟨0, a, 0, ?_, ?_, ?_, ?_⟩
        · change p * X 0 - (C 0 + C a * X 0 + C 0 * X 1) ∈ I
          have heq : p * X 0 - (C 0 + C a * X 0 + C 0 * X 1) =
              (p - (C a + C b * X 0 + C c * X 1)) * X 0 + C b * X 0 ^ 2 + C c * (X 0 * X 1) := by
            simp only [map_zero]; ring
          rw [heq]
          exact I.add_mem (I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ hx2))
            (I.mul_mem_left _ hxy)
        · change (p * X 0).coeff 0 = 0; simp [coeff_mul_X']
        · change (p * X 0).coeff (Finsupp.single 0 1) = a; simp [coeff_mul_X', ha]
        · change (p * X 0).coeff (Finsupp.single 1 1) = 0; simp [coeff_mul_X']
      · refine ⟨0, 0, a, ?_, ?_, ?_, ?_⟩
        · change p * X 1 - (C 0 + C 0 * X 0 + C a * X 1) ∈ I
          have heq : p * X 1 - (C 0 + C 0 * X 0 + C a * X 1) =
              (p - (C a + C b * X 0 + C c * X 1)) * X 1 + C b * (X 0 * X 1) + C c * X 1 ^ 2 := by
            simp only [map_zero]; ring
          rw [heq]
          exact I.add_mem (I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ hxy))
            (I.mul_mem_left _ hy2)
        · change (p * X 1).coeff 0 = 0; simp [coeff_mul_X']
        · change (p * X 1).coeff (Finsupp.single 0 1) = 0; simp [coeff_mul_X']
        · change (p * X 1).coeff (Finsupp.single 1 1) = a; simp [coeff_mul_X', ha]
  rcases hlin f with ⟨a, b, c, hf, ha, hb, hc⟩
  rwa [ha, hb, hc]

private lemma finite_quotient_of_quad {I : Ideal P2}
    (hx2 : (X 0 : P2) ^ 2 ∈ I) (hxy : (X 0 * X 1 : P2) ∈ I) (hy2 : (X 1 : P2) ^ 2 ∈ I) :
    Module.Finite ℤ (P2 ⧸ I) := by
  classical
  refine Module.Finite.of_fg_top
    ⟨{Ideal.Quotient.mk I 1, Ideal.Quotient.mk I (X 0), Ideal.Quotient.mk I (X 1)}, ?_⟩
  rw [eq_top_iff]; intro q _
  rcases Ideal.Quotient.mk_surjective q with ⟨f, rfl⟩
  have hmk : Ideal.Quotient.mk I f =
      f.coeff 0 • Ideal.Quotient.mk I 1 +
      f.coeff (Finsupp.single 0 1) • Ideal.Quotient.mk I (X 0) +
      f.coeff (Finsupp.single 1 1) • Ideal.Quotient.mk I (X 1) := by
    rw [← sub_eq_zero]
    simpa [map_sub, map_add, map_mul, zsmul_eq_mul] using
      Ideal.Quotient.eq_zero_iff_mem.mpr (sub_linear_mem_of_quad hx2 hxy hy2 f)
  rw [hmk]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-! ### Counterexample 1: Strong Gröbner basis LCM splitting (`prop:gb_lcm`) -/

section Counterexample1

/-- The ideal `I = ⟨x^2, x*y, 2x + y, 2y, y^2⟩ ⊆ ℤ[x, y]`. -/
noncomputable def gbLcmCounterexampleIdeal : Ideal (MvPolynomial (Fin 2) ℤ) :=
  Ideal.span {X 0 ^ 2, X 0 * X 1, C 2 * X 0 + X 1, C 2 * X 1, X 1 ^ 2}

/-- The five-element minimal strong `lex`-Gröbner basis of `gbLcmCounterexampleIdeal`. -/
noncomputable def gbLcmCounterexampleBasis : Finset (MvPolynomial (Fin 2) ℤ) :=
  {X 0 ^ 2, X 0 * X 1, C 2 * X 0 + X 1, C 2 * X 1, X 1 ^ 2}

/-- `ℤ[x, y] / gbLcmCounterexampleIdeal` is a finite `ℤ`-algebra. -/
theorem gbLcmCounterexample_finite :
    Module.Finite ℤ (MvPolynomial (Fin 2) ℤ ⧸ gbLcmCounterexampleIdeal) :=
  finite_quotient_of_quad (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    (Ideal.subset_span (by simp))

private lemma gbLcm_mem_iff_linear (a b c : ℤ) :
    C a + C b * (X 0 : P2) + C c * X 1 ∈ gbLcmCounterexampleIdeal ↔
      a = 0 ∧ (4 : ℤ) ∣ (b + 2 * c) := by
  let _ : Module ℤᵐᵒᵖ (ZMod 4) := TrivSqZeroExt.symmOpModule ℤ (ZMod 4)
  have _ : IsCentralScalar ℤ (ZMod 4) := TrivSqZeroExt.isCentralScalar_symmOpModule ℤ (ZMod 4)
  let ev : P2 →+* TrivSqZeroExt ℤ (ZMod 4) :=
    MvPolynomial.eval₂Hom (TrivSqZeroExt.inlHom ℤ (ZMod 4))
      (fun i : Fin 2 ↦ if i = 0 then TrivSqZeroExt.inr (1 : ZMod 4) else TrivSqZeroExt.inr 2)
  have hevC : ∀ n : ℤ, ev (C n) = TrivSqZeroExt.inl n := fun n ↦
    eval₂Hom_C (TrivSqZeroExt.inlHom ℤ (ZMod 4)) _ n
  have hevX0 : ev (X 0) = TrivSqZeroExt.inr (1 : ZMod 4) := by simp [ev]
  have hevX1 : ev (X 1) = TrivSqZeroExt.inr (2 : ZMod 4) := by simp [ev]
  have hker : gbLcmCounterexampleIdeal ≤ RingHom.ker ev := by
    rw [gbLcmCounterexampleIdeal, Ideal.span_le]; rintro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · apply TrivSqZeroExt.ext <;> simp [ev, sq]
    · apply TrivSqZeroExt.ext <;> simp [ev]
    · rw [map_add, map_mul, hevC, hevX0, hevX1]
      apply TrivSqZeroExt.ext
      · simp
      · simpa [zsmul_eq_mul] using (by decide : (2 : ZMod 4) + 2 = 0)
    · rw [map_mul, hevC, hevX1]
      apply TrivSqZeroExt.ext
      · simp
      · simpa [zsmul_eq_mul] using (by decide : (2 : ZMod 4) * 2 = 0)
    · apply TrivSqZeroExt.ext <;> simp [ev, sq]
  constructor
  · intro hmem
    have hev : ev (C a + C b * X 0 + C c * X 1) = 0 := hker hmem
    rw [map_add, map_add, map_mul, map_mul, hevC, hevC, hevC, hevX0, hevX1] at hev
    have hfst : a = 0 := by simpa using congrArg TrivSqZeroExt.fst hev
    have hsnd : ((b + 2 * c : ℤ) : ZMod 4) = 0 := by
      have h2 := congrArg TrivSqZeroExt.snd hev
      simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_zero, TrivSqZeroExt.fst_inr,
        TrivSqZeroExt.snd_inr, MulOpposite.op_zero, zero_smul, add_zero, zero_add,
        zsmul_eq_mul, mul_one] at h2
      simpa [Int.cast_add, Int.cast_mul, mul_comm] using h2
    exact ⟨hfst, (ZMod.intCast_zmod_eq_zero_iff_dvd (b + 2 * c) 4).mp hsnd⟩
  · rintro ⟨rfl, ⟨k, hk⟩⟩
    have hlin : C 0 + C b * (X 0 : P2) + C c * X 1 =
        C (2 * k - c) * (C 2 * X 0 + X 1) + C (c - k) * (C 2 * X 1) := by
      have hb : b = 4 * k - 2 * c := by omega
      rw [hb]; simp only [map_zero, zero_add, map_sub, map_mul, map_ofNat]; ring
    rw [hlin]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

/-- `gbLcmCounterexampleIdeal ∩ ℤ = {0}`. -/
theorem gbLcmCounterexample_inter_int :
    gbLcmCounterexampleIdeal.comap (C : ℤ →+* MvPolynomial (Fin 2) ℤ) = ⊥ := by
  rw [eq_bot_iff]; intro a ha
  exact (gbLcm_mem_iff_linear a 0 0).mp (by simpa using Ideal.mem_comap.mp ha) |>.1

private lemma lex_single1_lt_single0 :
    Finsupp.single (1 : Fin 2) 1 ≺[MonomialOrder.lex] Finsupp.single (0 : Fin 2) 1 := by
  rw [MonomialOrder.lex_lt_iff]
  exact ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), by simp⟩

private lemma gbLcm_deg_x2 :
    MonomialOrder.lex.degree ((X 0 : P2) ^ 2) = Finsupp.single 0 2 ∧
      MonomialOrder.lex.leadingCoeff ((X 0 : P2) ^ 2) = 1 := by
  rw [X_pow_eq_monomial, MonomialOrder.degree_monomial, MonomialOrder.leadingCoeff_monomial]; simp

private lemma gbLcm_deg_xy :
    MonomialOrder.lex.degree ((X 0 * X 1 : P2)) = Finsupp.single 0 1 + Finsupp.single 1 1 ∧
      MonomialOrder.lex.leadingCoeff ((X 0 * X 1 : P2)) = 1 := by
  have heq : (X 0 * X 1 : P2) = monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [X, X, monomial_mul_monomial, mul_one]
  rw [heq, MonomialOrder.degree_monomial, MonomialOrder.leadingCoeff_monomial]; simp

private lemma gbLcm_deg_2x_add_y :
    MonomialOrder.lex.degree (C 2 * (X 0 : P2) + X 1) = Finsupp.single 0 1 ∧
      MonomialOrder.lex.leadingCoeff (C 2 * (X 0 : P2) + X 1) = 2 := by
  have hlt : MonomialOrder.lex.degree (X 1 : P2) ≺[MonomialOrder.lex]
      MonomialOrder.lex.degree (C 2 * (X 0 : P2)) := by
    rw [C_mul_X_eq_monomial, MonomialOrder.degree_monomial, MonomialOrder.degree_X]
    simpa using lex_single1_lt_single0
  rw [MonomialOrder.degree_add_of_lt hlt, MonomialOrder.leadingCoeff_add_of_lt hlt,
    C_mul_X_eq_monomial, MonomialOrder.degree_monomial, MonomialOrder.leadingCoeff_monomial]
  simp

private lemma gbLcm_deg_2y :
    MonomialOrder.lex.degree (C 2 * (X 1 : P2)) = Finsupp.single 1 1 ∧
      MonomialOrder.lex.leadingCoeff (C 2 * (X 1 : P2)) = 2 := by
  rw [C_mul_X_eq_monomial, MonomialOrder.degree_monomial, MonomialOrder.leadingCoeff_monomial]
  simp

private lemma gbLcm_deg_y2 :
    MonomialOrder.lex.degree ((X 1 : P2) ^ 2) = Finsupp.single 1 2 ∧
      MonomialOrder.lex.leadingCoeff ((X 1 : P2) ^ 2) = 1 := by
  rw [X_pow_eq_monomial, MonomialOrder.degree_monomial, MonomialOrder.leadingCoeff_monomial]; simp

/-- `gbLcmCounterexampleBasis` is a minimal strong `lex`-Gröbner basis of
`gbLcmCounterexampleIdeal`. -/
theorem gbLcmCounterexample_minimalStrongGroebnerBasis :
    IsMinimalStrongGroebnerBasis MonomialOrder.lex
      (gbLcmCounterexampleBasis : Set (MvPolynomial (Fin 2) ℤ)) gbLcmCounterexampleIdeal := by
  rw [isMinimalStrongGroebnerBasis_iff, isStrongGroebnerBasis_iff]
  have hsub : (gbLcmCounterexampleBasis : Set P2) ⊆ gbLcmCounterexampleIdeal := by
    intro g hg
    simp only [gbLcmCounterexampleBasis, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact Ideal.subset_span (by simp)
  have hne0 : ∀ g ∈ gbLcmCounterexampleBasis, g ≠ 0 := by
    intro g hg
    simp only [gbLcmCounterexampleBasis, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact MonomialOrder.leadingCoeff_ne_zero_iff.mp (by rw [gbLcm_deg_x2.2]; decide)
    · exact MonomialOrder.leadingCoeff_ne_zero_iff.mp (by rw [gbLcm_deg_xy.2]; decide)
    · exact MonomialOrder.leadingCoeff_ne_zero_iff.mp (by rw [gbLcm_deg_2x_add_y.2]; decide)
    · exact MonomialOrder.leadingCoeff_ne_zero_iff.mp (by rw [gbLcm_deg_2y.2]; decide)
    · exact MonomialOrder.leadingCoeff_ne_zero_iff.mp (by rw [gbLcm_deg_y2.2]; decide)
  refine ⟨⟨hsub, fun f hfI hf0 ↦ ?_⟩, fun h0 ↦ hne0 0 h0 rfl, ?_⟩
  · set d := MonomialOrder.lex.degree f with hd_def
    by_cases hd0 : 2 ≤ d 0
    · exact ⟨X 0 ^ 2, by simp [gbLcmCounterexampleBasis],
        hne0 _ (by simp [gbLcmCounterexampleBasis]),
        by rw [gbLcm_deg_x2.1, Finsupp.single_le_iff]; exact hd0,
        by rw [gbLcm_deg_x2.2]; exact one_dvd _⟩
    · by_cases hd1 : 2 ≤ d 1
      · exact ⟨X 1 ^ 2, by simp [gbLcmCounterexampleBasis],
          hne0 _ (by simp [gbLcmCounterexampleBasis]),
          by rw [gbLcm_deg_y2.1, Finsupp.single_le_iff]; exact hd1,
          by rw [gbLcm_deg_y2.2]; exact one_dvd _⟩
      · by_cases hxy : 1 ≤ d 0 ∧ 1 ≤ d 1
        · exact ⟨X 0 * X 1, by simp [gbLcmCounterexampleBasis],
            hne0 _ (by simp [gbLcmCounterexampleBasis]),
            by rw [gbLcm_deg_xy.1]; intro i; fin_cases i <;> simp [hxy.1, hxy.2],
            by rw [gbLcm_deg_xy.2]; exact one_dvd _⟩
        · have hlin_mem : C (f.coeff 0) + C (f.coeff (Finsupp.single 0 1)) * X 0 +
              C (f.coeff (Finsupp.single 1 1)) * X 1 ∈ gbLcmCounterexampleIdeal := by
            have hrem := sub_linear_mem_of_quad
              (Ideal.subset_span (by simp) : (X 0 : P2) ^ 2 ∈ gbLcmCounterexampleIdeal)
              (Ideal.subset_span (by simp) : (X 0 * X 1 : P2) ∈ gbLcmCounterexampleIdeal)
              (Ideal.subset_span (by simp) : (X 1 : P2) ^ 2 ∈ gbLcmCounterexampleIdeal) f
            simpa using Ideal.sub_mem gbLcmCounterexampleIdeal hfI hrem
          obtain ⟨hc0, h4dvd⟩ := (gbLcm_mem_iff_linear _ _ _).mp hlin_mem
          have hd_eq : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
            ext i; fin_cases i <;> simp
          interval_cases hd0' : d 0 <;> interval_cases hd1' : d 1
          · have hd00 : MonomialOrder.lex.degree f = 0 := by rw [← hd_def, hd_eq]; simp
            exact absurd ((MonomialOrder.leadingCoeff_eq_zero_iff (m := MonomialOrder.lex)).mp
              (by rw [MonomialOrder.leadingCoeff, hd00, hc0])) hf0
          · have hdy : MonomialOrder.lex.degree f = Finsupp.single 1 1 := by
              rw [← hd_def, hd_eq]; simp
            have hbx0 : f.coeff (Finsupp.single 0 1) = 0 := by
              apply MonomialOrder.coeff_eq_zero_of_lt (m := MonomialOrder.lex)
              rw [hdy]; exact lex_single1_lt_single0
            rw [hbx0, zero_add] at h4dvd
            rcases h4dvd with ⟨k, hk⟩
            refine ⟨C 2 * X 1, by simp [gbLcmCounterexampleBasis],
              hne0 _ (by simp [gbLcmCounterexampleBasis]),
              by rw [gbLcm_deg_2y.1, hd_def, hdy], ?_⟩
            rw [gbLcm_deg_2y.2, MonomialOrder.leadingCoeff, hdy]; exact ⟨k, by omega⟩
          · have hdx : MonomialOrder.lex.degree f = Finsupp.single 0 1 := by
              rw [← hd_def, hd_eq]; simp
            rcases h4dvd with ⟨k, hk⟩
            refine ⟨C 2 * X 0 + X 1, by simp [gbLcmCounterexampleBasis],
              hne0 _ (by simp [gbLcmCounterexampleBasis]),
              by rw [gbLcm_deg_2x_add_y.1, hd_def, hdx], ?_⟩
            rw [gbLcm_deg_2x_add_y.2, MonomialOrder.leadingCoeff, hdx]
            exact ⟨2 * k - f.coeff (Finsupp.single 1 1), by omega⟩
          · exact absurd ⟨by omega, by omega⟩ hxy
  · intro g1 hg1 g2 hg2 hdeg hlc
    simp only [gbLcmCounterexampleBasis, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton] at hg1 hg2
    rcases hg1 with rfl | rfl | rfl | rfl | rfl <;>
      rcases hg2 with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | (simp only [gbLcm_deg_x2.1, gbLcm_deg_xy.1, gbLcm_deg_2x_add_y.1, gbLcm_deg_2y.1,
          gbLcm_deg_y2.1, gbLcm_deg_x2.2, gbLcm_deg_xy.2, gbLcm_deg_2x_add_y.2,
          gbLcm_deg_2y.2, gbLcm_deg_y2.2] at hdeg hlc
         have h0 := hdeg 0; have h1 := hdeg 1; simp at h0 h1
         first | done | omega)

/-- The LCM of the leading coefficients of `gbLcmCounterexampleBasis` is `2`. -/
theorem gbLcmCounterexample_leadingCoeffLcm :
    leadingCoeffLcm MonomialOrder.lex gbLcmCounterexampleBasis = 2 := by
  rw [leadingCoeffLcm_def, gbLcmCounterexampleBasis]
  simp only [Finset.lcm_insert, Finset.lcm_singleton, gbLcm_deg_x2.2, gbLcm_deg_xy.2,
    gbLcm_deg_2x_add_y.2, gbLcm_deg_2y.2, gbLcm_deg_y2.2]
  decide

/-- Counterexample to `(a)` of `\label{prop:gb_lcm}`: `2x ∈ (I : ⟨2⟩) ∩ (I + ⟨2⟩)` yet `2x ∉ I`. -/
theorem gbLcmCounterexample_not_colon_inf_sup :
    C 2 * X 0 ∈
        gbLcmCounterexampleIdeal.colon
          ((Ideal.span {C (2 : ℤ)} : Ideal (MvPolynomial (Fin 2) ℤ)) : Set _) ⊓
        (gbLcmCounterexampleIdeal ⊔ Ideal.span {C (2 : ℤ)}) ∧
      C 2 * X 0 ∉ gbLcmCounterexampleIdeal := by
  refine ⟨⟨?_, Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨X 0, rfl⟩)⟩, ?_⟩
  · change C 2 * (X 0 : P2) ∈ gbLcmCounterexampleIdeal.colon
      ((Ideal.span {C (2 : ℤ)} : Ideal P2) : Set P2)
    rw [Ideal.colon_span, Submodule.mem_colon_singleton, smul_eq_mul]
    have heq : C (2 : ℤ) * (C 2 * (X 0 : P2)) = C 0 + C 4 * X 0 + C 0 * X 1 := by
      simp [map_ofNat]; ring
    rw [mul_comm, heq]
    exact (gbLcm_mem_iff_linear 0 4 0).mpr ⟨rfl, by decide⟩
  · intro hmem
    have h4 := (gbLcm_mem_iff_linear 0 2 0).mp (by simpa using hmem) |>.2
    norm_num at h4

/-- Counterexample to `(b)` of `\label{prop:gb_lcm}`: `x ∈ Iℚ[x, y] ∩ ℤ[x, y]` yet
`x ∉ (I : ⟨2⟩)`. -/
theorem gbLcmCounterexample_not_rat_eq_colon :
    (X 0 : MvPolynomial (Fin 2) ℤ) ∈
        Ideal.comap (ratMap 2) (gbLcmCounterexampleIdeal.map (ratMap 2)) ∧
      (X 0 : MvPolynomial (Fin 2) ℤ) ∉
        gbLcmCounterexampleIdeal.colon
          ((Ideal.span {C (2 : ℤ)} : Ideal (MvPolynomial (Fin 2) ℤ)) : Set _) := by
  refine ⟨(ideal_rat_extension_comap_eq_torsion _ _).mpr ⟨4, by decide, ?_⟩, fun hmem ↦ ?_⟩
  · exact (gbLcm_mem_iff_linear 0 4 0).mpr ⟨rfl, by decide⟩ |> fun h ↦ by simpa using h
  · rw [Ideal.colon_span, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at hmem
    exact gbLcmCounterexample_not_colon_inf_sup.2 hmem

/-- Counterexample to lines 469–476 of `\label{alg:exp_lattice_z-algebra}`: for `u = 1 + 2x̄`,
`![1]` belongs to both the rational base-change exponent lattice and the exponent lattice modulo
`I + ⟨2⟩`, yet does not belong to `exponentLattice ![u]`. -/
theorem gbLcmCounterexample_expLattice_split_fails :
    ∃ u : (MvPolynomial (Fin 2) ℤ ⧸ gbLcmCounterexampleIdeal)ˣ,
      (u : MvPolynomial (Fin 2) ℤ ⧸ gbLcmCounterexampleIdeal) =
        1 + Ideal.Quotient.mk gbLcmCounterexampleIdeal (C 2 * X 0) ∧
      (fun _ : Fin 1 ↦ (1 : ℤ)) ∈
        exponentLattice (R := ℚ ⊗[ℤ] (MvPolynomial (Fin 2) ℤ ⧸ gbLcmCounterexampleIdeal))
          (Units.map (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)
            (B := MvPolynomial (Fin 2) ℤ ⧸ gbLcmCounterexampleIdeal)).toRingHom.toMonoidHom
              ∘ ![u]) ∧
      (fun _ : Fin 1 ↦ (1 : ℤ)) ∈
        exponentLattice (R := MvPolynomial (Fin 2) ℤ ⧸
            (gbLcmCounterexampleIdeal ⊔ Ideal.span {C (2 : ℤ)}))
          (Units.map (Ideal.Quotient.factor (le_sup_left : gbLcmCounterexampleIdeal ≤
            gbLcmCounterexampleIdeal ⊔ Ideal.span {C (2 : ℤ)})).toMonoidHom ∘ ![u]) ∧
      (fun _ : Fin 1 ↦ (1 : ℤ)) ∉ exponentLattice ![u] := by
  have hnil : IsNilpotent (Ideal.Quotient.mk gbLcmCounterexampleIdeal (C 2 * X 0)) := by
    refine ⟨2, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    have heq : (C 2 * (X 0 : P2)) ^ 2 = C 4 * X 0 ^ 2 := by simp [map_ofNat]; ring
    rw [heq]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  refine ⟨oneAddNilpotentUnit _ hnil, oneAddNilpotentUnit_coe _ hnil, ?_, ?_, ?_⟩
  · rw [rat_baseChange_exponentLattice, mem_exponentLattice_iff]
    apply Units.ext
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, zpow_one,
      Function.comp_apply, Matrix.cons_val_zero, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, oneAddNilpotentUnit_coe, map_add, map_one, Ideal.Quotient.factor_mk,
      Units.val_one, add_eq_left, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_left _ _ gbLcmCounterexample_not_rat_eq_colon.1
  · rw [mem_exponentLattice_iff]
    apply Units.ext
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, zpow_one,
      Function.comp_apply, Matrix.cons_val_zero, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, oneAddNilpotentUnit_coe, map_add, map_one, Ideal.Quotient.factor_mk,
      Units.val_one, add_eq_left, Ideal.Quotient.eq_zero_iff_mem]
    exact gbLcmCounterexample_not_colon_inf_sup.1.2
  · intro hmem
    rw [mem_exponentLattice_iff] at hmem
    have hval := congrArg Units.val hmem
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, zpow_one,
      Matrix.cons_val_zero, oneAddNilpotentUnit_coe, Units.val_one, add_eq_left,
      Ideal.Quotient.eq_zero_iff_mem] at hval
    exact gbLcmCounterexample_not_colon_inf_sup.2 hval

end Counterexample1

/-! ### Counterexample 2: Hensel lifting with $p$-torsion (`prop:hensel_lifting`) -/

section Counterexample2

/-- The ideal `I = ⟨2x - 2y, x^2, y^2, x*y⟩ ⊆ ℤ[x, y]`. -/
noncomputable def henselCounterexampleIdeal : Ideal (MvPolynomial (Fin 2) ℤ) :=
  Ideal.span {C 2 * X 0 - C 2 * X 1, X 0 ^ 2, X 1 ^ 2, X 0 * X 1}

/-- `ℤ[x, y] / henselCounterexampleIdeal` is a finite `ℤ`-algebra. -/
theorem henselCounterexample_finite :
    Module.Finite ℤ (MvPolynomial (Fin 2) ℤ ⧸ henselCounterexampleIdeal) :=
  finite_quotient_of_quad (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    (Ideal.subset_span (by simp))

/-- `henselCounterexampleIdeal ∩ ℤ = {0}`. -/
theorem henselCounterexample_inter_int :
    henselCounterexampleIdeal.comap (C : ℤ →+* MvPolynomial (Fin 2) ℤ) = ⊥ := by
  let _ : Module ℤᵐᵒᵖ (ℤ × ZMod 2) := TrivSqZeroExt.symmOpModule ℤ (ℤ × ZMod 2)
  have _ : IsCentralScalar ℤ (ℤ × ZMod 2) :=
    TrivSqZeroExt.isCentralScalar_symmOpModule ℤ (ℤ × ZMod 2)
  let ev : P2 →+* TrivSqZeroExt ℤ (ℤ × ZMod 2) :=
    MvPolynomial.eval₂Hom (TrivSqZeroExt.inlHom ℤ (ℤ × ZMod 2))
      (fun i : Fin 2 ↦ if i = 0 then TrivSqZeroExt.inr (1, 0) else TrivSqZeroExt.inr (1, 1))
  have hevC : ∀ n : ℤ, ev (C n) = TrivSqZeroExt.inl n := fun n ↦
    eval₂Hom_C (TrivSqZeroExt.inlHom ℤ (ℤ × ZMod 2)) _ n
  have hevX0 : ev (X 0) = TrivSqZeroExt.inr (1, 0) := by simp [ev]
  have hevX1 : ev (X 1) = TrivSqZeroExt.inr (1, 1) := by simp [ev]
  have hker : henselCounterexampleIdeal ≤ RingHom.ker ev := by
    rw [henselCounterexampleIdeal, Ideal.span_le]; rintro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases hg with rfl | rfl | rfl | rfl
    · rw [map_sub, map_mul, map_mul, hevC, hevX0, hevX1]
      apply TrivSqZeroExt.ext
      · simp
      · apply Prod.ext
        · simp
        · simpa [zsmul_eq_mul] using (by decide : (2 : ZMod 2) = 0)
    · apply TrivSqZeroExt.ext <;> simp [ev, sq]
    · apply TrivSqZeroExt.ext <;> simp [ev, sq]
    · apply TrivSqZeroExt.ext <;> simp [ev]
  rw [eq_bot_iff]; intro a ha
  simpa [hevC] using congrArg TrivSqZeroExt.fst (hker (Ideal.mem_comap.mp ha))

private lemma hensel_xy_ne_mod2 :
    Ideal.Quotient.mk (henselCounterexampleIdeal ⊔ Ideal.span {C (2 : ℤ)}) (X 0) ≠
      Ideal.Quotient.mk (henselCounterexampleIdeal ⊔ Ideal.span {C (2 : ℤ)}) (X 1) := by
  let inl := (TrivSqZeroExt.inlHom (ZMod 2) (ZMod 2 × ZMod 2)).comp (Int.castRingHom (ZMod 2))
  let ev : P2 →+* TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2) :=
    MvPolynomial.eval₂Hom inl (fun i : Fin 2 ↦ if i = 0 then TrivSqZeroExt.inr (1, 0)
      else TrivSqZeroExt.inr (0, 1))
  have hevC : ∀ n : ℤ, ev (C n) = TrivSqZeroExt.inl (n : ZMod 2) := fun n ↦ eval₂Hom_C inl _ n
  have hker : henselCounterexampleIdeal ⊔ Ideal.span {C (2 : ℤ)} ≤ RingHom.ker ev := by
    refine sup_le ?_ ?_
    · rw [henselCounterexampleIdeal, Ideal.span_le]; rintro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rw [SetLike.mem_coe, RingHom.mem_ker]
      rcases hg with rfl | rfl | rfl | rfl
      · rw [map_sub, map_mul, map_mul, hevC]
        apply TrivSqZeroExt.ext
        · simp [ev]
        · apply Prod.ext <;> simpa [ev] using (by decide : (2 : ZMod 2) = 0)
      · apply TrivSqZeroExt.ext <;> simp [ev, sq]
      · apply TrivSqZeroExt.ext <;> simp [ev, sq]
      · apply TrivSqZeroExt.ext <;> simp [ev]
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, hevC]
      apply TrivSqZeroExt.ext
      · change ((2 : ℤ) : ZMod 2) = 0; decide
      · simp
  intro h
  have h0 := congrArg (fun z ↦ (TrivSqZeroExt.snd z).1) (hker (Ideal.Quotient.eq.mp h))
  simp [ev] at h0

private lemma hensel_nil (i : Fin 2) :
    IsNilpotent (Ideal.Quotient.mk henselCounterexampleIdeal (C 2 * X i)) := by
  refine ⟨2, ?_⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  have heq : (C 2 * (X i : P2)) ^ 2 = C 4 * X i ^ 2 := by simp [map_ofNat]; ring
  rw [heq]; fin_cases i <;> exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

private noncomputable def henselU (i : Fin 2) : (P2 ⧸ henselCounterexampleIdeal)ˣ :=
  oneAddNilpotentUnit _ (hensel_nil i)

private lemma hensel_mk_C2_mul (g : P2) :
    Ideal.Quotient.mk henselCounterexampleIdeal (C 2 * g) =
      (2 : ℤ) • Ideal.Quotient.mk henselCounterexampleIdeal g := by
  rw [map_mul, zsmul_eq_mul, map_ofNat, map_ofNat]; norm_cast

/-- Non-uniqueness of the witness `(f^{b_i} - 1) / 2` modulo `⟨I, 2⟩` in
`\label{prop:hensel_lifting}`: both `x` and `y` satisfy `u₁ = 1 + 2 • h` in `ℤ[x, y] / I`,
yet `x̄ ≠ ȳ` modulo `⟨I, 2⟩`. -/
theorem henselCounterexample_witness_not_unique :
    ∃ u : (MvPolynomial (Fin 2) ℤ ⧸ henselCounterexampleIdeal)ˣ,
      (u : MvPolynomial (Fin 2) ℤ ⧸ henselCounterexampleIdeal) =
        1 + (2 : ℤ) • Ideal.Quotient.mk henselCounterexampleIdeal (X 0) ∧
      (u : MvPolynomial (Fin 2) ℤ ⧸ henselCounterexampleIdeal) =
        1 + (2 : ℤ) • Ideal.Quotient.mk henselCounterexampleIdeal (X 1) ∧
      Ideal.Quotient.mk (henselCounterexampleIdeal ⊔ Ideal.span {C (2 : ℤ)}) (X 0) ≠
        Ideal.Quotient.mk (henselCounterexampleIdeal ⊔ Ideal.span {C (2 : ℤ)}) (X 1) := by
  refine ⟨henselU 0, ?_, ?_, hensel_xy_ne_mod2⟩
  · rw [henselU, oneAddNilpotentUnit_coe, hensel_mk_C2_mul]
  · rw [henselU, oneAddNilpotentUnit_coe, ← hensel_mk_C2_mul (X 1), add_right_inj]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (by simp))

/-- Counterexample to `\label{prop:hensel_lifting}` (lines 393–415) and
`\label{alg:exp_lattice_z-algebra}` (lines 484–493): for `u₁ = 1 + 2x̄`, `u₂ = 1 + 2ȳ`, the
exponent lattice modulo `⟨I, 2⟩` is `⊤`, the combination `a = ![1, -1]` lies in the exponent
lattice modulo `⟨I, 4⟩`, yet `a 0 • x̄ + a 1 • ȳ ≠ 0` modulo `⟨I, 2⟩`. -/
theorem henselCounterexample_lifting_fails :
    ∃ (f : Fin 2 → (MvPolynomial (Fin 2) ℤ ⧸ henselCounterexampleIdeal)ˣ),
      exponentLattice (Units.map (Ideal.Quotient.factor (le_sup_left : henselCounterexampleIdeal ≤
          henselCounterexampleIdeal ⊔ Ideal.span {C (2 : ℤ)})).toMonoidHom ∘ f) = ⊤ ∧
      (∀ i : Fin 2,
        ((∏ j, f j ^ ((Matrix.of ![![(1 : ℤ), 0], ![0, 1]]) i j) :
            (MvPolynomial (Fin 2) ℤ ⧸ henselCounterexampleIdeal)ˣ) :
              MvPolynomial (Fin 2) ℤ ⧸ henselCounterexampleIdeal) =
          1 + (2 : ℤ) • Ideal.Quotient.mk henselCounterexampleIdeal (![X 0, X 1] i)) ∧
      ((1 : ℤ) • ![(1 : ℤ), 0] + (-1 : ℤ) • ![(0 : ℤ), 1]) ∈
        exponentLattice (Units.map (Ideal.Quotient.factor (le_sup_left :
          henselCounterexampleIdeal ≤
            henselCounterexampleIdeal ⊔ Ideal.span {C ((2 : ℤ) ^ 2)})).toMonoidHom ∘ f) ∧
      (1 : ℤ) • Ideal.Quotient.mk (henselCounterexampleIdeal ⊔ Ideal.span {C (2 : ℤ)}) (X 0) +
        (-1 : ℤ) • Ideal.Quotient.mk (henselCounterexampleIdeal ⊔ Ideal.span {C (2 : ℤ)}) (X 1) ≠
          0 := by
  let f : Fin 2 → (P2 ⧸ henselCounterexampleIdeal)ˣ := ![henselU 0, henselU 1]
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · rw [eq_top_iff]; intro a _
    rw [mem_exponentLattice_iff]
    have hunit1 : ∀ i : Fin 2,
        Units.map (Ideal.Quotient.factor (le_sup_left : henselCounterexampleIdeal ≤
          henselCounterexampleIdeal ⊔ Ideal.span {C (2 : ℤ)})).toMonoidHom (f i) = 1 := by
      intro i; apply Units.ext; fin_cases i <;>
        (change Ideal.Quotient.factor _ (henselU _ : P2 ⧸ henselCounterexampleIdeal) = 1
         rw [henselU, oneAddNilpotentUnit_coe, map_add, map_one, Ideal.Quotient.factor_mk,
           add_eq_left, Ideal.Quotient.eq_zero_iff_mem]
         exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨_, rfl⟩))
    simp only [Function.comp_apply, hunit1, one_zpow, Finset.prod_const_one]
  · intro i; rw [Fin.prod_univ_two]; fin_cases i
    · dsimp [f]; rw [zpow_one, zpow_zero, Units.val_one, mul_one, henselU,
        oneAddNilpotentUnit_coe, hensel_mk_C2_mul]
    · dsimp [f]; rw [zpow_zero, zpow_one, Units.val_one, one_mul, henselU,
        oneAddNilpotentUnit_coe, hensel_mk_C2_mul]
  · rw [mem_exponentLattice_iff]
    have heq : henselU 0 = henselU 1 := by
      apply Units.ext
      rw [henselU, henselU, oneAddNilpotentUnit_coe, oneAddNilpotentUnit_coe, add_right_inj]
      exact Ideal.Quotient.eq.mpr (Ideal.subset_span (by simp))
    simp [f, Fin.prod_univ_two, heq]
  · intro h; apply hensel_xy_ne_mod2
    rw [one_zsmul, neg_one_zsmul, ← sub_eq_add_neg, sub_eq_zero] at h; exact h

end Counterexample2

/-! ### Counterexample 3: Intermediate gluing ideal in `\label{alg:unit_group_order}` -/

section Counterexample3

/-- The order `𝒪 = {(a, b, c) ∈ ℤ^3 | a ≡ b ≡ c (mod 2)}` in `Fin 3 → ℚ`. -/
def orderAlgoCounterexample : Subalgebra ℤ (Fin 3 → ℚ) where
  carrier := {v | ∃ a b c : ℤ, v = ![(a : ℚ), (b : ℚ), (c : ℚ)] ∧
    (a : ZMod 2) = (b : ZMod 2) ∧ (b : ZMod 2) = (c : ZMod 2)}
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, c₁, rfl, hab₁, hbc₁⟩ ⟨a₂, b₂, c₂, rfl, hab₂, hbc₂⟩
    exact ⟨a₁ * a₂, b₁ * b₂, c₁ * c₂, by ext i; fin_cases i <;> simp,
      by push_cast; rw [hab₁, hab₂], by push_cast; rw [hbc₁, hbc₂]⟩
  one_mem' := ⟨1, 1, 1, by ext i; fin_cases i <;> simp, rfl, rfl⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, c₁, rfl, hab₁, hbc₁⟩ ⟨a₂, b₂, c₂, rfl, hab₂, hbc₂⟩
    exact ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, by ext i; fin_cases i <;> simp,
      by push_cast; rw [hab₁, hab₂], by push_cast; rw [hbc₁, hbc₂]⟩
  zero_mem' := ⟨0, 0, 0, by ext i; fin_cases i <;> simp, rfl, rfl⟩
  algebraMap_mem' r := ⟨r, r, r, by ext i; fin_cases i <;> simp, rfl, rfl⟩

/-- `orderAlgoCounterexample` is a genuine `ℤ`-order in `Fin 3 → ℚ`. -/
theorem orderAlgoCounterexample_isOrder :
    TauCeti.IntegralOrder.IsOrder ℚ orderAlgoCounterexample := by
  rw [TauCeti.IntegralOrder.isOrder_iff]
  set v0 : orderAlgoCounterexample := ⟨![(1 : ℚ), 1, 1], ⟨1, 1, 1, rfl, rfl, rfl⟩⟩
  set v1 : orderAlgoCounterexample :=
    ⟨![(0 : ℚ), 2, 0], ⟨0, 2, 0, by norm_num, by decide, by decide⟩⟩
  set v2 : orderAlgoCounterexample := ⟨![(0 : ℚ), 0, 2], ⟨0, 0, 2, by norm_num, rfl, by decide⟩⟩
  refine ⟨Module.Finite.of_fg_top ⟨{v0, v1, v2}, ?_⟩, ?_⟩
  · rw [eq_top_iff]
    rintro ⟨_, ⟨a, b, c, rfl, hab, hbc⟩⟩ _
    have h2ab : ((2 : ℕ) : ℤ) ∣ (b - a) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (b - a) 2).mp (by rw [Int.cast_sub, hab, sub_self])
    have h2ac : ((2 : ℕ) : ℤ) ∣ (c - a) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (c - a) 2).mp
        (by rw [Int.cast_sub, ← hbc, ← hab, sub_self])
    rcases h2ab with ⟨k, hk⟩; rcases h2ac with ⟨l, hl⟩
    have heq : (⟨![(a : ℚ), (b : ℚ), (c : ℚ)], ⟨a, b, c, rfl, hab, hbc⟩⟩ :
        orderAlgoCounterexample) = a • v0 + k • v1 + l • v2 := by
      apply Subtype.ext; ext i
      have hb : (b : ℚ) = (a : ℚ) + 2 * (k : ℚ) := by
        exact_mod_cast (show b = a + 2 * k by omega)
      have hc : (c : ℚ) = (a : ℚ) + 2 * (l : ℚ) := by
        exact_mod_cast (show c = a + 2 * l by omega)
      fin_cases i <;> simp [v0, v1, v2, hb, hc, mul_comm]
    rw [heq]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rw [eq_top_iff]; intro w _
    have hw : w = w 0 • v0.1 + ((w 1 - w 0) / 2) • v1.1 + ((w 2 - w 0) / 2) • v2.1 := by
      ext i; fin_cases i <;> simp [v0, v1, v2]
    rw [hw]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span v0.2))
      (Submodule.smul_mem _ _ (Submodule.subset_span v1.2)))
      (Submodule.smul_mem _ _ (Submodule.subset_span v2.2))

/-- The standard primitive orthogonal idempotents `e₀, e₁, e₂` of `Fin 3 → ℚ`. -/
def orderAlgoIdempotents : Fin 3 → (Fin 3 → ℚ) :=
  fun i ↦ Pi.single i (1 : ℚ)

/-- `orderAlgoIdempotents` is a complete orthogonal family of primitive idempotents
of `Fin 3 → ℚ`. -/
theorem orderAlgoCounterexample_idempotents :
    CompleteOrthogonalIdempotents orderAlgoIdempotents ∧
      ∀ i : Fin 3, TauCeti.IsPrimitiveIdempotent (orderAlgoIdempotents i) := by
  refine ⟨CompleteOrthogonalIdempotents.single (fun _ : Fin 3 ↦ ℚ), fun i ↦ ?_⟩
  refine TauCeti.isPrimitiveIdempotent_of_eq_zero_or_eq
    ((CompleteOrthogonalIdempotents.single (fun _ : Fin 3 ↦ ℚ)).idem i) ?_ ?_
  · intro h; have := congrFun h i; simp [orderAlgoIdempotents] at this
  · intro f hf he _
    have h01 : f i = 0 ∨ f i = 1 := by
      have hfi : f i * f i = f i := congrFun hf.eq i
      have : f i * (f i - 1) = 0 := by linear_combination hfi
      exact (mul_eq_zero.mp this).imp id sub_eq_zero.mp
    rcases h01 with h0 | h1
    · left; ext j; by_cases hij : j = i
      · subst hij; exact h0
      · simpa [orderAlgoIdempotents, Pi.single_eq_of_ne hij] using (congrFun he j).symm
    · right; ext j; by_cases hij : j = i
      · subst hij; simp [orderAlgoIdempotents, h1]
      · simpa [orderAlgoIdempotents, Pi.single_eq_of_ne hij] using (congrFun he j).symm

/-- Counterexample to `\label{alg:unit_group_order}` (lines 697–707): at `j = 2` (`f = e₀`,
`e_j = e₁`), forming `J = (f𝒪 ∩ 𝒪) + (e₁𝒪 ∩ 𝒪)` inside `𝒪` forces third coordinate `0` on all of
`J`. Hence `fr ↦ r + J` is not well-defined on `f𝒪`, and for `g₁ = (-1, -1, -1)`, `h₁ = (1, -1, 1)`
in `𝒪ˣ`, every `(b₁, b₂)` in the exponent lattice of `(ḡ₁, h̄₁⁻¹)` in `𝒪 / J` has `Even b₁`, so
`e₀ g₁^{b₁} + e₁ h₁^{b₂}` always has first coordinate `1`. -/
theorem orderAlgoCounterexample_glue_fails :
    let e0 := orderAlgoIdempotents 0
    let e1 := orderAlgoIdempotents 1
    let J0 : Ideal orderAlgoCounterexample :=
      { carrier := {a | e0 * (a : Fin 3 → ℚ) = (a : Fin 3 → ℚ)}
        add_mem' := fun {a b} ha hb ↦ by
          change e0 * ((a + b : orderAlgoCounterexample) : Fin 3 → ℚ) = _
          rw [Subalgebra.coe_add, mul_add, ha, hb]
        zero_mem' := by change e0 * 0 = 0; rw [mul_zero]
        smul_mem' := fun r x hx ↦ by
          change e0 * ((r • x : orderAlgoCounterexample) : Fin 3 → ℚ) = _
          rw [smul_eq_mul, Subalgebra.coe_mul, mul_left_comm, hx] }
    let J1 : Ideal orderAlgoCounterexample :=
      { carrier := {a | e1 * (a : Fin 3 → ℚ) = (a : Fin 3 → ℚ)}
        add_mem' := fun {a b} ha hb ↦ by
          change e1 * ((a + b : orderAlgoCounterexample) : Fin 3 → ℚ) = _
          rw [Subalgebra.coe_add, mul_add, ha, hb]
        zero_mem' := by change e1 * 0 = 0; rw [mul_zero]
        smul_mem' := fun r x hx ↦ by
          change e1 * ((r • x : orderAlgoCounterexample) : Fin 3 → ℚ) = _
          rw [smul_eq_mul, Subalgebra.coe_mul, mul_left_comm, hx] }
    let J : Ideal orderAlgoCounterexample := J0 ⊔ J1
    (∀ a ∈ J, (a : Fin 3 → ℚ) 2 = 0) ∧
    (∃ r : orderAlgoCounterexample, e0 * (r : Fin 3 → ℚ) = 0 ∧ r ∉ J) ∧
    (∃ g₁ h₁ : orderAlgoCounterexampleˣ,
      ((g₁ : orderAlgoCounterexample) : Fin 3 → ℚ) = ![-1, -1, -1] ∧
      ((h₁ : orderAlgoCounterexample) : Fin 3 → ℚ) = ![1, -1, 1] ∧
      ∀ b : Fin 2 → ℤ,
        b ∈ exponentLattice (R := orderAlgoCounterexample ⧸ J)
          ![Units.map (Ideal.Quotient.mk J).toMonoidHom g₁,
            (Units.map (Ideal.Quotient.mk J).toMonoidHom h₁)⁻¹] →
        Even (b 0) ∧
          (e0 * ((g₁ ^ b 0 : orderAlgoCounterexampleˣ) : orderAlgoCounterexample).1 +
            e1 * ((h₁ ^ b 1 : orderAlgoCounterexampleˣ) : orderAlgoCounterexample).1) 0 = 1) := by
  intro e0 e1 J0 J1 J
  have hJ_coord2 : ∀ a ∈ J, (a : Fin 3 → ℚ) 2 = 0 := by
    intro a ha; rcases Submodule.mem_sup.mp ha with ⟨u, hu, v, hv, rfl⟩
    have hu2 : (u : Fin 3 → ℚ) 2 = 0 := by
      simpa [e0, orderAlgoIdempotents] using (congrFun hu 2).symm
    have hv2 : (v : Fin 3 → ℚ) 2 = 0 := by
      simpa [e1, orderAlgoIdempotents] using (congrFun hv 2).symm
    change (u : Fin 3 → ℚ) 2 + (v : Fin 3 → ℚ) 2 = 0; rw [hu2, hv2, add_zero]
  refine ⟨hJ_coord2, ?_, ?_⟩
  · refine ⟨⟨![0, 0, 2], ⟨0, 0, 2, by norm_num, rfl, by decide⟩⟩, ?_, fun hmem ↦ ?_⟩
    · ext i; fin_cases i <;> simp [e0, orderAlgoIdempotents]
    · have h2 := hJ_coord2 _ hmem; norm_num at h2
  · have hg_mem : (![-1, -1, -1] : Fin 3 → ℚ) ∈ orderAlgoCounterexample :=
      ⟨-1, -1, -1, by norm_num, rfl, rfl⟩
    have hh_mem : (![1, -1, 1] : Fin 3 → ℚ) ∈ orderAlgoCounterexample :=
      ⟨1, -1, 1, by norm_num, by decide, by decide⟩
    let g₁ : orderAlgoCounterexampleˣ :=
      ⟨⟨![-1, -1, -1], hg_mem⟩, ⟨![-1, -1, -1], hg_mem⟩,
        Subtype.ext (by ext i; fin_cases i <;> norm_num),
        Subtype.ext (by ext i; fin_cases i <;> norm_num)⟩
    let h₁ : orderAlgoCounterexampleˣ :=
      ⟨⟨![1, -1, 1], hh_mem⟩, ⟨![1, -1, 1], hh_mem⟩,
        Subtype.ext (by ext i; fin_cases i <;> norm_num),
        Subtype.ext (by ext i; fin_cases i <;> norm_num)⟩
    refine ⟨g₁, h₁, rfl, rfl, fun b hb ↦ ?_⟩
    let _ : CommRing (orderAlgoCounterexample ⧸ J) := Ideal.Quotient.commRing J
    rw [mem_exponentLattice_iff, Fin.prod_univ_two] at hb
    have hinv_h : (h₁⁻¹ : orderAlgoCounterexampleˣ) = h₁ := Units.ext rfl
    have hb2 : Units.map (Ideal.Quotient.mk J).toMonoidHom g₁ ^ b 0 *
        ((Units.map (Ideal.Quotient.mk J).toMonoidHom h₁)⁻¹) ^ b 1 = 1 := by
      simpa using hb
    have hmk_eq : Ideal.Quotient.mk J ((g₁ ^ b 0 * h₁ ^ b 1 : orderAlgoCounterexampleˣ) :
        orderAlgoCounterexample) = Ideal.Quotient.mk J 1 := by
      have h1 : Units.map (Ideal.Quotient.mk J).toMonoidHom (g₁ ^ b 0 * h₁ ^ b 1) = 1 := by
        rw [map_mul, map_zpow, map_zpow]
        simpa [← map_inv, hinv_h] using hb2
      have h2 := congrArg Units.val h1
      rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
        Units.val_one, ← map_one (Ideal.Quotient.mk J)] at h2
      exact h2
    have hcoord2 := hJ_coord2 _ (Ideal.Quotient.eq.mp hmk_eq)
    have hproj : ∀ (idx : Fin 3) (u : orderAlgoCounterexampleˣ) (k : ℤ),
        (((u ^ k : orderAlgoCounterexampleˣ) : orderAlgoCounterexample) : Fin 3 → ℚ) idx =
          (((u : orderAlgoCounterexample) : Fin 3 → ℚ) idx) ^ k := fun idx u k ↦ by
      let ev : orderAlgoCounterexample →+* ℚ :=
        (Pi.evalRingHom (fun _ : Fin 3 ↦ ℚ) idx).comp orderAlgoCounterexample.val.toRingHom
      have h := congrArg Units.val (map_zpow (Units.map ev.toMonoidHom) u k)
      change ev ((u ^ k : orderAlgoCounterexampleˣ) : orderAlgoCounterexample) =
        (ev (u : orderAlgoCounterexample)) ^ k
      rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] at h
      simpa [Units.val_zpow_eq_zpow_val, Units.coe_map] using h
    have hprod2 : ((-1 : ℚ) ^ b 0) * ((1 : ℚ) ^ b 1) - 1 = 0 := by
      have hmul : (((g₁ ^ b 0 * h₁ ^ b 1 : orderAlgoCounterexampleˣ) :
          orderAlgoCounterexample) : Fin 3 → ℚ) 2 - 1 = 0 := hcoord2
      rw [Units.val_mul, Subalgebra.coe_mul, Pi.mul_apply, hproj 2 g₁, hproj 2 h₁] at hmul
      simpa [g₁, h₁] using hmul
    rw [one_zpow, mul_one, sub_eq_zero] at hprod2
    have heven : Even (b 0) := by
      rcases Int.even_or_odd (b 0) with he | ho
      · exact he
      · rw [ho.neg_one_zpow] at hprod2; norm_num at hprod2
    refine ⟨heven, ?_⟩
    simp only [Pi.add_apply, Pi.mul_apply, e0, e1, orderAlgoIdempotents, Pi.single_eq_same,
      one_mul, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1), zero_mul, add_zero, hproj 0 g₁]
    simpa [g₁] using heven.neg_one_zpow (α := ℚ)

end Counterexample3

/-! ### Counterexample 4: Maximal ideals in `\label{lemma:reduction_to_torsion_free}` -/

section Counterexample4

/-- Counterexample to `\label{lemma:reduction_to_torsion_free}` (lines 888–893): `ℤ` is a reduced
finite `ℤ`-algebra whose sole minimal prime is `⊥` (non-maximal), so `J = ⊥ ≤ ⟨2⟩` where `⟨2⟩` is
maximal, yet `ℤ` is not isomorphic to `(ℤ ⧸ J) × (ℤ ⧸ ⟨2⟩)`. -/
theorem reductionToTorsionFree_counterexample :
    let J : Ideal ℤ := ⨅ p ∈ {p ∈ minimalPrimes ℤ | ¬ p.IsMaximal}, p
    minimalPrimes ℤ = {⊥} ∧
    J = ⊥ ∧
    (Ideal.span {(2 : ℤ)}).IsMaximal ∧
    J ≤ Ideal.span {(2 : ℤ)} ∧
    IsEmpty (ℤ ≃+* (ℤ ⧸ J) × (ℤ ⧸ Ideal.span {(2 : ℤ)})) := by
  intro J
  have hbotPrime : (⊥ : Ideal ℤ).IsPrime := Ideal.isPrime_bot
  have hmin : minimalPrimes ℤ = {⊥} := by
    ext p
    simp only [minimalPrimes_eq_minimals, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun hp ↦ le_antisymm (hp.2 hbotPrime bot_le) bot_le,
      fun h ↦ h ▸ ⟨hbotPrime, fun _ _ hle ↦ le_antisymm hle bot_le ▸ le_rfl⟩⟩
  have hnotmax : ¬ (⊥ : Ideal ℤ).IsMaximal := by
    intro hmax
    have h2ne : (Ideal.span {(2 : ℤ)} : Ideal ℤ) ≠ ⊤ := by
      rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]; norm_num
    have hbot : (⊥ : Ideal ℤ) ≠ Ideal.span {(2 : ℤ)} := by
      rw [Ne, eq_comm, Ideal.span_singleton_eq_bot]; norm_num
    exact hbot (hmax.eq_of_le h2ne bot_le)
  have hJ : J = ⊥ := by
    refine le_antisymm ?_ bot_le
    exact iInf₂_le (⊥ : Ideal ℤ) (by simp [hmin, hnotmax])
  have hmax2 : (Ideal.span {(2 : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible
  refine ⟨hmin, hJ, hmax2, hJ.symm ▸ bot_le, ⟨fun e ↦ ?_⟩⟩
  have hx : e.symm (0, Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) 1) ≠ 0 := by
    intro h0
    have h1 := congrArg Prod.snd
      (e.apply_symm_apply (0, Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) 1))
    rw [h0, map_zero] at h1
    have hmem : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := Ideal.Quotient.eq_zero_iff_mem.mp h1.symm
    rw [Ideal.mem_span_singleton] at hmem; norm_num at hmem
  have h2x : (2 : ℤ) * e.symm (0, Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) 1) = 0 := by
    apply e.injective
    rw [map_mul, map_ofNat, map_zero, e.apply_symm_apply]
    apply Prod.ext
    · simp
    · change Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) 2 *
        Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) 1 = 0
      rw [map_one, mul_one, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self 2
  rcases mul_eq_zero.mp h2x with h2 | hx0
  · norm_num at h2
  · exact hx hx0

end Counterexample4

/-! ### Counterexample 5: Macaulay nilradical generators (`lemma:rad_Macaulay`) -/

section Counterexample5

/-- The ideal `I = ⟨(x - 2)^3⟩ ⊆ ℤ[x]`. -/
noncomputable def radMacaulayCounterexampleIdeal : Ideal (MvPolynomial (Fin 1) ℤ) :=
  Ideal.span {(X 0 - C 2) ^ 3}

private noncomputable def shiftEquiv : P1 ≃+* Polynomial ℤ :=
  RingEquiv.ofRingHom
    (MvPolynomial.eval₂Hom Polynomial.C (fun _ ↦ Polynomial.X + Polynomial.C 2))
    (Polynomial.eval₂RingHom MvPolynomial.C (X 0 - C 2))
    (Polynomial.ringHom_ext (fun _ ↦ by simp) (by simp))
    (MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun i ↦ by fin_cases i; simp))

private lemma shiftEquiv_X0 :
    shiftEquiv (X 0 : P1) = Polynomial.X + Polynomial.C 2 := by simp [shiftEquiv]

private lemma shiftEquiv_C (c : ℤ) : shiftEquiv (C c : P1) = Polynomial.C c := by simp [shiftEquiv]

private lemma shiftEquiv_ideal_map :
    radMacaulayCounterexampleIdeal.map shiftEquiv.toRingHom =
      Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 3} := by
  rw [radMacaulayCounterexampleIdeal, Ideal.map_span]; congr 1; ext p
  simp only [Set.mem_image, Set.mem_singleton_iff, exists_eq_left, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, map_pow, map_sub, shiftEquiv_X0, shiftEquiv_C, add_sub_cancel_right, eq_comm]

private noncomputable def radQuotEquiv :
    (P1 ⧸ radMacaulayCounterexampleIdeal) ≃+*
      (Polynomial ℤ ⧸ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 3}) :=
  Ideal.quotientEquiv radMacaulayCounterexampleIdeal
    (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 3}) shiftEquiv shiftEquiv_ideal_map.symm

private lemma poly_sub_trunc_mem (p : Polynomial ℤ) :
    p - (Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X +
      Polynomial.C (p.coeff 2) * Polynomial.X ^ 2) ∈
      Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 3} := by
  rw [Ideal.mem_span_singleton]; refine ⟨p.divX.divX.divX, ?_⟩
  have h1 := Polynomial.X_mul_divX_add p
  have h2 := Polynomial.X_mul_divX_add p.divX
  have h3 := Polynomial.X_mul_divX_add p.divX.divX
  have hc1 : p.divX.coeff 0 = p.coeff 1 := by simp [Polynomial.coeff_divX]
  have hc2 : p.divX.divX.coeff 0 = p.coeff 2 := by simp [Polynomial.coeff_divX]
  rw [hc1] at h2; rw [hc2] at h3
  linear_combination -h1 - Polynomial.X * h2 - Polynomial.X ^ 2 * h3

private lemma mem_span_X3_iff (p : Polynomial ℤ) :
    p ∈ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 3} ↔
      p.coeff 0 = 0 ∧ p.coeff 1 = 0 ∧ p.coeff 2 = 0 := by
  constructor
  · intro hp; rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩
    simp [Polynomial.coeff_X_pow_mul']
  · rintro ⟨h0, h1, h2⟩; simpa [h0, h1, h2] using poly_sub_trunc_mem p

/-- `ℤ[x] / ⟨(x - 2)^3⟩` is a finite `ℤ`-algebra. -/
theorem radMacaulayCounterexample_finite :
    Module.Finite ℤ (MvPolynomial (Fin 1) ℤ ⧸ radMacaulayCounterexampleIdeal) := by
  classical
  let IX3 : Ideal (Polynomial ℤ) := Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 3}
  have _ : Module.Finite ℤ (Polynomial ℤ ⧸ IX3) := by
    refine Module.Finite.of_fg_top ⟨{Ideal.Quotient.mk IX3 1, Ideal.Quotient.mk IX3 Polynomial.X,
      Ideal.Quotient.mk IX3 (Polynomial.X ^ 2)}, ?_⟩
    rw [eq_top_iff]; intro q _; rcases Ideal.Quotient.mk_surjective q with ⟨p, rfl⟩
    have hmk : Ideal.Quotient.mk IX3 p =
        p.coeff 0 • Ideal.Quotient.mk IX3 1 + p.coeff 1 • Ideal.Quotient.mk IX3 Polynomial.X +
        p.coeff 2 • Ideal.Quotient.mk IX3 (Polynomial.X ^ 2) := by
      rw [← sub_eq_zero]
      simpa [map_sub, map_add, map_mul, zsmul_eq_mul] using
        Ideal.Quotient.eq_zero_iff_mem.mpr (poly_sub_trunc_mem p)
    rw [hmk]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  exact Module.Finite.equiv radQuotEquiv.symm.toIntLinearEquiv

/-- The Macaulay order ideal of `⟨(x - 2)^3⟩` under `MonomialOrder.lex` is `{1, x, x^2}`. -/
theorem radMacaulayCounterexample_macaulayOrderIdeal :
    macaulayOrderIdeal MonomialOrder.lex radMacaulayCounterexampleIdeal =
      {Finsupp.single 0 0, Finsupp.single 0 1, Finsupp.single 0 2} := by
  ext t
  simp only [mem_macaulayOrderIdeal_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  have ht_eq : t = Finsupp.single (0 : Fin 1) (t 0) := by
    apply Finsupp.ext; intro i; fin_cases i; simp
  have hpow3 : (X 0 - C 2 : P1) ^ 3 =
      monomial (Finsupp.single (0 : Fin 1) 3) (1 : ℤ) +
        (C (-6 : ℤ) * (X 0 : P1) ^ 2 + C 12 * X 0 + C (-8)) := by
    rw [← X_pow_eq_monomial]; simp only [map_neg, map_ofNat]; ring
  constructor
  · intro ht
    have hlt3 : t 0 < 3 := by
      by_contra hge; push Not at hge
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hge
      let g : P1 := X 0 ^ k * (X 0 - C 2) ^ 3
      let tail : P1 := C (-6 : ℤ) * (X 0 : P1) ^ 2 + C 12 * X 0 + C (-8)
      have htail : MonomialOrder.lex.degree tail ≺[MonomialOrder.lex]
          MonomialOrder.lex.degree (monomial (Finsupp.single (0 : Fin 1) 3) (1 : ℤ)) := by
        rw [MonomialOrder.degree_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero)]
        refine (MonomialOrder.degree_lt_iff (by
          rw [MonomialOrder.lex_lt_iff_of_unique]; simp)).mpr fun c hc ↦ ?_
        rw [MonomialOrder.lex_lt_iff_of_unique]
        have hdeg_le : tail.degreeOf 0 ≤ 2 := by
          refine le_trans (degreeOf_add_le _ _ _)
            (max_le ?_ (by rw [degreeOf_C]; exact Nat.zero_le 2))
          refine le_trans (degreeOf_add_le _ _ _) (max_le ?_ ?_)
          · exact le_trans (degreeOf_mul_le _ _ _) (by
              rw [degreeOf_C, zero_add]; exact le_trans (degreeOf_pow_le _ _ _) (by simp))
          · exact le_trans (degreeOf_mul_le _ _ _) (by rw [degreeOf_C, zero_add]; simp)
        simpa using Nat.lt_succ_of_le (le_trans (le_degreeOf_of_mem_support 0 hc) hdeg_le)
      have hbase_deg : MonomialOrder.lex.degree ((X 0 - C 2 : P1) ^ 3) =
          Finsupp.single (0 : Fin 1) 3 := by
        rw [hpow3, MonomialOrder.degree_add_of_lt htail, MonomialOrder.degree_monomial,
          ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero)]
      have hbase_lc : MonomialOrder.lex.leadingCoeff ((X 0 - C 2 : P1) ^ 3) = 1 := by
        rw [hpow3, MonomialOrder.leadingCoeff_add_of_lt htail, MonomialOrder.leadingCoeff_monomial]
      have hxk_ne : (X 0 ^ k : P1) ≠ 0 := pow_ne_zero k (X_ne_zero 0)
      have hbase_ne : (X 0 - C 2 : P1) ^ 3 ≠ 0 :=
        MonomialOrder.leadingCoeff_ne_zero_iff.mp (by rw [hbase_lc]; exact one_ne_zero)
      have hg_lc : MonomialOrder.lex.leadingCoeff g = 1 := by
        rw [MonomialOrder.leadingCoeff_mul, X_pow_eq_monomial, MonomialOrder.leadingCoeff_monomial,
          hbase_lc, one_mul]
      refine ht ⟨g, Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _)),
        MonomialOrder.leadingCoeff_ne_zero_iff.mp (by rw [hg_lc]; exact one_ne_zero), ?_, hg_lc⟩
      rw [MonomialOrder.degree_mul hxk_ne hbase_ne, X_pow_eq_monomial,
        MonomialOrder.degree_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero),
        hbase_deg, ← Finsupp.single_add, ← hk, ← ht_eq]
    interval_cases h : t 0
    · left; exact ht_eq
    · right; left; exact ht_eq
    · right; right; exact ht_eq
  · intro ht; rintro ⟨f, hfI, hf0, hdeg, _⟩
    have hmem : shiftEquiv f ∈ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 3} :=
      shiftEquiv_ideal_map ▸ Ideal.mem_map_of_mem _ hfI
    rcases Ideal.mem_span_singleton.mp hmem with ⟨q, hq⟩
    have hq0 : q ≠ 0 := fun h ↦ hf0 (shiftEquiv.injective (by rw [hq, h, mul_zero, map_zero]))
    have hnat : 3 ≤ (shiftEquiv f).natDegree := by
      rw [hq, Polynomial.natDegree_mul (pow_ne_zero 3 Polynomial.X_ne_zero) hq0,
        Polynomial.natDegree_X_pow]; omega
    have hdeg_le : (shiftEquiv f).natDegree ≤ t 0 := by
      rw [f.as_sum, map_sum]
      refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun c hc ↦ ?_)
      have hc_eq : c = Finsupp.single (0 : Fin 1) (c 0) := by
        apply Finsupp.ext; intro i; fin_cases i; simp
      have hmon : monomial c (f.coeff c) = C (f.coeff c) * (X 0 : P1) ^ (c 0) := by
        rw [X_pow_eq_monomial, C_mul_monomial, mul_one, ← hc_eq]
      change (shiftEquiv (monomial c (f.coeff c))).natDegree ≤ t 0
      rw [hmon, map_mul, map_pow, shiftEquiv_C, shiftEquiv_X0]
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans Polynomial.natDegree_pow_le ?_)
      have hlin : (Polynomial.X + Polynomial.C (2 : ℤ)).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))
      have hle := MonomialOrder.le_degree (m := MonomialOrder.lex) hc
      rw [hdeg, MonomialOrder.lex_le_iff_of_unique] at hle
      calc c 0 * (Polynomial.X + Polynomial.C (2 : ℤ)).natDegree ≤ c 0 * 1 :=
            Nat.mul_le_mul_left _ hlin
        _ = c 0 := mul_one _
        _ ≤ t 0 := hle
    rcases ht with rfl | rfl | rfl <;> simp at hdeg_le <;> omega

private lemma radQuotEquiv_mk (f : P1) :
    radQuotEquiv (Ideal.Quotient.mk radMacaulayCounterexampleIdeal f) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 3}) (shiftEquiv f) :=
  Ideal.quotientEquiv_mk radMacaulayCounterexampleIdeal
    (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 3}) shiftEquiv shiftEquiv_ideal_map.symm f

private lemma radQuotEquiv_X_sub_2 :
    radQuotEquiv (Ideal.Quotient.mk radMacaulayCounterexampleIdeal (X 0 - C 2)) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 3}) Polynomial.X := by
  rw [radQuotEquiv_mk, map_sub, shiftEquiv_X0, shiftEquiv_C, add_sub_cancel_right]

/-- The nilradical of `ℤ[x] / ⟨(x - 2)^3⟩` is `⟨x̄ - 2⟩`. -/
theorem radMacaulayCounterexample_nilradical :
    nilradical (MvPolynomial (Fin 1) ℤ ⧸ radMacaulayCounterexampleIdeal) =
      Ideal.span {Ideal.Quotient.mk radMacaulayCounterexampleIdeal (X 0 - C 2)} := by
  let IX3 : Ideal (Polynomial ℤ) := Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 3}
  refine le_antisymm ?_ ?_
  · intro q hq
    rcases mem_nilradical.mp hq with ⟨k, hk⟩
    rcases Ideal.Quotient.mk_surjective (I := IX3) (radQuotEquiv q) with ⟨p, hp⟩
    have hpk : p ^ k ∈ IX3 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, hp, ← map_pow, hk, map_zero]
    have hp0 : p.coeff 0 = 0 := by
      have h0 := (mem_span_X3_iff (p ^ k)).mp hpk |>.1
      have hpow0 : (p ^ k).coeff 0 = (p.coeff 0) ^ k := by
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
          ← Polynomial.coeff_zero_eq_eval_zero]
      rw [hpow0] at h0; exact eq_zero_of_pow_eq_zero h0
    have hX_dvd : Polynomial.X ∣ p :=
      ⟨p.divX, by
        have h := Polynomial.X_mul_divX_add p
        rw [hp0, map_zero, add_zero] at h; exact h.symm⟩
    rcases hX_dvd with ⟨r, rfl⟩
    have hq_eq : q = radQuotEquiv.symm (Ideal.Quotient.mk IX3 r) *
        Ideal.Quotient.mk radMacaulayCounterexampleIdeal (X 0 - C 2) := by
      apply radQuotEquiv.injective
      rw [← hp, map_mul, map_mul, radQuotEquiv.apply_symm_apply, radQuotEquiv_X_sub_2, mul_comm]
    rw [hq_eq]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  · rw [Ideal.span_singleton_le_iff_mem]
    refine mem_nilradical.mpr ⟨3, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)

private noncomputable def polyModX3Coeff (i : ℕ)
    (q : Polynomial ℤ ⧸ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 3}) : ℤ :=
  (Quotient.out q : Polynomial ℤ).coeff i

private lemma polyModX3Coeff_mk {i : ℕ} (hi : i ≤ 2) (p : Polynomial ℤ) :
    polyModX3Coeff i
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 3}) p) = p.coeff i := by
  have hsub :
      (Quotient.out (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 3}) p) :
        Polynomial ℤ) - p ∈ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 3} :=
    Ideal.Quotient.eq.mp (Quotient.out_eq _)
  obtain ⟨h0, h1, h2⟩ := (mem_span_X3_iff _).mp hsub
  simp only [Polynomial.coeff_sub, sub_eq_zero] at h0 h1 h2
  dsimp only [polyModX3Coeff]; interval_cases i <;> assumption

private noncomputable def radInvariantHom :
    oneAddIdealSubgroup (nilradical (P1 ⧸ radMacaulayCounterexampleIdeal)) le_rfl →*
      Multiplicative (ZMod 4) where
  toFun u :=
    let q := radQuotEquiv (u.1 : P1 ⧸ radMacaulayCounterexampleIdeal)
    let a := polyModX3Coeff 1 q
    let b := polyModX3Coeff 2 q
    Multiplicative.ofAdd ((2 * b - a * (a - 1) : ℤ) : ZMod 4)
  map_one' := by
    have h1 : radQuotEquiv (1 : P1 ⧸ radMacaulayCounterexampleIdeal) =
        Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 3}) 1 := map_one _
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
    simp only [OneMemClass.coe_one, Units.val_one, h1, polyModX3Coeff_mk (by omega : 1 ≤ 2),
      polyModX3Coeff_mk (by omega : 2 ≤ 2), Polynomial.coeff_one]; simp
  map_mul' u v := by
    let IX3 : Ideal (Polynomial ℤ) := Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 3}
    have hcoeff0 : ∀ w : oneAddIdealSubgroup
        (nilradical (P1 ⧸ radMacaulayCounterexampleIdeal)) le_rfl,
        polyModX3Coeff 0 (radQuotEquiv (w.1 : P1 ⧸ radMacaulayCounterexampleIdeal)) = 1 := by
      intro w
      rcases (mem_oneAddIdealSubgroup_iff_exists _ _ _).mp w.2 with ⟨z, hz, hw⟩
      rw [radMacaulayCounterexample_nilradical, Ideal.mem_span_singleton] at hz
      rcases hz with ⟨r, rfl⟩
      rcases Ideal.Quotient.mk_surjective (I := IX3) (radQuotEquiv r) with ⟨p, hp⟩
      have hq : radQuotEquiv (w.1 : P1 ⧸ radMacaulayCounterexampleIdeal) =
          Ideal.Quotient.mk IX3 (1 + Polynomial.X * p) := by
        rw [hw, map_add, map_one, map_mul, radQuotEquiv_X_sub_2, ← hp, map_add, map_one, map_mul]
      rw [hq, polyModX3Coeff_mk (by omega : 0 ≤ 2)]; simp
    rcases Ideal.Quotient.mk_surjective (I := IX3)
      (radQuotEquiv (u.1 : P1 ⧸ radMacaulayCounterexampleIdeal)) with ⟨p, hp⟩
    rcases Ideal.Quotient.mk_surjective (I := IX3)
      (radQuotEquiv (v.1 : P1 ⧸ radMacaulayCounterexampleIdeal)) with ⟨q, hq⟩
    have hp0 : p.coeff 0 = 1 := by
      have := hcoeff0 u; rw [← hp, polyModX3Coeff_mk (by omega : 0 ≤ 2)] at this; exact this
    have hq0 : q.coeff 0 = 1 := by
      have := hcoeff0 v; rw [← hq, polyModX3Coeff_mk (by omega : 0 ≤ 2)] at this; exact this
    have hpq : radQuotEquiv ((u * v).1 : P1 ⧸ radMacaulayCounterexampleIdeal) =
        Ideal.Quotient.mk IX3 (p * q) := by
      simp [Subgroup.coe_mul, Units.val_mul, map_mul, hp, hq]
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd _ * Multiplicative.ofAdd _
    rw [← ofAdd_add]; congr 1
    rw [hpq, ← hp, ← hq, polyModX3Coeff_mk (by omega : 1 ≤ 2), polyModX3Coeff_mk (by omega : 2 ≤ 2),
      polyModX3Coeff_mk (by omega : 1 ≤ 2), polyModX3Coeff_mk (by omega : 2 ≤ 2),
      polyModX3Coeff_mk (by omega : 1 ≤ 2), polyModX3Coeff_mk (by omega : 2 ≤ 2)]
    have hc1 : (p * q).coeff 1 = p.coeff 1 + q.coeff 1 := by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]; simp [hp0, hq0, add_comm]
    have hc2 : (p * q).coeff 2 = p.coeff 2 + p.coeff 1 * q.coeff 1 + q.coeff 2 := by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
      simp [hp0, hq0]; ring
    rw [hc1, hc2]; push_cast; ring

/-- Counterexample to `\label{lemma:rad_Macaulay}` (lines 1087–1103): in `ℤ[x] / ⟨(x - 2)^3⟩`,
the unit `1 + (x̄ - 2)^2` lies in `1 + Rad(0)`, yet does not belong to the subgroup generated by
`macaulayNilradicalGenerators MonomialOrder.lex I ![x - 2]`. -/
theorem radMacaulayCounterexample_not_generated :
    ∃ hnil : IsNilpotent
        (Ideal.Quotient.mk radMacaulayCounterexampleIdeal ((X 0 - C 2) ^ 2)),
      oneAddNilpotentUnit _ hnil ∈
        oneAddIdealSubgroup (nilradical (MvPolynomial (Fin 1) ℤ ⧸ radMacaulayCounterexampleIdeal))
          le_rfl ∧
      oneAddNilpotentUnit _ hnil ∉
        Subgroup.closure (macaulayNilradicalGenerators MonomialOrder.lex
          radMacaulayCounterexampleIdeal ![X 0 - C 2]) := by
  let IX3 : Ideal (Polynomial ℤ) := Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 3}
  have hnil : IsNilpotent (Ideal.Quotient.mk radMacaulayCounterexampleIdeal ((X 0 - C 2) ^ 2)) := by
    refine ⟨2, ?_⟩
    rw [← map_pow, ← pow_mul, Ideal.Quotient.eq_zero_iff_mem]
    have heq : (X 0 - C 2 : P1) ^ (2 * 2) = (X 0 - C 2) * (X 0 - C 2) ^ 3 := by ring
    rw [heq]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  set u := oneAddNilpotentUnit _ hnil
  have hu_mem : u ∈ oneAddIdealSubgroup
      (nilradical (P1 ⧸ radMacaulayCounterexampleIdeal)) le_rfl :=
    oneAddNilpotentUnit_mem_oneAddIdealSubgroup le_rfl (mem_nilradical.mpr hnil)
  refine ⟨hnil, hu_mem, fun hcl ↦ ?_⟩
  have hgens_sub : macaulayNilradicalGenerators MonomialOrder.lex radMacaulayCounterexampleIdeal
      ![X 0 - C 2] ⊆
        (oneAddIdealSubgroup (nilradical (P1 ⧸ radMacaulayCounterexampleIdeal)) le_rfl :
          Set (P1 ⧸ radMacaulayCounterexampleIdeal)ˣ) := by
    intro w hw; rw [mem_macaulayNilradicalGenerators_iff] at hw
    rcases hw with ⟨t, _, i, hweq⟩; fin_cases i
    rw [SetLike.mem_coe, mem_oneAddIdealSubgroup_iff, hweq, add_sub_cancel_left, map_mul,
      radMacaulayCounterexample_nilradical]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  have hker : ∀ w ∈ Subgroup.closure (macaulayNilradicalGenerators MonomialOrder.lex
      radMacaulayCounterexampleIdeal ![X 0 - C 2]),
      ∃ hw : w ∈ oneAddIdealSubgroup (nilradical _) le_rfl, radInvariantHom ⟨w, hw⟩ = 1 := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem w hwg =>
      refine ⟨hgens_sub hwg, ?_⟩
      rw [mem_macaulayNilradicalGenerators_iff] at hwg
      rcases hwg with ⟨t, ht, i, hweq⟩; fin_cases i
      rw [radMacaulayCounterexample_macaulayOrderIdeal] at ht
      change Multiplicative.ofAdd _ = Multiplicative.ofAdd 0; congr 1
      rcases ht with rfl | rfl | rfl
      · have hq : radQuotEquiv (w : P1 ⧸ radMacaulayCounterexampleIdeal) =
            Ideal.Quotient.mk IX3 (1 + Polynomial.X) := by
          have h1 : (w : P1 ⧸ radMacaulayCounterexampleIdeal) =
              1 + Ideal.Quotient.mk radMacaulayCounterexampleIdeal (X 0 - C 2) := by
            simpa [Finsupp.single_zero] using hweq
          rw [h1, map_add, map_one, radQuotEquiv_X_sub_2, map_add, map_one]
        rw [hq, polyModX3Coeff_mk (by omega : 1 ≤ 2), polyModX3Coeff_mk (by omega : 2 ≤ 2)]
        have hc1 : (1 + Polynomial.X : Polynomial ℤ).coeff 1 = 1 := by
          simp [Polynomial.coeff_one, Polynomial.coeff_X]
        have hc2 : (1 + Polynomial.X : Polynomial ℤ).coeff 2 = 0 := by
          simp [Polynomial.coeff_one, Polynomial.coeff_X]
        rw [hc1, hc2]; decide
      · have hq : radQuotEquiv (w : P1 ⧸ radMacaulayCounterexampleIdeal) =
            Ideal.Quotient.mk IX3
              (1 + Polynomial.C 2 * Polynomial.X + Polynomial.X ^ 2) := by
          have h1 : (w : P1 ⧸ radMacaulayCounterexampleIdeal) =
              1 + Ideal.Quotient.mk radMacaulayCounterexampleIdeal (X 0 * (X 0 - C 2)) := by
            simpa [← X_pow_eq_monomial] using hweq
          rw [h1, map_add, map_one, radQuotEquiv_mk, map_mul, map_sub, shiftEquiv_X0, shiftEquiv_C,
            add_sub_cancel_right, ← map_one (Ideal.Quotient.mk IX3), ← map_add]
          congr 1; simp only [map_ofNat]; ring
        rw [hq, polyModX3Coeff_mk (by omega : 1 ≤ 2), polyModX3Coeff_mk (by omega : 2 ≤ 2)]
        have hc1 : (1 + Polynomial.C 2 * Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ).coeff 1 =
            2 := by simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
        have hc2 : (1 + Polynomial.C 2 * Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ).coeff 2 =
            1 := by simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
        rw [hc1, hc2]; decide
      · have hq : radQuotEquiv (w : P1 ⧸ radMacaulayCounterexampleIdeal) =
            Ideal.Quotient.mk IX3
              (1 + Polynomial.C 4 * Polynomial.X + Polynomial.C 4 * Polynomial.X ^ 2 +
                Polynomial.X ^ 3) := by
          have h1 : (w : P1 ⧸ radMacaulayCounterexampleIdeal) =
              1 + Ideal.Quotient.mk radMacaulayCounterexampleIdeal (X 0 ^ 2 * (X 0 - C 2)) := by
            simpa [← X_pow_eq_monomial] using hweq
          rw [h1, map_add, map_one, radQuotEquiv_mk, map_mul, map_pow, map_sub, shiftEquiv_X0,
            shiftEquiv_C, add_sub_cancel_right, ← map_one (Ideal.Quotient.mk IX3), ← map_add]
          congr 1; simp only [map_ofNat]; ring
        rw [hq, polyModX3Coeff_mk (by omega : 1 ≤ 2), polyModX3Coeff_mk (by omega : 2 ≤ 2)]
        have hc1 : (1 + Polynomial.C 4 * Polynomial.X + Polynomial.C 4 * Polynomial.X ^ 2 +
            Polynomial.X ^ 3 : Polynomial ℤ).coeff 1 = 4 := by
          simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
        have hc2 : (1 + Polynomial.C 4 * Polynomial.X + Polynomial.C 4 * Polynomial.X ^ 2 +
            Polynomial.X ^ 3 : Polynomial ℤ).coeff 2 = 4 := by
          simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
        rw [hc1, hc2]; decide
    | one => exact ⟨Subgroup.one_mem _, map_one _⟩
    | mul _ _ _ _ ih1 ih2 =>
      rcases ih1 with ⟨h1, hr1⟩; rcases ih2 with ⟨h2, hr2⟩
      exact ⟨Subgroup.mul_mem _ h1 h2, by
        have := map_mul radInvariantHom ⟨_, h1⟩ ⟨_, h2⟩; rw [hr1, hr2, mul_one] at this; exact this⟩
    | inv _ _ ih =>
      rcases ih with ⟨h1, hr1⟩
      exact ⟨Subgroup.inv_mem _ h1, by
        have := map_inv radInvariantHom ⟨_, h1⟩; rw [hr1, inv_one] at this; exact this⟩
  obtain ⟨hu_mem', hu1⟩ := hker u hcl
  have hqu : radQuotEquiv (u : P1 ⧸ radMacaulayCounterexampleIdeal) =
      Ideal.Quotient.mk IX3 (1 + Polynomial.X ^ 2) := by
    rw [oneAddNilpotentUnit_coe, map_add, map_one, map_pow, map_pow, radQuotEquiv_X_sub_2,
      map_add, map_one, map_pow]
  have hu_val : radInvariantHom ⟨u, hu_mem'⟩ = Multiplicative.ofAdd (2 : ZMod 4) := by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd 2; congr 1
    rw [hqu, polyModX3Coeff_mk (by omega : 1 ≤ 2), polyModX3Coeff_mk (by omega : 2 ≤ 2)]
    have hc1 : (1 + Polynomial.X ^ 2 : Polynomial ℤ).coeff 1 = 0 := by
      simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]
    have hc2 : (1 + Polynomial.X ^ 2 : Polynomial ℤ).coeff 2 = 1 := by
      simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]
    rw [hc1, hc2]; decide
  rw [hu_val] at hu1
  exact absurd (Multiplicative.ofAdd.injective hu1) (by decide)

end Counterexample5

/-! ### Counterexample 6: Smith normal form rank when $m < k$ (`corollary:type`) -/

section Counterexample6

/-- The ideal `I = ⟨x^2⟩ ⊆ ℤ[x]`. -/
noncomputable def typeCorollaryCounterexampleIdeal : Ideal (MvPolynomial (Fin 1) ℤ) :=
  Ideal.span {X 0 ^ 2}

private noncomputable def dualIntEquiv :
    (P1 ⧸ typeCorollaryCounterexampleIdeal) ≃+* TrivSqZeroExt ℤ ℤ := by
  let φ : P1 →+* TrivSqZeroExt ℤ ℤ :=
    MvPolynomial.eval₂Hom (TrivSqZeroExt.inlHom ℤ ℤ) (fun _ ↦ TrivSqZeroExt.inr 1)
  have hφC : ∀ n : ℤ, φ (C n) = TrivSqZeroExt.inl n := fun n ↦
    eval₂Hom_C (TrivSqZeroExt.inlHom ℤ ℤ) _ n
  have hker : typeCorollaryCounterexampleIdeal ≤ RingHom.ker φ := by
    rw [typeCorollaryCounterexampleIdeal, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    apply TrivSqZeroExt.ext <;> simp [φ, sq]
  let fwd : (P1 ⧸ typeCorollaryCounterexampleIdeal) →+* TrivSqZeroExt ℤ ℤ :=
    Ideal.Quotient.lift typeCorollaryCounterexampleIdeal φ (fun _ h ↦ hker h)
  let bwd : TrivSqZeroExt ℤ ℤ →+* (P1 ⧸ typeCorollaryCounterexampleIdeal) :=
    { toFun := fun z ↦ Ideal.Quotient.mk _ (C z.fst + C z.snd * X 0)
      map_one' := by simp
      map_mul' := fun z w ↦ by
        simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, smul_eq_mul, op_smul_eq_smul,
          ← map_mul]
        rw [Ideal.Quotient.eq]
        have heq : (C (z.fst * w.fst) + C (z.fst * w.snd + w.fst * z.snd) * (X 0 : P1)) -
            (C z.fst + C z.snd * X 0) * (C w.fst + C w.snd * X 0) =
            C (-(z.snd * w.snd)) * (X 0 ^ 2) := by
          simp only [map_mul, map_add, map_neg]; ring
        rw [heq]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
      map_zero' := by simp
      map_add' := fun z w ↦ by
        simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, ← map_add]
        congr 1; simp only [map_add]; ring }
  refine RingEquiv.ofRingHom fwd bwd (RingHom.ext fun z ↦ ?_) (RingHom.ext fun q ↦ ?_)
  · change φ (C z.fst + C z.snd * X 0) = z
    have hφX : φ (X 0) = TrivSqZeroExt.inr 1 := by simp [φ]
    rw [map_add, map_mul, hφC, hφC, hφX]
    apply TrivSqZeroExt.ext <;> simp
  · rcases Ideal.Quotient.mk_surjective q with ⟨f, rfl⟩
    change bwd (φ f) = Ideal.Quotient.mk _ f
    induction f using MvPolynomial.induction_on with
    | C c => simp [bwd]
    | add _ _ ih1 ih2 => simp only [map_add, ih1, ih2]
    | mul_X _ i ih =>
      fin_cases i; rw [map_mul, map_mul, ih, map_mul]; congr 1; simp [bwd, φ]

private lemma dualIntEquiv_mk_X0 :
    dualIntEquiv (Ideal.Quotient.mk typeCorollaryCounterexampleIdeal (X 0)) =
      TrivSqZeroExt.inr 1 := by
  change (MvPolynomial.eval₂Hom (TrivSqZeroExt.inlHom ℤ ℤ) (fun _ ↦ TrivSqZeroExt.inr 1)) (X 0) = _
  simp

private def tszeUnitsEquiv :
    (TrivSqZeroExt ℤ ℤ)ˣ ≃* Multiplicative ℤ × Multiplicative (ZMod 2) := by
  have htsze_unit : ∀ u : (TrivSqZeroExt ℤ ℤ)ˣ,
      (u : TrivSqZeroExt ℤ ℤ).fst = 1 ∨ (u : TrivSqZeroExt ℤ ℤ).fst = -1 := fun u ↦ by
    have hmul := congrArg TrivSqZeroExt.fst u.mul_inv
    simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_one] at hmul
    exact Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨_, hmul⟩)
  exact
    { toFun := fun u ↦
        (Multiplicative.ofAdd ((u : TrivSqZeroExt ℤ ℤ).fst * (u : TrivSqZeroExt ℤ ℤ).snd),
         if (u : TrivSqZeroExt ℤ ℤ).fst = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2))
      invFun := fun p ↦
        let s : ℤ := if p.2 = 1 then 1 else -1
        let a : ℤ := Multiplicative.toAdd p.1
        { val := TrivSqZeroExt.inl s + TrivSqZeroExt.inr (s * a)
          inv := TrivSqZeroExt.inl s + TrivSqZeroExt.inr (-(s * a))
          val_inv := by
            have hs2 : s * s = 1 := by dsimp [s]; split_ifs <;> norm_num
            apply TrivSqZeroExt.ext <;> [simp [hs2]; (simp; ring)]
          inv_val := by
            have hs2 : s * s = 1 := by dsimp [s]; split_ifs <;> norm_num
            apply TrivSqZeroExt.ext <;> [simp [hs2]; (simp; ring)] }
      left_inv := fun u ↦ by
        apply Units.ext
        rcases htsze_unit u with h1 | h1 <;> (apply TrivSqZeroExt.ext <;> simp [h1])
      right_inv := fun ⟨p1, p2⟩ ↦ by
        apply Prod.ext
        · dsimp only
          simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
            TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
          split_ifs <;> simp
        · dsimp only
          by_cases hp : p2 = 1
          · simp [hp]
          · have h1 : Multiplicative.toAdd p2 = (1 : ZMod 2) := by
              have := (Multiplicative.toAdd p2).val_lt
              have hval : (Multiplicative.toAdd p2).val = 0 ∨
                  (Multiplicative.toAdd p2).val = 1 := by omega
              rcases hval with hv | hv
              · exfalso; exact hp (by
                  simpa using congrArg Multiplicative.ofAdd ((ZMod.val_eq_zero _).mp hv))
              · rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd p2), hv]; rfl
            have hp1 : p2 = Multiplicative.ofAdd (1 : ZMod 2) := by rw [← h1, ofAdd_toAdd]
            simp [hp1]
      map_mul' := fun u w ↦ by
        rcases htsze_unit u with hu | hu <;> rcases htsze_unit w with hw | hw
        · apply Prod.ext
          · simp [hu, hw, TrivSqZeroExt.snd_mul, ← ofAdd_add, add_comm]
          · simp [hu, hw]
        · apply Prod.ext
          · simp only [Units.val_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, hu, hw,
              Prod.fst_mul, ← ofAdd_add, smul_eq_mul, op_smul_eq_smul]; congr 1; ring
          · simp [hu, hw]
        · apply Prod.ext
          · simp only [Units.val_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, hu, hw,
              Prod.fst_mul, ← ofAdd_add, smul_eq_mul, op_smul_eq_smul]; congr 1; ring
          · simp [hu, hw]
        · apply Prod.ext
          · simp only [Units.val_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, hu, hw,
              Prod.fst_mul, ← ofAdd_add, smul_eq_mul, op_smul_eq_smul]; congr 1; ring
          · simp only [Units.val_mul, TrivSqZeroExt.fst_mul, hu, hw, mul_neg, mul_one, neg_neg,
              ↓reduceIte, Prod.snd_mul]
            change (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd (1 + 1 : ZMod 2)
            decide }

/-- `ℤ[x] / ⟨x^2⟩` is a finite `ℤ`-algebra. -/
theorem typeCorollaryCounterexample_finite :
    Module.Finite ℤ (MvPolynomial (Fin 1) ℤ ⧸ typeCorollaryCounterexampleIdeal) := by
  classical
  have _ : Module.Finite ℤ (TrivSqZeroExt ℤ ℤ) :=
    Module.Finite.of_fg_top ⟨{TrivSqZeroExt.inl (1 : ℤ), TrivSqZeroExt.inr (1 : ℤ)}, by
      rw [eq_top_iff]; intro z _
      have hz : z = z.fst • TrivSqZeroExt.inl (1 : ℤ) + z.snd • TrivSqZeroExt.inr (1 : ℤ) := by
        apply TrivSqZeroExt.ext <;> simp
      rw [hz]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩
  exact Module.Finite.equiv dualIntEquiv.symm.toIntLinearEquiv

/-- Local `CommRing` shortcut for `ℤ[x] / ⟨x^2⟩`, defeq to `Ideal.Quotient.commRing`. -/
noncomputable local instance instCommRingTypeCorollaryQuotient :
    CommRing (MvPolynomial (Fin 1) ℤ ⧸ typeCorollaryCounterexampleIdeal) :=
  Ideal.Quotient.commRing typeCorollaryCounterexampleIdeal

/-- Counterexample to `\label{corollary:type}` (lines 1139–1152): in `R = ℤ[x] / ⟨x^2⟩`,
`g = ![-1, 1 + x̄]` generates `Rˣ` with exponent lattice spanned by `v = ![ ![2, 0] ]`. The
`1 × 2` matrix `Matrix.of v = Matrix.rectDiagonal 1 2 ![2]` has zero diagonal entries equal to `0`,
yet `Rˣ ≃* Multiplicative ℤ × Multiplicative (ZMod 2)` has torsion-free rank `1 = 2 - 1 ≠ 0` and
invariant factors `[2]`. -/
theorem typeCorollaryCounterexample_rank_discrepancy :
    let R := MvPolynomial (Fin 1) ℤ ⧸ typeCorollaryCounterexampleIdeal
    ∃ (g : Fin 2 → Rˣ) (v : Fin 1 → Fin 2 → ℤ),
      Subgroup.closure (Set.range g) = ⊤ ∧
      Submodule.span ℤ (Set.range v) = exponentLattice g ∧
      Matrix.of v = Matrix.rectDiagonal 1 2 ![2] ∧
      (∀ i : Fin 1, Matrix.of v i ⟨i, by omega⟩ ≠ 0) ∧
      Module.finrank ℤ (Additive Rˣ ⧸ Submodule.torsion ℤ (Additive Rˣ)) = 1 ∧
      smithInvariantFactors ![2] = [2] ∧
      Nonempty (Rˣ ≃* Multiplicative ℤ × Multiplicative (ZMod 2)) := by
  intro R
  have hnil : IsNilpotent (Ideal.Quotient.mk typeCorollaryCounterexampleIdeal (X 0)) :=
    ⟨2, by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)⟩
  let g : Fin 2 → Rˣ := ![-1, oneAddNilpotentUnit _ hnil]
  let v : Fin 1 → Fin 2 → ℤ := ![ ![2, 0] ]
  let e : Rˣ ≃* Multiplicative ℤ × Multiplicative (ZMod 2) :=
    (Units.mapEquiv dualIntEquiv.toMulEquiv).trans tszeUnitsEquiv
  have he0 : e (g 0) = (1, Multiplicative.ofAdd (1 : ZMod 2)) := by
    apply Prod.ext
    · change Multiplicative.ofAdd ((dualIntEquiv (-1 : R)).fst * (dualIntEquiv (-1 : R)).snd) = 1
      simp
    · change (if (dualIntEquiv (-1 : R)).fst = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)) =
        Multiplicative.ofAdd (1 : ZMod 2)
      simp
  have he1 : e (g 1) = (Multiplicative.ofAdd 1, 1) := by
    have hg1 : ((g 1 : Rˣ) : R) =
        1 + Ideal.Quotient.mk typeCorollaryCounterexampleIdeal (X 0) :=
      oneAddNilpotentUnit_coe _ hnil
    have hval : dualIntEquiv ((g 1 : Rˣ) : R) =
        TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 1 := by
      rw [hg1, map_add, map_one, dualIntEquiv_mk_X0]; rfl
    apply Prod.ext
    · change Multiplicative.ofAdd
        ((dualIntEquiv ((g 1 : Rˣ) : R)).fst * (dualIntEquiv ((g 1 : Rˣ) : R)).snd) =
        Multiplicative.ofAdd 1
      rw [hval]; simp
    · change (if (dualIntEquiv ((g 1 : Rˣ) : R)).fst = 1 then 1
        else Multiplicative.ofAdd (1 : ZMod 2)) = 1
      rw [hval]; simp
  have hpow_prod : ∀ (p : Multiplicative ℤ × Multiplicative (ZMod 2)) (n : ℤ),
      p ^ n = (p.1 ^ n, p.2 ^ n) := fun p n ↦
    Prod.ext (map_zpow (MonoidHom.fst _ _) p n) (map_zpow (MonoidHom.snd _ _) p n)
  have hgen : Subgroup.closure (Set.range g) = ⊤ := by
    rw [eq_top_iff]; intro u _
    have hu : e u = (e (g 1)) ^ Multiplicative.toAdd (e u).1 *
        (e (g 0)) ^ ((Multiplicative.toAdd (e u).2).val : ℤ) := by
      rw [he1, he0, hpow_prod, hpow_prod]; apply Prod.ext
      · simp [← ofAdd_zsmul]
      · simp only [Prod.snd_mul, one_zpow, one_mul, ← ofAdd_zsmul, zsmul_eq_mul,
          mul_one, Int.cast_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]
    have hu' : u = g 1 ^ Multiplicative.toAdd (e u).1 *
        g 0 ^ ((Multiplicative.toAdd (e u).2).val : ℤ) :=
      e.injective (by simpa [map_mul, map_zpow] using hu)
    rw [hu']
    exact Subgroup.mul_mem _
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self 1)) _)
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self 0)) _)
  have hv : Submodule.span ℤ (Set.range v) = exponentLattice g := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
      rw [SetLike.mem_coe, mem_exponentLattice_iff, Fin.prod_univ_two]
      apply e.injective
      change e (g 0 ^ (2 : ℤ) * g 1 ^ (0 : ℤ)) = e 1
      rw [map_mul, map_zpow, map_zpow, map_one, he0, he1, zpow_zero, mul_one, hpow_prod]
      apply Prod.ext
      · simp
      · simp only [← ofAdd_zsmul, zsmul_eq_mul, mul_one]; decide
    · intro a ha
      rw [mem_exponentLattice_iff, Fin.prod_univ_two] at ha
      have hae := congrArg e ha
      rw [map_mul, map_zpow, map_zpow, map_one, he0, he1, hpow_prod, hpow_prod] at hae
      have h1 : a 1 = 0 := by
        have hfst := congrArg Prod.fst hae
        simp only [Prod.fst_mul, one_zpow, one_mul, Prod.fst_one,
          ← ofAdd_zsmul, zsmul_eq_mul, mul_one] at hfst
        exact Multiplicative.ofAdd.injective hfst
      have h0 : ((2 : ℕ) : ℤ) ∣ a 0 := by
        have hsnd := congrArg Prod.snd hae
        simp only [Prod.snd_mul, one_zpow, mul_one, Prod.snd_one,
          ← ofAdd_zsmul, zsmul_eq_mul, mul_one] at hsnd
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a 0) 2).mp (Multiplicative.ofAdd.injective hsnd)
      rcases h0 with ⟨k, hk⟩
      have ha_eq : a = k • v 0 := by
        ext j; fin_cases j <;> simp [v, hk, h1, mul_comm]
      rw [ha_eq]; exact Submodule.smul_mem _ k (Submodule.subset_span ⟨0, rfl⟩)
  have hrect : Matrix.of v = Matrix.rectDiagonal 1 2 ![2] := by
    ext i j; fin_cases i; fin_cases j
    · simp [v, Matrix.rectDiagonal_apply_same]
    · simp [v, Matrix.rectDiagonal_apply_ne]
  have hsnf := unitGroup_rank_and_invariantFactors_of_smithNormalForm
    (U := (1 : GL (Fin 1) ℤ)) (V := (1 : GL (Fin 2) ℤ)) (d := ![2])
    hgen hv le_rfl (by omega)
    (fun i ↦ by fin_cases i; decide)
    (fun i j _ ↦ by fin_cases i; fin_cases j; exact dvd_rfl)
    (by simp [hrect])
  have hinv : smithInvariantFactors ![2] = [2] := by
    rw [smithInvariantFactors_def]; decide
  refine ⟨g, v, hgen, hv, hrect, fun i ↦ by fin_cases i; simp [v], hsnf.1, hinv, ⟨e⟩⟩

end Counterexample6

end Papers.arxiv_2405_07002
