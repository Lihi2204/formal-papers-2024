module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, George E. Andrews,
   Roberto Tauraso, "Further study on MacMahon-type sums of divisors", arXiv:2409.20400v1,
   https://arxiv.org/abs/2409.20400, DOI: https://doi.org/10.1007/s40993-024-00611-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20400.ThetaAltFormulas

import PaperLib.AlgebraicGeometry.ModularCurve.CongruenceIndex
import PaperLib.NumberTheory.LSeries.HurwitzDirichlet
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Mathlib.NumberTheory.ModularForms.Cusps
import TauCeti.Algebra.Module.ZLattice.RootLattice
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.Basic
import TauCeti.NumberTheory.ModularForms.Degeneracy
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.ConstantTerm
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.Normalized
import TauCeti.NumberTheory.ModularForms.SturmBound
import TauCeti.NumberTheory.ModularForms.ThetaSeries.GeneralLevel
import TauCeti.NumberTheory.ModularForms.ThetaSeries.RealModel

/-!
# Section 7 Base Cases (Lemma 7.1), Weight-1 Modularity, and Example 7.1(1)

Completes Section 7 (`lines 560–587`, excluding `Example 7.1(2,3)` and `Proposition 7.1`) of
`main.tex`, proving Hirschhorn's $A_2$ identity, Lemma 7.1(2,3), weight-$1$ mixed
quasimodularity of $U_1(1, e^{2\pi i \tau})$ on
$\Gamma_1(3)$ and $U_1(-1, e^{2\pi i \tau})$ on $\Gamma_1(6)$, and Example 7.1(1).

## Main declarations

- `a2ThetaSeries_eq_one_add_six_mul_macMahonSeries`,
  `a2ThetaSeries_ne_hirschhorn_verbatim_at_one_half`, `not_forall_hirschhorn_verbatim`:
  Hirschhorn's identity (`line 568`, with the second-denominator typo repaired), proved by
  matching the weight-$1$ $A_2$ lattice theta series and the normalized weight-$1$ Eisenstein series
  on $\Gamma_1(3)$ via the Sturm bound, together with its $q = 1/2$ and universal refutations.
- `macMahonSeries_one_one_eq_theta`, `macMahonUpper_one_one_eq_theta`,
  `macMahonUpper_one_one_mem_mixedQuasiModularSubmodule`: Lemma 7.1(2) and
  weight-$1$ mixed quasimodularity of $U_1(1, e^{2\pi i \tau})$ on $\Gamma_1(3)$.
- `macMahonSeries_neg_one_one_eq_theta`, `macMahonUpper_neg_one_one_eq_theta`,
  `macMahonUpper_neg_one_one_mem_mixedQuasiModularSubmodule`: Lemma 7.1(3)
  and weight-$1$ mixed quasimodularity of $U_1(-1, e^{2\pi i \tau})$ on $\Gamma_1(6)$ via
  level-raising by $d = 2$.
- `thetaThreeSeries_mul_cube`, `thetaThreeUpper_mul_three`: Example 7.1(1) (`line 583`),
  $\theta_3(q)\theta_3(q^3) = 2 U_1(1, q) + 4 U_1(1, q^4) + 1$.

## Source correspondence

- `main.tex` (`arXiv:2409.20400v1`), Section 7 (lines 560–587):
  - Lemma 7.1 (`\label{basecases}`, lines 560–579):
    `a2ThetaSeries_eq_one_add_six_mul_macMahonSeries`,
    `a2ThetaSeries_ne_hirschhorn_verbatim_at_one_half`, `not_forall_hirschhorn_verbatim`,
    `macMahonSeries_one_one_eq_theta`, `macMahonUpper_one_one_eq_theta`,
    `macMahonSeries_neg_one_one_eq_theta`, `macMahonUpper_neg_one_one_eq_theta`.
  - Example 7.1(1) (line 583): `thetaThreeSeries_mul_cube`, `thetaThreeUpper_mul_three`.

## Formalization Notes

- **Line 568**: `main.tex` prints $\sum_{n \ge 1} \frac{q^{3n-1}}{1 - q^{3n-2}}$ in the second
  Lambert term of Hirschhorn's identity instead of $\sum_{n \ge 1} \frac{q^{3n-1}}{1 - q^{3n-1}}$
  (matching line 525); `a2ThetaSeries_ne_hirschhorn_verbatim_at_one_half` and
  `not_forall_hirschhorn_verbatim` refute the verbatim formula at $q = 1/2$, while
  `a2ThetaSeries_eq_one_add_six_mul_macMahonSeries` formalizes the true identity
  $\sum_{a, b \in \mathbb{Z}} q^{a^2 + ab + b^2} = 1 + 6 U_1(1, q)$.
-/

public noncomputable section

open UpperHalfPlane hiding I
open Complex Real Filter ModularForm Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped Topology MatrixGroups ModularForm

namespace Papers.arxiv_2409_20400

/-! ### Hirschhorn's $A_2$ Identity, Lemma 7.1(2), and Weight-$1$ Modularity on $\Gamma_1(3)$ -/

private def a2Quad (p : ℤ × ℤ) : ℕ := (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2).toNat

private lemma a2Quad_coe (p : ℤ × ℤ) : (a2Quad p : ℤ) = p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 :=
  Int.toNat_of_nonneg (by nlinarith [sq_nonneg (2 * p.1 + p.2), sq_nonneg p.2])

private lemma tsum_sum_eq' {α β : Type*} {f : α ⊕ β → ℂ} (h : Summable f) :
    (∑' x, f x) = (∑' a, f (Sum.inl a)) + ∑' b, f (Sum.inr b) := by
  let isL : α ⊕ β → Bool := Sum.isLeft
  have hfib := h.hasSum.tsum_fiberwise isL
  rw [← hfib.tsum_eq, tsum_fintype, Fintype.sum_bool]
  let eT : α ≃ isL ⁻¹' {true} :=
    { toFun := fun a ↦ ⟨Sum.inl a, rfl⟩
      invFun := fun p ↦ match h : p.1 with
        | Sum.inl a => a
        | Sum.inr _ => False.elim (by have hp := p.2; simp [isL, h] at hp)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ by cases x with
        | inl _ => rfl
        | inr _ => simp [isL] at hx }
  let eF : β ≃ isL ⁻¹' {false} :=
    { toFun := fun b ↦ ⟨Sum.inr b, rfl⟩
      invFun := fun p ↦ match h : p.1 with
        | Sum.inl _ => False.elim (by have hp := p.2; simp [isL, h] at hp)
        | Sum.inr b => b
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ by cases x with
        | inl _ => simp [isL] at hx
        | inr _ => rfl }
  rw [← eT.tsum_eq, ← eF.tsum_eq]; rfl

private def a2FormGamma1Three : ModularForm ((Gamma1 3).map (mapGL ℝ)) 1 :=
  let M := TauCeti.IntegralLattice.typeARootLattice 2
  let hpos := TauCeti.IntegralLattice.isPosDef_typeARootLattice 2
  let hEven := (M.isEven_realModel_iff hpos).mpr (TauCeti.IntegralLattice.isEven_typeARootLattice 2)
  have hdim : Module.finrank ℝ (M.RealModelSpace hpos) = 2 * 1 := by
    rw [TauCeti.IntegralLattice.RealModelSpace.finrank_eq,
      Module.finrank_eq_card_basis (TauCeti.IntegralLattice.typeASimpleRootBasis 2)]; simp
  ModularForm.mcast rfl (ZLattice.thetaFormOfLevel hEven hdim)
    (by rw [TauCeti.IntegralLattice.level_realModel_typeARootLattice_two])

private def eisensteinGamma1Three : ModularForm ((Gamma1 3).map (mapGL ℝ)) 1 :=
  (6 : ℂ) • TauCeti.EisensteinSeries.normalizedCharE1MF (1 : DirichletCharacter ℂ 1)
    DirichletCharacter.oddCharModThree (by norm_num : 1 * 3 ∣ 3)

private lemma eisensteinGamma1Three_qExpansion :
    qExpansion 1 eisensteinGamma1Three =
      (6 : ℂ) • qExpansion 1
        (TauCeti.EisensteinSeries.normalizedCharE1MF (1 : DirichletCharacter ℂ 1)
          DirichletCharacter.oddCharModThree (by norm_num : 1 * 3 ∣ 3)) :=
  ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map 3) (6 : ℂ)
    (TauCeti.EisensteinSeries.normalizedCharE1MF (1 : DirichletCharacter ℂ 1)
      DirichletCharacter.oddCharModThree (by norm_num : 1 * 3 ∣ 3))

private lemma eisensteinGamma1Three_coeff_zero :
    (qExpansion 1 eisensteinGamma1Three).coeff 0 = 1 := by
  have hpar : (1 : DirichletCharacter ℂ 1) (-1) * DirichletCharacter.oddCharModThree (-1) = -1 := by
    rw [DirichletCharacter.odd_oddCharModThree]; simp
  rw [eisensteinGamma1Three_qExpansion, PowerSeries.coeff_smul, smul_eq_mul,
    TauCeti.EisensteinSeries.qExpansion_normalizedCharE1MF_coeff_zero _ _ _ hpar
      DirichletCharacter.isPrimitive_oddCharModThree]
  have hB1 : DirichletCharacter.oddCharModThree.generalizedBernoulli 1 = -(1 / 3 : ℂ) := by
    rw [DirichletCharacter.generalizedBernoulli_one_of_ne_one
      DirichletCharacter.oddCharModThree_ne_one,
      show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have h0 : DirichletCharacter.oddCharModThree 0 = 0 := by
      rw [DirichletCharacter.oddCharModThree_apply]; simp
    have h1 : DirichletCharacter.oddCharModThree 1 = 1 := by
      rw [DirichletCharacter.oddCharModThree_apply]; simp
    have h2 : DirichletCharacter.oddCharModThree 2 = -1 := DirichletCharacter.oddCharModThree_two
    rw [h0, h1, h2]
    have hv0 : ((0 : ZMod 3).val : ℚ) = 0 := by decide
    have hv1 : ((1 : ZMod 3).val : ℚ) = 1 := by decide
    have hv2 : ((2 : ZMod 3).val : ℚ) = 2 := by decide
    rw [hv0, hv1, hv2]; norm_num
  simp [hB1]; norm_num

private lemma eisensteinGamma1Three_coeff_succ (m : ℕ) :
    (qExpansion 1 eisensteinGamma1Three).coeff (m + 1) =
      6 * ∑ d ∈ (m + 1).divisors, DirichletCharacter.oddCharModThree d := by
  have hpar : (1 : DirichletCharacter ℂ 1) (-1) * DirichletCharacter.oddCharModThree (-1) = -1 := by
    rw [DirichletCharacter.odd_oddCharModThree]; simp
  rw [eisensteinGamma1Three_qExpansion, PowerSeries.coeff_smul, smul_eq_mul,
    TauCeti.EisensteinSeries.qExpansion_normalizedCharE1MF_coeff _ _ _ hpar
      DirichletCharacter.isPrimitive_oddCharModThree (Nat.succ_ne_zero m),
    DirichletCharacter.twistedDivisorSum_apply]
  simp

private lemma a2_rep_eq_ncard (m : ℕ) :
    (TauCeti.IntegralLattice.typeARootLattice 2).representationNumber (2 * (m : ℚ)) =
      Set.ncard {p : ℤ × ℤ | a2Quad p = m} := by
  rw [TauCeti.IntegralLattice.representationNumber_def]
  have hmem : ∀ a b : ℤ, (![(a : ℚ), (-b : ℚ)] : Fin 2 → ℚ) ∈
      (TauCeti.IntegralLattice.typeARootLattice 2).carrier := fun a b ↦ by
    rw [TauCeti.IntegralLattice.mem_typeARootLattice_carrier_iff]
    intro i; fin_cases i
    · exact ⟨a, rfl⟩
    · exact ⟨-b, by simp⟩
  have hform : ∀ a b : ℤ, (TauCeti.IntegralLattice.typeARootLattice 2).norm ![(a : ℚ), (-b : ℚ)] =
      2 * ((a ^ 2 + a * b + b ^ 2 : ℤ) : ℚ) := fun a b ↦ by
    rw [TauCeti.IntegralLattice.norm_apply, TauCeti.IntegralLattice.typeARootLattice_form_apply,
      CartanMatrix.A_two]
    simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    push_cast; ring
  let toPair : TauCeti.IntegralLattice.typeARootLattice 2 → ℤ × ℤ := fun x ↦
    (((TauCeti.IntegralLattice.mem_typeARootLattice_carrier_iff 2 x.1).mp x.2 0).choose,
      -(((TauCeti.IntegralLattice.mem_typeARootLattice_carrier_iff 2 x.1).mp x.2 1).choose))
  refine Set.ncard_congr (fun x _ ↦ toPair x) (fun x hx ↦ ?_) (fun x y _ _ hxy ↦ ?_)
    (fun ⟨a, b⟩ hab ↦ ?_)
  · set a := ((TauCeti.IntegralLattice.mem_typeARootLattice_carrier_iff 2 x.1).mp x.2 0).choose
    set b := -((TauCeti.IntegralLattice.mem_typeARootLattice_carrier_iff 2 x.1).mp x.2 1).choose
    have ha : (a : ℚ) = x.1 0 :=
      ((TauCeti.IntegralLattice.mem_typeARootLattice_carrier_iff 2 x.1).mp x.2 0).choose_spec
    have hb : (-b : ℚ) = x.1 1 := by
      have hspec :=
        ((TauCeti.IntegralLattice.mem_typeARootLattice_carrier_iff 2 x.1).mp x.2 1).choose_spec
      simp only [b, Int.cast_neg, neg_neg]; exact hspec
    have hx_eq : x.1 = ![(a : ℚ), (-b : ℚ)] := by
      ext i; fin_cases i
      · exact ha.symm
      · exact hb.symm
    have hnorm : (TauCeti.IntegralLattice.typeARootLattice 2).norm x.1 = 2 * (m : ℚ) :=
      TauCeti.IntegralLattice.mem_vectorsOfNorm.mp hx
    rw [hx_eq, hform a b] at hnorm
    have hq : ((a ^ 2 + a * b + b ^ 2 : ℤ) : ℚ) = (m : ℚ) := by linarith
    have hint : a ^ 2 + a * b + b ^ 2 = (m : ℤ) := by exact_mod_cast hq
    change a2Quad (a, b) = m
    have hc := a2Quad_coe (a, b); dsimp only at hc; omega
  · apply Subtype.ext; ext i
    have h0 : ((TauCeti.IntegralLattice.mem_typeARootLattice_carrier_iff 2 x.1).mp x.2 0).choose =
        ((TauCeti.IntegralLattice.mem_typeARootLattice_carrier_iff 2 y.1).mp y.2 0).choose :=
      congrArg Prod.fst hxy
    have h1 : ((TauCeti.IntegralLattice.mem_typeARootLattice_carrier_iff 2 x.1).mp x.2 1).choose =
        ((TauCeti.IntegralLattice.mem_typeARootLattice_carrier_iff 2 y.1).mp y.2 1).choose := by
      have h2 := congrArg Prod.snd hxy; dsimp [toPair] at h2; omega
    fin_cases i
    · change x.1 0 = y.1 0
      rw [← ((TauCeti.IntegralLattice.mem_typeARootLattice_carrier_iff 2 x.1).mp x.2 0).choose_spec,
        ← ((TauCeti.IntegralLattice.mem_typeARootLattice_carrier_iff 2 y.1).mp y.2 0).choose_spec,
        h0]
    · change x.1 1 = y.1 1
      rw [← ((TauCeti.IntegralLattice.mem_typeARootLattice_carrier_iff 2 x.1).mp x.2 1).choose_spec,
        ← ((TauCeti.IntegralLattice.mem_typeARootLattice_carrier_iff 2 y.1).mp y.2 1).choose_spec,
        h1]
  · let v : TauCeti.IntegralLattice.typeARootLattice 2 := ⟨![(a : ℚ), (-b : ℚ)], hmem a b⟩
    refine ⟨v, ?_, ?_⟩
    · rw [TauCeti.IntegralLattice.mem_vectorsOfNorm]
      change (TauCeti.IntegralLattice.typeARootLattice 2).norm ![(a : ℚ), (-b : ℚ)] = 2 * (m : ℚ)
      rw [hform a b]
      have hab' : a ^ 2 + a * b + b ^ 2 = (m : ℤ) := by
        have hc := a2Quad_coe (a, b); have hm : a2Quad (a, b) = m := hab; dsimp only at hc; omega
      rw [hab']; push_cast; rfl
    · refine Prod.ext ?_ ?_
      · have h0 :=
          ((TauCeti.IntegralLattice.mem_typeARootLattice_carrier_iff 2 v.1).mp v.2 0).choose_spec
        have h0' :
            (((TauCeti.IntegralLattice.mem_typeARootLattice_carrier_iff 2 v.1).mp v.2 0).choose :
              ℚ) = (a : ℚ) := by rw [h0]; simp [v]
        exact_mod_cast h0'
      · have h1 :=
          ((TauCeti.IntegralLattice.mem_typeARootLattice_carrier_iff 2 v.1).mp v.2 1).choose_spec
        have h1' :
            (((TauCeti.IntegralLattice.mem_typeARootLattice_carrier_iff 2 v.1).mp v.2 1).choose :
              ℚ) = (-b : ℚ) := by rw [h1]; simp [v]
        have h1z :
            ((TauCeti.IntegralLattice.mem_typeARootLattice_carrier_iff 2 v.1).mp v.2 1).choose =
              -b := by exact_mod_cast h1'
        change -((TauCeti.IntegralLattice.mem_typeARootLattice_carrier_iff 2 v.1).mp v.2 1).choose =
          b
        rw [h1z, neg_neg]

private lemma a2FormGamma1Three_eq_eisenstein : a2FormGamma1Three = eisensteinGamma1Three := by
  have hc0_A2 : (qExpansion 1 a2FormGamma1Three).coeff 0 = 1 := by
    rw [a2FormGamma1Three, ModularForm.qExpansion_mcast, ZLattice.coe_thetaFormOfLevel,
      TauCeti.IntegralLattice.IsEven.qExpansion_thetaSeries_realModel_coeff
        (TauCeti.IntegralLattice.isEven_typeARootLattice 2)
        (TauCeti.IntegralLattice.isPosDef_typeARootLattice 2) 0,
      a2_rep_eq_ncard 0]
    have hset : {p : ℤ × ℤ | a2Quad p = 0} = {(0, 0)} := by
      ext ⟨a, b⟩; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · intro h
        have hc := a2Quad_coe (a, b); rw [h, Nat.cast_zero] at hc; dsimp only at hc
        have hb : b = 0 := by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
        subst hb; exact ⟨by nlinarith [sq_nonneg a], rfl⟩
      · rintro ⟨rfl, rfl⟩; simp [a2Quad]
    rw [hset, Set.ncard_singleton]; norm_num
  have hsub : a2FormGamma1Three - eisensteinGamma1Three = 0 := by
    refine ModularForm.sturm_bound_finiteIndex_SL2Z _ ?_
    have hidx : (Gamma1 3).index = 8 := by
      rw [CongruenceSubgroup.Gamma1_index_congruence_index, Nat.dedekindPsi_three,
        Nat.totient_prime Nat.prime_three]
    have hw : ((Gamma1 3).map (mapGL ℝ)).strictWidthInfty = 1 :=
      CongruenceSubgroup.strictWidthInfty_Gamma1 3
    rw [hidx, hw]; norm_num
    refine lt_of_lt_of_le (by exact_mod_cast Nat.zero_lt_one)
      (PowerSeries.nat_le_order _ 1 fun i hi ↦ ?_)
    have hi0 : i = 0 := by omega
    subst hi0
    have hqsub : qExpansion 1 (a2FormGamma1Three - eisensteinGamma1Three) =
        qExpansion 1 a2FormGamma1Three - qExpansion 1 eisensteinGamma1Three :=
      ModularForm.qExpansion_sub one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map 3)
        a2FormGamma1Three eisensteinGamma1Three
    rw [hqsub, map_sub, hc0_A2, eisensteinGamma1Three_coeff_zero, sub_self]
  exact sub_eq_zero.mp hsub

private lemma hasSum_oddCharModThree_divisors {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun m : ℕ ↦ (∑ d ∈ (m + 1).divisors, DirichletCharacter.oddCharModThree d) *
      q ^ (m + 1)) (macMahonSeries 1 1 q) := by
  let F : ℕ × ℕ → ℂ := fun p ↦
    DirichletCharacter.oddCharModThree ((p.1 : ZMod 3) + 1) * q ^ ((p.1 + 1) * (p.2 + 1))
  have hF_sum : Summable F := by
    have hprod : Summable fun p : ℕ × ℕ ↦ ‖q‖ ^ p.1 * ‖q‖ ^ p.2 :=
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_of_nonneg
        (summable_geometric_of_lt_one (norm_nonneg q) hq)
        (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨a, b⟩ ↦ ?_) hprod).of_norm
    dsimp only [F]; rw [norm_mul, norm_pow, ← pow_add]
    have hχ : ‖DirichletCharacter.oddCharModThree ((a : ZMod 3) + 1)‖ ≤ 1 := by
      rw [DirichletCharacter.oddCharModThree_apply]; split_ifs <;> norm_num
    calc ‖DirichletCharacter.oddCharModThree ((a : ZMod 3) + 1)‖ * ‖q‖ ^ ((a + 1) * (b + 1))
        ≤ 1 * ‖q‖ ^ (a + b) := mul_le_mul hχ
          (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)) (by positivity) zero_le_one
      _ = ‖q‖ ^ (a + b) := one_mul _
  have hrow_sum : (∑' p : ℕ × ℕ, F p) = macMahonSeries 1 1 q := by
    rw [hF_sum.tsum_prod]
    have hrow : ∀ d : ℕ, (∑' j : ℕ, F (d, j)) =
        DirichletCharacter.oddCharModThree ((d : ZMod 3) + 1) *
          (q ^ (d + 1) / (1 - q ^ (d + 1))) := fun d ↦ by
      have hlt : ‖q ^ (d + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero d)
      dsimp only [F]
      rw [tsum_mul_left, div_eq_mul_inv,
        ← ((hasSum_geometric_of_norm_lt_one hlt).mul_left _).tsum_eq]
      congr 1; exact tsum_congr fun j ↦ by rw [← pow_mul, mul_add, mul_one, pow_add, mul_comm]
    simp_rw [hrow]
    let e3 : ℕ × Fin 3 ≃ ℕ :=
      { toFun := fun p ↦ 3 * p.1 + p.2.1
        invFun := fun n ↦ (n / 3, ⟨n % 3, Nat.mod_lt n (by norm_num)⟩)
        left_inv := fun ⟨k, r⟩ ↦ by ext <;> dsimp <;> omega
        right_inv := fun n ↦ by dsimp; omega }
    have hs_d : Summable fun d : ℕ ↦
        DirichletCharacter.oddCharModThree ((d : ZMod 3) + 1) *
          (q ^ (d + 1) / (1 - q ^ (d + 1))) :=
      hF_sum.prod.congr hrow
    have hs_e3 : Summable fun p : ℕ × Fin 3 ↦
        DirichletCharacter.oddCharModThree ((e3 p : ZMod 3) + 1) *
          (q ^ (e3 p + 1) / (1 - q ^ (e3 p + 1))) :=
      e3.summable_iff.mpr hs_d
    rw [← e3.tsum_eq, hs_e3.tsum_prod, macMahonSeries_one_one_eq_lambert_mod_three hq]
    refine tsum_congr fun k ↦ ?_
    rw [tsum_fintype, Fin.sum_univ_three]
    have h3 : (3 : ZMod 3) = 0 := by decide
    have h0 : DirichletCharacter.oddCharModThree (3 * (k : ZMod 3) + 0 + 1) = 1 := by
      rw [h3, zero_mul, add_zero, zero_add, DirichletCharacter.oddCharModThree_apply]; simp
    have h1 : DirichletCharacter.oddCharModThree (3 * (k : ZMod 3) + 1 + 1) = -1 := by
      rw [h3, zero_mul, zero_add, show (1 : ZMod 3) + 1 = 2 by decide,
        DirichletCharacter.oddCharModThree_two]
    have h2 : DirichletCharacter.oddCharModThree (3 * (k : ZMod 3) + 2 + 1) = 0 := by
      rw [h3, zero_mul, zero_add, show (2 : ZMod 3) + 1 = 0 by decide,
        DirichletCharacter.oddCharModThree_apply]; simp
    simp only [e3, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
    rw [h0, h1, h2]; ring
  let φ : ℕ × ℕ → ℕ := fun p ↦ (p.1 + 1) * (p.2 + 1) - 1
  have hfib := hF_sum.hasSum.tsum_fiberwise φ
  rw [hrow_sum] at hfib
  refine hfib.congr_fun fun m ↦ ?_
  let ef : (φ ⁻¹' {m}) ≃ {d : ℕ // d ∈ (m + 1).divisors} :=
    { toFun := fun p ↦ ⟨p.1.1 + 1, Nat.mem_divisors.mpr
        ⟨⟨p.1.2 + 1, by
            have h := Set.mem_singleton_iff.mp p.2; dsimp [φ] at h
            have hpos : 1 ≤ (p.1.1 + 1) * (p.1.2 + 1) :=
              Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
            omega⟩,
          Nat.succ_ne_zero m⟩⟩
      invFun := fun d ↦ ⟨(d.1 - 1, (m + 1) / d.1 - 1), by
        obtain ⟨⟨k, hk⟩, _⟩ := Nat.mem_divisors.mp d.2
        have hd_pos : 1 ≤ d.1 := Nat.pos_of_mem_divisors d.2
        have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk
        have hdiv : (m + 1) / d.1 = k := by
          calc (m + 1) / d.1 = (d.1 * k) / d.1 := congrArg (· / d.1) hk
            _ = k := Nat.mul_div_cancel_left _ hd_pos
        change ((d.1 - 1) + 1) * (((m + 1) / d.1 - 1) + 1) - 1 = m
        rw [Nat.sub_add_cancel hd_pos, hdiv, Nat.sub_add_cancel hk_pos, ← hk]; omega⟩
      left_inv := fun ⟨⟨a, b⟩, hp⟩ ↦ Subtype.ext <| Prod.ext (by simp) <| by
        have h := Set.mem_singleton_iff.mp hp; dsimp [φ] at h
        have hpos : 1 ≤ (a + 1) * (b + 1) := Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos b)
        have hm : m + 1 = (a + 1) * (b + 1) := by omega
        dsimp only
        rw [hm, Nat.mul_div_cancel_left _ (Nat.succ_pos a)]; omega
      right_inv := fun ⟨d, hd⟩ ↦ Subtype.ext <| Nat.sub_add_cancel (Nat.pos_of_mem_divisors hd) }
  rw [← ef.symm.tsum_eq, tsum_fintype, Finset.sum_mul,
    ← Finset.sum_coe_sort (m + 1).divisors
      (fun d ↦ DirichletCharacter.oddCharModThree d * q ^ (m + 1))]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hd_pos : 1 ≤ d.1 := Nat.pos_of_mem_divisors d.2
  obtain ⟨k, hk⟩ := (Nat.mem_divisors.mp d.2).1
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk
  have hdiv : (m + 1) / d.1 = k := by
    calc (m + 1) / d.1 = (d.1 * k) / d.1 := congrArg (· / d.1) hk
      _ = k := Nat.mul_div_cancel_left _ hd_pos
  have hd_cast : (((d.1 - 1 : ℕ) : ZMod 3) + 1) = (d.1 : ZMod 3) := by
    have hnat : (d.1 - 1) + 1 = d.1 := Nat.sub_add_cancel hd_pos
    simpa [Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast (R := ZMod 3)) hnat
  dsimp only [ef, Equiv.coe_fn_symm_mk, F]
  rw [Nat.sub_add_cancel hd_pos, hdiv, Nat.sub_add_cancel hk_pos, ← hk, hd_cast]

private lemma hasSum_eisensteinGamma1Three {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun m : ℕ ↦ (qExpansion 1 eisensteinGamma1Three).coeff m * q ^ m)
      (1 + 6 * macMahonSeries 1 1 q) := by
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, pow_zero, mul_one,
    eisensteinGamma1Three_coeff_zero, add_sub_cancel_left]
  refine ((hasSum_oddCharModThree_divisors hq).mul_left 6).congr_fun fun m ↦ ?_
  rw [eisensteinGamma1Three_coeff_succ, mul_assoc]

/-- **Hirschhorn's $A_2$ identity (`line 568`, with the second-denominator typo repaired)**:
for $\|q\| < 1$,
$$\sum_{a, b \in \mathbb{Z}} q^{a^2 + ab + b^2} = 1 + 6 U_1(1, q).$$ -/
theorem a2ThetaSeries_eq_one_add_six_mul_macMahonSeries {q : ℂ} (hq : ‖q‖ < 1) :
    a2ThetaSeries q = 1 + 6 * macMahonSeries 1 1 q := by
  have hs : Summable fun p : ℤ × ℤ ↦ q ^ a2Quad p := summable_a2ThetaSeries_term hq
  have hfib_A2 : HasSum (fun m : ℕ ↦
      ((TauCeti.IntegralLattice.typeARootLattice 2).representationNumber (2 * (m : ℚ)) : ℂ) *
        q ^ m) (a2ThetaSeries q) := by
    rw [a2ThetaSeries_def]
    refine (hs.hasSum.tsum_fiberwise a2Quad).congr_fun fun m ↦ ?_
    have hfin : (a2Quad ⁻¹' {m}).Finite := by
      refine Set.Finite.subset ((Finset.Icc (-(2 * (m : ℤ))) (2 * (m : ℤ))).product
        (Finset.Icc (-(2 * (m : ℤ))) (2 * (m : ℤ)))).finite_toSet fun ⟨a, b⟩ hab ↦ ?_
      have hc := a2Quad_coe (a, b); have hm : a2Quad (a, b) = m := hab
      dsimp only at hc
      have ha2 : a ^ 2 ≤ 2 * (m : ℤ) := by nlinarith [sq_nonneg (a + b), sq_nonneg b]
      have hb2 : b ^ 2 ≤ 2 * (m : ℤ) := by nlinarith [sq_nonneg (a + b), sq_nonneg a]
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩,
          Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩⟩)
    have : Finite (a2Quad ⁻¹' {m}) := hfin.to_subtype
    let _ : Fintype (a2Quad ⁻¹' {m}) := Fintype.ofFinite _
    rw [a2_rep_eq_ncard m, tsum_fintype, Finset.sum_congr rfl fun p _ ↦
      congrArg (q ^ ·) (Set.mem_singleton_iff.mp p.2), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; rfl
  have hcoeff_eq : ∀ m : ℕ,
      ((TauCeti.IntegralLattice.typeARootLattice 2).representationNumber (2 * (m : ℚ)) : ℂ) =
        (qExpansion 1 eisensteinGamma1Three).coeff m := fun m ↦ by
    have h1 := congrArg (fun f : ModularForm ((Gamma1 3).map (mapGL ℝ)) 1 ↦
      (qExpansion 1 f).coeff m) a2FormGamma1Three_eq_eisenstein
    rw [a2FormGamma1Three, ModularForm.qExpansion_mcast, ZLattice.coe_thetaFormOfLevel,
      TauCeti.IntegralLattice.IsEven.qExpansion_thetaSeries_realModel_coeff
        (TauCeti.IntegralLattice.isEven_typeARootLattice 2)
        (TauCeti.IntegralLattice.isPosDef_typeARootLattice 2) m] at h1
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h1
  exact hfib_A2.unique ((hasSum_eisensteinGamma1Three hq).congr_fun fun m ↦ by rw [hcoeff_eq m])

private lemma summable_one_half_pow_div_one_sub (a b : ℕ) (hb : 1 ≤ b) :
    Summable fun n : ℕ ↦ (1 / 2 : ℂ) ^ (3 * n + a) / (1 - (1 / 2 : ℂ) ^ (3 * n + b)) := by
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left 2)).of_norm
  have h12 : ‖(1 / 2 : ℂ) ^ (3 * n + b)‖ ≤ 1 / 2 := by
    rw [norm_pow]; simpa using pow_le_pow_of_le_one (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (by omega : 1 ≤ 3 * n + b)
  have hden : (1 / 2 : ℝ) ≤ ‖1 - (1 / 2 : ℂ) ^ (3 * n + b)‖ := by
    have hs := norm_sub_norm_le (1 : ℂ) ((1 / 2 : ℂ) ^ (3 * n + b))
    rw [norm_one] at hs; linarith
  have hnum : ‖(1 / 2 : ℂ) ^ (3 * n + a)‖ ≤ (1 / 2 : ℝ) ^ n := by
    rw [norm_pow]; simpa using pow_le_pow_of_le_one (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (by omega : n ≤ 3 * n + a)
  rw [norm_div]
  calc ‖(1 / 2 : ℂ) ^ (3 * n + a)‖ / ‖1 - (1 / 2 : ℂ) ^ (3 * n + b)‖
      ≤ (1 / 2 : ℝ) ^ n / (1 / 2) := div_le_div₀ (by positivity) hnum (by norm_num) hden
    _ = 2 * (1 / 2 : ℝ) ^ n := by ring

/-- **Counterexample to verbatim Hirschhorn formula (`main.tex` line 568)** at $q = 1 / 2$:
using denominator $1 - q^{3n-2}$ instead of $1 - q^{3n-1}$ in the second sum strictly increases
the subtracted series. -/
theorem a2ThetaSeries_ne_hirschhorn_verbatim_at_one_half :
    a2ThetaSeries (1 / 2 : ℂ) ≠
      1 + 6 * ((∑' n : ℕ, (1 / 2 : ℂ) ^ (3 * n + 1) / (1 - (1 / 2 : ℂ) ^ (3 * n + 1))) -
        ∑' n : ℕ, (1 / 2 : ℂ) ^ (3 * n + 2) / (1 - (1 / 2 : ℂ) ^ (3 * n + 1))) := by
  intro heq
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have htrue := a2ThetaSeries_eq_one_add_six_mul_macMahonSeries hq
  rw [macMahonSeries_one_one_eq_lambert_mod_three hq] at htrue
  have hs1 := summable_one_half_pow_div_one_sub 1 1 le_rfl
  have hs2 := summable_one_half_pow_div_one_sub 2 2 (by omega)
  have hs2' := summable_one_half_pow_div_one_sub 2 1 le_rfl
  rw [hs1.tsum_sub hs2] at htrue
  have hdiff :
      (∑' n : ℕ, (1 / 2 : ℂ) ^ (3 * n + 2) / (1 - (1 / 2 : ℂ) ^ (3 * n + 2))) =
        ∑' n : ℕ, (1 / 2 : ℂ) ^ (3 * n + 2) / (1 - (1 / 2 : ℂ) ^ (3 * n + 1)) := by
    linear_combination (htrue.symm.trans heq) / (-6)
  have hc_eq : ∀ a b : ℕ,
      (fun n : ℕ ↦ (1 / 2 : ℂ) ^ (3 * n + a) / (1 - (1 / 2 : ℂ) ^ (3 * n + b))) =
        fun n : ℕ ↦ (((1 / 2 : ℝ) ^ (3 * n + a) / (1 - (1 / 2 : ℝ) ^ (3 * n + b)) : ℝ) : ℂ) :=
    fun a b ↦ funext fun n ↦ by push_cast; rfl
  have hre := congrArg Complex.re hdiff
  have hs2_r : Summable fun n : ℕ ↦
      (1 / 2 : ℝ) ^ (3 * n + 2) / (1 - (1 / 2 : ℝ) ^ (3 * n + 2)) := by
    have h := Complex.reCLM.hasSum (by rw [hc_eq] at hs2; exact hs2.hasSum)
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using h.summable
  have hs2'_r : Summable fun n : ℕ ↦
      (1 / 2 : ℝ) ^ (3 * n + 2) / (1 - (1 / 2 : ℝ) ^ (3 * n + 1)) := by
    have h := Complex.reCLM.hasSum (by rw [hc_eq] at hs2'; exact hs2'.hasSum)
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using h.summable
  have hr2 : (∑' n : ℕ, (1 / 2 : ℂ) ^ (3 * n + 2) / (1 - (1 / 2 : ℂ) ^ (3 * n + 2))).re =
      ∑' n : ℕ, (1 / 2 : ℝ) ^ (3 * n + 2) / (1 - (1 / 2 : ℝ) ^ (3 * n + 2)) := by
    have h := Complex.reCLM.hasSum (by rw [hc_eq] at hs2; exact hs2.hasSum)
    rw [hc_eq]
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using h.tsum_eq.symm
  have hr2' : (∑' n : ℕ, (1 / 2 : ℂ) ^ (3 * n + 2) / (1 - (1 / 2 : ℂ) ^ (3 * n + 1))).re =
      ∑' n : ℕ, (1 / 2 : ℝ) ^ (3 * n + 2) / (1 - (1 / 2 : ℝ) ^ (3 * n + 1)) := by
    have h := Complex.reCLM.hasSum (by rw [hc_eq] at hs2'; exact hs2'.hasSum)
    rw [hc_eq]
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using h.tsum_eq.symm
  rw [hr2, hr2'] at hre
  have hlt : ∀ n : ℕ,
      (1 / 2 : ℝ) ^ (3 * n + 2) / (1 - (1 / 2 : ℝ) ^ (3 * n + 2)) <
        (1 / 2 : ℝ) ^ (3 * n + 2) / (1 - (1 / 2 : ℝ) ^ (3 * n + 1)) := fun n ↦ by
    have hnum_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (3 * n + 2) := by positivity
    have hpow_lt : (1 / 2 : ℝ) ^ (3 * n + 2) < (1 / 2 : ℝ) ^ (3 * n + 1) :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hden_pos : (0 : ℝ) < 1 - (1 / 2 : ℝ) ^ (3 * n + 1) := by
      have hle : (1 / 2 : ℝ) ^ (3 * n + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    exact div_lt_div_of_pos_left hnum_pos hden_pos (by linarith)
  exact (hs2_r.tsum_lt_tsum (fun n ↦ (hlt n).le) (hlt 0) hs2'_r).ne hre

/-- **Universal refutation of the verbatim `main.tex` line-568 claim**: Hirschhorn's formula
with denominator $1 - q^{3n-2}$ in the second sum fails on the open unit disk. -/
theorem not_forall_hirschhorn_verbatim :
    ¬ ∀ q : ℂ, ‖q‖ < 1 →
      a2ThetaSeries q =
        1 + 6 * ((∑' n : ℕ, q ^ (3 * n + 1) / (1 - q ^ (3 * n + 1))) -
          ∑' n : ℕ, q ^ (3 * n + 2) / (1 - q ^ (3 * n + 1))) :=
  fun h ↦ a2ThetaSeries_ne_hirschhorn_verbatim_at_one_half (h (1 / 2) (by norm_num))

/-- **Lemma 7.1(2) (`\label{basecases}`, line 563)** on $\|q\| < 1$:
$$U_1(1, q) = \frac{\theta_2(q)\theta_2(q^3) + \theta_3(q)\theta_3(q^3) - 1}{6}.$$ -/
theorem macMahonSeries_one_one_eq_theta {q : ℂ} (hq : ‖q‖ < 1) :
    macMahonSeries 1 1 q =
      (thetaTwoProdSeries q + thetaThreeSeries q * thetaThreeSeries (q ^ 3) - 1) / 6 := by
  have h1 := a2ThetaSeries_eq_one_add_six_mul_macMahonSeries hq
  rw [a2ThetaSeries_eq_thetaTwoProd_add_thetaThree hq] at h1
  linear_combination -h1 / 6

/-- Upper half-plane form of **Lemma 7.1(2) (`\label{basecases}`, line 563)**. -/
theorem macMahonUpper_one_one_eq_theta (τ : ℍ) :
    macMahonUpper 1 1 τ =
      (thetaTwoUpper τ * thetaTwoUpper ⟨3 * (τ : ℂ), by
          simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 3) τ.im_pos⟩ +
        thetaThreeUpper τ * thetaThreeUpper ⟨3 * (τ : ℂ), by
          simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 3) τ.im_pos⟩ - 1) / 6 := by
  rw [macMahonUpper_apply, macMahonSeries_one_one_eq_theta
    (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos),
    ← a2ThetaSeries_eq_thetaTwoProd_add_thetaThree
      (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos),
    a2ThetaSeries_qParam_eq]

private lemma coe_eisensteinGamma1Three_apply (τ : ℍ) :
    eisensteinGamma1Three τ = 1 + 6 * macMahonUpper 1 1 τ := by
  have h1 := ModularForm.hasSum_qExpansion (f := eisensteinGamma1Three) one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 3) τ
  have h2 := hasSum_eisensteinGamma1Three (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos)
  rw [← macMahonUpper_apply] at h2
  exact h1.unique h2

/-- Weight-$1$ mixed quasimodularity of $U_1(1, e^{2\pi i \tau})$ on $\Gamma_1(3)$. -/
theorem macMahonUpper_one_one_mem_mixedQuasiModularSubmodule :
    macMahonUpper 1 1 ∈ mixedQuasiModularSubmodule (Gamma1 3) 1 := by
  have hE : (⇑eisensteinGamma1Three : ℍ → ℂ) ∈ mixedQuasiModularSubmodule (Gamma1 3) 1 :=
    mem_mixedQuasiModularSubmodule_of_mem_quasiModularSubmodule le_rfl (p := 0)
      (mem_quasiModularSubmodule_zero_iff.mpr ⟨eisensteinGamma1Three, rfl⟩)
  have hEq : macMahonUpper 1 1 =
      (1 / 6 : ℂ) • ((⇑eisensteinGamma1Three : ℍ → ℂ) - Function.const ℍ 1) := by
    ext τ; simp only [Pi.smul_apply, Pi.sub_apply, Function.const_apply, smul_eq_mul,
      coe_eisensteinGamma1Three_apply]; ring
  rw [hEq]
  exact Submodule.smul_mem _ _ (sub_mem hE (const_mem_mixedQuasiModularSubmodule _ _ _))

/-! ### Lemma 7.1(3) and Weight-$1$ Modularity of $U_1(-1, q)$ on $\Gamma_1(6)$ -/

/-- **Lemma 7.1(3) (`\label{basecases}`, line 564)** on $\|q\| < 1$:
$$U_1(-1, q) = \frac{2\theta_2(q^2)\theta_2(q^6) + 2\theta_3(q^2)\theta_3(q^6) +
  \theta_2(q)\theta_2(q^3) + \theta_3(q)\theta_3(q^3) - 3}{6}.$$ -/
theorem macMahonSeries_neg_one_one_eq_theta {q : ℂ} (hq : ‖q‖ < 1) :
    macMahonSeries (-1) 1 q =
      (2 * thetaTwoProdSeries (q ^ 2) + 2 * thetaThreeSeries (q ^ 2) * thetaThreeSeries (q ^ 6) +
        thetaTwoProdSeries q + thetaThreeSeries q * thetaThreeSeries (q ^ 3) - 3) / 6 := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hdiff := macMahonSeries_neg_one_one_sub_one_one hq
  rw [macMahonSeries_one_one_eq_theta hq, macMahonSeries_one_one_eq_theta hq2,
    show (q ^ 2) ^ 3 = q ^ 6 by ring] at hdiff
  linear_combination hdiff

/-- Upper half-plane form of **Lemma 7.1(3) (`\label{basecases}`, line 564)**. -/
theorem macMahonUpper_neg_one_one_eq_theta (τ : ℍ) :
    macMahonUpper (-1) 1 τ =
      (2 * thetaTwoUpper ⟨2 * (τ : ℂ), by
          simpa [Complex.mul_im] using mul_pos two_pos τ.im_pos⟩ *
        thetaTwoUpper ⟨6 * (τ : ℂ), by
          simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 6) τ.im_pos⟩ +
        2 * thetaThreeUpper ⟨2 * (τ : ℂ), by
          simpa [Complex.mul_im] using mul_pos two_pos τ.im_pos⟩ *
        thetaThreeUpper ⟨6 * (τ : ℂ), by
          simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 6) τ.im_pos⟩ +
        thetaTwoUpper τ * thetaTwoUpper ⟨3 * (τ : ℂ), by
          simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 3) τ.im_pos⟩ +
        thetaThreeUpper τ * thetaThreeUpper ⟨3 * (τ : ℂ), by
          simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 3) τ.im_pos⟩ - 3) / 6 := by
  let τ2 : ℍ := ⟨2 * (τ : ℂ), by simpa [Complex.mul_im] using mul_pos two_pos τ.im_pos⟩
  have hq2 : Function.Periodic.qParam 1 τ ^ 2 = Function.Periodic.qParam 1 τ2 := by
    rw [Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1; dsimp [τ2]; ring
  have h3τ2 : (⟨3 * (τ2 : ℂ), by
      simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 3) τ2.im_pos⟩ : ℍ) =
      ⟨6 * (τ : ℂ), by simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 6) τ.im_pos⟩ :=
    UpperHalfPlane.ext (by change (3 : ℂ) * (2 * (τ : ℂ)) = 6 * (τ : ℂ); ring)
  have hdiff := macMahonSeries_neg_one_one_sub_one_one
    (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos)
  rw [hq2] at hdiff
  have h1 := macMahonUpper_one_one_eq_theta τ
  have h2 := macMahonUpper_one_one_eq_theta τ2
  rw [h3τ2] at h2
  rw [macMahonUpper_apply] at h1 h2 ⊢
  linear_combination hdiff + h1 + 2 * h2

/-- Weight-$1$ mixed quasimodularity of $U_1(-1, e^{2\pi i \tau})$ on $\Gamma_1(6)$, obtained
from `macMahonUpper 1 1` via level-raising by $d = 2$ and line 578. -/
theorem macMahonUpper_neg_one_one_mem_mixedQuasiModularSubmodule :
    macMahonUpper (-1) 1 ∈ mixedQuasiModularSubmodule (Gamma1 6) 1 := by
  let f1 : ModularForm ((Gamma1 6).map (mapGL ℝ)) 1 :=
    eisensteinGamma1Three.restrict (Gamma1_map_le_Gamma1_map_of_dvd (by norm_num : 3 ∣ 6))
  let f2 : ModularForm ((Gamma1 6).map (mapGL ℝ)) 1 :=
    TauCeti.ModularForm.levelRaise 2
      (TauCeti.Gamma1_map_le_conjAct_scaleGL_of_dvd (by norm_num : 2 * 3 ∣ 6))
      eisensteinGamma1Three
  have hf1 : (⇑f1 : ℍ → ℂ) ∈ mixedQuasiModularSubmodule (Gamma1 6) 1 :=
    mem_mixedQuasiModularSubmodule_of_mem_quasiModularSubmodule le_rfl (p := 0)
      (mem_quasiModularSubmodule_zero_iff.mpr ⟨f1, rfl⟩)
  have hf2 : (⇑f2 : ℍ → ℂ) ∈ mixedQuasiModularSubmodule (Gamma1 6) 1 :=
    mem_mixedQuasiModularSubmodule_of_mem_quasiModularSubmodule le_rfl (p := 0)
      (mem_quasiModularSubmodule_zero_iff.mpr ⟨f2, rfl⟩)
  have hEq : macMahonUpper (-1) 1 =
      (1 / 6 : ℂ) • ((⇑f1 : ℍ → ℂ) + (2 : ℂ) • (⇑f2 : ℍ → ℂ) - Function.const ℍ 3) := by
    ext τ
    have hq2 : Function.Periodic.qParam 1 ((TauCeti.scaleGL 2 • τ : ℍ) : ℂ) =
        Function.Periodic.qParam 1 τ ^ 2 := by
      rw [Function.Periodic.qParam, Function.Periodic.qParam, TauCeti.coe_scaleGL_smul,
        ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hdiff := macMahonSeries_neg_one_one_sub_one_one
      (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos)
    have hv1 : f1 τ = 1 + 6 * macMahonUpper 1 1 τ := coe_eisensteinGamma1Three_apply τ
    have hv2 : f2 τ = 1 + 6 * macMahonSeries 1 1 (Function.Periodic.qParam 1 τ ^ 2) := by
      change TauCeti.ModularForm.levelRaise 2 _ eisensteinGamma1Three τ = _
      rw [TauCeti.ModularForm.levelRaise_apply, coe_eisensteinGamma1Three_apply,
        macMahonUpper_apply, hq2]
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Function.const_apply, smul_eq_mul,
      hv1, hv2, macMahonUpper_apply]
    linear_combination hdiff
  rw [hEq]
  exact Submodule.smul_mem _ _ (sub_mem (add_mem hf1 (Submodule.smul_mem _ _ hf2))
    (const_mem_mixedQuasiModularSubmodule _ _ _))

/-! ### Example 7.1(1) (`line 583`): $\theta_3(q)\theta_3(q^3) = 2 U_1(1, q) + 4 U_1(1, q^4) + 1$ -/

private lemma tsum_a2_cosets {q : ℂ} (hq : ‖q‖ < 1) :
    3 * (thetaThreeSeries q * thetaThreeSeries (q ^ 3)) =
      a2ThetaSeries q + 2 * a2ThetaSeries (q ^ 4) := by
  have hs : Summable fun p : ℤ × ℤ ↦ q ^ a2Quad p := summable_a2ThetaSeries_term hq
  let c : ℤ × ℤ → Fin 2 × Fin 2 := fun p ↦
    (if p.1 % 2 = 0 then 0 else 1, if p.2 % 2 = 0 then 0 else 1)
  have hfib := hs.hasSum.tsum_fiberwise c
  have htot : a2ThetaSeries q =
      (∑' p : c ⁻¹' {(0, 0)}, q ^ a2Quad p.1) + (∑' p : c ⁻¹' {(1, 0)}, q ^ a2Quad p.1) +
        (∑' p : c ⁻¹' {(0, 1)}, q ^ a2Quad p.1) + ∑' p : c ⁻¹' {(1, 1)}, q ^ a2Quad p.1 := by
    have hsum := hfib.tsum_eq
    rw [tsum_fintype, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two] at hsum
    rw [a2ThetaSeries_def]
    change (∑' p : ℤ × ℤ, q ^ a2Quad p) = _
    linear_combination -hsum
  have h00 : (∑' p : c ⁻¹' {(0, 0)}, q ^ a2Quad p.1) = a2ThetaSeries (q ^ 4) := by
    let e00 : ℤ × ℤ ≃ c ⁻¹' {(0, 0)} :=
      { toFun := fun p ↦ ⟨(2 * p.1, 2 * p.2), by change c _ = (0, 0); simp [c]⟩
        invFun := fun p ↦ (p.1.1 / 2, p.1.2 / 2)
        left_inv := fun ⟨a, b⟩ ↦ by ext <;> dsimp <;> omega
        right_inv := fun ⟨⟨a, b⟩, hp⟩ ↦ by
          have h1 : a % 2 = 0 ∧ b % 2 = 0 := by
            have := Set.mem_singleton_iff.mp hp
            simp only [c, Prod.mk.injEq] at this
            constructor <;> (by_contra h; simp [h] at this)
          exact Subtype.ext (Prod.ext (by dsimp; omega) (by dsimp; omega)) }
    rw [← e00.tsum_eq, a2ThetaSeries_def]
    refine tsum_congr fun ⟨a, b⟩ ↦ ?_
    rw [← pow_mul]; congr 1
    have h1 := a2Quad_coe (2 * a, 2 * b); have h2 := a2Quad_coe (a, b)
    have h4 : (a2Quad (2 * a, 2 * b) : ℤ) = 4 * (a2Quad (a, b) : ℤ) := by
      rw [h1, h2]; dsimp only; ring
    dsimp only [e00, Equiv.coe_fn_mk, a2Quad] at h4 ⊢; omega
  have h01 : (∑' p : c ⁻¹' {(0, 1)}, q ^ a2Quad p.1) = ∑' p : c ⁻¹' {(1, 0)}, q ^ a2Quad p.1 := by
    let e01 : c ⁻¹' {(0, 1)} ≃ c ⁻¹' {(1, 0)} :=
      { toFun := fun p ↦ ⟨(p.1.2, p.1.1), by
          change c (p.1.2, p.1.1) = (1, 0)
          have h := Set.mem_singleton_iff.mp p.2
          simp only [c, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩⟩
        invFun := fun p ↦ ⟨(p.1.2, p.1.1), by
          change c (p.1.2, p.1.1) = (0, 1)
          have h := Set.mem_singleton_iff.mp p.2
          simp only [c, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    rw [← e01.tsum_eq]; exact tsum_congr fun ⟨⟨a, b⟩, _⟩ ↦ by
      congr 1; have h1 := a2Quad_coe (b, a); have h2 := a2Quad_coe (a, b)
      have heq : (a2Quad (b, a) : ℤ) = (a2Quad (a, b) : ℤ) := by rw [h1, h2]; dsimp only; ring
      dsimp only [e01, Equiv.coe_fn_mk]; omega
  have h11 : (∑' p : c ⁻¹' {(1, 1)}, q ^ a2Quad p.1) = ∑' p : c ⁻¹' {(1, 0)}, q ^ a2Quad p.1 := by
    let e11 : c ⁻¹' {(1, 1)} ≃ c ⁻¹' {(1, 0)} :=
      { toFun := fun p ↦ ⟨(p.1.1, -p.1.1 - p.1.2), by
          change c _ = (1, 0)
          have h := Set.mem_singleton_iff.mp p.2; simp only [c, Prod.mk.injEq] at h
          have ha : p.1.1 % 2 ≠ 0 := fun h0 ↦ by simp [h0] at h
          have hb : p.1.2 % 2 ≠ 0 := fun h0 ↦ by simp [h0] at h
          have hab : (-p.1.1 - p.1.2) % 2 = 0 := by omega
          simp only [c, ha, hab, ↓reduceIte]⟩
        invFun := fun p ↦ ⟨(p.1.1, -p.1.1 - p.1.2), by
          change c _ = (1, 1)
          have h := Set.mem_singleton_iff.mp p.2; simp only [c, Prod.mk.injEq] at h
          have ha : p.1.1 % 2 ≠ 0 := fun h0 ↦ by simp [h0] at h
          have hb : p.1.2 % 2 = 0 := by by_contra h0; simp [h0] at h
          have hab : (-p.1.1 - p.1.2) % 2 ≠ 0 := by omega
          simp only [c, ha, hab, ↓reduceIte]⟩
        left_inv := fun ⟨⟨a, b⟩, _⟩ ↦ Subtype.ext (Prod.ext rfl (by ring))
        right_inv := fun ⟨⟨a, b⟩, _⟩ ↦ Subtype.ext (Prod.ext rfl (by ring)) }
    rw [← e11.tsum_eq]; exact tsum_congr fun ⟨⟨a, b⟩, _⟩ ↦ by
      congr 1; have h1 := a2Quad_coe (a, -a - b); have h2 := a2Quad_coe (a, b)
      have heq : (a2Quad (a, -a - b) : ℤ) = (a2Quad (a, b) : ℤ) := by rw [h1, h2]; dsimp only; ring
      dsimp only [e11, Equiv.coe_fn_mk]; omega
  have heven_b : thetaThreeSeries q * thetaThreeSeries (q ^ 3) =
      (∑' p : c ⁻¹' {(0, 0)}, q ^ a2Quad p.1) + ∑' p : c ⁻¹' {(1, 0)}, q ^ a2Quad p.1 := by
    let eB : ℤ × ℤ ≃ (c ⁻¹' {(0, 0)}) ⊕ (c ⁻¹' {(1, 0)}) :=
      { toFun := fun p ↦
          if h : (p.1 - p.2) % 2 = 0 then
            Sum.inl ⟨(p.1 - p.2, 2 * p.2), by change c _ = (0, 0); simp [c, h]⟩
          else
            Sum.inr ⟨(p.1 - p.2, 2 * p.2), by
              change c _ = (1, 0); simp only [c, h, Int.mul_emod_right, ↓reduceIte]⟩
        invFun
          | Sum.inl p => (p.1.1 + p.1.2 / 2, p.1.2 / 2)
          | Sum.inr p => (p.1.1 + p.1.2 / 2, p.1.2 / 2)
        left_inv := fun ⟨n, m⟩ ↦ by
          by_cases h : (n - m) % 2 = 0 <;>
            simp [h, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
        right_inv
          | Sum.inl ⟨⟨a, b⟩, hp⟩ => by
            have h := Set.mem_singleton_iff.mp hp; simp only [c, Prod.mk.injEq] at h
            have ha : a % 2 = 0 := by by_contra h0; simp [h0] at h
            have hb : b % 2 = 0 := by by_contra h0; simp [h0] at h
            simp only [add_sub_cancel_right, ha, ↓reduceDIte]
            exact congrArg Sum.inl (Subtype.ext (Prod.ext rfl (by dsimp; omega)))
          | Sum.inr ⟨⟨a, b⟩, hp⟩ => by
            have h := Set.mem_singleton_iff.mp hp; simp only [c, Prod.mk.injEq] at h
            have ha : a % 2 ≠ 0 := fun h0 ↦ by simp [h0] at h
            have hb : b % 2 = 0 := by by_contra h0; simp [h0] at h
            simp only [add_sub_cancel_right, ha, ↓reduceDIte]
            exact congrArg Sum.inr (Subtype.ext (Prod.ext rfl (by dsimp; omega))) }
    have ha2_even (n m : ℤ) : a2Quad (n - m, 2 * m) = (n ^ 2).toNat + 3 * (m ^ 2).toNat := by
      have h1 : (a2Quad (n - m, 2 * m) : ℤ) = n ^ 2 + 3 * m ^ 2 := by
        rw [a2Quad_coe]; dsimp only; ring
      have hn := Int.toNat_of_nonneg (sq_nonneg n)
      have hm := Int.toNat_of_nonneg (sq_nonneg m)
      omega
    have hsum_L : Summable fun p : ℤ × ℤ ↦ q ^ ((p.1 ^ 2).toNat + 3 * (p.2 ^ 2).toNat) :=
      (hs.comp_injective (i := fun p : ℤ × ℤ ↦ (p.1 - p.2, 2 * p.2)) fun ⟨a1, b1⟩ ⟨a2, b2⟩ h ↦ by
        simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)).congr fun ⟨n, m⟩ ↦ by
          dsimp only [Function.comp_apply]; rw [ha2_even]
    let gSum : (c ⁻¹' {(0, 0)}) ⊕ (c ⁻¹' {(1, 0)}) → ℂ :=
      Sum.elim (fun p ↦ q ^ a2Quad p.1) (fun p ↦ q ^ a2Quad p.1)
    have hg_eq : ∀ p : ℤ × ℤ, gSum (eB p) = q ^ ((p.1 ^ 2).toNat + 3 * (p.2 ^ 2).toNat) :=
      fun ⟨n, m⟩ ↦ by
        dsimp only [gSum, eB, Equiv.coe_fn_mk]
        split_ifs <;> exact congrArg (q ^ ·) (ha2_even n m)
    have hsum_g : Summable gSum := eB.summable_iff.mp (hsum_L.congr fun p ↦ (hg_eq p).symm)
    have hval : (∑' p : ℤ × ℤ, q ^ ((p.1 ^ 2).toNat + 3 * (p.2 ^ 2).toNat)) =
        thetaThreeSeries q * thetaThreeSeries (q ^ 3) := by
      rw [hsum_L.tsum_prod]
      simp_rw [pow_add, tsum_mul_left, tsum_mul_right, pow_mul, thetaThreeSeries_def]
    rw [← hval, ← tsum_congr hg_eq, eB.tsum_eq, tsum_sum_eq' hsum_g]; rfl
  rw [h01, h11, h00] at htot
  rw [h00] at heven_b
  linear_combination 3 * heven_b - htot

/-- **Example 7.1(1) (`line 583`)** on $\|q\| < 1$:
$$\theta_3(q)\theta_3(q^3) = 2 U_1(1, q) + 4 U_1(1, q^4) + 1.$$ -/
theorem thetaThreeSeries_mul_cube {q : ℂ} (hq : ‖q‖ < 1) :
    thetaThreeSeries q * thetaThreeSeries (q ^ 3) =
      2 * macMahonSeries 1 1 q + 4 * macMahonSeries 1 1 (q ^ 4) + 1 := by
  have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h1 := tsum_a2_cosets hq
  rw [a2ThetaSeries_eq_one_add_six_mul_macMahonSeries hq,
    a2ThetaSeries_eq_one_add_six_mul_macMahonSeries hq4] at h1
  linear_combination h1 / 3

/-- Upper half-plane form of **Example 7.1(1) (`line 583`)**:
$\theta_3(e^{2\pi i \tau})\theta_3(e^{6\pi i \tau}) =
  2 U_1(1, e^{2\pi i \tau}) + 4 U_1(1, e^{8\pi i \tau}) + 1$. -/
theorem thetaThreeUpper_mul_three (τ : ℍ) :
    thetaThreeUpper τ * thetaThreeUpper ⟨3 * (τ : ℂ), by
        simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 3) τ.im_pos⟩ =
      2 * macMahonUpper 1 1 τ +
        4 * macMahonUpper 1 1 ⟨4 * (τ : ℂ), by
          simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 4) τ.im_pos⟩ + 1 := by
  have hq3 : Function.Periodic.qParam 1 τ ^ 3 =
      Function.Periodic.qParam 1 (⟨3 * (τ : ℂ), by
        simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 3) τ.im_pos⟩ : ℍ) := by
    rw [Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hq4 : Function.Periodic.qParam 1 τ ^ 4 =
      Function.Periodic.qParam 1 (⟨4 * (τ : ℂ), by
        simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 4) τ.im_pos⟩ : ℍ) := by
    rw [Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [thetaThreeUpper_def, thetaThreeUpper_def, macMahonUpper_apply, macMahonUpper_apply,
    ← hq3, ← hq4]
  exact thetaThreeSeries_mul_cube (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos)

end Papers.arxiv_2409_20400

end
