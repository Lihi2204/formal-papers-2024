module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soniya Takshak, Giorgos Kapetanakis,
   Rajendra Kumar Sharma, "$\mathbb{F}_q$-primitive points on varieties over finite fields",
   arXiv:2410.03836 (v1), https://arxiv.org/abs/2410.03836. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.NumberTheory.MulChar.Basic

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveZetaEuler
import PaperLib.NumberTheory.ArithmeticGeometry.HasseWeilZeta
import PaperLib.NumberTheory.ExponentialSum.KummerCount
import PaperLib.NumberTheory.ExponentialSum.MonicEuler
import PaperLib.NumberTheory.ExponentialSum.MonicLSeries
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.SplittingField.Construction
import Papers.arxiv_2410_03836.AdjoinRootNorm
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Trace.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified
import TauCeti.FieldTheory.FunctionField.Place.Extension.Radical
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Residue
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.FieldTheory.Kummer.Extension

/-!
# Cochrane–Pinner / Stepanov Character Sum Bound for Rational Functions
This module formalizes Lemma 2.2 (`\label{Stepnov}`) of Takshak, Kapetanakis, and Sharma
(`arXiv:2410.03836v1`), the Cochrane–Pinner / Stepanov character sum bound for rational functions
over a finite field $\mathbb{F}_q$:
For a multiplicative character $\chi$ of $\mathbb{F}_q$ of order $d \mid q - 1$, a rational
function $R \in \mathbb{F}_q(X)$, and a finite set $S \subset \mathbb{F}_q[X]$ of monic
irreducible polynomials containing all monic irreducible factors of $R.\mathrm{num}$ and
$R.\mathrm{denom}$, if $R \ne c G^d$ for all $c \in \mathbb{F}_q^\times$ and $G \in
\mathbb{F}_q(X)$, then
$$
  \left\|\sum_{\substack{\alpha \in \mathbb{F}_q \\ R.\mathrm{denom}(\alpha) \ne 0}}
    \chi\!\left(\frac{R.\mathrm{num}(\alpha)}{R.\mathrm{denom}(\alpha)}\right)\right\|
  \le \left(\sum_{P \in S} \deg P - 1\right)\sqrt{q}.
$$
## Main declarations
- `Papers.«arxiv-2410.03836».norm_sum_mulChar_ratFunc_le`
- `Papers.«arxiv-2410.03836».norm_sum_mulChar_div_poly_le`
-/

@[expose] public section

open Polynomial Finset TauCeti ExponentialSum
open scoped BigOperators IntermediateField PowerSeries

namespace Papers.arxiv_2410_03836

/-! ### 1. Stepanov character weight, factorization, and CRT $L$-series polynomiality -/

section StepanovLSeries

private lemma eq_C_leadingCoeff_mul_prod_pow_of_factors {F : Type*} [Field F]
    {S : Finset F[X]} (hS_mon : ∀ P ∈ S, P.Monic) (hS_irr : ∀ P ∈ S, Irreducible P)
    {f : F[X]} (hf0 : f ≠ 0) (hS_dvd : ∀ P : F[X], P.Monic → Irreducible P → P ∣ f → P ∈ S) :
    f = C f.leadingCoeff * ∏ P ∈ S, P ^ multiplicity P f := by
      classical
  induction hn : f.natDegree using Nat.strongRecOn generalizing f with
  | ind d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have hmult : ∀ P ∈ S, multiplicity P f = 0 := fun P hP ↦
        multiplicity_eq_zero_of_not_dvd fun hdvd ↦ by
          have := natDegree_le_of_dvd hdvd hf0
          have := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible (hS_irr P hP)); omega
      rw [leadingCoeff, hn, prod_eq_one (fun P hP ↦ by
        rw [hmult P hP, pow_zero]), mul_one, ← eq_C_of_natDegree_eq_zero hn]
    · have hnu : ¬ IsUnit f := by
        rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hf0, hn]; exact_mod_cast hd_pos.ne'
      obtain ⟨p, hpi, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hf0
      have hplc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hpi.ne_zero
      have hu : IsUnit (C p.leadingCoeff⁻¹ : F[X]) :=
        isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hplc))
      generalize hP₀_def : C p.leadingCoeff⁻¹ * p = P₀; have hP₀_mon : P₀.Monic := by
        rw [← hP₀_def, Polynomial.Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hplc]
      have hP₀_irr : Irreducible P₀ :=
        hP₀_def ▸ (associated_unit_mul_left p _ hu).symm.irreducible hpi
      have hP₀_dvd : P₀ ∣ f := hP₀_def ▸ (associated_unit_mul_left p _ hu).dvd_iff_dvd_left.mpr hpd
      have hP₀_mem : P₀ ∈ S := hS_dvd P₀ hP₀_mon hP₀_irr hP₀_dvd; obtain ⟨g, rfl⟩ := hP₀_dvd
      have hg0 : g ≠ 0 := right_ne_zero_of_mul hf0; have hP₀_pos : 0 < P₀.natDegree :=
        natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hP₀_irr)
      have hdeg_g : g.natDegree < d := by
        rw [← hn, Polynomial.natDegree_mul hP₀_mon.ne_zero hg0]; omega
      rw [leadingCoeff_mul, hP₀_mon.leadingCoeff, one_mul]
      conv_lhs => rw [ih g.natDegree hdeg_g hg0
        (fun P hPm hPi hPd ↦ hS_dvd P hPm hPi (hPd.trans (dvd_mul_left _ _))) rfl]
      rw [← mul_left_comm, ← mul_prod_erase S _ hP₀_mem, ← mul_prod_erase S _ hP₀_mem]; congr 1
      rw [multiplicity_mul hP₀_irr.prime (FiniteMultiplicity.of_not_isUnit hP₀_irr.not_isUnit hf0),
        multiplicity_self (FiniteMultiplicity.of_not_isUnit hP₀_irr.not_isUnit hP₀_mon.ne_zero),
        add_comm, pow_succ, mul_assoc, mul_left_comm P₀]
      refine congrArg (fun z ↦ P₀ ^ multiplicity P₀ g * (P₀ * z)) (prod_congr rfl fun P hP ↦ ?_)
      obtain ⟨hne, hPS⟩ := mem_erase.mp hP
      have hndvd : ¬ P ∣ P₀ := fun hdvd ↦ hne <| eq_of_monic_of_associated (hS_mon P hPS) hP₀_mon
        ((hS_irr P hPS).associated_of_dvd hP₀_irr hdvd)
      rw [multiplicity_mul (hS_irr P hPS).prime
          (FiniteMultiplicity.of_not_isUnit (hS_irr P hPS).not_isUnit hf0),
        multiplicity_eq_zero_of_not_dvd hndvd, zero_add]

private noncomputable def stepanovWeight {F : Type*} [Field F]
    (ψ : MulChar F ℂ) (S : Finset F[X]) (f₁ f₂ : F[X]) (g : F[X]) : ℂ := by
  classical
  exact if ∀ P ∈ S, ¬ P ∣ g then
    ψ (Algebra.norm F (AdjoinRoot.mk g f₁) * (Algebra.norm F (AdjoinRoot.mk g f₂))⁻¹) else 0

private lemma stepanovWeight_of_forall_not_dvd {F : Type*} [Field F]
    (ψ : MulChar F ℂ) {S : Finset F[X]} (f₁ f₂ g : F[X]) (hndvd : ∀ P ∈ S, ¬ P ∣ g) :
    stepanovWeight ψ S f₁ f₂ g =
      ψ (Algebra.norm F (AdjoinRoot.mk g f₁) * (Algebra.norm F (AdjoinRoot.mk g f₂))⁻¹) := by
  classical
  dsimp only [stepanovWeight]; exact ite_eq_left_iff.mpr fun hn ↦ absurd hndvd hn

private lemma stepanovWeight_of_exists_dvd {F : Type*} [Field F]
    (ψ : MulChar F ℂ) {S : Finset F[X]} (f₁ f₂ g : F[X]) (hdvd : ∃ P ∈ S, P ∣ g) :
    stepanovWeight ψ S f₁ f₂ g = 0 := by
  classical
  dsimp only [stepanovWeight]
  exact ite_eq_right_iff.mpr fun hn ↦ by
    obtain ⟨P, hP, hPg⟩ := hdvd; exact absurd hPg (hn P hP)

private lemma stepanovWeight_one {F : Type*} [Field F]
    (ψ : MulChar F ℂ) {S : Finset F[X]} (hS_irr : ∀ P ∈ S, Irreducible P) (f₁ f₂ : F[X]) :
    stepanovWeight ψ S f₁ f₂ 1 = 1 := by
  rw [stepanovWeight_of_forall_not_dvd ψ f₁ f₂ 1 fun P hP hdvd ↦
      (hS_irr P hP).not_isUnit (isUnit_of_dvd_one hdvd),
    norm_adjoinRoot_one, norm_adjoinRoot_one, inv_one, mul_one, map_one]

private lemma stepanovWeight_mul {F : Type*} [Field F]
    (ψ : MulChar F ℂ) {S : Finset F[X]} (hS_irr : ∀ P ∈ S, Irreducible P) (f₁ f₂ : F[X])
    {g₁ g₂ : F[X]} (hg₁ : g₁.Monic) (hg₂ : g₂.Monic) :
    stepanovWeight ψ S f₁ f₂ (g₁ * g₂) =
      stepanovWeight ψ S f₁ f₂ g₁ * stepanovWeight ψ S f₁ f₂ g₂ := by
  by_cases h1 : ∀ P ∈ S, ¬ P ∣ g₁
  · by_cases h2 : ∀ P ∈ S, ¬ P ∣ g₂
    · have h12 : ∀ P ∈ S, ¬ P ∣ g₁ * g₂ := fun P hP hd ↦
        ((hS_irr P hP).prime.dvd_mul.mp hd).elim (h1 P hP) (h2 P hP)
      rw [stepanovWeight_of_forall_not_dvd ψ f₁ f₂ (g₁ * g₂) h12,
        stepanovWeight_of_forall_not_dvd ψ f₁ f₂ g₁ h1,
        stepanovWeight_of_forall_not_dvd ψ f₁ f₂ g₂ h2,
        norm_adjoinRoot_mk_mul_left hg₁ hg₂, norm_adjoinRoot_mk_mul_left hg₁ hg₂,
        mul_inv, mul_mul_mul_comm, map_mul]
    · push Not at h2; obtain ⟨P, hP, hd2⟩ := h2
      rw [stepanovWeight_of_exists_dvd ψ f₁ f₂ (g₁ * g₂) ⟨P, hP, hd2.mul_left _⟩,
        stepanovWeight_of_exists_dvd ψ f₁ f₂ g₂ ⟨P, hP, hd2⟩, mul_zero]
  · push Not at h1; obtain ⟨P, hP, hd1⟩ := h1
    rw [stepanovWeight_of_exists_dvd ψ f₁ f₂ (g₁ * g₂) ⟨P, hP, hd1.mul_right _⟩,
      stepanovWeight_of_exists_dvd ψ f₁ f₂ g₁ ⟨P, hP, hd1⟩, zero_mul]

private lemma stepanovWeight_X_sub_C {F : Type*} [Field F]
    (ψ : MulChar F ℂ) {S : Finset F[X]}
    (hS_mon : ∀ P ∈ S, P.Monic) (hS_irr : ∀ P ∈ S, Irreducible P)
    (f₁ f₂ : F[X]) (hS_sub : ∀ P ∈ S, P ∣ f₁ ∨ P ∣ f₂) (α : F) :
    stepanovWeight ψ S f₁ f₂ (X - C α) = ψ (f₁.eval α / f₂.eval α) := by
  have hψ0 : ψ 0 = 0 := MulChar.map_nonunit ψ not_isUnit_zero
  by_cases hndvd : ∀ P ∈ S, ¬ P ∣ X - C α
  · rw [stepanovWeight_of_forall_not_dvd ψ f₁ f₂ (X - C α) hndvd,
      norm_adjoinRoot_mk_X_sub_C, norm_adjoinRoot_mk_X_sub_C, div_eq_mul_inv]
  · push Not at hndvd; obtain ⟨P, hP, hPdvd⟩ := hndvd
    have hPeq : P = X - C α := eq_of_monic_of_associated (hS_mon P hP) (monic_X_sub_C α)
      ((hS_irr P hP).associated_of_dvd (irreducible_X_sub_C α) hPdvd)
    rw [stepanovWeight_of_exists_dvd ψ f₁ f₂ (X - C α) ⟨P, hP, hPdvd⟩]
    rcases hS_sub P hP with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;> rw [hPeq] <;> simp [hψ0]

private lemma stepanovWeight_eq_reciprocity_prod {F : Type*} [Field F]
    (ψ : MulChar F ℂ) {S : Finset F[X]}
    (hS_mon : ∀ P ∈ S, P.Monic) (hS_irr : ∀ P ∈ S, Irreducible P)
    {f₁ f₂ : F[X]} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (hS_fac : ∀ P : F[X], P.Monic → Irreducible P → (P ∣ f₁ ∨ P ∣ f₂) → P ∈ S) :
    ∃ u₀ : Fˣ, ∀ {g : F[X]}, g.Monic → stepanovWeight ψ S f₁ f₂ g = ψ ((u₀ : F) ^ g.natDegree) *
          ∏ P ∈ S, (ψ ^ ((multiplicity P f₁ : ℤ) - (multiplicity P f₂ : ℤ)))
            (Algebra.norm F (AdjoinRoot.mk P g)) := by
  classical
  have hf1_eq := eq_C_leadingCoeff_mul_prod_pow_of_factors hS_mon hS_irr hf₁
    fun P hPm hPi hPd ↦ hS_fac P hPm hPi (Or.inl hPd)
  have hf2_eq := eq_C_leadingCoeff_mul_prod_pow_of_factors hS_mon hS_irr hf₂
    fun P hPm hPi hPd ↦ hS_fac P hPm hPi (Or.inr hPd)
  set c₁ : Fˣ := Units.mk0 f₁.leadingCoeff (leadingCoeff_ne_zero.mpr hf₁)
  set c₂ : Fˣ := Units.mk0 f₂.leadingCoeff (leadingCoeff_ne_zero.mpr hf₂)
  set sgn : Fˣ := ∏ P ∈ S, (-1 : Fˣ) ^ (P.natDegree * (multiplicity P f₁ + multiplicity P f₂))
  refine ⟨c₁ * c₂⁻¹ * sgn, fun {g} hg ↦ ?_⟩
  have hfinG : Module.finrank F (AdjoinRoot g) = g.natDegree := by
    rw [(AdjoinRoot.powerBasis hg.ne_zero).finrank, AdjoinRoot.powerBasis_dim hg.ne_zero]
  by_cases hndvd : ∀ P ∈ S, ¬ P ∣ g
  · rw [stepanovWeight_of_forall_not_dvd ψ f₁ f₂ g hndvd]
    have hnorm_P_ne : ∀ P ∈ S, Algebra.norm F (AdjoinRoot.mk P g) ≠ 0 := fun P hP ↦ by
      have _ : Fact (Irreducible P) := ⟨hS_irr P hP⟩; have _ : FiniteDimensional F (AdjoinRoot P) :=
        (AdjoinRoot.powerBasis (hS_mon P hP).ne_zero).finite
      rw [Algebra.norm_ne_zero_iff, ne_eq, AdjoinRoot.mk_eq_zero]; exact hndvd P hP
    have hnorm_f : ∀ f : F[X], f = C f.leadingCoeff * ∏ P ∈ S, P ^ multiplicity P f →
        Algebra.norm F (AdjoinRoot.mk g f) = f.leadingCoeff ^ g.natDegree *
          ∏ P ∈ S, ((-1 : F) ^ (g.natDegree * P.natDegree) *
            Algebra.norm F (AdjoinRoot.mk P g)) ^ multiplicity P f := by
      intro f hf_prod; conv_lhs => rw [hf_prod]; rw [map_mul, AdjoinRoot.mk_C, map_mul]
      change Algebra.norm F (algebraMap F (AdjoinRoot g) f.leadingCoeff) * _ = _
      rw [Algebra.norm_algebraMap, hfinG, map_prod, map_prod]
      exact congrArg _ (prod_congr rfl fun P hP ↦ by
        rw [map_pow, map_pow, norm_adjoinRoot_mk_comm hg (hS_mon P hP)])
    have hpow_sgn : ((sgn : Fˣ) : F) ^ g.natDegree = ∏ P ∈ S,
        (-1 : F) ^ (g.natDegree * P.natDegree * (multiplicity P f₁ + multiplicity P f₂)) := by
      change ((∏ P ∈ S, (-1 : Fˣ) ^ (P.natDegree * (multiplicity P f₁ + multiplicity P f₂)) : Fˣ) :
        F) ^ g.natDegree = _
      rw [Units.coe_prod, ← Finset.prod_pow]
      exact prod_congr rfl fun P _ ↦ by
        push_cast; rw [← pow_mul]; congr 1; ring
    have hcomb : Algebra.norm F (AdjoinRoot.mk g f₁) *
        (Algebra.norm F (AdjoinRoot.mk g f₂))⁻¹ = ((c₁ * c₂⁻¹ * sgn : Fˣ) : F) ^ g.natDegree *
          ∏ P ∈ S, (Algebra.norm F (AdjoinRoot.mk P g)) ^
            ((multiplicity P f₁ : ℤ) - (multiplicity P f₂ : ℤ)) := by
      rw [hnorm_f f₁ hf1_eq, hnorm_f f₂ hf2_eq, mul_inv, ← inv_pow, ← prod_inv_distrib,
        mul_mul_mul_comm, Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val,
        mul_pow, mul_pow, hpow_sgn, mul_assoc ((c₁ : F) ^ g.natDegree * (c₂ : F)⁻¹ ^ g.natDegree)]
      congr 1; rw [← prod_mul_distrib, ← prod_mul_distrib]; refine prod_congr rfl fun P hP ↦ ?_
      rw [mul_pow, mul_pow, mul_inv, ← inv_pow, zpow_sub₀ (hnorm_P_ne P hP), zpow_natCast,
        zpow_natCast, div_eq_mul_inv, pow_mul (-1 : F) (g.natDegree * P.natDegree)]
      rcases neg_one_pow_eq_or F (g.natDegree * P.natDegree) with h | h
      · rw [h, inv_one, one_pow, one_pow, one_pow]; ring
      · rw [h, inv_neg, inv_one, pow_add]; ring
    rw [hcomb, map_mul, map_prod]
    refine congrArg (fun z ↦ ψ (((c₁ * c₂⁻¹ * sgn : Fˣ) : F) ^ g.natDegree) * z)
      (prod_congr rfl fun P hP ↦ ?_)
    set uP : Fˣ := Units.mk0 (Algebra.norm F (AdjoinRoot.mk P g)) (hnorm_P_ne P hP)
    rw [← show (uP : F) = Algebra.norm F (AdjoinRoot.mk P g) from rfl,
      MulChar.zpow_apply_coe, Units.val_zpow_eq_zpow_val]
  · push Not at hndvd; obtain ⟨P₀, hP₀, hP₀_dvd⟩ := hndvd
    have _ : FiniteDimensional F (AdjoinRoot P₀) :=
      (AdjoinRoot.powerBasis (hS_mon P₀ hP₀).ne_zero).finite
    have _ : Nontrivial (AdjoinRoot P₀) := nontrivial_adjoinRoot (hS_mon P₀ hP₀)
      (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible (hS_irr P₀ hP₀)))
    rw [stepanovWeight_of_exists_dvd ψ f₁ f₂ g ⟨P₀, hP₀, hP₀_dvd⟩, zero_eq_mul]; right
    refine prod_eq_zero hP₀ ?_; rw [(AdjoinRoot.mk_eq_zero).mpr hP₀_dvd, Algebra.norm_zero,
      MulChar.map_nonunit _ not_isUnit_zero]

private noncomputable def polyLt (F : Type*) [Field F] [Fintype F] (n : ℕ) : Finset F[X] := by
  classical
  exact univ.image fun c : Fin n → F ↦ ∑ i : Fin n, C (c i) * X ^ (i : ℕ)

private lemma coeff_sum_monomial {F : Type*} [Field F] {n : ℕ} (c : Fin n → F) (k : ℕ) :
    (∑ i : Fin n, C (c i) * X ^ (i : ℕ)).coeff k = if h : k < n then c ⟨k, h⟩ else 0 := by
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]; by_cases h : k < n
  · simp only [h, ↓reduceDIte]
    rw [sum_eq_single ⟨k, h⟩ (fun i _ hi ↦ by
      simp [show k ≠ i.1 from fun e ↦ hi (Fin.ext e.symm)])
      (fun h' ↦ absurd (mem_univ _) h')]; simp
  · simp only [h, ↓reduceDIte]; exact sum_eq_zero fun i _ ↦ by simp [show k ≠ i.1 by omega]

private lemma mem_polyLt {F : Type*} [Field F] [Fintype F] {n : ℕ} {r : F[X]} :
    r ∈ polyLt F n ↔ r.degree < (n : WithBot ℕ) := by
  classical
  simp only [polyLt, mem_image, mem_univ, true_and]; constructor
  · rintro ⟨c, rfl⟩
    exact (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i _ ↦
      (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr i.isLt))
  · intro hdeg; refine ⟨fun i ↦ r.coeff i.1, ?_⟩; ext k; rw [coeff_sum_monomial]
    split_ifs with hk
    · rfl
    · exact (coeff_eq_zero_of_degree_lt
        (hdeg.trans_le (WithBot.coe_le_coe.mpr (Nat.not_lt.mp hk)))).symm

private lemma card_polyLt {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    (polyLt F n).card = (Fintype.card F) ^ n := by
  classical
  rw [polyLt, card_image_of_injective, card_univ, Fintype.card_fun, Fintype.card_fin]
  intro c₁ c₂ h; funext ⟨k, hk⟩
  simpa only [coeff_sum_monomial, hk, ↓reduceDIte] using congrArg (fun p : F[X] ↦ p.coeff k) h

private lemma ratFunc_eq_C_mul_pow_of_mult_dvd {F : Type*} [Field F]
    {S : Finset F[X]} (hS_mon : ∀ P ∈ S, P.Monic) (hS_irr : ∀ P ∈ S, Irreducible P)
    {f₁ f₂ : F[X]} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (hS_fac : ∀ P : F[X], P.Monic → Irreducible P → (P ∣ f₁ ∨ P ∣ f₂) → P ∈ S)
    {d' : ℕ} (hdvd : ∀ P ∈ S, (d' : ℤ) ∣ (multiplicity P f₁ : ℤ) - (multiplicity P f₂ : ℤ)) :
    ∃ (c₀ : Fˣ) (G : RatFunc F), algebraMap F[X] (RatFunc F) f₁ / algebraMap F[X] (RatFunc F) f₂ =
        RatFunc.C (c₀ : F) * G ^ d' := by
  have hf1_eq := eq_C_leadingCoeff_mul_prod_pow_of_factors hS_mon hS_irr hf₁
    fun P hPm hPi hPd ↦ hS_fac P hPm hPi (Or.inl hPd)
  have hf2_eq := eq_C_leadingCoeff_mul_prod_pow_of_factors hS_mon hS_irr hf₂
    fun P hPm hPi hPd ↦ hS_fac P hPm hPi (Or.inr hPd)
  choose k hk using hdvd; set c₀ : Fˣ := Units.mk0 (f₁.leadingCoeff / f₂.leadingCoeff)
    (div_ne_zero (leadingCoeff_ne_zero.mpr hf₁) (leadingCoeff_ne_zero.mpr hf₂))
  refine ⟨c₀, ∏ P ∈ S.attach, (algebraMap F[X] (RatFunc F) P.1) ^ (k P.1 P.2), ?_⟩
  have hmap : ∀ f : F[X], f = C f.leadingCoeff * ∏ P ∈ S, P ^ multiplicity P f →
      algebraMap F[X] (RatFunc F) f = RatFunc.C f.leadingCoeff *
        ∏ P ∈ S.attach, (algebraMap F[X] (RatFunc F) P.1) ^ (multiplicity P.1 f : ℤ) := by
    intro f hf; conv_lhs => rw [hf]; rw [map_mul, RatFunc.algebraMap_C, map_prod, ← prod_attach]
    exact congrArg _ (prod_congr rfl fun P _ ↦ by
      rw [map_pow, zpow_natCast])
  rw [hmap f₁ hf1_eq, hmap f₂ hf2_eq, div_eq_mul_inv, mul_inv, ← prod_inv_distrib,
    mul_mul_mul_comm, ← map_inv₀, ← map_mul, ← prod_mul_distrib, ← prod_pow]
  congr 1
  · simp [c₀, div_eq_mul_inv]
  refine prod_congr rfl fun P _ ↦ ?_
  rw [← zpow_neg, ← zpow_add₀ (RatFunc.algebraMap_ne_zero (hS_mon P.1 P.2).ne_zero),
    ← sub_eq_add_neg, hk P.1 P.2, mul_comm, zpow_mul, zpow_natCast]

private lemma coeff_stepanovLSeries_eq_zero {F : Type*} [Field F] [Fintype F]
    {ψ : MulChar F ℂ} {S : Finset F[X]}
    (hS_mon : ∀ P ∈ S, P.Monic) (hS_irr : ∀ P ∈ S, Irreducible P)
    {f₁ f₂ : F[X]} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (hS_fac : ∀ P : F[X], P.Monic → Irreducible P → (P ∣ f₁ ∨ P ∣ f₂) → P ∈ S)
    (hnot_pow : ∀ (c : Fˣ) (G : RatFunc F),
      algebraMap F[X] (RatFunc F) f₁ / algebraMap F[X] (RatFunc F) f₂ ≠
        RatFunc.C (c : F) * G ^ orderOf ψ)
    {n : ℕ} (hn : ∑ P ∈ S, P.natDegree ≤ n) :
    PowerSeries.coeff n (monicLSeries (stepanovWeight ψ S f₁ f₂)) = 0 := by
  classical
  rw [coeff_monicLSeries]; obtain ⟨P₀, hP₀, hP₀_ndvd⟩ : ∃ P₀ ∈ S,
      ¬ ((orderOf ψ : ℤ) ∣ (multiplicity P₀ f₁ : ℤ) - (multiplicity P₀ f₂ : ℤ)) := by
    by_contra hall; push Not at hall
    obtain ⟨c₀, G, hG⟩ := ratFunc_eq_C_mul_pow_of_mult_dvd hS_mon hS_irr hf₁ hf₂ hS_fac hall
    exact hnot_pow c₀ G hG
  set D : ℕ := ∑ P ∈ S, P.natDegree; have hD_pos : 1 ≤ D := (natDegree_pos_iff_degree_pos.mpr
    (degree_pos_of_irreducible (hS_irr P₀ hP₀))).trans_le
    (single_le_sum (fun _ _ ↦ Nat.zero_le _) hP₀)
  set M : F[X] := ∏ P ∈ S, P; have hM_mon : M.Monic := monic_prod_of_monic S _ hS_mon
  have hM_deg : M.natDegree = D := natDegree_prod_of_monic S _ hS_mon
  have hM_deg' : M.degree = (D : WithBot ℕ) := by rw [degree_eq_natDegree hM_mon.ne_zero, hM_deg]
  obtain ⟨u₀, hu₀⟩ := stepanovWeight_eq_reciprocity_prod ψ hS_mon hS_irr hf₁ hf₂ hS_fac
  rw [sum_congr rfl fun g hg ↦ hu₀ (mem_monicPolys.mp hg).1, sum_congr rfl fun g hg ↦ by
      rw [(mem_monicPolys.mp hg).2], ← mul_sum]
  suffices hzero : (∑ g ∈ monicPolys F n,
      ∏ P ∈ S, (ψ ^ ((multiplicity P f₁ : ℤ) - (multiplicity P f₂ : ℤ)))
        (Algebra.norm F (AdjoinRoot.mk P g))) = 0 by rw [hzero, mul_zero]
  have hdeg_add_lt : ∀ (a : WithBot ℕ) (m : ℕ),
      (D : WithBot ℕ) + a < ((D + m : ℕ) : WithBot ℕ) ↔ a < (m : WithBot ℕ) := fun a m ↦ by
    cases a with
    | bot => simp
    | coe a =>
      change ((D + a : ℕ) : WithBot ℕ) < ((D + m : ℕ) : WithBot ℕ) ↔
        ((a : ℕ) : WithBot ℕ) < ((m : ℕ) : WithBot ℕ)
      exact WithBot.coe_lt_coe.trans (Nat.add_lt_add_iff_left.trans WithBot.coe_lt_coe.symm)
  have hbij_qr : (∑ g ∈ monicPolys F n,
      ∏ P ∈ S, (ψ ^ ((multiplicity P f₁ : ℤ) - (multiplicity P f₂ : ℤ)))
        (Algebra.norm F (AdjoinRoot.mk P g))) = ∑ qr ∈ polyLt F (n - D) ×ˢ polyLt F D,
        ∏ P ∈ S, (ψ ^ ((multiplicity P f₁ : ℤ) - (multiplicity P f₂ : ℤ)))
          (Algebra.norm F (AdjoinRoot.mk P (X ^ n + (M * qr.1 + qr.2)))) := by
    refine (sum_nbij' (fun qr : F[X] × F[X] ↦ X ^ n + (M * qr.1 + qr.2))
      (fun g : F[X] ↦ ((g - X ^ n) /ₘ M, (g - X ^ n) %ₘ M)) ?_ ?_ ?_ ?_ ?_).symm
    · rintro ⟨q, r⟩ hqr; rw [mem_product, mem_polyLt, mem_polyLt] at hqr; rw [mem_monicPolys]
      have hmq : (M * q).degree < (n : WithBot ℕ) := (degree_mul_le M q).trans_lt <| by
        rw [hM_deg', ← Nat.add_sub_of_le hn]; exact (hdeg_add_lt _ _).mpr hqr.1
      have hlt : (M * q + r).degree < (n : WithBot ℕ) := (degree_add_le _ _).trans_lt
        (max_lt hmq (hqr.2.trans_le (WithBot.coe_le_coe.mpr hn)))
      exact ⟨monic_X_pow_add hlt, by
        rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]⟩
    · intro g hg; obtain ⟨hgm, hgd⟩ := mem_monicPolys.mp hg
      have hsub_lt : (g - X ^ n).degree < (n : WithBot ℕ) := by
        rw [show (n : WithBot ℕ) = g.degree by rw [← hgd, degree_eq_natDegree hgm.ne_zero]]
        exact degree_sub_lt_left (q := X ^ n) (by simp [degree_eq_natDegree hgm.ne_zero, hgd])
          hgm.ne_zero (by simp [hgm.leadingCoeff])
      have hrem_lt : ((g - X ^ n) %ₘ M).degree < (D : WithBot ℕ) := by
        rw [← hM_deg']; exact degree_modByMonic_lt _ hM_mon
      rw [mem_product, mem_polyLt, mem_polyLt]; refine ⟨?_, hrem_lt⟩
      have hmul_lt : (M * ((g - X ^ n) /ₘ M)).degree < ((D + (n - D) : ℕ) : WithBot ℕ) := by
        rw [Nat.add_sub_of_le hn, eq_sub_of_add_eq' (modByMonic_add_div (g - X ^ n) M)]
        exact (degree_sub_le _ _).trans_lt
          (max_lt hsub_lt (hrem_lt.trans_le (WithBot.coe_le_coe.mpr hn)))
      rwa [degree_mul, hM_deg', hdeg_add_lt] at hmul_lt
    · rintro ⟨q, r⟩ hqr; rw [mem_product, mem_polyLt, mem_polyLt] at hqr; dsimp only at hqr
      rw [add_sub_cancel_left]; have hmod := modByMonic_add_div (M * q + r) M
      have hdiff : M * (q - (M * q + r) /ₘ M) = (M * q + r) %ₘ M - r := by
        linear_combination -hmod
      have hdiff_lt : (M * (q - (M * q + r) /ₘ M)).degree < ((D + 0 : ℕ) : WithBot ℕ) := by
        rw [Nat.add_zero, hdiff]; exact (degree_sub_le _ _).trans_lt
          (max_lt (hM_deg' ▸ degree_modByMonic_lt _ hM_mon) hqr.2)
      rw [degree_mul, hM_deg', hdeg_add_lt, Nat.cast_zero] at hdiff_lt
      have hq_eq : q = (M * q + r) /ₘ M := sub_eq_zero.mp <| by
        by_contra hne; rw [degree_eq_natDegree hne] at hdiff_lt
        exact absurd (WithBot.coe_lt_coe.mp hdiff_lt) (Nat.not_lt_zero _)
      refine Prod.ext hq_eq.symm ?_
      rw [← hq_eq, sub_self, mul_zero] at hdiff; exact sub_eq_zero.mp hdiff.symm
    · intro g _; dsimp only; rw [add_comm (M * _), modByMonic_add_div, add_sub_cancel]
    · intro _ _; rfl
  rw [hbij_qr, sum_product]; change (∑ q ∈ polyLt F (n - D), ∑ r ∈ polyLt F D,
      ∏ P ∈ S, (ψ ^ ((multiplicity P f₁ : ℤ) - (multiplicity P f₂ : ℤ)))
        (Algebra.norm F (AdjoinRoot.mk P (X ^ n + (M * q + r))))) = 0
  rw [sum_congr rfl fun q _ ↦ sum_congr rfl fun r _ ↦ prod_congr rfl fun P hP ↦ by
    rw [map_add (AdjoinRoot.mk P), map_add (AdjoinRoot.mk P), map_mul (AdjoinRoot.mk P),
      (AdjoinRoot.mk_eq_zero).mpr (dvd_prod_of_mem (fun Q ↦ Q) hP), zero_mul, zero_add]]
  suffices hinner : (∑ r ∈ polyLt F D,
      ∏ P ∈ S, (ψ ^ ((multiplicity P f₁ : ℤ) - (multiplicity P f₂ : ℤ)))
        (Algebra.norm F (AdjoinRoot.mk P (X ^ n + r)))) = 0 from sum_eq_zero fun _ _ ↦ hinner
  let _ : ∀ P : S, Fact (Irreducible P.1) := fun P ↦ ⟨hS_irr P.1 P.2⟩
  let _ : ∀ P : S, FiniteDimensional F (AdjoinRoot P.1) :=
    fun P ↦ (AdjoinRoot.powerBasis (hS_mon P.1 P.2).ne_zero).finite
  let _ : ∀ P : S, Finite (AdjoinRoot P.1) := fun _ ↦ Module.finite_of_finite F
  let _ : ∀ P : S, Fintype (AdjoinRoot P.1) := fun P ↦ Fintype.ofFinite (AdjoinRoot P.1)
  let _ : Fintype (polyLt F D) := Finset.fintypeCoeSort (polyLt F D)
  let crtMap : polyLt F D → (∀ P : S, AdjoinRoot P.1) := fun r P ↦ AdjoinRoot.mk P.1 (X ^ n + r.1)
  have hcrt_inj : Function.Injective crtMap := fun r₁ r₂ h ↦ Subtype.ext <| by
    have hdvd_all : ∀ P ∈ S, P ∣ r₁.1 - r₂.1 := fun P hP ↦ by
      have hP_eq := congrFun h ⟨P, hP⟩; dsimp only [crtMap] at hP_eq
      rwa [← sub_eq_zero, ← map_sub, add_sub_add_left_eq_sub, AdjoinRoot.mk_eq_zero] at hP_eq
    have hcop : (S : Set F[X]).Pairwise IsCoprime := fun P₁ hP₁ P₂ hP₂ hne ↦
      (hS_irr P₁ hP₁).coprime_iff_not_dvd.mpr fun hdvd ↦ hne <|
        eq_of_monic_of_associated (hS_mon P₁ hP₁) (hS_mon P₂ hP₂)
          ((hS_irr P₁ hP₁).associated_of_dvd (hS_irr P₂ hP₂) hdvd)
    have hsub_lt : (r₁.1 - r₂.1).degree < M.degree := by
      rw [hM_deg']; exact (degree_sub_le _ _).trans_lt
        (max_lt (mem_polyLt.mp r₁.2) (mem_polyLt.mp r₂.2))
    by_contra hne0
    exact not_le_of_gt hsub_lt (degree_le_of_dvd (Finset.prod_dvd_of_coprime hcop hdvd_all)
      (sub_ne_zero.mpr hne0))
  have hcard_eq : Fintype.card (polyLt F D) = Fintype.card (∀ P : S, AdjoinRoot P.1) := by
    rw [Fintype.card_coe, card_polyLt, Fintype.card_pi]
    have hcard_AR : ∀ P : S, Fintype.card (AdjoinRoot P.1) = (Fintype.card F) ^ P.1.natDegree :=
      fun P ↦ by
        have h := Module.card_eq_pow_finrank (K := F) (V := AdjoinRoot P.1)
        rwa [(AdjoinRoot.powerBasis (hS_mon P.1 P.2).ne_zero).finrank,
          AdjoinRoot.powerBasis_dim (hS_mon P.1 P.2).ne_zero] at h
    simp_rw [hcard_AR, prod_pow_eq_pow_sum]
    rw [show (∑ i : S, (i : F[X]).natDegree) = D from sum_attach S (fun P ↦ P.natDegree)]
  set eCRT := Equiv.ofBijective crtMap
    ((Fintype.bijective_iff_injective_and_card crtMap).mpr ⟨hcrt_inj, hcard_eq⟩)
  rw [← Finset.sum_coe_sort (polyLt F D),
    show (∑ r : polyLt F D, ∏ P ∈ S, (ψ ^ ((multiplicity P f₁ : ℤ) - (multiplicity P f₂ : ℤ)))
          (Algebra.norm F (AdjoinRoot.mk P (X ^ n + r.1)))) =
      ∑ r : polyLt F D, ∏ P : S, (ψ ^ ((multiplicity P.1 f₁ : ℤ) - (multiplicity P.1 f₂ : ℤ)))
          (Algebra.norm F (eCRT r P)) from
      sum_congr rfl fun r _ ↦ by
        rw [← prod_attach S]; rfl,
    Equiv.sum_comp eCRT (fun y : ∀ P : S, AdjoinRoot P.1 ↦ ∏ P : S,
        (ψ ^ ((multiplicity P.1 f₁ : ℤ) - (multiplicity P.1 f₂ : ℤ))) (Algebra.norm F (y P))),
    ← Fintype.prod_sum fun (P : S) (y : AdjoinRoot P.1) ↦
      (ψ ^ ((multiplicity P.1 f₁ : ℤ) - (multiplicity P.1 f₂ : ℤ))) (Algebra.norm F y)]
  refine prod_eq_zero (mem_univ (⟨P₀, hP₀⟩ : S)) ?_
  have _ : Fact (Irreducible P₀) := ⟨hS_irr P₀ hP₀⟩; have _ : FiniteDimensional F (AdjoinRoot P₀) :=
    (AdjoinRoot.powerBasis (hS_mon P₀ hP₀).ne_zero).finite
  have _ : Finite (AdjoinRoot P₀) := Module.finite_of_finite F
  have _ : Fintype (AdjoinRoot P₀) := Fintype.ofFinite (AdjoinRoot P₀)
  set e₀ : ℤ := (multiplicity P₀ f₁ : ℤ) - (multiplicity P₀ f₂ : ℤ)
  set Φ : MulChar (AdjoinRoot P₀) ℂ :=
    MulChar.ofUnitHom ((ψ ^ e₀).toUnitHom.comp (Units.map (Algebra.norm F : AdjoinRoot P₀ →* F)))
  have hΦ_apply : ∀ y : AdjoinRoot P₀, Φ y = (ψ ^ e₀) (Algebra.norm F y) := fun y ↦ by
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [Algebra.norm_zero, MulChar.map_nonunit Φ not_isUnit_zero,
        MulChar.map_nonunit (ψ ^ e₀) not_isUnit_zero]
    · set yu : (AdjoinRoot P₀)ˣ := Units.mk0 y hy0
      change Φ (yu : AdjoinRoot P₀) = (ψ ^ e₀) (Algebra.norm F (yu : AdjoinRoot P₀))
      rw [MulChar.ofUnitHom_coe]; rfl
  have hΦ_ne : Φ ≠ 1 := fun h1 ↦ by
    obtain ⟨u, hu⟩ : ∃ u : Fˣ, (ψ ^ e₀) (u : F) ≠ 1 := by
      by_contra hall; push Not at hall; exact hP₀_ndvd (orderOf_dvd_iff_zpow_eq_one.mpr
        (MulChar.ext fun u ↦ by
          rw [hall u, MulChar.one_apply_coe]))
    obtain ⟨v, hv⟩ := FiniteField.unitsMap_norm_surjective F (AdjoinRoot P₀) u
    have hvu := congrArg (fun ξ : MulChar (AdjoinRoot P₀) ℂ ↦ ξ (v : AdjoinRoot P₀)) h1
    rw [MulChar.one_apply_coe, hΦ_apply] at hvu
    exact hu ((congrArg (ψ ^ e₀) (congrArg Units.val hv)).symm.trans hvu)
  simp_rw [← hΦ_apply]; convert MulChar.sum_eq_zero_of_ne_one hΦ_ne

private noncomputable def stepanovLPoly {F : Type*} [Field F] [Fintype F]
    (ψ : MulChar F ℂ) (S : Finset F[X]) (f₁ f₂ : F[X]) (degBound : ℕ) : ℂ[X] :=
  ∑ i ∈ range (degBound + 1),
    monomial i (PowerSeries.coeff i (monicLSeries (stepanovWeight ψ S f₁ f₂)))

private lemma coeff_stepanovLPoly {F : Type*} [Field F] [Fintype F]
    (ψ : MulChar F ℂ) (S : Finset F[X]) (f₁ f₂ : F[X]) (degBound k : ℕ) :
    (stepanovLPoly ψ S f₁ f₂ degBound).coeff k =
      if k ≤ degBound then PowerSeries.coeff k (monicLSeries (stepanovWeight ψ S f₁ f₂))
      else 0 := by
  simp only [stepanovLPoly, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, sum_ite_eq',
    mem_range, Nat.lt_succ_iff]

private lemma natDegree_stepanovLPoly_le {F : Type*} [Field F] [Fintype F]
    (ψ : MulChar F ℂ) (S : Finset F[X]) (f₁ f₂ : F[X]) (degBound : ℕ) :
    (stepanovLPoly ψ S f₁ f₂ degBound).natDegree ≤ degBound :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ by
    rw [coeff_stepanovLPoly]; simp [not_le.mpr hk]

private lemma coeff_zero_stepanovLPoly {F : Type*} [Field F] [Fintype F]
    (ψ : MulChar F ℂ) {S : Finset F[X]} (hS_irr : ∀ P ∈ S, Irreducible P)
    (f₁ f₂ : F[X]) (degBound : ℕ) :
    (stepanovLPoly ψ S f₁ f₂ degBound).coeff 0 = 1 := by
  rw [coeff_stepanovLPoly, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.zero_le _) h,
    coeff_zero_monicLSeries, stepanovWeight_one ψ hS_irr f₁ f₂]

private lemma coe_stepanovLPoly_eq {F : Type*} [Field F] [Fintype F]
    {ψ : MulChar F ℂ} {S : Finset F[X]}
    (hS_mon : ∀ P ∈ S, P.Monic) (hS_irr : ∀ P ∈ S, Irreducible P)
    {f₁ f₂ : F[X]} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (hS_fac : ∀ P : F[X], P.Monic → Irreducible P → (P ∣ f₁ ∨ P ∣ f₂) → P ∈ S)
    (hnot_pow : ∀ (c : Fˣ) (G : RatFunc F),
      algebraMap F[X] (RatFunc F) f₁ / algebraMap F[X] (RatFunc F) f₂ ≠
        RatFunc.C (c : F) * G ^ orderOf ψ)
    (hD_pos : 1 ≤ ∑ P ∈ S, P.natDegree) :
    ((stepanovLPoly ψ S f₁ f₂ ((∑ P ∈ S, P.natDegree) - 1) : ℂ[X]) : PowerSeries ℂ) =
      monicLSeries (stepanovWeight ψ S f₁ f₂) := by
  ext n; rw [coeff_coe, coeff_stepanovLPoly]; split_ifs with hle; exacts [rfl,
    (coeff_stepanovLSeries_eq_zero hS_mon hS_irr hf₁ hf₂ hS_fac hnot_pow (by omega)).symm]

end StepanovLSeries

/-! ### 3. Kummer cover of `F(X)` for `Y ^ d' - G₀` and Curve-RH bound -/

section KummerStepanovBound

private lemma norm_residue_quotient_adicOfIrreducible {F : Type*} [Field F] [Finite F]
    {q : F[X]} (hqi : Irreducible q) {f₁ f₂ : F[X]} (hq1 : ¬ q ∣ f₁) (hq2 : ¬ q ∣ f₂) :
    let P := Place.adicOfIrreducible hqi
    let u := algebraMap F[X] (RatFunc F) f₁ / algebraMap F[X] (RatFunc F) f₂
    ∃ hu_mem : u ∈ P.integers, IsLocalRing.residue P.integers ⟨u, hu_mem⟩ ≠ 0 ∧
      Algebra.norm F (IsLocalRing.residue P.integers ⟨u, hu_mem⟩) =
        Algebra.norm F (AdjoinRoot.mk q f₁) * (Algebra.norm F (AdjoinRoot.mk q f₂))⁻¹ := by
  intro P u; have _ : Fact (Irreducible q) := ⟨hqi⟩
  have _ : FiniteDimensional F (AdjoinRoot q) := (AdjoinRoot.powerBasis hqi.ne_zero).finite
  have hf1_ne : f₁ ≠ 0 := fun h0 ↦ hq1 (h0 ▸ dvd_zero q)
  have hf2_ne : f₂ ≠ 0 := fun h0 ↦ hq2 (h0 ▸ dvd_zero q)
  have hord0 : ∀ {f : F[X]}, ¬ q ∣ f → P.ord (algebraMap F[X] (RatFunc F) f) = 0 := fun hq ↦ by
    rw [Place.ord_adicOfIrreducible_algebraMap hqi, multiplicity_eq_zero_of_not_dvd hq]; rfl
  have hord_u : P.ord u = 0 := by
    rw [P.ord_div (RatFunc.algebraMap_ne_zero hf1_ne) (RatFunc.algebraMap_ne_zero hf2_ne),
      hord0 hq1, hord0 hq2, sub_self]
  have hmem0 : ∀ {g : RatFunc F}, P.ord g = 0 → g ∈ P.integers :=
    fun h ↦ P.mem_integers_iff_ord_nonneg.mpr (by omega)
  have hu_mem : u ∈ P.integers := hmem0 hord_u; have hu_ne : u ≠ 0 :=
    div_ne_zero (RatFunc.algebraMap_ne_zero hf1_ne) (RatFunc.algebraMap_ne_zero hf2_ne)
  have hres_ne : IsLocalRing.residue P.integers ⟨u, hu_mem⟩ ≠ 0 := fun h0 ↦ by
    have hpos := (P.mem_maximalIdeal_iff_ord_pos hu_ne).mp
      ((IsLocalRing.residue_eq_zero_iff _).mp h0)
    change 0 < P.ord u at hpos; omega
  refine ⟨hu_mem, hres_ne, ?_⟩; have h1_mem := hmem0 (hord0 hq1); have h2_mem := hmem0 (hord0 hq2)
  have hnorm_poly : ∀ (f : F[X])
      (hmem : algebraMap F[X] (RatFunc F) f ∈ (Place.adicOfIrreducible hqi).integers),
      Algebra.norm F (IsLocalRing.residue (Place.adicOfIrreducible hqi).integers ⟨_, hmem⟩) =
        Algebra.norm F (AdjoinRoot.mk q f) := by
    intro f hmem; revert hmem; rw [Place.adicOfIrreducible_def hqi]; intro hmem
    set P' := Place.ofPrime F (RatFunc F) (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hqi)
    rw [show IsLocalRing.residue P'.integers ⟨_, hmem⟩ = algebraMap F[X] P'.ResidueField f by
        rw [Place.algebraMap_residueField]; congr 1,
      ← Place.quotientAlgEquivResidueFieldOfPrime_mk, Algebra.norm_eq_of_algEquiv,
      ← Ideal.quotientEquivAlgOfEq_mk F
        (IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal hqi).symm,
      Algebra.norm_eq_of_algEquiv]; rfl
  have _ : FiniteDimensional F P.ResidueField :=
    P.finiteDimensional_residueField (IsFunctionField.ratFunc F)
  have hres_mul : IsLocalRing.residue P.integers ⟨u, hu_mem⟩ *
      IsLocalRing.residue P.integers ⟨_, h2_mem⟩ = IsLocalRing.residue P.integers ⟨_, h1_mem⟩ := by
    rw [← map_mul]; congr 1; apply Subtype.ext
    exact div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero hf2_ne)
  have hnorm_mul := congrArg (Algebra.norm F) hres_mul
  rw [map_mul, hnorm_poly f₁ h1_mem, hnorm_poly f₂ h2_mem] at hnorm_mul
  have hn2_ne : Algebra.norm F (AdjoinRoot.mk q f₂) ≠ 0 := by
    rw [Algebra.norm_ne_zero_iff, ne_eq, AdjoinRoot.mk_eq_zero]; exact hq2
  exact ((eq_div_iff hn2_ne).mpr hnorm_mul).trans (div_eq_mul_inv _ _)

private lemma map_zetaSeries_complex_eq_seqZeta {F L : Type*} [Field F] [Finite F] [Field L]
    [Algebra F L] (hL : IsFunctionField F L) :
    PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F L) =
      PowerSeries.seqZeta (fun n ↦ (placeDegreeDivSum F L n : ℂ)) := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [show PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F L) =
      PowerSeries.map (Rat.castHom ℂ) (PowerSeries.map (Int.castRingHom ℚ) (zetaSeries F L)) by
        ext k; simp, map_zetaSeries_eq_seqZeta hL, ZMod.map_ratCast_seqZeta]
  exact PowerSeries.seqZeta_congr fun _ _ ↦ by simp

private lemma prod_eulerFactor_complex_eq_seqZeta {ι : Type*} (T : Finset ι) (deg : ι → ℕ)
    (hpos : ∀ i ∈ T, 0 < deg i) :
    (∏ i ∈ T, PowerSeries.eulerFactor ℂ (deg i)) =
      PowerSeries.seqZeta (fun n ↦ ∑ i ∈ T, if deg i ∣ n then (deg i : ℂ) else 0) := by
  rw [PowerSeries.seqZeta_sum]; refine prod_congr rfl fun i hi ↦ ?_
  rw [← show PowerSeries.map (Rat.castHom ℂ) (PowerSeries.eulerFactor ℚ (deg i)) =
      PowerSeries.eulerFactor ℂ (deg i) by ext k; simp [PowerSeries.coeff_eulerFactor],
    PowerSeries.eulerFactor_eq_seqZeta (hpos i hi), ZMod.map_ratCast_seqZeta]
  exact PowerSeries.seqZeta_congr fun _ _ ↦ by
    split_ifs <;> simp

private lemma placeDegreeDivSum_split_finset {F L : Type*} [Field F] [Finite F] [Field L]
    [Algebra F L] [DecidableEq (Place F L)] (hL : IsFunctionField F L)
    (S_L : Finset (Place F L)) {n : ℕ} (hn : 0 < n) :
    (placeDegreeDivSum F L n : ℂ) = (∑ P ∈ S_L, if P.degree ∣ n then (P.degree : ℂ) else 0) +
        ∑ P ∈ (Place.finite_setOf_degree_le hL n).toFinset.filter (· ∉ S_L),
          if P.degree ∣ n then (P.degree : ℂ) else 0 := by
  classical
  have hsupp : (Function.support fun P : Place F L ↦ if P.degree ∣ n then P.degree else 0) ⊆
      ((Place.finite_setOf_degree_le hL n).toFinset : Set (Place F L)) := fun P hP ↦ by
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hP
    exact (Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hP.1)
  rw [placeDegreeDivSum_def, finsum_eq_sum_of_support_subset _ hsupp, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_zero]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun P ↦ P ∈ S_L)]
  have h1 : (∑ P ∈ (Place.finite_setOf_degree_le hL n).toFinset.filter (fun P ↦ P ∈ S_L),
        if P.degree ∣ n then (P.degree : ℂ) else 0) =
      ∑ P ∈ S_L, if P.degree ∣ n then (P.degree : ℂ) else 0 :=
    sum_subset (fun _ hP ↦ (mem_filter.mp hP).2) fun P hP hnot ↦ by
      by_cases hdvd : P.degree ∣ n
      · exact absurd (mem_filter.mpr
          ⟨(Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hdvd), hP⟩) hnot
      · simp [hdvd]
  rw [h1]

variable {F : Type*} [Field F] [Fintype F]

private lemma irreducible_X_pow_sub_C_of_prim {d : ℕ} (hd_pos : 0 < d)
    (hd_dvd : d ∣ Fintype.card F - 1) {u : RatFunc F}
    (hprim : ∀ (p : ℕ), p.Prime → p ∣ d → ∀ (c : Fˣ) (H : RatFunc F),
      u ≠ RatFunc.C (c : F) * H ^ p) :
    Irreducible (X ^ d - C u : (RatFunc F)[X]) := by
  have _ : NeZero d := ⟨hd_pos.ne'⟩
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_dvd_card_sub_one (F := F) hd_pos hd_dvd
  exact TauCeti.X_pow_sub_C_irreducible_of_isPrimitiveRoot
    (hζ.map_of_injective (algebraMap F (RatFunc F)).injective) fun ℓ hℓ hℓd H hH ↦
      hprim ℓ hℓ hℓd 1 H (by rw [Units.val_one, map_one, one_mul, hH])

private lemma isIntegrallyClosedIn_adjoinRoot_of_prim {d : ℕ} (hd_pos : 0 < d)
    (hd_dvd : d ∣ Fintype.card F - 1) {u : RatFunc F} (hu0 : u ≠ 0)
    (hprim : ∀ (p : ℕ), p.Prime → p ∣ d → ∀ (c : Fˣ) (H : RatFunc F), u ≠ RatFunc.C (c : F) * H ^ p)
    [Fact (Irreducible (X ^ d - C u : (RatFunc F)[X]))] :
    IsIntegrallyClosedIn F (AdjoinRoot (X ^ d - C u : (RatFunc F)[X])) := by
  classical
  let K := AdjoinRoot (X ^ d - C u : (RatFunc F)[X])
  set y : K := AdjoinRoot.root (X ^ d - C u : (RatFunc F)[X]); have _ : NeZero d := ⟨hd_pos.ne'⟩
  have hF : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
  have hmon : (X ^ d - C u : (RatFunc F)[X]).Monic := monic_X_pow_sub_C u hd_pos.ne'
  have hy_pow : y ^ d = algebraMap (RatFunc F) K u := by
    have h0 := AdjoinRoot.eval₂_root (X ^ d - C u : (RatFunc F)[X])
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h0; exact sub_eq_zero.mp h0
  have hgen : (RatFunc F)⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  let _ : FiniteDimensional (RatFunc F) K := (AdjoinRoot.powerBasis hmon.ne_zero).finite
  have hfin : Module.finrank (RatFunc F) K = d := by
    rw [(AdjoinRoot.powerBasis hmon.ne_zero).finrank, AdjoinRoot.powerBasis_dim hmon.ne_zero,
      natDegree_X_pow_sub_C]
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_dvd_card_sub_one (F := F) hd_pos hd_dvd
  refine isIntegrallyClosedIn_iff_forall_isAlgebraic.mpr fun c hc ↦ ?_
  let k' := F⟮c⟯; let E := constantCompositum (RatFunc F) k' K
  let _ : FiniteDimensional F k' := IntermediateField.adjoin.finiteDimensional hc.isIntegral
  have _ : Finite k' := Module.finite_of_finite F
  let _ : Algebra k' E := constantCompositumAlgebra (RatFunc F) k' K
  have _ : IsScalarTower F k' E := isScalarTower_base_constantCompositum F (RatFunc F) k' K
  have _ : IsScalarTower k' E K := isScalarTower_constantCompositum (RatFunc F) k' K
  have hcomp : constantCompositum (RatFunc F) k' E = ⊤ :=
    (constantCompositum_eq_top_iff (RatFunc F) k' K E).mpr rfl
  let _ : FiniteDimensional (RatFunc F) E :=
    finiteDimensional_of_constantCompositum_eq_top (k := F) hcomp
  let _ : FiniteDimensional E K := FiniteDimensional.right (RatFunc F) E K
  have hK_gen : E⟮y⟯ = ⊤ := top_unique fun z _ ↦ (IntermediateField.adjoin_le_iff.mpr fun w hw ↦ by
      rcases Set.mem_singleton_iff.mp hw with rfl
      exact IntermediateField.mem_adjoin_simple_self E y :
        (RatFunc F)⟮y⟯ ≤ (E⟮y⟯).restrictScalars _) (by rw [hgen]; trivial)
  obtain ⟨w, _, hw_pow⟩ := TauCeti.exists_pow_finrank_eq_algebraMap
    ((hζ.map_of_injective (algebraMap F (RatFunc F)).injective).map_of_injective
      (algebraMap (RatFunc F) E).injective)
    (by rw [hy_pow, ← IsScalarTower.algebraMap_apply (RatFunc F) E K]) hK_gen
  set m := Module.finrank E K; set r := Module.finrank (RatFunc F) E
  have hrm : r * m = d := (Module.finrank_mul_finrank (RatFunc F) E K).trans hfin
  rw [show d / m = r by rw [← hrm, Nat.mul_div_cancel _ Module.finrank_pos]] at hw_pow
  have hr1 : r = 1 := by
    by_contra hrne1; obtain ⟨ℓ, hℓ, hℓr⟩ := Nat.exists_prime_and_dvd hrne1
    have hord_dvd : ∀ P : Place F (RatFunc F), (ℓ : ℤ) ∣ P.ord u := fun P ↦ by
      obtain ⟨Q_F, hQF⟩ :=
        Place.restrict_surjective_of_finiteDimensional (k' := F) (F' := E) hF hF.finite_extension P
      let Q : Place k' E := Place.constantsEquiv F k' E Q_F
      have he1 : Q_F.ramificationIdx (RatFunc F) = 1 := by
        simpa only [Q, Place.ramificationIdx_def, Place.valuation_constantsEquiv] using
          Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := F) hcomp Q
      have hord_eq : Q_F.ord (algebraMap (RatFunc F) E u) = P.ord u := by
        have h := Place.ord_algebraMap_restrict (k := F) (k' := F) (F := RatFunc F) (F' := E) Q_F u
        change Q_F.restrict F (RatFunc F) = P at hQF; rwa [he1, hQF, Nat.cast_one, one_mul] at h
      exact dvd_trans (Int.ofNat_dvd.mpr hℓr) ⟨Q_F.ord w, by rw [← hord_eq, ← hw_pow, Q_F.ord_pow]⟩
    set f₁ := u.num; set f₂ := u.denom
    have hf1 : f₁ ≠ 0 := RatFunc.num_ne_zero hu0; have hf2 : f₂ ≠ 0 := RatFunc.denom_ne_zero u
    set Sf : Finset F[X] := (UniqueFactorizationMonoid.normalizedFactors f₁).toFinset ∪
      (UniqueFactorizationMonoid.normalizedFactors f₂).toFinset
    have hSf_prop : ∀ q ∈ Sf, Irreducible q ∧ q.Monic := fun q hq ↦ by
      rcases mem_union.mp hq with h | h <;>
        obtain ⟨hi, hm, _⟩ := (Polynomial.mem_normalizedFactors_iff (by assumption)).mp
          (Multiset.mem_toFinset.mp h) <;> exact ⟨hi, hm⟩
    have hSf_fac : ∀ q : F[X], q.Monic → Irreducible q → (q ∣ f₁ ∨ q ∣ f₂) → q ∈ Sf := by
      intro q hqm hqi hor; rw [mem_union, Multiset.mem_toFinset, Multiset.mem_toFinset]
      have hmem : ∀ {f : F[X]}, f ≠ 0 → q ∣ f →
          q ∈ UniqueFactorizationMonoid.normalizedFactors f := fun {f} hf hd ↦ Multiset.subset_of_le
          ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
            hqi.ne_zero hf).mp hd)
          ((Polynomial.mem_normalizedFactors_iff hqi.ne_zero).mpr ⟨hqi, hqm, dvd_rfl⟩)
      exact hor.imp (hmem hf1) (hmem hf2)
    obtain ⟨c₁, G, hG⟩ := ratFunc_eq_C_mul_pow_of_mult_dvd (fun q hq ↦ (hSf_prop q hq).2)
      (fun q hq ↦ (hSf_prop q hq).1) hf1 hf2 hSf_fac fun q hq ↦ by
        have hqi := (hSf_prop q hq).1; have hd := hord_dvd (Place.adicOfIrreducible hqi)
        rwa [← RatFunc.num_div_denom u, (Place.adicOfIrreducible hqi).ord_div
          (RatFunc.algebraMap_ne_zero hf1) (RatFunc.algebraMap_ne_zero hf2),
          Place.ord_adicOfIrreducible_algebraMap hqi,
          Place.ord_adicOfIrreducible_algebraMap hqi] at hd
    exact hprim ℓ hℓ (hℓr.trans ⟨m, hrm.symm⟩) c₁ G ((RatFunc.num_div_denom u).symm.trans hG)
  have hcE : c ∈ E := algebraMap_mem_constantCompositum (RatFunc F) k' K
    ⟨c, IntermediateField.mem_adjoin_simple_self F c⟩
  rw [IntermediateField.finrank_eq_one_iff.mp hr1] at hcE
  obtain ⟨f, hf⟩ := IntermediateField.mem_bot.mp hcE
  obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp
    (isIntegral_algebraMap_iff.mp (hf ▸ hc.isIntegral))
  exact ⟨a, by rw [IsScalarTower.algebraMap_apply F (RatFunc F) K, ha, hf]⟩

private lemma norm_le_sqrt_of_eval_zetaPoly {K : Type*} [Field K] [Algebra F K]
    (hK : IsFunctionField F K) (hex : IsIntegrallyClosedIn F K) {ω : ℂ}
    (h0 : ((zetaPolynomial F K).map (Int.castRingHom ℂ)).eval ω⁻¹ = 0) :
    ‖ω‖ ≤ Real.sqrt (Fintype.card F) := by
  have hnorm := norm_eq_inv_sqrt_of_aeval_zetaPolynomial_eq_zero hK hex
    (by rw [aeval_def, ← eval_map]; exact h0)
  rw [norm_inv, inv_inj, Nat.card_eq_fintype_card] at hnorm; exact hnorm.le

private lemma norm_le_sqrt_of_eval_one_sub_X_pow {d : ℕ} (hd : 0 < d) {ω : ℂ}
    (h0 : (1 - (X : ℂ[X]) ^ d).eval ω⁻¹ = 0) : ‖ω‖ ≤ Real.sqrt (Fintype.card F) := by
  simp only [eval_sub, eval_one, eval_pow, eval_X, sub_eq_zero] at h0
  have h1 : ‖ω⁻¹‖ ^ d = 1 := by rw [← norm_pow, h0.symm, norm_one]
  have hnorm_inv : ‖ω⁻¹‖ = 1 := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    exacts [(pow_lt_one₀ (norm_nonneg _) hlt hd.ne').ne h1, (one_lt_pow₀ hgt hd.ne').ne' h1]
  rw [norm_inv, inv_eq_one] at hnorm_inv
  exact hnorm_inv ▸ Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α := F))

private lemma zetaSeries_kummer_rel
    {u : RatFunc F} (χ' : MulChar F ℂ) (hd'_pos : 0 < orderOf χ')
    (hd'_dvd : orderOf χ' ∣ Fintype.card F - 1) (S : Finset F[X])
    (hS_mon : ∀ P ∈ S, P.Monic) (hS_irr : ∀ P ∈ S, Irreducible P)
    (hS_fac : ∀ P : F[X], P.Monic → Irreducible P → (P ∣ u.num ∨ P ∣ u.denom) → P ∈ S)
    [Fact (Irreducible (X ^ orderOf χ' - C u : (RatFunc F)[X]))]
    [Algebra.IsIntegral (RatFunc F) (AdjoinRoot (X ^ orderOf χ' - C u : (RatFunc F)[X]))]
    (S_F : Finset (Place F (RatFunc F)))
    (hmem_SF : ∀ P : Place F (RatFunc F), P ∈ S_F ↔
      P = Place.infty F ∨ ∃ (q : F[X]) (hqi : Irreducible q),
        q ∈ S ∧ P = Place.adicOfIrreducible hqi)
    (S_K : Finset (Place F (AdjoinRoot (X ^ orderOf χ' - C u : (RatFunc F)[X]))))
    (hmem_SK : ∀ Q : Place F (AdjoinRoot (X ^ orderOf χ' - C u : (RatFunc F)[X])),
      Q ∈ S_K ↔ Q.restrict F (RatFunc F) ∈ S_F) :
    let K := AdjoinRoot (X ^ orderOf χ' - C u : (RatFunc F)[X])
    PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F K) *
        (∏ P ∈ S_F, PowerSeries.eulerFactor ℂ P.degree) =
      PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F (RatFunc F)) *
        (∏ Q ∈ S_K, PowerSeries.eulerFactor ℂ Q.degree) *
        ∏ j ∈ Ico 1 (orderOf χ'), monicLSeries (stepanovWeight (χ' ^ j) S u.num u.denom) := by
  classical
  intro K; set d' := orderOf χ'
  have hmonK : (X ^ d' - C u : (RatFunc F)[X]).Monic := monic_X_pow_sub_C u hd'_pos.ne'
  let _ : FiniteDimensional (RatFunc F) K := (AdjoinRoot.powerBasis hmonK.ne_zero).finite
  have hF : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
  have hK : IsFunctionField F K := hF.finite_extension
  set y : K := AdjoinRoot.root (X ^ d' - C u : (RatFunc F)[X])
  have hgen : (RatFunc F)⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  have hmin : minpoly (RatFunc F) y = X ^ d' - C u := (minpoly.eq_of_irreducible_of_monic Fact.out
      (by rw [aeval_def]; exact AdjoinRoot.eval₂_root _) hmonK).symm
  set f₁ := u.num; set f₂ := u.denom
  have hu_eq : u = algebraMap F[X] (RatFunc F) f₁ / algebraMap F[X] (RatFunc F) f₂ :=
    (RatFunc.num_div_denom u).symm
  have hSF_pos : ∀ P ∈ S_F, 0 < P.degree := fun P _ ↦ P.one_le_degree_of_isFunctionField hF
  have hSK_pos : ∀ Q ∈ S_K, 0 < Q.degree := fun Q _ ↦ Q.one_le_degree_of_isFunctionField hK
  let toPoly : Place F (RatFunc F) → F[X] := fun P ↦
    match (Place.ratFuncEquivMonicIrreducible F).symm P with | none => 0 | some q => q.1
  have htoPoly : ∀ P : Place F (RatFunc F), P ∉ S_F →
      ∃ (q : F[X]) (_ : q.Monic) (hqi : Irreducible q),
        toPoly P = q ∧ P = Place.adicOfIrreducible hqi := fun P hP ↦ by
    have hne : P ≠ Place.infty F := fun h ↦ hP ((hmem_SF P).mpr (Or.inl h))
    rcases hopt : (Place.ratFuncEquivMonicIrreducible F).symm P with _ | ⟨q, hqm, hqi⟩
    · have h := congrArg (Place.ratFuncEquivMonicIrreducible F) hopt
      rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_none] at h; exact absurd h hne
    · have h := congrArg (Place.ratFuncEquivMonicIrreducible F) hopt
      rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_some] at h
      exact ⟨q, hqm, hqi, by simp [toPoly, hopt], h⟩
  have hgood_q : ∀ {q : F[X]} (hqm : q.Monic) (hqi : Irreducible q), q ∉ S →
      Place.adicOfIrreducible hqi ∉ S_F ∧ (∀ P' ∈ S, ¬ P' ∣ q) ∧
        ¬ q ∣ f₁ ∧ ¬ q ∣ f₂ ∧ stepanovWeight (1 : MulChar F ℂ) S f₁ f₂ q = 1 := by
    intro q hqm hqi hqS; have hPgood : Place.adicOfIrreducible hqi ∉ S_F := by
      rw [hmem_SF]; rintro (hinf | ⟨q', hq'i, hq'S, hq'eq⟩)
      · exact Place.adicOfIrreducible_ne_infty hqi hinf
      · exact hqS (eq_of_monic_of_associated hqm (hS_mon q' hq'S)
          ((Place.adicOfIrreducible_eq_adicOfIrreducible_iff hqi hq'i).mp hq'eq) ▸ hq'S)
    have hndvd_S : ∀ P' ∈ S, ¬ P' ∣ q := fun P' hP' hdvd ↦ hqS <|
      eq_of_monic_of_associated (hS_mon P' hP') hqm
        ((hS_irr P' hP').associated_of_dvd hqi hdvd) ▸ hP'
    have hq1 : ¬ q ∣ f₁ := fun hd ↦ hqS (hS_fac q hqm hqi (Or.inl hd))
    have hq2 : ¬ q ∣ f₂ := fun hd ↦ hqS (hS_fac q hqm hqi (Or.inr hd))
    have _ : Fact (Irreducible q) := ⟨hqi⟩
    have _ : FiniteDimensional F (AdjoinRoot q) := (AdjoinRoot.powerBasis hqm.ne_zero).finite
    have hn_ne : ∀ {f : F[X]}, ¬ q ∣ f → Algebra.norm F (AdjoinRoot.mk q f) ≠ 0 := fun hq ↦ by
      rw [Algebra.norm_ne_zero_iff, ne_eq, AdjoinRoot.mk_eq_zero]; exact hq
    refine ⟨hPgood, hndvd_S, hq1, hq2, ?_⟩; rw [stepanovWeight_of_forall_not_dvd _ f₁ f₂ q hndvd_S]
    exact MulChar.one_apply (isUnit_iff_ne_zero.mpr
      (mul_ne_zero (hn_ne hq1) (inv_ne_zero (hn_ne hq2))))
  have htrace_good : ∀ (ψ : MulChar F ℂ) (n : ℕ), 0 < n →
      monicTraceSum (stepanovWeight ψ S f₁ f₂) n =
        ∑ q ∈ (monicIrredsLe F n).filter (· ∉ S), if q.natDegree ∣ n then
            (q.natDegree : ℂ) * stepanovWeight ψ S f₁ f₂ q ^ (n / q.natDegree)
          else 0 := fun ψ n hn ↦ by
    rw [monicTraceSum_def, ← sum_filter_add_sum_filter_not _ (· ∉ S)]
    have hzero : (∑ q ∈ (monicIrredsLe F n).filter (fun q ↦ ¬ q ∉ S), if q.natDegree ∣ n then
          (q.natDegree : ℂ) * stepanovWeight ψ S f₁ f₂ q ^ (n / q.natDegree)
        else 0) = 0 := sum_eq_zero fun q hq ↦ by
      obtain ⟨_, hqi, _⟩ := mem_monicIrredsLe.mp (mem_filter.mp hq).1; have hw0 :=
        stepanovWeight_of_exists_dvd ψ f₁ f₂ q ⟨q, not_not.mp (mem_filter.mp hq).2, dvd_rfl⟩
      by_cases hqn : q.natDegree ∣ n
      · have hq_pos : 0 < q.natDegree :=
          natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hqi)
        simp [hqn, hw0, zero_pow (Nat.div_pos (Nat.le_of_dvd hn hqn) hq_pos).ne']
      · simp [hqn]
    rw [hzero, add_zero]
  have hF_good : ∀ {n : ℕ}, 0 < n → (placeDegreeDivSum F (RatFunc F) n : ℂ) =
        (∑ P ∈ S_F, if P.degree ∣ n then (P.degree : ℂ) else 0) +
          monicTraceSum (stepanovWeight 1 S f₁ f₂) n := fun {n} hn ↦ by
    rw [placeDegreeDivSum_split_finset hF S_F hn, htrace_good 1 n hn]; congr 1
    set T_F := (Place.finite_setOf_degree_le hF n).toFinset.filter (· ∉ S_F)
    rw [← sum_fiberwise_of_maps_to (t := (monicIrredsLe F n).filter (· ∉ S)) (g := toPoly)
      fun P hP ↦ by
        obtain ⟨hPdeg, hPnot⟩ := mem_filter.mp hP
        obtain ⟨q, hqm, hqi, hto, hPeq⟩ := htoPoly P hPnot
        rw [hto, mem_filter, mem_monicIrredsLe]; exact ⟨⟨hqm, hqi, (by
            rw [← Place.degree_adicOfIrreducible hqi, ← hPeq]
            exact (Set.Finite.mem_toFinset _).mp hPdeg)⟩,
          fun hqS ↦ hPnot (by rw [hPeq]; exact (hmem_SF _).mpr (Or.inr ⟨q, hqi, hqS, rfl⟩))⟩]
    refine sum_congr rfl fun q hq ↦ ?_
    obtain ⟨hqm, hqi, hqle⟩ := mem_monicIrredsLe.mp (mem_filter.mp hq).1
    obtain ⟨hPgood, _, _, _, hw1⟩ := hgood_q hqm hqi (mem_filter.mp hq).2
    set P := Place.adicOfIrreducible hqi
    have hP_deg : P.degree = q.natDegree := Place.degree_adicOfIrreducible hqi
    have hsing : T_F.filter (fun P' ↦ toPoly P' = q) = {P} := by
      ext P'; simp only [mem_filter, mem_singleton, T_F, Set.Finite.mem_toFinset]; refine ⟨?_, ?_⟩
      · rintro ⟨⟨_, hP'good⟩, hto⟩
        obtain ⟨q', _, _, hto', hP'eq⟩ := htoPoly P' hP'good
        have : q' = q := hto'.symm.trans hto; subst this; exact hP'eq
      · rintro rfl; refine ⟨⟨by change P.degree ≤ n; rw [hP_deg]; exact hqle, hPgood⟩, ?_⟩
        simp only [toPoly, show P = Place.adicOfIrreducible hqi from rfl,
          Place.ratFuncEquivMonicIrreducible_symm_adicOfIrreducible F ⟨q, hqm, hqi⟩]
    rw [hsing, sum_singleton, hP_deg, hw1]; split_ifs <;> simp
  have hK_good : ∀ {n : ℕ}, 0 < n → (placeDegreeDivSum F K n : ℂ) =
        (∑ Q ∈ S_K, if Q.degree ∣ n then (Q.degree : ℂ) else 0) +
          monicTraceSum (stepanovWeight 1 S f₁ f₂) n +
          ∑ j ∈ Ico 1 d', monicTraceSum (stepanovWeight (χ' ^ j) S f₁ f₂) n := fun {n} hn ↦ by
    rw [placeDegreeDivSum_split_finset hK S_K hn, add_assoc]; congr 1
    set T_K := (Place.finite_setOf_degree_le hK n).toFinset.filter (· ∉ S_K)
    let toPolyK : Place F K → F[X] := fun Q ↦ toPoly (Q.restrict F (RatFunc F))
    rw [htrace_good 1 n hn]; simp_rw [htrace_good _ n hn]
    rw [← sum_fiberwise_of_maps_to (t := (monicIrredsLe F n).filter (· ∉ S)) (g := toPolyK)
      fun Q hQ ↦ by
        obtain ⟨hQdeg, hQnot⟩ := mem_filter.mp hQ; have hQgood := mt (hmem_SK Q).mpr hQnot
        obtain ⟨q, hqm, hqi, hto, hQr⟩ := htoPoly (Q.restrict F (RatFunc F)) hQgood
        rw [show toPolyK Q = q from hto, mem_filter, mem_monicIrredsLe]
        have hle : q.natDegree ≤ Q.degree := by
          rw [← Place.degree_adicOfIrreducible hqi, ← hQr,
            Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q]
          exact Nat.le_mul_of_pos_right _ (Place.one_le_relativeDegree F (RatFunc F) Q)
        exact ⟨⟨hqm, hqi, hle.trans ((Set.Finite.mem_toFinset _).mp hQdeg)⟩,
          fun hqS ↦ hQgood (by rw [hQr]; exact (hmem_SF _).mpr (Or.inr ⟨q, hqi, hqS, rfl⟩))⟩,
      ← sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun q hq ↦ ?_
    obtain ⟨hqm, hqi, _⟩ := mem_monicIrredsLe.mp (mem_filter.mp hq).1
    obtain ⟨hPgood, hndvd_S, hq1, hq2, hw1⟩ := hgood_q hqm hqi (mem_filter.mp hq).2
    set P := Place.adicOfIrreducible hqi
    have hP_deg : P.degree = q.natDegree := Place.degree_adicOfIrreducible hqi
    have hq_pos : 0 < q.natDegree :=
      natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hqi)
    set fib := (Place.finite_setOf_restrict_eq F (RatFunc F) (k' := F) (F' := K) P).toFinset
    rw [show (∑ Q ∈ T_K.filter (fun Q ↦ toPolyK Q = q),
          if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
        ∑ Q ∈ fib, if Q.degree ∣ n then (Q.degree : ℂ) else 0 by
      refine sum_subset (fun Q hQ ↦ ?_) (fun Q hQ hnot ↦ ?_)
      · obtain ⟨hQT, hto⟩ := mem_filter.mp hQ; obtain ⟨q', _, _, hto', hQr⟩ :=
          htoPoly (Q.restrict F (RatFunc F)) (mt (hmem_SK Q).mpr (mem_filter.mp hQT).2)
        have : q' = q := hto'.symm.trans hto; subst this; exact (Set.Finite.mem_toFinset _).mpr hQr
      · by_cases hdvd : Q.degree ∣ n
        · exfalso; apply hnot
          have hQr : Q.restrict F (RatFunc F) = P := (Set.Finite.mem_toFinset _).mp hQ
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
            (Nat.le_of_dvd hn hdvd), mt (hmem_SK Q).mp (hQr ▸ hPgood)⟩, ?_⟩
          simp only [toPolyK, toPoly, hQr, show P = Place.adicOfIrreducible hqi from rfl,
            Place.ratFuncEquivMonicIrreducible_symm_adicOfIrreducible F ⟨q, hqm, hqi⟩]
        · simp [hdvd]]
    by_cases hqn : q.natDegree ∣ n
    · simp only [hqn, ↓reduceIte]; set k := n / q.natDegree
      have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hn hqn) hq_pos
      have hk_mul : q.natDegree * k = n := Nat.mul_div_cancel' hqn
      have hterm : ∀ Q ∈ fib, (if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
          (q.natDegree : ℂ) * (if Place.relativeDegree F (RatFunc F) Q ∣ k then
            (Place.relativeDegree F (RatFunc F) Q : ℂ) else 0) := fun Q hQ ↦ by
        have hQdeg : Q.degree = q.natDegree * Place.relativeDegree F (RatFunc F) Q := by
          rw [Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q,
            (Set.Finite.mem_toFinset _).mp hQ, hP_deg]
        have hdvd_iff : Q.degree ∣ n ↔ Place.relativeDegree F (RatFunc F) Q ∣ k := by
          rw [hQdeg, ← hk_mul, mul_dvd_mul_iff_left hq_pos.ne']
        by_cases h2 : Place.relativeDegree F (RatFunc F) Q ∣ k
        · have h2' : Q.degree ∣ n := hdvd_iff.mpr h2
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2' h),
            ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), hQdeg, Nat.cast_mul]
        · have h2' : ¬ Q.degree ∣ n := mt hdvd_iff.mp h2
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2'),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h2), mul_zero]
      rw [sum_congr rfl hterm, ← mul_sum]
      obtain ⟨hu_mem, hc₀_ne, hnorm_c₀⟩ := norm_residue_quotient_adicOfIrreducible hqi hq1 hq2
      have hu_mem' : u ∈ P.integers := hu_eq ▸ hu_mem
      set c₀ : P.ResidueField := IsLocalRing.residue P.integers ⟨u, hu_mem'⟩
      have hc₀_eq : c₀ = IsLocalRing.residue P.integers
          ⟨algebraMap F[X] (RatFunc F) f₁ / algebraMap F[X] (RatFunc F) f₂, hu_mem⟩ := by
        simp only [c₀]; congr 1; exact Subtype.ext hu_eq
      have hc₀_ne' : c₀ ≠ 0 := by rwa [hc₀_eq]
      set φ : P.integers[X] := X ^ d' - C ⟨u, hu_mem'⟩
      have hφ_min : φ.map (algebraMap P.integers (RatFunc F)) = minpoly (RatFunc F) y := by
        rw [hmin]; simp only [φ, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]; rfl
      have _ := P.finiteDimensional_residueField hF
      have _ : Finite P.ResidueField := Module.finite_of_finite F
      have hdL : (d' : P.ResidueField) ≠ 0 := by
        rw [← map_natCast (algebraMap F P.ResidueField)]
        exact (_root_.map_ne_zero _).mpr (natCast_ne_zero_of_dvd_card_sub_one hd'_dvd)
      have hsep := separable_X_pow_sub_C c₀ hdL hc₀_ne'
      have hmonP : (X ^ d' - C c₀ : P.ResidueField[X]).Monic := monic_X_pow_sub_C c₀ hd'_pos.ne'
      set Sfac := (UniqueFactorizationMonoid.normalizedFactors
        (X ^ d' - C c₀ : P.ResidueField[X])).toFinset
      have hSfac_mem : ∀ i : Sfac, Irreducible i.1 ∧ i.1.Monic := fun i ↦
        let h := (Polynomial.mem_normalizedFactors_iff hmonP.ne_zero).mp
          (Multiset.mem_toFinset.mp i.2)
        ⟨h.1, h.2.1⟩
      obtain ⟨e, he⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue (k := F) (k' := F)
        hF P hgen hφ_min (ι := Sfac) (γ := Subtype.val)
        (fun i ↦ (hSfac_mem i).2) (fun i ↦ (hSfac_mem i).1) Subtype.val_injective (by
          rw [show φ.map (IsLocalRing.residue P.integers) = X ^ d' - C c₀ by simp [φ, c₀],
            prod_coe_sort Sfac (fun γ ↦ γ), prod_eq_multiset_prod, Multiset.toFinset_val,
            Multiset.dedup_eq_self.mpr
              ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hmonP.ne_zero).mp
                hsep.squarefree),
            Multiset.map_id', UniqueFactorizationMonoid.prod_normalizedFactors_eq hmonP.ne_zero,
            hmonP.normalize_eq_self])
      have hsum_fib : (∑ Q ∈ fib, if Place.relativeDegree F (RatFunc F) Q ∣ k then
          (Place.relativeDegree F (RatFunc F) Q : ℂ) else 0) =
          ∑ γ ∈ Sfac, if γ.natDegree ∣ k then (γ.natDegree : ℂ) else 0 :=
        (Finset.sum_bij (fun γ hγ ↦ (e ⟨γ, hγ⟩).1)
          (fun γ hγ ↦ (Set.Finite.mem_toFinset _).mpr (e ⟨γ, hγ⟩).2)
          (fun _ _ _ _ h ↦ congrArg Subtype.val (e.injective (Subtype.ext h)))
          (fun Q hQ ↦ ⟨(e.symm ⟨Q, (Set.Finite.mem_toFinset _).mp hQ⟩).1,
            (e.symm ⟨Q, (Set.Finite.mem_toFinset _).mp hQ⟩).2, by simp⟩)
          fun γ hγ ↦ by
            rw [he ⟨γ, hγ⟩]).symm
      rw [hsum_fib, sum_natDegree_factors_X_pow_sub_C χ' hc₀_ne' hk_pos, mul_add, mul_one,
        mul_sum, hw1, one_pow, mul_one]; congr 1
      exact sum_congr rfl fun j _ ↦ by
        rw [hc₀_eq, hnorm_c₀, stepanovWeight_of_forall_not_dvd _ f₁ f₂ q hndvd_S]
    · simp only [hqn, ↓reduceIte, sum_const_zero, add_zero]
      exact sum_eq_zero fun Q hQ ↦ by
        have hnd : ¬ Q.degree ∣ n := fun hdvd ↦ hqn <| by
          rw [Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q,
            (Set.Finite.mem_toFinset _).mp hQ, hP_deg] at hdvd
          exact dvd_trans (dvd_mul_right _ _) hdvd
        simp [hnd]
  rw [map_zetaSeries_complex_eq_seqZeta hK, map_zetaSeries_complex_eq_seqZeta hF,
    prod_eulerFactor_complex_eq_seqZeta S_F Place.degree hSF_pos,
    prod_eulerFactor_complex_eq_seqZeta S_K Place.degree hSK_pos]
  simp_rw [monicLSeries_eq_seqZeta (stepanovWeight_one _ hS_irr f₁ f₂)
    (fun _ _ hm₁ hm₂ ↦ stepanovWeight_mul _ hS_irr f₁ f₂ hm₁ hm₂)]
  rw [← PowerSeries.seqZeta_sum, ← PowerSeries.seqZeta_add_apply, ← PowerSeries.seqZeta_add_apply,
    ← PowerSeries.seqZeta_add_apply]
  exact PowerSeries.seqZeta_congr fun n hn ↦ by
    have hn' := Nat.pos_of_ne_zero hn; rw [hK_good hn', hF_good hn']; ring

private lemma norm_coeff_one_stepanovLPoly_le {K : Type*} [Field K] [Algebra F K]
    (hK : IsFunctionField F K) (hexK : IsIntegrallyClosedIn F K)
    (χ' : MulChar F ℂ) (hd'_ge2 : 2 ≤ orderOf χ')
    (S : Finset F[X]) (hS_irr : ∀ P ∈ S, Irreducible P) (hD_pos : 1 ≤ ∑ P ∈ S, P.natDegree)
    (f₁ f₂ : F[X])
    (hcoe_L : ∀ j ∈ Ico 1 (orderOf χ'),
      ((stepanovLPoly (χ' ^ j) S f₁ f₂ ((∑ P ∈ S, P.natDegree) - 1) : ℂ[X]) : PowerSeries ℂ) =
        monicLSeries (stepanovWeight (χ' ^ j) S f₁ f₂))
    (S_F : Finset (Place F (RatFunc F))) (hSF_pos : ∀ P ∈ S_F, 0 < P.degree)
    (S_K : Finset (Place F K)) (hSK_pos : ∀ Q ∈ S_K, 0 < Q.degree)
    (hZ_rel : PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F K) *
          (∏ P ∈ S_F, PowerSeries.eulerFactor ℂ P.degree) =
        PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F (RatFunc F)) *
          (∏ Q ∈ S_K, PowerSeries.eulerFactor ℂ Q.degree) *
          ∏ j ∈ Ico 1 (orderOf χ'), monicLSeries (stepanovWeight (χ' ^ j) S f₁ f₂)) :
    ‖(stepanovLPoly χ' S f₁ f₂ ((∑ P ∈ S, P.natDegree) - 1)).coeff 1‖ ≤
      ((∑ P ∈ S, (P.natDegree : ℝ)) - 1) * Real.sqrt (Fintype.card F) := by
  set d' := orderOf χ'; set D : ℕ := ∑ P ∈ S, P.natDegree
  set ZK := PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F K)
  set ZF := PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F (RatFunc F))
  set EF := ∏ P ∈ S_F, PowerSeries.eulerFactor ℂ P.degree
  set EK := ∏ Q ∈ S_K, PowerSeries.eulerFactor ℂ Q.degree
  set PF : PowerSeries ℂ := ∏ P ∈ S_F, (1 - (PowerSeries.X : PowerSeries ℂ) ^ P.degree)
  set PK : PowerSeries ℂ := ∏ Q ∈ S_K, (1 - (PowerSeries.X : PowerSeries ℂ) ^ Q.degree)
  set PL := ∏ j ∈ Ico 1 d', monicLSeries (stepanovWeight (χ' ^ j) S f₁ f₂)
  set lin := (1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X)
  have hLK_coe : (((zetaPolynomial F K).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
      lin * ZK := by
    rw [show (((zetaPolynomial F K).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
        PowerSeries.map (Int.castRingHom ℂ) (clearedZetaSeries F K) by
        rw [← coe_zetaPolynomial hK (exists_divisor_degree_eq_one hK hexK)]; ext k; simp,
      clearedZetaSeries_def]; simp only [lin, ZK, map_mul, map_sub, map_one, PowerSeries.map_X,
        map_natCast]
  have hLF_coe : (1 : PowerSeries ℂ) = lin * ZF := by
    have h1 := congrArg (PowerSeries.map (Int.castRingHom ℂ)) (clearedZetaSeries_ratFunc (k := F))
    rw [map_one, clearedZetaSeries_def] at h1
    simpa only [lin, ZF, map_mul, map_sub, map_one, PowerSeries.map_X, map_natCast] using h1.symm
  have hEF_prod : EF * PF = 1 := by
    dsimp only [EF, PF]; exact PowerSeries.prod_eulerFactor_mul_prod ℂ S_F Place.degree hSF_pos
  have hEK_prod : EK * PK = 1 := by
    dsimp only [EK, PK]; exact PowerSeries.prod_eulerFactor_mul_prod ℂ S_K Place.degree hSK_pos
  have hZ_rel' : ZK * EF = ZF * EK * PL := hZ_rel; have hpoly_ps :
      (((zetaPolynomial F K).map (Int.castRingHom ℂ) *
          ∏ Q ∈ S_K, (1 - (X : ℂ[X]) ^ Q.degree) : ℂ[X]) : PowerSeries ℂ) =
      (((∏ P ∈ S_F, (1 - (X : ℂ[X]) ^ P.degree)) *
          ∏ j ∈ Ico 1 d', stepanovLPoly (χ' ^ j) S f₁ f₂ (D - 1) : ℂ[X]) : PowerSeries ℂ) := by
    change coeToPowerSeries.ringHom _ = coeToPowerSeries.ringHom _
    simp only [map_mul, map_prod, map_sub, map_one, map_pow, coeToPowerSeries.ringHom_apply, coe_X]
    rw [prod_congr rfl hcoe_L, hLK_coe]
    calc lin * ZK * PK = lin * ZK * (EF * PF) * PK := by rw [hEF_prod, mul_one]
      _ = lin * (ZK * EF) * PF * PK := by ring
      _ = (lin * ZF) * (EK * PK) * PF * PL := by rw [hZ_rel']; ring
      _ = PF * PL := by rw [← hLF_coe, hEK_prod, one_mul, one_mul]
  have hpoly_eq := coe_injective ℂ hpoly_ps; have hdvd1 : stepanovLPoly (χ' ^ 1) S f₁ f₂ (D - 1) ∣
      ∏ j ∈ Ico 1 d', stepanovLPoly (χ' ^ j) S f₁ f₂ (D - 1) :=
    dvd_prod_of_mem (fun j ↦ stepanovLPoly (χ' ^ j) S f₁ f₂ (D - 1)) (mem_Ico.mpr ⟨le_rfl, hd'_ge2⟩)
  rw [pow_one] at hdvd1; have hP_dvd : stepanovLPoly χ' S f₁ f₂ (D - 1) ∣
      (zetaPolynomial F K).map (Int.castRingHom ℂ) * ∏ Q ∈ S_K, (1 - (X : ℂ[X]) ^ Q.degree) := by
    rw [hpoly_eq]; exact hdvd1.mul_left _
  rw [show ((∑ P ∈ S, (P.natDegree : ℝ)) - 1) = ((D - 1 : ℕ) : ℝ) by
    rw [Nat.cast_sub hD_pos, Nat.cast_sum, Nat.cast_one]]
  refine Polynomial.norm_coeff_one_le_of_roots_bound (Real.sqrt_nonneg _)
    (coeff_zero_stepanovLPoly χ' hS_irr f₁ f₂ (D - 1))
    (natDegree_stepanovLPoly_le χ' S f₁ f₂ (D - 1)) fun ω _ hω_eval ↦ ?_
  obtain ⟨Q_rem, hQ_rem⟩ := hP_dvd
  have hev0 : ((zetaPolynomial F K).map (Int.castRingHom ℂ)).eval ω⁻¹ *
      (∏ Q ∈ S_K, (1 - (X : ℂ[X]) ^ Q.degree)).eval ω⁻¹ = 0 := by
    rw [← eval_mul, hQ_rem, eval_mul, hω_eval, zero_mul]
  rcases mul_eq_zero.mp hev0 with hLK0 | hbad0
  · exact norm_le_sqrt_of_eval_zetaPoly hK hexK hLK0
  · obtain ⟨Q, hQ, hQ0⟩ := prod_eq_zero_iff.mp (by rwa [eval_prod] at hbad0)
    exact norm_le_sqrt_of_eval_one_sub_X_pow (hSK_pos Q hQ) hQ0

private lemma norm_sum_mulChar_prim_ratFunc_le [DecidableEq F]
    {u : RatFunc F} (hu0 : u ≠ 0) (χ' : MulChar F ℂ) (hd'_ge2 : 2 ≤ orderOf χ')
    (hprim : ∀ (p : ℕ), p.Prime → p ∣ orderOf χ' → ∀ (c : Fˣ) (H : RatFunc F),
      u ≠ RatFunc.C (c : F) * H ^ p)
    (S : Finset F[X]) (hS_mon : ∀ P ∈ S, P.Monic) (hS_irr : ∀ P ∈ S, Irreducible P)
    (hS_fac : ∀ P : F[X], P.Monic → Irreducible P → (P ∣ u.num ∨ P ∣ u.denom) → P ∈ S)
    (hS_sub : ∀ P ∈ S, P ∣ u.num ∨ P ∣ u.denom) :
    ‖∑ α : F with Polynomial.eval α u.denom ≠ 0,
      χ' (Polynomial.eval α u.num / Polynomial.eval α u.denom)‖ ≤
      ((∑ P ∈ S, (P.natDegree : ℝ)) - 1) * Real.sqrt (Fintype.card F) := by
  classical
  set d' := orderOf χ'; have hd'_pos : 0 < d' := by omega
  have hd'_dvd : d' ∣ Fintype.card F - 1 := orderOf_mulChar_dvd_card_sub_one χ'
  have _ : Fact (Irreducible (X ^ d' - C u : (RatFunc F)[X])) :=
    ⟨irreducible_X_pow_sub_C_of_prim hd'_pos hd'_dvd hprim⟩
  let K := AdjoinRoot (X ^ d' - C u : (RatFunc F)[X])
  have hmonK : (X ^ d' - C u : (RatFunc F)[X]).Monic := monic_X_pow_sub_C u hd'_pos.ne'
  let _ : FiniteDimensional (RatFunc F) K := (AdjoinRoot.powerBasis hmonK.ne_zero).finite
  have _ : Algebra.IsIntegral (RatFunc F) K := Algebra.IsIntegral.of_finite (RatFunc F) K
  have hF : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
  have hK : IsFunctionField F K := hF.finite_extension; have hexK : IsIntegrallyClosedIn F K :=
    isIntegrallyClosedIn_adjoinRoot_of_prim hd'_pos hd'_dvd hu0 hprim
  set f₁ := u.num; set f₂ := u.denom
  have hf1 : f₁ ≠ 0 := RatFunc.num_ne_zero hu0; have hf2 : f₂ ≠ 0 := RatFunc.denom_ne_zero u
  have hu_eq : u = algebraMap F[X] (RatFunc F) f₁ / algebraMap F[X] (RatFunc F) f₂ :=
    (RatFunc.num_div_denom u).symm
  set S_F : Finset (Place F (RatFunc F)) :=
    insert (Place.infty F) (S.attach.image fun P ↦ Place.adicOfIrreducible (hS_irr P.1 P.2))
  set S_K : Finset (Place F K) := S_F.biUnion fun P ↦
      (Place.finite_setOf_restrict_eq F (RatFunc F) (k' := F) (F' := K) P).toFinset
  have hmem_SF : ∀ P : Place F (RatFunc F), P ∈ S_F ↔
      P = Place.infty F ∨ ∃ (q : F[X]) (hqi : Irreducible q),
        q ∈ S ∧ P = Place.adicOfIrreducible hqi := fun P ↦ by
    dsimp only [S_F]; simp only [mem_insert, mem_image, mem_attach, true_and, Subtype.exists]
    exact ⟨by rintro (rfl | ⟨q, hq, rfl⟩); exacts [Or.inl rfl, Or.inr ⟨q, hS_irr q hq, hq, rfl⟩],
      by rintro (rfl | ⟨q, _, hq, rfl⟩); exacts [Or.inl rfl, Or.inr ⟨q, hq, rfl⟩]⟩
  have hmem_SK : ∀ Q : Place F K, Q ∈ S_K ↔ Q.restrict F (RatFunc F) ∈ S_F := fun Q ↦ by
    dsimp only [S_K]; simp only [mem_biUnion, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨P, hP, hQr⟩ ↦ hQr ▸ hP, fun h ↦ ⟨Q.restrict F (RatFunc F), h, rfl⟩⟩
  have hS_ne : S.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d' ≠ 1)
    obtain ⟨c₀, G, hG⟩ := ratFunc_eq_C_mul_pow_of_mult_dvd hS_mon hS_irr hf1 hf2 hS_fac
      (fun P hP ↦ absurd hP (by simp [hemp]))
    exact hprim p hp hpd c₀ G (hu_eq.trans hG)
  set D : ℕ := ∑ P ∈ S, P.natDegree; have hD_pos : 1 ≤ D := by
    obtain ⟨P₀, hP₀⟩ := hS_ne
    exact (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible (hS_irr P₀ hP₀))).trans_le
      (single_le_sum (fun _ _ ↦ Nat.zero_le _) hP₀)
  have hcoe_L : ∀ j ∈ Ico 1 d', ((stepanovLPoly (χ' ^ j) S f₁ f₂ (D - 1) : ℂ[X]) : PowerSeries ℂ) =
        monicLSeries (stepanovWeight (χ' ^ j) S f₁ f₂) := fun j hj ↦ by
    obtain ⟨_, hjd⟩ := mem_Ico.mp hj; have hχj_ne : χ' ^ j ≠ 1 := fun h1 ↦
      Nat.not_dvd_of_pos_of_lt (by omega) hjd (orderOf_dvd_iff_pow_eq_one.mpr h1)
    refine coe_stepanovLPoly_eq hS_mon hS_irr hf1 hf2 hS_fac (fun c G hG ↦ ?_) hD_pos
    obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd
      (fun h1 ↦ hχj_ne (orderOf_eq_one_iff.mp h1) : orderOf (χ' ^ j) ≠ 1)
    exact hprim p hp (dvd_trans ⟨k, hk⟩ (orderOf_pow_dvd j)) c (G ^ k)
      (by rw [hu_eq, hG, hk, mul_comm p k, pow_mul])
  have hP_c1 : (stepanovLPoly χ' S f₁ f₂ (D - 1)).coeff 1 =
      ∑ α : F with Polynomial.eval α f₂ ≠ 0, χ' (Polynomial.eval α f₁ / Polynomial.eval α f₂) := by
    have h1 := congrArg (PowerSeries.coeff 1) (hcoe_L 1 (mem_Ico.mpr ⟨le_rfl, hd'_ge2⟩))
    rw [pow_one, coeff_coe] at h1
    have hzero_rem : (∑ α ∈ univ.filter (fun α : F ↦ ¬ Polynomial.eval α f₂ ≠ 0),
        χ' (Polynomial.eval α f₁ / Polynomial.eval α f₂)) = 0 := sum_eq_zero fun α hα ↦ by
        simp [not_not.mp (mem_filter.mp hα).2, MulChar.map_nonunit χ' not_isUnit_zero]
    rw [h1, coeff_monicLSeries, monicPolys_one,
      sum_image (fun a _ b _ h ↦ Polynomial.C_injective (sub_right_injective h)),
      sum_congr rfl fun α _ ↦ stepanovWeight_X_sub_C χ' hS_mon hS_irr f₁ f₂ hS_sub α,
      ← sum_filter_add_sum_filter_not univ (fun α : F ↦ Polynomial.eval α f₂ ≠ 0),
      hzero_rem, add_zero]
  rw [← hP_c1]
  exact norm_coeff_one_stepanovLPoly_le hK hexK χ' hd'_ge2 S hS_irr hD_pos f₁ f₂ hcoe_L
    S_F (fun P _ ↦ P.one_le_degree_of_isFunctionField hF)
    S_K (fun Q _ ↦ Q.one_le_degree_of_isFunctionField hK)
    (zetaSeries_kummer_rel χ' hd'_pos hd'_dvd S hS_mon hS_irr hS_fac S_F hmem_SF S_K hmem_SK)

end KummerStepanovBound

/-! ### 4. Main Cochrane–Pinner / Stepanov character sum theorems -/

section MainTheorems

private lemma norm_mulChar_unit_eq_one {F : Type*} [Field F] [Finite F]
    (χ : MulChar F ℂ) (u : Fˣ) : ‖χ (u : F)‖ = 1 := by
  obtain ⟨k, hk_pos, hk_pow⟩ := (isOfFinOrder_of_finite u).exists_pow_eq_one
  have hpow : ‖χ (u : F)‖ ^ k = 1 := by
    rw [← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, hk_pow, Units.val_one, map_one, norm_one]
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (pow_lt_one₀ (norm_nonneg _) hlt hk_pos.ne').ne hpow
  · exact (one_lt_pow₀ hgt hk_pos.ne').ne' hpow

/-- **Cochrane–Pinner / Stepanov character sum bound for rational functions**:
for a finite field $F$ of order $q$, a rational function $R \in F(X)$, a multiplicative character
$\chi : F^\times \to \mathbb{C}^\times$ of order $d \mid q - 1$, and a finite set $S \subset
F[X]$ of monic irreducible polynomials containing all monic irreducible factors of $R.\mathrm{num}$
and $R.\mathrm{denom}$, if $R \ne c G^d$ for all $c \in F^\times$ and $G \in F(X)$, then
$$
  \left\|\sum_{\substack{\alpha \in F \\ R.\mathrm{denom}(\alpha) \ne 0}}
    \chi\!\left(\frac{R.\mathrm{num}(\alpha)}{R.\mathrm{denom}(\alpha)}\right)\right\|
  \le \left(\sum_{P \in S} \deg P - 1\right) \sqrt{q}.
$$ -/
theorem norm_sum_mulChar_ratFunc_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (R : RatFunc F) (χ : MulChar F ℂ) {d : ℕ} (hd : orderOf χ = d) (S : Finset F[X])
    (hS_mon : ∀ P ∈ S, P.Monic) (hS_irr : ∀ P ∈ S, Irreducible P)
    (hS_num : ∀ P : F[X], P.Monic → Irreducible P → P ∣ R.num → P ∈ S)
    (hS_denom : ∀ P : F[X], P.Monic → Irreducible P → P ∣ R.denom → P ∈ S)
    (hR_not_pow : ∀ (c : Fˣ) (G : RatFunc F), R ≠ RatFunc.C (c : F) * G ^ d) :
    ‖∑ α : F with Polynomial.eval α R.denom ≠ 0,
      χ (Polynomial.eval α R.num / Polynomial.eval α R.denom)‖ ≤
      ((∑ P ∈ S, (P.natDegree : ℝ)) - 1) * Real.sqrt (Fintype.card F) := by
  classical
  have hd_pos : 0 < d := hd ▸ orderOf_mulChar_pos χ
  have hR0 : R ≠ 0 := fun h0 ↦ hR_not_pow 1 0 (by rw [h0, zero_pow hd_pos.ne', mul_zero])
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt; have hd1 : d = 1 := by omega
    exact hR_not_pow 1 R (by rw [hd1, pow_one, Units.val_one, map_one, one_mul])
  set M_divs : Finset ℕ := (Nat.divisors d).filter fun m ↦
    ∃ (c₀ : Fˣ) (G₀ : RatFunc F), R = RatFunc.C (c₀ : F) * G₀ ^ m
  have hM_ne : M_divs.Nonempty :=
    ⟨1, mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hd_pos.ne', 1, R, by simp⟩⟩
  set m := M_divs.max' hM_ne
  obtain ⟨hm_dvd_d, c₀, G₀, hR_eq⟩ := mem_filter.mp (max'_mem M_divs hM_ne)
  have hm_dvd : m ∣ d := Nat.dvd_of_mem_divisors hm_dvd_d
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd hd_pos
  have hm_ne_d : m ≠ d := fun hmd ↦ hR_not_pow c₀ G₀ (hmd ▸ hR_eq); set d' := d / m
  have hd'_mul : d' * m = d := Nat.div_mul_cancel hm_dvd; have hd'_ge2 : 2 ≤ d' := by
    have hlt : m < d := lt_of_le_of_ne (Nat.le_of_dvd hd_pos hm_dvd) hm_ne_d
    by_contra hlt'; have : d' ≤ 1 := by omega
    nlinarith
  set χ' : MulChar F ℂ := χ ^ m; have hχ'_ord : orderOf χ' = d' := by
    dsimp only [χ']; rw [orderOf_pow, hd, Nat.gcd_eq_right hm_dvd]
  have hG₀_ne : G₀ ≠ 0 := fun h0 ↦ by
    rw [hR_eq, h0, zero_pow hm_pos.ne', mul_zero] at hR0; exact hR0 rfl
  have hprim : ∀ (p : ℕ), p.Prime → p ∣ d' → ∀ (c₁ : Fˣ) (H : RatFunc F),
      G₀ ≠ RatFunc.C (c₁ : F) * H ^ p := by
    intro p hp hpd c₁ H hG_eq; have hpm_mem : p * m ∈ M_divs := mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hd'_mul ▸ Nat.mul_dvd_mul_right hpd m, hd_pos.ne'⟩, ⟨c₀ * c₁ ^ m, H, by
        rw [hR_eq, hG_eq, mul_pow, ← pow_mul, ← mul_assoc, ← map_pow, ← map_mul, Units.val_mul,
          Units.val_pow_eq_pow_val]⟩⟩
    have hle := le_max' M_divs (p * m) hpm_mem; have hp2 := hp.two_le; nlinarith
  have hcross : R.num * G₀.denom ^ m = C (c₀ : F) * G₀.num ^ m * R.denom := by
    apply IsFractionRing.injective F[X] (RatFunc F)
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_C,
      (div_eq_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero R))).mp
        (RatFunc.num_div_denom R),
      (div_eq_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero G₀))).mp
        (RatFunc.num_div_denom G₀), hR_eq, mul_pow]; ring
  have hcop_pow : IsCoprime (G₀.num ^ m) (G₀.denom ^ m) := (RatFunc.isCoprime_num_denom G₀).pow
  have hGnum_dvd : G₀.num ∣ R.num := (dvd_pow_self G₀.num hm_pos.ne').trans
    (hcop_pow.dvd_of_dvd_mul_right ⟨C (c₀ : F) * R.denom, by rw [hcross]; ring⟩)
  have hGden_dvd : G₀.denom ∣ R.denom := (dvd_pow_self G₀.denom hm_pos.ne').trans
    ((isUnit_C.mpr c₀.isUnit).dvd_mul_left.mp
      (hcop_pow.symm.dvd_of_dvd_mul_right ⟨R.num, by linear_combination -hcross⟩))
  set S₀ : Finset F[X] := S.filter fun P ↦ P ∣ G₀.num ∨ P ∣ G₀.denom
  have hden_iff : ∀ α : F, Polynomial.eval α R.denom ≠ 0 ↔ Polynomial.eval α G₀.denom ≠ 0 := by
    intro α; refine ⟨fun hR_ne hG0 ↦ hR_ne ?_, fun hG_ne hR0' ↦ ?_⟩
    · obtain ⟨q, hq⟩ := hGden_dvd; simp [hq, hG0]
    · have hev := congrArg (Polynomial.eval α) hcross
      simp only [eval_mul, eval_pow, eval_C, hR0', mul_zero] at hev
      exact (irreducible_X_sub_C α).not_isUnit ((RatFunc.isCoprime_num_denom R).isUnit_of_dvd'
        (dvd_iff_isRoot.mpr ((mul_eq_zero.mp hev).resolve_right (pow_ne_zero m hG_ne)))
        (dvd_iff_isRoot.mpr hR0'))
  have hsum_eq : (∑ α : F with Polynomial.eval α R.denom ≠ 0,
        χ (Polynomial.eval α R.num / Polynomial.eval α R.denom)) =
      χ (c₀ : F) * ∑ α : F with Polynomial.eval α G₀.denom ≠ 0,
        χ' (Polynomial.eval α G₀.num / Polynomial.eval α G₀.denom) := by
    rw [mul_sum, show (univ.filter fun α : F ↦ Polynomial.eval α R.denom ≠ 0) =
        univ.filter fun α : F ↦ Polynomial.eval α G₀.denom ≠ 0 by ext α; simp [hden_iff α]]
    refine sum_congr rfl fun α hα ↦ ?_; have hG_ne := (mem_filter.mp hα).2
    have hdiv_eq : Polynomial.eval α R.num / Polynomial.eval α R.denom =
        (c₀ : F) * (Polynomial.eval α G₀.num / Polynomial.eval α G₀.denom) ^ m := by
      rw [div_pow, mul_div_assoc', div_eq_div_iff ((hden_iff α).mpr hG_ne) (pow_ne_zero m hG_ne)]
      simpa only [eval_mul, eval_pow, eval_C] using congrArg (Polynomial.eval α) hcross
    rw [hdiv_eq, map_mul]; congr 1
    rcases eq_or_ne (Polynomial.eval α G₀.num / Polynomial.eval α G₀.denom) 0 with h0 | hne0
    · rw [h0, zero_pow hm_pos.ne', MulChar.map_nonunit χ not_isUnit_zero,
        MulChar.map_nonunit χ' not_isUnit_zero]
    · set uα : Fˣ := Units.mk0 _ hne0; change χ ((uα ^ m : Fˣ) : F) = (χ ^ m) (uα : F)
      rw [MulChar.pow_apply_coe, Units.val_pow_eq_pow_val, map_pow]
  rw [hsum_eq, norm_mul, norm_mulChar_unit_eq_one χ c₀, one_mul]
  refine (norm_sum_mulChar_prim_ratFunc_le hG₀_ne χ' (hχ'_ord ▸ hd'_ge2) (hχ'_ord ▸ hprim) S₀
    (fun P hP ↦ hS_mon P (mem_filter.mp hP).1) (fun P hP ↦ hS_irr P (mem_filter.mp hP).1)
    (fun P hPm hPi hor ↦ mem_filter.mpr ⟨hor.elim (fun h ↦ hS_num P hPm hPi (h.trans hGnum_dvd))
      (fun h ↦ hS_denom P hPm hPi (h.trans hGden_dvd)), hor⟩)
    (fun P hP ↦ (mem_filter.mp hP).2)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  linarith [sum_le_sum_of_subset_of_nonneg (filter_subset (fun P : F[X] ↦ P ∣ G₀.num ∨ P ∣ G₀.denom)
    S) (fun (P : F[X]) _ _ ↦ Nat.cast_nonneg (α := ℝ) P.natDegree)]

/-- **Cochrane–Pinner / Stepanov character sum bound for polynomial quotients $f_1 / f_2$**:
for $f_1, f_2 \in F[X]$ with $f_2 \ne 0$, a multiplicative character $\chi$ of order $d$, and a
finite set $S \subset F[X]$ of monic irreducible polynomials containing all monic irreducible
factors of $f_1 f_2$, if $f_1 / f_2 \ne c G^d$ for all $c \in F^\times$ and $G \in F(X)$, then
$$
  \left\|\sum_{\substack{\alpha \in F \\ f_2(\alpha) \ne 0}}
    \chi\!\left(\frac{f_1(\alpha)}{f_2(\alpha)}\right)\right\|
  \le \left(\sum_{P \in S} \deg P - 1\right)\sqrt{|F|}.
$$ -/
theorem norm_sum_mulChar_div_poly_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f₁ f₂ : F[X]) (hf₂ : f₂ ≠ 0) (χ : MulChar F ℂ) {d : ℕ} (hd : orderOf χ = d) (S : Finset F[X])
    (hS_mon : ∀ P ∈ S, P.Monic) (hS_irr : ∀ P ∈ S, Irreducible P)
    (hS_fac : ∀ P : F[X], P.Monic → Irreducible P → P ∣ f₁ * f₂ → P ∈ S)
    (hR_not_pow : ∀ (c : Fˣ) (G : RatFunc F),
      algebraMap F[X] (RatFunc F) f₁ / algebraMap F[X] (RatFunc F) f₂ ≠ RatFunc.C (c : F) * G ^ d) :
    ‖∑ α : F with Polynomial.eval α f₂ ≠ 0, χ (Polynomial.eval α f₁ / Polynomial.eval α f₂)‖ ≤
      ((∑ P ∈ S, (P.natDegree : ℝ)) - 1) * Real.sqrt (Fintype.card F) := by
  classical
  set R : RatFunc F := algebraMap F[X] (RatFunc F) f₁ / algebraMap F[X] (RatFunc F) f₂
  have hcross : R.num * f₂ = f₁ * R.denom := by
    apply IsFractionRing.injective F[X] (RatFunc F)
    rw [map_mul, map_mul, (div_eq_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero R))).mp
      (RatFunc.num_div_denom R)]
    change (algebraMap F[X] (RatFunc F) f₁ / algebraMap F[X] (RatFunc F) f₂) *
      algebraMap F[X] (RatFunc F) R.denom * algebraMap F[X] (RatFunc F) f₂ = _
    rw [mul_right_comm, div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero hf₂)]
  have hcop : IsCoprime R.num R.denom := RatFunc.isCoprime_num_denom R
  have hnum_dvd : R.num ∣ f₁ := hcop.dvd_of_dvd_mul_right ⟨f₂, hcross.symm⟩
  have hden_dvd : R.denom ∣ f₂ :=
    hcop.symm.dvd_of_dvd_mul_right ⟨f₁, by rw [mul_comm, hcross, mul_comm]⟩
  set S₀ : Finset F[X] := S.filter fun P ↦ P ∣ R.num ∨ P ∣ R.denom
  have hbound₀ := norm_sum_mulChar_ratFunc_le R χ hd S₀
    (fun P hP ↦ hS_mon P (mem_filter.mp hP).1) (fun P hP ↦ hS_irr P (mem_filter.mp hP).1)
    (fun P hPm hPi hPd ↦ mem_filter.mpr
      ⟨hS_fac P hPm hPi ((hPd.trans hnum_dvd).mul_right _), Or.inl hPd⟩)
    (fun P hPm hPi hPd ↦ mem_filter.mpr
      ⟨hS_fac P hPm hPi ((hPd.trans hden_dvd).mul_left _), Or.inr hPd⟩) hR_not_pow
  set T_R := univ.filter fun α : F ↦ Polynomial.eval α R.denom ≠ 0
  set T_f := univ.filter fun α : F ↦ Polynomial.eval α f₂ ≠ 0
  have hsub_T : T_f ⊆ T_R := fun α hα ↦ mem_filter.mpr ⟨mem_univ _, fun hR0 ↦
    (mem_filter.mp hα).2 (by obtain ⟨q, hq⟩ := hden_dvd; simp [hq, hR0])⟩
  have hterm_eq : ∀ α ∈ T_f, χ (Polynomial.eval α f₁ / Polynomial.eval α f₂) =
        χ (Polynomial.eval α R.num / Polynomial.eval α R.denom) := fun α hα ↦ by
    congr 1; rw [div_eq_div_iff (mem_filter.mp hα).2 (mem_filter.mp (hsub_T hα)).2]
    simpa only [eval_mul] using (congrArg (Polynomial.eval α) hcross).symm
  set C_roots := (T_R \ T_f).filter fun α : F ↦ Polynomial.eval α R.num ≠ 0
  have hC_sum : (∑ α ∈ T_R \ T_f, χ (Polynomial.eval α R.num / Polynomial.eval α R.denom)) =
      ∑ α ∈ C_roots, χ (Polynomial.eval α R.num / Polynomial.eval α R.denom) :=
    (sum_subset (filter_subset _ _) fun α hα hnot ↦ by
      have h0 : Polynomial.eval α R.num = 0 := not_not.mp fun hne ↦ hnot (mem_filter.mpr ⟨hα, hne⟩)
      simp [h0, MulChar.map_nonunit χ not_isUnit_zero]).symm
  have hC_norm : ‖∑ α ∈ C_roots, χ (Polynomial.eval α R.num / Polynomial.eval α R.denom)‖ ≤
      (C_roots.card : ℝ) * Real.sqrt (Fintype.card F) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun α hα ↦ ?_).trans ?_)
    · obtain ⟨hαs, hRn⟩ := mem_filter.mp hα; exact (norm_mulChar_unit_eq_one χ
        (Units.mk0 _ (div_ne_zero hRn (mem_filter.mp (mem_sdiff.mp hαs).1).2))).le
    · rw [sum_const, nsmul_eq_mul, mul_one]; exact le_mul_of_one_le_right (Nat.cast_nonneg _)
        (Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α := F)))
  have hcard_le : (C_roots.card : ℝ) ≤ ∑ P ∈ S \ S₀, (P.natDegree : ℝ) := by
    have hinj : Set.InjOn (fun α : F ↦ (X - C α : F[X])) C_roots := fun a _ b _ h ↦
      Polynomial.C_injective (sub_right_injective h)
    have hmaps : ∀ α ∈ C_roots, (X - C α : F[X]) ∈ S \ S₀ := by
      intro α hα; obtain ⟨hαs, hRn⟩ := mem_filter.mp hα; obtain ⟨hTR, hTf⟩ := mem_sdiff.mp hαs
      have hf20 : Polynomial.eval α f₂ = 0 :=
        not_not.mp fun h ↦ hTf (mem_filter.mpr ⟨mem_univ _, h⟩)
      refine mem_sdiff.mpr ⟨hS_fac (X - C α) (monic_X_sub_C α) (irreducible_X_sub_C α)
        ((dvd_iff_isRoot.mpr hf20).mul_left _), fun hmem₀ ↦ ?_⟩
      rcases (mem_filter.mp hmem₀).2 with h1 | h2
      · exact hRn (by obtain ⟨q, hq⟩ := h1; simp [hq])
      · exact (mem_filter.mp hTR).2 (by obtain ⟨q, hq⟩ := h2; simp [hq])
    rw [(card_image_of_injOn hinj).symm, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
      show (∑ P ∈ C_roots.image (fun α : F ↦ (X - C α : F[X])), (1 : ℝ)) =
        ∑ P ∈ C_roots.image (fun α : F ↦ (X - C α : F[X])), (P.natDegree : ℝ) from
          sum_congr rfl fun P hP ↦ by
            obtain ⟨α, _, rfl⟩ := mem_image.mp hP; simp]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmaps) fun _ _ _ ↦ Nat.cast_nonneg _
  have hsum_diff : (∑ α ∈ T_f, χ (Polynomial.eval α f₁ / Polynomial.eval α f₂)) =
      (∑ α ∈ T_R, χ (Polynomial.eval α R.num / Polynomial.eval α R.denom)) -
        ∑ α ∈ T_R \ T_f, χ (Polynomial.eval α R.num / Polynomial.eval α R.denom) := by
    rw [sum_congr rfl hterm_eq, ← sum_sdiff hsub_T, add_sub_cancel_left]
  rw [hsum_diff, hC_sum]; refine (norm_sub_le _ _).trans ((add_le_add hbound₀ hC_norm).trans ?_)
  rw [← add_mul, ← sum_sdiff (filter_subset (fun P : F[X] ↦ P ∣ R.num ∨ P ∣ R.denom) S)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  linarith [add_comm (∑ P ∈ S₀, (P.natDegree : ℝ)) (∑ P ∈ S \ S₀, (P.natDegree : ℝ))]

end MainTheorems

end Papers.arxiv_2410_03836
