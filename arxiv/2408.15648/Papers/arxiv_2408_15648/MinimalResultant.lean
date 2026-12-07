module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khoa D. Nguyen, Anwesh Ray, "Counting
   rational maps on $\mathbb{P}^1$ with prescribed local conditions", arXiv:2408.15648 (v5,
   arXiv:2408.15648v3), https://arxiv.org/abs/2408.15648,
   DOI: https://doi.org/10.1007/s40993-026-00703-8. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Polynomial.ProjectiveLine
public import PaperLib.FieldTheory.RatFunc.FractionDegree
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Papers.arxiv_2408_15648.PGLResultantTransform
import PaperLib.Dynamics.Polynomial.RationalIterate
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Infinite
import TauCeti.Algebra.Polynomial.Homogenize
import TauCeti.FieldTheory.RatFunc.NumDenom

/-!
# Minimal Resultants, Good Reduction, and Local Resultant Loci

Formalizes good reduction of rational maps `φ ∈ ℚ(z)` at primes `p` and its three-way
characterization, local minimal resultant exponents `ε_p(φ)`, minimal resultants `ℜ_φ`, global
minimality criteria under `PGL₂(ℚ)` conjugation, the errata counterexample for the typographical
formula `ord_p(Res(φ)) = p^{ε_p(φ)}`, and the local resultant-nondivisibility loci `𝒩_p^{(k)}`,
`𝒢_p`, `𝒱_Σ`, and `𝒲_Σ` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_15648.HasGoodReductionAt`,
  `Papers.arxiv_2408_15648.hasGoodReductionAt_tfae`: good reduction at a prime `p` and its
  three-way equivalence with degree preservation modulo `p` and absence of common projective roots
  over `𝔽̄_p`.
* `Papers.arxiv_2408_15648.ordRes`, `Papers.arxiv_2408_15648.localMinExp`,
  `Papers.arxiv_2408_15648.minimalResultant`, `Papers.arxiv_2408_15648.IsMinimalAt`,
  `Papers.arxiv_2408_15648.IsGloballyMinimal`,
  `Papers.arxiv_2408_15648.isGloballyMinimal_iff_minimalResultant_eq`: local minimal valuation
  exponents, minimal resultant `ℜ_φ = ∏_p p^{ε_p(φ)}`, and equivalence of global minimality with
  `ℜ_φ = |Res(φ)|`.
* `Papers.arxiv_2408_15648.minimalAt_paper_typo_counterexample`: counterexample for the
  `v5_Submitted.tex:684` typographical formula `ord_p(Res(φ)) = p^{ε_p(φ)}`.
* `Papers.arxiv_2408_15648.exists_ordRes_conjByPGL_eq`,
  `Papers.arxiv_2408_15648.isGloballyMinimal_of_ordRes_le_sub_one`,
  `Papers.arxiv_2408_15648.isGloballyMinimal_of_odd_of_ordRes_le`: `p`-adic valuation identity
  under conjugation and sufficient valuation bounds (`≤ d - 1` for all `d`, and `≤ 2d - 1` for odd
  `d`) for global minimality.
* `Papers.arxiv_2408_15648.notDivResLocus`, `Papers.arxiv_2408_15648.goodReductionLocus`,
  `Papers.arxiv_2408_15648.VSigma`, `Papers.arxiv_2408_15648.WSigma`,
  `Papers.arxiv_2408_15648.isGloballyMinimal_of_mem_VSigma`,
  `Papers.arxiv_2408_15648.isGloballyMinimal_of_mem_WSigma`: local nondivisibility subsets and
  global minimality of every map in `𝒱_Σ` (and in `𝒲_Σ` when `d` is odd).

## Source correspondence

* `arXiv:2408.15648v3`, Section 4.1 (`v5_Submitted.tex:667-674`): mod-`p` reduction and three-way
  characterization of good reduction.
* `arXiv:2408.15648v3`, Section 4.1 (`v5_Submitted.tex:679-687`): `ε_p(φ)`, minimal resultant
  `ℜ_φ`, minimality at `p`, and global minimality.
* `arXiv:2408.15648v3`, Section 4.1 (`v5_Submitted.tex:690-710`): valuation criteria for global
  minimality and subsets `𝒩_p^{(k)}`, `𝒢_p`, `𝒱_Σ`, `𝒲_Σ`.

## Formalization Notes

* `v5_Submitted.tex:684`: the bullet defining minimality at `p` writes
  `ord_p(Res(φ)) = p^{ε_p(φ)}` instead of `ord_p(Res(φ)) = ε_p(φ)`. Under `p^{ε_p(φ)}`, the next
  bullet's stated equivalence (`ℜ_φ = |Res(φ)|` iff minimal at every prime) fails already for
  `φ(z) = z²` at `p = 2` (`minimalAt_paper_typo_counterexample`), since `ℜ_φ = |Res(φ)| = 1` gives
  `ord_2(Res(φ)) = 0 = ε_2(φ)` whereas `2^{ε_2(φ)} = 1`. `IsMinimalAt` formalizes the intended
  identity `ord_p(Res(φ)) = ε_p(φ)`, under which `isGloballyMinimal_iff_minimalResultant_eq` holds.
-/

@[expose] public section

namespace Papers.arxiv_2408_15648

open scoped Polynomial MatrixGroups

/-! ### 1. Good reduction modulo `p` and three-way characterization -/

/-- A rational map `φ ∈ ℚ(X)` has good reduction at `p` if `p` does not divide `Res(φ)`. -/
def HasGoodReductionAt (p : ℕ) (φ : RatFunc ℚ) : Prop :=
  ¬ ((p : ℤ) ∣ ratMapResultant φ)

theorem hasGoodReductionAt_def (p : ℕ) (φ : RatFunc ℚ) :
    HasGoodReductionAt p φ = ¬ ((p : ℤ) ∣ ratMapResultant φ) :=
  rfl

@[simp, grind =]
theorem hasGoodReductionAt_iff {p : ℕ} {φ : RatFunc ℚ} :
    HasGoodReductionAt p φ ↔ ¬ ((p : ℤ) ∣ ratMapResultant φ) :=
  Iff.rfl

/-- Mod-`p` reduced univariate numerator polynomial `F̃(X, 1) ∈ (ℤ/pℤ)[X]` of the normalized
primitive homogeneous model of `φ ∈ ℚ(X)`. -/
noncomputable def modPRedNum (p : ℕ) (φ : RatFunc ℚ) : (ZMod p)[X] :=
  coeffPolyA (ratMapDeg φ) fun i ↦ ((projToPrimTuple (ratMapPoint φ rfl)).1 i : ZMod p)

/-- Mod-`p` reduced univariate denominator polynomial `G̃(X, 1) ∈ (ℤ/pℤ)[X]` of the normalized
primitive homogeneous model of `φ ∈ ℚ(X)`. -/
noncomputable def modPRedDenom (p : ℕ) (φ : RatFunc ℚ) : (ZMod p)[X] :=
  coeffPolyB (ratMapDeg φ) fun i ↦ ((projToPrimTuple (ratMapPoint φ rfl)).1 i : ZMod p)

/-- Mod-`p` reduced homogeneous numerator form `F̃(X, Y) ∈ (ℤ/pℤ)[X, Y]` of `φ ∈ ℚ(X)`. -/
noncomputable def modPRedHomogA (p : ℕ) (φ : RatFunc ℚ) : MvPolynomial (Fin 2) (ZMod p) :=
  homogFormA (ratMapDeg φ) fun i ↦ ((projToPrimTuple (ratMapPoint φ rfl)).1 i : ZMod p)

/-- Mod-`p` reduced homogeneous denominator form `G̃(X, Y) ∈ (ℤ/pℤ)[X, Y]` of `φ ∈ ℚ(X)`. -/
noncomputable def modPRedHomogB (p : ℕ) (φ : RatFunc ℚ) : MvPolynomial (Fin 2) (ZMod p) :=
  homogFormB (ratMapDeg φ) fun i ↦ ((projToPrimTuple (ratMapPoint φ rfl)).1 i : ZMod p)

theorem modPRedNum_def (p : ℕ) (φ : RatFunc ℚ) :
    modPRedNum p φ =
      coeffPolyA (ratMapDeg φ) fun i ↦ ((projToPrimTuple (ratMapPoint φ rfl)).1 i : ZMod p) :=
  rfl

theorem modPRedDenom_def (p : ℕ) (φ : RatFunc ℚ) :
    modPRedDenom p φ =
      coeffPolyB (ratMapDeg φ) fun i ↦ ((projToPrimTuple (ratMapPoint φ rfl)).1 i : ZMod p) :=
  rfl

theorem modPRedHomogA_def (p : ℕ) (φ : RatFunc ℚ) :
    modPRedHomogA p φ =
      homogFormA (ratMapDeg φ) fun i ↦ ((projToPrimTuple (ratMapPoint φ rfl)).1 i : ZMod p) :=
  rfl

theorem modPRedHomogB_def (p : ℕ) (φ : RatFunc ℚ) :
    modPRedHomogB p φ =
      homogFormB (ratMapDeg φ) fun i ↦ ((projToPrimTuple (ratMapPoint φ rfl)).1 i : ZMod p) :=
  rfl

private lemma homogenize_coeffPolyA {R : Type*} [CommSemiring R] (d : ℕ)
    (v : Fin (2 * d + 2) → R) :
    (coeffPolyA d v).homogenize d = homogFormA d v := by
  refine Polynomial.homogenize_eq_of_isHomogeneous (isHomogeneous_homogFormA d v) ?_
  rw [homogFormA_def, coeffPolyA_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Polynomial.C_eq_algebraMap]

private lemma homogenize_coeffPolyB {R : Type*} [CommSemiring R] (d : ℕ)
    (v : Fin (2 * d + 2) → R) :
    (coeffPolyB d v).homogenize d = homogFormB d v := by
  refine Polynomial.homogenize_eq_of_isHomogeneous (isHomogeneous_homogFormB d v) ?_
  rw [homogFormB_def, coeffPolyB_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Polynomial.C_eq_algebraMap]

private lemma max_natDegree_and_isCoprime_iff_ratMapDeg_div {K : Type*} [Field K] {d : ℕ}
    (hd : 1 ≤ d) {f g : K[X]} (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) :
    (max f.natDegree g.natDegree = d ∧ IsCoprime f g) ↔
      (g ≠ 0 ∧ ratMapDeg (algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g) = d) := by
  constructor
  · rintro ⟨hmax, hcop⟩
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [isCoprime_zero_right] at hcop
      have hf0 : f.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hcop
      simp [hf0] at hmax
      omega
    refine ⟨hg0, ?_⟩
    rw [ratMapDeg_def, RatFunc.natDegree_num_div_of_isCoprime hcop hg0,
      RatFunc.natDegree_denom_div_of_isCoprime hcop hg0]
    exact hmax
  · rintro ⟨hg0, hdeg⟩
    classical
    let c := EuclideanDomain.gcd f g
    have hc0 : c ≠ 0 := fun hz ↦ hg0 (EuclideanDomain.gcd_eq_zero_iff.mp hz).2
    obtain ⟨f₁, hf₁⟩ := EuclideanDomain.gcd_dvd_left f g
    obtain ⟨g₁, hg₁⟩ := EuclideanDomain.gcd_dvd_right f g
    have hg₁0 : g₁ ≠ 0 := fun hz ↦ hg0 (by rw [hg₁, hz, mul_zero])
    have hcop₁ : IsCoprime f₁ g₁ := by
      rw [← EuclideanDomain.gcd_isUnit_iff]
      let u := EuclideanDomain.gcd f₁ g₁
      have hu_dvd_f : c * u ∣ f := by
        rw [hf₁]
        exact mul_dvd_mul_left c (EuclideanDomain.gcd_dvd_left f₁ g₁)
      have hu_dvd_g : c * u ∣ g := by
        rw [hg₁]
        exact mul_dvd_mul_left c (EuclideanDomain.gcd_dvd_right f₁ g₁)
      obtain ⟨w, hw⟩ := EuclideanDomain.dvd_gcd hu_dvd_f hu_dvd_g
      have hcu : c * (u * w) = c * 1 := by linear_combination -hw
      have huw : u * w = 1 := mul_left_cancel₀ hc0 hcu
      exact IsUnit.of_mul_eq_one w huw
    have hdiv : algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g =
        algebraMap K[X] (RatFunc K) f₁ / algebraMap K[X] (RatFunc K) g₁ := by
      have hc_alg : algebraMap K[X] (RatFunc K) c ≠ 0 :=
        RatFunc.algebraMap_ne_zero hc0
      have hff : f = c * f₁ := hf₁
      have hgg : g = c * g₁ := hg₁
      rw [hff, hgg, map_mul, map_mul, mul_div_mul_left _ _ hc_alg]
    rw [hdiv, ratMapDeg_def, RatFunc.natDegree_num_div_of_isCoprime hcop₁ hg₁0,
      RatFunc.natDegree_denom_div_of_isCoprime hcop₁ hg₁0] at hdeg
    have hc_deg : c.natDegree = 0 := by
      rcases max_choice f₁.natDegree g₁.natDegree with hmax | hmax
      · have hf₁d : f₁.natDegree = d := hmax.symm.trans hdeg
        have hf₁0 : f₁ ≠ 0 := fun hz ↦ by simp [hz] at hf₁d; omega
        have hsum : f.natDegree = c.natDegree + f₁.natDegree := by
          rw [hf₁, Polynomial.natDegree_mul hc0 hf₁0]
        omega
      · have hg₁d : g₁.natDegree = d := hmax.symm.trans hdeg
        have hsum : g.natDegree = c.natDegree + g₁.natDegree := by
          rw [hg₁, Polynomial.natDegree_mul hc0 hg₁0]
        omega
    have hc_unit : IsUnit c := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hc_deg]
      refine Polynomial.isUnit_C.mpr (Ne.isUnit ?_)
      intro hc0_const
      apply hc0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hc_deg, hc0_const, Polynomial.C_0]
    have hcop : IsCoprime f g := EuclideanDomain.gcd_isUnit_iff.mp hc_unit
    refine ⟨?_, hcop⟩
    have hdeg' : ratMapDeg (algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g) = d := by
      rwa [hdiv, ratMapDeg_def, RatFunc.natDegree_num_div_of_isCoprime hcop₁ hg₁0,
        RatFunc.natDegree_denom_div_of_isCoprime hcop₁ hg₁0]
    rw [ratMapDeg_def, RatFunc.natDegree_num_div_of_isCoprime hcop hg0,
      RatFunc.natDegree_denom_div_of_isCoprime hcop hg0] at hdeg'
    exact hdeg'

/-- Three-way characterization of good reduction at a prime `p` for a rational map `φ ∈ ℚ(X)` of
degree `d ≥ 1`: preservation of the rational-map degree modulo `p`, absence of common projective
roots of `(F̃, G̃)` in `ℙ¹(𝔽̄_p)`, and nondivisibility of `Res(φ)` by `p`. -/
theorem hasGoodReductionAt_tfae (p : ℕ) [Fact p.Prime] {φ : RatFunc ℚ} (hφ : 1 ≤ ratMapDeg φ) :
    [modPRedDenom p φ ≠ 0 ∧
        ratMapDeg (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (modPRedNum p φ) /
          algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (modPRedDenom p φ)) = ratMapDeg φ,
      MvPolynomial.HasNoCommonProjRoot (AlgebraicClosure (ZMod p))
        (modPRedHomogA p φ) (modPRedHomogB p φ),
      HasGoodReductionAt p φ].TFAE := by
  let d := ratMapDeg φ
  let Q := (projToPrimTuple (ratMapPoint φ rfl)).1
  let Qbar : Fin (2 * d + 2) → ZMod p := fun i ↦ (Q i : ZMod p)
  have h13 :
      (modPRedDenom p φ ≠ 0 ∧
          ratMapDeg (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (modPRedNum p φ) /
            algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (modPRedDenom p φ)) = d) ↔
        HasGoodReductionAt p φ := by
    rw [modPRedNum_def, modPRedDenom_def,
      ← max_natDegree_and_isCoprime_iff_ratMapDeg_div hφ
        (natDegree_coeffPolyA_le d Qbar) (natDegree_coeffPolyB_le d Qbar),
      ← resultant_ne_zero_iff_max_natDegree_eq_and_isCoprime hφ
        (natDegree_coeffPolyA_le d Qbar) (natDegree_coeffPolyB_le d Qbar)]
    rw [hasGoodReductionAt_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ne_eq]
    have hcast : (ratMapResultant φ : ZMod p) =
        Polynomial.resultant (coeffPolyA d Qbar) (coeffPolyB d Qbar) d d := by
      rw [ratMapResultant_def, projResultant_def, ← aeval_genericResultant d Qbar]
      change (Int.castRingHom (ZMod p)) (MvPolynomial.eval Q (genericResultant d)) =
        MvPolynomial.aeval Qbar (genericResultant d)
      have hev : MvPolynomial.eval Q (genericResultant d) =
          MvPolynomial.eval₂ (RingHom.id ℤ) Q (genericResultant d) := rfl
      rw [hev, MvPolynomial.hom_eval₂, MvPolynomial.aeval_def]
      rfl
    rw [hcast]
  have h23 :
      MvPolynomial.HasNoCommonProjRoot (AlgebraicClosure (ZMod p))
          (modPRedHomogA p φ) (modPRedHomogB p φ) ↔
        HasGoodReductionAt p φ := by
    rw [modPRedHomogA_def, modPRedHomogB_def, ← homogenize_coeffPolyA, ← homogenize_coeffPolyB,
      ← Polynomial.isRationalMapPair_iff_hasNoCommonProjRoot
        (natDegree_coeffPolyA_le d Qbar) (natDegree_coeffPolyB_le d Qbar),
      Polynomial.isRationalMapPair_iff]
    have hpair :
        ((coeffPolyA d Qbar ≠ 0 ∨ coeffPolyB d Qbar ≠ 0) ∧
            max (coeffPolyA d Qbar).natDegree (coeffPolyB d Qbar).natDegree = d ∧
            IsCoprime (coeffPolyA d Qbar) (coeffPolyB d Qbar)) ↔
          (max (coeffPolyA d Qbar).natDegree (coeffPolyB d Qbar).natDegree = d ∧
            IsCoprime (coeffPolyA d Qbar) (coeffPolyB d Qbar)) := by
      refine ⟨fun h ↦ h.2, fun ⟨hmax, hcop⟩ ↦ ⟨?_, hmax, hcop⟩⟩
      by_contra! h0
      rcases h0 with ⟨hA0, hB0⟩
      simp [hA0, hB0] at hmax
      omega
    rw [hpair, max_natDegree_and_isCoprime_iff_ratMapDeg_div hφ
      (natDegree_coeffPolyA_le d Qbar) (natDegree_coeffPolyB_le d Qbar)]
    exact h13
  tfae_have 1 ↔ 3 := h13
  tfae_have 2 ↔ 3 := h23
  tfae_finish

/-! ### 2. Minimal resultants, global minimality, and errata counterexample -/

/-- `p`-adic valuation `ord_p(Res(φ))` of the resultant of `φ ∈ ℚ(X)`. -/
noncomputable def ordRes (p : ℕ) (φ : RatFunc ℚ) : ℕ :=
  padicValNat p (ratMapResultant φ).natAbs

theorem ordRes_def (p : ℕ) (φ : RatFunc ℚ) :
    ordRes p φ = padicValNat p (ratMapResultant φ).natAbs :=
  rfl

private lemma padicValNat_finset_prod (p : ℕ) (hp : p.Prime) (S : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ q ∈ S, f q ≠ 0) :
    padicValNat p (∏ q ∈ S, f q) = ∑ q ∈ S, padicValNat p (f q) := by
  let _ : Fact p.Prime := ⟨hp⟩
  classical
  induction S using Finset.induction_on with
  | empty => simp [Nat.padicValNat_def]
  | insert a S ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a S)
    have hS0 : ∀ q ∈ S, f q ≠ 0 := fun q hq ↦ hf q (Finset.mem_insert_of_mem hq)
    have hprod0 : ∏ q ∈ S, f q ≠ 0 := Finset.prod_ne_zero_iff.mpr hS0
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Nat.padicValNat_def,
      Nat.multiplicity_mul ha0 hprod0, ← Nat.padicValNat_def, ← Nat.padicValNat_def, ih hS0]

/-- For `p` prime and `1 ≤ ratMapDeg φ`, good reduction at `p` holds iff `ordRes p φ = 0`. -/
theorem hasGoodReductionAt_iff_ordRes_eq_zero {p : ℕ} (hp : p.Prime) {φ : RatFunc ℚ}
    (hφ : 1 ≤ ratMapDeg φ) :
    HasGoodReductionAt p φ ↔ ordRes p φ = 0 := by
  rw [hasGoodReductionAt_iff, ordRes_def, Int.ofNat_dvd_left, Nat.padicValNat_def,
    Nat.multiplicity_eq_zero_iff]
  have hne : (ratMapResultant φ).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (ratMapResultant_ne_zero hφ)
  simp [hp.ne_one, hne]

/-- Local minimal resultant exponent `ε_p(φ) = min_{A ∈ PGL₂(ℚ)} ord_p(Res(φ^A))`. -/
noncomputable def localMinExp (p : ℕ) (φ : RatFunc ℚ) : ℕ :=
  sInf (Set.range fun A : PGL(2, ℚ) ↦ ordRes p (conjByPGL φ A))

theorem localMinExp_def (p : ℕ) (φ : RatFunc ℚ) :
    localMinExp p φ = sInf (Set.range fun A : PGL(2, ℚ) ↦ ordRes p (conjByPGL φ A)) :=
  rfl

/-- `ε_p(φ) ≤ ord_p(Res(φ))` for every `p` and `φ`, witnessed by `A = 1`. -/
theorem localMinExp_le_ordRes (p : ℕ) (φ : RatFunc ℚ) :
    localMinExp p φ ≤ ordRes p φ := by
  rw [localMinExp_def]
  refine Nat.sInf_le ⟨1, ?_⟩
  dsimp only
  rw [conjByPGL_one]

/-- Minimal resultant `ℜ_φ := ∏_p p^{ε_p(φ)}` over all primes `p`. -/
noncomputable def minimalResultant (φ : RatFunc ℚ) : ℕ :=
  ∏ᶠ p : ℕ, if p.Prime then p ^ localMinExp p φ else 1

theorem minimalResultant_def (φ : RatFunc ℚ) :
    minimalResultant φ = ∏ᶠ p : ℕ, if p.Prime then p ^ localMinExp p φ else 1 :=
  rfl

/-- For `1 ≤ ratMapDeg φ`, only finitely many primes have `localMinExp p φ ≠ 0`. -/
theorem finite_mulSupport_minimalResultant {φ : RatFunc ℚ} (hφ : 1 ≤ ratMapDeg φ) :
    (Function.mulSupport fun p : ℕ ↦ if p.Prime then p ^ localMinExp p φ else 1).Finite := by
  have hN : (ratMapResultant φ).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (ratMapResultant_ne_zero hφ)
  refine (Set.finite_le_nat (ratMapResultant φ).natAbs).subset fun p hp ↦ ?_
  rw [Function.mem_mulSupport] at hp
  split_ifs at hp with hprime
  · have hexp_ne : localMinExp p φ ≠ 0 := fun hz ↦ hp (by simp [hz])
    have hord_pos : 0 < ordRes p φ :=
      Nat.pos_of_ne_zero (fun hz ↦ hexp_ne (Nat.eq_zero_of_le_zero
        ((localMinExp_le_ordRes p φ).trans hz.le)))
    have hdvd : p ∣ (ratMapResultant φ).natAbs := by
      by_contra hndvd
      rw [ordRes_def, Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hndvd] at hord_pos
      omega
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd
  · exact absurd rfl hp

/-- For `1 ≤ ratMapDeg φ`, `minimalResultant φ` is strictly positive. -/
theorem minimalResultant_pos {φ : RatFunc ℚ} (hφ : 1 ≤ ratMapDeg φ) :
    0 < minimalResultant φ := by
  rw [minimalResultant_def, finprod_eq_prod _ (finite_mulSupport_minimalResultant hφ)]
  refine Finset.prod_pos fun p _ ↦ ?_
  split_ifs with hp
  · exact pow_pos hp.pos _
  · exact zero_lt_one

/-- For `1 ≤ ratMapDeg φ` and any prime `p`, the `p`-adic valuation of `minimalResultant φ`
equals `localMinExp p φ`. -/
theorem padicValNat_minimalResultant {p : ℕ} (hp : p.Prime) {φ : RatFunc ℚ}
    (hφ : 1 ≤ ratMapDeg φ) :
    padicValNat p (minimalResultant φ) = localMinExp p φ := by
  let _ : Fact p.Prime := ⟨hp⟩
  classical
  let f : ℕ → ℕ := fun q ↦ if q.Prime then q ^ localMinExp q φ else 1
  have hfin := finite_mulSupport_minimalResultant hφ
  let S : Finset ℕ := insert p hfin.toFinset
  have hsub : Function.mulSupport f ⊆ ↑S := fun q hq ↦
    Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr hq)
  rw [minimalResultant_def, finprod_eq_prod_of_mulSupport_subset f hsub]
  have hne : ∀ q ∈ S, f q ≠ 0 := by
    intro q _
    by_cases hq : q.Prime
    · simp [f, hq, hq.ne_zero]
    · simp [f, hq]
  rw [padicValNat_finset_prod p hp S f hne, Finset.sum_eq_single p]
  · simp [f, hp, Nat.padicValNat_def]
  · intro q _ hqp
    by_cases hq : q.Prime
    · have hndvd : ¬ p ∣ q ^ localMinExp q φ := fun hdvd ↦
        hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hdvd)).symm
      simp [f, hq, Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hndvd]
    · simp [f, hq, Nat.padicValNat_def]
  · intro hpS
    exact absurd (Finset.mem_insert_self p _) hpS

/-- A rational map `φ ∈ ℚ(X)` is minimal at `p` if `ord_p(Res(φ)) = ε_p(φ)`. -/
def IsMinimalAt (p : ℕ) (φ : RatFunc ℚ) : Prop :=
  ordRes p φ = localMinExp p φ

theorem isMinimalAt_def (p : ℕ) (φ : RatFunc ℚ) :
    IsMinimalAt p φ = (ordRes p φ = localMinExp p φ) :=
  rfl

@[simp, grind =]
theorem isMinimalAt_iff {p : ℕ} {φ : RatFunc ℚ} :
    IsMinimalAt p φ ↔ ordRes p φ = localMinExp p φ :=
  Iff.rfl

/-- A rational map `φ ∈ ℚ(X)` is globally minimal if it is minimal at every prime `p`. -/
def IsGloballyMinimal (φ : RatFunc ℚ) : Prop :=
  ∀ p : ℕ, p.Prime → IsMinimalAt p φ

theorem isGloballyMinimal_def (φ : RatFunc ℚ) :
    IsGloballyMinimal φ = ∀ p : ℕ, p.Prime → IsMinimalAt p φ :=
  rfl

@[simp, grind =]
theorem isGloballyMinimal_iff {φ : RatFunc ℚ} :
    IsGloballyMinimal φ ↔ ∀ p : ℕ, p.Prime → IsMinimalAt p φ :=
  Iff.rfl

/-- For `1 ≤ ratMapDeg φ`, `φ` is globally minimal if and only if `ℜ_φ = |Res(φ)|`. -/
theorem isGloballyMinimal_iff_minimalResultant_eq {φ : RatFunc ℚ} (hφ : 1 ≤ ratMapDeg φ) :
    IsGloballyMinimal φ ↔ (minimalResultant φ : ℤ) = |ratMapResultant φ| := by
  rw [← Int.natCast_natAbs, Nat.cast_inj]
  have h1_ne : minimalResultant φ ≠ 0 := (minimalResultant_pos hφ).ne'
  have h2_ne : (ratMapResultant φ).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (ratMapResultant_ne_zero hφ)
  constructor
  · intro hglob
    refine Nat.factorization_inj h1_ne h2_ne ?_
    ext p
    by_cases hp : p.Prime
    · rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp,
        ← Nat.padicValNat_def, ← Nat.padicValNat_def,
        padicValNat_minimalResultant hp hφ, ← ordRes_def, (hglob p hp).symm]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · intro heq p hp
    rw [isMinimalAt_iff, ordRes_def, ← heq, padicValNat_minimalResultant hp hφ]

/-- Compiling counterexample for the typographical exponent in `v5_Submitted.tex:684`: for the
globally minimal quadratic map `φ(z) = z²` (`ratMapDeg φ = 2`), `ℜ_φ = |Res(φ)| = 1` and `φ` is
globally minimal, yet at `p = 2` we have `ord_2(Res(φ)) = 0 ≠ 1 = 2^{ε_2(φ)}`. -/
theorem minimalAt_paper_typo_counterexample :
    let φ : RatFunc ℚ := (RatFunc.X : RatFunc ℚ) ^ 2
    ratMapDeg φ = 2 ∧
      IsGloballyMinimal φ ∧
      (minimalResultant φ : ℤ) = |ratMapResultant φ| ∧
      Nat.Prime 2 ∧
      ordRes 2 φ ≠ 2 ^ localMinExp 2 φ := by
  intro φ
  have hdiv : φ = algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ 2) /
      algebraMap ℚ[X] (RatFunc ℚ) 1 := by
    simp [φ, RatFunc.algebraMap_X]
  have hcop : IsCoprime (Polynomial.X ^ 2 : ℚ[X]) 1 := isCoprime_one_right
  have hnum : φ.num = Polynomial.X ^ 2 := by
    rw [hdiv, RatFunc.num_div_eq_of_isCoprime hcop one_ne_zero]
    simp
  have hden : φ.denom = 1 := by
    rw [hdiv, RatFunc.denom_div_eq_of_isCoprime hcop one_ne_zero]
    simp
  have hdeg : ratMapDeg φ = 2 := by
    rw [ratMapDeg_def, hnum, hden]
    simp
  let Q₀ : Fin (2 * 2 + 2) → ℤ := fun k ↦ if k.1 = 2 ∨ k.1 = 3 then 1 else 0
  have hQ₀_prim : IsNormalizedPrimTuple Q₀ := by
    refine ⟨⟨2, by decide, fun j hj ↦ ?_⟩, ?_⟩
    · fin_cases j <;> simp [Q₀] at hj ⊢
    · refine dvd_antisymm_of_normalize_eq Finset.normalize_gcd normalize_one ?_ (one_dvd _)
      simpa [Q₀] using Finset.gcd_dvd (f := Q₀) (Finset.mem_univ (2 : Fin 6))
  have hpt : ratMapPoint φ hdeg = primTupleToProj ⟨Q₀, hQ₀_prim⟩ := by
    rw [ratMapPoint_def, primTupleToProj_def, Projectivization.mk_eq_mk_iff ℚ]
    refine ⟨1, ?_⟩
    have hA := coeffPolyA_ratMapCoordVec hdeg.le
    have hB := coeffPolyB_ratMapCoordVec hdeg.le
    ext k
    simp only [one_smul, Function.comp_apply]
    fin_cases k
    · have h0 := congrArg (fun p : ℚ[X] ↦ p.coeff 0) hA
      simp [coeff_coeffPolyA, hnum] at h0
      simp [Q₀, h0.symm]
    · have h1 := congrArg (fun p : ℚ[X] ↦ p.coeff 1) hA
      simp [coeff_coeffPolyA, hnum] at h1
      simp [Q₀, h1.symm]
    · have h2 := congrArg (fun p : ℚ[X] ↦ p.coeff 2) hA
      simp [coeff_coeffPolyA, hnum] at h2
      simp [Q₀, h2.symm]
    · have h3 := congrArg (fun p : ℚ[X] ↦ p.coeff 0) hB
      simp [coeff_coeffPolyB, hden] at h3
      simp [Q₀, h3.symm]
    · have h4 := congrArg (fun p : ℚ[X] ↦ p.coeff 1) hB
      simp [coeff_coeffPolyB, hden, Polynomial.coeff_one] at h4
      simp [Q₀, h4.symm]
    · have h5 := congrArg (fun p : ℚ[X] ↦ p.coeff 2) hB
      simp [coeff_coeffPolyB, hden, Polynomial.coeff_one] at h5
      simp [Q₀, h5.symm]
  have hres : ratMapResultant φ = 1 := by
    rw [← ratMapPoint_projResultant φ hdeg, hpt, projResultant_primTupleToProj]
    exact eval_genericResultant_Xd_one 2
  have hord : ∀ p : ℕ, ordRes p φ = 0 := fun p ↦ by
    simp [ordRes_def, hres, Nat.padicValNat_def]
  have hmin : ∀ p : ℕ, localMinExp p φ = 0 := fun p ↦
    Nat.eq_zero_of_le_zero ((localMinExp_le_ordRes p φ).trans (hord p).le)
  have hglob : IsGloballyMinimal φ := fun p _ ↦ by rw [isMinimalAt_iff, hord, hmin]
  have hd1 : 1 ≤ ratMapDeg φ := by omega
  refine ⟨hdeg, hglob, (isGloballyMinimal_iff_minimalResultant_eq hd1).mp hglob, Nat.prime_two, ?_⟩
  rw [hord 2, hmin 2]
  decide

/-! ### 3. Sufficient valuation bounds and local resultant loci -/

/-- `p`-adic valuation identity under `PGL(2, ℚ)` conjugation: for any prime `p`, `1 ≤ ratMapDeg φ`,
and `A ∈ PGL₂(ℚ)`, there exist `g ≠ 0` and `Δ ≠ 0` with
`ordRes p (conjByPGL φ A) + 2 * d * padicValNat p g =
  ordRes p φ + (d ^ 2 + d) * padicValNat p Δ`. -/
theorem exists_ordRes_conjByPGL_eq {p : ℕ} (hp : p.Prime) {φ : RatFunc ℚ}
    (hφ : 1 ≤ ratMapDeg φ) (A : PGL(2, ℚ)) :
    ∃ g Δ : ℕ, g ≠ 0 ∧ Δ ≠ 0 ∧
      ordRes p (conjByPGL φ A) + 2 * ratMapDeg φ * padicValNat p g =
        ordRes p φ + (ratMapDeg φ ^ 2 + ratMapDeg φ) * padicValNat p Δ := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨M, hdet, hM⟩ := exists_int_matrix_lift_pgl A
  obtain ⟨g, hg, _, habs⟩ := ratMapResultant_conjByPGL_transform hφ M hdet hM
  let Δ := M.det.natAbs
  have hΔ : Δ ≠ 0 := Int.natAbs_ne_zero.mpr hdet
  have hdeg_A : 1 ≤ ratMapDeg (conjByPGL φ A) := by rwa [ratMapDeg_conjByPGL]
  have hresA_ne : (ratMapResultant (conjByPGL φ A)).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (ratMapResultant_ne_zero hdeg_A)
  have hres_ne : (ratMapResultant φ).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (ratMapResultant_ne_zero hφ)
  have hnat : g ^ (2 * ratMapDeg φ) * (ratMapResultant (conjByPGL φ A)).natAbs =
      Δ ^ (ratMapDeg φ ^ 2 + ratMapDeg φ) * (ratMapResultant φ).natAbs := by
    have hcast : ((g ^ (2 * ratMapDeg φ) *
        (ratMapResultant (conjByPGL φ A)).natAbs : ℕ) : ℤ) =
        ((Δ ^ (ratMapDeg φ ^ 2 + ratMapDeg φ) * (ratMapResultant φ).natAbs : ℕ) : ℤ) := by
      push_cast
      simpa [Δ, Int.natCast_natAbs] using habs
    exact Nat.cast_injective hcast
  have hval := congrArg (padicValNat p) hnat
  simp only [Nat.padicValNat_def] at hval
  rw [Nat.multiplicity_mul (pow_ne_zero _ hg) hresA_ne,
    Nat.multiplicity_mul (pow_ne_zero _ hΔ) hres_ne,
    Nat.multiplicity_pow _ _, Nat.multiplicity_pow _ _] at hval
  simp only [← Nat.padicValNat_def, ← ordRes_def] at hval
  exact ⟨g, Δ, hg, hΔ, by omega⟩

/-- If `ord_p(Res(φ)) ≤ d - 1` for every prime `p` (where `d = ratMapDeg φ ≥ 1`), then `φ` is
globally minimal. -/
theorem isGloballyMinimal_of_ordRes_le_sub_one {φ : RatFunc ℚ} (hφ : 1 ≤ ratMapDeg φ)
    (hord : ∀ p : ℕ, p.Prime → ordRes p φ ≤ ratMapDeg φ - 1) :
    IsGloballyMinimal φ := by
  intro p hp
  rw [isMinimalAt_iff]
  refine le_antisymm ?_ (localMinExp_le_ordRes p φ)
  rw [localMinExp_def]
  refine le_csInf ⟨ordRes p φ, 1, by dsimp only; rw [conjByPGL_one]⟩ ?_
  rintro _ ⟨A, rfl⟩
  obtain ⟨g, Δ, _, _, hval⟩ := exists_ordRes_conjByPGL_eq hp hφ A
  set d := ratMapDeg φ
  have hmod : ordRes p (conjByPGL φ A) % d = ordRes p φ % d := by
    have h1 : (ordRes p (conjByPGL φ A) + d * (2 * padicValNat p g)) % d =
        (ordRes p φ + d * ((d + 1) * padicValNat p Δ)) % d := by
      congr 1
      linear_combination hval
    rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at h1
  have hlt : ordRes p φ < d := by have := hord p hp; omega
  calc ordRes p φ = ordRes p φ % d := (Nat.mod_eq_of_lt hlt).symm
    _ = ordRes p (conjByPGL φ A) % d := hmod.symm
    _ ≤ ordRes p (conjByPGL φ A) := Nat.mod_le _ _

/-- If `d = ratMapDeg φ ≥ 1` is odd and `ord_p(Res(φ)) ≤ 2d - 1` for every prime `p`, then `φ` is
globally minimal. -/
theorem isGloballyMinimal_of_odd_of_ordRes_le {φ : RatFunc ℚ} (hφ : 1 ≤ ratMapDeg φ)
    (hodd : Odd (ratMapDeg φ))
    (hord : ∀ p : ℕ, p.Prime → ordRes p φ ≤ 2 * ratMapDeg φ - 1) :
    IsGloballyMinimal φ := by
  intro p hp
  rw [isMinimalAt_iff]
  refine le_antisymm ?_ (localMinExp_le_ordRes p φ)
  rw [localMinExp_def]
  refine le_csInf ⟨ordRes p φ, 1, by dsimp only; rw [conjByPGL_one]⟩ ?_
  rintro _ ⟨A, rfl⟩
  obtain ⟨g, Δ, _, _, hval⟩ := exists_ordRes_conjByPGL_eq hp hφ A
  set d := ratMapDeg φ
  rcases hodd with ⟨m, hm⟩
  have hmod : ordRes p (conjByPGL φ A) % (2 * d) = ordRes p φ % (2 * d) := by
    have h1 : (ordRes p (conjByPGL φ A) + (2 * d) * padicValNat p g) % (2 * d) =
        (ordRes p φ + (2 * d) * ((m + 1) * padicValNat p Δ)) % (2 * d) := by
      congr 1
      have hd2 : d ^ 2 + d = (2 * d) * (m + 1) := by rw [hm]; ring
      rw [hd2] at hval
      linear_combination hval
    rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at h1
  have hlt : ordRes p φ < 2 * d := by have := hord p hp; omega
  calc ordRes p φ = ordRes p φ % (2 * d) := (Nat.mod_eq_of_lt hlt).symm
    _ = ordRes p (conjByPGL φ A) % (2 * d) := hmod.symm
    _ ≤ ordRes p (conjByPGL φ A) := Nat.mod_le _ _

/-- Subset `𝒩_p^{(k)} ⊆ ℛ^{(d)}` of projective points in `ℛ^{(d)}` whose integer resultant is not
divisible by `p^k`. -/
def notDivResLocus (d p k : ℕ) : Set (ProjCoeffSpace d) :=
  {P ∈ ratMapLocus d | ¬ ((p : ℤ) ^ k ∣ projResultant P)}

theorem notDivResLocus_def (d p k : ℕ) :
    notDivResLocus d p k = {P ∈ ratMapLocus d | ¬ ((p : ℤ) ^ k ∣ projResultant P)} :=
  rfl

@[simp, grind =]
theorem mem_notDivResLocus_iff {d p k : ℕ} {P : ProjCoeffSpace d} :
    P ∈ notDivResLocus d p k ↔ P ∈ ratMapLocus d ∧ ¬ ((p : ℤ) ^ k ∣ projResultant P) :=
  Iff.rfl

theorem notDivResLocus_subset_ratMapLocus (d p k : ℕ) :
    notDivResLocus d p k ⊆ ratMapLocus d :=
  fun _ h ↦ h.1

/-- Good-reduction locus `𝒢_p := 𝒩_p^{(1)} ⊆ ℛ^{(d)}` at `p`. -/
def goodReductionLocus (d p : ℕ) : Set (ProjCoeffSpace d) :=
  notDivResLocus d p 1

theorem goodReductionLocus_def (d p : ℕ) :
    goodReductionLocus d p = notDivResLocus d p 1 :=
  rfl

@[simp, grind =]
theorem mem_goodReductionLocus_iff {d p : ℕ} {P : ProjCoeffSpace d} :
    P ∈ goodReductionLocus d p ↔ P ∈ ratMapLocus d ∧ ¬ ((p : ℤ) ∣ projResultant P) := by
  simp [goodReductionLocus_def]

/-- Subset `𝒱_Σ ⊆ ℛ^{(d)}` of degree-`d` maps with good reduction on `Σ` and `d`-power-free
resultant outside `Σ`. -/
def VSigma (d : ℕ) (S : Finset ℕ) : Set (ProjCoeffSpace d) :=
  (⋂ p ∈ S, goodReductionLocus d p) ∩
    (⋂ p ∈ {p : ℕ | p.Prime ∧ p ∉ S}, notDivResLocus d p d)

/-- Subset `𝒲_Σ ⊆ ℛ^{(d)}` of degree-`d` maps with good reduction on `Σ` and `(2d)`-power-free
resultant outside `Σ`. -/
def WSigma (d : ℕ) (S : Finset ℕ) : Set (ProjCoeffSpace d) :=
  (⋂ p ∈ S, goodReductionLocus d p) ∩
    (⋂ p ∈ {p : ℕ | p.Prime ∧ p ∉ S}, notDivResLocus d p (2 * d))

theorem VSigma_def (d : ℕ) (S : Finset ℕ) :
    VSigma d S =
      (⋂ p ∈ S, goodReductionLocus d p) ∩
        (⋂ p ∈ {p : ℕ | p.Prime ∧ p ∉ S}, notDivResLocus d p d) :=
  rfl

theorem WSigma_def (d : ℕ) (S : Finset ℕ) :
    WSigma d S =
      (⋂ p ∈ S, goodReductionLocus d p) ∩
        (⋂ p ∈ {p : ℕ | p.Prime ∧ p ∉ S}, notDivResLocus d p (2 * d)) :=
  rfl

private lemma exists_prime_not_mem_finset (S : Finset ℕ) :
    ∃ p : ℕ, p.Prime ∧ p ∉ S := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (S.sup id + 1)
  refine ⟨p, hp_prime, fun hp_mem ↦ ?_⟩
  have hle : p ≤ S.sup id := Finset.le_sup (f := id) hp_mem
  omega

/-- For every `S : Finset ℕ` (including `S = ∅`), `VSigma d S ⊆ ratMapLocus d`. -/
theorem VSigma_subset_ratMapLocus (d : ℕ) (S : Finset ℕ) :
    VSigma d S ⊆ ratMapLocus d := by
  intro P hP
  obtain ⟨p₀, hp₀, hp₀_not⟩ := exists_prime_not_mem_finset S
  exact ((Set.mem_iInter₂.mp hP.2) p₀ ⟨hp₀, hp₀_not⟩).1

/-- For every `S : Finset ℕ` (including `S = ∅`), `WSigma d S ⊆ ratMapLocus d`. -/
theorem WSigma_subset_ratMapLocus (d : ℕ) (S : Finset ℕ) :
    WSigma d S ⊆ ratMapLocus d := by
  intro P hP
  obtain ⟨p₀, hp₀, hp₀_not⟩ := exists_prime_not_mem_finset S
  exact ((Set.mem_iInter₂.mp hP.2) p₀ ⟨hp₀, hp₀_not⟩).1

private lemma ordRes_lt_of_not_pow_dvd {p k : ℕ} (hp : p.Prime) {φ : RatFunc ℚ}
    (hφ : 1 ≤ ratMapDeg φ) (hndvd : ¬ ((p : ℤ) ^ k ∣ ratMapResultant φ)) :
    ordRes p φ < k := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [ordRes_def, Nat.padicValNat_def]
  by_contra! hle
  apply hndvd
  rw [← Int.natCast_pow, Int.ofNat_dvd_left]
  exact (multiplicity_dvd_iff_le
    (Int.natAbs_ne_zero.mpr (ratMapResultant_ne_zero hφ))).mpr hle

/-- Every point `P ∈ VSigma d S` (`d ≥ 1`) corresponds under `locusToRatMap` to a globally minimal
rational map of degree `d` having good reduction at every `p ∈ S`. -/
theorem isGloballyMinimal_of_mem_VSigma {d : ℕ} (hd : 1 ≤ d) {S : Finset ℕ}
    {P : ProjCoeffSpace d} (hP : P ∈ VSigma d S) :
    let φ := locusToRatMap ⟨P, VSigma_subset_ratMapLocus d S hP⟩
    ratMapDeg φ = d ∧ IsGloballyMinimal φ ∧ ∀ p ∈ S, HasGoodReductionAt p φ := by
  intro φ
  have hdeg : ratMapDeg φ = d := ratMapDeg_locusToRatMap hd ⟨P, VSigma_subset_ratMapLocus d S hP⟩
  have hres : ratMapResultant φ = projResultant P :=
    ratMapResultant_locusToRatMap hd ⟨P, VSigma_subset_ratMapLocus d S hP⟩
  have hgood : ∀ p ∈ S, HasGoodReductionAt p φ := fun p hp ↦ by
    rw [hasGoodReductionAt_iff, hres]
    simpa using (Set.mem_iInter₂.mp hP.1 p hp).2
  refine ⟨hdeg, isGloballyMinimal_of_ordRes_le_sub_one (by omega) fun p hp ↦ ?_, hgood⟩
  by_cases hp_mem : p ∈ S
  · have h0 := (hasGoodReductionAt_iff_ordRes_eq_zero hp (by omega)).mp (hgood p hp_mem)
    omega
  · have hndvd : ¬ ((p : ℤ) ^ d ∣ ratMapResultant φ) := by
      rw [hres]
      exact ((Set.mem_iInter₂.mp hP.2) p ⟨hp, hp_mem⟩).2
    have hlt := ordRes_lt_of_not_pow_dvd hp (by omega) hndvd
    omega

/-- When `d ≥ 1` is odd, every point `P ∈ WSigma d S` corresponds under `locusToRatMap` to a
globally minimal rational map of degree `d` having good reduction at every `p ∈ S`. -/
theorem isGloballyMinimal_of_mem_WSigma {d : ℕ} (hd : 1 ≤ d) (hodd : Odd d) {S : Finset ℕ}
    {P : ProjCoeffSpace d} (hP : P ∈ WSigma d S) :
    let φ := locusToRatMap ⟨P, WSigma_subset_ratMapLocus d S hP⟩
    ratMapDeg φ = d ∧ IsGloballyMinimal φ ∧ ∀ p ∈ S, HasGoodReductionAt p φ := by
  intro φ
  have hdeg : ratMapDeg φ = d := ratMapDeg_locusToRatMap hd ⟨P, WSigma_subset_ratMapLocus d S hP⟩
  have hres : ratMapResultant φ = projResultant P :=
    ratMapResultant_locusToRatMap hd ⟨P, WSigma_subset_ratMapLocus d S hP⟩
  have hgood : ∀ p ∈ S, HasGoodReductionAt p φ := fun p hp ↦ by
    rw [hasGoodReductionAt_iff, hres]
    simpa using (Set.mem_iInter₂.mp hP.1 p hp).2
  refine ⟨hdeg, isGloballyMinimal_of_odd_of_ordRes_le (by omega) (hdeg ▸ hodd) fun p hp ↦ ?_,
      hgood⟩
  by_cases hp_mem : p ∈ S
  · have h0 := (hasGoodReductionAt_iff_ordRes_eq_zero hp (by omega)).mp (hgood p hp_mem)
    omega
  · have hndvd : ¬ ((p : ℤ) ^ (2 * d) ∣ ratMapResultant φ) := by
      rw [hres]
      exact ((Set.mem_iInter₂.mp hP.2) p ⟨hp, hp_mem⟩).2
    have hlt := ordRes_lt_of_not_pow_dvd hp (by omega) hndvd
    omega

end Papers.arxiv_2408_15648
