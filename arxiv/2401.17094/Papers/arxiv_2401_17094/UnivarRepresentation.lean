module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunwen Chi, Kangquan Li, Longjiang Qu,
   "Constructing rotatable permutations of $\mathbb{F}_{2^m}^3$ with $3$-homogeneous functions",
   arXiv:2401.17094, https://arxiv.org/abs/2401.17094. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_17094/README.md.
-/

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.PowerBasis
public import Papers.arxiv_2401_17094.Defs

import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Univariate Polynomial Representation of Rotatable Cubic Maps over $\mathbb{F}_{q^3}$

This module formalizes the power-basis coordinate extraction, associated univariate polynomials,
and $9$-term matrix factorization from Section 3 of Chi, Li, and Qu (`arXiv:2401.17094v1`) under
standard Lean axioms:

1. **Cubic extension power bases and coordinate extraction**: over any degree-$3$ extension $L / K$
   of finite fields with $q = |K|$ and any $K$-power basis $\{1, \omega, \omega^2\}$ of $L$, the
   conjugates $\omega, \omega^q, \omega^{q^2}$ are distinct and Vandermonde inversion gives explicit
   coordinate polynomials `coordPolyX`, `coordPolyY`, `coordPolyZ : L[X]`, `powerBasisThree`, and
   `powerBasisThreeEquiv : (K × K × K) ≃ₗ[K] L`.
2. **Associated univariate polynomials**: `mvAssociatedUnivarPoly`, `associatedUnivarPoly`, and the
   reduced polynomial `associatedReducedPoly` preserve bijectivity
   (`isPermutation_associatedUnivarPoly_iff`, `isPermutation_associatedReducedPoly_iff`).
3. **Nine-term expansion and matrix factorization**: in characteristic $2$, `associatedUnivarPoly`
   expands over the nine exponents $q^i + 2 q^j$, which are pairwise distinct and $< |L| - 1$ for
   $q \ge 4$. Factoring the coefficient matrix through $W^\top C W^{(2)}$ shows that whenever
   `coeffPairMatrix ω a` is invertible, every row and column of `scaledUnivarCoeff` has at least
   one nonzero entry (`scaledUnivarCoeff_row_col_ne_zero`).

## Main declarations

- `card_extension_eq_cube`, `linearIndependent_one_sq_iff_notMem_range`,
  `linearIndependent_one_sq_iff_pow_natCard_ne`, `exists_powerBasisThree_gen`,
  `powerBasisThree`, `powerBasisThreeEquiv`, `omega_conjugates_distinct`, `vandermondeDet_ne_zero`.
- `coordGamma`, `coordBeta`, `coordAlpha`, `coordPolyX`, `coordPolyY`, `coordPolyZ`,
  `coordPoly_eval_basis`, `coordPoly_eval_symm_equiv`.
- `mvAssociatedUnivarPoly`, `rotCubicTemplatePoly`, `associatedUnivarPoly`,
  `associatedReducedPoly`, `isPermutation_associatedUnivarPoly_iff`,
  `isPermutation_associatedReducedPoly_iff`.
- `univarExp`, `vVec`, `rotVec`, `cubicBilinear`, `scaledUnivarCoeff`, `univarCoeff`,
  `associatedUnivarPoly_eq_sum`, `associatedReducedPoly_eq_associatedUnivarPoly`,
  `card_support_associatedUnivarPoly`, `mem_support_associatedReducedPoly_imp`,
  `coeffPairMatrix`, `scaledUnivarCoeff_row_col_ne_zero`.

## Source correspondence

- `main.tex`, Section 3, lines 967–970.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_17094

open Polynomial

/-! ### 1. Power Bases `{1, ω, ω^2}` in Degree-3 Finite Field Extensions & Coordinate Polynomials -/

section PowerBasisAndCoords

/-- In a degree-$3$ extension $L / K$ of finite fields, $|L| = |K|^3$. -/
theorem card_extension_eq_cube {K L : Type*} [Field K] [Field L] [Finite L]
    [Algebra K L] (hfin : Module.finrank K L = 3) : Nat.card L = Nat.card K ^ 3 := by
  rw [Module.natCard_eq_pow_finrank (K := K) (V := L), hfin]

/-- In a degree-$3$ field extension $L / K$, $\{1, \omega, \omega^2\}$ is $K$-linearly independent
iff $\omega \notin \mathrm{range}(\mathrm{algebraMap}\, K\, L)$. -/
theorem linearIndependent_one_sq_iff_notMem_range {K L : Type*} [Field K] [Field L] [Algebra K L]
    (hfin : Module.finrank K L = 3) (ω : L) :
    LinearIndependent K ![1, ω, ω ^ 2] ↔ ω ∉ Set.range (algebraMap K L) := by
  constructor
  · intro hli ⟨c, hc⟩
    have hsum : ∑ i : Fin 3, (![-c, (1 : K), 0] : Fin 3 → K) i •
        (![1, ω, ω ^ 2] : Fin 3 → L) i = 0 := by simp [Fin.sum_univ_three, Algebra.smul_def, ← hc]
    exact one_ne_zero (linearIndependent_iff'.mp hli Finset.univ _ hsum 1 (Finset.mem_univ 1))
  · intro hnot
    have _ : Module.Finite K L := Module.finite_of_finrank_eq_succ hfin
    let E : IntermediateField K L := IntermediateField.adjoin K {ω}
    have hfinE_ne1 : Module.finrank K E ≠ 1 := fun h1 ↦ hnot <| IntermediateField.mem_bot.mp <|
      (IntermediateField.finrank_eq_one_iff.mp h1) ▸ IntermediateField.mem_adjoin_simple_self K ω
    have hfinE_eq3 : Module.finrank K E = 3 := ((Nat.dvd_prime Nat.prime_three).mp
      (by simpa [← hfin] using Module.finrank_dvd_finrank_right K E L)).resolve_left hfinE_ne1
    let pb := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := K) ω)
    have hdim : pb.dim = 3 := by rw [← pb.finrank]; simpa [E] using hfinE_eq3
    have hliE : LinearIndependent K (fun i : Fin 3 ↦ (pb.gen ^ i.1 : E)) := by
      convert (pb.basis.reindex (Fin.castOrderIso hdim).toEquiv).linearIndependent; simp
    have hliL := (LinearMap.linearIndependent_iff E.val.toLinearMap
      (LinearMap.ker_eq_bot.mpr E.val.injective)).mpr hliE
    convert hliL using 1; ext i; fin_cases i <;> simp [pb]

/-- In a degree-$3$ extension $L / K$ of finite fields, `{1, ω, ω ^ 2}` is $K$-linearly
independent iff $\omega ^ {|K|} \neq \omega$. -/
theorem linearIndependent_one_sq_iff_pow_natCard_ne {K L : Type*} [Field K] [Finite K] [Field L]
    [Algebra K L] (hfin : Module.finrank K L = 3) (ω : L) :
    LinearIndependent K ![1, ω, ω ^ 2] ↔ ω ^ Nat.card K ≠ ω := by
  rw [linearIndependent_one_sq_iff_notMem_range hfin,
    ← TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap]

/-- Every degree-$3$ extension $L / K$ of finite fields admits $\omega \in L$ with
`LinearIndependent K ![1, ω, ω ^ 2]`. -/
theorem exists_powerBasisThree_gen {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] (hfin : Module.finrank K L = 3) :
    ∃ ω : L, LinearIndependent K ![1, ω, ω ^ 2] := by
  have hlt : Nat.card K < Nat.card L := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := L), hfin]
    have hq : 1 < Nat.card K := Finite.one_lt_card
    calc Nat.card K = Nat.card K ^ 1 := (pow_one _).symm
      _ < Nat.card K ^ 3 := Nat.pow_lt_pow_right hq (by decide)
  have hnex : ∃ ω : L, ω ∉ Set.range (algebraMap K L) := by
    by_contra hall; push Not at hall
    exact hlt.ne (Nat.card_congr (Equiv.ofBijective _ ⟨(algebraMap K L).injective, hall⟩))
  obtain ⟨ω, hω⟩ := hnex; exact ⟨ω, (linearIndependent_one_sq_iff_notMem_range hfin ω).mpr hω⟩

/-- The bundled `PowerBasis K L` of dimension $3$ generated by $\omega$. -/
noncomputable def powerBasisThree {K L : Type*} [Field K] [Field L] [Algebra K L]
    (hfin : Module.finrank K L = 3) (ω : L) (hli : LinearIndependent K ![1, ω, ω ^ 2]) :
    PowerBasis K L where
  gen := ω; dim := 3
  basis := let _ : Module.Finite K L := Module.finite_of_finrank_eq_succ hfin
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hfin])
  basis_eq_pow i := by fin_cases i <;> simp

/-- Definitional unfolding of `(powerBasisThree hfin ω hli).gen`. -/
theorem powerBasisThree_gen {K L : Type*} [Field K] [Field L] [Algebra K L]
    (hfin : Module.finrank K L = 3) (ω : L) (hli : LinearIndependent K ![1, ω, ω ^ 2]) :
    (powerBasisThree hfin ω hli).gen = ω := rfl

/-- Definitional unfolding of `(powerBasisThree hfin ω hli).dim`. -/
@[simp, grind =]
theorem powerBasisThree_dim {K L : Type*} [Field K] [Field L] [Algebra K L]
    (hfin : Module.finrank K L = 3) (ω : L) (hli : LinearIndependent K ![1, ω, ω ^ 2]) :
    (powerBasisThree hfin ω hli).dim = 3 := rfl

/-- Applying the basis of `powerBasisThree` at index $i$ returns $\omega^i$. -/
theorem powerBasisThree_basis_apply {K L : Type*} [Field K] [Field L] [Algebra K L]
    (hfin : Module.finrank K L = 3) (ω : L) (hli : LinearIndependent K ![1, ω, ω ^ 2])
    (i : Fin 3) : (powerBasisThree hfin ω hli).basis i = ω ^ i.1 :=
  (powerBasisThree hfin ω hli).basis_eq_pow i

/-- The $K$-linear isomorphism $K^3 \simeq_K L$ sending
$(x, y, z) \mapsto x + y \omega + z \omega^2$. -/
noncomputable def powerBasisThreeEquiv {K L : Type*} [Field K] [Field L] [Algebra K L]
    (hfin : Module.finrank K L = 3) (ω : L) (hli : LinearIndependent K ![1, ω, ω ^ 2]) :
    (K × K × K) ≃ₗ[K] L where
  toFun p := algebraMap K L p.1 + algebraMap K L p.2.1 * ω + algebraMap K L p.2.2 * ω ^ 2
  invFun t :=
    let _ : Module.Finite K L := Module.finite_of_finrank_eq_succ hfin
    let c := (basisOfLinearIndependentOfCardEqFinrank hli (by simp [hfin])).equivFun t
    (c 0, c 1, c 2)
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
  map_smul' r p := by
    rcases p with ⟨x, y, z⟩
    change algebraMap K L (r * x) + algebraMap K L (r * y) * ω + algebraMap K L (r * z) * ω ^ 2 =
      r • (algebraMap K L x + algebraMap K L y * ω + algebraMap K L z * ω ^ 2)
    simp only [map_mul, Algebra.smul_def]; ring
  left_inv p := by
    let _ : Module.Finite K L := Module.finite_of_finrank_eq_succ hfin
    let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hfin])
    have hc : b.equivFun (algebraMap K L p.1 + algebraMap K L p.2.1 * ω +
        algebraMap K L p.2.2 * ω ^ 2) = ![p.1, p.2.1, p.2.2] := by
      have hsum : algebraMap K L p.1 + algebraMap K L p.2.1 * ω + algebraMap K L p.2.2 * ω ^ 2 =
          b.equivFun.symm ![p.1, p.2.1, p.2.2] := by
        rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_three]; simp [b, Algebra.smul_def]
      rw [hsum, b.equivFun.apply_symm_apply]
    rcases p with ⟨x, y, z⟩
    exact Prod.ext (congrFun hc 0) (Prod.ext (congrFun hc 1) (congrFun hc 2))
  right_inv t := by
    let _ : Module.Finite K L := Module.finite_of_finrank_eq_succ hfin
    let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hfin])
    have ht := b.sum_equivFun t; rw [Fin.sum_univ_three] at ht; simpa [b, Algebra.smul_def] using ht

/-- Definitional unfolding of `powerBasisThreeEquiv`. -/
theorem powerBasisThreeEquiv_def {K L : Type*} [Field K] [Field L] [Algebra K L]
    (hfin : Module.finrank K L = 3) (ω : L) (hli : LinearIndependent K ![1, ω, ω ^ 2])
    (p : K × K × K) : powerBasisThreeEquiv hfin ω hli p =
    algebraMap K L p.1 + algebraMap K L p.2.1 * ω + algebraMap K L p.2.2 * ω ^ 2 := rfl

/-- Applying `powerBasisThreeEquiv` to $(x, y, z)$. -/
@[simp, grind =]
theorem powerBasisThreeEquiv_apply {K L : Type*} [Field K] [Field L] [Algebra K L]
    (hfin : Module.finrank K L = 3) (ω : L) (hli : LinearIndependent K ![1, ω, ω ^ 2])
    (x y z : K) : powerBasisThreeEquiv hfin ω hli (x, y, z) =
    algebraMap K L x + algebraMap K L y * ω + algebraMap K L z * ω ^ 2 := rfl

/-- The conjugates $\omega$, $\omega^q$, and $\omega^{q^2}$ are pairwise distinct. -/
theorem omega_conjugates_distinct {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] (hfin : Module.finrank K L = 3) {ω : L}
    (hli : LinearIndependent K ![1, ω, ω ^ 2]) :
    ω ^ Nat.card K ≠ ω ∧ ω ^ (Nat.card K ^ 2) ≠ ω ∧ ω ^ (Nat.card K ^ 2) ≠ ω ^ Nat.card K := by
  have h1 := (linearIndependent_one_sq_iff_pow_natCard_ne hfin ω).mp hli
  have hcardL := card_extension_eq_cube hfin
  have hpow3 (x : L) : x ^ (Nat.card K ^ 3) = x := by
    let _ : Fintype L := Fintype.ofFinite L
    rw [← hcardL, Nat.card_eq_fintype_card, FiniteField.pow_card]
  have h2 : ω ^ (Nat.card K ^ 2) ≠ ω := fun heq ↦ h1 <| by
    have hq := congrArg (· ^ Nat.card K) heq; rw [← pow_mul, ← pow_succ, hpow3] at hq; exact hq.symm
  have h3 : ω ^ (Nat.card K ^ 2) ≠ ω ^ Nat.card K := fun heq ↦ h2 <| by
    have hq := congrArg (· ^ Nat.card K) heq
    rw [← pow_mul, ← pow_succ, hpow3, ← pow_mul, ← pow_two] at hq; exact hq.symm
  exact ⟨h1, h2, h3⟩

/-- The Vandermonde determinant
$(\omega^q - \omega)(\omega^{q^2} - \omega)(\omega^{q^2} - \omega^q)$ is nonzero. -/
theorem vandermondeDet_ne_zero {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] (hfin : Module.finrank K L = 3) {ω : L}
    (hli : LinearIndependent K ![1, ω, ω ^ 2]) :
    (ω ^ Nat.card K - ω) * (ω ^ (Nat.card K ^ 2) - ω) *
        (ω ^ (Nat.card K ^ 2) - ω ^ Nat.card K) ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := omega_conjugates_distinct hfin hli
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2)) (sub_ne_zero.mpr h3)

/-- The $z$-coordinate Lagrange-interpolation denominators $\gamma_0, \gamma_1, \gamma_2 \in L$. -/
noncomputable def coordGamma {L : Type*} [Field L] (q : ℕ) (ω : L) : Fin 3 → L :=
  ![((ω - ω ^ q) * (ω - ω ^ (q ^ 2)))⁻¹, ((ω ^ q - ω ^ (q ^ 2)) * (ω ^ q - ω))⁻¹,
    ((ω ^ (q ^ 2) - ω) * (ω ^ (q ^ 2) - ω ^ q))⁻¹]

/-- Definitional unfolding of `coordGamma`. -/
theorem coordGamma_def {L : Type*} [Field L] (q : ℕ) (ω : L) : coordGamma q ω =
    ![((ω - ω ^ q) * (ω - ω ^ (q ^ 2)))⁻¹, ((ω ^ q - ω ^ (q ^ 2)) * (ω ^ q - ω))⁻¹,
      ((ω ^ (q ^ 2) - ω) * (ω ^ (q ^ 2) - ω ^ q))⁻¹] := rfl

/-- Applying `coordGamma` to index `i`. -/
@[simp, grind =]
theorem coordGamma_apply {L : Type*} [Field L] (q : ℕ) (ω : L) (i : Fin 3) :
    coordGamma q ω i = match i with
      | 0 => ((ω - ω ^ q) * (ω - ω ^ (q ^ 2)))⁻¹
      | 1 => ((ω ^ q - ω ^ (q ^ 2)) * (ω ^ q - ω))⁻¹
      | 2 => ((ω ^ (q ^ 2) - ω) * (ω ^ (q ^ 2) - ω ^ q))⁻¹ := by fin_cases i <;> rfl

/-- The $y$-coordinate coefficients $\beta_0, \beta_1, \beta_2 \in L$. -/
noncomputable def coordBeta {L : Type*} [Field L] (q : ℕ) (ω : L) : Fin 3 → L :=
  ![-(ω ^ q + ω ^ (q ^ 2)) * coordGamma q ω 0, -(ω ^ (q ^ 2) + ω) * coordGamma q ω 1,
    -(ω + ω ^ q) * coordGamma q ω 2]

/-- Definitional unfolding of `coordBeta`. -/
theorem coordBeta_def {L : Type*} [Field L] (q : ℕ) (ω : L) : coordBeta q ω =
    ![-(ω ^ q + ω ^ (q ^ 2)) * coordGamma q ω 0, -(ω ^ (q ^ 2) + ω) * coordGamma q ω 1,
      -(ω + ω ^ q) * coordGamma q ω 2] := rfl

/-- Applying `coordBeta` to index `i`. -/
@[simp, grind =]
theorem coordBeta_apply {L : Type*} [Field L] (q : ℕ) (ω : L) (i : Fin 3) :
    coordBeta q ω i = match i with
      | 0 => -(ω ^ q + ω ^ (q ^ 2)) * coordGamma q ω 0
      | 1 => -(ω ^ (q ^ 2) + ω) * coordGamma q ω 1
      | 2 => -(ω + ω ^ q) * coordGamma q ω 2 := by fin_cases i <;> rfl

/-- The $x$-coordinate coefficients $\alpha_0, \alpha_1, \alpha_2 \in L$. -/
noncomputable def coordAlpha {L : Type*} [Field L] (q : ℕ) (ω : L) : Fin 3 → L :=
  ![ω ^ q * ω ^ (q ^ 2) * coordGamma q ω 0, ω ^ (q ^ 2) * ω * coordGamma q ω 1,
    ω * ω ^ q * coordGamma q ω 2]

/-- Definitional unfolding of `coordAlpha`. -/
theorem coordAlpha_def {L : Type*} [Field L] (q : ℕ) (ω : L) : coordAlpha q ω =
    ![ω ^ q * ω ^ (q ^ 2) * coordGamma q ω 0, ω ^ (q ^ 2) * ω * coordGamma q ω 1,
      ω * ω ^ q * coordGamma q ω 2] := rfl

/-- Applying `coordAlpha` to index `i`. -/
@[simp, grind =]
theorem coordAlpha_apply {L : Type*} [Field L] (q : ℕ) (ω : L) (i : Fin 3) :
    coordAlpha q ω i = match i with
      | 0 => ω ^ q * ω ^ (q ^ 2) * coordGamma q ω 0
      | 1 => ω ^ (q ^ 2) * ω * coordGamma q ω 1
      | 2 => ω * ω ^ q * coordGamma q ω 2 := by fin_cases i <;> rfl

private lemma coordGamma_ne_zero {L : Type*} [Field L] (q : ℕ) {ω : L}
    (h1 : ω ^ q ≠ ω) (h2 : ω ^ (q ^ 2) ≠ ω) (h3 : ω ^ (q ^ 2) ≠ ω ^ q) (i : Fin 3) :
    coordGamma q ω i ≠ 0 := by
  fin_cases i <;> simp only [coordGamma_apply, ne_eq, inv_eq_zero, mul_eq_zero, not_or]
  · exact ⟨sub_ne_zero.mpr h1.symm, sub_ne_zero.mpr h2.symm⟩
  · exact ⟨sub_ne_zero.mpr h3.symm, sub_ne_zero.mpr h1⟩
  · exact ⟨sub_ne_zero.mpr h2, sub_ne_zero.mpr h3⟩

private lemma coord_vandermonde_ids {L : Type*} [Field L] (q : ℕ) {ω : L}
    (h1 : ω ^ q ≠ ω) (h2 : ω ^ (q ^ 2) ≠ ω) (h3 : ω ^ (q ^ 2) ≠ ω ^ q) :
    let α := coordAlpha q ω; let β := coordBeta q ω; let γ := coordGamma q ω
    (α 0 + α 1 + α 2 = 1 ∧ α 0 * ω + α 1 * ω ^ q + α 2 * ω ^ (q ^ 2) = 0 ∧
      α 0 * ω ^ 2 + α 1 * (ω ^ q) ^ 2 + α 2 * (ω ^ (q ^ 2)) ^ 2 = 0) ∧
    (β 0 + β 1 + β 2 = 0 ∧ β 0 * ω + β 1 * ω ^ q + β 2 * ω ^ (q ^ 2) = 1 ∧
      β 0 * ω ^ 2 + β 1 * (ω ^ q) ^ 2 + β 2 * (ω ^ (q ^ 2)) ^ 2 = 0) ∧
    (γ 0 + γ 1 + γ 2 = 0 ∧ γ 0 * ω + γ 1 * ω ^ q + γ 2 * ω ^ (q ^ 2) = 0 ∧
      γ 0 * ω ^ 2 + γ 1 * (ω ^ q) ^ 2 + γ 2 * (ω ^ (q ^ 2)) ^ 2 = 1) := by
  have h1s : ω - ω ^ q ≠ 0 := sub_ne_zero.mpr h1.symm
  have h2s : ω - ω ^ (q ^ 2) ≠ 0 := sub_ne_zero.mpr h2.symm
  have h3s : ω ^ q - ω ^ (q ^ 2) ≠ 0 := sub_ne_zero.mpr h3.symm
  have h1' : ω ^ q - ω ≠ 0 := sub_ne_zero.mpr h1
  have h2' : ω ^ (q ^ 2) - ω ≠ 0 := sub_ne_zero.mpr h2
  have h3' : ω ^ (q ^ 2) - ω ^ q ≠ 0 := sub_ne_zero.mpr h3
  simp only [coordAlpha_apply, coordBeta_apply, coordGamma_apply]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
  · field_simp [h1s, h2s, h3s, h1', h2', h3']; ring

/-- The linearized coordinate polynomial $x(T) = \alpha_0 T + \alpha_1 T^q + \alpha_2 T^{q^2}$. -/
noncomputable def coordPolyX {L : Type*} [Field L] (q : ℕ) (ω : L) : L[X] :=
  C (coordAlpha q ω 0) * X + C (coordAlpha q ω 1) * X ^ q + C (coordAlpha q ω 2) * X ^ (q ^ 2)

/-- Definitional unfolding of `coordPolyX`. -/
theorem coordPolyX_def {L : Type*} [Field L] (q : ℕ) (ω : L) : coordPolyX q ω =
    C (coordAlpha q ω 0) * X + C (coordAlpha q ω 1) * X ^ q +
      C (coordAlpha q ω 2) * X ^ (q ^ 2) := rfl

/-- Evaluating `coordPolyX q ω` at $t \in L$. -/
@[simp, grind =]
theorem coordPolyX_eval {L : Type*} [Field L] (q : ℕ) (ω t : L) : (coordPolyX q ω).eval t =
    coordAlpha q ω 0 * t + coordAlpha q ω 1 * t ^ q + coordAlpha q ω 2 * t ^ (q ^ 2) := by
  simp [coordPolyX]

/-- The linearized coordinate polynomial $y(T) = \beta_0 T + \beta_1 T^q + \beta_2 T^{q^2}$. -/
noncomputable def coordPolyY {L : Type*} [Field L] (q : ℕ) (ω : L) : L[X] :=
  C (coordBeta q ω 0) * X + C (coordBeta q ω 1) * X ^ q + C (coordBeta q ω 2) * X ^ (q ^ 2)

/-- Definitional unfolding of `coordPolyY`. -/
theorem coordPolyY_def {L : Type*} [Field L] (q : ℕ) (ω : L) : coordPolyY q ω =
    C (coordBeta q ω 0) * X + C (coordBeta q ω 1) * X ^ q +
      C (coordBeta q ω 2) * X ^ (q ^ 2) := rfl

/-- Evaluating `coordPolyY q ω` at $t \in L$. -/
@[simp, grind =]
theorem coordPolyY_eval {L : Type*} [Field L] (q : ℕ) (ω t : L) : (coordPolyY q ω).eval t =
    coordBeta q ω 0 * t + coordBeta q ω 1 * t ^ q + coordBeta q ω 2 * t ^ (q ^ 2) := by
  simp [coordPolyY]

/-- The linearized coordinate polynomial $z(T) = \gamma_0 T + \gamma_1 T^q + \gamma_2 T^{q^2}$. -/
noncomputable def coordPolyZ {L : Type*} [Field L] (q : ℕ) (ω : L) : L[X] :=
  C (coordGamma q ω 0) * X + C (coordGamma q ω 1) * X ^ q + C (coordGamma q ω 2) * X ^ (q ^ 2)

/-- Definitional unfolding of `coordPolyZ`. -/
theorem coordPolyZ_def {L : Type*} [Field L] (q : ℕ) (ω : L) : coordPolyZ q ω =
    C (coordGamma q ω 0) * X + C (coordGamma q ω 1) * X ^ q +
      C (coordGamma q ω 2) * X ^ (q ^ 2) := rfl

/-- Evaluating `coordPolyZ q ω` at $t \in L$. -/
@[simp, grind =]
theorem coordPolyZ_eval {L : Type*} [Field L] (q : ℕ) (ω t : L) : (coordPolyZ q ω).eval t =
    coordGamma q ω 0 * t + coordGamma q ω 1 * t ^ q + coordGamma q ω 2 * t ^ (q ^ 2) := by
  simp [coordPolyZ]

private lemma frobenius_basis_combination {K L : Type*} [Field K] [Finite K] [Field L]
    [Algebra K L] (x y z : K) (ω : L) :
    let q := Nat.card K; let t := algebraMap K L x + algebraMap K L y * ω + algebraMap K L z * ω ^ 2
    t ^ q = algebraMap K L x + algebraMap K L y * ω ^ q + algebraMap K L z * (ω ^ q) ^ 2 ∧
      t ^ (q ^ 2) = algebraMap K L x + algebraMap K L y * ω ^ (q ^ 2) +
        algebraMap K L z * (ω ^ (q ^ 2)) ^ 2 := by
  let _ : Fintype K := Fintype.ofFinite K; let σ := FiniteField.frobeniusAlgHom K L
  have hσ (u : L) : σ u = u ^ Nat.card K := by
    rw [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card]
  have hpow (t : L) : t ^ Nat.card K = σ t := (hσ t).symm
  have hpow2 (t : L) : t ^ (Nat.card K ^ 2) = σ (σ t) := by rw [pow_two, pow_mul, hσ, hσ]
  have hpsq (k : ℕ) (u : L) : (u ^ 2) ^ k = (u ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
  constructor
  · rw [hpow, map_add, map_add, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes,
      AlgHom.commutes, hσ, hσ, hpsq]
  · rw [hpow2, map_add, map_add, map_mul, map_mul, map_add, map_add, map_mul, map_mul,
      AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes,
      AlgHom.commutes, ← hpow2, ← hpow2, hpsq]

/-- Evaluating `coordPolyX`, `coordPolyY`, `coordPolyZ` at $x + y \omega + z \omega^2$ recovers
$x, y, z$ in $L$. -/
theorem coordPoly_eval_basis {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] (hfin : Module.finrank K L = 3) {ω : L}
    (hli : LinearIndependent K ![1, ω, ω ^ 2]) (x y z : K) :
    let q := Nat.card K; let t := algebraMap K L x + algebraMap K L y * ω + algebraMap K L z * ω ^ 2
    (coordPolyX q ω).eval t = algebraMap K L x ∧ (coordPolyY q ω).eval t = algebraMap K L y ∧
      (coordPolyZ q ω).eval t = algebraMap K L z := by
  obtain ⟨h1, h2, h3⟩ := omega_conjugates_distinct hfin hli
  obtain ⟨⟨hx1, hx2, hx3⟩, ⟨hy1, hy2, hy3⟩, ⟨hz1, hz2, hz3⟩⟩ :=
    coord_vandermonde_ids (Nat.card K) h1 h2 h3
  obtain ⟨ht1, ht2⟩ := frobenius_basis_combination x y z ω
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [coordPolyX_eval, coordPolyY_eval, coordPolyZ_eval]; rw [ht1, ht2]
    first
    | linear_combination algebraMap K L x * hx1 + algebraMap K L y * hx2 + algebraMap K L z * hx3
    | linear_combination algebraMap K L x * hy1 + algebraMap K L y * hy2 + algebraMap K L z * hy3
    | linear_combination algebraMap K L x * hz1 + algebraMap K L y * hz2 + algebraMap K L z * hz3

/-- On every $t \in L$, `coordPolyX`, `coordPolyY`, `coordPolyZ` recover the $K$-coordinates of
`(powerBasisThreeEquiv hfin ω hli).symm t` and reconstruct `t`. -/
theorem coordPoly_eval_symm_equiv {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] (hfin : Module.finrank K L = 3) {ω : L}
    (hli : LinearIndependent K ![1, ω, ω ^ 2]) (t : L) :
    let p := (powerBasisThreeEquiv hfin ω hli).symm t
    (coordPolyX (Nat.card K) ω).eval t = algebraMap K L p.1 ∧
      (coordPolyY (Nat.card K) ω).eval t = algebraMap K L p.2.1 ∧
      (coordPolyZ (Nat.card K) ω).eval t = algebraMap K L p.2.2 ∧
      (coordPolyX (Nat.card K) ω).eval t + (coordPolyY (Nat.card K) ω).eval t * ω +
        (coordPolyZ (Nat.card K) ω).eval t * ω ^ 2 = t := by
  set p := (powerBasisThreeEquiv hfin ω hli).symm t
  have ht : t = algebraMap K L p.1 + algebraMap K L p.2.1 * ω + algebraMap K L p.2.2 * ω ^ 2 := by
    have h := (powerBasisThreeEquiv hfin ω hli).apply_symm_apply t
    rw [show (powerBasisThreeEquiv hfin ω hli) p =
        powerBasisThreeEquiv hfin ω hli (p.1, p.2.1, p.2.2) from rfl,
      powerBasisThreeEquiv_apply] at h; exact h.symm
  obtain ⟨hx, hy, hz⟩ := coordPoly_eval_basis hfin hli p.1 p.2.1 p.2.2
  rw [← ht] at hx hy hz; exact ⟨hx, hy, hz, by rw [hx, hy, hz, ← ht]⟩

end PowerBasisAndCoords

/-! ### 2. Associated Univariate Polynomials of Rotatable Maps -/

section AssociatedPolynomial

/-- Associated univariate polynomial over $L$ for any triple $P_0, P_1, P_2 \in K[X_0, X_1, X_2]$.
-/
noncomputable def mvAssociatedUnivarPoly {K L : Type*} [Field K] [Field L] [Algebra K L]
    (q : ℕ) (ω : L) (P₀ P₁ P₂ : MvPolynomial (Fin 3) K) : L[X] :=
  let coords := ![coordPolyX q ω, coordPolyY q ω, coordPolyZ q ω]
  let φ : K →+* L[X] := Polynomial.C.comp (algebraMap K L)
  MvPolynomial.eval₂ φ coords P₀ + C ω * MvPolynomial.eval₂ φ coords P₁ +
    C (ω ^ 2) * MvPolynomial.eval₂ φ coords P₂

/-- Definitional unfolding of `mvAssociatedUnivarPoly`. -/
theorem mvAssociatedUnivarPoly_def {K L : Type*} [Field K] [Field L] [Algebra K L]
    (q : ℕ) (ω : L) (P₀ P₁ P₂ : MvPolynomial (Fin 3) K) : mvAssociatedUnivarPoly q ω P₀ P₁ P₂ =
    MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap K L))
        ![coordPolyX q ω, coordPolyY q ω, coordPolyZ q ω] P₀ +
      C ω * MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap K L))
        ![coordPolyX q ω, coordPolyY q ω, coordPolyZ q ω] P₁ +
      C (ω ^ 2) * MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap K L))
        ![coordPolyX q ω, coordPolyY q ω, coordPolyZ q ω] P₂ := rfl

/-- Evaluating `mvAssociatedUnivarPoly` at $x + y \omega + z \omega^2$. -/
theorem mvAssociatedUnivarPoly_eval_basis {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] (hfin : Module.finrank K L = 3) {ω : L}
    (hli : LinearIndependent K ![1, ω, ω ^ 2]) (P₀ P₁ P₂ : MvPolynomial (Fin 3) K) (x y z : K) :
    (mvAssociatedUnivarPoly (Nat.card K) ω P₀ P₁ P₂).eval
        (powerBasisThreeEquiv hfin ω hli (x, y, z)) =
      powerBasisThreeEquiv hfin ω hli (MvPolynomial.eval ![x, y, z] P₀,
        MvPolynomial.eval ![x, y, z] P₁, MvPolynomial.eval ![x, y, z] P₂) := by
  have hcomp (P : MvPolynomial (Fin 3) K) (t : L) :
      (MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap K L))
        ![coordPolyX (Nat.card K) ω, coordPolyY (Nat.card K) ω, coordPolyZ (Nat.card K) ω]
        P).eval t = MvPolynomial.eval₂ (algebraMap K L)
          ![(coordPolyX (Nat.card K) ω).eval t, (coordPolyY (Nat.card K) ω).eval t,
            (coordPolyZ (Nat.card K) ω).eval t] P := by
    rw [← Polynomial.coe_evalRingHom, MvPolynomial.eval₂_comp_left]
    simp only [Polynomial.coe_evalRingHom]; congr 1; · ext c; simp
    · ext i; fin_cases i <;> simp
  set t := powerBasisThreeEquiv hfin ω hli (x, y, z)
  have ht : t = algebraMap K L x + algebraMap K L y * ω + algebraMap K L z * ω ^ 2 :=
    powerBasisThreeEquiv_apply hfin ω hli x y z
  obtain ⟨hx, hy, hz⟩ := coordPoly_eval_basis hfin hli x y z; rw [← ht] at hx hy hz
  have heval (P : MvPolynomial (Fin 3) K) :
      (MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap K L))
        ![coordPolyX (Nat.card K) ω, coordPolyY (Nat.card K) ω, coordPolyZ (Nat.card K) ω]
        P).eval t = algebraMap K L (MvPolynomial.eval ![x, y, z] P) := by
    rw [hcomp, hx, hy, hz]
    have hvec : ![algebraMap K L x, algebraMap K L y, algebraMap K L z] =
        algebraMap K L ∘ ![x, y, z] := by ext i; fin_cases i <;> rfl
    rw [hvec]; exact (MvPolynomial.hom_eval₂ P (RingHom.id K) (algebraMap K L) ![x, y, z]).symm
  simp only [mvAssociatedUnivarPoly, eval_add, eval_mul, eval_C, heval, powerBasisThreeEquiv_apply]
  ring

/-- A trivariate polynomial map $(P_0, P_1, P_2)$ is a bijection on $K^3$ iff
`mvAssociatedUnivarPoly` is a permutation polynomial of $L$. -/
theorem isPermutation_mvAssociatedUnivarPoly_iff {K L : Type*} [Field K] [Finite K] [Field L]
    [Finite L] [Algebra K L] (hfin : Module.finrank K L = 3) {ω : L}
    (hli : LinearIndependent K ![1, ω, ω ^ 2]) (P₀ P₁ P₂ : MvPolynomial (Fin 3) K) :
    Function.Bijective (fun p : K × K × K ↦
      (MvPolynomial.eval ![p.1, p.2.1, p.2.2] P₀, MvPolynomial.eval ![p.1, p.2.1, p.2.2] P₁,
       MvPolynomial.eval ![p.1, p.2.1, p.2.2] P₂)) ↔
      (mvAssociatedUnivarPoly (Nat.card K) ω P₀ P₁ P₂).IsPermutation := by
  let e := powerBasisThreeEquiv hfin ω hli
  have hconj : (fun t : L ↦ (mvAssociatedUnivarPoly (Nat.card K) ω P₀ P₁ P₂).eval t) =
      e ∘ (fun p : K × K × K ↦
        (MvPolynomial.eval ![p.1, p.2.1, p.2.2] P₀, MvPolynomial.eval ![p.1, p.2.1, p.2.2] P₁,
         MvPolynomial.eval ![p.1, p.2.1, p.2.2] P₂)) ∘ e.symm := by
    ext t
    have h1 := mvAssociatedUnivarPoly_eval_basis hfin hli P₀ P₁ P₂
      (e.symm t).1 (e.symm t).2.1 (e.symm t).2.2
    have h2 : e ((e.symm t).1, (e.symm t).2.1, (e.symm t).2.2) = t := by simp
    simpa [e, h2] using h1
  rw [Polynomial.isPermutation_iff, hconj]
  exact (bijective_comp_iff _ e.symm.bijective e.bijective).symm

/-- Cyclic coordinate permutation of `cubicTemplatePoly K a`. -/
noncomputable def rotCubicTemplatePoly (K : Type*) [CommSemiring K] (a : Fin 8 → ZMod 2) :
    Fin 3 → MvPolynomial (Fin 3) K
  | 0 => cubicTemplatePoly K a
  | 1 => MvPolynomial.rename ![1, 2, 0] (cubicTemplatePoly K a)
  | 2 => MvPolynomial.rename ![2, 0, 1] (cubicTemplatePoly K a)

/-- Definitional unfolding of `rotCubicTemplatePoly`. -/
theorem rotCubicTemplatePoly_def (K : Type*) [CommSemiring K] (a : Fin 8 → ZMod 2) (i : Fin 3) :
    rotCubicTemplatePoly K a i = match i with
      | 0 => cubicTemplatePoly K a
      | 1 => MvPolynomial.rename ![1, 2, 0] (cubicTemplatePoly K a)
      | 2 => MvPolynomial.rename ![2, 0, 1] (cubicTemplatePoly K a) := by fin_cases i <;> rfl

/-- Evaluating `rotCubicTemplatePoly K a 0` yields `cubicTemplate a x y z`. -/
@[simp, grind =]
theorem eval_rotCubicTemplatePoly_zero {K : Type*} [CommSemiring K] (a : Fin 8 → ZMod 2)
    (x y z : K) : MvPolynomial.eval ![x, y, z] (rotCubicTemplatePoly K a 0) =
    cubicTemplate a x y z := eval_cubicTemplatePoly a x y z

/-- Evaluating `rotCubicTemplatePoly K a 1` yields `cubicTemplate a y z x`. -/
@[simp, grind =]
theorem eval_rotCubicTemplatePoly_one {K : Type*} [CommSemiring K] (a : Fin 8 → ZMod 2)
    (x y z : K) : MvPolynomial.eval ![x, y, z] (rotCubicTemplatePoly K a 1) =
    cubicTemplate a y z x := by
  rw [rotCubicTemplatePoly, MvPolynomial.eval_rename]
  rw [show (![x, y, z] ∘ (![1, 2, 0] : Fin 3 → Fin 3)) = ![y, z, x] by ext i; fin_cases i <;> rfl,
    eval_cubicTemplatePoly]

/-- Evaluating `rotCubicTemplatePoly K a 2` yields `cubicTemplate a z x y`. -/
@[simp, grind =]
theorem eval_rotCubicTemplatePoly_two {K : Type*} [CommSemiring K] (a : Fin 8 → ZMod 2)
    (x y z : K) : MvPolynomial.eval ![x, y, z] (rotCubicTemplatePoly K a 2) =
    cubicTemplate a z x y := by
  rw [rotCubicTemplatePoly, MvPolynomial.eval_rename]
  rw [show (![x, y, z] ∘ (![2, 0, 1] : Fin 3 → Fin 3)) = ![z, x, y] by ext i; fin_cases i <;> rfl,
    eval_cubicTemplatePoly]

/-- Associated univariate polynomial over $L$ for `rotatableTriple (cubicTemplate a)`. -/
noncomputable def associatedUnivarPoly {K L : Type*} [Field K] [Field L] [Algebra K L]
    (q : ℕ) (ω : L) (a : Fin 8 → ZMod 2) : L[X] :=
  mvAssociatedUnivarPoly q ω (rotCubicTemplatePoly K a 0) (rotCubicTemplatePoly K a 1)
    (rotCubicTemplatePoly K a 2)

/-- Definitional unfolding of `associatedUnivarPoly`. -/
theorem associatedUnivarPoly_def {K L : Type*} [Field K] [Field L] [Algebra K L]
    (q : ℕ) (ω : L) (a : Fin 8 → ZMod 2) : associatedUnivarPoly (K := K) q ω a =
    mvAssociatedUnivarPoly q ω (rotCubicTemplatePoly K a 0) (rotCubicTemplatePoly K a 1)
      (rotCubicTemplatePoly K a 2) := rfl

/-- Euclidean reduction of `associatedUnivarPoly` modulo $X^N - X$. -/
noncomputable def associatedReducedPoly {K L : Type*} [Field K] [Field L] [Algebra K L]
    (q N : ℕ) (ω : L) (a : Fin 8 → ZMod 2) : L[X] :=
  associatedUnivarPoly (K := K) q ω a %ₘ (X ^ N - X)

/-- Definitional unfolding of `associatedReducedPoly`. -/
theorem associatedReducedPoly_def {K L : Type*} [Field K] [Field L] [Algebra K L]
    (q N : ℕ) (ω : L) (a : Fin 8 → ZMod 2) : associatedReducedPoly (K := K) q N ω a =
    associatedUnivarPoly (K := K) q ω a %ₘ (X ^ N - X) := rfl

/-- Evaluating `associatedUnivarPoly` at $x + y \omega + z \omega^2$. -/
theorem associatedUnivarPoly_eval_basis {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] (hfin : Module.finrank K L = 3) {ω : L}
    (hli : LinearIndependent K ![1, ω, ω ^ 2]) (a : Fin 8 → ZMod 2) (x y z : K) :
    (associatedUnivarPoly (K := K) (Nat.card K) ω a).eval
        (powerBasisThreeEquiv hfin ω hli (x, y, z)) =
      powerBasisThreeEquiv hfin ω hli (rotatableTriple (cubicTemplate a) (x, y, z)) := by
  rw [associatedUnivarPoly_def, mvAssociatedUnivarPoly_eval_basis hfin hli,
    eval_rotCubicTemplatePoly_zero, eval_rotCubicTemplatePoly_one, eval_rotCubicTemplatePoly_two]
  rfl

/-- Evaluating `associatedReducedPoly` at $t \in L$ (with $N = |L|$) agrees with
`associatedUnivarPoly`. -/
@[simp, grind =]
theorem associatedReducedPoly_eval {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]
    (q : ℕ) (ω : L) (a : Fin 8 → ZMod 2) (t : L) :
    (associatedReducedPoly (K := K) q (Nat.card L) ω a).eval t =
      (associatedUnivarPoly (K := K) q ω a).eval t := by
  let _ : Fintype L := Fintype.ofFinite L
  rw [associatedReducedPoly_def, Nat.card_eq_fintype_card]
  have h := congrArg (Polynomial.eval t)
    (modByMonic_add_div (associatedUnivarPoly (K := K) q ω a) (X ^ Fintype.card L - X))
  have h0 : (X ^ Fintype.card L - X : L[X]).eval t = 0 := by simp [FiniteField.pow_card]
  simpa [h0] using h

/-- `rotatableTriple (cubicTemplate a)` is a permutation of $K^3$ iff
`associatedUnivarPoly (Nat.card K) ω a` is a permutation polynomial of $L$. -/
theorem isPermutation_associatedUnivarPoly_iff {K L : Type*} [Field K] [Finite K] [Field L]
    [Finite L] [Algebra K L] (hfin : Module.finrank K L = 3) {ω : L}
    (hli : LinearIndependent K ![1, ω, ω ^ 2]) (a : Fin 8 → ZMod 2) :
    Function.Bijective (rotatableTriple (cubicTemplate (K := K) a)) ↔
      (associatedUnivarPoly (K := K) (Nat.card K) ω a).IsPermutation := by
  have hfn : rotatableTriple (cubicTemplate (K := K) a) = (fun p : K × K × K ↦
      (MvPolynomial.eval ![p.1, p.2.1, p.2.2] (rotCubicTemplatePoly K a 0),
       MvPolynomial.eval ![p.1, p.2.1, p.2.2] (rotCubicTemplatePoly K a 1),
       MvPolynomial.eval ![p.1, p.2.1, p.2.2] (rotCubicTemplatePoly K a 2))) := by
    funext ⟨x, y, z⟩
    simp only [rotatableTriple_apply, eval_rotCubicTemplatePoly_zero,
      eval_rotCubicTemplatePoly_one, eval_rotCubicTemplatePoly_two]
  rw [hfn, associatedUnivarPoly_def]; exact isPermutation_mvAssociatedUnivarPoly_iff hfin hli _ _ _

/-- `rotatableTriple (cubicTemplate a)` is a permutation of $K^3$ iff
`associatedReducedPoly (Nat.card K) (Nat.card L) ω a` is a permutation polynomial of $L$. -/
theorem isPermutation_associatedReducedPoly_iff {K L : Type*} [Field K] [Finite K] [Field L]
    [Finite L] [Algebra K L] (hfin : Module.finrank K L = 3) {ω : L}
    (hli : LinearIndependent K ![1, ω, ω ^ 2]) (a : Fin 8 → ZMod 2) :
    Function.Bijective (rotatableTriple (cubicTemplate (K := K) a)) ↔
      (associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω a).IsPermutation := by
  rw [isPermutation_associatedUnivarPoly_iff hfin hli a, Polynomial.isPermutation_iff,
    Polynomial.isPermutation_iff]; simp [associatedReducedPoly_eval (K := K)]

end AssociatedPolynomial

/-! ### 3. Nine-Term Expansion and Matrix Factorization -/

section NineTermExpansion

/-- The univariate exponent $q^i + 2 q^j$ for $i, j \in \mathrm{Fin}\, 3$. -/
def univarExp (q : ℕ) (i j : Fin 3) : ℕ := q ^ i.1 + 2 * q ^ j.1

/-- Definitional unfolding of `univarExp`. -/
theorem univarExp_def (q : ℕ) (i j : Fin 3) : univarExp q i j = q ^ i.1 + 2 * q ^ j.1 := rfl

/-- Evaluation of `univarExp` on `Fin 3`. -/
@[simp, grind =]
theorem univarExp_apply (q : ℕ) (i j : Fin 3) : univarExp q i j = q ^ i.1 + 2 * q ^ j.1 := rfl

/-- For $q \ge 4$, the nine exponents $q^i + 2 q^j$ lie strictly below $q^3 - 1$. -/
theorem univarExp_lt_cube_sub_one {q : ℕ} (hq : 4 ≤ q) (i j : Fin 3) :
    univarExp q i j < q ^ 3 - 1 := by
  have hle (k : Fin 3) : q ^ k.1 ≤ q ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : q ^ i.1 + 2 * q ^ j.1 + 1 ≤ 3 * q ^ 2 + 1 := by linarith [hle i, hle j]
  have h2 : 3 * q ^ 2 + 1 < q ^ 3 := by
    rw [show q ^ 3 = q * q ^ 2 by ring]; nlinarith [show 4 ≤ q ^ 2 by nlinarith]
  have hlt : univarExp q i j + 1 < q ^ 3 := lt_of_le_of_lt h1 h2; omega

/-- For $q \ge 4$, the nine exponents $q^i + 2 q^j$ ($i, j \in \mathrm{Fin}\, 3$) are distinct. -/
theorem univarExp_inj {q : ℕ} (hq : 4 ≤ q) :
    Function.Injective (fun p : Fin 3 × Fin 3 ↦ univarExp q p.1 p.2) := by
  let f : Fin 9 → Fin 3 × Fin 3 :=
    ![(0, 0), (1, 0), (0, 1), (1, 1), (2, 0), (2, 1), (0, 2), (1, 2), (2, 2)]
  let g : Fin 3 × Fin 3 → Fin 9 := fun p ↦ match p with
    | (0, 0) => 0 | (1, 0) => 1 | (0, 1) => 2 | (1, 1) => 3 | (2, 0) => 4
    | (2, 1) => 5 | (0, 2) => 6 | (1, 2) => 7 | (2, 2) => 8
  have hfg (p : Fin 3 × Fin 3) : f (g p) = p := by
    rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
  have hmono : StrictMono (fun k : Fin 9 ↦ univarExp q (f k).1 (f k).2) := by
    refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_
    fin_cases k <;> simp [f, univarExp] <;> nlinarith
  intro p₁ p₂ hp
  have hinj : g p₁ = g p₂ := hmono.injective (by simpa [hfg] using hp)
  simpa [hfg] using congrArg f hinj

/-- The coordinate-basis row vectors $(\tau \nu, \tau + \nu, 1)$, $(\nu \omega, \nu + \omega, 1)$,
$(\omega \tau, \omega + \tau, 1)$. -/
def vVec {L : Type*} [CommRing L] (τ ν ω : L) : Fin 3 → Fin 3 → L :=
  ![![τ * ν, τ + ν, 1], ![ν * ω, ν + ω, 1], ![ω * τ, ω + τ, 1]]

/-- Definitional unfolding of `vVec`. -/
theorem vVec_def {L : Type*} [CommRing L] (τ ν ω : L) :
    vVec τ ν ω = ![![τ * ν, τ + ν, 1], ![ν * ω, ν + ω, 1], ![ω * τ, ω + τ, 1]] := rfl

/-- Applying `vVec` to row index `i`. -/
@[simp, grind =]
theorem vVec_apply {L : Type*} [CommRing L] (τ ν ω : L) (i : Fin 3) : vVec τ ν ω i = match i with
    | 0 => ![τ * ν, τ + ν, 1]
    | 1 => ![ν * ω, ν + ω, 1]
    | 2 => ![ω * τ, ω + τ, 1] := by fin_cases i <;> rfl

/-- Cyclic coordinate shift $(u_0, u_1, u_2) \mapsto (u_1, u_2, u_0)$. -/
def rotVec {L : Type*} (u : Fin 3 → L) : Fin 3 → L := ![u 1, u 2, u 0]

/-- Definitional unfolding of `rotVec`. -/
theorem rotVec_def {L : Type*} (u : Fin 3 → L) : rotVec u = ![u 1, u 2, u 0] := rfl

/-- Applying `rotVec` at index `i`. -/
@[simp, grind =]
theorem rotVec_apply {L : Type*} (u : Fin 3 → L) (i : Fin 3) :
    rotVec u i = match i with | 0 => u 1 | 1 => u 2 | 2 => u 0 := by fin_cases i <;> rfl

/-- Frobenius-quadratic pairing $B_a(u, v)$ associated to `cubicTemplate a`. -/
def cubicBilinear {L : Type*} [CommRing L] (a : Fin 8 → ZMod 2) (u v : Fin 3 → L) : L :=
  u 0 * v 0 ^ 2 + ((a 0).val : L) * (u 1 * v 1 ^ 2) + ((a 1).val : L) * (u 2 * v 2 ^ 2) +
    ((a 2).val : L) * (u 1 * v 0 ^ 2) + ((a 3).val : L) * (u 0 * v 1 ^ 2) +
    ((a 4).val : L) * (u 2 * v 0 ^ 2) + ((a 5).val : L) * (u 0 * v 2 ^ 2) +
    ((a 6).val : L) * (u 1 * v 2 ^ 2) + ((a 7).val : L) * (u 2 * v 1 ^ 2)

/-- Definitional unfolding of `cubicBilinear`. -/
theorem cubicBilinear_def {L : Type*} [CommRing L] (a : Fin 8 → ZMod 2) (u v : Fin 3 → L) :
    cubicBilinear a u v = u 0 * v 0 ^ 2 + ((a 0).val : L) * (u 1 * v 1 ^ 2) +
      ((a 1).val : L) * (u 2 * v 2 ^ 2) + ((a 2).val : L) * (u 1 * v 0 ^ 2) +
      ((a 3).val : L) * (u 0 * v 1 ^ 2) + ((a 4).val : L) * (u 2 * v 0 ^ 2) +
      ((a 5).val : L) * (u 0 * v 2 ^ 2) + ((a 6).val : L) * (u 1 * v 2 ^ 2) +
      ((a 7).val : L) * (u 2 * v 1 ^ 2) := rfl

/-- Scaled $(i, j)$ coefficient $\tilde{C}_{i, j}$ of `associatedUnivarPoly`. -/
def scaledUnivarCoeff {L : Type*} [CommRing L] (ω τ ν : L) (a : Fin 8 → ZMod 2)
    (i j : Fin 3) : L :=
  cubicBilinear a (vVec τ ν ω i) (vVec τ ν ω j) +
    ω * cubicBilinear a (rotVec (vVec τ ν ω i)) (rotVec (vVec τ ν ω j)) +
    ω ^ 2 * cubicBilinear a (rotVec (rotVec (vVec τ ν ω i))) (rotVec (rotVec (vVec τ ν ω j)))

/-- Definitional unfolding of `scaledUnivarCoeff`. -/
theorem scaledUnivarCoeff_def {L : Type*} [CommRing L] (ω τ ν : L) (a : Fin 8 → ZMod 2)
    (i j : Fin 3) : scaledUnivarCoeff ω τ ν a i j =
    cubicBilinear a (vVec τ ν ω i) (vVec τ ν ω j) +
      ω * cubicBilinear a (rotVec (vVec τ ν ω i)) (rotVec (vVec τ ν ω j)) +
      ω ^ 2 * cubicBilinear a (rotVec (rotVec (vVec τ ν ω i)))
        (rotVec (rotVec (vVec τ ν ω j))) := rfl

/-- Exact $(i, j)$ coefficient of $X^{q^i + 2 q^j}$ in `associatedUnivarPoly q ω a`. -/
noncomputable def univarCoeff {L : Type*} [Field L] (q : ℕ) (ω : L) (a : Fin 8 → ZMod 2)
    (i j : Fin 3) : L :=
  coordGamma q ω i * (coordGamma q ω j) ^ 2 * scaledUnivarCoeff ω (ω ^ q) (ω ^ (q ^ 2)) a i j

/-- Definitional unfolding of `univarCoeff`. -/
theorem univarCoeff_def {L : Type*} [Field L] (q : ℕ) (ω : L) (a : Fin 8 → ZMod 2) (i j : Fin 3) :
    univarCoeff q ω a i j = coordGamma q ω i * (coordGamma q ω j) ^ 2 *
      scaledUnivarCoeff ω (ω ^ q) (ω ^ (q ^ 2)) a i j := rfl

/-- `univarCoeff` vanishes iff `scaledUnivarCoeff` vanishes. -/
theorem univarCoeff_eq_zero_iff {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] (hfin : Module.finrank K L = 3) {ω : L}
    (hli : LinearIndependent K ![1, ω, ω ^ 2]) (a : Fin 8 → ZMod 2) (i j : Fin 3) :
    univarCoeff (Nat.card K) ω a i j = 0 ↔
      scaledUnivarCoeff ω (ω ^ Nat.card K) (ω ^ (Nat.card K ^ 2)) a i j = 0 := by
  obtain ⟨h1, h2, h3⟩ := omega_conjugates_distinct hfin hli
  have hi := coordGamma_ne_zero (Nat.card K) h1 h2 h3 i
  have hj := pow_ne_zero 2 (coordGamma_ne_zero (Nat.card K) h1 h2 h3 j)
  rw [univarCoeff_def, mul_eq_zero, mul_eq_zero]; simp only [hi, hj, false_or]

private lemma linearPoly_mul_sq {L : Type*} [Field L] [CharP L 2] (q : ℕ) (u v : Fin 3 → L) :
    (∑ i : Fin 3, C (u i) * X ^ (q ^ i.1)) * (∑ j : Fin 3, C (v j) * X ^ (q ^ j.1)) ^ 2 =
      ∑ p : Fin 3 × Fin 3, C (u p.1 * (v p.2) ^ 2) * X ^ (univarExp q p.1 p.2) := by
  have hsq : (∑ j : Fin 3, C (v j) * X ^ (q ^ j.1)) ^ 2 =
      ∑ j : Fin 3, C ((v j) ^ 2) * X ^ (2 * q ^ j.1) := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    calc (C (v 0) * X ^ (q ^ (0 : Fin 3).1) + C (v 1) * X ^ (q ^ (1 : Fin 3).1) +
            C (v 2) * X ^ (q ^ (2 : Fin 3).1)) ^ 2
        = (C (v 0) * X ^ (q ^ (0 : Fin 3).1)) ^ 2 + (C (v 1) * X ^ (q ^ (1 : Fin 3).1)) ^ 2 +
            (C (v 2) * X ^ (q ^ (2 : Fin 3).1)) ^ 2 +
            2 * ((C (v 0) * X ^ (q ^ (0 : Fin 3).1)) * (C (v 1) * X ^ (q ^ (1 : Fin 3).1)) +
              (C (v 0) * X ^ (q ^ (0 : Fin 3).1)) * (C (v 2) * X ^ (q ^ (2 : Fin 3).1)) +
              (C (v 1) * X ^ (q ^ (1 : Fin 3).1)) * (C (v 2) * X ^ (q ^ (2 : Fin 3).1))) := by ring
      _ = _ := by rw [CharTwo.two_eq_zero (R := L[X]), zero_mul, add_zero]
                  simp only [mul_pow, ← C_pow, ← pow_mul, mul_comm _ 2]
  rw [hsq, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [C_mul]; simp only [univarExp]; rw [pow_add]; ring

private lemma cubicTemplatePoly_eq (K : Type*) [CommSemiring K] (a : Fin 8 → ZMod 2) :
    cubicTemplatePoly K a =
      MvPolynomial.X 0 ^ 3 + MvPolynomial.C ((a 0).val : K) * MvPolynomial.X 1 ^ 3 +
        MvPolynomial.C ((a 1).val : K) * MvPolynomial.X 2 ^ 3 +
        MvPolynomial.C ((a 2).val : K) * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1) +
        MvPolynomial.C ((a 3).val : K) * (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) +
        MvPolynomial.C ((a 4).val : K) * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2) +
        MvPolynomial.C ((a 5).val : K) * (MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2) +
        MvPolynomial.C ((a 6).val : K) * (MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2) +
        MvPolynomial.C ((a 7).val : K) * (MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2) := rfl

private lemma eval₂_cubicTemplate_linearized {K L : Type*} [Field K] [Field L] [Algebra K L]
    [CharP L 2] (q : ℕ) (a : Fin 8 → ZMod 2) (c : Fin 3 → Fin 3 → L) :
    let P : Fin 3 → L[X] := fun r ↦ ∑ i : Fin 3, C (c r i) * X ^ (q ^ i.1)
    MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap K L)) P (cubicTemplatePoly K a) =
      ∑ p : Fin 3 × Fin 3, C (cubicBilinear a (fun r ↦ c r p.1) (fun r ↦ c r p.2)) *
        X ^ (univarExp q p.1 p.2) := by
  intro P
  have hcast (x : ZMod 2) : algebraMap K L (x.val : K) = (x.val : L) := by fin_cases x <;> simp
  have hev : MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap K L)) P (cubicTemplatePoly K a) =
      P 0 * (P 0) ^ 2 + C ((a 0).val : L) * (P 1 * (P 1) ^ 2) +
        C ((a 1).val : L) * (P 2 * (P 2) ^ 2) + C ((a 2).val : L) * (P 1 * (P 0) ^ 2) +
        C ((a 3).val : L) * (P 0 * (P 1) ^ 2) + C ((a 4).val : L) * (P 2 * (P 0) ^ 2) +
        C ((a 5).val : L) * (P 0 * (P 2) ^ 2) + C ((a 6).val : L) * (P 1 * (P 2) ^ 2) +
        C ((a 7).val : L) * (P 2 * (P 1) ^ 2) := by
    simp only [cubicTemplatePoly_eq, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C, RingHom.comp_apply,
      hcast]; ring
  rw [hev]; have hm (r s : Fin 3) := linearPoly_mul_sq q (c r) (c s)
  rw [hm 0 0, hm 1 1, hm 2 2, hm 1 0, hm 0 1, hm 2 0, hm 0 2, hm 1 2, hm 2 1]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← mul_assoc, ← C_mul, ← C_add, ← add_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; congr 2; simp only [cubicBilinear_def]; ring

/-- Over a field $L$ of characteristic $2$, `associatedUnivarPoly q ω a` expands explicitly as a
$9$-term sum over exponents $q^i + 2 q^j$. -/
theorem associatedUnivarPoly_eq_sum {K L : Type*} [Field K] [Field L] [Algebra K L] [CharP L 2]
    (q : ℕ) (ω : L) (a : Fin 8 → ZMod 2) : associatedUnivarPoly (K := K) q ω a =
    ∑ p : Fin 3 × Fin 3, C (univarCoeff q ω a p.1 p.2) * X ^ (univarExp q p.1 p.2) := by
  let c : Fin 3 → Fin 3 → L := fun r i ↦ coordGamma q ω i * vVec (ω ^ q) (ω ^ (q ^ 2)) ω i r
  have hP0 : coordPolyX q ω = ∑ i : Fin 3, C (c 0 i) * X ^ (q ^ i.1) := by
    simp [coordPolyX_def, Fin.sum_univ_three, c, vVec_apply]; ring
  have hP1 : coordPolyY q ω = ∑ i : Fin 3, C (c 1 i) * X ^ (q ^ i.1) := by
    simp [coordPolyY_def, Fin.sum_univ_three, c, vVec_apply, CharTwo.neg_eq]; ring
  have hP2 : coordPolyZ q ω = ∑ i : Fin 3, C (c 2 i) * X ^ (q ^ i.1) := by
    simp [coordPolyZ_def, Fin.sum_univ_three, c, vVec_apply]
  have hcoords : ![coordPolyX q ω, coordPolyY q ω, coordPolyZ q ω] =
      fun r : Fin 3 ↦ ∑ i : Fin 3, C (c r i) * X ^ (q ^ i.1) := by
    funext r; fin_cases r <;> [exact hP0; exact hP1; exact hP2]
  rw [associatedUnivarPoly_def, mvAssociatedUnivarPoly_def, hcoords, rotCubicTemplatePoly_def,
    rotCubicTemplatePoly_def, rotCubicTemplatePoly_def]
  dsimp only; rw [MvPolynomial.eval₂_rename, MvPolynomial.eval₂_rename]
  have h1 : ((fun r : Fin 3 ↦ ∑ i : Fin 3, C (c r i) * X ^ (q ^ i.1)) ∘ ![1, 2, 0]) =
      fun r : Fin 3 ↦ ∑ i : Fin 3, C (rotVec (fun s ↦ c s i) r) * X ^ (q ^ i.1) := by
    ext r; fin_cases r <;> rfl
  have h2 : ((fun r : Fin 3 ↦ ∑ i : Fin 3, C (c r i) * X ^ (q ^ i.1)) ∘ ![2, 0, 1]) =
      fun r : Fin 3 ↦ ∑ i : Fin 3, C (rotVec (rotVec (fun s ↦ c s i)) r) * X ^ (q ^ i.1) := by
    ext r; fin_cases r <;> rfl
  rw [h1, h2, eval₂_cubicTemplate_linearized, eval₂_cubicTemplate_linearized,
    eval₂_cubicTemplate_linearized]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
  rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, ← add_mul, ← add_mul, ← C_add, ← C_add]
  congr 2; simp only [univarCoeff_def, scaledUnivarCoeff_def, cubicBilinear_def, c, rotVec_apply]
  ring

private lemma card_support_sum_C_mul_X_pow_local {L : Type*} [Field L] {ι : Type*} (s : Finset ι)
    (c : ι → L) (e : ι → ℕ) (hc : ∀ i ∈ s, c i ≠ 0) (he : Set.InjOn e s) :
    (∑ i ∈ s, C (c i) * X ^ e i).support.card = s.card := by
  classical
  have hsupp : (∑ i ∈ s, C (c i) * X ^ e i).support = s.image e := by
    ext k; rw [Polynomial.mem_support_iff, Finset.mem_image]
    change (Polynomial.lcoeff L k) (∑ i ∈ s, C (c i) * X ^ e i) ≠ 0 ↔ _
    rw [map_sum]; simp only [lcoeff_apply, coeff_C_mul_X_pow]; constructor
    · intro hk; by_contra hnot; apply hk; refine Finset.sum_eq_zero fun i hi ↦ ?_
      split_ifs with hik; exacts [(hnot ⟨i, hi, hik.symm⟩).elim, rfl]
    · rintro ⟨i, hi, rfl⟩; rw [Finset.sum_eq_single i]
      · simpa using hc i hi
      · intro j hj hji; split_ifs with hji_e; exacts [(hji (he hj hi hji_e.symm)).elim, rfl]
      · intro hi_not; exact (hi_not hi).elim
  rw [hsupp, Finset.card_image_of_injOn he]

/-- For $q \ge 4$, `associatedReducedPoly q (q ^ 3) ω a = associatedUnivarPoly q ω a`. -/
theorem associatedReducedPoly_eq_associatedUnivarPoly {K L : Type*} [Field K] [Field L]
    [Algebra K L] [CharP L 2] (q N : ℕ) (hq : 4 ≤ q) (hN : N = q ^ 3) (ω : L)
    (a : Fin 8 → ZMod 2) :
    associatedReducedPoly (K := K) q N ω a = associatedUnivarPoly (K := K) q ω a := by
  rw [associatedReducedPoly_def, associatedUnivarPoly_eq_sum]
  have h64 : 64 ≤ N := by rw [hN]; exact Nat.pow_le_pow_left hq 3
  have hN1 : 1 < N := by omega
  have hmon : (X ^ N - X : L[X]).Monic :=
    Monic.sub_of_left (monic_X_pow N) (by rw [degree_X, degree_X_pow]; exact_mod_cast hN1)
  refine (modByMonic_eq_self_iff hmon).mpr ?_
  have hdeg_lt : (∑ p : Fin 3 × Fin 3,
      C (univarCoeff q ω a p.1 p.2) * X ^ (univarExp q p.1 p.2)).degree < (N : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe N)).mpr fun ⟨i, j⟩ _ ↦ ?_)
    refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
    have hle : q ^ 3 - 1 ≤ N := by rw [hN]; omega
    exact WithBot.coe_lt_coe.mpr (lt_of_lt_of_le (univarExp_lt_cube_sub_one hq i j) hle)
  rwa [degree_X_pow_sub_X hN1]

/-- For $q \ge 4$ over characteristic $2$, `(associatedUnivarPoly ...).support.card` equals the
number of nonzero entries of `scaledUnivarCoeff`. -/
theorem card_support_associatedUnivarPoly {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] [CharP L 2] (hfin : Module.finrank K L = 3) (hq : 4 ≤ Nat.card K) {ω : L}
    (hli : LinearIndependent K ![1, ω, ω ^ 2]) (a : Fin 8 → ZMod 2) :
    let _ := Classical.propDecidable
    (associatedUnivarPoly (K := K) (Nat.card K) ω a).support.card =
      (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦
        scaledUnivarCoeff ω (ω ^ Nat.card K) (ω ^ (Nat.card K ^ 2)) a p.1 p.2 ≠ 0).card := by
  classical
  let s := Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ univarCoeff (Nat.card K) ω a p.1 p.2 ≠ 0
  have hsum : associatedUnivarPoly (K := K) (Nat.card K) ω a =
      ∑ p ∈ s, C (univarCoeff (Nat.card K) ω a p.1 p.2) *
        X ^ (univarExp (Nat.card K) p.1 p.2) := by
    rw [associatedUnivarPoly_eq_sum]; symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦ ?_
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp; simp [hp]
  rw [hsum, card_support_sum_C_mul_X_pow_local s _ _
    (fun p hp ↦ (Finset.mem_filter.mp hp).2) (fun _ _ _ _ hp ↦ univarExp_inj hq hp)]
  congr 1; ext p; simp [s, univarCoeff_eq_zero_iff hfin hli]

/-- For $q \ge 4$, every exponent in `(associatedReducedPoly ...).support` has the form
`univarExp (Nat.card K) i j`. -/
theorem mem_support_associatedReducedPoly_imp {K L : Type*} [Field K] [Field L]
    [Finite L] [Algebra K L] [CharP L 2] (hfin : Module.finrank K L = 3) (hq : 4 ≤ Nat.card K)
    (ω : L) (a : Fin 8 → ZMod 2) {k : ℕ}
    (hk : k ∈ (associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω a).support) :
    ∃ i j : Fin 3, k = univarExp (Nat.card K) i j := by
  have hcardL := card_extension_eq_cube hfin
  rw [associatedReducedPoly_eq_associatedUnivarPoly (Nat.card K) (Nat.card L) hq hcardL,
    associatedUnivarPoly_eq_sum, Polynomial.mem_support_iff] at hk
  change (Polynomial.lcoeff L k) (∑ p : Fin 3 × Fin 3,
      C (univarCoeff (Nat.card K) ω a p.1 p.2) * X ^ (univarExp (Nat.card K) p.1 p.2)) ≠ 0 at hk
  rw [map_sum] at hk; by_contra hnot; apply hk; refine Finset.sum_eq_zero fun ⟨i, j⟩ _ ↦ ?_
  simp only [lcoeff_apply, coeff_C_mul_X_pow]
  exact ite_eq_right_iff.mpr fun heq ↦ False.elim (hnot ⟨i, j, heq⟩)

/-- The $3 \times 3$ matrix $M(\omega) = A_0 + \omega A_1 + \omega^2 A_2$. -/
def coeffPairMatrix {L : Type*} [CommRing L] (ω : L) (a : Fin 8 → ZMod 2) :
    Matrix (Fin 3) (Fin 3) L :=
  Matrix.of fun r c ↦ cubicBilinear a (Pi.single r 1) (Pi.single c 1) +
    ω * cubicBilinear a (rotVec (Pi.single r 1)) (rotVec (Pi.single c 1)) +
    ω ^ 2 * cubicBilinear a (rotVec (rotVec (Pi.single r 1))) (rotVec (rotVec (Pi.single c 1)))

/-- Definitional unfolding of `coeffPairMatrix`. -/
theorem coeffPairMatrix_def {L : Type*} [CommRing L] (ω : L) (a : Fin 8 → ZMod 2) :
    coeffPairMatrix ω a = Matrix.of fun r c ↦
      cubicBilinear a (Pi.single r 1) (Pi.single c 1) +
        ω * cubicBilinear a (rotVec (Pi.single r 1)) (rotVec (Pi.single c 1)) +
        ω ^ 2 * cubicBilinear a (rotVec (rotVec (Pi.single r 1)))
          (rotVec (rotVec (Pi.single c 1))) := rfl

private lemma eq_zero_of_mulVec_eq_zero_of_det_ne_zero {L : Type*} [Field L]
    {M : Matrix (Fin 3) (Fin 3) L} (hM : M.det ≠ 0) {v : Fin 3 → L} (hv : M.mulVec v = 0) :
    v = 0 := by
  have hmul := congrArg (M.adjugate.mulVec ·) hv
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero, smul_eq_zero] at hmul; exact hmul.resolve_left hM

private lemma scaledUnivarCoeff_eq_matrix {L : Type*} [CommRing L] (ω τ ν : L)
    (a : Fin 8 → ZMod 2) (i j : Fin 3) : scaledUnivarCoeff ω τ ν a i j =
    ∑ r : Fin 3, ∑ c : Fin 3, vVec τ ν ω i r * coeffPairMatrix ω a r c * (vVec τ ν ω j c) ^ 2 := by
  simp [Fin.sum_univ_three, scaledUnivarCoeff_def, coeffPairMatrix_def, cubicBilinear_def]; ring

private lemma det_vVec_ne_zero {L : Type*} [Field L] [CharP L 2] {ω τ ν : L}
    (h1 : τ ≠ ω) (h2 : ν ≠ ω) (h3 : ν ≠ τ) :
    (Matrix.of (vVec τ ν ω)).det ≠ 0 ∧ (Matrix.of fun j c ↦ (vVec τ ν ω j c) ^ 2).det ≠ 0 := by
  have hdet1 : (Matrix.of (vVec τ ν ω)).det = (τ - ω) * (ν - ω) * (ν - τ) := by
    rw [Matrix.det_fin_three]; dsimp only [Matrix.of_apply, vVec_apply]
    norm_num; grind [CharTwo.two_eq_zero]
  have hdet2 : (Matrix.of fun j c ↦ (vVec τ ν ω j c) ^ 2).det =
      ((τ - ω) * (ν - ω) * (ν - τ)) ^ 2 := by
    rw [Matrix.det_fin_three]; dsimp only [Matrix.of_apply, vVec_apply]
    norm_num; grind [CharTwo.two_eq_zero]
  have hprod : (τ - ω) * (ν - ω) * (ν - τ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2)) (sub_ne_zero.mpr h3)
  exact ⟨hdet1 ▸ hprod, hdet2 ▸ pow_ne_zero 2 hprod⟩

/-- Whenever `coeffPairMatrix ω a` is invertible and $\omega, \tau, \nu$ are pairwise distinct,
every row and every column of `scaledUnivarCoeff ω τ ν a` has a nonzero entry. -/
theorem scaledUnivarCoeff_row_col_ne_zero {L : Type*} [Field L] [CharP L 2] {ω τ ν : L}
    (h1 : τ ≠ ω) (h2 : ν ≠ ω) (h3 : ν ≠ τ) (a : Fin 8 → ZMod 2)
    (hdet : (coeffPairMatrix ω a).det ≠ 0) :
    (∀ i : Fin 3, ∃ j : Fin 3, scaledUnivarCoeff ω τ ν a i j ≠ 0) ∧
      (∀ j : Fin 3, ∃ i : Fin 3, scaledUnivarCoeff ω τ ν a i j ≠ 0) := by
  obtain ⟨hW, hW2⟩ := det_vVec_ne_zero h1 h2 h3
  constructor
  · intro i; by_contra hall; push Not at hall
    let u : Fin 3 → L := fun c ↦ ∑ r : Fin 3, vVec τ ν ω i r * coeffPairMatrix ω a r c
    have hu0 : u = 0 := eq_zero_of_mulVec_eq_zero_of_det_ne_zero hW2 <| by
      ext j; have hij : scaledUnivarCoeff ω τ ν a i j = ∑ c : Fin 3, (vVec τ ν ω j c) ^ 2 * u c :=
        by rw [scaledUnivarCoeff_eq_matrix, Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦
          by dsimp only [u]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
      dsimp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← hij]; exact hall j
    let Mt := Matrix.transpose (coeffPairMatrix ω a)
    have hMt : Mt.det ≠ 0 := by simpa [Mt, Matrix.det_transpose] using hdet
    have hv0 : vVec τ ν ω i = 0 := eq_zero_of_mulVec_eq_zero_of_det_ne_zero hMt <| by
      ext c; have huc := congrFun hu0 c
      dsimp only [Mt, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, u] at *
      simpa [mul_comm] using huc
    have h2_eq := congrFun hv0 2; fin_cases i <;> simp at h2_eq
  · intro j; by_contra hall; push Not at hall
    let u : Fin 3 → L := fun r ↦ ∑ c : Fin 3, coeffPairMatrix ω a r c * (vVec τ ν ω j c) ^ 2
    have hu0 : u = 0 := eq_zero_of_mulVec_eq_zero_of_det_ne_zero hW <| by
      ext i; have hij : scaledUnivarCoeff ω τ ν a i j = ∑ r : Fin 3, vVec τ ν ω i r * u r := by
        rw [scaledUnivarCoeff_eq_matrix]; refine Finset.sum_congr rfl fun r _ ↦ by
          dsimp only [u]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by ring
      dsimp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← hij]; exact hall i
    have hv0 : (fun c ↦ (vVec τ ν ω j c) ^ 2) = 0 :=
      eq_zero_of_mulVec_eq_zero_of_det_ne_zero hdet <| by ext r; exact congrFun hu0 r
    have h2_eq := congrFun hv0 2; fin_cases j <;> simp at h2_eq

end NineTermExpansion

end Papers.arxiv_2401_17094
