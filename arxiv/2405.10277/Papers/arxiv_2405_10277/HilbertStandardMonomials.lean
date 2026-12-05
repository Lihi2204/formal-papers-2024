module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Golovnev, Zeyu Guo, Pooya Hatami,
   Satyajeet Nagargoje, Chao Yan, "Hilbert Functions and Low-Degree Randomness Extractors",
   arXiv:2405.10277, https://arxiv.org/abs/2405.10277. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10277.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
import TauCeti.RingTheory.MvPolynomial.RestrictSupport

/-!
# Hilbert Functions and Standard Monomials on Finite Grids

Formalizes Lemma 2.16 (`lem:standard-cardinality`) and Section 3 (`lem:realizable`,
`lem:minimum-of-hilbert`, `cor:characterization` / `prop:hilbert`, `cor:hH`, and `lem:A-to-F`) of
Golovnev, Guo, Hatami, Nagargoje, and Yan, *Hilbert Functions and Low-Degree Randomness Extractors*
(`arXiv:2405.10277`).

## Main results

* `card_stdMonomials_eq`: `|S| = |SM(S)|` for any finite `S ⊆ F^n` and any monomial order.
* `hilbertFunc_eq_card_stdMonomialsLe`: `h_S(d, F) = |SM_{≤ d}(S)|` for any degree-compatible
  monomial order.
* `stdMonomials_sigmaGrid`: every down-closed subset `T` of the grid monomials `ℳ` satisfies
  `SM(σ_A(T)) = T` (`lem:realizable`).
* `min_hilbertFunc_eq_minDownClosedWeightLe`: `min_{S ⊆ A, |S| = k} h_S(d, F) = ℋ_F(d, k)`
  (`cor:characterization` / `prop:hilbert`).
* `hilbertFunc_ge_minCubeWeightLe`: `h_S(d, F_q) ≥ ℋ_q^n(d, k)` (`cor:hH`).
* `hilbertFunc_sigmaGrid`: `h_{σ_A(T)}(d, F) = |T_{≤ d}|` for down-closed `T` (`lem:A-to-F`).
-/

public section

namespace Papers.arxiv_2405_10277

open Finset MvPolynomial
open scoped MonomialOrder

section StandardMonomials

variable {F : Type*} [Field F] {n : ℕ}

/-- Multivariate Lagrange indicator polynomial equal to `1` at `a` and `0` on `S \ {a}`. -/
private noncomputable def lagrangeIndicator [DecidableEq F] (S : Finset (Fin n → F))
    (a : Fin n → F) : MvPolynomial (Fin n) F :=
  ∏ b ∈ S.erase a,
    if h : a ≠ b then
      let i := (Function.ne_iff.mp h).choose
      C ((a i - b i)⁻¹) * (X i - C (b i))
    else 1

private theorem eval_lagrangeIndicator_self [DecidableEq F] (S : Finset (Fin n → F))
    (a : Fin n → F) : MvPolynomial.eval a (lagrangeIndicator S a) = 1 := by
  classical
  rw [lagrangeIndicator, map_prod]
  refine Finset.prod_eq_one fun b hb => ?_
  have hne : a ≠ b := (Finset.mem_erase.mp hb).1.symm
  rw [dite_eq_left hne]
  simp only [map_mul, map_sub, eval_C, eval_X]
  have hcoord : a (Function.ne_iff.mp hne).choose ≠ b (Function.ne_iff.mp hne).choose :=
    (Function.ne_iff.mp hne).choose_spec
  exact inv_mul_cancel₀ (sub_ne_zero.mpr hcoord)

private theorem eval_lagrangeIndicator_of_ne [DecidableEq F] {S : Finset (Fin n → F)}
    {a b : Fin n → F} (hb : b ∈ S) (hne : b ≠ a) :
    MvPolynomial.eval b (lagrangeIndicator S a) = 0 := by
  classical
  rw [lagrangeIndicator, map_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hb⟩) ?_
  have hne' : a ≠ b := hne.symm
  simp [hne']

/-- Evaluation of multivariate polynomials on a finite set `S ⊆ F^n` is surjective onto `S → F`. -/
theorem surjective_restrictEvalLinearMap (S : Finset (Fin n → F)) :
    Function.Surjective (restrictEvalLinearMap (S : Set (Fin n → F))) := by
  classical
  intro g
  refine ⟨∑ a ∈ S.attach, C (g ⟨a.1, a.2⟩) * lagrangeIndicator S a.1, ?_⟩
  ext ⟨x, hx⟩
  rw [restrictEvalLinearMap_apply, map_sum, Finset.sum_eq_single ⟨x, hx⟩]
  · simp only [map_mul, eval_C, eval_lagrangeIndicator_self, mul_one]
  · intro a _ hne
    have hxa : x ≠ a.1 := fun h => hne (Subtype.ext h.symm)
    simp only [map_mul, eval_C, eval_lagrangeIndicator_of_ne hx hxa, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_attach S ⟨x, hx⟩) hnot

private theorem ker_restrictEvalLinearMap (S : Set (Fin n → F)) :
    LinearMap.ker (restrictEvalLinearMap S) = (vanishingIdeal S).restrictScalars F := by
  ext f
  simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem, mem_vanishingIdeal,
    funext_iff, restrictEvalLinearMap_apply, Pi.zero_apply, Subtype.forall]

/-- The quotient `F[X_1, ..., X_n] / I(S)` is linearly isomorphic to `S → F` for finite `S`. -/
noncomputable def quotientVanishingIdealEquiv (S : Finset (Fin n → F)) :
    (MvPolynomial (Fin n) F ⧸ vanishingIdeal (S : Set (Fin n → F))) ≃ₗ[F]
      (↥(S : Set (Fin n → F)) → F) :=
  (Submodule.quotEquivOfEq _ _ (ker_restrictEvalLinearMap (S : Set (Fin n → F))).symm).trans
    (LinearMap.quotKerEquivOfSurjective (restrictEvalLinearMap (S : Set (Fin n → F)))
      (surjective_restrictEvalLinearMap S))

/-- The standard monomials of a finite set `S ⊆ F^n` form a finite set of cardinality `|S|`
(Lemma 2.16(a), `lem:standard-cardinality`). -/
theorem finite_stdMonomials (m : MonomialOrder (Fin n)) (S : Finset (Fin n → F)) :
    (stdMonomials m (S : Set (Fin n → F))).Finite := by
  rw [stdMonomials_eq]
  let I := vanishingIdeal (S : Set (Fin n → F))
  let hG := m.isGroebnerBasis_self I
  let hU : ∀ g ∈ (I : Set (MvPolynomial (Fin n) F)), g ≠ 0 → IsUnit (m.leadingCoeff g) :=
    fun _ _ h0 => m.isUnit_leadingCoeff.mpr h0
  let b := (hG.basisQuotient hU).map (quotientVanishingIdealEquiv S)
  exact Set.finite_coe_iff.mp (Module.Finite.finite_basis b)

/-- **Lemma 2.16(a)** (`lem:standard-cardinality`): for any finite `S ⊆ F^n` and any monomial order
`m`, `|S| = |SM(S)|`. -/
theorem card_stdMonomials_eq (m : MonomialOrder (Fin n)) (S : Finset (Fin n → F)) :
    Nat.card (stdMonomials m (S : Set (Fin n → F))) = S.card := by
  rw [stdMonomials_eq]
  let I := vanishingIdeal (S : Set (Fin n → F))
  let hG := m.isGroebnerBasis_self I
  let hU : ∀ g ∈ (I : Set (MvPolynomial (Fin n) F)), g ≠ 0 → IsUnit (m.leadingCoeff g) :=
    fun _ _ h0 => m.isUnit_leadingCoeff.mpr h0
  let b := (hG.basisQuotient hU).map (quotientVanishingIdealEquiv S)
  have h1 : Module.finrank F (↥(S : Set (Fin n → F)) → F) =
      Nat.card (m.standardMonomials I) := Module.finrank_eq_nat_card_basis b
  have h2 : Module.finrank F (↥(S : Set (Fin n → F)) → F) = S.card := by
    rw [Module.finrank_fintype_fun_eq_card]
    exact Fintype.card_coe S
  exact h1.symm.trans h2

/-- Under a degree-compatible monomial order, the normal form modulo an ideal `I` does not increase
total degree. -/
theorem totalDegree_normalForm_le {m : MonomialOrder (Fin n)} (hm : IsDegreeCompatible m)
    (I : Ideal (MvPolynomial (Fin n) F)) {f : MvPolynomial (Fin n) F} {d : ℕ}
    (hf : f.totalDegree ≤ d) :
    ((m.isGroebnerBasis_self I).normalForm (fun _ _ h0 => m.isUnit_leadingCoeff.mpr h0)
      f).totalDegree ≤ d := by
  classical
  set hG := m.isGroebnerBasis_self I
  set hU : ∀ g ∈ (I : Set (MvPolynomial (Fin n) F)), g ≠ 0 → IsUnit (m.leadingCoeff g) :=
    fun _ _ h0 => m.isUnit_leadingCoeff.mpr h0
  set r := hG.normalForm hU f
  by_contra hgt
  rw [not_le] at hgt
  have hr0 : r ≠ 0 := by
    intro hr
    rw [hr] at hgt
    simp at hgt
  have hdeg_r_gt : d < (m.degree r).degree := by
    rw [MvPolynomial.totalDegree] at hgt
    obtain ⟨e, he, hed⟩ : ∃ e ∈ r.support, d < e.degree := by
      by_contra hall
      push Not at hall
      exact (not_le_of_gt hgt) (Finset.sup_le hall)
    have hle : e ≼[m] m.degree r := m.le_degree he
    by_contra hnot
    rw [not_lt] at hnot
    exact (not_lt_of_ge hle)
      (isDegreeCompatible_iff.mp hm (m.degree r) e (lt_of_le_of_lt hnot hed))
  have hf_lt : ∀ c ∈ f.support, c ≺[m] m.degree r := fun c hc => by
    have hc_le : c.degree ≤ d := le_trans (MvPolynomial.le_totalDegree hc) hf
    exact isDegreeCompatible_iff.mp hm c (m.degree r) (lt_of_le_of_lt hc_le hdeg_r_gt)
  have hfr_mem : f - r ∈ I := hG.sub_normalForm_mem hU f
  have hfr_ne : f - r ≠ 0 := by
    intro hzero
    have hcoeff := congrArg (fun p : MvPolynomial (Fin n) F => p.coeff (m.degree r)) hzero
    have hfc : f.coeff (m.degree r) = 0 := by
      by_contra hne
      exact (lt_irrefl _) (hf_lt (m.degree r) (MvPolynomial.mem_support_iff.mpr hne))
    simp only [coeff_sub, hfc, zero_sub] at hcoeff
    have hz : ((0 : MvPolynomial (Fin n) F).coeff (m.degree r)) = 0 := by simp
    rw [hz, neg_eq_zero] at hcoeff
    exact (m.leadingCoeff_ne_zero_iff.mpr hr0) hcoeff
  have hfr_deg : m.degree (f - r) = m.degree r := by
    have hdeg_f_lt : f = 0 ∨ m.degree f ≺[m] m.degree r := by
      by_cases hf0 : f = 0
      · exact Or.inl hf0
      · exact Or.inr (hf_lt (m.degree f) (m.degree_mem_support hf0))
    rcases hdeg_f_lt with rfl | hlt
    · simp
    · rw [sub_eq_add_neg, add_comm]
      have hneg : m.degree (-r) = m.degree r := m.degree_neg
      rw [m.degree_add_of_lt (hneg.symm ▸ hlt), hneg]
  have hmem_std : m.degree r ∈ m.standardMonomials I :=
    (MvPolynomial.mem_restrictSupport_iff F).mp (hG.normalForm_mem_restrictSupport hU f)
      (m.degree_mem_support hr0)
  exact (MonomialOrder.mem_standardMonomials_iff.mp hmem_std) (f - r) hfr_mem hfr_ne
    (le_of_eq hfr_deg)

/-- Linear isomorphism between polynomials supported on `SM_{≤ d}(S)` and `Γ_S(d)` for any
degree-compatible monomial order `m`. -/
noncomputable def restrictSupportStdMonomialsLeEquiv {m : MonomialOrder (Fin n)}
    (hm : IsDegreeCompatible m) (S : Set (Fin n → F)) (d : ℕ) :
    MvPolynomial.restrictSupport F (stdMonomialsLe m S d) ≃ₗ[F] evalRestrict S d := by
  let I := vanishingIdeal S
  let hG := m.isGroebnerBasis_self I
  let hU : ∀ g ∈ (I : Set (MvPolynomial (Fin n) F)), g ≠ 0 → IsUnit (m.leadingCoeff g) :=
    fun _ _ h0 => m.isUnit_leadingCoeff.mpr h0
  refine LinearEquiv.ofBijective
    (LinearMap.codRestrict (evalRestrict S d)
      ((restrictEvalLinearMap S).comp (Submodule.subtype _)) fun r => ?_) ⟨?_, ?_⟩
  · refine mem_evalRestrict.mpr ⟨r.1, ?_, rfl⟩
    rw [MvPolynomial.totalDegree]
    exact Finset.sup_le fun e he =>
      (mem_stdMonomialsLe.mp ((MvPolynomial.mem_restrictSupport_iff F).mp r.2 he)).2
  · intro r₁ r₂ h
    apply Subtype.ext
    have hker : (r₁.1 - r₂.1) ∈ I := by
      have hval : restrictEvalLinearMap S (r₁.1 - r₂.1) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact congrArg Subtype.val h
      have hmem : r₁.1 - r₂.1 ∈ LinearMap.ker (restrictEvalLinearMap S) := hval
      rw [ker_restrictEvalLinearMap] at hmem
      exact hmem
    have hr₁ : r₁.1 ∈ MvPolynomial.restrictSupport F (m.standardMonomials I) :=
      MvPolynomial.restrictSupport_mono F
        (fun _ hc => (stdMonomials_eq m S) ▸ (mem_stdMonomialsLe.mp hc).1) r₁.2
    have hr₂ : r₂.1 ∈ MvPolynomial.restrictSupport F (m.standardMonomials I) :=
      MvPolynomial.restrictSupport_mono F
        (fun _ hc => (stdMonomials_eq m S) ▸ (mem_stdMonomialsLe.mp hc).1) r₂.2
    exact MonomialOrder.eq_of_sub_mem_of_mem_restrictSupport hr₁ hr₂ hker
  · rintro ⟨g, hg⟩
    obtain ⟨f, hdegf, rfl⟩ := mem_evalRestrict.mp hg
    let r := hG.normalForm hU f
    have hr_supp : r ∈ MvPolynomial.restrictSupport F (stdMonomialsLe m S d) := by
      rw [MvPolynomial.mem_restrictSupport_iff]
      intro e he
      refine mem_stdMonomialsLe.mpr ⟨(stdMonomials_eq m S).symm ▸
        (MvPolynomial.mem_restrictSupport_iff F).mp
          (hG.normalForm_mem_restrictSupport hU f) he, ?_⟩
      exact le_trans (MvPolynomial.le_totalDegree he) (totalDegree_normalForm_le hm I hdegf)
    refine ⟨⟨r, hr_supp⟩, Subtype.ext ?_⟩
    have hsub : f - r ∈ I := hG.sub_normalForm_mem hU f
    ext ⟨x, hx⟩
    have h0 := (mem_vanishingIdeal.mp hsub) x hx
    simp only [map_sub, sub_eq_zero] at h0
    simp only [LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      restrictEvalLinearMap_apply]
    exact h0.symm

/-- **Lemma 2.16(b)** (`lem:standard-cardinality`): for any finite `S ⊆ F^n`, any degree-compatible
monomial order `m`, and any `d : ℕ`, `h_S(d, F) = |SM_{≤ d}(S)|`. -/
theorem hilbertFunc_eq_card_stdMonomialsLe {m : MonomialOrder (Fin n)} (hm : IsDegreeCompatible m)
    (S : Finset (Fin n → F)) (d : ℕ) :
    hilbertFunc (S : Set (Fin n → F)) d =
      Nat.card (stdMonomialsLe m (S : Set (Fin n → F)) d) := by
  rw [hilbertFunc_eq_finrank,
    ← (restrictSupportStdMonomialsLeEquiv hm (S : Set (Fin n → F)) d).finrank_eq,
    MvPolynomial.finrank_restrictSupport]

theorem finite_stdMonomialsLe (m : MonomialOrder (Fin n)) (S : Finset (Fin n → F)) (d : ℕ) :
    (stdMonomialsLe m (S : Set (Fin n → F)) d).Finite :=
  (finite_stdMonomials m S).subset fun _ hc => (mem_stdMonomialsLe.mp hc).1

end StandardMonomials

/-! ### Section 3: Hilbert Functions of Sets in Finite Grids -/

section FiniteGrid

variable {F : Type*} [Field F] {n : ℕ}

/-- The set `ℳ` of monomials dividing `∏ i, X_i^{r_i - 1}`, i.e., exponents `e` with `e i < r i`. -/
def gridMonomials (r : Fin n → ℕ) : Set (Fin n →₀ ℕ) :=
  {e : Fin n →₀ ℕ | ∀ i : Fin n, e i < r i}

/-- Bijection `φ : ℳ ≃ GridFin r` sending `∏ X_i^{e_i}` to `(e_1, ..., e_n)` (Eq. `eq:phi`). -/
noncomputable def phiEquiv (r : Fin n → ℕ) : gridMonomials r ≃ GridFin r where
  toFun e i := ⟨e.1 i, e.2 i⟩
  invFun x := ⟨Finsupp.equivFunOnFinite.symm (fun i => (x i).val), fun i => by
    simp⟩
  left_inv e := by
    ext i
    simp
  right_inv x := by
    ext i
    simp

/-- Embedding of `GridFin r` into `F^n` given distinct coordinate sets `a i : Fin (r i) ↪ F`
(corresponding to `σ_A ∘ φ⁻¹` from Eq. `eq:sigma-A`). -/
def sigmaGrid {r : Fin n → ℕ} (a : ∀ i : Fin n, Fin (r i) ↪ F) : GridFin r ↪ (Fin n → F) where
  toFun x i := a i (x i)
  inj' x y h := by
    ext i
    exact congrArg Fin.val ((a i).injective (congrFun h i))

/-- The finite grid `A = ∏_i A_i ⊆ F^n` determined by coordinate embeddings `a`. -/
def finiteGrid {r : Fin n → ℕ} (a : ∀ i : Fin n, Fin (r i) ↪ F) : Finset (Fin n → F) :=
  Finset.univ.map (sigmaGrid a)

/-- The bijection `σ_A : ℳ → A` from Eq. `eq:sigma-A`. -/
noncomputable def sigmaA {r : Fin n → ℕ} (a : ∀ i : Fin n, Fin (r i) ↪ F) :
    gridMonomials r → Fin n → F :=
  fun e => sigmaGrid a (phiEquiv r e)

/-- The grid-vanishing univariate polynomial `∏_{j=0}^{r_i - 1} (X_i - a_{i, j})`. -/
private noncomputable def coordVanishPoly {r : Fin n → ℕ} (a : ∀ i : Fin n, Fin (r i) ↪ F)
    (i : Fin n) : MvPolynomial (Fin n) F :=
  ∏ j : Fin (r i), (X i - C (a i j))

/-- The triangular vanishing polynomial `∏_i ∏_{j < x_i} (X_i - a_{i, j})` associated with a grid
point `x : GridFin r`. -/
private noncomputable def pointVanishPoly {r : Fin n → ℕ} (a : ∀ i : Fin n, Fin (r i) ↪ F)
    (x : GridFin r) : MvPolynomial (Fin n) F :=
  ∏ i : Fin n, ∏ j : Fin (x i).val, (X i - C (a i ⟨j.val, lt_trans j.isLt (x i).isLt⟩))

private theorem monic_X_sub_C (m : MonomialOrder (Fin n)) (i : Fin n) (c : F) :
    m.Monic (X i - C c : MvPolynomial (Fin n) F) ∧
      m.degree (X i - C c : MvPolynomial (Fin n) F) = Finsupp.single i 1 := by
  have hlt : m.degree (C c : MvPolynomial (Fin n) F) ≺[m]
      m.degree (X i : MvPolynomial (Fin n) F) := by
    rw [m.degree_X]
    have hC : m.degree (C c : MvPolynomial (Fin n) F) = 0 := by
      classical
      rw [← MvPolynomial.monomial_zero', m.degree_monomial]
      split_ifs <;> rfl
    rw [hC]
    exact m.toSyn_strictMono
      (lt_iff_le_and_ne.mpr ⟨bot_le, (Finsupp.single_ne_zero.mpr Nat.one_ne_zero).symm⟩)
  have hdeg : m.degree (X i - C c : MvPolynomial (Fin n) F) = Finsupp.single i 1 := by
    rw [m.degree_sub_of_lt hlt, m.degree_X]
  refine ⟨?_, hdeg⟩
  rw [MonomialOrder.Monic, m.leadingCoeff_sub_of_lt hlt, m.leadingCoeff_X]

private theorem monic_and_degree_coordVanishPoly (m : MonomialOrder (Fin n)) {r : Fin n → ℕ}
    (a : ∀ i : Fin n, Fin (r i) ↪ F) (i : Fin n) :
    m.Monic (coordVanishPoly a i) ∧ m.degree (coordVanishPoly a i) = Finsupp.single i (r i) := by
  have hmon : m.Monic (coordVanishPoly a i) := by
    rw [coordVanishPoly]
    exact MonomialOrder.Monic.prod (fun j _ => (monic_X_sub_C m i (a i j)).1)
  refine ⟨hmon, ?_⟩
  rw [coordVanishPoly, m.degree_prod_of_mem_nonZeroDivisors]
  · simp_rw [(monic_X_sub_C m i _).2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finsupp.smul_single, smul_eq_mul,
      mul_one]
  · intro j _
    rw [(monic_X_sub_C m i (a i j)).1.leadingCoeff_eq_one]
    exact one_mem (nonZeroDivisors F)

private theorem monic_and_degree_pointVanishPoly (m : MonomialOrder (Fin n)) {r : Fin n → ℕ}
    (a : ∀ i : Fin n, Fin (r i) ↪ F) (x : GridFin r) :
    m.Monic (pointVanishPoly a x) ∧
      m.degree (pointVanishPoly a x) = ((phiEquiv r).symm x).1 := by
  have hinner : ∀ i : Fin n,
      m.Monic (∏ j : Fin (x i).val, (X i - C (a i ⟨j.val, lt_trans j.isLt (x i).isLt⟩))) ∧
        m.degree (∏ j : Fin (x i).val, (X i - C (a i ⟨j.val, lt_trans j.isLt (x i).isLt⟩))) =
          Finsupp.single i (x i).val := by
    intro i
    refine ⟨MonomialOrder.Monic.prod (fun j _ => (monic_X_sub_C m i _).1), ?_⟩
    rw [m.degree_prod_of_mem_nonZeroDivisors]
    · simp_rw [(monic_X_sub_C m i _).2]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finsupp.smul_single, smul_eq_mul,
        mul_one]
    · intro j _
      rw [(monic_X_sub_C m i _).1.leadingCoeff_eq_one]
      exact one_mem (nonZeroDivisors F)
  have hmon : m.Monic (pointVanishPoly a x) :=
    MonomialOrder.Monic.prod (fun i _ => (hinner i).1)
  refine ⟨hmon, ?_⟩
  rw [pointVanishPoly, m.degree_prod_of_mem_nonZeroDivisors]
  · simp_rw [(hinner _).2]
    ext k
    change (Finsupp.applyAddHom k) (∑ i : Fin n, Finsupp.single i (x i).val) =
      ((phiEquiv r).symm x).1 k
    rw [map_sum]
    simp [phiEquiv, Finsupp.single_apply]
  · intro i _
    rw [(hinner i).1.leadingCoeff_eq_one]
    exact one_mem (nonZeroDivisors F)

private theorem eval_coordVanishPoly_eq_zero_iff {r : Fin n → ℕ} (a : ∀ i : Fin n, Fin (r i) ↪ F)
    (i : Fin n) (x : Fin n → F) :
    MvPolynomial.eval x (coordVanishPoly a i) = 0 ↔ ∃ j : Fin (r i), x i = a i j := by
  rw [coordVanishPoly, map_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

private theorem eval_pointVanishPoly_sigmaGrid_eq_zero {r : Fin n → ℕ}
    (a : ∀ i : Fin n, Fin (r i) ↪ F) {x y : GridFin r} (h : ∃ i : Fin n, (x i).val < (y i).val) :
    MvPolynomial.eval (sigmaGrid a x) (pointVanishPoly a y) = 0 := by
  obtain ⟨i, hi⟩ := h
  rw [pointVanishPoly, map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨(x i).val, hi⟩ : Fin (y i).val)) ?_
  rw [map_sub, eval_X, eval_C]
  exact sub_self _

/-- **Lemma 3.1** (`lem:realizable`): for every down-closed subset `T ⊆ GridFin r` and every
monomial order `m`, the standard monomials of `σ_A(T)` equal `φ⁻¹(T)`. -/
theorem stdMonomials_sigmaGrid (m : MonomialOrder (Fin n)) {r : Fin n → ℕ}
    (a : ∀ i : Fin n, Fin (r i) ↪ F) {T : Finset (GridFin r)} (hT : IsDownClosed T) :
    stdMonomials m ((T.map (sigmaGrid a) : Finset (Fin n → F)) : Set (Fin n → F)) =
      (fun x : GridFin r => ((phiEquiv r).symm x).1) '' (T : Set (GridFin r)) := by
  classical
  let Tmon : Set (Fin n →₀ ℕ) :=
    (fun x : GridFin r => ((phiEquiv r).symm x).1) '' (T : Set (GridFin r))
  let gens : Set (MvPolynomial (Fin n) F) :=
    (pointVanishPoly a '' {y : GridFin r | y ∉ T}) ∪ Set.range (coordVanishPoly a)
  let I : Ideal (MvPolynomial (Fin n) F) := Ideal.span gens
  have hS_sub_grid : zeroLocus I ⊆ (finiteGrid a : Set (Fin n → F)) := by
    intro v hv
    have hcoord : ∀ i : Fin n, ∃ j : Fin (r i), v i = a i j := fun i =>
      (eval_coordVanishPoly_eq_zero_iff a i v).mp
        ((mem_zeroLocus.mp hv) (coordVanishPoly a i) (Ideal.subset_span (Or.inr ⟨i, rfl⟩)))
    choose x hx using hcoord
    rw [Finset.mem_coe, finiteGrid, Finset.mem_map]
    exact ⟨x, Finset.mem_univ x, funext fun i => (hx i).symm⟩
  let S : Finset (Fin n → F) := (finiteGrid a).filter fun v => v ∈ zeroLocus I
  have hS_coe : (S : Set (Fin n → F)) = zeroLocus I := by
    ext v
    simp only [S, Finset.mem_coe, Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hv => Finset.mem_coe.mp (hS_sub_grid hv)
  have hI_sub : I ≤ vanishingIdeal (S : Set (Fin n → F)) := by
    intro f hf
    rw [mem_vanishingIdeal]
    intro v hv
    exact (mem_zeroLocus.mp (hS_coe ▸ hv)) f hf
  -- Step 1: `SM(S) ⊆ Tmon`
  have hSM_sub : stdMonomials m (S : Set (Fin n → F)) ⊆ Tmon := by
    intro e he
    rw [stdMonomials_eq] at he
    have he_grid : ∀ i : Fin n, e i < r i := by
      intro i
      by_contra hge
      rw [not_lt] at hge
      have hg_mem : coordVanishPoly a i ∈ vanishingIdeal (S : Set (Fin n → F)) :=
        hI_sub (Ideal.subset_span (Or.inr ⟨i, rfl⟩))
      have hg_mon := monic_and_degree_coordVanishPoly m a i
      have hle : m.degree (coordVanishPoly a i) ≤ e := by
        rw [hg_mon.2]
        intro k
        by_cases hk : k = i
        · subst hk; simp [hge]
        · simp [hk]
      exact (MonomialOrder.mem_standardMonomials_iff.mp he) _ hg_mem hg_mon.1.ne_zero hle
    let y : GridFin r := phiEquiv r ⟨e, he_grid⟩
    have hyT : y ∈ T := by
      by_contra hnot
      have hp_mem : pointVanishPoly a y ∈ vanishingIdeal (S : Set (Fin n → F)) :=
        hI_sub (Ideal.subset_span (Or.inl ⟨y, hnot, rfl⟩))
      have hp_mon := monic_and_degree_pointVanishPoly m a y
      have hdeg_eq : m.degree (pointVanishPoly a y) = e := by
        rw [hp_mon.2]
        exact congrArg Subtype.val ((phiEquiv r).symm_apply_apply ⟨e, he_grid⟩)
      exact (MonomialOrder.mem_standardMonomials_iff.mp he) _ hp_mem hp_mon.1.ne_zero
        (le_of_eq hdeg_eq)
    refine ⟨y, hyT, ?_⟩
    exact congrArg Subtype.val ((phiEquiv r).symm_apply_apply ⟨e, he_grid⟩)
  -- Step 2: `σ_A(T) ⊆ S`
  have hImg_sub : T.map (sigmaGrid a) ⊆ S := by
    intro v hv
    rw [Finset.mem_map] at hv
    obtain ⟨x, hxT, rfl⟩ := hv
    have hv_zero : sigmaGrid a x ∈ zeroLocus I := by
      rw [mem_zeroLocus]
      intro f hf
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ => by simp [h₁, h₂])
        (fun c _ _ h₁ => by simp [h₁]) hf
      rintro g (⟨y, hyNot, rfl⟩ | ⟨i, rfl⟩)
      · have hnotle : ¬ y ≤ x := fun hle => hyNot (isDownClosed_iff.mp hT hle hxT)
        have hex : ∃ i : Fin n, (x i).val < (y i).val := by
          by_contra hall
          push Not at hall
          exact hnotle fun i => Fin.le_def.mpr (hall i)
        exact eval_pointVanishPoly_sigmaGrid_eq_zero a hex
      · exact (eval_coordVanishPoly_eq_zero_iff a i (sigmaGrid a x)).mpr ⟨x i, rfl⟩
    exact Finset.mem_coe.mp (hS_coe.symm ▸ hv_zero)
  -- Step 3: Cardinality squeeze gives `S = σ_A(T)` and `SM(S) = Tmon`
  have hTmon_card : Nat.card Tmon = T.card := by
    have hinj : Function.Injective (fun x : GridFin r => ((phiEquiv r).symm x).1) :=
      fun x y h => (phiEquiv r).symm.injective (Subtype.ext h)
    rw [Nat.card_coe_set_eq, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  have hTmon_fin : Tmon.Finite := T.finite_toSet.image _
  have hle_SM : Nat.card (stdMonomials m (S : Set (Fin n → F))) ≤ T.card := by
    rw [← hTmon_card, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard hSM_sub hTmon_fin
  have hle_S : T.card ≤ S.card := by
    have h := Finset.card_le_card hImg_sub
    rwa [Finset.card_map] at h
  have hcard_eq : S.card = T.card := by
    have hSM_eq := card_stdMonomials_eq m S
    omega
  have hImg_eq_S : T.map (sigmaGrid a) = S :=
    Finset.eq_of_subset_of_card_le hImg_sub (by rw [Finset.card_map, hcard_eq])
  have hSM_eq_Tmon : stdMonomials m (S : Set (Fin n → F)) = Tmon := by
    have hSM_card : (stdMonomials m (S : Set (Fin n → F))).ncard = Tmon.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, card_stdMonomials_eq, hcard_eq,
        hTmon_card]
    exact Set.eq_of_subset_of_ncard_le hSM_sub hSM_card.ge hTmon_fin
  rw [hImg_eq_S, hSM_eq_Tmon]

/-- **Lemma 3.5** (`lem:A-to-F`): for a down-closed subset `T ⊆ GridFin r`, the affine Hilbert
function of `σ_A(T)` at degree `d` equals `|T_{≤ d}|`. -/
theorem hilbertFunc_sigmaGrid {r : Fin n → ℕ} (a : ∀ i : Fin n, Fin (r i) ↪ F)
    {T : Finset (GridFin r)} (hT : IsDownClosed T) (d : ℕ) :
    hilbertFunc ((T.map (sigmaGrid a) : Finset (Fin n → F)) : Set (Fin n → F)) d =
      (weightLe T d).card := by
  classical
  let m := MonomialOrder.degLex (σ := Fin n)
  rw [hilbertFunc_eq_card_stdMonomialsLe isDegreeCompatible_degLex (T.map (sigmaGrid a)) d]
  have hSM := stdMonomials_sigmaGrid m a hT
  have hset : stdMonomialsLe m ((T.map (sigmaGrid a) : Finset (Fin n → F)) : Set (Fin n → F)) d =
      (fun x : GridFin r => ((phiEquiv r).symm x).1) '' (weightLe T d : Set (GridFin r)) := by
    ext e
    simp only [mem_stdMonomialsLe, hSM, Set.mem_image, Finset.mem_coe, mem_weightLe]
    constructor
    · rintro ⟨⟨x, hxT, rfl⟩, hdeg⟩
      refine ⟨x, ⟨hxT, ?_⟩, rfl⟩
      have hdeg_eq : ((phiEquiv r).symm x).1.degree = gridWeight x := by
        rw [finsupp_degree_eq_sum, gridWeight_eq_sum]; simp [phiEquiv]
      exact hdeg_eq ▸ hdeg
    · rintro ⟨x, ⟨hxT, hwt⟩, rfl⟩
      refine ⟨⟨x, hxT, rfl⟩, ?_⟩
      have hdeg_eq : ((phiEquiv r).symm x).1.degree = gridWeight x := by
        rw [finsupp_degree_eq_sum, gridWeight_eq_sum]; simp [phiEquiv]
      exact hdeg_eq.symm ▸ hwt
  have hinj : Function.Injective (fun x : GridFin r => ((phiEquiv r).symm x).1) :=
    fun x y h => (phiEquiv r).symm.injective (Subtype.ext h)
  rw [hset, Nat.card_coe_set_eq, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]

/-- Standard monomials of any subset `S` of a finite grid `A` lie inside `ℳ` and are down-closed. -/
theorem stdMonomials_subset_gridMonomials (m : MonomialOrder (Fin n)) {r : Fin n → ℕ}
    (a : ∀ i : Fin n, Fin (r i) ↪ F) {S : Finset (Fin n → F)} (hSA : S ⊆ finiteGrid a) :
    stdMonomials m (S : Set (Fin n → F)) ⊆ gridMonomials r := by
  intro e he i
  rw [stdMonomials_eq] at he
  by_contra hge
  rw [not_lt] at hge
  have hg_mem : coordVanishPoly a i ∈ vanishingIdeal (S : Set (Fin n → F)) := by
    rw [mem_vanishingIdeal]
    intro v hv
    have hvA : v ∈ finiteGrid a := hSA hv
    rw [finiteGrid, Finset.mem_map] at hvA
    obtain ⟨x, _, rfl⟩ := hvA
    exact (eval_coordVanishPoly_eq_zero_iff a i (sigmaGrid a x)).mpr ⟨x i, rfl⟩
  have hg_mon := monic_and_degree_coordVanishPoly m a i
  have hle : m.degree (coordVanishPoly a i) ≤ e := by
    rw [hg_mon.2]
    intro k
    by_cases hk : k = i
    · subst hk; simp [hge]
    · simp [hk]
  exact (MonomialOrder.mem_standardMonomials_iff.mp he) _ hg_mem hg_mon.1.ne_zero hle

/-- Standard monomials of any ideal are down-closed under divisibility. -/
theorem isMonomialDownClosed_stdMonomials (m : MonomialOrder (Fin n)) (S : Set (Fin n → F)) :
    IsMonomialDownClosed (stdMonomials m S) := by
  rw [isMonomialDownClosed_iff]
  intro e' e hle he
  rw [stdMonomials_eq, MonomialOrder.mem_standardMonomials_iff] at he ⊢
  intro p hp hp0 hp_le
  exact he p hp hp0 (hp_le.trans hle)

/-- Every subset `S ⊆ A` of a finite grid satisfies `h_S(d, F) ≥ ℋ_F(d, |S|)`. -/
theorem minDownClosedWeightLe_le_hilbertFunc {r : Fin n → ℕ} (a : ∀ i : Fin n, Fin (r i) ↪ F)
    {S : Finset (Fin n → F)} (hSA : S ⊆ finiteGrid a) (d : ℕ) :
    minDownClosedWeightLe r d S.card ≤ hilbertFunc (S : Set (Fin n → F)) d := by
  classical
  let m := MonomialOrder.degLex (σ := Fin n)
  let T : Finset (GridFin r) :=
    Finset.univ.filter fun x => ((phiEquiv r).symm x).1 ∈ stdMonomials m (S : Set (Fin n → F))
  have hT_down : IsDownClosed T := by
    rw [isDownClosed_iff]
    intro x y hxy hy
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨Finset.mem_univ _,
      isMonomialDownClosed_iff.mp (isMonomialDownClosed_stdMonomials m _) ?_ hy.2⟩
    intro i
    simpa [phiEquiv] using hxy i
  have hT_card : T.card = S.card := by
    have hbij : ((fun x : GridFin r => ((phiEquiv r).symm x).1) '' (T : Set (GridFin r))) =
        stdMonomials m (S : Set (Fin n → F)) := by
      ext e
      simp only [Set.mem_image, Finset.mem_coe, T, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro he
        have heM := stdMonomials_subset_gridMonomials m a hSA he
        refine ⟨phiEquiv r ⟨e, heM⟩, ?_, ?_⟩
        · simpa using he
        · exact congrArg Subtype.val ((phiEquiv r).symm_apply_apply ⟨e, heM⟩)
    have hinj : Function.Injective (fun x : GridFin r => ((phiEquiv r).symm x).1) :=
      fun x y h => (phiEquiv r).symm.injective (Subtype.ext h)
    rw [← card_stdMonomials_eq m S, ← hbij, Nat.card_coe_set_eq,
      Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  have hT_wt : (weightLe T d).card = hilbertFunc (S : Set (Fin n → F)) d := by
    rw [hilbertFunc_eq_card_stdMonomialsLe isDegreeCompatible_degLex S d]
    have hbij :
        ((fun x : GridFin r => ((phiEquiv r).symm x).1) '' (weightLe T d : Set (GridFin r))) =
          stdMonomialsLe m (S : Set (Fin n → F)) d := by
      ext e
      simp only [Set.mem_image, Finset.mem_coe, mem_weightLe, T, Finset.mem_filter, Finset.mem_univ,
        true_and, mem_stdMonomialsLe]
      constructor
      · rintro ⟨x, ⟨hx, hwt⟩, rfl⟩
        have hdeg_eq : ((phiEquiv r).symm x).1.degree = gridWeight x := by
          rw [finsupp_degree_eq_sum, gridWeight_eq_sum]; simp [phiEquiv]
        exact ⟨hx, hdeg_eq.symm ▸ hwt⟩
      · rintro ⟨he, hdeg⟩
        have heM := stdMonomials_subset_gridMonomials m a hSA he
        have hval : ((phiEquiv r).symm (phiEquiv r ⟨e, heM⟩)).1 = e :=
          congrArg Subtype.val ((phiEquiv r).symm_apply_apply ⟨e, heM⟩)
        refine ⟨phiEquiv r ⟨e, heM⟩, ⟨hval.symm ▸ he, ?_⟩, hval⟩
        have hdeg_eq : ((phiEquiv r).symm (phiEquiv r ⟨e, heM⟩)).1.degree =
            gridWeight (phiEquiv r ⟨e, heM⟩) := by
          rw [finsupp_degree_eq_sum, gridWeight_eq_sum]; simp [phiEquiv]
        exact (hval ▸ hdeg_eq) ▸ hdeg
    have hinj : Function.Injective (fun x : GridFin r => ((phiEquiv r).symm x).1) :=
      fun x y h => (phiEquiv r).symm.injective (Subtype.ext h)
    rw [← hbij, Nat.card_coe_set_eq, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  rw [minDownClosedWeightLe_eq_sInf]
  exact Nat.sInf_le ⟨T, hT_down, hT_card, hT_wt⟩

/-- **Corollary 3.3 / Theorem 1.2** (`cor:characterization` / `prop:hilbert`): the minimum affine
Hilbert function of a size-`k` subset of a finite grid `A = ∏ A_i` equals `ℋ_F(d, k)`. -/
theorem min_hilbertFunc_eq_minDownClosedWeightLe {r : Fin n → ℕ}
    (a : ∀ i : Fin n, Fin (r i) ↪ F) {k : ℕ} (hk : k ≤ (finiteGrid a).card) (d : ℕ) :
    sInf {m : ℕ | ∃ S : Finset (Fin n → F), S ⊆ finiteGrid a ∧ S.card = k ∧
        hilbertFunc (S : Set (Fin n → F)) d = m} =
      minDownClosedWeightLe r d k := by
  have hk' : k ≤ Fintype.card (GridFin r) := by
    simpa [finiteGrid] using hk
  have hnonempty_down : {m : ℕ | ∃ T : Finset (GridFin r), IsDownClosed T ∧ T.card = k ∧
      (weightLe T d).card = m}.Nonempty :=
    ⟨(weightLe (lexInit r k) d).card, lexInit r k, isDownClosed_lexInit r k,
      card_lexInit r hk', rfl⟩
  have hnonempty_grid : {m : ℕ | ∃ S : Finset (Fin n → F), S ⊆ finiteGrid a ∧ S.card = k ∧
      hilbertFunc (S : Set (Fin n → F)) d = m}.Nonempty := by
    refine ⟨(weightLe (lexInit r k) d).card, (lexInit r k).map (sigmaGrid a), ?_, ?_, ?_⟩
    · intro v hv
      rw [Finset.mem_map] at hv
      obtain ⟨x, _, rfl⟩ := hv
      exact Finset.mem_map.mpr ⟨x, Finset.mem_univ x, rfl⟩
    · rw [Finset.card_map, card_lexInit r hk']
    · exact hilbertFunc_sigmaGrid a (isDownClosed_lexInit r k) d
  apply le_antisymm
  · obtain ⟨T, hT_down, hT_card, hT_wt⟩ := Nat.sInf_mem hnonempty_down
    rw [minDownClosedWeightLe_eq_sInf, ← hT_wt]
    refine Nat.sInf_le ⟨T.map (sigmaGrid a), ?_, ?_, ?_⟩
    · intro v hv
      rw [Finset.mem_map] at hv
      obtain ⟨x, _, rfl⟩ := hv
      exact Finset.mem_map.mpr ⟨x, Finset.mem_univ x, rfl⟩
    · rw [Finset.card_map, hT_card]
    · exact hilbertFunc_sigmaGrid a hT_down d
  · obtain ⟨S, hSA, hSk, hSh⟩ := Nat.sInf_mem hnonempty_grid
    rw [← hSh, ← hSk]
    exact minDownClosedWeightLe_le_hilbertFunc a hSA d

/-- **Lemma 3.2** (`lem:minimum-of-hilbert`): the minimum affine Hilbert function of a size-`k`
subset of `A` equals the minimum number of degree-`≤ d` monomials in a down-closed subset of `ℳ`
of size `k`. -/
theorem min_hilbertFunc_eq_min_monomials {r : Fin n → ℕ}
    (a : ∀ i : Fin n, Fin (r i) ↪ F) {k : ℕ} (hk : k ≤ (finiteGrid a).card) (d : ℕ) :
    sInf {m : ℕ | ∃ S : Finset (Fin n → F), S ⊆ finiteGrid a ∧ S.card = k ∧
        hilbertFunc (S : Set (Fin n → F)) d = m} =
      sInf {m : ℕ | ∃ T : Finset (Fin n →₀ ℕ), (T : Set (Fin n →₀ ℕ)) ⊆ gridMonomials r ∧
        IsMonomialDownClosed (T : Set (Fin n →₀ ℕ)) ∧ T.card = k ∧
        (T.filter fun e => e.degree ≤ d).card = m} := by
  classical
  rw [min_hilbertFunc_eq_minDownClosedWeightLe a hk d, minDownClosedWeightLe_eq_sInf]
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨T, hT_down, hT_card, hT_wt⟩
    let emb : GridFin r ↪ (Fin n →₀ ℕ) :=
      ⟨fun x => ((phiEquiv r).symm x).1,
        fun x y h => (phiEquiv r).symm.injective (Subtype.ext h)⟩
    refine ⟨T.map emb, ?_, ?_, by rw [Finset.card_map, hT_card], ?_⟩
    · intro e he
      rw [Finset.mem_coe, Finset.mem_map] at he
      obtain ⟨x, _, rfl⟩ := he
      exact ((phiEquiv r).symm x).2
    · rw [isMonomialDownClosed_iff]
      intro e' e hle he
      rw [Finset.mem_coe, Finset.mem_map] at he ⊢
      obtain ⟨x, hxT, rfl⟩ := he
      have he'M : e' ∈ gridMonomials r := fun i =>
        lt_of_le_of_lt (hle i) (((phiEquiv r).symm x).2 i)
      refine ⟨phiEquiv r ⟨e', he'M⟩, isDownClosed_iff.mp hT_down (fun i => ?_) hxT, ?_⟩
      · exact Fin.le_def.mpr (by simpa [emb, phiEquiv] using hle i)
      · exact congrArg Subtype.val ((phiEquiv r).symm_apply_apply ⟨e', he'M⟩)
    · rw [← hT_wt]
      refine Finset.card_bij
        (fun e he => phiEquiv r ⟨e, by
          obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp he).1
          exact ((phiEquiv r).symm x).2⟩) ?_ ?_ ?_
      · intro e he
        have he' := Finset.mem_filter.mp he
        obtain ⟨x, hxT, rfl⟩ := Finset.mem_map.mp he'.1
        rw [mem_weightLe]
        have hphi : phiEquiv r ⟨emb x, ((phiEquiv r).symm x).2⟩ = x :=
          (phiEquiv r).apply_symm_apply x
        rw [hphi]
        refine ⟨hxT, ?_⟩
        have hdeg_eq : (emb x).degree = gridWeight x := by
          rw [finsupp_degree_eq_sum, gridWeight_eq_sum]; simp [emb, phiEquiv]
        exact hdeg_eq ▸ he'.2
      · intro e₁ he₁ e₂ he₂ h
        exact congrArg Subtype.val ((phiEquiv r).injective h)
      · intro x hx
        rw [mem_weightLe] at hx
        have hdeg_eq : (emb x).degree = gridWeight x := by
          rw [finsupp_degree_eq_sum, gridWeight_eq_sum]; simp [emb, phiEquiv]
        refine ⟨emb x, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨x, hx.1, rfl⟩,
          hdeg_eq.symm ▸ hx.2⟩, (phiEquiv r).apply_symm_apply x⟩
  · rintro ⟨T, hTM, hT_down, hT_card, hT_wt⟩
    let T' : Finset (GridFin r) :=
      Finset.univ.filter fun x => ((phiEquiv r).symm x).1 ∈ T
    refine ⟨T', ?_, ?_, ?_⟩
    · rw [isDownClosed_iff]
      intro x y hxy hy
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_univ _, isMonomialDownClosed_iff.mp hT_down (fun i => ?_) hy.2⟩
      simpa [phiEquiv] using hxy i
    · rw [← hT_card]
      refine Finset.card_bij (fun x _ => ((phiEquiv r).symm x).1) ?_ ?_ ?_
      · intro x hx; exact (Finset.mem_filter.mp hx).2
      · intro x _ y _ h; exact (phiEquiv r).symm.injective (Subtype.ext h)
      · intro e he
        have heM : e ∈ gridMonomials r := hTM he
        have hval : ((phiEquiv r).symm (phiEquiv r ⟨e, heM⟩)).1 = e :=
          congrArg Subtype.val ((phiEquiv r).symm_apply_apply ⟨e, heM⟩)
        exact ⟨phiEquiv r ⟨e, heM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval.symm ▸ he⟩, hval⟩
    · rw [← hT_wt]
      refine Finset.card_bij (fun x _ => ((phiEquiv r).symm x).1) ?_ ?_ ?_
      · intro x hx
        rw [mem_weightLe] at hx
        have hdeg_eq : ((phiEquiv r).symm x).1.degree = gridWeight x := by
          rw [finsupp_degree_eq_sum, gridWeight_eq_sum]; simp [phiEquiv]
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx.1).2, hdeg_eq.symm ▸ hx.2⟩
      · intro x _ y _ h; exact (phiEquiv r).symm.injective (Subtype.ext h)
      · intro e he
        have he' := Finset.mem_filter.mp he
        have heM : e ∈ gridMonomials r := hTM he'.1
        have hval : ((phiEquiv r).symm (phiEquiv r ⟨e, heM⟩)).1 = e :=
          congrArg Subtype.val ((phiEquiv r).symm_apply_apply ⟨e, heM⟩)
        have hdeg_eq : ((phiEquiv r).symm (phiEquiv r ⟨e, heM⟩)).1.degree =
            gridWeight (phiEquiv r ⟨e, heM⟩) := by
          rw [finsupp_degree_eq_sum, gridWeight_eq_sum]; simp [phiEquiv]
        refine ⟨phiEquiv r ⟨e, heM⟩, mem_weightLe.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hval.symm ▸ he'.1⟩, (hval ▸ hdeg_eq) ▸ he'.2⟩, hval⟩

omit [Field F] in
/-- Membership characterization of `finiteGrid a`. -/
theorem mem_finiteGrid {r : Fin n → ℕ} (a : ∀ i : Fin n, Fin (r i) ↪ F) (v : Fin n → F) :
    v ∈ finiteGrid a ↔ ∃ x : GridFin r, (fun i => a i (x i)) = v := by
  simp [finiteGrid, sigmaGrid]
  rfl

/-- **Corollary 3.4** (`cor:hH`): for any finite field `F` of size `q` and any `S ⊆ F^n` of size
`k`, `h_S(d, F) ≥ ℋ_q^n(d, k)`. -/
theorem hilbertFunc_ge_minCubeWeightLe [Fintype F] (S : Finset (Fin n → F)) (d : ℕ) :
    minCubeWeightLe n (Fintype.card F) d S.card ≤ hilbertFunc (S : Set (Fin n → F)) d := by
  let eF : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
  let a : ∀ _ : Fin n, Fin (Fintype.card F) ↪ F := fun _ => eF.toEmbedding
  have hSA : S ⊆ finiteGrid a := by
    intro v _
    rw [finiteGrid, Finset.mem_map]
    exact ⟨fun i => eF.symm (v i), Finset.mem_univ _, funext fun i => by simp [sigmaGrid, a]⟩
  exact minDownClosedWeightLe_le_hilbertFunc a hSA d

end FiniteGrid

end Papers.arxiv_2405_10277
