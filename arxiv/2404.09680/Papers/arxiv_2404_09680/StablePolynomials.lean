module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohabat Tarkeshian, "On the geometry of
   exponential random graphs and applications", arXiv:2404.09680,
   https://arxiv.org/abs/2404.09680. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09680.Defs
public import PaperLib.Analysis.Complex.HalfPlaneStability.Preservers
public import PaperLib.Analysis.Complex.HalfPlaneStability.Rayleigh
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Stable Polynomials, Bernoulli Graph Distributions, and the Rayleigh Characterization

This module formalizes Section 3
(`\label{sec:at_the_intersection_of_probability_and_geometry}`, lines 188–252) of Mohabat
Tarkeshian, *On the geometry of exponential random graphs and applications* (`arXiv:2404.09680`):

- **Definition 3.1**: Algebraic and analytic properties of generating polynomials `g_P(x)` of
  probability distributions on `P(E)` (multiaffinity, total degree bound, nonnegativity of
  coefficients, and recovery of `P(∅)`, `P({i})`, `P({i, j})` via partial derivatives at `0`).
- **Definition 3.2 & Example 3.3**: The Bernoulli product distribution on `P(E)` and the
  factorization `g_B(x) = ∏_{e ∈ E} (p_e x_e + (1 - p_e))` of its generating polynomial.
- **Definition 3.4 & Proposition 3.5**: Stable and
  real-stable polynomials, and the Brändén--Wagner theorem characterizing real stability of
  multiaffine polynomials by the global Rayleigh negative-dependence inequality
  `∂g/∂x_i(x) ∂g/∂x_j(x) - ∂²g/(∂x_i ∂x_j)(x) g(x) ≥ 0`.
- **Definition 3.6 & Proposition 3.7**: Strongly
  Rayleigh probability distributions and the proof that every Bernoulli product distribution on
  `P(E)` is strongly Rayleigh.
-/

public section

namespace Papers.arxiv_2404_09680

open Finset MvPolynomial ProbabilityTheory

/-! ### 1. Generating Polynomial Properties (Definition 3.1, lines 193–199) -/

section GeneratingPolyProps

variable {E : Type*}

private lemma setMonomial_eq_prod (S : Finset E) : setMonomial S = ∏ e ∈ S, X e := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [setMonomial_empty, prod_empty]
  | insert e S he ih => rw [setMonomial_insert he, prod_insert he, ih]

@[simp]
theorem eval_setMonomial (S : Finset E) (x : E → ℝ) :
    eval x (setMonomial S) = ∏ e ∈ S, x e := by
  rw [setMonomial_eq_prod]; simp [map_prod]

@[simp]
theorem aeval_setMonomial {A : Type*} [CommSemiring A] [Algebra ℝ A]
    (S : Finset E) (z : E → A) : aeval z (setMonomial S) = ∏ e ∈ S, z e := by
  rw [setMonomial_eq_prod]; simp [map_prod]

theorem eval_generatingPoly [Fintype E] (P : Finset E → ℝ) (x : E → ℝ) :
    eval x (generatingPoly P) = ∑ S : Finset E, P S * ∏ e ∈ S, x e := by
  rw [generatingPoly_def]; simp [map_sum, eval_setMonomial]

theorem eval_one_generatingPoly [Fintype E] {P : Finset E → ℝ} (hP : IsProbDist P) :
    eval (fun _ ↦ 1) (generatingPoly P) = 1 := by
  rw [eval_generatingPoly]; simp [hP.sum_eq_one]

theorem generatingPoly_ne_zero [Fintype E] {P : Finset E → ℝ} (hP : IsProbDist P) :
    generatingPoly P ≠ 0 := fun h0 ↦
  zero_ne_one (by have h1 := eval_one_generatingPoly hP; rwa [h0, map_zero] at h1)

theorem setMonomial_eq_monomial (S : Finset E) :
    setMonomial S = monomial (∑ e ∈ S, Finsupp.single e 1) (1 : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [setMonomial_empty, sum_empty]; rfl
  | insert e S he ih =>
    rw [setMonomial_insert he, sum_insert he, ih, X, monomial_mul_monomial, one_mul]

private lemma sum_single_one_apply [DecidableEq E] (S : Finset E) (e : E) :
    (∑ i ∈ S, Finsupp.single i (1 : ℕ)) e = if e ∈ S then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [sum_insert ha, Finsupp.add_apply, Finsupp.single_apply, ih]
    by_cases hea : a = e
    · subst hea; simp [ha]
    · simp [hea, Ne.symm hea]

theorem degreeOf_setMonomial_le_one (S : Finset E) (e : E) :
    (setMonomial S).degreeOf e ≤ 1 := by
  classical
  rw [degreeOf_le_iff]
  intro m hm
  rw [setMonomial_eq_monomial, mem_support_iff, coeff_monomial] at hm
  split_ifs at hm with h
  · subst h; rw [sum_single_one_apply]; split_ifs <;> omega
  · exact absurd rfl hm

theorem isMultiaffine_generatingPoly [Fintype E] (P : Finset E → ℝ) :
    IsMultiaffine (generatingPoly P) := by
  classical
  rw [isMultiaffine_iff]
  intro e
  rw [degreeOf_le_iff]
  intro m hm
  obtain ⟨S, _, hSm⟩ := exists_ne_zero_of_sum_ne_zero
    (by rwa [generatingPoly_def, mem_support_iff, coeff_sum] at hm)
  rw [coeff_C_mul] at hSm
  exact (monomial_le_degreeOf e (mem_support_iff.mpr (right_ne_zero_of_mul hSm))).trans
    (degreeOf_setMonomial_le_one S e)

theorem totalDegree_le_of_isMultiaffine [Fintype E] {g : MvPolynomial E ℝ}
    (hg : IsMultiaffine g) : g.totalDegree ≤ Fintype.card E := by
  classical
  rw [totalDegree]
  refine Finset.sup_le fun m hm ↦ ?_
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  calc ∑ e : E, m e ≤ ∑ _e : E, 1 :=
        sum_le_sum fun e _ ↦ (monomial_le_degreeOf e hm).trans ((isMultiaffine_iff g).mp hg e)
    _ = Fintype.card E := by simp

theorem totalDegree_generatingPoly_le [Fintype E] (P : Finset E → ℝ) :
    (generatingPoly P).totalDegree ≤ Fintype.card E :=
  totalDegree_le_of_isMultiaffine (isMultiaffine_generatingPoly P)

theorem coeff_generatingPoly_nonneg [Fintype E] {P : Finset E → ℝ}
    (hP : ∀ S, 0 ≤ P S) (m : E →₀ ℕ) : 0 ≤ (generatingPoly P).coeff m := by
  classical
  rw [generatingPoly_def, coeff_sum]
  refine sum_nonneg fun S _ ↦ ?_
  rw [coeff_C_mul, setMonomial_eq_monomial, coeff_monomial]
  exact mul_nonneg (hP S) (by split_ifs <;> norm_num)

private lemma eval_zero_setMonomial [DecidableEq E] (S : Finset E) :
    eval 0 (setMonomial S) = if S = ∅ then 1 else 0 := by
  rw [eval_setMonomial]
  split_ifs with hS
  · subst hS; simp
  · obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr hS; exact prod_eq_zero he rfl

private lemma pderiv_setMonomial_of_notMem {i : E} {S : Finset E} (hi : i ∉ S) :
    pderiv i (setMonomial S) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [setMonomial_empty, ← C_1, pderiv_C]
  | insert e S he ih =>
    have hie : e ≠ i := fun h ↦ hi (h ▸ mem_insert_self e S)
    rw [setMonomial_insert he, pderiv_mul, pderiv_X_of_ne hie,
      ih (fun h ↦ hi (mem_insert_of_mem h))]
    simp

private lemma pderiv_setMonomial [DecidableEq E] (i : E) (S : Finset E) :
    pderiv i (setMonomial S) = if i ∈ S then setMonomial (S.erase i) else 0 := by
  split_ifs with hi
  · conv_lhs => rw [← insert_erase hi, setMonomial_insert (notMem_erase i S)]
    rw [pderiv_mul, pderiv_X_self, pderiv_setMonomial_of_notMem (notMem_erase i S)]; simp
  · exact pderiv_setMonomial_of_notMem hi

theorem eval_zero_generatingPoly [Fintype E] (P : Finset E → ℝ) :
    eval 0 (generatingPoly P) = P ∅ := by
  classical
  rw [generatingPoly_def, map_sum]
  have hcongr : ∀ S ∈ (univ : Finset (Finset E)),
      eval 0 (C (P S) * setMonomial S) = if S = ∅ then P ∅ else 0 := fun S _ ↦ by
    rw [map_mul, eval_C, eval_zero_setMonomial]
    split_ifs with hS <;> [subst hS; skip] <;> ring
  rw [sum_congr rfl hcongr, sum_ite_eq']; simp

theorem eval_zero_pderiv_generatingPoly [Fintype E] (P : Finset E → ℝ) (i : E) :
    eval 0 (pderiv i (generatingPoly P)) = P {i} := by
  classical
  rw [generatingPoly_def, map_sum, map_sum]
  have hcongr : ∀ S ∈ (univ : Finset (Finset E)),
      eval 0 (pderiv i (C (P S) * setMonomial S)) = if S = {i} then P {i} else 0 := fun S _ ↦ by
    rw [pderiv_C_mul, map_mul, eval_C, pderiv_setMonomial]
    by_cases hi : i ∈ S
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim, eval_zero_setMonomial]
      have her : S.erase i = ∅ ↔ S = {i} := by
        rw [erase_eq_empty_iff]
        exact ⟨fun h ↦ h.resolve_left (nonempty_iff_ne_empty.mp ⟨i, hi⟩), Or.inr⟩
      by_cases hSi : S = {i}
      · subst hSi; simp
      · simp [hSi, mt her.mp hSi]
    · have hSi : S ≠ {i} := fun h ↦ hi (h ▸ mem_singleton_self i)
      simp [hi, hSi]
  rw [sum_congr rfl hcongr, sum_ite_eq']; simp

theorem eval_zero_pderiv_pderiv_generatingPoly [Fintype E] [DecidableEq E]
    (P : Finset E → ℝ) {i j : E} (hij : i ≠ j) :
    eval 0 (pderiv i (pderiv j (generatingPoly P))) = P {i, j} := by
  rw [generatingPoly_def, map_sum, map_sum, map_sum]
  have hcongr : ∀ S ∈ (univ : Finset (Finset E)),
      eval 0 (pderiv i (pderiv j (C (P S) * setMonomial S))) =
        if S = {i, j} then P {i, j} else 0 := fun S _ ↦ by
    rw [pderiv_C_mul, pderiv_C_mul, map_mul, eval_C, pderiv_setMonomial]
    by_cases hj : j ∈ S
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hj).elim, pderiv_setMonomial]
      by_cases hi : i ∈ S.erase j
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim, eval_zero_setMonomial]
        have hiS : i ∈ S := mem_of_mem_erase hi
        have her : (S.erase j).erase i = ∅ ↔ S = {i, j} := by
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · ext k; simp only [mem_insert, mem_singleton]
            refine ⟨fun hk ↦ ?_, by rintro (rfl | rfl) <;> assumption⟩
            by_contra hnot; push Not at hnot
            exact notMem_empty k (h ▸ mem_erase.mpr ⟨hnot.1, mem_erase.mpr ⟨hnot.2, hk⟩⟩)
          · subst h; ext k
            simp only [mem_erase, mem_insert, mem_singleton, notMem_empty, iff_false]; tauto
        by_cases hSij : S = {i, j}
        · subst hSij
          rw [ite_eq_left_iff.mpr fun h ↦ (h (her.mpr rfl)).elim]; simp
        · simp [hSij, mt her.mp hSij]
      · have hSij : S ≠ {i, j} := fun h ↦
          hi (h ▸ mem_erase.mpr ⟨hij, mem_insert_self i {j}⟩)
        simp [hi, hSij]
    · have hSij : S ≠ {i, j} := fun h ↦
        hj (h ▸ mem_insert_of_mem (mem_singleton_self j))
      simp [hj, hSij]
  rw [sum_congr rfl hcongr, sum_ite_eq']; simp

end GeneratingPolyProps

/-! ### 2. Bernoulli Distribution & Example 3.3 -/

section BernoulliDistribution

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- **Example 3.3** (`\label{ex:bernoulligen}`, lines 206–216):
The generating polynomial of the Bernoulli distribution `B` on `P(E)` with edge probabilities
`(p_e)_{e ∈ E}` factors as `g_B(x) = ∏_{e ∈ E} (p_e x_e + (1 - p_e))`. -/
theorem generatingPoly_bernoulliGraphDist (p : E → ℝ) :
    generatingPoly (bernoulliGraphDist p) =
      ∏ e : E, (C (p e) * X e + C (1 - p e)) := by
  rw [generatingPoly_def, prod_add]
  have hpow : (univ : Finset E).powerset = (univ : Finset (Finset E)) := by ext S; simp
  rw [hpow]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [bernoulliGraphDist_apply, map_mul, map_prod, map_prod, prod_mul_distrib,
    setMonomial_eq_prod]
  ring

theorem isProbDist_bernoulliGraphDist {p : E → ℝ}
    (hp0 : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) :
    IsProbDist (bernoulliGraphDist p) := by
  rw [isProbDist_iff]
  refine ⟨fun S ↦ ?_, ?_⟩
  · rw [bernoulliGraphDist_apply]
    exact mul_nonneg (prod_nonneg fun e _ ↦ hp0 e)
      (prod_nonneg fun e _ ↦ sub_nonneg.mpr (hp1 e))
  · have hev := eval_generatingPoly (bernoulliGraphDist p) (fun _ ↦ 1)
    simp only [prod_const_one, mul_one] at hev
    rw [← hev, generatingPoly_bernoulliGraphDist, map_prod]
    exact prod_eq_one fun e _ ↦ by simp

end BernoulliDistribution

/-! ### 3. Stable Polynomials & Proposition 3.7 -/

section RealStableAndBernoulli

variable {E : Type*}

theorem isRealStable_iff_isStableComplex (g : MvPolynomial E ℝ) :
    g.IsRealStable ↔ IsStableComplex (g.map (algebraMap ℝ ℂ)) := by
  have h0 : g.map (algebraMap ℝ ℂ) = 0 ↔ g = 0 :=
    map_eq_zero_iff (MvPolynomial.map (algebraMap ℝ ℂ))
      (MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective)
  rw [MvPolynomial.isRealStable_iff, isStableComplex_iff, h0]
  refine or_congr Iff.rfl (forall_congr' fun z ↦ imp_congr_right fun _ ↦ ?_)
  rw [eval_map]; rfl

theorem isRealStable_iff_eq_zero_or_isHalfPlaneStable (g : MvPolynomial E ℝ) :
    g.IsRealStable ↔ g = 0 ∨ (g.map (algebraMap ℝ ℂ)).IsHalfPlaneStable := by
  have h0 : g.map (algebraMap ℝ ℂ) = 0 ↔ g = 0 :=
    map_eq_zero_iff (MvPolynomial.map (algebraMap ℝ ℂ))
      (MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective)
  rw [isRealStable_iff_isStableComplex, isStableComplex_iff, h0,
    MvPolynomial.isHalfPlaneStable_iff_forall]

theorem isRealStable_affine_factor (e : E) (a b : ℝ) :
    (C a * X e + C b : MvPolynomial E ℝ).IsRealStable := by
  by_cases ha : a = 0
  · subst ha; simp
  · refine (MvPolynomial.isRealStable_iff _).mpr (Or.inr fun z hz hzero ↦ ?_)
    have him : (aeval z (C a * X e + C b : MvPolynomial E ℝ)).im = a * (z e).im := by
      simp [Complex.add_im, Complex.mul_im]
    rw [hzero, Complex.zero_im] at him
    exact mul_ne_zero ha (hz e).ne' him.symm

/-- **Proposition 3.7** (`\label{prop:bern-SR}`, lines 244–250):
Every Bernoulli product distribution `B` on `P(E)` is strongly Rayleigh. -/
theorem isStronglyRayleigh_bernoulliGraphDist [Fintype E] [DecidableEq E] (p : E → ℝ) :
    IsStronglyRayleigh (bernoulliGraphDist p) := by
  rw [isStronglyRayleigh_iff, generatingPoly_bernoulliGraphDist]
  exact MvPolynomial.isRealStable_prod univ (fun e ↦ C (p e) * X e + C (1 - p e))
    fun e _ ↦ isRealStable_affine_factor e (p e) (1 - p e)

end RealStableAndBernoulli

/-! ### 4. Proposition 3.5: Rayleigh Characterization of Real Stability -/

section RayleighCharacterization

private def SatisfiesRayleigh {ι : Type*} (g : MvPolynomial ι ℝ) : Prop :=
  ∀ (x : ι → ℝ) (i j : ι), i ≠ j →
    eval x (pderiv i (pderiv j g)) * eval x g ≤
      eval x (pderiv i g) * eval x (pderiv j g)

private lemma eq_C_of_isEmpty {ι : Type*} [IsEmpty ι] (g : MvPolynomial ι ℝ) :
    g = C (g.coeff 0) := by
  ext m
  have hm : (0 : ι →₀ ℕ) = m := by ext i; exact isEmptyElim i
  rw [coeff_C, ite_eq_left_iff.mpr fun h ↦ (h hm).elim, hm]

private lemma isRealStable_rename_some_iff {ι : Type*} (g : MvPolynomial ι ℝ) :
    (rename Option.some g : MvPolynomial (Option ι) ℝ).IsRealStable ↔ g.IsRealStable := by
  have h0 : (rename Option.some g : MvPolynomial (Option ι) ℝ) = 0 ↔ g = 0 :=
    map_eq_zero_iff (rename Option.some) (rename_injective Option.some (Option.some_injective ι))
  rw [isRealStable_iff_eq_zero_or_isHalfPlaneStable,
    isRealStable_iff_eq_zero_or_isHalfPlaneStable, h0, map_rename,
    MvPolynomial.isHalfPlaneStable_rename_some_iff]

private lemma isRealStable_rename_equiv_iff {ι κ : Type*} (e : ι ≃ κ)
    (g : MvPolynomial ι ℝ) : (rename e g).IsRealStable ↔ g.IsRealStable := by
  have h0 : rename e g = 0 ↔ g = 0 :=
    map_eq_zero_iff (rename e) (rename_injective e e.injective)
  rw [isRealStable_iff_eq_zero_or_isHalfPlaneStable,
    isRealStable_iff_eq_zero_or_isHalfPlaneStable, h0, map_rename,
    MvPolynomial.isHalfPlaneStable_rename_equiv_iff e]

private lemma isMultiaffine_rename_equiv {ι κ : Type*} (e : ι ≃ κ)
    {g : MvPolynomial ι ℝ} (hg : IsMultiaffine g) : IsMultiaffine (rename e g) := by
  classical
  rw [isMultiaffine_iff]
  intro k
  rw [degreeOf_le_iff]
  intro m hm
  obtain ⟨s, hs, rfl⟩ := mem_image.mp (by rwa [support_rename_of_injective e.injective] at hm)
  obtain ⟨i, rfl⟩ := e.surjective k
  rw [Finsupp.mapDomain_apply_of_injective e.injective s i]
  exact (monomial_le_degreeOf i hs).trans ((isMultiaffine_iff g).mp hg i)

private lemma satisfiesRayleigh_rename_equiv {ι κ : Type*} (e : ι ≃ κ)
    {g : MvPolynomial ι ℝ} (hg : SatisfiesRayleigh g) : SatisfiesRayleigh (rename e g) := by
  intro x k₁ k₂ hk
  obtain ⟨i, rfl⟩ := e.surjective k₁
  obtain ⟨j, rfl⟩ := e.surjective k₂
  rw [pderiv_rename e.injective, pderiv_rename e.injective, pderiv_rename e.injective,
    eval_rename, eval_rename, eval_rename, eval_rename]
  exact hg (x ∘ e) i j fun h ↦ hk (congrArg e h)

private lemma isMultiaffine_add {ι : Type*} {p q : MvPolynomial ι ℝ}
    (hp : IsMultiaffine p) (hq : IsMultiaffine q) : IsMultiaffine (p + q) :=
  (isMultiaffine_iff _).mpr fun i ↦ (degreeOf_add_le i p q).trans
    (max_le ((isMultiaffine_iff p).mp hp i) ((isMultiaffine_iff q).mp hq i))

private lemma isMultiaffine_C_mul {ι : Type*} (c : ℝ) {p : MvPolynomial ι ℝ}
    (hp : IsMultiaffine p) : IsMultiaffine (C c * p) :=
  (isMultiaffine_iff _).mpr fun i ↦
    (degreeOf_C_mul_le p i c).trans ((isMultiaffine_iff p).mp hp i)

private lemma isMultiaffine_pderiv {ι : Type*} (k : ι) {p : MvPolynomial ι ℝ}
    (hp : IsMultiaffine p) : IsMultiaffine (pderiv k p) := by
  classical
  rw [isMultiaffine_iff]
  intro i
  rw [degreeOf_le_iff]
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have hm' : m + Finsupp.single k 1 ∈ p.support :=
    mem_support_iff.mpr fun h0 ↦ by simp [h0] at hm
  have hle := (monomial_le_degreeOf i hm').trans ((isMultiaffine_iff p).mp hp i)
  exact (show m i ≤ (m + Finsupp.single k (1 : ℕ)) i by rw [Finsupp.add_apply]; omega).trans hle

private noncomputable def evalOptionZero {ι : Type*} :
    MvPolynomial (Option ι) ℝ →ₐ[ℝ] MvPolynomial ι ℝ :=
  aeval (Option.elim' 0 X)

private lemma evalOptionZero_rename_some {ι : Type*} (p : MvPolynomial ι ℝ) :
    evalOptionZero (rename Option.some p) = p := by
  unfold evalOptionZero; rw [aeval_rename]; exact aeval_X_left_apply p

private lemma evalOptionZero_X_none {ι : Type*} :
    evalOptionZero (X none : MvPolynomial (Option ι) ℝ) = 0 := by
  unfold evalOptionZero; simp

private lemma monomial_option_decomp {ι : Type*} (s : Option ι →₀ ℕ) (a : ℝ) :
    monomial s a = X none ^ (s none) *
      rename Option.some
        (monomial (s.comapDomain Option.some (Option.some_injective ι).injOn) a) := by
  have hs_decomp : s =
      (s.comapDomain Option.some (Option.some_injective ι).injOn).mapDomain Option.some +
        Finsupp.single none (s none) := by
    have h0 : ((s.comapDomain Option.some (Option.some_injective ι).injOn).mapDomain
        Option.some) none = 0 :=
      Finsupp.mapDomain_of_notMem_range _ none
        (by rintro ⟨j, hj⟩; exact Option.some_ne_none j hj)
    ext (_ | i)
    · simp [h0]
    · simp [Finsupp.mapDomain_apply_of_injective (Option.some_injective ι) _ i]
  conv_lhs => rw [hs_decomp]
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul, add_comm]

private lemma isMultiaffine_evalOptionZero {ι : Type*} {g : MvPolynomial (Option ι) ℝ}
    (hg : IsMultiaffine g) : IsMultiaffine (evalOptionZero g) := by
  classical
  have hsum : evalOptionZero g = ∑ s ∈ g.support, evalOptionZero (monomial s (g.coeff s)) := by
    conv_lhs => rw [← g.support_sum_monomial_coeff, map_sum]
  rw [hsum, isMultiaffine_iff]
  intro i
  rw [degreeOf_le_iff]
  intro m hm
  obtain ⟨s, hs, hsm⟩ := exists_ne_zero_of_sum_ne_zero (by rwa [mem_support_iff, coeff_sum] at hm)
  rw [monomial_option_decomp, map_mul, map_pow, evalOptionZero_X_none,
    evalOptionZero_rename_some] at hsm
  by_cases hsn : s none = 0
  · rw [hsn, pow_zero, one_mul, coeff_monomial] at hsm
    split_ifs at hsm with hu
    · subst hu
      exact (monomial_le_degreeOf (some i) hs).trans ((isMultiaffine_iff g).mp hg (some i))
    · exact absurd rfl hsm
  · rw [zero_pow hsn, zero_mul] at hsm; exact absurd rfl hsm

private lemma pderiv_none_rename_some_real {ι : Type*} (p : MvPolynomial ι ℝ) :
    pderiv (none : Option ι) (rename Option.some p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, rename_X, pderiv_mul, hp, pderiv_X_of_ne (Option.some_ne_none i)]; simp

private lemma pderiv_some_X_none_real {ι : Type*} (i : ι) :
    pderiv (some i) (X none : MvPolynomial (Option ι) ℝ) = 0 :=
  pderiv_X_of_ne (Option.some_ne_none i).symm

private lemma option_decomp_of_isMultiaffine {ι : Type*} {g : MvPolynomial (Option ι) ℝ}
    (hg : IsMultiaffine g) :
    g = rename Option.some (evalOptionZero g) +
      X none * rename Option.some (evalOptionZero (pderiv none g)) := by
  classical
  let L : MvPolynomial (Option ι) ℝ →ₗ[ℝ] MvPolynomial (Option ι) ℝ :=
    ((rename Option.some).toLinearMap.comp evalOptionZero.toLinearMap) +
      ((LinearMap.mulLeft ℝ (X none)).comp
        ((rename Option.some).toLinearMap.comp
          (evalOptionZero.toLinearMap.comp (pderiv none).toLinearMap)))
  change g = L g
  conv_lhs => rw [← g.support_sum_monomial_coeff]
  conv_rhs => rw [← g.support_sum_monomial_coeff, map_sum]
  refine sum_congr rfl fun s hs ↦ ?_
  have hsn : s none ≤ 1 := (monomial_le_degreeOf none hs).trans ((isMultiaffine_iff g).mp hg none)
  change monomial s (g.coeff s) =
    rename Option.some (evalOptionZero (monomial s (g.coeff s))) +
      X none * rename Option.some (evalOptionZero (pderiv none (monomial s (g.coeff s))))
  rw [monomial_option_decomp s (g.coeff s)]
  interval_cases h0 : s none
  · simp [evalOptionZero_rename_some, pderiv_none_rename_some_real]
  · simp [pow_one, map_mul, evalOptionZero_X_none, evalOptionZero_rename_some,
      pderiv_none_rename_some_real]

private lemma exists_add_C_mul_eq_zero_option {ι : Type*}
    (ih : ∀ {a₀ a₁ : MvPolynomial ι ℝ},
      IsMultiaffine a₀ → IsMultiaffine a₁ → a₁ ≠ 0 →
      (∀ i : ι, pderiv i a₀ * a₁ = pderiv i a₁ * a₀) → ∃ t : ℝ, a₀ + C t * a₁ = 0)
    {g₀ g₁ : MvPolynomial (Option ι) ℝ}
    (hg₀ : IsMultiaffine g₀) (hg₁ : IsMultiaffine g₁) (hg₁_ne : g₁ ≠ 0)
    (hpd : ∀ o : Option ι, pderiv o g₀ * g₁ = pderiv o g₁ * g₀) :
    ∃ t : ℝ, g₀ + C t * g₁ = 0 := by
  set a₀ := evalOptionZero g₀; set b₀ := evalOptionZero (pderiv none g₀)
  set a₁ := evalOptionZero g₁; set b₁ := evalOptionZero (pderiv none g₁)
  have ha₀ : IsMultiaffine a₀ := isMultiaffine_evalOptionZero hg₀
  have hb₀ : IsMultiaffine b₀ := isMultiaffine_evalOptionZero (isMultiaffine_pderiv none hg₀)
  have ha₁ : IsMultiaffine a₁ := isMultiaffine_evalOptionZero hg₁
  have hb₁ : IsMultiaffine b₁ := isMultiaffine_evalOptionZero (isMultiaffine_pderiv none hg₁)
  have hdec₀ : g₀ = rename Option.some a₀ + X none * rename Option.some b₀ :=
    option_decomp_of_isMultiaffine hg₀
  have hdec₁ : g₁ = rename Option.some a₁ + X none * rename Option.some b₁ :=
    option_decomp_of_isMultiaffine hg₁
  have hpd_none₀ : pderiv none g₀ = rename Option.some b₀ := by
    rw [hdec₀, map_add, pderiv_none_rename_some_real, zero_add, pderiv_mul, pderiv_X_self,
      one_mul, pderiv_none_rename_some_real, mul_zero, add_zero]
  have hpd_none₁ : pderiv none g₁ = rename Option.some b₁ := by
    rw [hdec₁, map_add, pderiv_none_rename_some_real, zero_add, pderiv_mul, pderiv_X_self,
      one_mul, pderiv_none_rename_some_real, mul_zero, add_zero]
  have hba : b₀ * a₁ = b₁ * a₀ := by
    have h0 := congrArg evalOptionZero (hpd none)
    simpa only [map_mul, hpd_none₀, hpd_none₁, evalOptionZero_rename_some, a₀, a₁] using h0
  have hpd_some₀ : ∀ i : ι, pderiv (some i) g₀ =
      rename Option.some (pderiv i a₀) + X none * rename Option.some (pderiv i b₀) := fun i ↦ by
    rw [hdec₀, map_add, pderiv_rename (Option.some_injective ι), pderiv_mul,
      pderiv_some_X_none_real, zero_mul, zero_add, pderiv_rename (Option.some_injective ι)]
  have hpd_some₁ : ∀ i : ι, pderiv (some i) g₁ =
      rename Option.some (pderiv i a₁) + X none * rename Option.some (pderiv i b₁) := fun i ↦ by
    rw [hdec₁, map_add, pderiv_rename (Option.some_injective ι), pderiv_mul,
      pderiv_some_X_none_real, zero_mul, zero_add, pderiv_rename (Option.some_injective ι)]
  by_cases ha₁_ne : a₁ ≠ 0
  · obtain ⟨t, ht⟩ := ih ha₀ ha₁ ha₁_ne fun i ↦ by
      have h0 := congrArg evalOptionZero (hpd (some i))
      simpa only [map_mul, hpd_some₀, hpd_some₁, map_add, evalOptionZero_rename_some,
        evalOptionZero_X_none, zero_mul, add_zero, a₀, a₁] using h0
    have hbt : b₀ + C t * b₁ = 0 := (mul_eq_zero.mp (by
      calc (b₀ + C t * b₁) * a₁ = b₀ * a₁ + C t * b₁ * a₁ := by ring
        _ = b₁ * (a₀ + C t * a₁) := by rw [hba]; ring
        _ = 0 := by rw [ht, mul_zero])).resolve_right ha₁_ne
    refine ⟨t, ?_⟩
    calc g₀ + C t * g₁ =
          rename Option.some (a₀ + C t * a₁) + X none * rename Option.some (b₀ + C t * b₁) := by
          rw [hdec₀, hdec₁]; simp only [map_add, map_mul, rename_C]; ring
      _ = 0 := by rw [ht, hbt, map_zero, mul_zero, add_zero]
  · push Not at ha₁_ne
    have hb₁_ne : b₁ ≠ 0 := fun hb0 ↦
      hg₁_ne (by rw [hdec₁, ha₁_ne, hb0, map_zero, mul_zero, add_zero])
    have ha₀_eq : a₀ = 0 :=
      (mul_eq_zero.mp (by rw [← hba, ha₁_ne, mul_zero])).resolve_left hb₁_ne
    obtain ⟨t, ht⟩ := ih hb₀ hb₁ hb₁_ne fun i ↦ by
      have hi := hpd (some i)
      rw [hpd_some₀, hpd_some₁, hdec₀, hdec₁, ha₀_eq, ha₁_ne] at hi
      simp only [map_zero, zero_add] at hi
      have hX_ne : (X none : MvPolynomial (Option ι) ℝ) ≠ 0 := X_ne_zero none
      have hi' : X none * (X none * rename Option.some (pderiv i b₀ * b₁)) =
          X none * (X none * rename Option.some (pderiv i b₁ * b₀)) := by
        simpa only [map_mul, mul_assoc, mul_left_comm] using hi
      exact rename_injective Option.some (Option.some_injective ι)
        (mul_left_cancel₀ hX_ne (mul_left_cancel₀ hX_ne hi'))
    refine ⟨t, ?_⟩
    calc g₀ + C t * g₁ = X none * rename Option.some (b₀ + C t * b₁) := by
          rw [hdec₀, hdec₁, ha₀_eq, ha₁_ne, map_zero, zero_add]
          simp only [map_add, map_mul, rename_C]; ring
      _ = 0 := by rw [ht, map_zero, mul_zero]

private lemma quad_lead_nonneg {a b c : ℝ}
    (h : ∀ t : ℝ, 0 ≤ a * t ^ 2 + b * t + c) : 0 ≤ a := by
  by_contra ha; push Not at ha
  let t : ℝ := max 1 (1 - c / a)
  have ht1 : 1 ≤ t := le_max_left 1 (1 - c / a)
  have htc : 1 - c / a ≤ t := le_max_right 1 (1 - c / a)
  have hsum : 0 ≤ a * t ^ 2 + c := by linarith [h t, h (-t)]
  have hat_sq : a * t ^ 2 ≤ a * t := mul_le_mul_of_nonpos_left (by nlinarith) ha.le
  have hat_c : a * t ≤ a - c := by
    have hmul := mul_le_mul_of_nonpos_left htc ha.le
    rw [mul_sub, mul_one, mul_div_cancel₀ c ha.ne] at hmul; linarith
  linarith

private lemma aeval_update_add_I_of_degreeOf_le_one {ι : Type*} [DecidableEq ι]
    {p : MvPolynomial ι ℝ} {i : ι} (hd : p.degreeOf i ≤ 1) (x : ι → ℝ) :
    aeval (Function.update (fun k ↦ (x k : ℂ)) i ((x i : ℂ) + Complex.I)) p =
      (eval x p : ℂ) + Complex.I * (eval x (pderiv i p) : ℂ) := by
  set z₀ : ι → ℂ := Function.update (fun k ↦ (x k : ℂ)) i ((x i : ℂ) + Complex.I)
  have hmon_zero : ∀ (m' : ι →₀ ℕ) (c : ℝ), m' i = 0 →
      aeval z₀ (monomial m' c) = (eval x (monomial m' c) : ℂ) ∧
        pderiv i (monomial m' c) = 0 := fun m' c hm' ↦ by
    refine ⟨?_, ?_⟩
    · rw [aeval_monomial, eval_monomial, Complex.ofReal_mul, Complex.coe_algebraMap]
      congr 1
      rw [Finsupp.prod, Finsupp.prod, Complex.ofReal_prod]
      refine prod_congr rfl fun k hk ↦ ?_
      have hki : k ≠ i := fun h ↦ Finsupp.mem_support_iff.mp hk (h ▸ hm')
      simp [z₀, hki]
    · ext n
      simp only [coeff_pderiv, coeff_monomial, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      split_ifs with h
      · have hi := congrArg (fun f : ι →₀ ℕ ↦ f i) h; simp [hm'] at hi
      · ring
  conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
  conv_rhs =>
    rw [← p.support_sum_monomial_coeff, map_sum, map_sum, map_sum, Complex.ofReal_sum,
      Complex.ofReal_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m hm ↦ ?_
  have hmi : m i ≤ 1 := (monomial_le_degreeOf i hm).trans hd
  have hm_decomp : m = Finsupp.single i (m i) + m.erase i := by
    ext k; by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  set m' := m.erase i
  have hmon_split : monomial m (p.coeff m) = X i ^ (m i) * monomial m' (p.coeff m) := by
    have hmul : X i ^ (m i) * monomial m' (p.coeff m) =
        monomial (Finsupp.single i (m i) + m') (p.coeff m) := by
      rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    rw [hmul, ← hm_decomp]
  obtain ⟨haev, hpd0⟩ := hmon_zero m' (p.coeff m) Finsupp.erase_same
  rw [hmon_split]
  interval_cases h0 : m i
  · simp [haev, hpd0]
  · rw [pow_one, map_mul, aeval_X, haev, pderiv_mul, pderiv_X_self, one_mul, hpd0, mul_zero,
      add_zero, map_mul, eval_X, show z₀ i = (x i : ℂ) + Complex.I from Function.update_self ..]
    push_cast; ring

private lemma continuous_aeval_line {ι : Type*} (z₀ z : ι → ℂ) (p : MvPolynomial ι ℝ) :
    Continuous fun s : ℝ ↦
      aeval (fun k ↦ ((1 - s : ℝ) : ℂ) * z₀ k + (s : ℂ) * z k) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [continuous_const]
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p k hp =>
    simp only [map_mul, aeval_X]
    exact hp.mul (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
      continuous_const).add ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const))

private lemma im_div_add_I_mul_eq (a₀ b₀ a₁ b₁ : ℝ) :
    (((a₀ : ℂ) + Complex.I * (b₀ : ℂ)) / ((a₁ : ℂ) + Complex.I * (b₁ : ℂ))).im =
      (b₀ * a₁ - b₁ * a₀) / (a₁ ^ 2 + b₁ ^ 2) := by
  rw [Complex.div_im]
  have hns : Complex.normSq ((a₁ : ℂ) + Complex.I * (b₁ : ℂ)) = a₁ ^ 2 + b₁ ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  rw [hns]; simp; ring

private lemma aeval_eq_eval_map_complex {ι : Type*} (w : ι → ℂ) (p : MvPolynomial ι ℝ) :
    aeval w p = eval w (p.map (algebraMap ℝ ℂ)) := by
  rw [eval_map]; rfl

private lemma isRealStable_of_rayleigh_option {ι : Type*}
    (ih_prop : ∀ {a₀ a₁ : MvPolynomial ι ℝ},
      IsMultiaffine a₀ → IsMultiaffine a₁ → a₁ ≠ 0 →
      (∀ i : ι, pderiv i a₀ * a₁ = pderiv i a₁ * a₀) → ∃ t : ℝ, a₀ + C t * a₁ = 0)
    (ih_stab : ∀ {p : MvPolynomial ι ℝ},
      IsMultiaffine p → SatisfiesRayleigh p → p.IsRealStable)
    {g : MvPolynomial (Option ι) ℝ}
    (hg : IsMultiaffine g) (hray : SatisfiesRayleigh g) : g.IsRealStable := by
  classical
  set g₀ := evalOptionZero g
  set g₁ := evalOptionZero (pderiv none g)
  have hg₀ : IsMultiaffine g₀ := isMultiaffine_evalOptionZero hg
  have hg₁ : IsMultiaffine g₁ := isMultiaffine_evalOptionZero (isMultiaffine_pderiv none hg)
  have hdec : g = rename Option.some g₀ + X none * rename Option.some g₁ :=
    option_decomp_of_isMultiaffine hg
  have hpd_none : pderiv none g = rename Option.some g₁ := by
    rw [hdec, map_add, pderiv_none_rename_some_real, zero_add, pderiv_mul, pderiv_X_self,
      one_mul, pderiv_none_rename_some_real, mul_zero, add_zero]
  have hpd_some : ∀ i : ι, pderiv (some i) g =
      rename Option.some (pderiv i g₀) + X none * rename Option.some (pderiv i g₁) := fun i ↦ by
    rw [hdec, map_add, pderiv_rename (Option.some_injective ι), pderiv_mul,
      pderiv_some_X_none_real, zero_mul, zero_add, pderiv_rename (Option.some_injective ι)]
  have hpd_some_some : ∀ i j : ι, pderiv (some i) (pderiv (some j) g) =
      rename Option.some (pderiv i (pderiv j g₀)) +
        X none * rename Option.some (pderiv i (pderiv j g₁)) := fun i j ↦ by
    rw [hpd_some j, map_add, pderiv_rename (Option.some_injective ι), pderiv_mul,
      pderiv_some_X_none_real, zero_mul, zero_add, pderiv_rename (Option.some_injective ι)]
  have hev_some : ∀ (t : ℝ) (x : ι → ℝ) (q : MvPolynomial ι ℝ),
      eval (Option.elim' t x) (rename Option.some q) = eval x q := fun _ _ _ ↦ by
    rw [eval_rename]; rfl
  have hray_t : ∀ (t : ℝ) (x : ι → ℝ) (i j : ι), i ≠ j →
      (eval x (pderiv i (pderiv j g₀)) + t * eval x (pderiv i (pderiv j g₁))) *
          (eval x g₀ + t * eval x g₁) ≤
        (eval x (pderiv i g₀) + t * eval x (pderiv i g₁)) *
          (eval x (pderiv j g₀) + t * eval x (pderiv j g₁)) := fun t x i j hij ↦ by
    have h := hray (Option.elim' t x) (some i) (some j) (fun h ↦ hij (Option.some.inj h))
    rw [hpd_some_some, hpd_some, hpd_some] at h
    conv at h => enter [1, 2]; rw [hdec]
    simpa only [map_add, map_mul, eval_X, Option.elim'_none, hev_some] using h
  have hstab_t : ∀ t : ℝ, (g₀ + C t * g₁).IsRealStable := fun t ↦
    ih_stab (isMultiaffine_add hg₀ (isMultiaffine_C_mul t hg₁)) fun x i j hij ↦ by
      simpa only [map_add, pderiv_C_mul, map_mul, eval_C] using hray_t t x i j hij
  by_cases hg₁_ne : g₁ = 0
  · rw [show g = rename Option.some g₀ by rw [hdec, hg₁_ne, map_zero, mul_zero, add_zero],
      isRealStable_rename_some_iff]
    simpa [hg₁_ne] using hstab_t 0
  · have hray_g₁ : SatisfiesRayleigh g₁ := fun x i j hij ↦ by
      have hquad : ∀ t : ℝ, 0 ≤
          (eval x (pderiv i g₁) * eval x (pderiv j g₁) -
              eval x (pderiv i (pderiv j g₁)) * eval x g₁) * t ^ 2 +
            (eval x (pderiv i g₀) * eval x (pderiv j g₁) +
              eval x (pderiv i g₁) * eval x (pderiv j g₀) -
              eval x (pderiv i (pderiv j g₀)) * eval x g₁ -
              eval x (pderiv i (pderiv j g₁)) * eval x g₀) * t +
            (eval x (pderiv i g₀) * eval x (pderiv j g₀) -
              eval x (pderiv i (pderiv j g₀)) * eval x g₀) := fun t ↦ by
        linarith [hray_t t x i j hij]
      linarith [quad_lead_nonneg hquad]
    have hg₁_rs : g₁.IsRealStable := ih_stab hg₁ hray_g₁
    have hf₁ : (g₁.map (algebraMap ℝ ℂ)).IsHalfPlaneStable :=
      ((isRealStable_iff_eq_zero_or_isHalfPlaneStable g₁).mp hg₁_rs).resolve_left hg₁_ne
    by_cases hlin : ∃ t : ℝ, g₀ + C t * g₁ = 0
    · obtain ⟨t, ht⟩ := hlin
      have hg₀_eq : g₀ = C (-t) * g₁ := by
        have : g₀ = (g₀ + C t * g₁) - C t * g₁ := by ring
        rw [this, ht, zero_sub, map_neg, neg_mul]
      have hg_fac : g = (C 1 * X none + C (-t)) * rename Option.some g₁ := by
        rw [hdec, hg₀_eq, map_mul, rename_C, map_one]; ring
      rw [hg_fac]
      exact (isRealStable_affine_factor none 1 (-t)).mul
        ((isRealStable_rename_some_iff g₁).mpr hg₁_rs)
    · have hhp_t : ∀ t : ℝ, ((g₀ + C t * g₁).map (algebraMap ℝ ℂ)).IsHalfPlaneStable := fun t ↦
        ((isRealStable_iff_eq_zero_or_isHalfPlaneStable _).mp (hstab_t t)).resolve_left
          fun ht ↦ hlin ⟨t, ht⟩
      have him_ne_zero : ∀ w : ι → ℂ, (∀ i : ι, 0 < (w i).im) →
          (aeval w g₀ / aeval w g₁).im ≠ 0 := fun w hw him0 ↦ by
        set r : ℝ := (aeval w g₀ / aeval w g₁).re
        have hdiv_eq : aeval w g₀ / aeval w g₁ = (r : ℂ) := Complex.ext rfl (by simpa using him0)
        have hgw₁_ne : aeval w g₁ ≠ 0 := by
          rw [aeval_eq_eval_map_complex]; exact hf₁.eval_ne_zero hw
        have hzero : eval w ((g₀ + C (-r) * g₁).map (algebraMap ℝ ℂ)) = 0 := by
          rw [← aeval_eq_eval_map_complex, map_add, map_mul, aeval_C, Complex.coe_algebraMap,
            Complex.ofReal_neg]
          have hmul := congrArg (· * aeval w g₁) hdiv_eq
          rw [div_mul_cancel₀ _ hgw₁_ne] at hmul; linear_combination hmul
        exact (hhp_t (-r)).eval_ne_zero hw hzero
      have hray_none : ∀ (x : ι → ℝ) (i : ι),
          0 ≤ eval x (pderiv i g₀) * eval x g₁ - eval x (pderiv i g₁) * eval x g₀ :=
        fun x i ↦ by
          have h := hray (Option.elim' 0 x) (some i) none (Option.some_ne_none i)
          rw [hpd_none, pderiv_rename (Option.some_injective ι), hpd_some] at h
          conv at h => enter [1, 2]; rw [hdec]
          simp only [map_add, map_mul, eval_X, Option.elim'_none, hev_some, zero_mul,
            add_zero] at h
          linarith
      refine (isRealStable_iff_eq_zero_or_isHalfPlaneStable g).mpr (Or.inr ?_)
      rw [show g.map (algebraMap ℝ ℂ) =
          rename Option.some (g₀.map (algebraMap ℝ ℂ)) +
            X none * rename Option.some (g₁.map (algebraMap ℝ ℂ)) by
          rw [hdec, map_add, map_mul, map_X, map_rename, map_rename]]
      rw [MvPolynomial.isHalfPlaneStable_add_X_none_mul_iff hf₁]
      intro z hz
      rw [← aeval_eq_eval_map_complex, ← aeval_eq_eval_map_complex]
      by_contra hlt; push Not at hlt
      have hpd_eq : ∀ i : ι, pderiv i g₀ * g₁ = pderiv i g₁ * g₀ := fun i ↦ by
        have hzero_on_ne : ∀ x : ι → ℝ, eval x g₁ ≠ 0 →
            eval x (pderiv i g₀) * eval x g₁ - eval x (pderiv i g₁) * eval x g₀ = 0 :=
          fun x hx_ne ↦ by
            set z₀ : ι → ℂ := Function.update (fun k ↦ (x k : ℂ)) i ((x i : ℂ) + Complex.I)
            set w : ℝ → ι → ℂ := fun s k ↦ ((1 - s : ℝ) : ℂ) * z₀ k + (s : ℂ) * z k
            have hz₀_im : ∀ k : ι, 0 ≤ (z₀ k).im := fun k ↦ by
              by_cases hki : k = i
              · subst hki; simp [z₀]
              · simp [z₀, hki]
            have hw_im : ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ k : ι, 0 < (w s k).im :=
              fun s hs0 hs1 k ↦ by
                simp only [w, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
                  Complex.ofReal_im, zero_mul, add_zero]
                linarith [mul_nonneg (sub_nonneg.mpr hs1) (hz₀_im k), mul_pos hs0 (hz k)]
            have haev₀_g₀ := aeval_update_add_I_of_degreeOf_le_one
              ((isMultiaffine_iff g₀).mp hg₀ i) x
            have haev₀_g₁ := aeval_update_add_I_of_degreeOf_le_one
              ((isMultiaffine_iff g₁).mp hg₁ i) x
            have hz₀_g₁_ne : aeval z₀ g₁ ≠ 0 := fun h0 ↦ by
              have hre := congrArg Complex.re h0
              rw [haev₀_g₁] at hre
              simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
                zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self,
                add_zero] at hre
              exact hx_ne hre
            have hw_g₁_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, aeval (w s) g₁ ≠ 0 := by
              rintro s ⟨hs0, hs1⟩
              rcases eq_or_lt_of_le hs0 with rfl | hs_pos
              · rwa [show w 0 = z₀ by ext k; simp [w]]
              · rw [aeval_eq_eval_map_complex]; exact hf₁.eval_ne_zero (hw_im s hs_pos hs1)
            set F : ℝ → ℝ := fun s ↦ (aeval (w s) g₀ / aeval (w s) g₁).im
            have hF_cont : ContinuousOn F (Set.Icc 0 1) :=
              Complex.continuous_im.comp_continuousOn
                ((continuous_aeval_line z₀ z g₀).continuousOn.div
                  (continuous_aeval_line z₀ z g₁).continuousOn hw_g₁_ne)
            have hF0 : F 0 =
                (eval x (pderiv i g₀) * eval x g₁ - eval x (pderiv i g₁) * eval x g₀) /
                  ((eval x g₁) ^ 2 + (eval x (pderiv i g₁)) ^ 2) := by
              dsimp [F]
              rw [show w 0 = z₀ by ext k; simp [w], haev₀_g₀, haev₀_g₁, im_div_add_I_mul_eq]
            have hF1 : F 1 < 0 := by
              dsimp [F]; rwa [show w 1 = z by ext k; simp [w]]
            by_contra hnum_ne
            have hF0_pos : 0 < F 0 := by
              rw [hF0]
              exact div_pos (lt_of_le_of_ne (hray_none x i) (Ne.symm hnum_ne))
                (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx_ne) (sq_nonneg _))
            obtain ⟨s, ⟨hs0, hs1⟩, hFs⟩ := intermediate_value_Icc'
              (by norm_num : (0 : ℝ) ≤ 1) hF_cont ⟨hF1.le, hF0_pos.le⟩
            have hs_pos : 0 < s := lt_of_le_of_ne hs0 fun h ↦ by subst h; linarith
            exact him_ne_zero (w s) (hw_im s hs_pos hs1) hFs
        have hpoly_zero : (pderiv i g₀ * g₁ - pderiv i g₁ * g₀) * g₁ = 0 := by
          refine MvPolynomial.funext fun x ↦ ?_
          simp only [map_mul, map_sub, map_zero]
          by_cases hx : eval x g₁ = 0
          · simp [hx]
          · rw [hzero_on_ne x hx, zero_mul]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hpoly_zero).resolve_right hg₁_ne)
      exact hlin (ih_prop hg₀ hg₁ hg₁_ne hpd_eq)

private lemma prop_and_rayleigh_fin :
    ∀ n : ℕ,
      (∀ {a₀ a₁ : MvPolynomial (Fin n) ℝ},
        IsMultiaffine a₀ → IsMultiaffine a₁ → a₁ ≠ 0 →
        (∀ i : Fin n, pderiv i a₀ * a₁ = pderiv i a₁ * a₀) →
        ∃ t : ℝ, a₀ + C t * a₁ = 0) ∧
      (∀ {g : MvPolynomial (Fin n) ℝ},
        IsMultiaffine g → SatisfiesRayleigh g → g.IsRealStable)
  | 0 =>
    ⟨fun {a₀ a₁} _ _ ha₁_ne _ ↦ by
      rw [eq_C_of_isEmpty a₀, eq_C_of_isEmpty a₁]
      have hc₁ : a₁.coeff 0 ≠ 0 := fun h0 ↦ ha₁_ne (by rw [eq_C_of_isEmpty a₁, h0, map_zero])
      refine ⟨-(a₀.coeff 0 / a₁.coeff 0), ?_⟩
      rw [← map_mul, ← map_add, neg_mul, div_mul_cancel₀ _ hc₁, add_neg_cancel, map_zero],
    fun {g} _ _ ↦ by rw [eq_C_of_isEmpty g]; exact MvPolynomial.isRealStable_C _⟩
  | m + 1 => by
    obtain ⟨ih_prop, ih_stab⟩ := prop_and_rayleigh_fin m
    let e : Fin (m + 1) ≃ Option (Fin m) := _root_.finSuccEquiv m
    refine ⟨fun {a₀ a₁} ha₀ ha₁ ha₁_ne hpd ↦ ?_, fun {g} hg hray ↦ ?_⟩
    · have ha₁_ne' : rename e a₁ ≠ 0 := fun h0 ↦
        ha₁_ne ((map_eq_zero_iff (rename e) (rename_injective e e.injective)).mp h0)
      have hpd' : ∀ o : Option (Fin m),
          pderiv o (rename e a₀) * rename e a₁ = pderiv o (rename e a₁) * rename e a₀ := fun o ↦ by
        obtain ⟨i, rfl⟩ := e.surjective o
        rw [pderiv_rename e.injective, pderiv_rename e.injective, ← map_mul, ← map_mul, hpd i]
      obtain ⟨t, ht⟩ := exists_add_C_mul_eq_zero_option ih_prop
        (isMultiaffine_rename_equiv e ha₀) (isMultiaffine_rename_equiv e ha₁) ha₁_ne' hpd'
      refine ⟨t, rename_injective e e.injective ?_⟩
      simpa only [map_add, map_mul, rename_C, map_zero] using ht
    · rw [← isRealStable_rename_equiv_iff e g]
      exact isRealStable_of_rayleigh_option ih_prop ih_stab
        (isMultiaffine_rename_equiv e hg) (satisfiesRayleigh_rename_equiv e hray)

/-- **Proposition 3.5** (`\label{prop:stabcond}`, lines 232–235, Brändén / Wagner):
A multiaffine polynomial `g ∈ ℝ[x^E]` is real-stable if and only if for all `x ∈ ℝ^E` and all
distinct `i, j ∈ E`,
`(∂²g / ∂x_i ∂x_j)(x) · g(x) ≤ (∂g / ∂x_i)(x) · (∂g / ∂x_j)(x)`. -/
theorem isRealStable_iff_rayleigh_of_isMultiaffine {E : Type*} [Finite E]
    {g : MvPolynomial E ℝ} (haff : IsMultiaffine g) :
    g.IsRealStable ↔
      ∀ (x : E → ℝ) (i j : E), i ≠ j →
        eval x (pderiv i (pderiv j g)) * eval x g ≤
          eval x (pderiv i g) * eval x (pderiv j g) := by
  refine ⟨fun h x i j hij ↦ ?_, fun hray ↦ ?_⟩
  · rcases (isRealStable_iff_eq_zero_or_isHalfPlaneStable g).mp h with rfl | hhp
    · simp
    · linarith [hhp.rayleigh_eval_le hij
        ((isMultiaffine_iff g).mp haff i) ((isMultiaffine_iff g).mp haff j) x]
  · have := Fintype.ofFinite E
    let e : E ≃ Fin (Fintype.card E) := Fintype.equivFin E
    rw [← isRealStable_rename_equiv_iff e g]
    exact (prop_and_rayleigh_fin (Fintype.card E)).2
      (isMultiaffine_rename_equiv e haff) (satisfiesRayleigh_rename_equiv e hray)

end RayleighCharacterization

end Papers.arxiv_2404_09680
