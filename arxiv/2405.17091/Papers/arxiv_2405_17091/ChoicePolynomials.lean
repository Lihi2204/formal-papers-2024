module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Rarovskii, "Non-invertible
   quasihomogeneous singularities and their Landau-Ginzburg orbifolds", arXiv:2405.17091,
   https://arxiv.org/abs/2405.17091v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17091.ChoiceGraphs
public import Papers.arxiv_2405_17091.QuasihomogeneousBasics

import Mathlib.Tactic.FinCases

/-!
# Choice Polynomials, Scaling Normalization, Exponent Matrices, and Invertibility

Algebraic theory of choice maps $\kappa : \iota \to \iota$, valid choice exponents, choice
polynomials $f_\kappa = \sum_{j \in \iota} b_j X_j^{a_j} X_{\kappa(j)}$, diagonal scaling
normalization, exponent matrices and rational/cleared weights, origin non-degeneracy, and
three-variable AGV families under standard Lean axioms, formalizing Section 3.2 (and the isolated
quadratic weight setup of Section 6.2) of `arXiv:2405.17091` (updated 2025-07-18).

## Main declarations and source correspondence

- Choice maps, valid exponents, choice polynomials, and additive decomposition (Section 3.2,
  isolated quadratic extension in Section 6.2): `IsChoiceMapFor`, `exists_choiceMap_of_satisfiesC2`,
  `ValidChoiceExponents`, `validChoiceExponents_of_two_le`, `choiceExponent`,
  `choiceExponent_injective`, `choicePoly`, `unitChoicePoly`, `choiceSupport`,
  `support_choicePoly`, `noMixedQuadraticTerm_choicePoly`, `exists_choiceDecomposition`.
- Diagonal scaling normalization (Section 3.2, Proposition 12): `rescale_choicePoly`,
  `choiceScaling`, `choiceScaling_ne_zero`, `mul_choiceScaling_pow_mul_eq_one`,
  `rescale_choiceScaling_choicePoly`, `exists_rescale_choicePoly_eq_unitChoicePoly`,
  `exists_rescale_choicePoly_add_sum_monomial`.
- Exponent matrices, rational/cleared weights, isolated quadratic and leaf-gluing weight formulas
  (Sections 3.2 and 6.2): `choiceExponentMatrix`, `invertiblePoly_choiceExponentMatrix`,
  `isNonsingularExponent_choiceExponentMatrix`, `rationalWeight_choiceExponentMatrix_eq`,
  `rationalWeight_choiceExponentMatrix_pos`, `rationalWeight_choiceExponentMatrix_le_half`,
  `rationalWeight_choiceExponentMatrix_lt_half`, `rationalWeight_choiceExponentMatrix_eq_half_iff`,
  `hasPositiveRationalWeights_choiceExponentMatrix`, `isWeightedHomogeneous_choicePoly`,
  `rationalWeight_choiceExponentMatrix_addIsolatedQuadratic`,
  `rationalWeight_choiceExponentMatrix_gluePoint`.
- Origin non-degeneracy and Hertling--Kurbel invertibility characterization (Section 3.2, `[HK]`
  Lemma 3.5): `isNonDegenerateAtOrigin_unitChoicePoly_iff`,
  `isInvertibleSingularity_choicePoly_iff`, `isInvertibleSingularity_iff_exists_choicePoly`.
- Three-variable AGV families `f_1`--`f_7` and divisibility analysis (Section 3.2):
  `hasAtMostOneIncomingArrow_agvCanonicalMaps_iff`, `agv_f3_rationalWeight_and_divisibility`,
  `agv_f6_rationalWeight_and_divisibility`,
  `agv_f6_weight_equation_and_divisibility_counterexample`.
-/

public section

namespace Papers.arxiv_2405_17091

open MvPolynomial

/-! ### 1. Choice Maps, Valid Exponents, Choice Polynomials, and Decomposition -/

section ChoiceMapsAndExponents

/-- A map $\kappa : \iota \to \iota$ is a choice map for $R \subseteq (\iota \to_0 \mathbb{N})$ if
for every $j \in \iota$, the singleton pair $J = \{j\}$ and $K = \{\kappa(j)\}$ satisfies `(C2)`,
i.e. $R_{\kappa(j)} \cap \mathbb{N}^{\{j\}} \neq \emptyset$. -/
def IsChoiceMapFor {ι : Type*} (R : Set (ι →₀ ℕ)) (κ : ι → ι) : Prop :=
  ∀ j : ι, ∃ α ∈ shiftSupport R (κ j), α ∈ supportedIn ({j} : Finset ι)

/-- Definitional expansion of `IsChoiceMapFor`. -/
theorem isChoiceMapFor_def {ι : Type*} (R : Set (ι →₀ ℕ)) (κ : ι → ι) :
    IsChoiceMapFor R κ =
      (∀ j : ι, ∃ α ∈ shiftSupport R (κ j), α ∈ supportedIn ({j} : Finset ι)) := by rfl

/-- Unfolding equivalence for `IsChoiceMapFor`. -/
@[grind =] theorem isChoiceMapFor_iff {ι : Type*} {R : Set (ι →₀ ℕ)} {κ : ι → ι} :
    IsChoiceMapFor R κ ↔
      ∀ j : ι, ∃ α ∈ shiftSupport R (κ j), α ∈ supportedIn ({j} : Finset ι) := by rfl

/-- Any exponent set satisfying combinatorial condition `(C2)` admits a choice map $\kappa$. -/
theorem exists_choiceMap_of_satisfiesC2 {ι : Type*} {R : Set (ι →₀ ℕ)} (hC2 : SatisfiesC2 R) :
    ∃ κ : ι → ι, IsChoiceMapFor R κ := by
  have hex : ∀ j : ι, ∃ k : ι, ∃ α ∈ shiftSupport R k, α ∈ supportedIn ({j} : Finset ι) :=
    fun j ↦ by
      obtain ⟨K, hcard, hK⟩ :=
        satisfiesC2At_iff.mp (satisfiesC2_iff.mp hC2 {j} (Finset.singleton_nonempty j))
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (by rw [hcard]; simp)
      exact ⟨k, hK k hk⟩
  choose κ hκ using hex
  exact ⟨κ, hκ⟩

/-- An exponent tuple $a : \iota \to \mathbb{N}$ is valid for a choice map $\kappa : \iota \to
\iota$ if $a_j \ge 1$ at fixed points $\kappa(j) = j$ (yielding $X_j^{a_j + 1}$ of degree
$\ge 2$, including isolated quadratic terms $X_j^2$) and $a_j \ge 2$ when $\kappa(j) \neq j$
(excluding mixed quadratic terms $X_j X_{\kappa(j)}$). -/
def ValidChoiceExponents {ι : Type*} (κ : ι → ι) (a : ι → ℕ) : Prop := by
  classical exact ∀ j : ι, if κ j = j then 1 ≤ a j else 2 ≤ a j

/-- Characterization of `ValidChoiceExponents` without decidable-equality binders. -/
@[grind =] theorem validChoiceExponents_iff {ι : Type*} {κ : ι → ι} {a : ι → ℕ} :
    ValidChoiceExponents κ a ↔ ∀ j : ι, 1 ≤ a j ∧ (κ j ≠ j → 2 ≤ a j) := by
  classical
  simp only [ValidChoiceExponents]
  exact forall_congr' fun j ↦ by
    by_cases h : κ j = j
    · simp [h]
    · simp [h]; omega

/-- Conditional `if`-form of `ValidChoiceExponents`. -/
theorem validChoiceExponents_iff_ite {ι : Type*} [DecidableEq ι] {κ : ι → ι} {a : ι → ℕ} :
    ValidChoiceExponents κ a ↔ ∀ j : ι, if κ j = j then 1 ≤ a j else 2 ≤ a j := by
  rw [validChoiceExponents_iff]
  exact forall_congr' fun j ↦ by
    split_ifs with h
    · simp [h]
    · simp [h]; omega

/-- Any exponent tuple with $a_j \ge 2$ everywhere is valid for every choice map $\kappa$. -/
theorem validChoiceExponents_of_two_le {ι : Type*} {κ : ι → ι} {a : ι → ℕ}
    (ha : ∀ j : ι, 2 ≤ a j) : ValidChoiceExponents κ a :=
  validChoiceExponents_iff.mpr fun j ↦ ⟨le_trans (by decide) (ha j), fun _ ↦ ha j⟩

/-- Every valid choice exponent satisfies $1 \le a_j$. -/
theorem ValidChoiceExponents.one_le {ι : Type*} {κ : ι → ι} {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) (j : ι) : 1 ≤ a j :=
  (validChoiceExponents_iff.mp ha j).1

/-- Every non-fixed vertex has valid choice exponent $2 \le a_j$. -/
theorem ValidChoiceExponents.two_le_of_ne {ι : Type*} {κ : ι → ι} {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) {j : ι} (hj : κ j ≠ j) : 2 ≤ a j :=
  (validChoiceExponents_iff.mp ha j).2 hj

/-- Every non-periodic vertex has valid choice exponent $2 \le a_j$. -/
theorem ValidChoiceExponents.two_le_of_not_isPeriodic {ι : Type*} {κ : ι → ι} {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) {j : ι} (hj : ¬ IsPeriodic κ j) : 2 ≤ a j :=
  ha.two_le_of_ne fun hfix ↦ hj (isPeriodic_of_fixed hfix)

/-- Every periodic vertex on a cycle of length $\ge 2$ has valid choice exponent $2 \le a_j$. -/
theorem ValidChoiceExponents.two_le_of_two_le_cycleLen {ι : Type*} {κ : ι → ι} {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) {j : ι} (hL : 2 ≤ cycleLen κ j) : 2 ≤ a j :=
  ha.two_le_of_ne fun hfix ↦ by rw [(cycleLen_eq_one_iff κ j).mpr hfix] at hL; omega

/-- The $j$-th choice exponent vector $a_j e_j + e_{\kappa(j)} \in (\iota \to_0 \mathbb{N})$
(equal to $(a_j + 1) e_j$ when $\kappa(j) = j$). -/
noncomputable def choiceExponent {ι : Type*} (κ : ι → ι) (a : ι → ℕ) (j : ι) : ι →₀ ℕ :=
  Finsupp.single j (a j) + Finsupp.single (κ j) 1

/-- Definitional expansion of `choiceExponent`. -/
theorem choiceExponent_def {ι : Type*} (κ : ι → ι) (a : ι → ℕ) (j : ι) :
    choiceExponent κ a j = Finsupp.single j (a j) + Finsupp.single (κ j) 1 := by rfl

/-- Coordinate formula for `choiceExponent`. -/
theorem choiceExponent_apply {ι : Type*} [DecidableEq ι] (κ : ι → ι) (a : ι → ℕ) (j i : ι) :
    choiceExponent κ a j i = (if j = i then a j else 0) + (if κ j = i then 1 else 0) := by
  simp [choiceExponent, Finsupp.single_apply]

/-- At any fixed point $\kappa(j) = j$, `choiceExponent κ a j` equals $(a_j + 1) e_j$. -/
@[simp, grind =] theorem choiceExponent_self_of_fixed {ι : Type*} (κ : ι → ι) (a : ι → ℕ) {j : ι}
    (hj : κ j = j) : choiceExponent κ a j = Finsupp.single j (a j + 1) := by
  rw [choiceExponent, hj, Finsupp.single_add]

/-- Under `ValidChoiceExponents κ a`, the diagonal entry `(choiceExponent κ a j) j` is at least
$2$. -/
theorem two_le_choiceExponent_self {ι : Type*} {κ : ι → ι} {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) (j : ι) : 2 ≤ choiceExponent κ a j j := by
  classical
  rw [choiceExponent_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  by_cases hfix : κ j = j
  · have := ha.one_le j; simp [hfix]; omega
  · have := ha.two_le_of_ne hfix; simp [hfix]; omega

/-- Under `ValidChoiceExponents κ a`, the map $j \mapsto a_j e_j + e_{\kappa(j)}$ is injective. -/
theorem choiceExponent_injective {ι : Type*} {κ : ι → ι} {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) : Function.Injective (choiceExponent κ a) := by
  classical
  intro j k hjk; by_contra hne
  have heval := DFunLike.congr_fun hjk j
  have hge := two_le_choiceExponent_self ha j
  rw [heval, choiceExponent_apply, ite_eq_right_iff.mpr (fun h ↦ (hne h.symm).elim), zero_add]
    at hge
  split_ifs at hge <;> omega

/-- Monomial representation of $b_j X_j^{a_j} X_{\kappa(j)}$. -/
theorem monomial_choiceExponent {ι R : Type*} [CommSemiring R] (κ : ι → ι) (a : ι → ℕ) (j : ι)
    (r : R) : monomial (choiceExponent κ a j) r = C r * X j ^ a j * X (κ j) := by
  rw [choiceExponent, monomial_add_single, ← C_mul_X_pow_eq_monomial, pow_one]

section ChoicePolyDefs

variable {ι R : Type*} [Fintype ι] [CommSemiring R]

variable (R) in
/-- The choice polynomial $f_\kappa = \sum_{j \in \iota} b_j X_j^{a_j} X_{\kappa(j)} \in R[X_\iota]$
associated to $\kappa : \iota \to \iota$, exponents $a$, and coefficients $b$. -/
noncomputable def choicePoly (κ : ι → ι) (a : ι → ℕ) (b : ι → R) : MvPolynomial ι R :=
  ∑ j : ι, C (b j) * X j ^ a j * X (κ j)

variable (R) in
/-- Definitional expansion of `choicePoly`. -/
theorem choicePoly_def (κ : ι → ι) (a : ι → ℕ) (b : ι → R) :
    choicePoly R κ a b = ∑ j : ι, C (b j) * X j ^ a j * X (κ j) := by rfl

variable (R) in
/-- Monomial-sum form of `choicePoly`. -/
theorem choicePoly_eq_sum_monomial (κ : ι → ι) (a : ι → ℕ) (b : ι → R) :
    choicePoly R κ a b = ∑ j : ι, monomial (choiceExponent κ a j) (b j) :=
  Finset.sum_congr rfl fun j _ ↦ (monomial_choiceExponent κ a j (b j)).symm

/-- Evaluation of `choicePoly`. -/
@[simp, grind =] theorem eval_choicePoly (κ : ι → ι) (a : ι → ℕ) (b x : ι → R) :
    eval x (choicePoly R κ a b) = ∑ j : ι, b j * x j ^ a j * x (κ j) := by simp [choicePoly]

/-- Algebra evaluation of `choicePoly`. -/
@[simp, grind =] theorem aeval_choicePoly {S : Type*} [CommSemiring S] [Algebra R S] (κ : ι → ι)
    (a : ι → ℕ) (b : ι → R) (x : ι → S) :
    aeval x (choicePoly R κ a b) = ∑ j : ι, algebraMap R S (b j) * x j ^ a j * x (κ j) := by
  simp [choicePoly]

/-- Coefficient-ring map applied to `choicePoly`. -/
@[simp, grind =] theorem map_choicePoly {S : Type*} [CommSemiring S] (φ : R →+* S) (κ : ι → ι)
    (a : ι → ℕ) (b : ι → R) :
    map φ (choicePoly R κ a b) = choicePoly S κ a (φ ∘ b) := by simp [choicePoly]

variable (R) in
/-- The unit-coefficient choice polynomial $f_\kappa = \sum_{j \in \iota} X_j^{a_j} X_{\kappa(j)}$.
-/
noncomputable def unitChoicePoly (κ : ι → ι) (a : ι → ℕ) : MvPolynomial ι R :=
  choicePoly R κ a fun _ ↦ 1

variable (R) in
/-- Definitional expansion of `unitChoicePoly`. -/
theorem unitChoicePoly_def (κ : ι → ι) (a : ι → ℕ) :
    unitChoicePoly R κ a = choicePoly R κ a fun _ ↦ 1 := by rfl

variable (R) in
/-- Explicit sum formula for `unitChoicePoly`. -/
theorem unitChoicePoly_eq_sum (κ : ι → ι) (a : ι → ℕ) :
    unitChoicePoly R κ a = ∑ j : ι, (X j : MvPolynomial ι R) ^ a j * X (κ j) := by
  simp [unitChoicePoly, choicePoly]

/-- Evaluation of `unitChoicePoly`. -/
@[simp, grind =] theorem eval_unitChoicePoly (κ : ι → ι) (a : ι → ℕ) (x : ι → R) :
    eval x (unitChoicePoly R κ a) = ∑ j : ι, x j ^ a j * x (κ j) := by simp [unitChoicePoly]

/-- Coefficient-ring map applied to `unitChoicePoly`. -/
@[simp, grind =] theorem map_unitChoicePoly {S : Type*} [CommSemiring S] (φ : R →+* S) (κ : ι → ι)
    (a : ι → ℕ) : map φ (unitChoicePoly R κ a) = unitChoicePoly S κ a := by
  simp [unitChoicePoly, Function.comp_def]

variable (R) in
/-- Permuting variables along a graph-type equivalence $\sigma \in \mathrm{Perm}(\iota)$ carries
`unitChoicePoly` of $\kappa_1$ to `unitChoicePoly` of $\kappa_2$. -/
theorem SameGraphType.exists_rename_unitChoicePoly {κ₁ κ₂ : ι → ι} (h : SameGraphType κ₁ κ₂)
    (a : ι → ℕ) :
    ∃ σ : Equiv.Perm ι, rename σ (unitChoicePoly R κ₁ a) = unitChoicePoly R κ₂ (a ∘ σ.symm) := by
  obtain ⟨σ, hσ⟩ := (sameGraphType_iff κ₁ κ₂).mp h
  refine ⟨σ, ?_⟩
  simp only [unitChoicePoly_eq_sum, map_sum, map_mul, map_pow, rename_X, Function.comp_apply]
  rw [← Equiv.sum_comp σ.symm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [σ.apply_symm_apply, show σ (κ₁ (σ.symm j)) = κ₂ j by simpa using (hσ (σ.symm j)).symm]

/-- Diagonal variable rescaling on `choicePoly`. -/
@[simp, grind =] theorem rescale_choicePoly (s : ι → R) (κ : ι → ι) (a : ι → ℕ) (b : ι → R) :
    rescale s (choicePoly R κ a b) = choicePoly R κ a fun j ↦ b j * s j ^ a j * s (κ j) := by
  simp only [choicePoly, ← algebraMap_eq, map_sum, map_mul, map_pow, rescale_X, AlgHom.commutes,
    mul_pow]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end ChoicePolyDefs

/-- Nonzero diagonal rescaling over a domain preserves polynomial supports. -/
theorem support_rescale_eq {ι R : Type*} [CommSemiring R] [NoZeroDivisors R] {s : ι → R}
    (hs : ∀ j : ι, s j ≠ 0) (f : MvPolynomial ι R) : (rescale s f).support = f.support := by
  by_cases hnt : Nontrivial R
  · ext d
    have hprod_ne : (d.prod fun j m ↦ s j ^ m) ≠ 0 := by
      rw [Finsupp.prod]; exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hs j)
    rw [mem_support_iff, mem_support_iff, coeff_rescale, mul_ne_zero_iff]
    exact and_iff_right hprod_ne
  · have := not_nontrivial_iff_subsingleton.mp hnt
    ext d; simp [mem_support_iff, Subsingleton.elim _ (0 : R)]

/-- Diagonal variable rescaling preserves weighted homogeneity of every degree. -/
theorem isWeightedHomogeneous_rescale {ι R M : Type*} [CommSemiring R] [AddCommMonoid M]
    (s : ι → R) {w : ι → M} {d : M} {f : MvPolynomial ι R} (hf : f.IsWeightedHomogeneous w d) :
    (rescale s f).IsWeightedHomogeneous w d := fun e he ↦ by
  rw [coeff_rescale] at he; exact hf (right_ne_zero_of_mul he)

section ChoiceSupportAndDecomposition

variable {ι R : Type*} [Fintype ι]

/-- The support finset $\{a_j e_j + e_{\kappa(j)} \mid j \in \iota\}$ of a choice polynomial. -/
noncomputable def choiceSupport [DecidableEq ι] (κ : ι → ι) (a : ι → ℕ) : Finset (ι →₀ ℕ) :=
  Finset.univ.image (choiceExponent κ a)

/-- Definitional expansion of `choiceSupport`. -/
theorem choiceSupport_def [DecidableEq ι] (κ : ι → ι) (a : ι → ℕ) :
    choiceSupport κ a = Finset.univ.image (choiceExponent κ a) := by rfl

/-- Membership characterization for `choiceSupport`. -/
@[simp, grind =] theorem mem_choiceSupport_iff [DecidableEq ι] (κ : ι → ι) (a : ι → ℕ)
    (d : ι →₀ ℕ) : d ∈ choiceSupport κ a ↔ ∃ j : ι, choiceExponent κ a j = d := by
  simp [choiceSupport]

/-- Under `ValidChoiceExponents κ a`, `choiceSupport κ a` has cardinality $|\iota|$. -/
theorem card_choiceSupport [DecidableEq ι] {κ : ι → ι} {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) :
    (choiceSupport κ a).card = Fintype.card ι := by
  rw [choiceSupport, Finset.card_image_of_injective _ (choiceExponent_injective ha),
    Finset.card_univ]

/-- The support of `choicePoly R κ a b` is always contained in `choiceSupport κ a`. -/
theorem support_choicePoly_subset [DecidableEq ι] [CommSemiring R] (κ : ι → ι) (a : ι → ℕ)
    (b : ι → R) : (choicePoly R κ a b).support ⊆ choiceSupport κ a := fun d hd ↦ by
  rw [mem_support_iff, choicePoly_eq_sum_monomial, coeff_sum] at hd
  rw [mem_choiceSupport_iff]; by_contra hall; push Not at hall
  exact hd (Finset.sum_eq_zero fun j _ ↦ by
    rw [coeff_monomial, ite_eq_right_iff.mpr fun h ↦ (hall j h).elim])

/-- Under `ValidChoiceExponents κ a`, the `choiceExponent κ a j` coefficient of `choicePoly` is
`b j`. -/
@[simp, grind =] theorem coeff_choicePoly_choiceExponent [CommSemiring R] {κ : ι → ι} {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) (b : ι → R) (j : ι) :
    (choicePoly R κ a b).coeff (choiceExponent κ a j) = b j := by
  classical
  rw [choicePoly_eq_sum_monomial, coeff_sum, Finset.sum_eq_single j
    (fun k _ hkj ↦ by
      rw [coeff_monomial, ite_eq_right_iff.mpr fun h ↦ (hkj (choiceExponent_injective ha h)).elim])
    (fun hj ↦ (hj (Finset.mem_univ j)).elim), coeff_monomial,
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

/-- Under `ValidChoiceExponents κ a` and nonzero coefficients `b`, `(choicePoly R κ a b).support`
equals `choiceSupport κ a`. -/
theorem support_choicePoly [DecidableEq ι] [CommSemiring R] {κ : ι → ι} {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) {b : ι → R} (hb : ∀ j : ι, b j ≠ 0) :
    (choicePoly R κ a b).support = choiceSupport κ a := by
  refine Finset.Subset.antisymm (support_choicePoly_subset κ a b) fun d hd ↦ ?_
  obtain ⟨j, rfl⟩ := (mem_choiceSupport_iff κ a d).mp hd
  rw [mem_support_iff, coeff_choicePoly_choiceExponent ha]; exact hb j

/-- Over a nontrivial commutative semiring, `(unitChoicePoly R κ a).support = choiceSupport κ a`
for any valid choice exponents. -/
theorem support_unitChoicePoly [DecidableEq ι] [CommSemiring R] [Nontrivial R] {κ : ι → ι}
    {a : ι → ℕ} (ha : ValidChoiceExponents κ a) :
    (unitChoicePoly R κ a).support = choiceSupport κ a :=
  support_choicePoly ha fun _ ↦ one_ne_zero

/-- Every choice polynomial with valid choice exponents contains no mixed quadratic terms
$X_i X_j$ ($i \neq j$). -/
theorem noMixedQuadraticTerm_choicePoly [CommSemiring R] {κ : ι → ι} {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) (b : ι → R) : NoMixedQuadraticTerm (choicePoly R κ a b) := by
  classical
  rw [noMixedQuadraticTerm_iff]
  intro u v huv hmem
  obtain ⟨j, hj⟩ := (mem_choiceSupport_iff κ a _).mp (support_choicePoly_subset κ a b hmem)
  have hge := two_le_choiceExponent_self ha j
  rw [hj, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply] at hge
  by_cases huj : u = j
  · subst huj; simp [huv.symm] at hge
  · simp [huj] at hge; split_ifs at hge <;> omega

/-- Additive decomposition $f = f_\kappa + f_{\mathrm{add}}$ along a choice map $\kappa$: every
weighted-homogeneous polynomial $f$ with $v_i < d$, no mixed quadratic terms, and a choice map
$\kappa$ splits uniquely at the support of $f_\kappa$ into a valid choice polynomial with nonzero
coefficients plus a disjointly supported remainder $f_{\mathrm{add}}$. -/
theorem exists_choiceDecomposition {K : Type*} [CommRing K] {v : ι → ℕ} {d : ℕ}
    {f : MvPolynomial ι K} {κ : ι → ι} (hv_lt : ∀ i, v i < d)
    (hf_wh : f.IsWeightedHomogeneous v d) (hf_nomix : NoMixedQuadraticTerm f)
    (hκ : IsChoiceMapFor (f.support : Set (ι →₀ ℕ)) κ) :
    ∃ (a : ι → ℕ) (b : ι → K) (fAdd : MvPolynomial ι K),
      ValidChoiceExponents κ a ∧ (∀ j, b j ≠ 0) ∧
        Disjoint (choicePoly K κ a b).support fAdd.support ∧ f = choicePoly K κ a b + fAdd := by
  classical
  have hterm : ∀ j : ι, ∃ m : ℕ, Finsupp.single j m + Finsupp.single (κ j) 1 ∈ f.support := by
    intro j
    obtain ⟨α, hα_shift, hα_supp⟩ := hκ j
    refine ⟨α j, ?_⟩
    have hα_eq : α = Finsupp.single j (α j) := Finsupp.ext fun i ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · simp [mem_supportedIn_iff.mp hα_supp i (Finset.notMem_singleton.mpr hij),
          Finsupp.single_eq_of_ne hij]
    rw [← hα_eq]; exact mem_shiftSupport_iff.mp hα_shift
  choose a ha_mem using hterm
  have ha : ValidChoiceExponents κ a := validChoiceExponents_iff.mpr fun j ↦ by
    have hwt : a j * v j + v (κ j) = d := by
      simpa [map_add, Finsupp.weight_single, smul_eq_mul] using
        hf_wh (mem_support_iff.mp (ha_mem j))
    have h1 : 1 ≤ a j := by
      by_contra h0; have ha0 : a j = 0 := by omega
      rw [ha0, zero_mul, zero_add] at hwt; exact (hv_lt (κ j)).ne hwt
    refine ⟨h1, fun hne ↦ ?_⟩
    by_contra hlt; have ha1 : a j = 1 := by omega
    have hq := ha_mem j; rw [ha1] at hq
    exact noMixedQuadraticTerm_iff.mp hf_nomix j (κ j) hne.symm hq
  let b : ι → K := fun j ↦ f.coeff (choiceExponent κ a j)
  have hb : ∀ j : ι, b j ≠ 0 := fun j ↦ mem_support_iff.mp (ha_mem j)
  let fAdd : MvPolynomial ι K := f - choicePoly K κ a b
  refine ⟨a, b, fAdd, ha, hb, ?_, (add_sub_cancel _ _).symm⟩
  rw [support_choicePoly ha hb, Finset.disjoint_left]
  intro α hα hα_add
  obtain ⟨j, rfl⟩ := (mem_choiceSupport_iff κ a α).mp hα
  rw [mem_support_iff] at hα_add
  simp [fAdd, b, coeff_choicePoly_choiceExponent ha] at hα_add

end ChoiceSupportAndDecomposition

end ChoiceMapsAndExponents

/-! ### 2. Diagonal Scaling Normalization of Choice Polynomials -/

section ChoicePolyScalingAlgClosed

section CycleScaleHelpers

variable {ι K : Type*} [Field K]

private noncomputable def cycleScaleSeq (κ : ι → ι) (a : ι → ℕ) (b : ι → K) (c : ι) :
    ℕ → K → K
  | 0, t => t
  | r + 1, t => (b (κ^[r] c) * cycleScaleSeq κ a b c r t ^ a (κ^[r] c))⁻¹

private lemma cycleScaleSeq_formula (κ : ι → ι) {a : ι → ℕ} {b : ι → K} (hb : ∀ j : ι, b j ≠ 0)
    (c : ι) (h2 : ∀ r : ℕ, 2 ≤ a (κ^[r] c)) (r : ℕ) :
    ∃ (u : K) (M : ℕ), u ≠ 0 ∧ 2 ^ r ≤ M ∧
      ∀ t : K, t ≠ 0 →
        cycleScaleSeq κ a b c r t = if Even r then u * t ^ M else u * (t ^ M)⁻¹ := by
  induction r with
  | zero => exact ⟨1, 1, one_ne_zero, le_rfl, fun t _ ↦ by simp [cycleScaleSeq]⟩
  | succ r ih =>
    obtain ⟨u, M, hu, hM, hform⟩ := ih
    let ar := a (κ^[r] c); let br := b (κ^[r] c)
    have hu' : (br * u ^ ar)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero (hb _) (pow_ne_zero ar hu))
    have hM' : 2 ^ (r + 1) ≤ M * ar := by rw [pow_succ]; exact Nat.mul_le_mul hM (h2 r)
    refine ⟨(br * u ^ ar)⁻¹, M * ar, hu', hM', fun t ht ↦ ?_⟩
    rw [cycleScaleSeq, hform t ht]
    by_cases hev : Even r
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hev).elim),
        ite_eq_right_iff.mpr (fun h ↦ (Nat.even_add_one.mp h hev).elim),
        mul_pow, ← pow_mul, ← mul_assoc, mul_inv, mul_inv]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hev h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h (Nat.even_add_one.mpr hev)).elim),
        mul_pow, inv_pow, ← pow_mul, ← mul_assoc, mul_inv, inv_inv]

private lemma exists_cycle_fixed_root [IsAlgClosed K] (κ : ι → ι) {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) {b : ι → K} (hb : ∀ j : ι, b j ≠ 0) {c : ι}
    (hc : IsPeriodic κ c) :
    ∃ t : K, t ≠ 0 ∧ cycleScaleSeq κ a b c (cycleLen κ c) t = t := by
  rcases hc.fixed_or_two_le_cycleLen with hfix | hL2
  · have hL1 : cycleLen κ c = 1 := (cycleLen_eq_one_iff κ c).mpr hfix
    obtain ⟨t, ht_pow⟩ := IsAlgClosed.exists_pow_nat_eq (b c)⁻¹ (Nat.succ_pos (a c))
    have ht0 : t ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow (Nat.succ_ne_zero _)] at ht_pow; exact inv_ne_zero (hb c) ht_pow.symm
    refine ⟨t, ht0, ?_⟩
    rw [hL1, cycleScaleSeq, cycleScaleSeq, Function.iterate_zero_apply]
    exact inv_eq_of_mul_eq_one_right (by rw [mul_assoc, ← pow_succ, ht_pow, mul_inv_cancel₀ (hb c)])
  · have h2 : ∀ r : ℕ, 2 ≤ a (κ^[r] c) := fun r ↦
      ha.two_le_of_two_le_cycleLen (by rw [hc.cycleLen_iterate r]; exact hL2)
    obtain ⟨u, M, hu, hM, hform⟩ := cycleScaleSeq_formula κ hb c h2 (cycleLen κ c)
    by_cases hev : Even (cycleLen κ c)
    · have hM4 : 4 ≤ M := le_trans
        (show 2 ^ 2 ≤ 2 ^ cycleLen κ c from
          (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mpr hL2) hM
      obtain ⟨t, ht_pow⟩ := IsAlgClosed.exists_pow_nat_eq u⁻¹ (n := M - 1) (by omega)
      have ht0 : t ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow (by omega)] at ht_pow; exact inv_ne_zero hu ht_pow.symm
      exact ⟨t, ht0, by
        rw [hform t ht0, ite_eq_left_iff.mpr (fun h ↦ (h hev).elim),
          show M = (M - 1) + 1 by omega, pow_succ, ht_pow, ← mul_assoc, mul_inv_cancel₀ hu,
          one_mul]⟩
    · obtain ⟨t, ht_pow⟩ := IsAlgClosed.exists_pow_nat_eq u (Nat.succ_pos M)
      have ht0 : t ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow (Nat.succ_ne_zero M)] at ht_pow; exact hu ht_pow.symm
      exact ⟨t, ht0, by
        rw [hform t ht0, ite_eq_right_iff.mpr (fun h ↦ (hev h).elim), ← ht_pow, pow_succ,
          mul_right_comm, mul_inv_cancel₀ (pow_ne_zero M ht0), one_mul]⟩

private lemma cycleScaleSeq_ne_zero (κ : ι → ι) (a : ι → ℕ) {b : ι → K} (hb : ∀ j : ι, b j ≠ 0)
    (c : ι) {t : K} (ht : t ≠ 0) : ∀ r : ℕ, cycleScaleSeq κ a b c r t ≠ 0
  | 0 => ht
  | r + 1 => inv_ne_zero (mul_ne_zero (hb _) (pow_ne_zero _ (cycleScaleSeq_ne_zero κ a hb c ht r)))

private lemma cycleScaleSeq_periodic (κ : ι → ι) (a : ι → ℕ) (b : ι → K) {c : ι} {L : ℕ}
    (hcL : κ^[L] c = c) {t : K} (htL : cycleScaleSeq κ a b c L t = t) :
    ∀ r : ℕ, cycleScaleSeq κ a b c (r + L) t = cycleScaleSeq κ a b c r t
  | 0 => by simpa [cycleScaleSeq] using htL
  | r + 1 => by
    rw [Nat.succ_add, cycleScaleSeq, show κ^[r + L] c = κ^[r] c by
      rw [Function.iterate_add_apply, hcL], cycleScaleSeq_periodic κ a b hcL htL r, cycleScaleSeq]

private lemma cycleScaleSeq_congr_of_iterate_eq (κ : ι → ι) (a : ι → ℕ) (b : ι → K) {c : ι}
    (hc : IsPeriodic κ c) {t : K} (htL : cycleScaleSeq κ a b c (cycleLen κ c) t = t) {m₁ m₂ : ℕ}
    (hm : κ^[m₁] c = κ^[m₂] c) :
    cycleScaleSeq κ a b c m₁ t = cycleScaleSeq κ a b c m₂ t := by
  let L := cycleLen κ c
  have hmul : ∀ r q : ℕ, cycleScaleSeq κ a b c (r + L * q) t = cycleScaleSeq κ a b c r t :=
    fun r ↦ Nat.rec (by simp) fun q ih ↦ by
      rw [Nat.mul_succ, ← add_assoc, cycleScaleSeq_periodic κ a b hc.iterate_cycleLen htL, ih]
  have hmod : ∀ m : ℕ, cycleScaleSeq κ a b c m t = cycleScaleSeq κ a b c (m % L) t := fun m ↦ by
    conv_lhs => rw [← Nat.div_add_mod m L, add_comm]
    exact hmul (m % L) (m / L)
  have hdvd : ∀ x y : ℕ, x ≤ y → κ^[x] c = κ^[y] c → x % L = y % L := fun x y hxy hxy_eq ↦ by
    have hsub : κ^[y - x] c = c := (hc.iterate _).iterate_injective_on hc x
      (by rw [← Function.iterate_add_apply, add_comm x (y - x), Nat.sub_add_cancel hxy,
        hxy_eq.symm])
    obtain ⟨q, hq⟩ := (hc.cycleLen_dvd_iff (y - x)).mpr hsub
    rw [show y = x + L * q by dsimp [L] at hq ⊢; omega, Nat.add_mul_mod_self_left]
  rw [hmod m₁, hmod m₂]
  rcases le_total m₁ m₂ with hle | hle
  · rw [hdvd m₁ m₂ hle hm]
  · rw [hdvd m₂ m₁ hle hm.symm]

end CycleScaleHelpers

private def compSetoid {ι : Type*} (κ : ι → ι) : Setoid ι :=
  ⟨SameComponent κ, equivalence_sameComponent κ⟩

section ScalingFinite

variable {ι K : Type*} [Finite ι] [Field K] [IsAlgClosed K]

private noncomputable def periodicRootVal (κ : ι → ι) {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) {b : ι → K} (hb : ∀ j : ι, b j ≠ 0)
    (q : Quotient (compSetoid κ)) : K :=
  Classical.choose (exists_cycle_fixed_root κ ha hb (isPeriodic_cycleRoot κ q.out))

private noncomputable def periodicScale (κ : ι → ι) {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) {b : ι → K} (hb : ∀ j : ι, b j ≠ 0)
    (i : {x : ι // IsPeriodic κ x}) : K := by
  classical
  let q := Quotient.mk (compSetoid κ) i.1
  have hsc : SameComponent κ (cycleRoot κ q.out) i.1 :=
    (sameComponent_cycleRoot κ q.out).trans (Quotient.mk_out (s := compSetoid κ) i.1)
  exact cycleScaleSeq κ a b (cycleRoot κ q.out)
    (Nat.find (exists_iterate_eq_of_sameComponent_isPeriodic hsc i.2))
    (periodicRootVal κ ha hb q)

private lemma periodicScale_spec (κ : ι → ι) {a : ι → ℕ} (ha : ValidChoiceExponents κ a)
    {b : ι → K} (hb : ∀ j : ι, b j ≠ 0) :
    (∀ i : ι, ∀ hi : IsPeriodic κ i, periodicScale κ ha hb ⟨i, hi⟩ ≠ 0) ∧
    (∀ i : ι, ∀ hi : IsPeriodic κ i,
      b i * periodicScale κ ha hb ⟨i, hi⟩ ^ a i * periodicScale κ ha hb ⟨κ i, hi.apply⟩ = 1) := by
  classical
  have hroot : ∀ q, periodicRootVal κ ha hb q ≠ 0 ∧
      cycleScaleSeq κ a b (cycleRoot κ q.out) (cycleLen κ (cycleRoot κ q.out))
        (periodicRootVal κ ha hb q) = periodicRootVal κ ha hb q :=
    fun q ↦ Classical.choose_spec (exists_cycle_fixed_root κ ha hb (isPeriodic_cycleRoot κ q.out))
  refine ⟨fun i hi ↦ cycleScaleSeq_ne_zero κ a hb _
    (hroot (Quotient.mk (compSetoid κ) i)).1 _, fun i hi ↦ ?_⟩
  let q := Quotient.mk (compSetoid κ) i
  have hq_eq : Quotient.mk (compSetoid κ) (κ i) = q := Quotient.sound (sameComponent_apply_left κ i)
  have hsc : SameComponent κ (cycleRoot κ q.out) i :=
    (sameComponent_cycleRoot κ q.out).trans (Quotient.mk_out (s := compSetoid κ) i)
  let hex := exists_iterate_eq_of_sameComponent_isPeriodic hsc hi
  let m := Nat.find hex; have hm : κ^[m] (cycleRoot κ q.out) = i := Nat.find_spec hex
  let q' := Quotient.mk (compSetoid κ) (κ i)
  have hsc' : SameComponent κ (cycleRoot κ q'.out) (κ i) :=
    (sameComponent_cycleRoot κ q'.out).trans (Quotient.mk_out (s := compSetoid κ) (κ i))
  let hex' := exists_iterate_eq_of_sameComponent_isPeriodic hsc' hi.apply
  let m' := Nat.find hex'; have hm' : κ^[m'] (cycleRoot κ q'.out) = κ i := Nat.find_spec hex'
  have hseq_eq : periodicScale κ ha hb ⟨κ i, hi.apply⟩ =
      cycleScaleSeq κ a b (cycleRoot κ q.out) (m + 1) (periodicRootVal κ ha hb q) := by
    change cycleScaleSeq κ a b (cycleRoot κ q'.out) m' (periodicRootVal κ ha hb q') = _
    have hm'_q : κ^[m'] (cycleRoot κ q.out) = κ^[m + 1] (cycleRoot κ q.out) := by
      dsimp [q'] at hm'; rw [hq_eq] at hm'; rw [hm', Function.iterate_succ_apply', hm]
    simpa only [q', hq_eq] using cycleScaleSeq_congr_of_iterate_eq κ a b
      (isPeriodic_cycleRoot κ q.out) (hroot q).2 hm'_q
  change b i * cycleScaleSeq κ a b (cycleRoot κ q.out) m (periodicRootVal κ ha hb q) ^ a i *
    periodicScale κ ha hb ⟨κ i, hi.apply⟩ = 1
  rw [hseq_eq, cycleScaleSeq, hm]
  exact mul_inv_cancel₀ (mul_ne_zero (hb i)
    (pow_ne_zero (a i) (cycleScaleSeq_ne_zero κ a hb _ (hroot q).1 m)))

/-- Canonical nonzero diagonal variable rescaling normalizing `choicePoly K κ a b` to
`unitChoicePoly K κ a` over an algebraically closed field $K$. -/
noncomputable def choiceScaling (κ : ι → ι) {a : ι → ℕ} (ha : ValidChoiceExponents κ a)
    {b : ι → K} (hb : ∀ j : ι, b j ≠ 0) (j : ι) : K := by
  classical
  exact if hj : IsPeriodic κ j then periodicScale κ ha hb ⟨j, hj⟩
  else Classical.choose (IsAlgClosed.exists_pow_nat_eq
    (b j * choiceScaling κ ha hb (κ j))⁻¹ (n := a j) (by have := ha.one_le j; omega))
termination_by distToCycle κ j
decreasing_by have := distToCycle_apply_add_one hj; omega

/-- Every coordinate of `choiceScaling κ ha hb` is nonzero. -/
theorem choiceScaling_ne_zero (κ : ι → ι) {a : ι → ℕ} (ha : ValidChoiceExponents κ a) {b : ι → K}
    (hb : ∀ j : ι, b j ≠ 0) (j : ι) : choiceScaling κ ha hb j ≠ 0 := by
  classical
  have haux : ∀ d : ℕ, ∀ i : ι, distToCycle κ i = d → choiceScaling κ ha hb i ≠ 0 :=
    Nat.rec (fun i hi0 ↦ by
      have hi := (distToCycle_eq_zero_iff κ i).mp hi0
      rw [choiceScaling]; simp only [hi, ↓reduceDIte]
      exact (periodicScale_spec κ ha hb).1 i hi)
      fun d ih i hid ↦ by
        have hni : ¬ IsPeriodic κ i := fun h ↦ by
          rw [(distToCycle_eq_zero_iff κ i).mpr h] at hid; omega
        have hnext := ih (κ i) (by have := distToCycle_apply_add_one hni; omega)
        rw [choiceScaling]; simp only [hni, ↓reduceDIte]
        have hpow := Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq
          (b i * choiceScaling κ ha hb (κ i))⁻¹ (n := a i) (by have := ha.one_le i; omega))
        intro hz0; rw [hz0, zero_pow (by have := ha.one_le i; omega)] at hpow
        exact inv_ne_zero (mul_ne_zero (hb i) hnext) hpow.symm
  exact haux (distToCycle κ j) j rfl

/-- Pointwise monomial equation $b_j s_j^{a_j} s_{\kappa(j)} = 1$ satisfied by `choiceScaling`. -/
theorem mul_choiceScaling_pow_mul_eq_one (κ : ι → ι) {a : ι → ℕ} (ha : ValidChoiceExponents κ a)
    {b : ι → K} (hb : ∀ j : ι, b j ≠ 0) (j : ι) :
    b j * choiceScaling κ ha hb j ^ a j * choiceScaling κ ha hb (κ j) = 1 := by
  classical
  by_cases hj : IsPeriodic κ j
  · have h1 : choiceScaling κ ha hb j = periodicScale κ ha hb ⟨j, hj⟩ := by
      rw [choiceScaling]; simp only [hj, ↓reduceDIte]
    have h2 : choiceScaling κ ha hb (κ j) = periodicScale κ ha hb ⟨κ j, hj.apply⟩ := by
      rw [choiceScaling]; simp only [hj.apply, ↓reduceDIte]
    rw [h1, h2]; exact (periodicScale_spec κ ha hb).2 j hj
  · have h1 : choiceScaling κ ha hb j ^ a j = (b j * choiceScaling κ ha hb (κ j))⁻¹ := by
      conv_lhs => rw [choiceScaling]; simp only [hj, ↓reduceDIte]
      exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq
        (b j * choiceScaling κ ha hb (κ j))⁻¹ (n := a j) (by have := ha.one_le j; omega))
    rw [h1, mul_right_comm,
      mul_inv_cancel₀ (mul_ne_zero (hb j) (choiceScaling_ne_zero κ ha hb (κ j)))]

end ScalingFinite

/-- Rescaling `choicePoly K κ a b` by `choiceScaling κ ha hb` yields `unitChoicePoly K κ a`. -/
@[grind =] theorem rescale_choiceScaling_choicePoly {ι K : Type*} [Fintype ι] [Field K]
    [IsAlgClosed K] (κ : ι → ι) {a : ι → ℕ} (ha : ValidChoiceExponents κ a) {b : ι → K}
    (hb : ∀ j : ι, b j ≠ 0) :
    rescale (choiceScaling κ ha hb) (choicePoly K κ a b) = unitChoicePoly K κ a := by
  rw [rescale_choicePoly, unitChoicePoly]
  congr 1; ext j; exact mul_choiceScaling_pow_mul_eq_one κ ha hb j

/-- Over any algebraically closed field $K$, whenever `ValidChoiceExponents κ a` and $b_j \neq 0$
for all $j$, there exists a nonzero diagonal scaling $s : \iota \to K$ carrying
`choicePoly K κ a b` to `unitChoicePoly K κ a`. -/
theorem exists_rescale_choicePoly_eq_unitChoicePoly {ι K : Type*} [Fintype ι] [Field K]
    [IsAlgClosed K] (κ : ι → ι) {a : ι → ℕ} (ha : ValidChoiceExponents κ a) {b : ι → K}
    (hb : ∀ j : ι, b j ≠ 0) :
    ∃ s : ι → K, (∀ j : ι, s j ≠ 0) ∧
      rescale s (choicePoly K κ a b) = unitChoicePoly K κ a :=
  ⟨choiceScaling κ ha hb, choiceScaling_ne_zero κ ha hb, rescale_choiceScaling_choicePoly κ ha hb⟩

/-- Simultaneous normalization of `choicePoly K κ a b + ∑_{r ∈ S} c_r X^{d_r}`: diagonal rescaling
normalizes $f_\kappa$ to `unitChoicePoly K κ a` while scaling each additional monomial coefficient
$c_r$ by the nonzero scalar $\prod_j s_j^{d_{r, j}}$. -/
theorem exists_rescale_choicePoly_add_sum_monomial {ι α K : Type*} [Fintype ι] [Field K]
    [IsAlgClosed K] (κ : ι → ι) {a : ι → ℕ} (ha : ValidChoiceExponents κ a) {b : ι → K}
    (hb : ∀ j : ι, b j ≠ 0) (S : Finset α) (d : α → ι →₀ ℕ) (c : α → K) :
    ∃ (s : ι → K) (c' : α → K), (∀ j : ι, s j ≠ 0) ∧
      (∀ r ∈ S, c' r = ((d r).prod fun j m ↦ s j ^ m) * c r) ∧
      (∀ r ∈ S, c' r ≠ 0 ↔ c r ≠ 0) ∧
      rescale s (choicePoly K κ a b + ∑ r ∈ S, monomial (d r) (c r)) =
        unitChoicePoly K κ a + ∑ r ∈ S, monomial (d r) (c' r) := by
  let s := choiceScaling κ ha hb; have hs : ∀ j : ι, s j ≠ 0 := choiceScaling_ne_zero κ ha hb
  refine ⟨s, fun r ↦ ((d r).prod fun j m ↦ s j ^ m) * c r, hs, fun _ _ ↦ rfl, fun r _ ↦ ?_, ?_⟩
  · rw [mul_ne_zero_iff]; refine and_iff_right ?_
    rw [Finsupp.prod]; exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hs j)
  · rw [map_add, rescale_choiceScaling_choicePoly, map_sum]
    congr 1; exact Finset.sum_congr rfl fun r _ ↦ rescale_monomial s (d r) (c r)

end ChoicePolyScalingAlgClosed

/-! ### 3. Exponent Matrices, Rational & Cleared Weights, and Gluing Formulas -/

section ChoiceExponentMatrixAndWeights

/-- Square exponent matrix $A_{\kappa, a} \in M_\iota(\mathbb{N})$ whose $j$-th row is
`choiceExponent κ a j`. -/
noncomputable def choiceExponentMatrix {ι : Type*} (κ : ι → ι) (a : ι → ℕ) : Matrix ι ι ℕ :=
  Matrix.of fun j i ↦ choiceExponent κ a j i

/-- Definitional expansion of `choiceExponentMatrix`. -/
theorem choiceExponentMatrix_def {ι : Type*} (κ : ι → ι) (a : ι → ℕ) :
    choiceExponentMatrix κ a = Matrix.of fun j i ↦ choiceExponent κ a j i := by rfl

/-- Entry evaluation of `choiceExponentMatrix`. -/
@[simp, grind =] theorem choiceExponentMatrix_apply {ι : Type*} (κ : ι → ι) (a : ι → ℕ)
    (j i : ι) : choiceExponentMatrix κ a j i = choiceExponent κ a j i := by rfl

/-- Conditional `if`-formula for entries of `choiceExponentMatrix`. -/
theorem choiceExponentMatrix_apply_ite {ι : Type*} [DecidableEq ι] (κ : ι → ι) (a : ι → ℕ)
    (j i : ι) :
    choiceExponentMatrix κ a j i = (if j = i then a j else 0) + (if κ j = i then 1 else 0) :=
  choiceExponent_apply κ a j i

/-- `invertiblePoly` applied to `choiceExponentMatrix κ a` equals `unitChoicePoly R κ a`. -/
@[simp, grind =] theorem invertiblePoly_choiceExponentMatrix (R : Type*) [CommSemiring R]
    {ι : Type*} [Fintype ι] (κ : ι → ι) (a : ι → ℕ) :
    invertiblePoly R (choiceExponentMatrix κ a) = unitChoicePoly R κ a := by
  rw [invertiblePoly_def, unitChoicePoly_def, choicePoly_eq_sum_monomial]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
    (fun _ _ ↦ pow_zero _)]; rfl

/-- Matrix-vector product row formula: $(A_{\kappa, a} x)_j = a_j x_j + x_{\kappa(j)}$. -/
@[simp, grind =] theorem choiceExponentMatrix_mulVec_apply {ι R : Type*} [Fintype ι]
    [CommSemiring R] (κ : ι → ι) (a : ι → ℕ) (x : ι → R) (j : ι) :
    (((choiceExponentMatrix κ a).map (Nat.cast : ℕ → R)).mulVec x) j =
      (a j : R) * x j + x (κ j) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, choiceExponentMatrix_apply,
    choiceExponent_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm])
      (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]; simp
  · rw [Finset.sum_eq_single (κ j) (fun i _ hij ↦ by simp [hij.symm])
      (fun hj ↦ False.elim (hj (Finset.mem_univ (κ j))))]; simp

/-- Trivial kernel over $\mathbb{Q}$: under `ValidChoiceExponents κ a`, $A_{\kappa, a} x = 0$
implies $x = 0$. -/
theorem choiceExponentMatrix_mulVec_eq_zero {ι : Type*} [Fintype ι] {κ : ι → ι} {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) {x : ι → ℚ}
    (hx : ((choiceExponentMatrix κ a).map (Nat.cast : ℕ → ℚ)).mulVec x = 0) : x = 0 := by
  by_contra hne
  have hex : ∃ j₀ : ι, x j₀ ≠ 0 := by by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex
  obtain ⟨j, _, hj_max⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |x i|)
    ⟨j₀, Finset.mem_univ j₀⟩
  have hpos : 0 < |x j| := lt_of_lt_of_le (abs_pos.mpr hj₀) (hj_max j₀ (Finset.mem_univ j₀))
  have h0 := congrFun hx j; rw [choiceExponentMatrix_mulVec_apply, Pi.zero_apply] at h0
  by_cases hfix : κ j = j
  · rw [hfix] at h0
    have ha1 : (1 : ℚ) ≤ (a j : ℚ) := by exact_mod_cast ha.one_le j
    have hxj0 : x j = 0 := by nlinarith
    rw [hxj0, abs_zero] at hpos; exact lt_irrefl 0 hpos
  · have habs : (a j : ℚ) * |x j| ≤ |x j| := by
      rw [show (a j : ℚ) * |x j| = |(a j : ℚ) * x j| by rw [abs_mul, Nat.abs_cast],
        show (a j : ℚ) * x j = -x (κ j) by linarith, abs_neg]
      exact hj_max (κ j) (Finset.mem_univ (κ j))
    have ha2 : (2 : ℚ) ≤ (a j : ℚ) := by exact_mod_cast ha.two_le_of_ne hfix
    nlinarith

section DecidableWeights

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Under `ValidChoiceExponents κ a`, `choiceExponentMatrix κ a` is nonsingular
($\det A_{\kappa, a} \neq 0$). -/
theorem isNonsingularExponent_choiceExponentMatrix (κ : ι → ι) {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) : Matrix.IsNonsingularExponent (choiceExponentMatrix κ a) := by
  rw [Matrix.isNonsingularExponent_iff_rat_det_ne_zero]; intro hdet
  obtain ⟨x, hx0, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hx0 (choiceExponentMatrix_mulVec_eq_zero ha hMx)

/-- Defining linear equation $a_j q_j + q_{\kappa(j)} = 1$ for rational weights of
`choiceExponentMatrix κ a`. -/
theorem rationalWeight_choiceExponentMatrix_eq (κ : ι → ι) {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) (j : ι) :
    (a j : ℚ) * Matrix.rationalWeight (choiceExponentMatrix κ a) j +
      Matrix.rationalWeight (choiceExponentMatrix κ a) (κ j) = 1 := by
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply] using
    (choiceExponentMatrix_mulVec_apply κ a (Matrix.rationalWeight (choiceExponentMatrix κ a))
      j).symm.trans ((isNonsingularExponent_choiceExponentMatrix κ ha).sum_mul_rationalWeight j)

/-- At any fixed point $\kappa(j) = j$, the rational weight equals $(a_j + 1)^{-1}$. -/
theorem rationalWeight_choiceExponentMatrix_of_fixed (κ : ι → ι) {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) {j : ι} (hj : κ j = j) :
    Matrix.rationalWeight (choiceExponentMatrix κ a) j = ((a j + 1 : ℕ) : ℚ)⁻¹ := by
  have h := rationalWeight_choiceExponentMatrix_eq κ ha j; rw [hj] at h
  exact eq_inv_of_mul_eq_one_right (by push_cast; linarith)

/-- Uniqueness of the rational weight vector solving $a_j q_j + q_{\kappa(j)} = 1$ for all $j$. -/
theorem eq_rationalWeight_choiceExponentMatrix (κ : ι → ι) {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) {q : ι → ℚ}
    (hq : ∀ j : ι, (a j : ℚ) * q j + q (κ j) = 1) :
    q = Matrix.rationalWeight (choiceExponentMatrix κ a) :=
  (isNonsingularExponent_choiceExponentMatrix κ ha).eq_rationalWeight_of_sum_mul_eq_one fun j ↦ by
    simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply] using
      (choiceExponentMatrix_mulVec_apply κ a q j).trans (hq j)

/-- Strict positivity $0 < q_j$ of every rational variable weight under `ValidChoiceExponents`. -/
theorem rationalWeight_choiceExponentMatrix_pos (κ : ι → ι) {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) (j : ι) :
    0 < Matrix.rationalWeight (choiceExponentMatrix κ a) j := by
  let q := Matrix.rationalWeight (choiceExponentMatrix κ a)
  obtain ⟨jM, _, hjM⟩ := Finset.exists_max_image Finset.univ q ⟨j, Finset.mem_univ j⟩
  obtain ⟨jm, _, hjm⟩ := Finset.exists_min_image Finset.univ q ⟨j, Finset.mem_univ j⟩
  have hqm := rationalWeight_choiceExponentMatrix_eq κ ha jm
  have hM_lt_one : q jM < 1 := by
    by_contra hge; push Not at hge
    have hqM := rationalWeight_choiceExponentMatrix_eq κ ha jM
    by_cases hMfix : κ jM = jM
    · rw [hMfix] at hqM
      have haM1 : (1 : ℚ) ≤ (a jM : ℚ) := by exact_mod_cast ha.one_le jM
      change (a jM : ℚ) * q jM + q jM = 1 at hqM; nlinarith
    · have haM2 : (2 : ℚ) ≤ (a jM : ℚ) := by exact_mod_cast ha.two_le_of_ne hMfix
      have hm_neg : q jm ≤ -q jM := le_trans (hjm (κ jM) (Finset.mem_univ _))
        (by change (a jM : ℚ) * q jM + q (κ jM) = 1 at hqM; nlinarith)
      by_cases hmfix : κ jm = jm
      · rw [hmfix] at hqm
        have ham1 : (1 : ℚ) ≤ (a jm : ℚ) := by exact_mod_cast ha.one_le jm
        change (a jm : ℚ) * q jm + q jm = 1 at hqm; nlinarith
      · have ham2 : (2 : ℚ) ≤ (a jm : ℚ) := by exact_mod_cast ha.two_le_of_ne hmfix
        exact not_le_of_gt
          (show q jM < q (κ jm) by change (a jm : ℚ) * q jm + q (κ jm) = 1 at hqm; nlinarith)
          (hjM (κ jm) (Finset.mem_univ _))
  have hkM : q (κ jm) ≤ q jM := hjM (κ jm) (Finset.mem_univ _)
  have ham1 : (1 : ℚ) ≤ (a jm : ℚ) := by exact_mod_cast ha.one_le jm
  exact lt_of_lt_of_le (by change (a jm : ℚ) * q jm + q (κ jm) = 1 at hqm; nlinarith)
    (hjm j (Finset.mem_univ j))

/-- Strict upper bound $q_j < 1/2$ at any vertex with $2 \le a_j$. -/
theorem rationalWeight_choiceExponentMatrix_lt_half (κ : ι → ι) {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) {j : ι} (haj : 2 ≤ a j) :
    Matrix.rationalWeight (choiceExponentMatrix κ a) j < 1 / 2 := by
  have hq := rationalWeight_choiceExponentMatrix_eq κ ha j
  have hpos := rationalWeight_choiceExponentMatrix_pos κ ha (κ j)
  have hjpos := rationalWeight_choiceExponentMatrix_pos κ ha j
  have ha2 : (2 : ℚ) ≤ (a j : ℚ) := by exact_mod_cast haj
  nlinarith

/-- Upper bound $q_j \le 1/2$ for every rational variable weight under `ValidChoiceExponents`. -/
theorem rationalWeight_choiceExponentMatrix_le_half (κ : ι → ι) {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) (j : ι) :
    Matrix.rationalWeight (choiceExponentMatrix κ a) j ≤ 1 / 2 := by
  by_cases h2 : 2 ≤ a j
  · exact (rationalWeight_choiceExponentMatrix_lt_half κ ha h2).le
  · have hfix : κ j = j := by by_contra hne; exact h2 (ha.two_le_of_ne hne)
    have ha1 : a j = 1 := by have := ha.one_le j; omega
    rw [rationalWeight_choiceExponentMatrix_of_fixed κ ha hfix, ha1]; norm_num

/-- Equality $q_j = 1/2$ occurs if and only if $j$ is a fixed point with $a_j = 1$ (an isolated
quadratic summand $X_j^2$). -/
theorem rationalWeight_choiceExponentMatrix_eq_half_iff (κ : ι → ι) {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) (j : ι) :
    Matrix.rationalWeight (choiceExponentMatrix κ a) j = 1 / 2 ↔ κ j = j ∧ a j = 1 := by
  refine ⟨fun hq ↦ ?_, fun ⟨hfix, ha1⟩ ↦ by
    rw [rationalWeight_choiceExponentMatrix_of_fixed κ ha hfix, ha1]; norm_num⟩
  have hlt2 : ¬ 2 ≤ a j := fun h2 ↦
    (rationalWeight_choiceExponentMatrix_lt_half κ ha h2).ne hq
  exact ⟨by by_contra hne; exact hlt2 (ha.two_le_of_ne hne), by have := ha.one_le j; omega⟩

/-- Every `choiceExponentMatrix κ a` with valid choice exponents satisfies
`Matrix.HasPositiveRationalWeights`. -/
theorem hasPositiveRationalWeights_choiceExponentMatrix (κ : ι → ι) {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) :
    Matrix.HasPositiveRationalWeights (choiceExponentMatrix κ a) :=
  (Matrix.hasPositiveRationalWeights_iff _).mpr
    ⟨isNonsingularExponent_choiceExponentMatrix κ ha, rationalWeight_choiceExponentMatrix_pos κ ha⟩

/-- Strict positivity $0 < v_j$ of every cleared integer weight of `choiceExponentMatrix κ a`. -/
theorem clearedWeight_choiceExponentMatrix_pos (κ : ι → ι) {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) (j : ι) :
    0 < Matrix.clearedWeight (choiceExponentMatrix κ a) j :=
  (hasPositiveRationalWeights_choiceExponentMatrix κ ha).clearedWeight_pos j

/-- Strict upper bound $v_j < d$ on cleared integer weights under `ValidChoiceExponents`. -/
theorem clearedWeight_choiceExponentMatrix_lt_degree (κ : ι → ι) {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) (j : ι) :
    Matrix.clearedWeight (choiceExponentMatrix κ a) j <
      Matrix.clearedWeightDegree (choiceExponentMatrix κ a) := by
  let A := choiceExponentMatrix κ a
  have hlt : Matrix.rationalWeight A j < 1 :=
    lt_of_le_of_lt (rationalWeight_choiceExponentMatrix_le_half κ ha j) (by norm_num)
  have hcast : (Matrix.clearedWeight A j : ℚ) < (Matrix.clearedWeightDegree A : ℚ) := by
    rw [Matrix.clearedWeight_cast_eq (rationalWeight_choiceExponentMatrix_pos κ ha j).le]
    exact mul_lt_of_lt_one_right (Nat.cast_pos.mpr (Matrix.clearedWeightDegree_pos A)) hlt
  exact_mod_cast hcast

/-- Integer weight equation $a_j v_j + v_{\kappa(j)} = d$ for cleared weights of
`choiceExponentMatrix κ a`. -/
theorem mul_clearedWeight_choiceExponentMatrix_add_eq (κ : ι → ι) {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) (j : ι) :
    a j * Matrix.clearedWeight (choiceExponentMatrix κ a) j +
      Matrix.clearedWeight (choiceExponentMatrix κ a) (κ j) =
      Matrix.clearedWeightDegree (choiceExponentMatrix κ a) := by
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Nat.cast_id] using
    (choiceExponentMatrix_mulVec_apply (R := ℕ) κ a
      (Matrix.clearedWeight (choiceExponentMatrix κ a)) j).symm.trans
      ((hasPositiveRationalWeights_choiceExponentMatrix κ ha).sum_mul_clearedWeight j)

/-- `unitChoicePoly R κ a` is weighted homogeneous of degree `clearedWeightDegree`. -/
theorem isWeightedHomogeneous_unitChoicePoly (R : Type*) [CommSemiring R] (κ : ι → ι)
    {a : ι → ℕ} (ha : ValidChoiceExponents κ a) :
    (unitChoicePoly R κ a).IsWeightedHomogeneous
      (Matrix.clearedWeight (choiceExponentMatrix κ a))
      (Matrix.clearedWeightDegree (choiceExponentMatrix κ a)) := by
  rw [← invertiblePoly_choiceExponentMatrix]
  exact (hasPositiveRationalWeights_choiceExponentMatrix κ ha).isWeightedHomogeneous_invertiblePoly
    R

/-- `choicePoly R κ a b` is weighted homogeneous of degree `clearedWeightDegree`. -/
theorem isWeightedHomogeneous_choicePoly (R : Type*) [CommSemiring R] (κ : ι → ι) {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) (b : ι → R) :
    (choicePoly R κ a b).IsWeightedHomogeneous
      (Matrix.clearedWeight (choiceExponentMatrix κ a))
      (Matrix.clearedWeightDegree (choiceExponentMatrix κ a)) := by
  rw [choicePoly_eq_sum_monomial]
  refine Submodule.sum_mem (weightedHomogeneousSubmodule R
    (Matrix.clearedWeight (choiceExponentMatrix κ a))
    (Matrix.clearedWeightDegree (choiceExponentMatrix κ a))) fun j _ ↦
    isWeightedHomogeneous_monomial _ _ _ ?_
  rw [choiceExponent, map_add, Finsupp.weight_single, Finsupp.weight_single, one_smul, smul_eq_mul]
  exact mul_clearedWeight_choiceExponentMatrix_add_eq κ ha j

end DecidableWeights

/-- Adding a disjoint isolated quadratic vertex `Fin.last n` with fixed choice map and exponent $1$
adds the summand $X_n^2$ to `unitChoicePoly`. -/
theorem unitChoicePoly_addIsolatedQuadratic (R : Type*) [CommSemiring R] {n : ℕ}
    (κ₀ : Fin n → Fin n) (a₀ : Fin n → ℕ) :
    unitChoicePoly R (Fin.lastCases (Fin.last n) fun j ↦ (κ₀ j).castSucc) (Fin.lastCases 1 a₀) =
      rename Fin.castSucc (unitChoicePoly R κ₀ a₀) + X (Fin.last n) ^ 2 := by
  simp only [unitChoicePoly_eq_sum, Fin.sum_univ_castSucc, Fin.lastCases_castSucc,
    Fin.lastCases_last, map_sum, map_mul, map_pow, rename_X, pow_one, sq]

/-- Rational weight vector after adjoining an isolated quadratic vertex `Fin.last n` (`X_n^2`):
appends weight $1/2$ to `Matrix.rationalWeight (choiceExponentMatrix κ₀ a₀)`. -/
theorem rationalWeight_choiceExponentMatrix_addIsolatedQuadratic {n : ℕ} {κ₀ : Fin n → Fin n}
    {a₀ : Fin n → ℕ} (ha₀ : ValidChoiceExponents κ₀ a₀) :
    let q := Matrix.rationalWeight (choiceExponentMatrix κ₀ a₀)
    Matrix.rationalWeight (choiceExponentMatrix
      (Fin.lastCases (Fin.last n) fun j ↦ (κ₀ j).castSucc) (Fin.lastCases 1 a₀)) =
      Fin.lastCases (1 / 2) q := by
  intro q
  have ha_ext : ValidChoiceExponents (Fin.lastCases (Fin.last n) fun j ↦ (κ₀ j).castSucc)
      (Fin.lastCases 1 a₀) := validChoiceExponents_iff.mpr fun x ↦
    Fin.lastCases (by simp) (fun j ↦ by
      simp only [Fin.lastCases_castSucc]
      exact ⟨ha₀.one_le j, fun h ↦ ha₀.two_le_of_ne fun heq ↦ h (congrArg Fin.castSucc heq)⟩) x
  refine (eq_rationalWeight_choiceExponentMatrix _ ha_ext fun x ↦ ?_).symm
  refine Fin.lastCases ?_ (fun j ↦ ?_) x
  · simp; norm_num
  · simp only [Fin.lastCases_castSucc]
    exact rationalWeight_choiceExponentMatrix_eq κ₀ ha₀ j

/-- Rational weight transformation under gluing a quadratic vertex `Fin.last n` to a leaf
$t \in T_{\kappa_0}$ after halving $2 a_t \mapsto a_t$: $(2 q_t, (q_s)_{s \neq t}, 1/2 - q_t)$. -/
theorem rationalWeight_choiceExponentMatrix_gluePoint {n : ℕ} {κ₀ : Fin n → Fin n} {t : Fin n}
    (ht : t ∈ leaves κ₀) {a₀ : Fin n → ℕ} (ha₀ : ValidChoiceExponents κ₀ a₀) :
    let q := Matrix.rationalWeight (choiceExponentMatrix κ₀ (Function.update a₀ t (2 * a₀ t)))
    Matrix.rationalWeight (choiceExponentMatrix (gluePoint κ₀ t) (Fin.lastCases 2 a₀)) =
      Fin.lastCases (1 / 2 - q t) (Function.update q t (2 * q t)) := by
  intro q
  have ha_pre : ValidChoiceExponents κ₀ (Function.update a₀ t (2 * a₀ t)) :=
    validChoiceExponents_iff.mpr fun j ↦ by
      by_cases hjt : j = t
      · subst hjt; have := ha₀.one_le j; simp; omega
      · rw [Function.update_of_ne hjt]; exact validChoiceExponents_iff.mp ha₀ j
  have ha_glued : ValidChoiceExponents (gluePoint κ₀ t) (Fin.lastCases 2 a₀) :=
    validChoiceExponents_iff.mpr fun x ↦ Fin.lastCases (by simp) (fun j ↦ by
      simp only [gluePoint_castSucc, Fin.lastCases_castSucc]
      exact ⟨ha₀.one_le j, fun h ↦ ha₀.two_le_of_ne fun heq ↦ h (congrArg Fin.castSucc heq)⟩) x
  refine (eq_rationalWeight_choiceExponentMatrix (gluePoint κ₀ t) ha_glued fun x ↦ ?_).symm
  refine Fin.lastCases ?_ (fun j ↦ ?_) x
  · simp only [Fin.lastCases_last, gluePoint_last, Fin.lastCases_castSucc, Function.update_self]
    ring
  · simp only [Fin.lastCases_castSucc, gluePoint_castSucc,
      Function.update_of_ne ((mem_leaves_iff κ₀ t).mp ht j)]
    have hq := rationalWeight_choiceExponentMatrix_eq κ₀ ha_pre j
    by_cases hjt : j = t
    · subst hjt; simp only [Function.update_self] at hq ⊢; push_cast at hq; linarith
    · rw [Function.update_of_ne hjt] at hq ⊢; exact hq

end ChoiceExponentMatrixAndWeights

/-! ### 4. Origin Non-Degeneracy of Choice Polynomials and Invertibility Characterization -/

section InvertibleNonDegeneracyCriterion

private lemma eval_pderiv_unitChoicePoly {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (κ : ι → ι) (a : ι → ℕ) (s : ι) (x : ι → R) :
    (pderiv s (unitChoicePoly R κ a)).eval x =
      (if κ s = s then ((a s + 1 : ℕ) : R) * x s ^ a s
        else (a s : R) * x s ^ (a s - 1) * x (κ s)) +
      ∑ i ∈ Finset.univ.filter (fun i ↦ i ≠ s ∧ κ i = s), x i ^ a i := by
  rw [unitChoicePoly_eq_sum, map_sum, eval_sum]
  have hterm : ∀ i : ι, (pderiv s ((X i : MvPolynomial ι R) ^ a i * X (κ i))).eval x =
      if i = s then
        (if κ s = s then ((a s + 1 : ℕ) : R) * x s ^ a s
          else (a s : R) * x s ^ (a s - 1) * x (κ s))
      else if κ i = s then x i ^ a i else 0 := fun i ↦ by
    by_cases his : i = s
    · subst his; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      by_cases hks : κ i = i
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hks).elim, hks, ← pow_succ, Derivation.leibniz_pow,
          pderiv_X_self]
        simp [nsmul_eq_mul]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hks h).elim, Derivation.leibniz, Derivation.leibniz_pow,
          pderiv_X_self, pderiv_X_of_ne hks]
        simp [nsmul_eq_mul, mul_comm]
    · rw [ite_eq_right_iff.mpr fun h ↦ (his h).elim, Derivation.leibniz, Derivation.leibniz_pow,
        pderiv_X_of_ne his]
      by_cases hki : κ i = s
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hki).elim, hki, pderiv_X_self]; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ (hki h).elim, pderiv_X_of_ne hki]; simp
  simp_rw [hterm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  congr 1
  rw [Finset.sum_congr rfl fun i hi ↦
    ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_erase.mp hi).1 h).elim, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext i; simp [and_comm]) fun _ _ ↦ rfl

private lemma eval_zero_pderiv_unitChoicePoly {ι R : Type*} [Fintype ι] [CommSemiring R]
    {κ : ι → ι} {a : ι → ℕ} (ha : ValidChoiceExponents κ a) (s : ι) :
    (pderiv s (unitChoicePoly R κ a)).eval 0 = 0 := by
  classical
  rw [eval_pderiv_unitChoicePoly]
  have h1 : (if κ s = s then ((a s + 1 : ℕ) : R) * (0 : R) ^ a s
      else (a s : R) * (0 : R) ^ (a s - 1) * 0) = 0 := by
    split_ifs <;> simp [zero_pow (show a s ≠ 0 by have := ha.one_le s; omega)]
  have h2 : (∑ i ∈ Finset.univ.filter (fun i ↦ i ≠ s ∧ κ i = s), (0 : R) ^ a i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ zero_pow (by have := ha.one_le i; omega)
  simp only [Pi.zero_apply]
  rw [h1, h2, add_zero]

private lemma hasAtMostOneIncomingArrow_of_isolated_crit {ι K : Type*} [Fintype ι] [Field K]
    [IsAlgClosed K] {κ : ι → ι} {a : ι → ℕ} (ha : ValidChoiceExponents κ a)
    (hiso : ∀ x : ι → K, (∀ s : ι, (pderiv s (unitChoicePoly K κ a)).eval x = 0) → x = 0) :
    HasAtMostOneIncomingArrow κ := by
  classical
  rw [hasAtMostOneIncomingArrow_iff]
  intro j₁ j₂ hj₁ hj₂ hκeq; by_contra hne
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (n := a j₂)
    (by have := ha.one_le j₂; omega)
  let x : ι → K := fun k ↦ if k = j₁ then (1 : K) else if k = j₂ then z else 0
  have hx1 : x j₁ = 1 := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
  refine (fun h0 : x = 0 ↦ one_ne_zero (hx1 ▸ congrFun h0 j₁)) (hiso x fun s ↦ ?_)
  rw [eval_pderiv_unitChoicePoly κ a s x]
  let m := κ j₁; have hm2 : m ≠ j₂ := hκeq.trans_ne hj₂
  have hxm : x m = 0 := by simp [x, m, hj₁, hm2]
  have hfirst : (if κ s = s then ((a s + 1 : ℕ) : K) * x s ^ a s
      else (a s : K) * x s ^ (a s - 1) * x (κ s)) = 0 := by
    by_cases hs1 : s = j₁
    · subst hs1
      rw [ite_eq_right_iff.mpr fun h ↦ (hj₁ h).elim, show x (κ s) = 0 from hxm, mul_zero]
    · by_cases hs2 : s = j₂
      · subst hs2
        rw [ite_eq_right_iff.mpr fun h ↦ (hj₂ h).elim, ← hκeq, show x (κ j₁) = 0 from hxm,
          mul_zero]
      · have hxs : x s = 0 := by simp [x, hs1, hs2]
        split_ifs with hfix
        · simp [hxs, zero_pow (show a s ≠ 0 by have := ha.one_le s; omega)]
        · simp [hxs, zero_pow (show a s - 1 ≠ 0 by have := ha.two_le_of_ne hfix; omega)]
  have hsecond : (∑ i ∈ Finset.univ.filter (fun i ↦ i ≠ s ∧ κ i = s), x i ^ a i) = 0 := by
    by_cases hsm : s = m
    · subst hsm
      have hj1_mem : j₁ ∈ Finset.univ.filter (fun i ↦ i ≠ m ∧ κ i = m) := by simp [Ne.symm hj₁, m]
      have hj2_mem : j₂ ∈ (Finset.univ.filter (fun i ↦ i ≠ m ∧ κ i = m)).erase j₁ := by
        simp [Ne.symm hne, Ne.symm hm2, ← hκeq, m]
      rw [← Finset.add_sum_erase _ _ hj1_mem, ← Finset.add_sum_erase _ _ hj2_mem]
      have hrest : (∑ i ∈ ((Finset.univ.filter (fun i ↦ i ≠ m ∧ κ i = m)).erase j₁).erase j₂,
          x i ^ a i) = 0 := Finset.sum_eq_zero fun i hi ↦ by
        rw [show x i = 0 by simp [x, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1,
          (Finset.mem_erase.mp hi).1], zero_pow (by have := ha.one_le i; omega)]
      rw [hrest, add_zero, hx1, one_pow, show x j₂ = z by simp [x, Ne.symm hne], hz, add_neg_cancel]
    · refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hki : κ i = s := (Finset.mem_filter.mp hi).2.2
      have hi1 : i ≠ j₁ := fun h ↦ hsm (hki.symm.trans (congrArg κ h))
      have hi2 : i ≠ j₂ := fun h ↦ hsm (hki.symm.trans ((congrArg κ h).trans hκeq.symm))
      rw [show x i = 0 by simp [x, hi1, hi2], zero_pow (by have := ha.one_le i; omega)]
  rw [hfirst, hsecond, add_zero]

private lemma isolated_crit_of_hasAtMostOneIncomingArrow {ι K : Type*} [Fintype ι] [Field K]
    [CharZero K] {κ : ι → ι} {a : ι → ℕ} (ha : ValidChoiceExponents κ a)
    (hin : HasAtMostOneIncomingArrow κ) (x : ι → K)
    (hx : ∀ s : ι, (pderiv s (unitChoicePoly K κ a)).eval x = 0) : x = 0 := by
  classical
  have hin' := (hasAtMostOneIncomingArrow_iff κ).mp hin
  by_contra hx_ne
  let S : Finset ι := Finset.univ.filter fun u ↦ x u ≠ 0
  have hS_ne : S.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    exact hx_ne (funext fun i ↦ by
      by_contra hxi; exact Finset.notMem_empty i (hempty ▸ Finset.mem_filter.mpr ⟨by simp, hxi⟩))
  have hclosed : ∀ u ∈ S, κ u ∈ S := fun u hu ↦ by
    have hxu : x u ≠ 0 := (Finset.mem_filter.mp hu).2; by_contra hku_not
    have hxku : x (κ u) = 0 := by
      by_contra hnz; exact hku_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
    have hku_ne : κ u ≠ u := fun heq ↦ hxu (heq ▸ hxku)
    have hpd := hx (κ u); rw [eval_pderiv_unitChoicePoly κ a (κ u) x] at hpd
    have hf0 : (if κ (κ u) = κ u then ((a (κ u) + 1 : ℕ) : K) * x (κ u) ^ a (κ u)
        else (a (κ u) : K) * x (κ u) ^ (a (κ u) - 1) * x (κ (κ u))) = 0 := by
      split_ifs with hfix
      · simp [hxku, zero_pow (show a (κ u) ≠ 0 by have := ha.one_le (κ u); omega)]
      · simp [hxku, zero_pow (show a (κ u) - 1 ≠ 0 by have := ha.two_le_of_ne hfix; omega)]
    have hfilt : Finset.univ.filter (fun i ↦ i ≠ κ u ∧ κ i = κ u) = {u} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨hne, hki⟩ ↦ hin' i u (fun hi ↦ hne (hi.symm.trans hki)) hku_ne hki,
        fun hi ↦ ⟨hi ▸ hku_ne.symm, hi ▸ rfl⟩⟩
    rw [hf0, zero_add, hfilt, Finset.sum_singleton] at hpd; exact pow_ne_zero (a u) hxu hpd
  have hpred : ∀ u ∈ S, ∃ r ∈ S, r ≠ u ∧ κ r = u := fun u hu ↦ by
    have hxu : x u ≠ 0 := (Finset.mem_filter.mp hu).2
    have hxku : x (κ u) ≠ 0 := (Finset.mem_filter.mp (hclosed u hu)).2
    have hpd := hx u; rw [eval_pderiv_unitChoicePoly κ a u x] at hpd
    have hfnz : (if κ u = u then ((a u + 1 : ℕ) : K) * x u ^ a u
        else (a u : K) * x u ^ (a u - 1) * x (κ u)) ≠ 0 := by
      split_ifs
      · exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) (pow_ne_zero _ hxu)
      · exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by have := ha.one_le u; omega))
          (pow_ne_zero _ hxu)) hxku
    obtain ⟨r, hr_mem, hr_pow⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (s := Finset.univ.filter (fun i ↦ i ≠ u ∧ κ i = u)) (f := fun i ↦ x i ^ a i)
      (fun h0 ↦ hfnz (by rwa [h0, add_zero] at hpd))
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r,
      fun h0 ↦ hr_pow (by rw [h0, zero_pow (by have := ha.one_le r; omega)])⟩,
      (Finset.mem_filter.mp hr_mem).2⟩
  have hper : ∀ u ∈ S, IsPeriodic κ u := fun u₀ hu₀ ↦ by
    by_contra hni₀
    obtain ⟨u, huS, hu_max⟩ := Finset.exists_max_image S (distToCycle κ) hS_ne
    have hd_pos : 0 < distToCycle κ u := lt_of_lt_of_le
      (Nat.pos_of_ne_zero fun h0 ↦ hni₀ ((distToCycle_eq_zero_iff κ u₀).mp h0)) (hu_max u₀ hu₀)
    obtain ⟨r, hrS, _, hkr⟩ := hpred u huS
    have hnr : ¬ IsPeriodic κ r := fun hrp ↦ by
      rw [(distToCycle_eq_zero_iff κ u).mpr (hkr ▸ hrp.apply)] at hd_pos; omega
    have hstep := distToCycle_apply_add_one hnr; rw [hkr] at hstep; have := hu_max r hrS; omega
  have hnofix : ∀ u ∈ S, κ u ≠ u := fun u hu hfix ↦
    let ⟨r, hrS, hru, hkr⟩ := hpred u hu
    hru ((hper r hrS).injective_on (hper u hu) (hkr.trans hfix.symm))
  obtain ⟨c, hcS⟩ := hS_ne; have hc_per : IsPeriodic κ c := hper c hcS
  let L := cycleLen κ c
  have hL2 : 2 ≤ L := by
    have := hc_per.cycleLen_pos
    have : L ≠ 1 := fun h1 ↦ hnofix c hcS ((cycleLen_eq_one_iff κ c).mp h1); omega
  have hc_iter_mem : ∀ m : ℕ, κ^[m] c ∈ S := fun m ↦
    Nat.rec hcS (fun m ih ↦ by rw [Function.iterate_succ_apply']; exact hclosed _ ih) m
  let w : ℕ → K := fun m ↦ x (κ^[m] c) ^ a (κ^[m] c) * x (κ (κ^[m] c))
  have hw0_nz : w 0 ≠ 0 := mul_ne_zero (pow_ne_zero _ (Finset.mem_filter.mp hcS).2)
    (Finset.mem_filter.mp (hc_iter_mem 1)).2
  have hwL : w L = w 0 := by dsimp [w, L]; rw [hc_per.iterate_cycleLen]
  have hstep_w : ∀ m : ℕ, w m = -(a (κ^[m + 1] c) : K) * w (m + 1) := fun m ↦ by
    let u := κ^[m + 1] c
    have hu_eq : κ (κ^[m] c) = u := (Function.iterate_succ_apply' κ m c).symm
    have hmu_ne : κ^[m] c ≠ u := fun h ↦ hnofix (κ^[m] c) (hc_iter_mem m) (hu_eq.trans h.symm)
    have hpd := hx u
    rw [eval_pderiv_unitChoicePoly κ a u x,
      ite_eq_right_iff.mpr fun h ↦ (hnofix u (hc_iter_mem (m + 1)) h).elim] at hpd
    have hfilt : Finset.univ.filter (fun i ↦ i ≠ u ∧ κ i = u) = {κ^[m] c} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨hiu, hki⟩ ↦ hin' i (κ^[m] c) (fun hi ↦ hiu (hi.symm.trans hki))
        (fun hm ↦ hmu_ne (hm.symm.trans hu_eq)) (hki.trans hu_eq.symm),
        fun hi ↦ ⟨hi ▸ hmu_ne, hi ▸ hu_eq⟩⟩
    rw [hfilt, Finset.sum_singleton] at hpd
    have hmul := congrArg (· * x u) hpd; simp only [zero_mul, add_mul] at hmul
    have hpow_u : x u ^ (a u - 1) * x u = x u ^ a u := by
      rw [← pow_succ, Nat.sub_add_cancel (ha.one_le u)]
    have hrew : (a u : K) * x u ^ (a u - 1) * x (κ u) * x u = (a u : K) * w (m + 1) := by
      change _ = (a u : K) * (x u ^ a u * x (κ u)); rw [← hpow_u]; ring
    rw [hrew, show x (κ^[m] c) ^ a (κ^[m] c) * x u = w m by dsimp [w]; rw [hu_eq]] at hmul
    rw [neg_mul]; exact eq_neg_of_add_eq_zero_right hmul
  have hprod_w : ∀ r : ℕ, w 0 = (∏ m ∈ Finset.range r, -(a (κ^[m + 1] c) : K)) * w r :=
    Nat.rec (by simp) fun r ih ↦ by rw [ih, hstep_w r, Finset.prod_range_succ, mul_assoc]
  have hL_eq := hprod_w L; rw [hwL] at hL_eq
  have hprod_one : (∏ m ∈ Finset.range L, -(a (κ^[m + 1] c) : K)) = 1 :=
    mul_right_cancel₀ hw0_nz (by rw [one_mul]; exact hL_eq.symm)
  have hint_one : (∏ m ∈ Finset.range L, -(a (κ^[m + 1] c) : ℤ)) = 1 :=
    (Int.cast_eq_one (α := K)).mp (by simpa [Int.cast_prod] using hprod_one)
  have hnat_one : (∏ m ∈ Finset.range L, a (κ^[m + 1] c)) = 1 := by
    have habs := congrArg Int.natAbs hint_one
    rwa [Int.natAbs_prod, show (1 : ℤ).natAbs = 1 from rfl, Finset.prod_congr rfl fun m _ ↦ by
      rw [Int.natAbs_neg, Int.natAbs_natCast]] at habs
  have hge4 : 4 ≤ ∏ m ∈ Finset.range L, a (κ^[m + 1] c) :=
    le_trans (show 2 ^ 2 ≤ 2 ^ (Finset.range L).card by
      rw [Finset.card_range]; exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mpr hL2)
      (Finset.pow_card_le_prod _ _ 2 fun m _ ↦ ha.two_le_of_ne (hnofix _ (hc_iter_mem (m + 1))))
  omega

/-- Over an algebraically closed field of characteristic zero, `unitChoicePoly K κ a` with valid
choice exponents is non-degenerate at the origin if and only if every vertex of $\Gamma_\kappa$ has
at most one drawn incoming arrow. -/
theorem isNonDegenerateAtOrigin_unitChoicePoly_iff {ι K : Type*} [Fintype ι] [Field K]
    [CharZero K] [IsAlgClosed K] (κ : ι → ι) {a : ι → ℕ} (ha : ValidChoiceExponents κ a) :
    (unitChoicePoly K κ a).IsNonDegenerateAtOrigin ↔ HasAtMostOneIncomingArrow κ := by
  refine ⟨fun hnd ↦ hasAtMostOneIncomingArrow_of_isolated_crit ha fun x hx ↦
    hnd.eq_zero_of_pderiv hx, fun hin ↦ isNonDegenerateAtOrigin_iff.mpr fun x ↦
    ⟨isolated_crit_of_hasAtMostOneIncomingArrow ha hin x, fun hx s ↦
      hx ▸ eval_zero_pderiv_unitChoicePoly ha s⟩⟩

private lemma choicePoly_eq_sum_choiceExponentMatrix {ι R : Type*} [Fintype ι] [CommSemiring R]
    (κ : ι → ι) (a : ι → ℕ) (b : ι → R) :
    choicePoly R κ a b =
      ∑ j : ι, C (b j) * ∏ i : ι, (X i : MvPolynomial ι R) ^ choiceExponentMatrix κ a j i := by
  rw [choicePoly_eq_sum_monomial]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [monomial_eq, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  rfl

/-- Over an algebraically closed field of characteristic zero, a choice polynomial
`choicePoly K κ a b` with valid exponents and nonzero coefficients is an invertible singularity if
and only if `HasAtMostOneIncomingArrow κ`. -/
theorem isInvertibleSingularity_choicePoly_iff {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [CharZero K] [IsAlgClosed K] (κ : ι → ι) {a : ι → ℕ}
    (ha : ValidChoiceExponents κ a) {b : ι → K} (hb : ∀ j, b j ≠ 0) :
    IsInvertibleSingularity (choicePoly K κ a b) ↔ HasAtMostOneIncomingArrow κ := by
  have hnd_iff : (choicePoly K κ a b).IsNonDegenerateAtOrigin ↔ HasAtMostOneIncomingArrow κ := by
    rw [← isNonDegenerateAtOrigin_rescale_iff (choiceScaling_ne_zero κ ha hb),
      rescale_choiceScaling_choicePoly, isNonDegenerateAtOrigin_unitChoicePoly_iff κ ha]
  refine ⟨fun hinv ↦ hnd_iff.mp (isInvertibleSingularity_iff.mp hinv).1, fun hin ↦ ?_⟩
  exact isInvertibleSingularity_iff.mpr
    ⟨hnd_iff.mpr hin,
      ⟨_, _, Matrix.clearedWeightDegree_pos (choiceExponentMatrix κ a),
        fun j ↦ clearedWeight_choiceExponentMatrix_pos κ ha j,
        isWeightedHomogeneous_choicePoly K κ ha b⟩,
      b, choiceExponentMatrix κ a, hb, isNonsingularExponent_choiceExponentMatrix κ ha,
      choicePoly_eq_sum_choiceExponentMatrix κ a b⟩

private lemma support_add_eq_of_disjoint {ι R : Type*} [CommSemiring R] [DecidableEq ι]
    {p q : MvPolynomial ι R} (h : Disjoint p.support q.support) :
    (p + q).support = p.support ∪ q.support := by
  ext d; simp only [mem_support_iff, Finset.mem_union]
  have hcoeff : (p + q).coeff d = p.coeff d + q.coeff d := rfl
  rw [hcoeff]
  by_cases hp : p.coeff d = 0
  · simp [hp]
  · have hq : q.coeff d = 0 :=
      notMem_support_iff.mp (Finset.disjoint_left.mp h (mem_support_iff.mpr hp))
    simp [hp, hq]

/-- Characterization of invertible singularities via choice polynomials: a non-degenerate
weighted-homogeneous polynomial $f$ with $v_i < d$ and no mixed quadratic terms over an
algebraically closed field is invertible if and only if $f = f_\kappa$ for some choice map
$\kappa$, valid choice exponents $a$, and nonzero coefficients $b$. -/
theorem isInvertibleSingularity_iff_exists_choicePoly {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [IsAlgClosed K] {v : ι → ℕ} {d : ℕ} {f : MvPolynomial ι K}
    (hv_lt : ∀ i, v i < d) (hf_wh : f.IsWeightedHomogeneous v d)
    (hf_nd : f.IsNonDegenerateAtOrigin) (hf_nomix : NoMixedQuadraticTerm f) :
    IsInvertibleSingularity f ↔
      ∃ (κ : ι → ι) (a : ι → ℕ) (b : ι → K),
        ValidChoiceExponents κ a ∧ (∀ j, b j ≠ 0) ∧ f = choicePoly K κ a b := by
  refine ⟨fun hinv ↦ ?_, fun ⟨κ, a, b, ha, hb, hf_eq⟩ ↦ ?_⟩
  · obtain ⟨κ, hκ⟩ := exists_choiceMap_of_satisfiesC2
      (satisfiesC2_of_isNonDegenerateAtOrigin hv_lt hf_wh hf_nd)
    obtain ⟨a, b, fAdd, ha, hb, hdisj, hdecomp⟩ :=
      exists_choiceDecomposition hv_lt hf_wh hf_nomix hκ
    have hcard_f : f.support.card = Fintype.card ι :=
      support_card_eq_of_isInvertibleSingularity hinv
    have hcard_c : (choicePoly K κ a b).support.card = Fintype.card ι := by
      rw [support_choicePoly ha hb, card_choiceSupport ha]
    have hsupp : f.support = (choicePoly K κ a b).support ∪ fAdd.support := by
      rw [hdecomp]; exact support_add_eq_of_disjoint hdisj
    have hadd_card : fAdd.support.card = 0 := by
      have hu := Finset.card_union_of_disjoint hdisj; rw [← hsupp, hcard_f, hcard_c] at hu; omega
    have hfAdd0 : fAdd = 0 := support_eq_empty.mp (Finset.card_eq_zero.mp hadd_card)
    exact ⟨κ, a, b, ha, hb, by rw [hdecomp, hfAdd0, add_zero]⟩
  · exact isInvertibleSingularity_iff.mpr
      ⟨hf_nd,
        ⟨_, _, Matrix.clearedWeightDegree_pos (choiceExponentMatrix κ a),
          fun j ↦ clearedWeight_choiceExponentMatrix_pos κ ha j,
          by rw [hf_eq]; exact isWeightedHomogeneous_choicePoly K κ ha b⟩,
        b, choiceExponentMatrix κ a, hb,
        isNonsingularExponent_choiceExponentMatrix κ ha,
        hf_eq.trans (choicePoly_eq_sum_choiceExponentMatrix κ a b)⟩

end InvertibleNonDegeneracyCriterion

/-! ### 5. Three-Variable AGV Families and Divisibility Analysis -/

section AgvThreeVariableFamilies

/-- Among the seven canonical 3-variable choice maps `agvCanonicalMaps`, precisely the five maps
`agvMap1`, `agvMap2`, `agvMap4`, `agvMap5`, and `agvMap7` satisfy `HasAtMostOneIncomingArrow`
(giving invertible choice polynomials), while `agvMap3` (`r = 2`) and `agvMap6` (`r = 5`) do not.
-/
theorem hasAtMostOneIncomingArrow_agvCanonicalMaps_iff (r : Fin 7) :
    HasAtMostOneIncomingArrow (agvCanonicalMaps r) ↔ r ≠ 2 ∧ r ≠ 5 := by
  rw [hasAtMostOneIncomingArrow_iff, agvCanonicalMaps_def, agvMap1_def, agvMap2_def, agvMap3_def,
    agvMap4_def, agvMap5_def, agvMap6_def, agvMap7_def]
  revert r; decide

/-- Rational weight vector and divisibility condition for the third AGV family
$f_3 = x_0^{a_1} x_1 + x_1^{a_2} + x_2^{a_3} x_1 + \varepsilon x_0^{b_1} x_2^{b_3}$
(choice map `agvMap3`, exponents `![a₁, a₂ - 1, a₃]`): existence of an additional monomial
$x_0^{b_1} x_2^{b_3}$ of rational weight $1$ implies $(a_2 - 1) \mid \mathrm{lcm}(a_1, a_3)$. -/
theorem agv_f3_rationalWeight_and_divisibility {a₁ a₂ a₃ : ℕ} (ha₁ : 2 ≤ a₁) (ha₂ : 2 ≤ a₂)
    (ha₃ : 2 ≤ a₃) :
    let a : Fin 3 → ℕ := ![a₁, a₂ - 1, a₃]
    let q : Fin 3 → ℚ := Matrix.rationalWeight (choiceExponentMatrix agvMap3 a)
    q = ![((a₂ : ℚ) - 1) / ((a₁ : ℚ) * a₂), (a₂ : ℚ)⁻¹, ((a₂ : ℚ) - 1) / ((a₃ : ℚ) * a₂)] ∧
      ∀ b₁ b₃ : ℕ, (b₁ : ℚ) * q 0 + (b₃ : ℚ) * q 2 = 1 → (a₂ - 1) ∣ Nat.lcm a₁ a₃ := by
  intro a q
  have ha : ValidChoiceExponents agvMap3 a := validChoiceExponents_iff.mpr fun j ↦ by
    fin_cases j <;> (simp [a, agvMap3_def]; omega)
  have ha₁0 : (a₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha₂0 : (a₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha₃0 : (a₃ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq : q = ![((a₂ : ℚ) - 1) / ((a₁ : ℚ) * a₂), (a₂ : ℚ)⁻¹,
      ((a₂ : ℚ) - 1) / ((a₃ : ℚ) * a₂)] :=
    (eq_rationalWeight_choiceExponentMatrix agvMap3 ha fun j ↦ by
      rw [agvMap3_def]; fin_cases j
      · change (a₁ : ℚ) * (((a₂ : ℚ) - 1) / ((a₁ : ℚ) * a₂)) + (a₂ : ℚ)⁻¹ = 1
        field_simp; ring
      · change ((a₂ - 1 : ℕ) : ℚ) * (a₂ : ℚ)⁻¹ + (a₂ : ℚ)⁻¹ = 1
        rw [Nat.cast_sub (by omega : 1 ≤ a₂), Nat.cast_one]; field_simp; ring
      · change (a₃ : ℚ) * (((a₂ : ℚ) - 1) / ((a₃ : ℚ) * a₂)) + (a₂ : ℚ)⁻¹ = 1
        field_simp; ring).symm
  refine ⟨hq, fun b₁ b₃ hwt ↦ ?_⟩
  have hwt' : (b₁ : ℚ) * (((a₂ : ℚ) - 1) / ((a₁ : ℚ) * a₂)) +
      (b₃ : ℚ) * (((a₂ : ℚ) - 1) / ((a₃ : ℚ) * a₂)) = 1 := by
    rw [hq] at hwt; exact hwt
  set L := Nat.lcm a₁ a₃
  have hdvd1 : a₁ ∣ L := Nat.dvd_lcm_left a₁ a₃
  have hdvd3 : a₃ ∣ L := Nat.dvd_lcm_right a₁ a₃
  have hmul : (a₂ - 1) * (b₁ * (L / a₁) + b₃ * (L / a₃)) = a₂ * L := by
    have hq_eq : ((a₂ : ℚ) - 1) * ((b₁ : ℚ) * ((L / a₁ : ℕ) : ℚ) +
        (b₃ : ℚ) * ((L / a₃ : ℕ) : ℚ)) = (a₂ : ℚ) * (L : ℚ) := by
      have h1 : ((L / a₁ : ℕ) : ℚ) = (L : ℚ) / (a₁ : ℚ) := Nat.cast_div hdvd1 ha₁0
      have h3 : ((L / a₃ : ℕ) : ℚ) = (L : ℚ) / (a₃ : ℚ) := Nat.cast_div hdvd3 ha₃0
      rw [h1, h3]
      have hclear := congrArg (· * ((a₂ : ℚ) * (L : ℚ))) hwt'
      have hident : ((a₂ : ℚ) - 1) * ((b₁ : ℚ) * ((L : ℚ) / (a₁ : ℚ)) +
          (b₃ : ℚ) * ((L : ℚ) / (a₃ : ℚ))) =
          ((b₁ : ℚ) * (((a₂ : ℚ) - 1) / ((a₁ : ℚ) * a₂)) +
            (b₃ : ℚ) * (((a₂ : ℚ) - 1) / ((a₃ : ℚ) * a₂))) * ((a₂ : ℚ) * (L : ℚ)) := by
        field_simp
      linarith
    have hcast : (((a₂ - 1) * (b₁ * (L / a₁) + b₃ * (L / a₃)) : ℕ) : ℚ) =
        ((a₂ * L : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ a₂)]; exact hq_eq
    exact_mod_cast hcast
  have hcop : Nat.Coprime (a₂ - 1) a₂ := by
    have hsub : a₂ = (a₂ - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ a₂)).symm
    rw [hsub]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  exact hcop.dvd_of_dvd_mul_left ⟨b₁ * (L / a₁) + b₃ * (L / a₃), hmul.symm⟩

/-- Rational weight vector and sharp divisibility condition for the sixth AGV family
$f_6 = x_0^{a_1} x_1 + x_1^{a_2} x_2 + x_2^{a_3} x_1 + \varepsilon x_0^{b_1} x_2^{b_3}$
(choice map `agvMap6`): the weight equation $b_1 q_1 + b_3 q_3 = 1$ is equivalent to
$(a_2 - 1)(b_1 a_3 + b_3 a_1) = a_1 (a_2 a_3 - 1)$, which implies
$(a_2 - 1) \cdot \gcd(a_1, a_3) \mid a_1 (a_3 - 1)$. -/
theorem agv_f6_rationalWeight_and_divisibility {a₁ a₂ a₃ : ℕ} (ha₁ : 2 ≤ a₁) (ha₂ : 2 ≤ a₂)
    (ha₃ : 2 ≤ a₃) :
    let a : Fin 3 → ℕ := ![a₁, a₂, a₃]
    let q : Fin 3 → ℚ := Matrix.rationalWeight (choiceExponentMatrix agvMap6 a)
    q = ![(a₃ : ℚ) * ((a₂ : ℚ) - 1) / ((a₁ : ℚ) * ((a₂ : ℚ) * a₃ - 1)),
        ((a₃ : ℚ) - 1) / ((a₂ : ℚ) * a₃ - 1), ((a₂ : ℚ) - 1) / ((a₂ : ℚ) * a₃ - 1)] ∧
      ∀ b₁ b₃ : ℕ, (b₁ : ℚ) * q 0 + (b₃ : ℚ) * q 2 = 1 →
        (a₂ - 1) * (b₁ * a₃ + b₃ * a₁) = a₁ * (a₂ * a₃ - 1) ∧
          (a₂ - 1) * Nat.gcd a₁ a₃ ∣ a₁ * (a₃ - 1) := by
  intro a q
  have ha : ValidChoiceExponents agvMap6 a := validChoiceExponents_of_two_le fun j ↦ by
    fin_cases j <;> simp [a, ha₁, ha₂, ha₃]
  have ha₁0 : (a₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden0 : (a₂ : ℚ) * a₃ - 1 ≠ 0 := by
    have h2 : (2 : ℚ) ≤ a₂ := by exact_mod_cast ha₂
    have h3 : (2 : ℚ) ≤ a₃ := by exact_mod_cast ha₃
    nlinarith
  have hq : q = ![(a₃ : ℚ) * ((a₂ : ℚ) - 1) / ((a₁ : ℚ) * ((a₂ : ℚ) * a₃ - 1)),
      ((a₃ : ℚ) - 1) / ((a₂ : ℚ) * a₃ - 1), ((a₂ : ℚ) - 1) / ((a₂ : ℚ) * a₃ - 1)] :=
    (eq_rationalWeight_choiceExponentMatrix agvMap6 ha fun j ↦ by
      rw [agvMap6_def]; fin_cases j
      · change (a₁ : ℚ) * ((a₃ : ℚ) * ((a₂ : ℚ) - 1) / ((a₁ : ℚ) * ((a₂ : ℚ) * a₃ - 1))) +
            ((a₃ : ℚ) - 1) / ((a₂ : ℚ) * a₃ - 1) = 1
        rw [← mul_div_assoc, mul_div_mul_left _ _ ha₁0, ← add_div, div_eq_one_iff_eq hden0]
        ring
      · change (a₂ : ℚ) * (((a₃ : ℚ) - 1) / ((a₂ : ℚ) * a₃ - 1)) +
            ((a₂ : ℚ) - 1) / ((a₂ : ℚ) * a₃ - 1) = 1
        rw [← mul_div_assoc, ← add_div, div_eq_one_iff_eq hden0]; ring
      · change (a₃ : ℚ) * (((a₂ : ℚ) - 1) / ((a₂ : ℚ) * a₃ - 1)) +
            ((a₃ : ℚ) - 1) / ((a₂ : ℚ) * a₃ - 1) = 1
        rw [← mul_div_assoc, ← add_div, div_eq_one_iff_eq hden0]; ring).symm
  refine ⟨hq, fun b₁ b₃ hwt ↦ ?_⟩
  have hwt' : (b₁ : ℚ) * ((a₃ : ℚ) * ((a₂ : ℚ) - 1) / ((a₁ : ℚ) * ((a₂ : ℚ) * a₃ - 1))) +
      (b₃ : ℚ) * (((a₂ : ℚ) - 1) / ((a₂ : ℚ) * a₃ - 1)) = 1 := by
    rw [hq] at hwt; exact hwt
  have hnat : (a₂ - 1) * (b₁ * a₃ + b₃ * a₁) = a₁ * (a₂ * a₃ - 1) := by
    have hq_eq : ((a₂ : ℚ) - 1) * ((b₁ : ℚ) * a₃ + (b₃ : ℚ) * a₁) =
        (a₁ : ℚ) * ((a₂ : ℚ) * a₃ - 1) := by
      have hclear := congrArg (· * ((a₁ : ℚ) * ((a₂ : ℚ) * a₃ - 1))) hwt'
      have hident : ((a₂ : ℚ) - 1) * ((b₁ : ℚ) * a₃ + (b₃ : ℚ) * a₁) =
          ((b₁ : ℚ) * ((a₃ : ℚ) * ((a₂ : ℚ) - 1) / ((a₁ : ℚ) * ((a₂ : ℚ) * a₃ - 1))) +
            (b₃ : ℚ) * (((a₂ : ℚ) - 1) / ((a₂ : ℚ) * a₃ - 1))) *
              ((a₁ : ℚ) * ((a₂ : ℚ) * a₃ - 1)) := by
        field_simp
      linarith
    have hprod_ge : 1 ≤ a₂ * a₃ := by nlinarith
    have hcast : (((a₂ - 1) * (b₁ * a₃ + b₃ * a₁) : ℕ) : ℚ) =
        ((a₁ * (a₂ * a₃ - 1) : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ a₂), Nat.cast_sub hprod_ge]; exact hq_eq
    exact_mod_cast hcast
  refine ⟨hnat, ?_⟩
  have hsplit : a₁ * (a₂ * a₃ - 1) = (a₂ - 1) * (a₁ * a₃) + a₁ * (a₃ - 1) := by
    have hsub : a₂ * a₃ - 1 = (a₂ - 1) * a₃ + (a₃ - 1) := by
      zify [show 1 ≤ a₂ by omega, show 1 ≤ a₃ by omega, show 1 ≤ a₂ * a₃ by nlinarith]; ring
    rw [hsub, mul_add]; ring
  have hd1 : (a₂ - 1) * Nat.gcd a₁ a₃ ∣ (a₂ - 1) * (b₁ * a₃ + b₃ * a₁) :=
    mul_dvd_mul_left _ (dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_right a₁ a₃) b₁)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_left a₁ a₃) b₃))
  have hd2 : (a₂ - 1) * Nat.gcd a₁ a₃ ∣ (a₂ - 1) * (a₁ * a₃) :=
    mul_dvd_mul_left _ (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a₁ a₃) a₃)
  exact (Nat.dvd_add_right hd2).mp (by rwa [← hsplit, ← hnat])

/-- Concrete non-degenerate family-6 singularity on $(a_1, a_2, a_3) = (2, 3, 3)$:
$f = x_0^2 x_1 + x_1^3 x_2 + x_2^3 x_1 + x_0^2 x_2$ has reduced weights $(3/8, 1/4, 1/4)$
(cleared weights $(3, 2, 2; 8)$), no mixed quadratic terms, and is non-degenerate at the origin
over every field of characteristic zero, while $(a_2 - 1) \gcd(a_1, a_3) = 2 \nmid 1 = a_1 - 1$. -/
theorem agv_f6_weight_equation_and_divisibility_counterexample (K : Type*) [Field K] [CharZero K] :
    let a : Fin 3 → ℕ := ![2, 3, 3]
    let v : Fin 3 → ℕ := ![3, 2, 2]
    let f : MvPolynomial (Fin 3) K := unitChoicePoly K agvMap6 a + X 0 ^ 2 * X 2
    ValidChoiceExponents agvMap6 a ∧
      Matrix.rationalWeight (choiceExponentMatrix agvMap6 a) = ![3 / 8, 1 / 4, 1 / 4] ∧
      f = X 0 ^ 2 * X 1 + X 1 ^ 3 * X 2 + X 2 ^ 3 * X 1 + X 0 ^ 2 * X 2 ∧
      f.IsWeightedHomogeneous v 8 ∧ NoMixedQuadraticTerm f ∧ f.IsNonDegenerateAtOrigin ∧
      ¬ ((a 1 - 1) * Nat.gcd (a 0) (a 2) ∣ a 0 - 1) := by
  intro a v f
  have ha : ValidChoiceExponents agvMap6 a := validChoiceExponents_of_two_le fun j ↦ by
    fin_cases j <;> decide
  have hq : Matrix.rationalWeight (choiceExponentMatrix agvMap6 a) = ![3 / 8, 1 / 4, 1 / 4] :=
    (eq_rationalWeight_choiceExponentMatrix agvMap6 ha fun j ↦ by
      fin_cases j <;> norm_num [a, agvMap6_def]).symm
  have hf_eq : f = X 0 ^ 2 * X 1 + X 1 ^ 3 * X 2 + X 2 ^ 3 * X 1 + X 0 ^ 2 * X 2 := by
    simp only [f, unitChoicePoly_eq_sum, Fin.sum_univ_three, a, agvMap6_def]
    rfl
  have hf_wh : f.IsWeightedHomogeneous v 8 := by
    rw [hf_eq]
    have hmon : ∀ (i j : Fin 3) (m : ℕ), m * v i + v j = 8 →
        ((X i : MvPolynomial (Fin 3) K) ^ m * X j).IsWeightedHomogeneous v 8 := fun i j m hm ↦ by
      have h : (X i : MvPolynomial (Fin 3) K) ^ m * X j =
          monomial (Finsupp.single i m + Finsupp.single j 1) 1 := by
        rw [monomial_add_single, ← C_mul_X_pow_eq_monomial, map_one, one_mul, pow_one]
      rw [h]; exact isWeightedHomogeneous_monomial _ _ _ (by
        simp [map_add, Finsupp.weight_single, smul_eq_mul, hm])
    exact (((hmon 0 1 2 rfl).add (hmon 1 2 3 rfl)).add (hmon 2 1 3 rfl)).add (hmon 0 2 2 rfl)
  have hf_nomix : NoMixedQuadraticTerm f := noMixedQuadraticTerm_iff.mpr fun i j hij hmem ↦ by
    have hwt : v i + v j = 8 := by
      simpa [map_add, Finsupp.weight_single] using hf_wh (mem_support_iff.mp hmem)
    fin_cases i <;> fin_cases j <;> simp [v] at hij hwt
  have hf_nd : f.IsNonDegenerateAtOrigin := isNonDegenerateAtOrigin_iff.mpr fun x ↦ by
    have hp0 : eval x (pderiv 0 f) = 2 * x 0 * (x 1 + x 2) := by
      rw [hf_eq]; simp [Derivation.leibniz, Derivation.leibniz_pow]; ring
    have hp1 : eval x (pderiv 1 f) = x 0 ^ 2 + 3 * x 1 ^ 2 * x 2 + x 2 ^ 3 := by
      rw [hf_eq]; simp [Derivation.leibniz, Derivation.leibniz_pow]; ring
    have hp2 : eval x (pderiv 2 f) = x 1 ^ 3 + 3 * x 2 ^ 2 * x 1 + x 0 ^ 2 := by
      rw [hf_eq]; simp [Derivation.leibniz, Derivation.leibniz_pow]; ring
    refine ⟨fun hx ↦ ?_, fun hx0 i ↦ by
      subst hx0; fin_cases i <;> (rw [hf_eq]; simp [Derivation.leibniz, Derivation.leibniz_pow])⟩
    have h0 : 2 * x 0 * (x 1 + x 2) = 0 := by rw [← hp0]; exact hx 0
    have h1 : x 0 ^ 2 + 3 * x 1 ^ 2 * x 2 + x 2 ^ 3 = 0 := by rw [← hp1]; exact hx 1
    have h2 : x 1 ^ 3 + 3 * x 2 ^ 2 * x 1 + x 0 ^ 2 = 0 := by rw [← hp2]; exact hx 2
    have hx0 : x 0 = 0 := by
      by_contra hne
      have h12 : x 1 + x 2 = 0 := by
        rcases mul_eq_zero.mp h0 with h20 | hsum
        · exact ((mul_eq_zero.mp h20).resolve_left two_ne_zero |> hne).elim
        · exact hsum
      have hx2 : x 2 = -x 1 := eq_neg_of_add_eq_zero_right h12
      rw [hx2] at h1 h2
      have hsq : 2 * x 0 ^ 2 = 0 := by linear_combination h1 + h2
      exact hne (sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left two_ne_zero))
    rw [hx0, zero_pow two_ne_zero, zero_add] at h1; rw [hx0, zero_pow two_ne_zero, add_zero] at h2
    have h1' : x 2 * (3 * x 1 ^ 2 + x 2 ^ 2) = 0 := by linear_combination h1
    have h2' : x 1 * (x 1 ^ 2 + 3 * x 2 ^ 2) = 0 := by linear_combination h2
    have hx12 : x 1 = 0 ∧ x 2 = 0 := by
      rcases mul_eq_zero.mp h1' with hx20 | hq1
      · rw [hx20] at h2
        exact ⟨(pow_eq_zero_iff (by decide)).mp (by linear_combination h2 : x 1 ^ 3 = 0), hx20⟩
      · rcases mul_eq_zero.mp h2' with hx10 | hq2
        · rw [hx10] at h1
          exact ⟨hx10, (pow_eq_zero_iff (by decide)).mp (by linear_combination h1 : x 2 ^ 3 = 0)⟩
        · have h8 : (8 : K) * x 2 ^ 2 = 0 := by linear_combination 3 * hq2 - hq1
          have hx20 : x 2 = 0 := sq_eq_zero_iff.mp
            ((mul_eq_zero.mp h8).resolve_left (by norm_num))
          rw [hx20] at h2
          exact ⟨(pow_eq_zero_iff (by decide)).mp (by linear_combination h2 : x 1 ^ 3 = 0), hx20⟩
    funext i; fin_cases i
    · exact hx0
    · exact hx12.1
    · exact hx12.2
  exact ⟨ha, hq, hf_eq, hf_wh, hf_nomix, hf_nd, by decide⟩

end AgvThreeVariableFamilies

end Papers.arxiv_2405_17091
