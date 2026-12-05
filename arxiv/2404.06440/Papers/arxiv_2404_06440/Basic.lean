module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dima Grigoriev, "Degree of 1-dimensional
   tropical prevariety", arXiv:2404.06440, https://arxiv.org/abs/2404.06440. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.06440/README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Order.Lattice.Nat
public import TauCeti.Analysis.Convex.Polyhedron.Rational.Basic

import Mathlib.Algebra.Tropical.BigOperators

/-!
# Min-Plus Prevarieties, Tropical Independence, and Tropical Hilbert Functions

Foundational definitions and basic results for min-plus (tropical) polynomials, tropical
prevarieties, tropical independence, monomial sets, reflection/translation invariance, and tropical
Hilbert functions over $\mathbb{R}^n$.

## Main declarations

* `TropPoly`, `tropEval`, `tropDegree`, `tropMonomial`: min-plus polynomials over
  `MinTropical (WithTop ℝ)`, evaluations, degrees, and monomials.
* `minPlusPrevariety`, `IsMinPlusPrevariety`, `IsRationalNormalPolyhedralUnion`,
  `isMinPlusPrevariety_iff_isRationalNormalPolyhedralUnion`: prevarieties vs rational polyhedra.
* `tropCertificate`, `TropIndependentOn`, `certificate_coeffs_unique`,
  `tropIndependentOn_iff_not_proper_subset_comb`: independence and uniqueness.
* `monomialDeclsLe`, `monomialBoxDecls`, `TropMonomialsIndepOn`, `tropHilbert`, `tropHilbertBox`:
  monomial sets, translation/reflection invariance, and tropical Hilbert functions.

## Source correspondence

References to `min-plus_Hilbert-2.tex` (compiled text only):
* Intro (lines 134–149): `TropPoly`..`isMinPlusPrevariety_iff_isRationalNormalPolyhedralUnion`.
* Def 1.1 & Obs (lines 168–176): `TropIndependentOn`,
  `tropIndependentOn_iff_not_proper_subset_comb`.
* Def 1.2 & Sec 4 (lines 178–180, 1131–1132): `tropHilbert`, `tropHilbertBox`.

-/

@[expose] public section

namespace Papers.arxiv_2404_06440

open scoped Pointwise

/-! ### Tropical polynomials, evaluation, degree, and monomials -/

/-- Tropical (min-plus) polynomials in `n` variables over `MinTropical (WithTop ℝ)`. -/
abbrev TropPoly (n : ℕ) := MvPolynomial (Fin n) (MinTropical (WithTop ℝ))

/-- Evaluation of a tropical polynomial `f` at a real point `x : Fin n → ℝ` in `WithTop ℝ`. -/
noncomputable def tropEval {n : ℕ} (x : Fin n → ℝ) (f : TropPoly n) : WithTop ℝ :=
  MinTropical.untrop (MvPolynomial.eval (fun j ↦ MinTropical.trop (x j : WithTop ℝ)) f)

/-- Definitional unfolding of `tropEval`. -/
theorem tropEval_def {n : ℕ} (x : Fin n → ℝ) (f : TropPoly n) : tropEval x f =
    MinTropical.untrop (MvPolynomial.eval (fun j ↦ MinTropical.trop (x j : WithTop ℝ)) f) := rfl

/-- Evaluating the zero tropical polynomial yields `⊤`. -/
@[simp, grind =] theorem tropEval_zero {n : ℕ} (x : Fin n → ℝ) :
    tropEval x (0 : TropPoly n) = ⊤ := by simp [tropEval_def]

/-- Evaluating the unit tropical polynomial yields `0`. -/
@[simp, grind =] theorem tropEval_one {n : ℕ} (x : Fin n → ℝ) :
    tropEval x (1 : TropPoly n) = 0 := by simp [tropEval_def]

/-- Evaluating a constant tropical polynomial returns its untropicalized coefficient. -/
@[simp, grind =] theorem tropEval_C {n : ℕ} (x : Fin n → ℝ) (c : MinTropical (WithTop ℝ)) :
    tropEval x (MvPolynomial.C c) = MinTropical.untrop c := by simp [tropEval_def]

/-- Evaluating the `j`-th indeterminate returns `x j`. -/
@[simp, grind =] theorem tropEval_X {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    tropEval x (MvPolynomial.X j) = (x j : WithTop ℝ) := by simp [tropEval_def]

/-- Tropical evaluation sends polynomial addition to `min`. -/
@[simp, grind =] theorem tropEval_add {n : ℕ} (x : Fin n → ℝ) (f g : TropPoly n) :
    tropEval x (f + g) = min (tropEval x f) (tropEval x g) := by simp [tropEval_def]

/-- Tropical evaluation sends polynomial multiplication to addition in `WithTop ℝ`. -/
@[simp, grind =] theorem tropEval_mul {n : ℕ} (x : Fin n → ℝ) (f g : TropPoly n) :
    tropEval x (f * g) = tropEval x f + tropEval x g := by simp [tropEval_def]

private lemma untrop_prod_pow_trop {n : ℕ} (x : Fin n → ℝ) (s : Fin n →₀ ℕ) :
    MinTropical.untrop (s.prod fun j e ↦ (MinTropical.trop (x j : WithTop ℝ)) ^ e) =
      ((∑ j : Fin n, (s j : ℝ) * x j : ℝ) : WithTop ℝ) := by
  rw [Finsupp.prod, MinTropical.untrop_prod]
  have hterm : ∀ j ∈ s.support, MinTropical.untrop ((MinTropical.trop (x j : WithTop ℝ)) ^ s j) =
      (((s j : ℝ) * x j : ℝ) : WithTop ℝ) := fun j _ ↦ by
    rw [MinTropical.untrop_pow, MinTropical.untrop_trop, ← WithTop.coe_nsmul,
      nsmul_eq_mul, WithTop.coe_mul, WithTop.coe_natCast]
  rw [Finset.sum_congr rfl hterm, ← WithTop.coe_sum]
  congr 1; exact Finset.sum_subset (Finset.subset_univ s.support) fun j _ hj ↦ by
    simp [Finsupp.notMem_support_iff.mp hj]

/-- Evaluating a single tropical monomial `monomial s c` at `x`. -/
@[simp, grind =] theorem tropEval_monomial {n : ℕ} (x : Fin n → ℝ) (s : Fin n →₀ ℕ)
    (c : MinTropical (WithTop ℝ)) : tropEval x (MvPolynomial.monomial s c) =
      MinTropical.untrop c + ((∑ j : Fin n, (s j : ℝ) * x j : ℝ) : WithTop ℝ) := by
  rw [tropEval_def, MvPolynomial.eval_monomial, MinTropical.untrop_mul, untrop_prod_pow_trop]

/-- Evaluating a finite sum of tropical polynomials yields the `Finset.inf` of evaluations. -/
@[simp, grind =] theorem tropEval_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → TropPoly n) (x : Fin n → ℝ) :
    tropEval x (∑ i ∈ s, f i) = s.inf (fun i ↦ tropEval x (f i)) := by
  rw [tropEval_def, MvPolynomial.eval_sum, MinTropical.Finset.untrop_sum']; rfl

/-- Evaluating a tropical polynomial as the `Finset.inf` over its support. -/
theorem tropEval_eq_inf_support {n : ℕ} (x : Fin n → ℝ) (f : TropPoly n) : tropEval x f =
    f.support.inf (fun s ↦ MinTropical.untrop (f.coeff s) +
      ((∑ j, (s j : ℝ) * x j : ℝ) : WithTop ℝ)) := by
  conv_lhs => rw [f.as_sum]
  rw [tropEval_sum]; exact Finset.inf_congr rfl fun s _ ↦ tropEval_monomial x s (f.coeff s)

/-- Evaluating a tropical polynomial as the `iInf` over its support. -/
theorem tropEval_eq_iInf_support {n : ℕ} (x : Fin n → ℝ) (f : TropPoly n) : tropEval x f =
    ⨅ s : f.support, (MinTropical.untrop (f.coeff s.1) +
      ((∑ j, (s.1 j : ℝ) * x j : ℝ) : WithTop ℝ)) := by
  conv_lhs => rw [f.as_sum]
  rw [tropEval_def, MvPolynomial.eval_sum, MinTropical.Finset.untrop_sum]
  refine congrArg iInf (funext fun s ↦ ?_)
  change tropEval x (MvPolynomial.monomial s.1 (f.coeff s.1)) = _; rw [tropEval_monomial]

/-- Evaluating a nonzero tropical polynomial at any real point produces a finite value. -/
theorem tropEval_lt_top_of_ne_zero {n : ℕ} (x : Fin n → ℝ) {f : TropPoly n} (hf : f ≠ 0) :
    tropEval x f < ⊤ := by
  rw [tropEval_eq_inf_support]; obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hf
  have hu : MinTropical.untrop (f.coeff s) ≠ ⊤ :=
    fun ht ↦ (MvPolynomial.mem_support_iff.mp hs) (MinTropical.untrop_injective ht)
  exact lt_of_le_of_lt (Finset.inf_le hs)
    (WithTop.lt_top_iff_ne_top.mpr (WithTop.add_ne_top.mpr ⟨hu, WithTop.coe_ne_top⟩))

/-- Evaluating a nonzero tropical polynomial at any real point does not yield `⊤`. -/
theorem tropEval_ne_top_of_ne_zero {n : ℕ} (x : Fin n → ℝ) {f : TropPoly n} (hf : f ≠ 0) :
    tropEval x f ≠ ⊤ := (tropEval_lt_top_of_ne_zero x hf).ne

/-- A tropical polynomial evaluates to `⊤` at a real point if and only if it is zero. -/
@[simp] theorem tropEval_eq_top_iff {n : ℕ} (x : Fin n → ℝ) (f : TropPoly n) :
    tropEval x f = ⊤ ↔ f = 0 :=
  ⟨fun h ↦ by by_contra hf; exact tropEval_ne_top_of_ne_zero x hf h, fun h ↦ by simp [h]⟩

/-- The tropical degree of `f`, i.e. its total degree over finite-coefficient terms. -/
noncomputable def tropDegree {n : ℕ} (f : TropPoly n) : ℕ := MvPolynomial.totalDegree f

/-- Definitional unfolding of `tropDegree`. -/
theorem tropDegree_def {n : ℕ} (f : TropPoly n) : tropDegree f = MvPolynomial.totalDegree f := rfl

/-- The tropical degree equals the supremum of exponent sums over the support of `f`. -/
theorem tropDegree_eq_sup_support {n : ℕ} (f : TropPoly n) :
    tropDegree f = f.support.sup (fun s ↦ ∑ j : Fin n, s j) := by
  rw [tropDegree_def, MvPolynomial.totalDegree]
  exact Finset.sup_congr rfl fun s _ ↦ Finsupp.sum_fintype _ _ (fun _ ↦ rfl)

/-- The tropical degree of the zero polynomial is `0`. -/
@[simp, grind =] theorem tropDegree_zero {n : ℕ} :
    tropDegree (0 : TropPoly n) = 0 := MvPolynomial.totalDegree_zero

/-- The tropical degree of the unit polynomial is `0`. -/
@[simp, grind =] theorem tropDegree_one {n : ℕ} :
    tropDegree (1 : TropPoly n) = 0 := MvPolynomial.totalDegree_one

/-- The tropical degree of a constant polynomial is `0`. -/
@[simp, grind =] theorem tropDegree_C {n : ℕ} (c : MinTropical (WithTop ℝ)) :
    tropDegree (MvPolynomial.C c : TropPoly n) = 0 := MvPolynomial.totalDegree_C c

/-- The tropical degree of a single monomial with nonzero (finite) coefficient. -/
theorem tropDegree_monomial {n : ℕ} (s : Fin n →₀ ℕ) {c : MinTropical (WithTop ℝ)} (hc : c ≠ 0) :
    tropDegree (MvPolynomial.monomial s c) = ∑ j : Fin n, s j := by
  rw [tropDegree_def, MvPolynomial.totalDegree_monomial s hc]
  exact Finsupp.sum_fintype _ _ (fun _ ↦ rfl)

/-- The tropical degree of a sum is at most the maximum of the summand degrees. -/
theorem tropDegree_add_le {n : ℕ} (f g : TropPoly n) :
    tropDegree (f + g) ≤ max (tropDegree f) (tropDegree g) := MvPolynomial.totalDegree_add f g

/-- The tropical degree of a product is at most the sum of the factor degrees. -/
theorem tropDegree_mul_le {n : ℕ} (f g : TropPoly n) :
    tropDegree (f * g) ≤ tropDegree f + tropDegree g := MvPolynomial.totalDegree_mul f g

/-- The tropical degree of a finite sum is at most the supremum of the summand degrees. -/
theorem tropDegree_sum_le {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → TropPoly n) :
    tropDegree (∑ i ∈ s, f i) ≤ s.sup (fun i ↦ tropDegree (f i)) :=
  MvPolynomial.totalDegree_finsetSum s f

/-- The pure tropical monomial with exponent vector `α : Fin n → ℕ` and constant term `0`. -/
noncomputable def tropMonomial {n : ℕ} (α : Fin n → ℕ) : TropPoly n :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) 1

/-- Definitional unfolding of `tropMonomial`. -/
theorem tropMonomial_def {n : ℕ} (α : Fin n → ℕ) :
    tropMonomial α = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) 1 := rfl

/-- Evaluating `tropMonomial α` at `x` gives the linear pairing `∑ j, α j * x j`. -/
@[simp, grind =] theorem tropEval_tropMonomial {n : ℕ} (x : Fin n → ℝ) (α : Fin n → ℕ) :
    tropEval x (tropMonomial α) = ((∑ j : Fin n, (α j : ℝ) * x j : ℝ) : WithTop ℝ) := by
  simp [tropMonomial_def]

/-- Evaluating a pure tropical monomial at a real point never yields `⊤`. -/
theorem tropEval_tropMonomial_ne_top {n : ℕ} (x : Fin n → ℝ) (α : Fin n → ℕ) :
    tropEval x (tropMonomial α) ≠ ⊤ := by rw [tropEval_tropMonomial]; exact WithTop.coe_ne_top

/-- The tropical degree of `tropMonomial α` is `∑ j, α j`. -/
@[simp, grind =] theorem tropDegree_tropMonomial {n : ℕ} (α : Fin n → ℕ) :
    tropDegree (tropMonomial α) = ∑ j : Fin n, α j := by
  rw [tropMonomial_def, tropDegree_monomial _ one_ne_zero]; simp

/-! ### Min-plus prevarieties and unions of rational-normal polyhedra -/

/-- The solution set in `ℝ^n` of a finite system of min-plus equations `f = g`. -/
def minPlusPrevariety {n : ℕ} (eqs : Finset (TropPoly n × TropPoly n)) : Set (Fin n → ℝ) :=
  {x | ∀ p ∈ eqs, tropEval x p.1 = tropEval x p.2}

/-- A subset of `ℝ^n` is a min-plus prevariety if it is cut out by finitely many equations. -/
def IsMinPlusPrevariety {n : ℕ} (V : Set (Fin n → ℝ)) : Prop := ∃ eqs, minPlusPrevariety eqs = V

/-- A subset of `ℝ^n` is a finite union of rational-normal polyhedra relative to `ℤ^n`. -/
def IsRationalNormalPolyhedralUnion {n : ℕ} (V : Set (Fin n → ℝ)) : Prop :=
  ∃ (k : ℕ) (P : Fin k → Set (Fin n → ℝ)),
    (∀ i, TauCeti.IsRationalNormalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast n) (P i)) ∧
      V = ⋃ i, P i

private lemma isMinPlusPrevariety_inter {n : ℕ} {V₁ V₂ : Set (Fin n → ℝ)}
    (h₁ : IsMinPlusPrevariety V₁) (h₂ : IsMinPlusPrevariety V₂) :
    IsMinPlusPrevariety (V₁ ∩ V₂) := by
  obtain ⟨eqs₁, rfl⟩ := h₁; obtain ⟨eqs₂, rfl⟩ := h₂; refine ⟨eqs₁ ∪ eqs₂, ?_⟩
  ext x; simp only [Set.mem_inter_iff, minPlusPrevariety, Set.mem_ofPred_eq, Finset.mem_union]
  exact ⟨fun h ↦ ⟨fun p hp ↦ h p (.inl hp), fun p hp ↦ h p (.inr hp)⟩,
    fun ⟨ha, hb⟩ p hp ↦ hp.elim (ha p) (hb p)⟩

private lemma withTop_add_eq_add_left_iff {a : WithTop ℝ} (ha : a ≠ ⊤) (c d : WithTop ℝ) :
    a + c = a + d ↔ c = d := by
  cases a with
  | top => exact False.elim (ha rfl)
  | coe _ => cases c <;> cases d <;> simp [← WithTop.coe_add]

/-- In `WithTop ℝ`, `min (a + c) (b + d) = min (a + d) (b + c)` iff `a = b` or `c = d`. -/
theorem min_add_eq_iff_eq_or_eq (a b c d : WithTop ℝ) :
    min (a + c) (b + d) = min (a + d) (b + c) ↔ a = b ∨ c = d := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases ha : a = ⊤
    · subst ha; rcases eq_or_ne b ⊤ with rfl | hb
      · exact Or.inl rfl
      · simp only [WithTop.top_add, min_top_left] at h
        exact Or.inr ((withTop_add_eq_add_left_iff hb d c).mp h).symm
    · by_cases hb : b = ⊤
      · subst hb; simp only [WithTop.top_add, min_top_right] at h
        exact Or.inr ((withTop_add_eq_add_left_iff ha c d).mp h)
      · by_cases hc : c = ⊤
        · subst hc; rcases eq_or_ne d ⊤ with rfl | hd
          · exact Or.inr rfl
          · simp only [WithTop.add_top, min_top_left, min_top_right] at h
            rw [add_comm b d, add_comm a d] at h
            exact Or.inl ((withTop_add_eq_add_left_iff hd b a).mp h).symm
        · by_cases hd : d = ⊤
          · subst hd; simp only [WithTop.add_top, min_top_right, min_top_left] at h
            rw [add_comm a c, add_comm b c] at h
            exact Or.inl ((withTop_add_eq_add_left_iff hc a b).mp h)
          · lift a to ℝ using ha; lift b to ℝ using hb
            lift c to ℝ using hc; lift d to ℝ using hd
            simp only [← WithTop.coe_add, ← WithTop.coe_min, WithTop.coe_inj] at h
            by_contra hne; push Not at hne
            rcases lt_or_gt_of_ne (mt (congrArg ((↑) : ℝ → WithTop ℝ)) hne.1) with _ | _ <;>
              rcases lt_or_gt_of_ne (mt (congrArg ((↑) : ℝ → WithTop ℝ)) hne.2) with _ | _
            · exact (lt_min (min_lt_of_left_lt (by linarith))
                (min_lt_of_left_lt (by linarith))).ne h
            · exact (lt_min (min_lt_of_left_lt (by linarith))
                (min_lt_of_left_lt (by linarith))).ne h.symm
            · exact (lt_min (min_lt_of_right_lt (by linarith))
                (min_lt_of_right_lt (by linarith))).ne h.symm
            · exact (lt_min (min_lt_of_right_lt (by linarith))
                (min_lt_of_right_lt (by linarith))).ne h
  · rcases h with rfl | rfl
    · exact min_comm _ _
    · rfl

private lemma isMinPlusPrevariety_union {n : ℕ} {V₁ V₂ : Set (Fin n → ℝ)}
    (h₁ : IsMinPlusPrevariety V₁) (h₂ : IsMinPlusPrevariety V₂) :
    IsMinPlusPrevariety (V₁ ∪ V₂) := by
  classical
  obtain ⟨eqs₁, rfl⟩ := h₁; obtain ⟨eqs₂, rfl⟩ := h₂
  refine ⟨eqs₁.biUnion fun p ↦ eqs₂.image fun q ↦
    (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1), ?_⟩
  ext x; simp only [minPlusPrevariety, Set.mem_ofPred_eq, Set.mem_union,
    Finset.mem_biUnion, Finset.mem_image]
  constructor
  · intro h
    by_cases h1 : ∀ p ∈ eqs₁, tropEval x p.1 = tropEval x p.2
    · exact Or.inl h1
    · push Not at h1; obtain ⟨p, hp, hne⟩ := h1; refine Or.inr fun q hq ↦ ?_
      have heq := h (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1) ⟨p, hp, q, hq, rfl⟩
      simp only [tropEval_add, tropEval_mul, min_add_eq_iff_eq_or_eq] at heq
      exact heq.resolve_left hne
  · rintro h r ⟨p, hp, q, hq, rfl⟩; simp only [tropEval_add, tropEval_mul, min_add_eq_iff_eq_or_eq]
    exact h.elim (fun h1 ↦ Or.inl (h1 p hp)) (fun h2 ↦ Or.inr (h2 q hq))

private lemma isRationalNormalPolyhedralUnion_inter {n : ℕ} {V₁ V₂ : Set (Fin n → ℝ)}
    (h₁ : IsRationalNormalPolyhedralUnion V₁) (h₂ : IsRationalNormalPolyhedralUnion V₂) :
    IsRationalNormalPolyhedralUnion (V₁ ∩ V₂) := by
  obtain ⟨k₁, P₁, hP₁, rfl⟩ := h₁; obtain ⟨k₂, P₂, hP₂, rfl⟩ := h₂
  refine ⟨k₁ * k₂, fun m ↦ P₁ (finProdFinEquiv.symm m).1 ∩ P₂ (finProdFinEquiv.symm m).2,
    fun m ↦ (hP₁ _).inter (hP₂ _), ?_⟩
  ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion]
  exact ⟨fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↦ ⟨finProdFinEquiv (i, j), by simpa using ⟨hi, hj⟩⟩,
    fun ⟨_, hm₁, hm₂⟩ ↦ ⟨⟨_, hm₁⟩, ⟨_, hm₂⟩⟩⟩

private noncomputable def monomialLinearMap {n : ℕ} (e : Fin n →₀ ℕ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ j : Fin n, (e j : ℝ) * x j
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma isRationalFunctional_monomialLinearMap {n : ℕ} (e : Fin n →₀ ℕ) :
    TauCeti.Toric.IsRationalFunctional (TauCeti.Toric.isIntegralLattice_intCast n)
      (monomialLinearMap e) := by
  let m : (Fin n → ℤ) →+ ℤ :=
    { toFun := fun z ↦ ∑ j : Fin n, (e j : ℤ) * z j
      map_zero' := by simp
      map_add' := fun a b ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib] }
  rw [show monomialLinearMap e = (TauCeti.Toric.isIntegralLattice_intCast n).realCharacter m by
    apply (TauCeti.Toric.isIntegralLattice_intCast n).eq_realCharacter
    intro z; simp [monomialLinearMap, m]]
  exact TauCeti.Toric.IsRationalFunctional.realCharacter _ m.toIntLinearMap

private noncomputable def termAffineMap {n : ℕ} (f : TropPoly n) (e : Fin n →₀ ℕ)
    (he : e ∈ f.support) : (Fin n → ℝ) →ᴬ[ℝ] ℝ :=
  have hne : MinTropical.untrop (f.coeff e) ≠ ⊤ :=
    fun ht ↦ (MvPolynomial.mem_support_iff.mp he) (MinTropical.untrop_injective ht)
  (monomialLinearMap e).toContinuousLinearMap.toContinuousAffineMap +ᵥ
    ContinuousAffineMap.const ℝ (Fin n → ℝ) (WithTop.untop (MinTropical.untrop (f.coeff e)) hne)

private lemma coe_termAffineMap {n : ℕ} (f : TropPoly n) (e : Fin n →₀ ℕ) (he : e ∈ f.support)
    (x : Fin n → ℝ) : ((termAffineMap f e he x : ℝ) : WithTop ℝ) =
      tropEval x (MvPolynomial.monomial e (f.coeff e)) := by
  simp [termAffineMap, monomialLinearMap, tropEval_monomial, add_comm]

private lemma termAffineMap_linear {n : ℕ} (f : TropPoly n) (e : Fin n →₀ ℕ) (he : e ∈ f.support) :
    (termAffineMap f e he).toAffineMap.linear = monomialLinearMap e := LinearMap.ext fun x ↦ by
  have h := AffineMap.linear_apply_vsub (termAffineMap f e he).toAffineMap x 0
  simp only [vsub_eq_sub, sub_zero, ContinuousAffineMap.coe_toAffineMap] at h
  rw [h]; simp [termAffineMap]

private lemma sub_continuousAffine_linear {n : ℕ} (A B : (Fin n → ℝ) →ᴬ[ℝ] ℝ) :
    (A - B).toAffineMap.linear = A.toAffineMap.linear - B.toAffineMap.linear :=
  LinearMap.ext fun x ↦ by
    have h := AffineMap.linear_apply_vsub (A - B).toAffineMap x 0
    have ha := AffineMap.linear_apply_vsub A.toAffineMap x 0
    have hb := AffineMap.linear_apply_vsub B.toAffineMap x 0
    simp only [vsub_eq_sub, sub_zero, ContinuousAffineMap.coe_toAffineMap] at h ha hb
    rw [h, LinearMap.sub_apply, ha, hb]; simp only [ContinuousAffineMap.sub_apply]; ring

private lemma termAffineMap_sub_nonpos {n : ℕ} (p₁ p₂ : TropPoly n) {e₁ e₂ : Fin n →₀ ℕ}
    (he₁ : e₁ ∈ p₁.support) (he₂ : e₂ ∈ p₂.support) (x : Fin n → ℝ) :
    (termAffineMap p₁ e₁ he₁ - termAffineMap p₂ e₂ he₂) x ≤ 0 ↔
      tropEval x (MvPolynomial.monomial e₁ (p₁.coeff e₁)) ≤
        tropEval x (MvPolynomial.monomial e₂ (p₂.coeff e₂)) := by
  rw [ContinuousAffineMap.sub_apply, sub_nonpos, ← WithTop.coe_le_coe,
    coe_termAffineMap, coe_termAffineMap]

private lemma isRationalNormalPolyhedron_pair_cell {n : ℕ} (f g : TropPoly n)
    {e₁ e₂ : Fin n →₀ ℕ} (he₁ : e₁ ∈ f.support) (he₂ : e₂ ∈ g.support) :
    TauCeti.IsRationalNormalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast n)
      {x : Fin n → ℝ |
        (∀ e ∈ f.support, tropEval x (MvPolynomial.monomial e₁ (f.coeff e₁)) ≤
          tropEval x (MvPolynomial.monomial e (f.coeff e))) ∧
        (∀ e ∈ g.support, tropEval x (MvPolynomial.monomial e₂ (g.coeff e₂)) ≤
          tropEval x (MvPolynomial.monomial e (g.coeff e))) ∧
        tropEval x (MvPolynomial.monomial e₁ (f.coeff e₁)) =
          tropEval x (MvPolynomial.monomial e₂ (g.coeff e₂))} := by
  let φ : (f.support ⊕ g.support ⊕ Bool) → (Fin n → ℝ) →ᴬ[ℝ] ℝ := Sum.elim
    (fun e ↦ termAffineMap f e₁ he₁ - termAffineMap f e.1 e.2)
    (Sum.elim (fun e ↦ termAffineMap g e₂ he₂ - termAffineMap g e.1 e.2)
      (fun b ↦ if b then termAffineMap f e₁ he₁ - termAffineMap g e₂ he₂
        else termAffineMap g e₂ he₂ - termAffineMap f e₁ he₁))
  have rat := isRationalFunctional_monomialLinearMap (n := n)
  have hφ : ∀ j, TauCeti.Toric.IsRationalFunctional
      (TauCeti.Toric.isIntegralLattice_intCast n) (φ j).toAffineMap.linear := fun j ↦ by
    rcases j with e | e | b
    · rw [show φ (Sum.inl e) = termAffineMap f e₁ he₁ - termAffineMap f e.1 e.2 from rfl,
        sub_continuousAffine_linear, termAffineMap_linear, termAffineMap_linear]
      exact (rat e₁).sub (rat e.1)
    · rw [show φ (Sum.inr (Sum.inl e)) = termAffineMap g e₂ he₂ - termAffineMap g e.1 e.2 from rfl,
        sub_continuousAffine_linear, termAffineMap_linear, termAffineMap_linear]
      exact (rat e₂).sub (rat e.1)
    · cases b <;> simp only [φ, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte,
        sub_continuousAffine_linear, termAffineMap_linear]
      · exact (rat e₂).sub (rat e₁)
      · exact (rat e₁).sub (rat e₂)
  have hset : {x : Fin n → ℝ |
      (∀ e ∈ f.support, tropEval x (MvPolynomial.monomial e₁ (f.coeff e₁)) ≤
        tropEval x (MvPolynomial.monomial e (f.coeff e))) ∧
      (∀ e ∈ g.support, tropEval x (MvPolynomial.monomial e₂ (g.coeff e₂)) ≤
        tropEval x (MvPolynomial.monomial e (g.coeff e))) ∧
      tropEval x (MvPolynomial.monomial e₁ (f.coeff e₁)) =
        tropEval x (MvPolynomial.monomial e₂ (g.coeff e₂))} = {x | ∀ j, φ j x ≤ 0} := by
    ext x; simp only [Set.mem_ofPred_eq]; rw [Sum.forall, Sum.forall, Bool.forall_bool]
    simp only [φ, Sum.elim_inl, Sum.elim_inr, ↓reduceIte, Bool.false_eq_true,
      termAffineMap_sub_nonpos]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun e ↦ h1 e.1 e.2, ⟨fun e ↦ h2 e.1 e.2, h3.symm.le, h3.le⟩⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨fun e he ↦ h1 ⟨e, he⟩, fun e he ↦ h2 ⟨e, he⟩, le_antisymm h4 h3⟩⟩
  rw [hset]; exact TauCeti.isRationalNormalPolyhedron_setOf_forall φ hφ

private lemma isRationalNormalPolyhedralUnion_pair {n : ℕ} (f g : TropPoly n) :
    IsRationalNormalPolyhedralUnion {x : Fin n → ℝ | tropEval x f = tropEval x g} := by
  classical
  by_cases hf : f = 0 <;> by_cases hg : g = 0
  · subst hf; subst hg
    exact ⟨1, fun _ ↦ Set.univ, fun _ ↦ TauCeti.IsRationalNormalPolyhedron.univ _, by ext x; simp⟩
  · subst hf; exact ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i,
      by ext x; simp [ne_comm.mp (tropEval_ne_top_of_ne_zero x hg)]⟩
  · subst hg; exact ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, by ext x; simp [hf]⟩
  · let eqv := Fintype.equivFin {p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) // p ∈ f.support ×ˢ g.support}
    let P : Fin (Fintype.card {p // p ∈ f.support ×ˢ g.support}) → Set (Fin n → ℝ) := fun idx ↦
      let p := eqv.symm idx
      {x | (∀ e ∈ f.support, tropEval x (MvPolynomial.monomial p.1.1 (f.coeff p.1.1)) ≤
            tropEval x (MvPolynomial.monomial e (f.coeff e))) ∧
        (∀ e ∈ g.support, tropEval x (MvPolynomial.monomial p.1.2 (g.coeff p.1.2)) ≤
            tropEval x (MvPolynomial.monomial e (g.coeff e))) ∧
        tropEval x (MvPolynomial.monomial p.1.1 (f.coeff p.1.1)) =
          tropEval x (MvPolynomial.monomial p.1.2 (g.coeff p.1.2))}
    refine ⟨_, P, fun idx ↦ ?_, ?_⟩
    · have hp := Finset.mem_product.mp (eqv.symm idx).2
      exact isRationalNormalPolyhedron_pair_cell f g hp.1 hp.2
    · ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, P]; constructor
      · intro hx
        have hinf : ∀ (p : TropPoly n) (_ : p ≠ 0), tropEval x p ∈
            (fun e ↦ tropEval x (MvPolynomial.monomial e (p.coeff e))) '' p.support :=
          fun p hp ↦ by
            have h := Finset.inf_mem_of_nonempty (MvPolynomial.support_nonempty.mpr hp)
              (f := fun e ↦ tropEval x (MvPolynomial.monomial e (p.coeff e)))
            rwa [show p.support.inf (fun e ↦ tropEval x (MvPolynomial.monomial e (p.coeff e))) =
              tropEval x p by conv_rhs => rw [p.as_sum, tropEval_sum]] at h
        obtain ⟨e₁, he₁, hfe₁⟩ := hinf f hf; obtain ⟨e₂, he₂, hge₂⟩ := hinf g hg
        dsimp only at hfe₁ hge₂
        refine ⟨eqv ⟨(e₁, e₂), Finset.mem_product.mpr ⟨he₁, he₂⟩⟩, ?_⟩
        simp only [Equiv.symm_apply_apply]
        refine ⟨fun e he ↦ ?_, fun e he ↦ ?_, hfe₁.trans (hx.trans hge₂.symm)⟩
        · rw [hfe₁]; conv_lhs => rw [f.as_sum, tropEval_sum]
          exact Finset.inf_le he
        · rw [hge₂]; conv_lhs => rw [g.as_sum, tropEval_sum]
          exact Finset.inf_le he
      · rintro ⟨idx, h1, h2, h3⟩
        have hp := Finset.mem_product.mp (eqv.symm idx).2
        have hev : ∀ (p : TropPoly n) {e₀ : Fin n →₀ ℕ}, e₀ ∈ p.support →
            (∀ e ∈ p.support, tropEval x (MvPolynomial.monomial e₀ (p.coeff e₀)) ≤
                tropEval x (MvPolynomial.monomial e (p.coeff e))) →
            tropEval x p = tropEval x (MvPolynomial.monomial e₀ (p.coeff e₀)) :=
          fun p e₀ he₀ hle ↦ by
            have hsum : tropEval x p =
                p.support.inf (fun e ↦ tropEval x (MvPolynomial.monomial e (p.coeff e))) := by
              conv_lhs => rw [p.as_sum, tropEval_sum]
            rw [hsum]; exact le_antisymm (Finset.inf_le he₀) (Finset.le_inf hle)
        rw [hev f hp.1 h1, hev g hp.2 h2, h3]

private lemma isMinPlusPrevariety_halfspace {n : ℕ} (g : (Fin n → ℝ) →ᴬ[ℝ] ℝ)
    (hg : TauCeti.Toric.IsRationalFunctional (TauCeti.Toric.isIntegralLattice_intCast n)
      g.toAffineMap.linear) : IsMinPlusPrevariety {x : Fin n → ℝ | g x ≤ 0} := by
  obtain ⟨q, m, hm⟩ := TauCeti.Toric.IsRationalFunctional.iff_exists_character.mp hg
  let D : ℝ := (q.den : ℝ); have hDpos : 0 < D := Nat.cast_pos.mpr q.den_pos
  let z : Fin n → ℤ := fun j ↦ m (Pi.single j 1)
  let α : Fin n → ℕ := fun j ↦ (q.num * z j).toNat
  let β : Fin n → ℕ := fun j ↦ (-(q.num * z j)).toNat
  let b : ℝ := -(g 0)
  have hlin : ∀ x : Fin n → ℝ,
      D * g.toAffineMap.linear x = ∑ j : Fin n, ((α j : ℝ) - (β j : ℝ)) * x j := fun x ↦ by
    have hx : x = ∑ j : Fin n, x j • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hchar : (TauCeti.Toric.isIntegralLattice_intCast n).realCharacter m.toAddMonoidHom x =
        ∑ j : Fin n, (z j : ℝ) * x j := by
      conv_lhs => rw [hx]
      simp only [map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hs : Pi.single j (1 : ℝ) = (Int.castAddHom ℝ).compLeft (Fin n) (Pi.single j 1) := by
        ext k; simp [Pi.single_apply, apply_ite]
      rw [hs, (TauCeti.Toric.isIntegralLattice_intCast n).realCharacter_apply]; simp [z, mul_comm]
    rw [hm, LinearMap.smul_apply, smul_eq_mul, hchar, Rat.cast_def q, ← mul_assoc,
      mul_div_cancel₀ _ hDpos.ne', Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (α j : ℝ) - (β j : ℝ) = (q.num : ℝ) * (z j : ℝ) by
      exact_mod_cast Int.toNat_sub_toNat_neg (q.num * z j), mul_assoc]
  refine ⟨{(tropMonomial α + MvPolynomial.C (MinTropical.trop ((D * b : ℝ) : WithTop ℝ)) *
      tropMonomial β, tropMonomial α)}, ?_⟩
  ext x; simp only [minPlusPrevariety, Finset.mem_singleton, forall_eq, Set.mem_ofPred_eq,
    tropEval_add, tropEval_mul, tropEval_C, MinTropical.untrop_trop, tropEval_tropMonomial,
    ← WithTop.coe_add, ← WithTop.coe_min, WithTop.coe_inj, min_eq_left_iff]
  have hgx : D * g x = (∑ j : Fin n, (α j : ℝ) * x j) -
      (D * b + ∑ j : Fin n, (β j : ℝ) * x j) := by
    have hsub := g.contLinear_apply_vsub x 0
    change g.toAffineMap.linear (x - 0) = g x - g 0 at hsub; rw [sub_zero] at hsub
    rw [show g x = g.toAffineMap.linear x + g 0 by linarith, mul_add, hlin x]
    simp only [sub_mul, Finset.sum_sub_distrib, b]; ring
  have hle : g x ≤ 0 ↔ D * g x ≤ 0 := ⟨fun h ↦ mul_nonpos_of_nonneg_of_nonpos hDpos.le h,
    fun h ↦ by by_contra hgt; push Not at hgt; linarith [mul_pos hDpos hgt]⟩
  rw [hle, hgx, sub_nonpos]

private lemma isMinPlusPrevariety_of_rationalPolyhedron {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : TauCeti.IsRationalNormalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast n) P) :
    IsMinPlusPrevariety P := by
  obtain ⟨Q, rfl⟩ := TauCeti.isRationalNormalPolyhedron_iff.mp hP
  rw [show Q.carrier = ⋂ j : Fin Q.numConstraints, {x | Q.inequality j x ≤ 0} by
    ext x; simp [TauCeti.RationalAffinePolyhedron.mem_carrier]]
  have hind : ∀ (m : ℕ) (g : Fin m → Set (Fin n → ℝ)),
      (∀ j, IsMinPlusPrevariety (g j)) → IsMinPlusPrevariety (⋂ j, g j) := by
    intro m; induction m with
    | zero => intro _ _; exact ⟨∅, by ext x; simp [minPlusPrevariety]⟩
    | succ m ih =>
      intro g hg; rw [show (⋂ j : Fin (m + 1), g j) = g 0 ∩ ⋂ j : Fin m, g j.succ by
        ext x; simp [Fin.forall_fin_succ]]
      exact isMinPlusPrevariety_inter (hg 0) (ih (g ∘ Fin.succ) fun j ↦ hg j.succ)
  exact hind Q.numConstraints _ fun j ↦
    isMinPlusPrevariety_halfspace (Q.inequality j) (Q.rational_linear j)

/-- A subset of `ℝ^n` is a min-plus prevariety iff it is a finite union of rational-normal
polyhedra relative to `ℤ^n`. -/
theorem isMinPlusPrevariety_iff_isRationalNormalPolyhedralUnion {n : ℕ} (V : Set (Fin n → ℝ)) :
    IsMinPlusPrevariety V ↔ IsRationalNormalPolyhedralUnion V := by
  constructor
  · rintro ⟨eqs, rfl⟩; induction eqs using Finset.induction_on with
    | empty => exact ⟨1, fun _ ↦ Set.univ, fun _ ↦ TauCeti.IsRationalNormalPolyhedron.univ _,
        by ext x; simp [minPlusPrevariety]⟩
    | @insert p s _ ih =>
      rw [show minPlusPrevariety (insert p s) =
        {x : Fin n → ℝ | tropEval x p.1 = tropEval x p.2} ∩ minPlusPrevariety s by
          ext x; simp [minPlusPrevariety]]
      exact isRationalNormalPolyhedralUnion_inter (isRationalNormalPolyhedralUnion_pair p.1 p.2) ih
  · rintro ⟨k, P, hP, rfl⟩; induction k with
    | zero => exact ⟨{(1, MvPolynomial.C (MinTropical.trop (1 : WithTop ℝ)))},
        by ext x; simp [minPlusPrevariety]⟩
    | succ k ih =>
      rw [show (⋃ i : Fin (k + 1), P i) = P 0 ∪ ⋃ i : Fin k, P i.succ by
        ext x; simp [Fin.exists_fin_succ]]
      exact isMinPlusPrevariety_union (isMinPlusPrevariety_of_rationalPolyhedron (hP 0))
        (ih (P ∘ Fin.succ) fun i ↦ hP i.succ)

/-! ### Tropical independence and certificates -/

/-- A tropical linear combination `min_j (b j + f j)` formed from coefficients `b : ι → ℝ`. -/
noncomputable def tropCertificate {n : ℕ} {ι : Type*} [Fintype ι] (f : ι → TropPoly n)
    (b : ι → ℝ) : TropPoly n :=
  ∑ j : ι, MvPolynomial.C (MinTropical.trop (b j : WithTop ℝ)) * f j

/-- Definitional unfolding of `tropCertificate`. -/
theorem tropCertificate_def {n : ℕ} {ι : Type*} [Fintype ι] (f : ι → TropPoly n) (b : ι → ℝ) :
    tropCertificate f b =
      ∑ j : ι, MvPolynomial.C (MinTropical.trop (b j : WithTop ℝ)) * f j := rfl

/-- Evaluation of a tropical certificate `tropCertificate f b` at `x : Fin n → ℝ`. -/
@[simp, grind =] theorem tropEval_tropCertificate {n : ℕ} {ι : Type*} [Fintype ι]
    (f : ι → TropPoly n) (b : ι → ℝ) (x : Fin n → ℝ) :
    tropEval x (tropCertificate f b) =
      Finset.univ.inf (fun j ↦ (b j : WithTop ℝ) + tropEval x (f j)) := by
  simp [tropCertificate_def]

/-- Tropical polynomials `f : ι → TropPoly n` are tropically independent on `V` when there exist
`b : ι → ℝ` and `v : ι → Fin n → ℝ` in `V` such that each `f j₀` attains the strict minimum at
`v j₀` with finite value. -/
def TropIndependentOn {n : ℕ} {ι : Type*} (V : Set (Fin n → ℝ))
    (f : ι → TropPoly n) : Prop :=
  ∃ (b : ι → ℝ) (v : ι → Fin n → ℝ),
    (∀ j, v j ∈ V) ∧ (∀ j, tropEval (v j) (f j) ≠ ⊤) ∧
    ∀ j₀ j, j ≠ j₀ →
      ((b j₀ : WithTop ℝ) + tropEval (v j₀) (f j₀)) <
        ((b j : WithTop ℝ) + tropEval (v j₀) (f j))

/-- Definitional unfolding of `TropIndependentOn`. -/
theorem tropIndependentOn_def {n : ℕ} {ι : Type*} (V : Set (Fin n → ℝ))
    (f : ι → TropPoly n) :
    TropIndependentOn V f ↔
      ∃ (b : ι → ℝ) (v : ι → Fin n → ℝ),
        (∀ j, v j ∈ V) ∧ (∀ j, tropEval (v j) (f j) ≠ ⊤) ∧
        ∀ j₀ j, j ≠ j₀ →
          ((b j₀ : WithTop ℝ) + tropEval (v j₀) (f j₀)) <
            ((b j : WithTop ℝ) + tropEval (v j₀) (f j)) := Iff.rfl

private lemma withTop_add_cancel_right {a b c : WithTop ℝ} (hc : c ≠ ⊤) :
    a + c ≤ b + c → a ≤ b := by
  cases a <;> cases b <;> cases c <;> simp_all [← WithTop.coe_add]

/-- Certificate coefficients for a tropically independent family on `V` are uniquely determined
by the pointwise evaluation on `V`, even over `WithTop ℝ`. -/
theorem certificate_coeffs_unique {n : ℕ} {ι : Type*} [Fintype ι]
    {V : Set (Fin n → ℝ)} {f : ι → TropPoly n} {b : ι → ℝ} {v : ι → Fin n → ℝ}
    (hv : ∀ j, v j ∈ V) (hf : ∀ j, tropEval (v j) (f j) ≠ ⊤)
    (hcert : ∀ j₀ j, j ≠ j₀ → ((b j₀ : WithTop ℝ) + tropEval (v j₀) (f j₀)) <
      ((b j : WithTop ℝ) + tropEval (v j₀) (f j))) {b' : ι → WithTop ℝ}
    (heq : ∀ x ∈ V, tropEval x (tropCertificate f b) = MinTropical.untrop
      (∑ j : ι, MinTropical.trop (b' j) *
        MvPolynomial.eval (fun k ↦ MinTropical.trop (x k : WithTop ℝ)) (f j))) :
    ∀ j, b' j = (b j : WithTop ℝ) := by
  have heq_inf : ∀ x ∈ V, Finset.univ.inf (fun j ↦ (b j : WithTop ℝ) + tropEval x (f j)) =
      Finset.univ.inf (fun j ↦ b' j + tropEval x (f j)) := fun x hx ↦ by
    have h := heq x hx; rw [tropEval_tropCertificate, MinTropical.Finset.untrop_sum'] at h
    simpa [Function.comp_def, tropEval_def] using h
  have hcert_val : ∀ j₀,
      tropEval (v j₀) (tropCertificate f b) = (b j₀ : WithTop ℝ) + tropEval (v j₀) (f j₀) := by
    intro j₀; rw [tropEval_tropCertificate]
    refine le_antisymm (Finset.inf_le (Finset.mem_univ j₀)) (Finset.le_inf fun j _ ↦ ?_)
    rcases eq_or_ne j j₀ with rfl | hne; · exact le_rfl
    · exact (hcert j₀ j hne).le
  have hle : ∀ j₀, (b j₀ : WithTop ℝ) ≤ b' j₀ := fun j₀ ↦ by
    have h1 := heq_inf (v j₀) (hv j₀); rw [← tropEval_tropCertificate, hcert_val j₀] at h1
    exact withTop_add_cancel_right (hf j₀) (by rw [h1]; exact Finset.inf_le (Finset.mem_univ j₀))
  intro j₀; have h1 := heq_inf (v j₀) (hv j₀); rw [← tropEval_tropCertificate, hcert_val j₀] at h1
  obtain ⟨j₁, _, hj₁⟩ := Finset.inf_mem_of_nonempty ⟨j₀, Finset.mem_univ j₀⟩
    (f := fun j ↦ b' j + tropEval (v j₀) (f j))
  change b' j₁ + tropEval (v j₀) (f j₁) = _ at hj₁; rw [← h1] at hj₁
  have hj_eq : j₁ = j₀ := by
    by_contra hne
    have hlt := lt_of_lt_of_le (hcert j₀ j₁ hne) (add_le_add (hle j₁) le_rfl)
    rw [hj₁] at hlt; exact lt_irrefl _ hlt
  rw [hj_eq] at hj₁; exact le_antisymm (withTop_add_cancel_right (hf j₀) (le_of_eq hj₁)) (hle j₀)

/-- Tropical independence on `V` is equivalent to the existence of a tropical linear combination
not coinciding on `V` with any tropical linear combination of a proper subset. -/
theorem tropIndependentOn_iff_not_proper_subset_comb {n : ℕ} {ι : Type*} [Fintype ι]
    (V : Set (Fin n → ℝ)) (f : ι → TropPoly n) :
    TropIndependentOn V f ↔ ∃ b : ι → ℝ, (∀ j, ∃ x ∈ V, tropEval x (f j) ≠ ⊤) ∧
      ∀ (S : Finset ι), S ≠ Finset.univ → ∀ b' : S → ℝ, ∃ x ∈ V,
        tropEval x (tropCertificate f b) ≠
          tropEval x (∑ s : S, MvPolynomial.C (MinTropical.trop (b' s : WithTop ℝ)) * f s.1) := by
  classical
  constructor
  · rintro ⟨b, v, hv, hf, hcert⟩
    refine ⟨b, fun j ↦ ⟨v j, hv j, hf j⟩, fun S hS b' ↦ ?_⟩
    by_contra hcontra; push Not at hcontra
    let b'' : ι → WithTop ℝ := fun j ↦ if hj : j ∈ S then (b' ⟨j, hj⟩ : WithTop ℝ) else ⊤
    have huniq := certificate_coeffs_unique hv hf hcert (b' := b'') fun x hx ↦ by
      rw [hcontra x hx, tropEval_sum, MinTropical.Finset.untrop_sum']
      refine le_antisymm (Finset.le_inf fun j _ ↦ ?_) (Finset.le_inf fun s _ ↦ ?_)
      · by_cases hj : j ∈ S
        · refine Finset.inf_le_of_le (Finset.mem_univ ⟨j, hj⟩) ?_
          simp [b'', hj, tropEval_def]
        · simp [b'', hj]
      · refine Finset.inf_le_of_le (Finset.mem_univ s.1) ?_
        simp [b'', s.2, tropEval_def]
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, j₀ ∉ S := by
      by_contra hall; push Not at hall; exact hS (Finset.eq_univ_of_forall hall)
    have hbad := huniq j₀; dsimp only [b''] at hbad
    rw [dite_eq_right (fun hmem ↦ False.elim (hj₀ hmem))] at hbad
    exact WithTop.top_ne_coe hbad
  · rintro ⟨b, _, hproper⟩
    have hpt : ∀ j₀ : ι, ∃ x ∈ V, tropEval x (f j₀) ≠ ⊤ ∧ ∀ j : ι, j ≠ j₀ →
        ((b j₀ : WithTop ℝ) + tropEval x (f j₀)) <
          ((b j : WithTop ℝ) + tropEval x (f j)) := fun j₀ ↦ by
      let S : Finset ι := Finset.univ.erase j₀
      have hS : S ≠ Finset.univ := fun h ↦ by
        have hm : j₀ ∈ Finset.univ := Finset.mem_univ j₀
        rw [← h] at hm; exact Finset.notMem_erase j₀ Finset.univ hm
      obtain ⟨x, hxV, hxne⟩ := hproper S hS (fun s ↦ b s.1)
      have hmin : ((b j₀ : WithTop ℝ) + tropEval x (f j₀)) <
          S.inf (fun j ↦ (b j : WithTop ℝ) + tropEval x (f j)) := by
        rw [show tropEval x (tropCertificate f b) =
            min ((b j₀ : WithTop ℝ) + tropEval x (f j₀))
              (S.inf (fun j ↦ (b j : WithTop ℝ) + tropEval x (f j))) by
          rw [tropEval_tropCertificate, ← Finset.insert_erase (Finset.mem_univ j₀),
            Finset.inf_insert],
          show tropEval x
            (∑ s : S, MvPolynomial.C (MinTropical.trop (b s.1 : WithTop ℝ)) * f s.1) =
            S.inf (fun j ↦ (b j : WithTop ℝ) + tropEval x (f j)) by
          rw [tropEval_sum]; exact le_antisymm
            (Finset.le_inf fun j hj ↦ Finset.inf_le_of_le (Finset.mem_univ ⟨j, hj⟩) (by simp))
            (Finset.le_inf fun s _ ↦ Finset.inf_le_of_le s.2 (by simp))] at hxne
        rcases lt_trichotomy ((b j₀ : WithTop ℝ) + tropEval x (f j₀))
            (S.inf (fun j ↦ (b j : WithTop ℝ) + tropEval x (f j))) with h | h | h
        · exact h
        · exact False.elim (hxne ((min_eq_left h.le).trans h))
        · exact False.elim (hxne (min_eq_right h.le))
      exact ⟨x, hxV, fun htop ↦ by rw [htop, WithTop.add_top] at hmin; exact not_top_lt hmin,
        fun j hj ↦ lt_of_lt_of_le hmin
          (Finset.inf_le (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))⟩
    choose v hvV hvf hvstrict using hpt; exact ⟨b, v, hvV, hvf, hvstrict⟩

/-! ### Monomial sets, invariance properties, and tropical Hilbert functions -/

/-- The finite set of `n`-tuples of natural numbers with sum at most `k`. -/
def monomialDeclsLe (n k : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (k + 1)).filter fun α ↦ ∑ j, α j ≤ k

/-- The finite set of `n`-tuples of natural numbers with each coordinate at most `k`. -/
def monomialBoxDecls (n k : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun _ : Fin n ↦ Finset.range (k + 1)

/-- Membership in `monomialDeclsLe n k` is equivalent to having coordinate sum at most `k`. -/
@[simp] theorem mem_monomialDeclsLe {n k : ℕ} {α : Fin n → ℕ} :
    α ∈ monomialDeclsLe n k ↔ ∑ j, α j ≤ k := by
  simp only [monomialDeclsLe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff, and_iff_right_iff_imp]
  exact fun hs j ↦ le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)) hs

/-- Membership in `monomialBoxDecls n k` is equivalent to each coordinate being at most `k`. -/
@[simp] theorem mem_monomialBoxDecls {n k : ℕ} {α : Fin n → ℕ} :
    α ∈ monomialBoxDecls n k ↔ ∀ j, α j ≤ k := by simp [monomialBoxDecls]

/-- Every exponent tuple of total degree at most `k` lies in the `k`-box. -/
theorem monomialDeclsLe_subset_monomialBoxDecls (n k : ℕ) :
    monomialDeclsLe n k ⊆ monomialBoxDecls n k := fun _ hα ↦ mem_monomialBoxDecls.mpr fun j ↦
  le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
    (mem_monomialDeclsLe.mp hα)

/-- Monotonicity of `monomialDeclsLe n k` in `k`. -/
theorem monomialDeclsLe_mono {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    monomialDeclsLe n k₁ ⊆ monomialDeclsLe n k₂ :=
  fun _ hα ↦ mem_monomialDeclsLe.mpr ((mem_monomialDeclsLe.mp hα).trans hk)

/-- Monotonicity of `monomialBoxDecls n k` in `k`. -/
theorem monomialBoxDecls_mono {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    monomialBoxDecls n k₁ ⊆ monomialBoxDecls n k₂ :=
  fun _ hα ↦ mem_monomialBoxDecls.mpr fun j ↦ (mem_monomialBoxDecls.mp hα j).trans hk

/-- A finite set `S` of exponent vectors is tropically independent on `V` when the corresponding
pure tropical monomials are tropically independent on `V`. -/
def TropMonomialsIndepOn {n : ℕ} (V : Set (Fin n → ℝ)) (S : Finset (Fin n → ℕ)) : Prop :=
  TropIndependentOn V (fun α : S ↦ tropMonomial α.1)

/-- The empty set of monomials is always tropically independent on `V`. -/
theorem tropMonomialsIndepOn_empty {n : ℕ} (V : Set (Fin n → ℝ)) : TropMonomialsIndepOn V ∅ :=
  ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩

/-- Monotonicity of `TropMonomialsIndepOn` under passing to a subset of monomials. -/
theorem tropMonomialsIndepOn_mono {n : ℕ} {V : Set (Fin n → ℝ)} {S₁ S₂ : Finset (Fin n → ℕ)}
    (hS : S₁ ⊆ S₂) (h : TropMonomialsIndepOn V S₂) : TropMonomialsIndepOn V S₁ := by
  obtain ⟨b, v, hv, hf, hcert⟩ := h
  exact ⟨fun s ↦ b ⟨s.1, hS s.2⟩, fun s ↦ v ⟨s.1, hS s.2⟩, fun s ↦ hv ⟨s.1, hS s.2⟩,
    fun s ↦ hf ⟨s.1, hS s.2⟩, fun s₀ s hne ↦ hcert ⟨s₀.1, hS s₀.2⟩ ⟨s.1, hS s.2⟩
      fun heq ↦ hne (Subtype.ext (congrArg (Subtype.val : S₂ → _) heq))⟩

/-- Monotonicity of `TropMonomialsIndepOn` under enlarging the set `V`. -/
theorem tropMonomialsIndepOn_mono_set {n : ℕ} {V₁ V₂ : Set (Fin n → ℝ)}
    {S : Finset (Fin n → ℕ)} (hV : V₁ ⊆ V₂) (h : TropMonomialsIndepOn V₁ S) :
    TropMonomialsIndepOn V₂ S := by
  obtain ⟨b, v, hv, hf, hcert⟩ := h; exact ⟨b, v, fun s ↦ hV (hv s), hf, hcert⟩

private lemma tropMonomialsIndepOn_translate_fwd {n : ℕ} (V : Set (Fin n → ℝ)) (a : Fin n → ℝ)
    (S : Finset (Fin n → ℕ)) :
    TropMonomialsIndepOn V S → TropMonomialsIndepOn ((fun x ↦ x + a) '' V) S := by
  rintro ⟨b, v, hv, _, hcert⟩
  refine ⟨fun s ↦ b s - ∑ j, (s.1 j : ℝ) * a j, fun s ↦ v s + a,
    fun s ↦ ⟨v s, hv s, rfl⟩, fun _ ↦ tropEval_tropMonomial_ne_top _ _, fun s₀ s hne ↦ ?_⟩
  have hlt := hcert s₀ s hne
  simp only [tropEval_tropMonomial, ← WithTop.coe_add, WithTop.coe_lt_coe, Pi.add_apply] at hlt ⊢
  have hsum : ∀ α : Fin n → ℕ, ∑ j : Fin n, (α j : ℝ) * (v s₀ j + a j) =
      ∑ j : Fin n, (α j : ℝ) * v s₀ j + ∑ j : Fin n, (α j : ℝ) * a j :=
    fun α ↦ by simp only [mul_add, Finset.sum_add_distrib]
  rw [hsum s₀.1, hsum s.1]; linarith

/-- Translation invariance of tropical monomial independence on `V`. -/
theorem tropMonomialsIndepOn_translate {n : ℕ} (V : Set (Fin n → ℝ)) (a : Fin n → ℝ)
    (S : Finset (Fin n → ℕ)) :
    TropMonomialsIndepOn ((fun x ↦ x + a) '' V) S ↔ TropMonomialsIndepOn V S := by
  refine ⟨fun h ↦ ?_, tropMonomialsIndepOn_translate_fwd V a S⟩
  have hV : V = (fun x ↦ x + (-a)) '' ((fun x ↦ x + a) '' V) := by
    ext x; simp only [Set.mem_image]
    exact ⟨fun hx ↦ ⟨x + a, ⟨x, hx, rfl⟩, by simp⟩, by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa⟩
  rw [hV]; exact tropMonomialsIndepOn_translate_fwd _ (-a) S h

/-- Coordinatewise sign reflection on `ℝ^n`. -/
def coordReflect {n : ℕ} (flip : Fin n → Bool) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ if flip j then -x j else x j

/-- Definitional unfolding of `coordReflect`. -/
theorem coordReflect_def {n : ℕ} (flip : Fin n → Bool) (x : Fin n → ℝ) :
    coordReflect flip x = fun j ↦ if flip j then -x j else x j := rfl

/-- Pointwise evaluation of `coordReflect`. -/
@[simp] theorem coordReflect_apply {n : ℕ} (flip : Fin n → Bool) (x : Fin n → ℝ) (j : Fin n) :
    coordReflect flip x j = if flip j then -x j else x j := rfl

/-- Box reflection of exponent vectors `α` in `[0, k]^n` along `flip`. -/
def boxReflect {n : ℕ} (k : ℕ) (flip : Fin n → Bool) (α : Fin n → ℕ) : Fin n → ℕ :=
  fun j ↦ if flip j then k - α j else α j

/-- Definitional unfolding of `boxReflect`. -/
theorem boxReflect_def {n : ℕ} (k : ℕ) (flip : Fin n → Bool) (α : Fin n → ℕ) :
    boxReflect k flip α = fun j ↦ if flip j then k - α j else α j := rfl

/-- Pointwise evaluation of `boxReflect`. -/
@[simp] theorem boxReflect_apply {n : ℕ} (k : ℕ) (flip : Fin n → Bool) (α : Fin n → ℕ) (j : Fin n) :
    boxReflect k flip α j = if flip j then k - α j else α j := rfl

private lemma coordReflect_involutive {n : ℕ} (flip : Fin n → Bool) (x : Fin n → ℝ) :
    coordReflect flip (coordReflect flip x) = x := by
  ext j; cases h : flip j <;> simp [h]

private lemma coordReflect_true_img {n : ℕ} (V : Set (Fin n → ℝ)) :
    coordReflect (fun _ : Fin n ↦ true) '' V = Neg.neg '' V := by
  ext x; constructor <;> rintro ⟨y, hy, rfl⟩ <;> refine ⟨y, hy, ?_⟩ <;>
    ext j <;> simp

private lemma boxReflect_involutive {n k : ℕ} (flip : Fin n → Bool) {α : Fin n → ℕ}
    (hα : α ∈ monomialBoxDecls n k) : boxReflect k flip (boxReflect k flip α) = α := by
  ext j; have := mem_monomialBoxDecls.mp hα j; cases hf : flip j <;> simp [hf]; omega

private lemma boxReflect_mem_monomialBoxDecls {n k : ℕ} (flip : Fin n → Bool) {α : Fin n → ℕ}
    (hα : α ∈ monomialBoxDecls n k) : boxReflect k flip α ∈ monomialBoxDecls n k := by
  rw [mem_monomialBoxDecls] at hα ⊢; intro j; cases hf : flip j <;> simp [hf, hα j]

private lemma boxReflect_injOn {n k : ℕ} (flip : Fin n → Bool) {S : Finset (Fin n → ℕ)}
    (hS : S ⊆ monomialBoxDecls n k) : Set.InjOn (boxReflect k flip) S := fun a ha b hb hab ↦ by
  have h1 := congrArg (boxReflect k flip) hab
  rwa [boxReflect_involutive flip (hS ha), boxReflect_involutive flip (hS hb)] at h1

private lemma sum_boxReflect_mul {n k : ℕ} (flip : Fin n → Bool) {α : Fin n → ℕ}
    (hα : α ∈ monomialBoxDecls n k) (x : Fin n → ℝ) :
    ∑ j : Fin n, (boxReflect k flip α j : ℝ) * x j =
      (∑ j : Fin n, (α j : ℝ) * coordReflect flip x j) +
        ∑ j : Fin n, if flip j then (k : ℝ) * x j else 0 := by
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj := mem_monomialBoxDecls.mp hα j
  cases hf : flip j; · simp [hf]
  · simp only [boxReflect_apply, coordReflect_apply, hf, ↓reduceIte, Nat.cast_sub hj]; ring

/-- Box reflection invariance of tropical monomial independence under coordinatewise negation. -/
theorem tropMonomialsIndepOn_boxReflect {n k : ℕ} (V : Set (Fin n → ℝ))
    (flip : Fin n → Bool) {S : Finset (Fin n → ℕ)} (hS : S ⊆ monomialBoxDecls n k) :
    TropMonomialsIndepOn (coordReflect flip '' V) S ↔
      TropMonomialsIndepOn V (S.image (boxReflect k flip)) := by
  classical
  have hinj := boxReflect_injOn flip hS
  have hmem_inv : ∀ {t : Fin n → ℕ}, t ∈ S.image (boxReflect k flip) →
      boxReflect k flip t ∈ S ∧ t ∈ monomialBoxDecls n k := fun ht ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨by rwa [boxReflect_involutive flip (hS ha)],
      boxReflect_mem_monomialBoxDecls flip (hS ha)⟩
  constructor
  · rintro ⟨b, v, hv, _, hcert⟩
    choose y hyV hy_eq using fun s : S ↦ hv s
    let invF : S.image (boxReflect k flip) → S := fun t ↦ ⟨boxReflect k flip t.1, (hmem_inv t.2).1⟩
    have hinv_inj : Function.Injective invF := fun t₁ t₂ heq ↦ Subtype.ext <| by
      have h1 := congrArg (fun u : S ↦ boxReflect k flip u.1) heq
      change boxReflect k flip (boxReflect k flip t₁.1) =
        boxReflect k flip (boxReflect k flip t₂.1) at h1
      rwa [boxReflect_involutive flip (hmem_inv t₁.2).2,
        boxReflect_involutive flip (hmem_inv t₂.2).2] at h1
    refine ⟨fun t ↦ b (invF t), fun t ↦ y (invF t), fun t ↦ hyV (invF t),
      fun _ ↦ tropEval_tropMonomial_ne_top _ _, fun t₀ t hne ↦ ?_⟩
    have hlt := hcert (invF t₀) (invF t) (fun h ↦ hne (hinv_inj h))
    simp only [tropEval_tropMonomial, ← WithTop.coe_add, WithTop.coe_lt_coe] at hlt ⊢
    rw [← hy_eq (invF t₀)] at hlt
    have h1 := sum_boxReflect_mul flip (hS (hmem_inv t₀.2).1) (y (invF t₀))
    have h2 := sum_boxReflect_mul flip (hS (hmem_inv t.2).1) (y (invF t₀))
    rw [show boxReflect k flip (invF t₀).1 = t₀.1 from
      boxReflect_involutive flip (hmem_inv t₀.2).2] at h1
    rw [show boxReflect k flip (invF t).1 = t.1 from
      boxReflect_involutive flip (hmem_inv t.2).2] at h2
    linarith
  · rintro ⟨b, v, hv, _, hcert⟩
    let fwd : S → S.image (boxReflect k flip) :=
      fun s ↦ ⟨boxReflect k flip s.1, Finset.mem_image_of_mem _ s.2⟩
    refine ⟨fun s ↦ b (fwd s), fun s ↦ coordReflect flip (v (fwd s)),
      fun s ↦ ⟨v (fwd s), hv (fwd s), rfl⟩, fun _ ↦ tropEval_tropMonomial_ne_top _ _,
      fun s₀ s hne ↦ ?_⟩
    have hlt := hcert (fwd s₀) (fwd s)
      (fun heq ↦ hne (Subtype.ext (hinj s.2 s₀.2 (congrArg Subtype.val heq))))
    simp only [tropEval_tropMonomial, ← WithTop.coe_add, WithTop.coe_lt_coe] at hlt ⊢
    have h1 := sum_boxReflect_mul flip (hS s₀.2) (v (fwd s₀))
    have h2 := sum_boxReflect_mul flip (hS s.2) (v (fwd s₀))
    dsimp only [fwd] at h1 h2; linarith

/-- Negating `V` sends any `k`-box independent set `S` to `S'` of equal card on `V`. -/
theorem tropMonomialsIndepOn_of_equiv_neg {n k : ℕ} (V : Set (Fin n → ℝ))
    {S : Finset (Fin n → ℕ)} (hS : S ⊆ monomialBoxDecls n k)
    (h : TropMonomialsIndepOn (Neg.neg '' V) S) :
    ∃ S' ⊆ monomialBoxDecls n k, S'.card = S.card ∧ TropMonomialsIndepOn V S' := by
  rw [← coordReflect_true_img V] at h
  refine ⟨S.image (boxReflect k (fun _ ↦ true)), fun t ht ↦ ?_,
    Finset.card_image_of_injOn (boxReflect_injOn _ hS),
    (tropMonomialsIndepOn_boxReflect V (fun _ ↦ true) hS).mp h⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht; exact boxReflect_mem_monomialBoxDecls _ (hS ha)

/-- The tropical Hilbert function `TH_V(k)`: max independent subset size in `monomialDeclsLe`. -/
noncomputable def tropHilbert {n : ℕ} (V : Set (Fin n → ℝ)) (k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ S ⊆ monomialDeclsLe n k, TropMonomialsIndepOn V S ∧ S.card = m}

/-- The box tropical Hilbert function `TH_V^{(□)}(k)`: max independent subset size in box. -/
noncomputable def tropHilbertBox {n : ℕ} (V : Set (Fin n → ℝ)) (k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ S ⊆ monomialBoxDecls n k, TropMonomialsIndepOn V S ∧ S.card = m}

private lemma indepSetNe {n : ℕ} (V : Set (Fin n → ℝ)) (U : Finset (Fin n → ℕ)) :
    {m : ℕ | ∃ S ⊆ U, TropMonomialsIndepOn V S ∧ S.card = m}.Nonempty :=
  ⟨0, ∅, Finset.empty_subset _, tropMonomialsIndepOn_empty V, Finset.card_empty⟩

private lemma indepSetBdd {n : ℕ} (V : Set (Fin n → ℝ)) (U : Finset (Fin n → ℕ)) :
    BddAbove {m : ℕ | ∃ S ⊆ U, TropMonomialsIndepOn V S ∧ S.card = m} :=
  ⟨U.card, by rintro m ⟨S, hS, _, rfl⟩; exact Finset.card_le_card hS⟩

/-- There exists an independent subset of `monomialDeclsLe n k` achieving `tropHilbert V k`. -/
theorem exists_finset_indep_card_eq_tropHilbert {n : ℕ} (V : Set (Fin n → ℝ)) (k : ℕ) :
    ∃ S ⊆ monomialDeclsLe n k, TropMonomialsIndepOn V S ∧ S.card = tropHilbert V k :=
  Nat.sSup_mem (indepSetNe V _) (indepSetBdd V _)

/-- There exists an independent subset of `monomialBoxDecls n k` achieving `tropHilbertBox V k`. -/
theorem exists_finset_indep_card_eq_tropHilbertBox {n : ℕ} (V : Set (Fin n → ℝ)) (k : ℕ) :
    ∃ S ⊆ monomialBoxDecls n k, TropMonomialsIndepOn V S ∧ S.card = tropHilbertBox V k :=
  Nat.sSup_mem (indepSetNe V _) (indepSetBdd V _)

/-- Upper bound on `tropHilbert V k` by `(monomialDeclsLe n k).card`. -/
theorem tropHilbert_le_card_monomialDeclsLe {n : ℕ} (V : Set (Fin n → ℝ)) (k : ℕ) :
    tropHilbert V k ≤ (monomialDeclsLe n k).card :=
  csSup_le (indepSetNe V _) fun _ ⟨_, hS, _, hm⟩ ↦ hm ▸ Finset.card_le_card hS

/-- Upper bound on `tropHilbertBox V k` by `(monomialBoxDecls n k).card`. -/
theorem tropHilbertBox_le_card_monomialBoxDecls {n : ℕ} (V : Set (Fin n → ℝ)) (k : ℕ) :
    tropHilbertBox V k ≤ (monomialBoxDecls n k).card :=
  csSup_le (indepSetNe V _) fun _ ⟨_, hS, _, hm⟩ ↦ hm ▸ Finset.card_le_card hS

/-- Any independent set in `monomialDeclsLe n k` has cardinality at most `tropHilbert V k`. -/
theorem card_le_tropHilbert {n : ℕ} {V : Set (Fin n → ℝ)} {k : ℕ} {S : Finset (Fin n → ℕ)}
    (hS : S ⊆ monomialDeclsLe n k) (hind : TropMonomialsIndepOn V S) :
    S.card ≤ tropHilbert V k := le_csSup (indepSetBdd V _) ⟨S, hS, hind, rfl⟩

/-- Any independent set in `monomialBoxDecls n k` has cardinality at most `tropHilbertBox V k`. -/
theorem card_le_tropHilbertBox {n : ℕ} {V : Set (Fin n → ℝ)} {k : ℕ} {S : Finset (Fin n → ℕ)}
    (hS : S ⊆ monomialBoxDecls n k) (hind : TropMonomialsIndepOn V S) :
    S.card ≤ tropHilbertBox V k := le_csSup (indepSetBdd V _) ⟨S, hS, hind, rfl⟩

/-- The standard tropical Hilbert function is bounded above by the box variant. -/
theorem tropHilbert_le_tropHilbertBox {n : ℕ} (V : Set (Fin n → ℝ)) (k : ℕ) :
    tropHilbert V k ≤ tropHilbertBox V k :=
  csSup_le (indepSetNe V _) fun _ ⟨_, hS, hi, hm⟩ ↦
    hm ▸ card_le_tropHilbertBox (hS.trans (monomialDeclsLe_subset_monomialBoxDecls n k)) hi

/-- Monotonicity of `tropHilbert` with respect to `V`. -/
theorem tropHilbert_mono_left {n : ℕ} {V₁ V₂ : Set (Fin n → ℝ)} (hV : V₁ ⊆ V₂) (k : ℕ) :
    tropHilbert V₁ k ≤ tropHilbert V₂ k :=
  csSup_le (indepSetNe V₁ _) fun _ ⟨_, hS, hi, hm⟩ ↦
    hm ▸ card_le_tropHilbert hS (tropMonomialsIndepOn_mono_set hV hi)

/-- Monotonicity of `tropHilbert` with respect to `k`. -/
theorem tropHilbert_mono_right {n : ℕ} (V : Set (Fin n → ℝ)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    tropHilbert V k₁ ≤ tropHilbert V k₂ :=
  csSup_le (indepSetNe V _) fun _ ⟨_, hS, hi, hm⟩ ↦
    hm ▸ card_le_tropHilbert (hS.trans (monomialDeclsLe_mono hk)) hi

/-- Monotonicity of `tropHilbertBox` with respect to `V`. -/
theorem tropHilbertBox_mono_left {n : ℕ} {V₁ V₂ : Set (Fin n → ℝ)} (hV : V₁ ⊆ V₂) (k : ℕ) :
    tropHilbertBox V₁ k ≤ tropHilbertBox V₂ k :=
  csSup_le (indepSetNe V₁ _) fun _ ⟨_, hS, hi, hm⟩ ↦
    hm ▸ card_le_tropHilbertBox hS (tropMonomialsIndepOn_mono_set hV hi)

/-- Monotonicity of `tropHilbertBox` with respect to `k`. -/
theorem tropHilbertBox_mono_right {n : ℕ} (V : Set (Fin n → ℝ)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    tropHilbertBox V k₁ ≤ tropHilbertBox V k₂ :=
  csSup_le (indepSetNe V _) fun _ ⟨_, hS, hi, hm⟩ ↦
    hm ▸ card_le_tropHilbertBox (hS.trans (monomialBoxDecls_mono hk)) hi

/-- On the empty set, `tropHilbert` vanishes. -/
@[simp] theorem tropHilbert_empty {n : ℕ} (k : ℕ) : tropHilbert (∅ : Set (Fin n → ℝ)) k = 0 :=
  Nat.eq_zero_of_le_zero (csSup_le (indepSetNe ∅ _) fun _ ⟨S, _, ⟨_, _, hv, _, _⟩, hm⟩ ↦
    by simp [← hm, Finset.eq_empty_of_forall_notMem fun α hα ↦ hv ⟨α, hα⟩])

/-- On the empty set, `tropHilbertBox` vanishes. -/
@[simp] theorem tropHilbertBox_empty {n : ℕ} (k : ℕ) :
    tropHilbertBox (∅ : Set (Fin n → ℝ)) k = 0 :=
  Nat.eq_zero_of_le_zero (csSup_le (indepSetNe ∅ _) fun _ ⟨S, _, ⟨_, _, hv, _, _⟩, hm⟩ ↦
    by simp [← hm, Finset.eq_empty_of_forall_notMem fun α hα ↦ hv ⟨α, hα⟩])

/-- Translation invariance of `tropHilbert`. -/
theorem tropHilbert_translate {n : ℕ} (V : Set (Fin n → ℝ)) (a : Fin n → ℝ) (k : ℕ) :
    tropHilbert ((fun x ↦ x + a) '' V) k = tropHilbert V k := by
  simp only [tropHilbert, tropMonomialsIndepOn_translate]

/-- Translation invariance of `tropHilbertBox`. -/
theorem tropHilbertBox_translate {n : ℕ} (V : Set (Fin n → ℝ)) (a : Fin n → ℝ) (k : ℕ) :
    tropHilbertBox ((fun x ↦ x + a) '' V) k = tropHilbertBox V k := by
  simp only [tropHilbertBox, tropMonomialsIndepOn_translate]

private lemma tropHilbertBox_coordReflect_le {n : ℕ} (V : Set (Fin n → ℝ)) (flip : Fin n → Bool)
    (k : ℕ) : tropHilbertBox (coordReflect flip '' V) k ≤ tropHilbertBox V k := by
  refine csSup_le (indepSetNe _ _) fun _ ⟨S, hS, hind, hm⟩ ↦ ?_
  have hS' : S.image (boxReflect k flip) ⊆ monomialBoxDecls n k := fun t ht ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    exact boxReflect_mem_monomialBoxDecls flip (hS ha)
  rw [← hm, ← Finset.card_image_of_injOn (boxReflect_injOn flip hS)]
  exact card_le_tropHilbertBox hS' ((tropMonomialsIndepOn_boxReflect V flip hS).mp hind)

/-- Coordinatewise sign-reflection invariance of `tropHilbertBox`. -/
@[simp] theorem tropHilbertBox_coordReflect {n : ℕ} (V : Set (Fin n → ℝ))
    (flip : Fin n → Bool) (k : ℕ) :
    tropHilbertBox (coordReflect flip '' V) k = tropHilbertBox V k := by
  refine le_antisymm (tropHilbertBox_coordReflect_le V flip k) ?_
  have hV : V = coordReflect flip '' (coordReflect flip '' V) := by
    ext x; constructor
    · exact fun hx ↦ ⟨coordReflect flip x, ⟨x, hx, rfl⟩, coordReflect_involutive flip x⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [coordReflect_involutive flip y]
  conv_lhs => rw [hV]
  exact tropHilbertBox_coordReflect_le (coordReflect flip '' V) flip k

/-- Negation invariance of `tropHilbertBox`. -/
@[simp] theorem tropHilbertBox_neg {n : ℕ} (V : Set (Fin n → ℝ)) (k : ℕ) :
    tropHilbertBox (-V) k = tropHilbertBox V k := by
  rw [← Set.image_neg_eq_neg, ← coordReflect_true_img V, tropHilbertBox_coordReflect]


end Papers.arxiv_2404_06440
