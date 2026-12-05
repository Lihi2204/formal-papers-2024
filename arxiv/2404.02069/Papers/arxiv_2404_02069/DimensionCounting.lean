module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Levin, "Multivariate
   Bernstein-type Polynomials of Finitely Generated D-Modules", arXiv:2404.02069,
   https://arxiv.org/abs/2404.02069. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_02069/README.md.
-/

public import Papers.arxiv_2404_02069.FreeModule
public import PaperLib.RingTheory.MvPolynomial.NumericalPolynomial

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Section 2 Dimension Bridges, Avoiding-Term Inclusion–Exclusion, and Multivariate Joseph Lemma

This module formalizes §2 (`main.tex:159–221`) and §4 (`main.tex:433–507`) of `arXiv:2404.02069`
up to exact inclusion–exclusion counting of reduced terms and the multivariate Joseph injectivity
inequality:

1. **Section 2 numerical and dimension polynomial bridges**: `canonical_numericalPoly_rep`,
   `avoidingCount_dimPoly_props`, and `avoidingCount_dimPoly_IE`.
2. **Combinatorial avoiding-term sets (`V_r`, `V'_r`, `U_r`) and exact IE polynomial**:
   `avoidingTermsV`, `avoidingTermsVPrime`, `avoidingTermsU`,
   `disjoint_avoidingTermsV_avoidingTermsVPrime`, `ncard_avoidingTermsU_eq_add`, `componentGen`,
   `lcmMon`, `shiftBound`, `dimPolyU`, `dimPolyV`, `dimPolyVPrime`, degree bounds
   (`degreeOf ≤ 2 * blockCard`, `totalDegree ≤ 2 * card σ`), and eventual polynomial evaluation
   (`exists_forall_ge_ncard_avoidingTermsU_eq_eval` and `V`, `V'`).
3. **Counterexample to the `V_{j; k_1, …, k_s}` formula (`main.tex:478–493`)**: an explicit
   `d = 2` generalized Gröbner basis in `FreeWeyl ℚ (Fin 3) 1` showing
   `V'_r ⊊ V_{1; {2}}(r) ∪ V_{2; {2}}(r)` (`levinVSet ℚ cePart _ {1} r`) for all
   `r ≥ ![1, 1]` (`3 < 4` at `![1, 1]`, `6 < 10` at `![1, 2]`, and total degree `4 ≠ 5`).
4. **Multivariate Joseph injectivity (`main.tex:495–507`)**: `DMonomial_mul_X`,
   `lie_pbwBasis_X`, `lie_pbwBasis_D`, `lie_generator_mem_weylMultiFilt_sub`, `josephMultiMap`,
   `josephMultiMap_injective`, `prod_choose_le_finrank_mul_finrank`, and
   `stdMultiFilt_zero_ne_bot`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2404_02069

open WeylAlgebra

section SectionTwoBridges

/-- **Theorem 2.4 (`main.tex:168–175`)**: canonical unique integer `upperChooseProd` expansion
of a multivariate numerical polynomial `f : MvPolynomial (Fin p) ℚ` with coordinate degrees
bounded by `n`. -/
theorem canonical_numericalPoly_rep {p : ℕ} {f : MvPolynomial (Fin p) ℚ}
    (hf : MvPolynomial.IsNumericalPoly f) {n : Fin p → ℕ} (hn : ∀ j, f.degreeOf j ≤ n j) :
    ∃! a : (Fin p → ℕ) → ℤ, (∀ i, i ∉ Finset.Iic n → a i = 0) ∧
      f = ∑ i ∈ Finset.Iic n,
        (a i : ℚ) • ∏ j : Fin p,
          Ring.choose (MvPolynomial.X j + (i j : MvPolynomial (Fin p) ℚ)) (i j) :=
  hf.existsUnique_upperChooseProd_sum_Iic hn

/-- **Theorem 2.5 (`main.tex:187–205`)**: properties `(i)`–`(iv)` of the multivariate dimension
polynomial `Order.dimensionPoly part A` for a subset `A : Set (σ → ℕ)` under `part : σ → Fin p`.
-/
theorem avoidingCount_dimPoly_props {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p)
    (A : Set (σ → ℕ)) :
    let ω := Order.dimensionPoly part A
    MvPolynomial.IsNumericalPoly ω ∧
      (∃ s : Fin p → ℕ, ∀ r : Fin p → ℕ, s ≤ r →
        (Order.avoidingCount part A r : ℚ) = MvPolynomial.eval (Nat.cast ∘ r) ω) ∧
      ((∀ j : Fin p, ω.degreeOf j ≤ Order.blockCard part j) ∧
        ω.totalDegree ≤ Fintype.card σ) ∧
      ((Nonempty σ → (ω.totalDegree = Fintype.card σ ↔ A = ∅)) ∧
        (A = ∅ → ω = ∏ j : Fin p, Ring.choose
          (MvPolynomial.X j + (Order.blockCard part j : MvPolynomial (Fin p) ℚ))
          (Order.blockCard part j))) ∧
      (ω = 0 ↔ (0 : σ → ℕ) ∈ A) := by
  have hspec := Order.dimensionPoly_spec part A
  exact ⟨MvPolynomial.isNumericalPoly_iff_mem_mvIntValuedInt.mpr hspec.1,
    hspec.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2⟩

/-- **Theorem 2.7 & Remark 2.8 (`main.tex:211–221`)**: explicit inclusion–exclusion formula
`Order.dimensionPolyIE` for a finite forbidden set `A`, together with reduction of any `B` to its
finite minimal obstruction basis `Order.minimalObstructions (Order.avoidingMultiIndices B)`. -/
theorem avoidingCount_dimPoly_IE {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p)
    (A : Finset (σ → ℕ)) (B : Set (σ → ℕ)) :
    (Order.dimensionPoly part (A : Set (σ → ℕ)) = Order.dimensionPolyIE part A ∧
      ∀ r : Fin p → ℕ, (∀ j, Order.blockSup part A j ≤ r j) →
        (Order.avoidingCount part (A : Set (σ → ℕ)) r : ℚ) =
          MvPolynomial.eval (Nat.cast ∘ r) (Order.dimensionPolyIE part A)) ∧
    (Order.dimensionPoly part B =
        Order.dimensionPolyIE part (Order.finite_minimalObstructions_avoiding B).toFinset ∧
      ∀ r : Fin p → ℕ, Order.avoidingCount part B r =
        Order.avoidingCount part (Order.minimalObstructions (Order.avoidingMultiIndices B)) r) :=
  ⟨⟨Order.dimensionPoly_eq_dimensionPolyIE_of_isForbiddenBasis part
      (Order.isForbiddenBasis_avoidingMultiIndices (A : Set (σ → ℕ))),
    fun _ hr ↦ Order.avoidingCount_eq_eval_dimensionPolyIE part A hr⟩,
    ⟨Order.dimensionPoly_def part B,
    fun r ↦ Order.avoidingCount_eq_avoidingCount_minimalObstructions part B r⟩⟩

end SectionTwoBridges

section AvoidingTerms

section
variable (K : Type*) {σ : Type*} {p : ℕ} [CommRing K] [Fintype σ] [LinearOrder σ] [NeZero p]

section
variable (part : σ → Fin p) (m : ℕ) (G : Finset (FreeWeyl K σ m)) (r : Fin p → ℕ)

/-- The set `V_r` of bounded terms `u ∈ blockTerms part m r` not divisible by any `u_g^{(0)}`
(`main.tex:433–434`). -/
def avoidingTermsV : Set (Term σ m) :=
  {u | u ∈ blockTerms part m r ∧ ∀ g ∈ G, ∀ hg : g ≠ 0, ¬ termDivides (leader K part 0 hg) u}
/-- Definitional formula for `avoidingTermsV`. -/
theorem avoidingTermsV_def : avoidingTermsV K part m G r = {u | u ∈ blockTerms part m r ∧
    ∀ g ∈ G, ∀ hg : g ≠ 0, ¬ termDivides (leader K part 0 hg) u} := by rfl

/-- The set `V'_r` of bounded terms `u ∈ blockTerms part m r \ V_r` such that every dividing
`g ∈ G` exceeds `r j` in some block `j ≠ 0` (`main.tex:434–435`). -/
def avoidingTermsVPrime : Set (Term σ m) :=
  {u | u ∈ blockTerms part m r \ avoidingTermsV K part m G r ∧ ∀ g ∈ G, ∀ hg : g ≠ 0,
    termDivides (leader K part 0 hg) u → ∃ j ≠ 0,
      r j < monBlockOrder part j (termQuo u (leader K part 0 hg)) +
        termBlockOrder part j (leader K part j hg)}
/-- Definitional formula for `avoidingTermsVPrime`. -/
theorem avoidingTermsVPrime_def : avoidingTermsVPrime K part m G r =
    {u | u ∈ blockTerms part m r \ avoidingTermsV K part m G r ∧ ∀ g ∈ G, ∀ hg : g ≠ 0,
      termDivides (leader K part 0 hg) u → ∃ j ≠ 0,
        r j < monBlockOrder part j (termQuo u (leader K part 0 hg)) +
          termBlockOrder part j (leader K part j hg)} := by rfl

/-- The combined non-reducible bounded term set `U_r = V_r ∪ V'_r` (`main.tex:435`). -/
def avoidingTermsU : Set (Term σ m) :=
  avoidingTermsV K part m G r ∪ avoidingTermsVPrime K part m G r
/-- Definitional formula for `avoidingTermsU`. -/
theorem avoidingTermsU_def : avoidingTermsU K part m G r =
    avoidingTermsV K part m G r ∪ avoidingTermsVPrime K part m G r := by rfl
end

/-- Membership characterization of `avoidingTermsV`. -/
@[simp, grind =] theorem mem_avoidingTermsV_iff {part : σ → Fin p} {m : ℕ}
    {G : Finset (FreeWeyl K σ m)} {r : Fin p → ℕ} {u : Term σ m} :
    u ∈ avoidingTermsV K part m G r ↔ u ∈ blockTerms part m r ∧
      ∀ g ∈ G, ∀ hg : g ≠ 0, ¬ termDivides (leader K part 0 hg) u := Iff.rfl

/-- Membership characterization of `avoidingTermsVPrime`. -/
@[simp, grind =] theorem mem_avoidingTermsVPrime_iff {part : σ → Fin p} {m : ℕ}
    {G : Finset (FreeWeyl K σ m)} {r : Fin p → ℕ} {u : Term σ m} :
    u ∈ avoidingTermsVPrime K part m G r ↔
      u ∈ blockTerms part m r \ avoidingTermsV K part m G r ∧
        ∀ g ∈ G, ∀ hg : g ≠ 0, termDivides (leader K part 0 hg) u →
          ∃ j ≠ 0, r j < monBlockOrder part j (termQuo u (leader K part 0 hg)) +
            termBlockOrder part j (leader K part j hg) := Iff.rfl

/-- Characterization of `u ∈ avoidingTermsU K part m G r`. -/
@[simp, grind =] theorem mem_avoidingTermsU_iff {part : σ → Fin p} {m : ℕ}
    {G : Finset (FreeWeyl K σ m)} {r : Fin p → ℕ} {u : Term σ m} :
    u ∈ avoidingTermsU K part m G r ↔ u ∈ blockTerms part m r ∧
      ∀ g ∈ G, ∀ hg : g ≠ 0, termDivides (leader K part 0 hg) u →
        ∃ j ≠ 0, r j < monBlockOrder part j (termQuo u (leader K part 0 hg)) +
          termBlockOrder part j (leader K part j hg) := by
  classical
  refine ⟨(·.elim (fun hv ↦ ⟨hv.1, fun _ hg h0 hd ↦ absurd hd (hv.2 _ hg h0)⟩)
    fun hv' ↦ ⟨hv'.1.1, hv'.2⟩), fun ⟨hb, hr⟩ ↦ by_cases
      (fun h : u ∈ avoidingTermsV K part m G r ↦ .inl h) fun h ↦ .inr ⟨⟨hb, h⟩, hr⟩⟩

section
variable (part : σ → Fin p) (m : ℕ) (G : Finset (FreeWeyl K σ m)) (r : Fin p → ℕ)
/-- `avoidingTermsV` and `avoidingTermsVPrime` are disjoint. -/
theorem disjoint_avoidingTermsV_avoidingTermsVPrime : Disjoint (avoidingTermsV K part m G r)
    (avoidingTermsVPrime K part m G r) := Set.disjoint_left.mpr fun _ hv hv' ↦
  ((mem_avoidingTermsVPrime_iff K).mp hv').1.2 hv
/-- Inclusion of `avoidingTermsV` into `blockTerms`. -/
theorem avoidingTermsV_subset_blockTerms : avoidingTermsV K part m G r ⊆ blockTerms part m r :=
  fun _ h ↦ ((mem_avoidingTermsV_iff K).mp h).1
/-- Inclusion of `avoidingTermsVPrime` into `blockTerms`. -/
theorem avoidingTermsVPrime_subset_blockTerms : avoidingTermsVPrime K part m G r ⊆
    blockTerms part m r := fun _ h ↦ ((mem_avoidingTermsVPrime_iff K).mp h).1.1
/-- Inclusion of `avoidingTermsU` into `blockTerms`. -/
theorem avoidingTermsU_subset_blockTerms : avoidingTermsU K part m G r ⊆ blockTerms part m r :=
  Set.union_subset (avoidingTermsV_subset_blockTerms K part m G r)
    (avoidingTermsVPrime_subset_blockTerms K part m G r)
/-- Finiteness of `avoidingTermsV`. -/
theorem finite_avoidingTermsV : (avoidingTermsV K part m G r).Finite :=
  (finite_blockTerms part m r).subset (avoidingTermsV_subset_blockTerms K part m G r)
/-- Finiteness of `avoidingTermsVPrime`. -/
theorem finite_avoidingTermsVPrime : (avoidingTermsVPrime K part m G r).Finite :=
  (finite_blockTerms part m r).subset (avoidingTermsVPrime_subset_blockTerms K part m G r)
/-- Finiteness of `avoidingTermsU`. -/
theorem finite_avoidingTermsU : (avoidingTermsU K part m G r).Finite :=
  (finite_blockTerms part m r).subset (avoidingTermsU_subset_blockTerms K part m G r)
/-- Cardinality decomposition `U_r.ncard = V_r.ncard + V'_r.ncard`. -/
theorem ncard_avoidingTermsU_eq_add : (avoidingTermsU K part m G r).ncard =
    (avoidingTermsV K part m G r).ncard + (avoidingTermsVPrime K part m G r).ncard :=
  Set.ncard_union_eq (disjoint_avoidingTermsV_avoidingTermsVPrime K part m G r)
    (finite_avoidingTermsV K part m G r) (finite_avoidingTermsVPrime K part m G r)
end

/-- Subset of nonzero elements `g ∈ G` whose `0`-th leader lies on generator component `e`. -/
noncomputable def componentGen (part : σ → Fin p) (m : ℕ) (G : Finset (FreeWeyl K σ m))
    (e : Fin m) : Finset (FreeWeyl K σ m) := by
  classical exact G.filter fun g ↦ ∃ hg : g ≠ 0, (leader K part 0 hg).2 = e
/-- Definitional formula for `componentGen`. -/
theorem componentGen_def (part : σ → Fin p) (m : ℕ) (G : Finset (FreeWeyl K σ m)) (e : Fin m) :
    componentGen K part m G e =
      (by classical exact G.filter fun g ↦ ∃ hg : g ≠ 0, (leader K part 0 hg).2 = e) := by
  rfl
/-- Membership characterization of `componentGen`. -/
@[simp, grind =] theorem mem_componentGen_iff {part : σ → Fin p} {m : ℕ}
    {G : Finset (FreeWeyl K σ m)} {e : Fin m} {g : FreeWeyl K σ m} :
    g ∈ componentGen K part m G e ↔ g ∈ G ∧ ∃ hg : g ≠ 0, (leader K part 0 hg).2 = e := by
  classical rw [componentGen_def, Finset.mem_filter]
end

section
variable (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ] [LinearOrder σ] [NeZero p]

/-- Iterated `monLcm` of the `0`-th leader monomials `(leader K part 0 hg).1` over `S`,
returning `0` when `S = ∅`. -/
noncomputable def lcmMon (part : σ → Fin p) (S : Finset (FreeWeyl K σ m)) : WeylMonomial σ := by
  classical exact (Finsupp.equivFunOnFinite.symm (S.sup fun g ↦
      if hg : g ≠ 0 then (leader K part 0 hg).1.1 else 0), Finsupp.equivFunOnFinite.symm
        (S.sup fun g ↦ if hg : g ≠ 0 then (leader K part 0 hg).1.2 else 0))
/-- Definitional formula for `lcmMon`. -/
theorem lcmMon_def (part : σ → Fin p) (S : Finset (FreeWeyl K σ m)) : lcmMon K part S = by
    classical exact (Finsupp.equivFunOnFinite.symm (S.sup fun g ↦
        if hg : g ≠ 0 then (leader K part 0 hg).1.1 else 0), Finsupp.equivFunOnFinite.symm
          (S.sup fun g ↦ if hg : g ≠ 0 then (leader K part 0 hg).1.2 else 0)) := by rfl
/-- `lcmMon K part ∅ = 0`. -/
@[simp] theorem lcmMon_empty (part : σ → Fin p) :
    lcmMon K part (∅ : Finset (FreeWeyl K σ m)) = 0 := by
  rw [lcmMon_def, Finset.sup_empty, Finset.sup_empty]; ext i <;> rfl

/-- Divisibility by `lcmMon K part S` characterizes simultaneous divisibility by all nonzero
`g ∈ S`. -/
theorem monDivides_lcmMon_iff (part : σ → Fin p) {S : Finset (FreeWeyl K σ m)}
    {θ : WeylMonomial σ} : monDivides (lcmMon K part S) θ ↔
      ∀ g ∈ S, ∀ hg : g ≠ 0, monDivides (leader K part 0 hg).1 θ := by
  classical rw [lcmMon_def, monDivides_iff]; dsimp only
  change (S.sup _ ≤ ⇑θ.1 ∧ S.sup _ ≤ ⇑θ.2) ↔ _; rw [Finset.sup_le_iff, Finset.sup_le_iff]
  refine ⟨fun ⟨h1, h2⟩ g hg hg0 ↦ (monDivides_iff).mpr
      ⟨fun i ↦ by simpa [hg0] using h1 g hg i, fun i ↦ by simpa [hg0] using h2 g hg i⟩,
    fun h ↦ ⟨fun g hg i ↦ ?_, fun g hg i ↦ ?_⟩⟩ <;> split_ifs with hg0
  exacts [((monDivides_iff).mp (h g hg hg0)).1 i, Nat.zero_le _,
    ((monDivides_iff).mp (h g hg hg0)).2 i, Nat.zero_le _]

/-- Shifted block-order bound `ord_j(lcmMon S) + sup_{g ∈ S} d_j(g)` for `S`. -/
noncomputable def shiftBound (part : σ → Fin p) (S : Finset (FreeWeyl K σ m)) (j : Fin p) :
    ℕ := by classical exact (monBlockOrder part j (lcmMon K part S) +
  S.sup fun g ↦ if hg : g ≠ 0 then dCoeff K part hg j else 0)
/-- Definitional formula for `shiftBound`. -/
theorem shiftBound_def (part : σ → Fin p) (S : Finset (FreeWeyl K σ m)) (j : Fin p) :
    shiftBound K part S j = by classical exact (monBlockOrder part j (lcmMon K part S) +
      S.sup fun g ↦ if hg : g ≠ 0 then dCoeff K part hg j else 0) := by rfl
/-- `shiftBound K part ∅ j = 0`. -/
@[simp] theorem shiftBound_empty (part : σ → Fin p) (j : Fin p) :
    shiftBound K part (∅ : Finset (FreeWeyl K σ m)) j = 0 := by simp [shiftBound_def]
/-- Monotonicity of `shiftBound` in `S`. -/
theorem shiftBound_mono (part : σ → Fin p) {S T : Finset (FreeWeyl K σ m)}
    (hST : S ⊆ T) (j : Fin p) : shiftBound K part S j ≤ shiftBound K part T j := by
  rw [shiftBound_def, shiftBound_def]
  exact Nat.add_le_add (monBlockOrder_le_of_monDivides part j ((monDivides_lcmMon_iff K part).mpr
    fun g hg hg0 ↦ (monDivides_lcmMon_iff K part).mp (monDivides_refl _) g (hST hg) hg0))
    (Finset.sup_mono hST)
end

private lemma ringChoose_add_C_eq_prod {R : Type*} [CommRing R] [Module ℚ R] [BinomialRing R]
    (x c : R) (k : ℕ) : Ring.choose (x + c) k =
      (k.factorial : ℚ)⁻¹ • ∏ t ∈ Finset.range k, (x + (c - (t : R))) := by
  symm; rw [inv_smul_eq_iff₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)),
    Nat.cast_smul_eq_nsmul, ← Ring.descPochhammer_eq_factorial_smul_choose]
  induction k with | zero => simp | succ k ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ← ih, Finset.prod_range_succ]
    simp [Polynomial.smeval_X, Polynomial.smeval_natCast, add_sub_assoc]
private lemma degree_ringChoose_X_add_C_le {p : ℕ} (j : Fin p) (c : ℚ) (k : ℕ) :
    (∀ i, (Ring.choose (MvPolynomial.X j + MvPolynomial.C c) k).degreeOf i ≤
      if i = j then k else 0) ∧
      (Ring.choose (MvPolynomial.X j + MvPolynomial.C c) k).totalDegree ≤ k := by
  have heq := ringChoose_add_C_eq_prod (MvPolynomial.X j) (MvPolynomial.C c) k
  simp_rw [← map_natCast MvPolynomial.C, ← map_sub MvPolynomial.C] at heq; rw [heq]
  refine ⟨fun i ↦ (by rw [MvPolynomial.smul_eq_C_mul]; exact
      (MvPolynomial.degreeOf_C_mul_le _ i _).trans ((MvPolynomial.degreeOf_prod_le i _ _).trans
        ((Finset.sum_le_sum fun _ _ ↦ (MvPolynomial.degreeOf_add_le i _ _).trans
          (by rw [MvPolynomial.degreeOf_X, MvPolynomial.degreeOf_C, max_zero])).trans_eq
            (by split_ifs <;> simp)))),
    (MvPolynomial.totalDegree_smul_le _ _).trans ((MvPolynomial.totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_sum fun _ _ ↦ (MvPolynomial.totalDegree_add _ _).trans (max_le
        (MvPolynomial.totalDegree_X j).le ((MvPolynomial.totalDegree_C _).trans_le
          zero_le_one))).trans_eq (by simp)))⟩
private lemma blockCard_sumElim {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p) (j : Fin p) :
    Order.blockCard (Sum.elim part part) j = 2 * Order.blockCard part j := by
  simp only [Order.blockCard_def, Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, two_mul]; rfl
private lemma mvPoly_natSubNat_eq_C {p : ℕ} (j : Fin p) (a b : ℕ) :
    MvPolynomial.X j + (a : MvPolynomial (Fin p) ℚ) - (b : MvPolynomial (Fin p) ℚ) =
      MvPolynomial.X j + MvPolynomial.C ((a : ℚ) - (b : ℚ)) := by
  rw [add_sub_assoc, ← MvPolynomial.C_eq_natCast, ← MvPolynomial.C_eq_natCast,
    ← MvPolynomial.C_sub]

section
variable (K : Type*) {σ : Type*} {p : ℕ} [CommRing K] [Fintype σ] [LinearOrder σ] [NeZero p]
  (part : σ → Fin p) (m : ℕ) (G : Finset (FreeWeyl K σ m))

/-- Direct inclusion–exclusion multivariate polynomial `dimPolyU` counting `avoidingTermsU`. -/
noncomputable def dimPolyU : MvPolynomial (Fin p) ℚ :=
  ∑ e : Fin m, ∑ S ∈ (componentGen K part m G e).powerset, (-1 : ℚ) ^ S.card • ∏ j : Fin p,
    Ring.choose (MvPolynomial.X j + ((2 * Order.blockCard part j : ℕ) : MvPolynomial (Fin p) ℚ) -
      (shiftBound K part S j : MvPolynomial (Fin p) ℚ)) (2 * Order.blockCard part j)
/-- Definitional formula for `dimPolyU`. -/
theorem dimPolyU_def : dimPolyU K part m G = ∑ e : Fin m,
    ∑ S ∈ (componentGen K part m G e).powerset, (-1 : ℚ) ^ S.card • ∏ j : Fin p,
      Ring.choose (MvPolynomial.X j + ((2 * Order.blockCard part j : ℕ) : MvPolynomial (Fin p) ℚ)
        - (shiftBound K part S j : MvPolynomial (Fin p) ℚ)) (2 * Order.blockCard part j) := by
  rfl

/-- Forbidden multi-index basis on `σ ⊕ σ → ℕ` for the `e`-th component of `V_r`. -/
noncomputable def obstructionsV (e : Fin m) : Finset (σ ⊕ σ → ℕ) := by
  classical exact (componentGen K part m G e).image fun g ↦
    if hg : g ≠ 0 then Sum.elim (leader K part 0 hg).1.1 (leader K part 0 hg).1.2 else 0
/-- Definitional formula for `obstructionsV`. -/
theorem obstructionsV_def (e : Fin m) : obstructionsV K part m G e =
    (by classical exact (componentGen K part m G e).image fun g ↦
      if hg : g ≠ 0 then Sum.elim (leader K part 0 hg).1.1 (leader K part 0 hg).1.2 else 0) := by
  rfl

/-- Exact inclusion–exclusion polynomial `dimPolyV` counting `avoidingTermsV`. -/
noncomputable def dimPolyV : MvPolynomial (Fin p) ℚ :=
  ∑ e : Fin m, Order.dimensionPolyIE (Sum.elim part part) (obstructionsV K part m G e)
/-- Definitional formula for `dimPolyV`. -/
theorem dimPolyV_def : dimPolyV K part m G = ∑ e : Fin m,
    Order.dimensionPolyIE (Sum.elim part part) (obstructionsV K part m G e) := by rfl

/-- Exact multivariate polynomial `dimPolyVPrime := dimPolyU - dimPolyV` counting
`avoidingTermsVPrime`. -/
noncomputable def dimPolyVPrime : MvPolynomial (Fin p) ℚ :=
  dimPolyU K part m G - dimPolyV K part m G
/-- Definitional formula for `dimPolyVPrime`. -/
theorem dimPolyVPrime_def : dimPolyVPrime K part m G =
    dimPolyU K part m G - dimPolyV K part m G := by rfl

/-- `dimPolyU` is a multivariate numerical polynomial. -/
theorem isNumericalPoly_dimPolyU : MvPolynomial.IsNumericalPoly (dimPolyU K part m G) := by
  refine Finset.sum_induction _ _ (fun _ _ ↦ .add) MvPolynomial.isNumericalPoly_zero fun _ _ ↦
    Finset.sum_induction _ _ (fun _ _ ↦ .add) MvPolynomial.isNumericalPoly_zero fun S _ ↦ ?_
  rw [show (-1 : ℚ) ^ S.card = ((((-1 : ℤ) ^ S.card : ℤ) : ℚ)) by push_cast; rfl,
    Int.cast_smul_eq_zsmul ℚ]
  refine .zsmul _ (Finset.prod_induction _ _ (fun _ _ ↦ .mul) MvPolynomial.isNumericalPoly_one
    fun j _ ↦ ?_)
  rw [mvPoly_natSubNat_eq_C, ← Int.cast_natCast (2 * Order.blockCard part j),
    ← Int.cast_natCast (shiftBound K part S j), ← Int.cast_sub]
  exact MvPolynomial.isNumericalPoly_ringChoose_X_add j _ _

/-- `dimPolyV` is a multivariate numerical polynomial. -/
theorem isNumericalPoly_dimPolyV : MvPolynomial.IsNumericalPoly (dimPolyV K part m G) :=
  Finset.sum_induction _ _ (fun _ _ ↦ .add) MvPolynomial.isNumericalPoly_zero fun _ _ ↦
    MvPolynomial.isNumericalPoly_iff_mem_mvIntValuedInt.mpr
      (Order.dimensionPolyIE_mem_mvIntValuedInt _ _)

/-- `dimPolyVPrime` is a multivariate numerical polynomial. -/
theorem isNumericalPoly_dimPolyVPrime : MvPolynomial.IsNumericalPoly (dimPolyVPrime K part m G) :=
  (isNumericalPoly_dimPolyU K part m G).sub (isNumericalPoly_dimPolyV K part m G)

/-- Coordinate degree bound `(dimPolyU K part m G).degreeOf j ≤ 2 * Order.blockCard part j`. -/
theorem degreeOf_dimPolyU_le (j : Fin p) :
    (dimPolyU K part m G).degreeOf j ≤ 2 * Order.blockCard part j :=
  (MvPolynomial.degreeOf_sum_le j _ _).trans (Finset.sup_le fun _ _ ↦
    (MvPolynomial.degreeOf_sum_le j _ _).trans (Finset.sup_le fun _ _ ↦ by
      rw [MvPolynomial.smul_eq_C_mul]; exact (MvPolynomial.degreeOf_C_mul_le _ j _).trans
        ((MvPolynomial.degreeOf_prod_le j _ _).trans (by
          simp_rw [mvPoly_natSubNat_eq_C]; exact (Finset.sum_le_sum fun j' _ ↦
            (degree_ringChoose_X_add_C_le j' _ _).1 j).trans (by simp)))))

/-- Coordinate degree bound `(dimPolyV K part m G).degreeOf j ≤ 2 * Order.blockCard part j`. -/
theorem degreeOf_dimPolyV_le (j : Fin p) :
    (dimPolyV K part m G).degreeOf j ≤ 2 * Order.blockCard part j :=
  (MvPolynomial.degreeOf_sum_le j _ _).trans (Finset.sup_le fun _ _ ↦
    blockCard_sumElim part j ▸ Order.degreeOf_dimensionPolyIE_le _ _ j)

/-- Coordinate degree bound `(dimPolyVPrime K part m G).degreeOf j ≤ 2 * Order.blockCard part j`.
-/
theorem degreeOf_dimPolyVPrime_le (j : Fin p) :
    (dimPolyVPrime K part m G).degreeOf j ≤ 2 * Order.blockCard part j :=
  (MvPolynomial.degreeOf_sub_le j _ _).trans
    (max_le (degreeOf_dimPolyU_le K part m G j) (degreeOf_dimPolyV_le K part m G j))

/-- Total degree bound `(dimPolyU K part m G).totalDegree ≤ 2 * Fintype.card σ`. -/
theorem totalDegree_dimPolyU_le : (dimPolyU K part m G).totalDegree ≤ 2 * Fintype.card σ :=
  MvPolynomial.totalDegree_finsetSum_le fun _ _ ↦ MvPolynomial.totalDegree_finsetSum_le fun _ _ ↦
    (MvPolynomial.totalDegree_smul_le _ _).trans ((MvPolynomial.totalDegree_finsetProd _ _).trans
      (by simp_rw [mvPoly_natSubNat_eq_C]
          exact (Finset.sum_le_sum fun j _ ↦ (degree_ringChoose_X_add_C_le j _ _).2).trans_eq
            (by rw [← Finset.mul_sum, Order.sum_blockCard])))

/-- Total degree bound `(dimPolyV K part m G).totalDegree ≤ 2 * Fintype.card σ`. -/
theorem totalDegree_dimPolyV_le : (dimPolyV K part m G).totalDegree ≤ 2 * Fintype.card σ :=
  MvPolynomial.totalDegree_finsetSum_le fun _ _ ↦
    (Order.totalDegree_dimensionPolyIE_le _ _).trans_eq (by rw [Fintype.card_sum, two_mul])

/-- Total degree bound `(dimPolyVPrime K part m G).totalDegree ≤ 2 * Fintype.card σ`. -/
theorem totalDegree_dimPolyVPrime_le :
    (dimPolyVPrime K part m G).totalDegree ≤ 2 * Fintype.card σ :=
  (MvPolynomial.totalDegree_sub _ _).trans
    (max_le (totalDegree_dimPolyU_le K part m G) (totalDegree_dimPolyV_le K part m G))
end

private noncomputable def monEquivFun {σ : Type*} [Fintype σ] : WeylMonomial σ ≃ (σ ⊕ σ → ℕ) :=
  ⟨fun θ ↦ Sum.elim θ.1 θ.2, fun f ↦ (Finsupp.equivFunOnFinite.symm (f ∘ Sum.inl),
    Finsupp.equivFunOnFinite.symm (f ∘ Sum.inr)), fun _ ↦ by ext i <;> rfl,
    fun _ ↦ by ext (i | i) <;> rfl⟩
private lemma ncard_set_eq_sum_fiber {σ : Type*} {m : ℕ} (S : Set (Term σ m)) (hS : S.Finite) :
    S.ncard = ∑ e : Fin m, ({u ∈ S | u.2 = e}).ncard := by
  conv_lhs => rw [show S = ⋃ e : Fin m, {u ∈ S | u.2 = e} by ext u; simp]
  rw [Set.ncard_iUnion_of_finite (fun e ↦ hS.subset (Set.sep_subset S _))
    (fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)),
    finsum_eq_sum_of_fintype]
private lemma ncard_avoidingTermsV_eq_sum (K : Type*) {σ : Type*} {p : ℕ} [CommRing K]
    [Fintype σ] [LinearOrder σ] [NeZero p] (part : σ → Fin p) (m : ℕ)
    (G : Finset (FreeWeyl K σ m)) (r : Fin p → ℕ) : (avoidingTermsV K part m G r).ncard =
      ∑ e : Fin m, Order.avoidingCount (Sum.elim part part)
        (obstructionsV K part m G e : Set (σ ⊕ σ → ℕ)) r := by
  classical
  have hblk (u : Term σ m) : u ∈ blockTerms part m r ↔
      monEquivFun u.1 ∈ Order.boundedMultiIndices (Sum.elim part part) r := by
    simp only [Order.mem_boundedMultiIndices_iff, mem_blockTerms_iff, termBlockOrder_apply,
      monBlockOrder_def, monBlockOrderX_def, monBlockOrderD_def, Finset.sum_filter,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]; rfl
  have hle_iff {θ₁ θ₂ : WeylMonomial σ} : monDivides θ₁ θ₂ ↔ monEquivFun θ₁ ≤ monEquivFun θ₂ :=
    (monDivides_iff).trans ⟨fun ⟨h1, h2⟩ ↦ fun | .inl i => h1 i | .inr i => h2 i,
      fun h ↦ ⟨fun i ↦ h (.inl i), fun i ↦ h (.inr i)⟩⟩
  rw [ncard_set_eq_sum_fiber _ (finite_avoidingTermsV K part m G r)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_; rw [Order.avoidingCount_def]
  refine Set.ncard_congr (fun u _ ↦ monEquivFun u.1) (fun u ⟨hm, rfl⟩ ↦ ?_)
    (fun _ _ hu₁ hu₂ h ↦ Prod.ext (monEquivFun.injective h) (hu₁.2.trans hu₂.2.symm))
    fun f hf ↦ ⟨(monEquivFun.symm f, e), ⟨(mem_avoidingTermsV_iff K).mpr
      ⟨(hblk _).mpr (by simpa [monEquivFun] using hf.2), fun g hgG hg0 hd ↦ ?_⟩, rfl⟩,
      monEquivFun.apply_symm_apply f⟩
  · obtain ⟨hb, hno⟩ := (mem_avoidingTermsV_iff K).mp hm
    refine ⟨Order.mem_avoidingMultiIndices_iff.mpr fun _ ha hle ↦ ?_, (hblk _).mp hb⟩
    rw [Finset.mem_coe, obstructionsV_def, Finset.mem_image] at ha; rcases ha with ⟨g, hg, rfl⟩
    obtain ⟨hgG, hg0, hge⟩ := (mem_componentGen_iff K).mp hg
    exact hno g hgG hg0 (termDivides_iff.mpr ⟨hge, hle_iff.mpr
      (by simpa [monEquivFun, hg0] using hle)⟩)
  · obtain ⟨hge, hdm⟩ := termDivides_iff.mp hd
    exact Order.mem_avoidingMultiIndices_iff.mp hf.1 (monEquivFun (leader K part 0 hg0).1)
      (Finset.mem_coe.mpr (by rw [obstructionsV_def, Finset.mem_image]; exact ⟨g,
        (mem_componentGen_iff K).mpr ⟨hgG, hg0, hge⟩, by rw [dite_eq_left hg0]; rfl⟩))
      (by simpa [monEquivFun] using hle_iff.mp hdm)

/-- Exact polynomial evaluation theorem for `dimPolyV`. -/
theorem exists_forall_ge_ncard_avoidingTermsV_eq_eval (K : Type*) {σ : Type*} {p : ℕ}
    [CommRing K] [Fintype σ] [LinearOrder σ] [NeZero p] (part : σ → Fin p) (m : ℕ)
    (G : Finset (FreeWeyl K σ m)) : ∃ r₀ : Fin p → ℕ, ∀ r ≥ r₀,
      ((avoidingTermsV K part m G r).ncard : ℚ) =
        MvPolynomial.eval (Nat.cast ∘ r) (dimPolyV K part m G) :=
  ⟨fun j ↦ Finset.univ.sup fun e ↦
      Order.blockSup (Sum.elim part part) (obstructionsV K part m G e) j,
    fun r hr ↦ by rw [ncard_avoidingTermsV_eq_sum, dimPolyV_def, Nat.cast_sum,
      MvPolynomial.eval_sum]; exact Finset.sum_congr rfl fun e _ ↦
        Order.avoidingCount_eq_eval_dimensionPolyIE _ _ fun j ↦
          (Finset.le_sup (Finset.mem_univ e)).trans (hr j)⟩

private noncomputable def reducibleFinset (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K]
    [Fintype σ] [LinearOrder σ] [NeZero p] (part : σ → Fin p) (r : Fin p → ℕ)
    [Fintype {θ // θ ∈ blockMonomials part r}] (g : FreeWeyl K σ m) :
    Finset {θ // θ ∈ blockMonomials part r} := by
  classical exact Finset.univ.filter fun θ ↦ ∃ hg : g ≠ 0, monDivides (leader K part 0 hg).1 θ.1 ∧
    ∀ j, monBlockOrder part j θ.1 + dCoeff K part hg j ≤ r j
private lemma card_reducible_inter_eq_choose (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K]
    [Fintype σ] [LinearOrder σ] [NeZero p] (part : σ → Fin p) {G : Finset (FreeWeyl K σ m)}
    {e : Fin m} {S : Finset (FreeWeyl K σ m)} (hS : S ⊆ componentGen K part m G e)
    {r : Fin p → ℕ} [Fintype {θ // θ ∈ blockMonomials part r}]
    (hr : ∀ j, shiftBound K part (componentGen K part m G e) j ≤ r j) :
    (S.inf (reducibleFinset K part r)).card = ∏ j : Fin p,
      ((r j - shiftBound K part S j) + 2 * Order.blockCard part j).choose
        (2 * Order.blockCard part j) := by
  classical
  let r' : Fin p → ℕ := fun j ↦ r j - shiftBound K part S j
  have hr' j : r' j + shiftBound K part S j = r j :=
    Nat.sub_add_cancel ((shiftBound_mono K part hS j).trans (hr j))
  have hmem (θ : {θ // θ ∈ blockMonomials part r}) :
      θ ∈ S.inf (reducibleFinset K part r) ↔ monDivides (lcmMon K part S) θ.1 ∧ ∀ j,
        monBlockOrder part j (monQuo θ.1 (lcmMon K part S)) + shiftBound K part S j ≤ r j := by
    simp only [Finset.mem_inf, reducibleFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsup (hd : monDivides (lcmMon K part S) θ.1) (j : Fin p) :
        monBlockOrder part j (monQuo θ.1 (lcmMon K part S)) + shiftBound K part S j ≤ r j ↔
          ∀ g ∈ S, monBlockOrder part j θ.1 +
            (if hg : g ≠ 0 then dCoeff K part hg j else 0) ≤ r j := by
      have hθj := mem_blockMonomials_iff.mp θ.2 j
      rw [shiftBound_def, ← add_assoc, monBlockOrder_monQuo part j hd, ← le_tsub_iff_left hθj,
        Finset.sup_le_iff]; exact forall₂_congr fun _ _ ↦ le_tsub_iff_left hθj
    refine ⟨fun h ↦ let hd := (monDivides_lcmMon_iff K part).mpr fun g hg _ ↦
        (h g hg).choose_spec.1; ⟨hd, fun j ↦ (hsup hd j).mpr fun g hg ↦
          let ⟨hg0, _, hbd⟩ := h g hg; by simpa [hg0] using hbd j⟩,
      fun ⟨hd, hb⟩ g hg ↦ let ⟨_, hg0, _⟩ := (mem_componentGen_iff K).mp (hS hg)
        ⟨hg0, (monDivides_lcmMon_iff K part).mp hd g hg hg0,
          fun j ↦ by simpa [hg0] using (hsup hd j).mp (hb j) g hg⟩⟩
  rw [← ncard_blockMonomials part r', ← Nat.card_coe_set_eq,
    ← Fintype.card_coe (S.inf (reducibleFinset K part r)), ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ⟨fun θ ↦ ⟨monQuo θ.1.1 (lcmMon K part S), mem_blockMonomials_iff.mpr
      fun j ↦ by have := ((hmem θ.1).mp θ.2).2 j; have := hr' j; omega⟩,
    fun τ ↦ ⟨⟨monMul τ.1 (lcmMon K part S), mem_blockMonomials_iff.mpr fun j ↦ by
        have := mem_blockMonomials_iff.mp τ.2 j; have := hr' j
        rw [monBlockOrder_monMul, shiftBound_def] at *; omega⟩,
      (hmem _).mpr ⟨monDivides_monMul_right _ _, fun j ↦ by
        rw [monQuo_monMul_right]; have := mem_blockMonomials_iff.mp τ.2 j; have := hr' j; omega⟩⟩,
    fun θ ↦ Subtype.ext (Subtype.ext (monMul_monQuo ((hmem θ.1).mp θ.2).1)),
    fun τ ↦ Subtype.ext (monQuo_monMul_right τ.1 (lcmMon K part S))⟩
private lemma ncard_avoidingTermsU_eq_sum (K : Type*) {σ : Type*} {p : ℕ} [CommRing K]
    [Fintype σ] [LinearOrder σ] [NeZero p] (part : σ → Fin p) (m : ℕ)
    (G : Finset (FreeWeyl K σ m)) {r : Fin p → ℕ}
    (hr : ∀ e : Fin m, ∀ j, shiftBound K part (componentGen K part m G e) j ≤ r j) :
    ((avoidingTermsU K part m G r).ncard : ℚ) =
      ∑ e : Fin m, ∑ S ∈ (componentGen K part m G e).powerset, (-1 : ℚ) ^ S.card *
        ((∏ j : Fin p, ((r j - shiftBound K part S j) + 2 * Order.blockCard part j).choose
          (2 * Order.blockCard part j) : ℕ) : ℚ) := by
  classical
  rw [ncard_set_eq_sum_fiber _ (finite_avoidingTermsU K part m G r), Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  let _ : Fintype {θ // θ ∈ blockMonomials part r} := (finite_blockMonomials part r).fintype
  let R := (componentGen K part m G e).inf fun g ↦ (reducibleFinset K part r g)ᶜ
  have hsum {g : FreeWeyl K σ m} (hg : g ≠ 0) (j : Fin p) {θ : WeylMonomial σ}
      (hd : monDivides (leader K part 0 hg).1 θ) :
      monBlockOrder part j (termQuo (θ, e) (leader K part 0 hg)) +
        termBlockOrder part j (leader K part j hg) =
        monBlockOrder part j θ + dCoeff K part hg j := by
    have := monBlockOrder_monQuo part j hd; have := dCoeff_add_leader_zero part hg j
    simp only [termQuo_apply, termBlockOrder_apply] at *; omega
  have hiff (θ : {θ // θ ∈ blockMonomials part r}) :
      (θ.1, e) ∈ avoidingTermsU K part m G r ↔ θ ∈ R := by
    have hblk : (θ.1, e) ∈ blockTerms part m r := mem_blockTerms_iff.mpr fun j ↦ by
      simpa [termBlockOrder_apply] using mem_blockMonomials_iff.mp θ.2 j
    simp only [mem_avoidingTermsU_iff, hblk, true_and, Finset.mem_inf, Finset.mem_compl,
      reducibleFinset, Finset.mem_filter, Finset.mem_univ, not_exists, not_and, not_forall,
      not_le, mem_componentGen_iff, R]
    refine ⟨fun h g ⟨hgG, _, hge⟩ hg0 hd ↦ ?_, fun h g hgG hg0 hd ↦ ?_⟩
    · by_contra! hle; obtain ⟨j, _, hjgt⟩ := h g hgG hg0 (termDivides_iff.mpr ⟨hge, hd⟩)
      exact hjgt.not_ge ((hsum hg0 j hd).symm ▸ hle j)
    · obtain ⟨hge, hd⟩ := termDivides_iff.mp hd; obtain ⟨j, hjgt⟩ := h g ⟨hgG, hg0, hge⟩ hg0 hd
      exact ⟨j, fun h0 ↦ (by
          have := mem_blockMonomials_iff.mp θ.2 0; rw [h0, dCoeff_zero, add_zero] at hjgt; omega),
        by rw [hsum hg0 j hd]; exact hjgt⟩
  have himg : {u ∈ avoidingTermsU K part m G r | u.2 = e} =
      (fun θ : {θ // θ ∈ blockMonomials part r} ↦ (θ.1, e)) '' (R : Set _) := by
    ext ⟨θ, e'⟩; refine ⟨fun ⟨hu, he⟩ ↦ ⟨⟨θ, mem_blockMonomials_iff.mpr fun j ↦ by
        simpa [termBlockOrder_apply] using mem_blockTerms_iff.mp ((mem_avoidingTermsU_iff K).mp
          hu).1 j⟩, Finset.mem_coe.mpr ((hiff _).mp (by subst he; exact hu)), by subst he; rfl⟩,
      fun ⟨_, hθ', h⟩ ↦ by cases h; exact ⟨(hiff _).mpr hθ', rfl⟩⟩
  rw [himg, Set.ncard_image_of_injective _ fun _ _ h ↦ Subtype.ext (congrArg Prod.fst h),
    Set.ncard_coe_finset, ← Int.cast_natCast, Finset.inclusion_exclusion_card_inf_compl]
  push_cast; refine Finset.sum_congr rfl fun S hS ↦ congrArg _ ?_
  exact_mod_cast card_reducible_inter_eq_choose K part (Finset.mem_powerset.mp hS) (hr e)

/-- Exact polynomial evaluation theorem for `dimPolyU`. -/
theorem exists_forall_ge_ncard_avoidingTermsU_eq_eval (K : Type*) {σ : Type*} {p : ℕ}
    [CommRing K] [Fintype σ] [LinearOrder σ] [NeZero p] (part : σ → Fin p) (m : ℕ)
    (G : Finset (FreeWeyl K σ m)) : ∃ r₀ : Fin p → ℕ, ∀ r ≥ r₀,
      ((avoidingTermsU K part m G r).ncard : ℚ) =
        MvPolynomial.eval (Nat.cast ∘ r) (dimPolyU K part m G) := by
  refine ⟨fun j ↦ Finset.univ.sup fun e ↦ shiftBound K part (componentGen K part m G e) j,
    fun r hr ↦ ?_⟩
  have hre e j := (Finset.le_sup (Finset.mem_univ e)).trans (hr j)
  rw [ncard_avoidingTermsU_eq_sum K part m G hre, dimPolyU_def]
  simp only [MvPolynomial.eval_sum, MvPolynomial.smul_eval, MvPolynomial.eval_prod, Nat.cast_prod]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun S hS ↦ congrArg _
    (Finset.prod_congr rfl fun j _ ↦ ?_)
  have hle := (shiftBound_mono K part (Finset.mem_powerset.mp hS) j).trans (hre e j)
  rw [Ring.map_choose, map_sub, map_add, MvPolynomial.eval_X, map_natCast, map_natCast,
    Function.comp_apply, show (r j : ℚ) + ((2 * Order.blockCard part j : ℕ) : ℚ) -
      (shiftBound K part S j : ℚ) = ((r j - shiftBound K part S j +
        2 * Order.blockCard part j : ℕ) : ℚ) by rw [Nat.cast_add, Nat.cast_sub hle]; ring,
    Ring.choose_natCast]

/-- Exact polynomial evaluation theorem for `dimPolyVPrime`. -/
theorem exists_forall_ge_ncard_avoidingTermsVPrime_eq_eval (K : Type*) {σ : Type*} {p : ℕ}
    [CommRing K] [Fintype σ] [LinearOrder σ] [NeZero p] (part : σ → Fin p) (m : ℕ)
    (G : Finset (FreeWeyl K σ m)) : ∃ r₀ : Fin p → ℕ, ∀ r ≥ r₀,
      ((avoidingTermsVPrime K part m G r).ncard : ℚ) =
        MvPolynomial.eval (Nat.cast ∘ r) (dimPolyVPrime K part m G) := by
  obtain ⟨rU, hU⟩ := exists_forall_ge_ncard_avoidingTermsU_eq_eval K part m G
  obtain ⟨rV, hV⟩ := exists_forall_ge_ncard_avoidingTermsV_eq_eval K part m G
  refine ⟨rU ⊔ rV, fun r hr ↦ ?_⟩
  have hq := congrArg ((↑) : ℕ → ℚ) (ncard_avoidingTermsU_eq_add K part m G r)
  rw [Nat.cast_add, hU r (le_sup_left.trans hr), hV r (le_sup_right.trans hr)] at hq
  rw [dimPolyVPrime_def, map_sub]; linarith

end AvoidingTerms

section MultivariateJoseph

/-- Right multiplication of `DMonomial K β` by `X K i` (`main.tex:498–501`). -/
theorem DMonomial_mul_X {K σ : Type*} [CommRing K] (β : σ →₀ ℕ) (i : σ) :
    DMonomial K β * X K i =
      X K i * DMonomial K β + (β i : K) • DMonomial K (β - Finsupp.single i 1) := by
  classical induction β using Finsupp.induction with
  | zero => simp
  | single_add j d β' hj _ ih =>
    have hnz := Finsupp.notMem_support_iff.mp hj; rcases eq_or_ne j i with rfl | hji
    · simp only [hnz, Nat.cast_zero, zero_smul, add_zero] at ih
      rw [DMonomial_add, DMonomial_single, mul_assoc, ih, ← mul_assoc, D_pow_mul_X_self, add_mul,
        mul_assoc, ← DMonomial_single, ← DMonomial_add, Finsupp.add_apply, Finsupp.single_eq_same,
        hnz, add_zero, smul_mul_assoc, Nat.cast_smul_eq_nsmul K d, ← DMonomial_single,
        ← DMonomial_add, show Finsupp.single j d + β' - Finsupp.single j 1 =
          Finsupp.single j (d - 1) + β' by ext x; by_cases hx : x = j <;> simp [hx, hnz]]
    · rw [DMonomial_add, DMonomial_single, mul_assoc, ih, mul_add, ← mul_assoc,
        ((commute_D_X_of_ne (k := K) hji).pow_left d).eq, mul_assoc, mul_smul_comm]
      simp only [← DMonomial_single, ← DMonomial_add, Finsupp.add_apply,
        Finsupp.single_eq_of_ne hji.symm, zero_add, show Finsupp.single j d + β' -
          Finsupp.single i 1 = Finsupp.single j d + (β' - Finsupp.single i 1) by
            ext x; simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> simp_all]

/-- Lie bracket of a PBW basis element with `X K i` (`main.tex:501`). -/
theorem lie_pbwBasis_X {K σ : Type*} [CommRing K] (θ : WeylMonomial σ) (i : σ) :
    ⁅universalPbwBasis K σ θ, X K i⁆ =
      (θ.2 i : K) • universalPbwBasis K σ (θ.1, θ.2 - Finsupp.single i 1) := by
  rw [Ring.lie_def, universalPbwBasis_apply, universalPbwBasis_apply, mul_assoc, DMonomial_mul_X,
    mul_add, ← mul_assoc, ← mul_assoc (X K i), show X K i * XMonomial K θ.1 =
      XMonomial K θ.1 * X K i by rw [← XMonomial_single_one K i, ← XMonomial_add, add_comm,
        XMonomial_add, XMonomial_single_one], mul_smul_comm, add_sub_cancel_left]

/-- Lie bracket of a PBW basis element with `D K i` (`main.tex:498–500`). -/
theorem lie_pbwBasis_D {K σ : Type*} [CommRing K] (θ : WeylMonomial σ) (i : σ) :
    ⁅universalPbwBasis K σ θ, D K i⁆ =
      -((θ.1 i : K) • universalPbwBasis K σ (θ.1 - Finsupp.single i 1, θ.2)) := by
  have hdx : D K i * XMonomial K θ.1 =
      XMonomial K θ.1 * D K i + (θ.1 i : K) • XMonomial K (θ.1 - Finsupp.single i 1) := by
    have hxm : XMonomial K θ.1 = ofMvPolynomialX K σ (MvPolynomial.monomial θ.1 1) := by simp
    rw [hxm, D_mul_ofMvPolynomialX, MvPolynomial.pderiv_monomial,
      one_mul, ofMvPolynomialX_monomial, ofMvPolynomialX_monomial, one_smul]
  rw [Ring.lie_def, universalPbwBasis_apply, universalPbwBasis_apply, mul_assoc,
    show DMonomial K θ.2 * D K i = D K i * DMonomial K θ.2 by rw [← DMonomial_single_one K i,
      ← DMonomial_add, add_comm, DMonomial_add, DMonomial_single_one], ← mul_assoc, ← mul_assoc,
    hdx, add_mul, smul_mul_assoc, sub_add_cancel_left]

private lemma monBlockOrder_swap {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p)
    (k : Fin p) (a b : σ →₀ ℕ) : monBlockOrder part k (a, b) = monBlockOrder part k (b, a) := by
  simp only [monBlockOrder_def, monBlockOrderX_def, monBlockOrderD_def, add_comm]
private lemma monBlockOrder_single_X_gen {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p)
    (i : σ) (k : Fin p) :
    monBlockOrder part k (Finsupp.single i (1 : ℕ), 0) = if k = part i then 1 else 0 := by
  classical
  rw [monBlockOrder_def, monBlockOrderX_def, monBlockOrderD_def]
  simp [Finsupp.single_apply, eq_comm]
private lemma blockOrder_sub_single_le {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p)
    {a b : σ →₀ ℕ} {i : σ} {r : Fin p → ℕ} (hab : ∀ k, monBlockOrder part k (a, b) ≤ r k)
    (hi : 0 < a i) (k : Fin p) : monBlockOrder part k (a - Finsupp.single i (1 : ℕ), b) ≤
      if k = part i then r k - 1 else r k := by
  have htot := hab k
  rw [← show monMul (a - Finsupp.single i 1, b) (Finsupp.single i 1, 0) = (a, b) by
      rw [monMul_def]; exact Prod.ext (Finsupp.sub_add_single_one_cancel hi.ne') (add_zero _),
    monBlockOrder_monMul, monBlockOrder_single_X_gen] at htot
  split_ifs at htot ⊢ <;> omega

/-- Commutator drop along Weyl generators `X K i` and `D K i` in `weylMultiFilt`
(`main.tex:499–501`). -/
theorem lie_generator_mem_weylMultiFilt_sub {K σ : Type*} {p : ℕ} [CommRing K] [Fintype σ]
    (part : σ → Fin p) {r : Fin p → ℕ} {P : WeylAlgebra K σ}
    (hP : P ∈ weylMultiFilt K part (Nat.cast ∘ r)) {g : WeylAlgebra K σ} {i : σ}
    (hg : g = X K i ∨ g = D K i) : (r (part i) = 0 → ⁅P, g⁆ = 0) ∧
      (0 < r (part i) → ⁅P, g⁆ ∈ weylMultiFilt K part
        (Nat.cast ∘ fun k ↦ if k = part i then r k - 1 else r k)) := by
  change P ∈ weylMultiFilt K part (fun j ↦ (r j : ℤ)) at hP
  rw [weylMultiFilt_of_nonneg K part (fun j ↦ Int.natCast_nonneg (r j))] at hP
  simp only [Int.toNat_natCast] at hP
  induction hP using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨θ, hθ, rfl⟩; have hθ' := mem_blockMonomials_iff.mp hθ
    have hbi := hθ' (part i); rw [monBlockOrder_def] at hbi
    have hle_c (f : σ →₀ ℕ) : f i ≤ ∑ s ∈ Finset.univ.filter (part · = part i), f s :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (by simp)
    refine ⟨fun h0 ↦ ?_, fun _ ↦ ?_⟩
    · have hx0 : θ.1 i = 0 := by have := hle_c θ.1; rw [← monBlockOrderX_def] at this; omega
      have hd0 : θ.2 i = 0 := by have := hle_c θ.2; rw [← monBlockOrderD_def] at this; omega
      rcases hg with rfl | rfl <;> [rw [lie_pbwBasis_X, hd0]; rw [lie_pbwBasis_D, hx0]] <;> simp
    · rcases hg with rfl | rfl
      · rw [lie_pbwBasis_X]; by_cases hd : θ.2 i = 0; · simp [hd]
        exact Submodule.smul_mem _ _ (universalPbwBasis_mem_weylMultiFilt part _ fun k ↦
          Int.ofNat_le.mpr (monBlockOrder_swap part k _ _ ▸ blockOrder_sub_single_le part
            (fun k' ↦ monBlockOrder_swap part k' θ.2 θ.1 ▸ hθ' k') (Nat.pos_of_ne_zero hd) k))
      · rw [lie_pbwBasis_D]; by_cases hx : θ.1 i = 0; · simp [hx]
        exact neg_mem (Submodule.smul_mem _ _ (universalPbwBasis_mem_weylMultiFilt part _ fun k ↦
          Int.ofNat_le.mpr (blockOrder_sub_single_le part hθ' (Nat.pos_of_ne_zero hx) k)))
  | zero => exact ⟨fun _ ↦ by simp [Ring.lie_def], fun _ ↦ by simp [Ring.lie_def]⟩
  | add x y _ _ hx hy =>
    have ha : ⁅x + y, g⁆ = ⁅x, g⁆ + ⁅y, g⁆ := by simp only [Ring.lie_def, add_mul, mul_add]; abel
    exact ⟨fun h ↦ by rw [ha, hx.1 h, hy.1 h, add_zero], fun h ↦ ha ▸ add_mem (hx.2 h) (hy.2 h)⟩
  | smul c x _ hx =>
    have hs : ⁅c • x, g⁆ = c • ⁅x, g⁆ := by simp [Ring.lie_def, smul_sub]
    exact ⟨fun h ↦ by rw [hs, hx.1 h, smul_zero], fun h ↦ hs ▸ Submodule.smul_mem _ c (hx.2 h)⟩

/-- The multivariate Joseph action map `Φ : W_r →ₗ[K] (F_r →ₗ[K] F_{2r})` (`main.tex:496`). -/
noncomputable def josephMultiMap (K : Type*) {σ : Type*} {p : ℕ} [CommRing K] [Fintype σ]
    (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    {F : (Fin p → ℤ) → Submodule K M} (hF : IsMultiFiltration part F) (r : Fin p → ℕ) :
    weylMultiFilt K part (Nat.cast ∘ r) →ₗ[K]
      (F (Nat.cast ∘ r) →ₗ[K] F (Nat.cast ∘ (2 • r))) where
  toFun P :=
    { toFun := fun m ↦ ⟨P.1 • m.1, (show (Nat.cast ∘ (2 • r) : Fin p → ℤ) =
        Nat.cast ∘ r + Nat.cast ∘ r by ext j; simp [two_smul]) ▸ hF.smul_mem _ _ P.1 P.2 m.1 m.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (smul_add P.1 _ _)
      map_smul' := fun c m ↦ Subtype.ext (by
        change P.1 • (c • m.1) = c • (P.1 • m.1)
        rw [← algebraMap_smul (WeylAlgebra K σ) c m.1, ← mul_smul, ← Algebra.commutes, mul_smul,
          algebraMap_smul]) }
  map_add' _ _ := LinearMap.ext fun _ ↦ Subtype.ext (add_smul _ _ _)
  map_smul' _ _ := LinearMap.ext fun _ ↦ Subtype.ext (smul_assoc _ _ _)

/-- Underlying module action of `josephMultiMap`. -/
@[simp, grind =] theorem coe_josephMultiMap_apply (K : Type*) {σ : Type*} {p : ℕ} [CommRing K]
    [Fintype σ] (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    {F : (Fin p → ℤ) → Submodule K M} (hF : IsMultiFiltration part F) (r : Fin p → ℕ)
    (P : weylMultiFilt K part (Nat.cast ∘ r)) (m : F (Nat.cast ∘ r)) :
    (josephMultiMap K part hF r P m : M) = P.1 • m.1 := by rfl

private lemma gen_mem_weylMultiFilt_single {K σ : Type*} {p : ℕ} [CommRing K] [Fintype σ]
    (part : σ → Fin p) (i : σ) {g : WeylAlgebra K σ} (hg : g = X K i ∨ g = D K i) :
    g ∈ weylMultiFilt K part (Nat.cast ∘ (Pi.single (part i) 1 : Fin p → ℕ)) := by
  classical rcases hg with rfl | rfl <;>
    [rw [show X K i = universalPbwBasis K σ (Finsupp.single i 1, 0) by simp];
     rw [show D K i = universalPbwBasis K σ (0, Finsupp.single i 1) by simp]] <;>
    exact universalPbwBasis_mem_weylMultiFilt part _ fun k ↦ Int.ofNat_le.mpr (by
      first | rw [monBlockOrder_single_X_gen]
            | rw [monBlockOrder_swap, monBlockOrder_single_X_gen]
      simp [Pi.single_apply])

/-- **Multivariate Joseph injectivity lemma (`main.tex:497–502`)**: over any characteristic-zero
field `K`, if `F (Nat.cast ∘ 0) ≠ ⊥`, then `josephMultiMap K part hF r` is injective for every
`r : Fin p → ℕ`. -/
theorem josephMultiMap_injective (K : Type*) {σ : Type*} {p : ℕ} [Field K] [CharZero K]
    [Fintype σ] (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    {F : (Fin p → ℤ) → Submodule K M} (hF : IsMultiFiltration part F)
    (hF0 : F (Nat.cast ∘ (0 : Fin p → ℕ)) ≠ ⊥) (r : Fin p → ℕ) :
    Function.Injective (josephMultiMap K part hF r) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  obtain ⟨m₀, hm₀, hm₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hF0
  have hscalar (c : K) (hc : algebraMap K (WeylAlgebra K σ) c • m₀ = 0) :
      algebraMap K (WeylAlgebra K σ) c = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul] at hc
    simp [(smul_eq_zero.mp hc).resolve_right hm₀_ne]
  have hind : ∀ n : ℕ, ∀ s : Fin p → ℕ, ∑ j, s j = n →
      ∀ P ∈ weylMultiFilt K part (Nat.cast ∘ s), (∀ m ∈ F (Nat.cast ∘ s), P • m = 0) →
        P = 0 := fun n ↦ by
    induction n with
    | zero =>
      intro s hs P hPs hann
      have hs0 : s = 0 := funext fun j ↦ Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hs.le)
      subst hs0; rw [show (Nat.cast ∘ (0 : Fin p → ℕ) : Fin p → ℤ) = 0 from rfl,
        weylMultiFilt_zero] at hPs
      rcases Submodule.mem_one.mp hPs with ⟨c, rfl⟩; exact hscalar c (hann m₀ hm₀)
    | succ n ih =>
      intro s hs P hPs hann
      have hcomm g (hg : g ∈ generators K σ) : ⁅P, g⁆ = 0 := by
        obtain ⟨i, hi⟩ : ∃ i : σ, g = X K i ∨ g = D K i := (mem_generators_iff.mp hg).elim
          (fun ⟨i, h⟩ ↦ ⟨i, .inl h.symm⟩) fun ⟨i, h⟩ ↦ ⟨i, .inr h.symm⟩
        have hlie := lie_generator_mem_weylMultiFilt_sub part hPs hi
        rcases eq_or_ne (s (part i)) 0 with h0 | hne; · exact hlie.1 h0
        let s' : Fin p → ℕ := fun k ↦ if k = part i then s k - 1 else s k
        have hsum' : ∑ j, s' j = n := by
          have heq : ∑ k ∈ Finset.univ.erase (part i), s' k =
              ∑ k ∈ Finset.univ.erase (part i), s k := Finset.sum_congr rfl fun k hk ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hk).1
          rw [← Finset.add_sum_erase Finset.univ s (Finset.mem_univ (part i))] at hs
          rw [← Finset.add_sum_erase Finset.univ s' (Finset.mem_univ (part i)), heq]
          dsimp [s']; simp only [ite_true]; omega
        refine ih s' hsum' ⁅P, g⁆ (hlie.2 (Nat.pos_of_ne_zero hne)) fun m hm ↦ ?_
        have hsm : g • m ∈ F (Nat.cast ∘ s) :=
          (show (Nat.cast ∘ (Pi.single (part i) 1 : Fin p → ℕ) + Nat.cast ∘ s' : Fin p → ℤ) =
            Nat.cast ∘ s from funext fun k ↦ by
              dsimp [s']; by_cases hk : k = part i <;> simp [hk]; omega) ▸
            hF.smul_mem _ _ _ (gen_mem_weylMultiFilt_single (K := K) part i hi) m hm
        rw [Ring.lie_def, sub_smul, mul_smul, mul_smul, hann _ hsm,
          hann m (hF.mono (fun k ↦ by dsimp [s']; split_ifs <;> omega) hm), smul_zero, sub_self]
      have hcenter : P ∈ Subalgebra.center K (WeylAlgebra K σ) :=
        Subalgebra.mem_center_iff.mpr fun w ↦ by
          induction (adjoin_generators_eq_top K σ ▸ Algebra.mem_top :
            w ∈ Algebra.adjoin K (generators K σ)) using Algebra.adjoin_induction with
          | mem g hg => exact (sub_eq_zero.mp (hcomm g hg)).symm
          | algebraMap c => exact Algebra.commutes c P
          | add _ _ _ _ hx hy => rw [add_mul, mul_add, hx, hy]
          | mul _ _ _ _ hx hy => rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
      rcases Algebra.mem_bot.mp (center_eq_bot K σ ▸ hcenter) with ⟨c, rfl⟩
      exact hscalar c (hann m₀ (hF.mono (fun j ↦ Int.natCast_nonneg _) hm₀))
  rintro ⟨P, hP⟩ hker
  exact Subtype.ext (hind (∑ j, r j) r rfl P hP fun m hm ↦
    congrArg Subtype.val (LinearMap.congr_fun (LinearMap.mem_ker.mp hker) ⟨m, hm⟩))

/-- **Dimension inequality (`main.tex:502–505`)**:
`∏ j, (r j + 2 * blockCard part j).choose (2 * blockCard part j)` is bounded above by
`finrank K (F r) * finrank K (F (2 • r))`. -/
theorem prod_choose_le_finrank_mul_finrank (K : Type*) {σ : Type*} {p : ℕ} [Field K] [CharZero K]
    [Fintype σ] (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    {F : (Fin p → ℤ) → Submodule K M} (hF : IsMultiFiltration part F)
    (hF0 : F (Nat.cast ∘ (0 : Fin p → ℕ)) ≠ ⊥) (r : Fin p → ℕ)
    [Module.Finite K (F (Nat.cast ∘ (2 • r)))] :
    ∏ j : Fin p, (r j + 2 * Order.blockCard part j).choose (2 * Order.blockCard part j) ≤
      Module.finrank K (F (Nat.cast ∘ r)) * Module.finrank K (F (Nat.cast ∘ (2 • r))) := by
  have hle : F (Nat.cast ∘ r) ≤ F (Nat.cast ∘ (2 • r)) := hF.mono fun j ↦ by simp [two_smul]
  have _ : Module.Finite K (F (Nat.cast ∘ r)) :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  calc ∏ j : Fin p, (r j + 2 * Order.blockCard part j).choose (2 * Order.blockCard part j)
      = Module.finrank K (weylMultiFilt K part (Nat.cast ∘ r)) := by
        simpa [Function.comp_apply] using
          (finrank_weylMultiFilt K part (r := Nat.cast ∘ r) fun j ↦ Int.natCast_nonneg (r j)).symm
    _ ≤ Module.finrank K (F (Nat.cast ∘ r) →ₗ[K] F (Nat.cast ∘ (2 • r))) :=
        LinearMap.finrank_le_finrank_of_injective (josephMultiMap_injective K part hF hF0 r)
    _ = Module.finrank K (F (Nat.cast ∘ r)) * Module.finrank K (F (Nat.cast ∘ (2 • r))) :=
        Module.finrank_linearMap K K (F (Nat.cast ∘ r)) (F (Nat.cast ∘ (2 • r)))

/-- For any generating tuple `f : Fin m → M` of a nontrivial `WeylAlgebra K σ`-module `M`, the
`0`-th step of the standard multi-filtration is nonzero. -/
theorem stdMultiFilt_zero_ne_bot (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M] [Nontrivial M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M] {f : Fin m → M}
    (hf : Submodule.span (WeylAlgebra K σ) (Set.range f) = ⊤) :
    stdMultiFilt K part f (Nat.cast ∘ (0 : Fin p → ℕ)) ≠ ⊥ := fun hbot ↦
  top_ne_bot (hf.symm.trans (Submodule.span_eq_bot.mpr fun _ ⟨i, h⟩ ↦ h ▸
    (Submodule.mem_bot K).mp (hbot ▸ generator_mem_stdMultiFilt part f le_rfl i)))

end MultivariateJoseph

section ErratumCounterexample

section
variable (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ] [LinearOrder σ] [NeZero p]

/-- The subset `V_{g; S}(r)` of `main.tex:480–481`: terms `u = θ u_g^{(0)}` in `blockTerms`
with `r l < ord_l(θ u_g^{(l)}) ↔ l ∈ S`. -/
def levinVSet (part : σ → Fin p) {g : FreeWeyl K σ m} (hg : g ≠ 0) (S : Finset (Fin p))
    (r : Fin p → ℕ) : Set (Term σ m) :=
  {u | ∃ θ : WeylMonomial σ, u = termMulMon θ (leader K part 0 hg) ∧
    (∀ i, monBlockOrder part i θ + termBlockOrder part i (leader K part 0 hg) ≤ r i) ∧
    (∀ l, r l < monBlockOrder part l θ + termBlockOrder part l (leader K part l hg) ↔ l ∈ S)}
/-- Definitional formula for `levinVSet`. -/
theorem levinVSet_def (part : σ → Fin p) {g : FreeWeyl K σ m} (hg : g ≠ 0) (S : Finset (Fin p))
    (r : Fin p → ℕ) : levinVSet K part hg S r = {u | ∃ θ : WeylMonomial σ,
      u = termMulMon θ (leader K part 0 hg) ∧ (∀ i, monBlockOrder part i θ +
        termBlockOrder part i (leader K part 0 hg) ≤ r i) ∧ (∀ l, r l < monBlockOrder part l θ +
          termBlockOrder part l (leader K part l hg) ↔ l ∈ S)} := by rfl
/-- Membership characterization of `levinVSet`. -/
@[simp, grind =] theorem mem_levinVSet_iff {part : σ → Fin p} {g : FreeWeyl K σ m} {hg : g ≠ 0}
    {S : Finset (Fin p)} {r : Fin p → ℕ} {u : Term σ m} : u ∈ levinVSet K part hg S r ↔
      ∃ θ : WeylMonomial σ, u = termMulMon θ (leader K part 0 hg) ∧
        (∀ i, monBlockOrder part i θ + termBlockOrder part i (leader K part 0 hg) ≤ r i) ∧
        (∀ l, r l < monBlockOrder part l θ + termBlockOrder part l (leader K part l hg) ↔
          l ∈ S) := Iff.rfl

/-- The polynomial `φ_{g; S}` of `main.tex:484–489`. -/
noncomputable def levinPhi (part : σ → Fin p) {g : FreeWeyl K σ m} (hg : g ≠ 0)
    (S : Finset (Fin p)) : MvPolynomial (Fin p) ℚ :=
  ∏ j : Fin p, let d := 2 * Order.blockCard part j
    let p0 := Ring.choose (MvPolynomial.X j + ((d : ℕ) : MvPolynomial (Fin p) ℚ) -
      (termBlockOrder part j (leader K part 0 hg) : MvPolynomial (Fin p) ℚ)) d
    let pj := Ring.choose (MvPolynomial.X j + ((d : ℕ) : MvPolynomial (Fin p) ℚ) -
      (termBlockOrder part j (leader K part j hg) : MvPolynomial (Fin p) ℚ)) d
    if j ∈ S then p0 - pj else pj
/-- Definitional formula for `levinPhi`. -/
theorem levinPhi_def (part : σ → Fin p) {g : FreeWeyl K σ m} (hg : g ≠ 0) (S : Finset (Fin p)) :
    levinPhi K part hg S = ∏ j : Fin p, let d := 2 * Order.blockCard part j
      let p0 := Ring.choose (MvPolynomial.X j + ((d : ℕ) : MvPolynomial (Fin p) ℚ) -
        (termBlockOrder part j (leader K part 0 hg) : MvPolynomial (Fin p) ℚ)) d
      let pj := Ring.choose (MvPolynomial.X j + ((d : ℕ) : MvPolynomial (Fin p) ℚ) -
        (termBlockOrder part j (leader K part j hg) : MvPolynomial (Fin p) ℚ)) d
      if j ∈ S then p0 - pj else pj := by rfl

/-- Sum of `levinPhi K part hg S` over nonzero `g ∈ G` and nonempty `S ⊆ Finset.univ.erase 0`
(`main.tex:490–491`). -/
noncomputable def levinSingleSum (part : σ → Fin p) (G : Finset (FreeWeyl K σ m)) :
    MvPolynomial (Fin p) ℚ := by classical exact (∑ g ∈ G, if hg : g ≠ 0 then
  ∑ S ∈ (Finset.univ.erase (0 : Fin p)).powerset.filter Finset.Nonempty, levinPhi K part hg S
  else 0)
/-- Definitional formula for `levinSingleSum`. -/
theorem levinSingleSum_def (part : σ → Fin p) (G : Finset (FreeWeyl K σ m)) :
    levinSingleSum K part G = by classical exact (∑ g ∈ G, if hg : g ≠ 0 then
      ∑ S ∈ (Finset.univ.erase (0 : Fin p)).powerset.filter Finset.Nonempty, levinPhi K part hg S
      else 0) := by rfl
end

/-- Block partition `![0, 1, 1] : Fin 3 → Fin 2` for the `d = 2` counterexample. -/
def cePart : Fin 3 → Fin 2 := ![0, 1, 1]
/-- Definitional formula for `cePart`. -/
theorem cePart_def : cePart = ![0, 1, 1] := by rfl

/-- First generator `g₁ = (x₀ + x₁) e₀` of the counterexample Gröbner basis. -/
noncomputable def ceG₁ : FreeWeyl ℚ (Fin 3) 1 :=
  (X ℚ (0 : Fin 3) + X ℚ (1 : Fin 3)) • freeWeylBasis ℚ (Fin 3) 1 0
/-- Definitional formula for `ceG₁`. -/
theorem ceG₁_def : ceG₁ =
    (X ℚ (0 : Fin 3) + X ℚ (1 : Fin 3)) • freeWeylBasis ℚ (Fin 3) 1 0 := by rfl

/-- Second generator `g₂ = x₂ e₀` of the counterexample Gröbner basis. -/
noncomputable def ceG₂ : FreeWeyl ℚ (Fin 3) 1 := X ℚ (2 : Fin 3) • freeWeylBasis ℚ (Fin 3) 1 0
/-- Definitional formula for `ceG₂`. -/
theorem ceG₂_def : ceG₂ = X ℚ (2 : Fin 3) • freeWeylBasis ℚ (Fin 3) 1 0 := by rfl

/-- Two-element Gröbner basis `{ceG₁, ceG₂}` for the counterexample. -/
noncomputable def ceG : Finset (FreeWeyl ℚ (Fin 3) 1) := by classical exact ({ceG₁, ceG₂})
/-- Definitional formula for `ceG`. -/
theorem ceG_def :
    ceG = by classical exact ({ceG₁, ceG₂} : Finset (FreeWeyl ℚ (Fin 3) 1)) := by rfl
/-- Membership characterization of `ceG`. -/
@[simp, grind =] theorem mem_ceG_iff {g : FreeWeyl ℚ (Fin 3) 1} :
    g ∈ ceG ↔ g = ceG₁ ∨ g = ceG₂ := by
  classical rw [ceG_def, Finset.mem_insert, Finset.mem_singleton]

/-- Submodule generated by `ceG` in `FreeWeyl ℚ (Fin 3) 1`. -/
noncomputable def ceN : Submodule (WeylAlgebra ℚ (Fin 3)) (FreeWeyl ℚ (Fin 3) 1) :=
  Submodule.span (WeylAlgebra ℚ (Fin 3)) (ceG : Set (FreeWeyl ℚ (Fin 3) 1))
/-- Definitional formula for `ceN`. -/
theorem ceN_def :
    ceN = Submodule.span (WeylAlgebra ℚ (Fin 3)) (ceG : Set (FreeWeyl ℚ (Fin 3) 1)) := by rfl

private noncomputable def ceX (i : Fin 3) : Term (Fin 3) 1 := ((Finsupp.single i 1, 0), 0)
private lemma ceX_ne {i j : Fin 3} (hij : i ≠ j) : ceX i ≠ ceX j := fun h ↦
  hij ((Finsupp.single_left_inj one_ne_zero).mp (congrArg (fun u ↦ u.1.1) h))
private lemma termCoeff_ceG₁ (u : Term (Fin 3) 1) :
    termCoeff ℚ ceG₁ u = (if u = ceX 0 then 1 else 0) + (if u = ceX 1 then 1 else 0) := by
  have hu := Fin.eq_zero u.2
  rw [termCoeff_eq_weyl_repr, hu, show ceG₁ 0 = universalPbwBasis ℚ (Fin 3) (ceX 0).1 +
    universalPbwBasis ℚ (Fin 3) (ceX 1).1 by simp [ceG₁_def, smul_eq_mul, ceX], map_add,
    Finsupp.add_apply, Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_apply,
    Finsupp.single_apply]
  simp only [show ∀ i, (ceX i).1 = u.1 ↔ u = ceX i from fun i ↦ ⟨(Prod.ext ·.symm hu), (· ▸ rfl)⟩]
private lemma termCoeff_ceG₂ (u : Term (Fin 3) 1) :
    termCoeff ℚ ceG₂ u = if u = ceX 2 then 1 else 0 := by
  have hu := Fin.eq_zero u.2
  rw [termCoeff_eq_weyl_repr, hu, show ceG₂ 0 = universalPbwBasis ℚ (Fin 3) (ceX 2).1 by
    simp [ceG₂_def, smul_eq_mul, ceX], Module.Basis.repr_self, Finsupp.single_apply]
  simp only [show (ceX 2).1 = u.1 ↔ u = ceX 2 from ⟨(Prod.ext ·.symm hu), (· ▸ rfl)⟩]

/-- `ceG₁ ≠ 0`. -/
theorem ceG₁_ne_zero : ceG₁ ≠ 0 := fun h0 ↦ by
  have := termCoeff_ceG₁ (ceX 0); simp [h0, ceX_ne (by decide : (0 : Fin 3) ≠ 1)] at this
/-- `ceG₂ ≠ 0`. -/
theorem ceG₂_ne_zero : ceG₂ ≠ 0 := fun h0 ↦ by simpa [h0] using termCoeff_ceG₂ (ceX 2)
/-- `ceG₁ ≠ ceG₂`. -/
theorem ceG₁_ne_ceG₂ : ceG₁ ≠ ceG₂ := fun heq ↦ by
  have := termCoeff_ceG₁ (ceX 0); rw [heq, termCoeff_ceG₂] at this
  simp [ceX_ne (by decide : (0 : Fin 3) ≠ 1), ceX_ne (by decide : (0 : Fin 3) ≠ 2)] at this

private lemma monBlockOrder_single_X (i : Fin 3) (k : ℕ) (j : Fin 2) :
    monBlockOrder cePart j (Finsupp.single i k, 0) = if cePart i = j then k else 0 := by
  rw [monBlockOrder_def, monBlockOrderX_def, monBlockOrderD_def, Finset.sum_filter,
    Finset.sum_filter]; fin_cases i <;> fin_cases j <;> simp [cePart, Fin.sum_univ_three]
private lemma termSupport_ceG₁ : termSupport ℚ ceG₁ = {ceX 0, ceX 1} := by
  ext u; rw [mem_termSupport_iff, termCoeff_ceG₁, Finset.mem_insert, Finset.mem_singleton]
  have h01 := ceX_ne (by decide : (0 : Fin 3) ≠ 1)
  by_cases h0 : u = ceX 0 <;> by_cases h1 : u = ceX 1 <;> simp [h0, h1, h01, h01.symm]
private lemma termSupport_ceG₂ : termSupport ℚ ceG₂ = {ceX 2} := by
  ext u; rw [mem_termSupport_iff, termCoeff_ceG₂, Finset.mem_singleton]
  by_cases h2 : u = ceX 2 <;> simp [h2]
private lemma leader_ceG₁ (j : Fin 2) :
    leader ℚ cePart j ceG₁_ne_zero = ceX (if j = 0 then 0 else 1) := by
  have hord {a b : Fin 3} (hb : cePart b = j) (ha : cePart a ≠ j) :
      termLT cePart j (ceX a) (ceX b) := (termLT_iff _ _ _ _).mpr (.inl (monLT_of_blockOrder_lt
    (by dsimp only [ceX]; rw [monBlockOrder_single_X, monBlockOrder_single_X,
      ite_eq_right_iff.mpr (absurd · ha), ite_eq_left_iff.mpr (absurd hb ·)]; exact zero_lt_one)))
  fin_cases j <;> refine eq_leader_of_mem_of_forall ceG₁_ne_zero (by simp [termSupport_ceG₁])
      fun w hw ↦ ?_ <;> rcases by simpa [termSupport_ceG₁] using hw with rfl | rfl
  exacts [.inr rfl, .inl (hord rfl (by decide)), .inl (hord rfl (by decide)), .inr rfl]
private lemma leader_ceG₂ (j : Fin 2) : leader ℚ cePart j ceG₂_ne_zero = ceX 2 :=
  eq_leader_of_mem_of_forall ceG₂_ne_zero (by simp [termSupport_ceG₂]) fun _ hw ↦
    .inr (by simpa [termSupport_ceG₂] using hw)
private lemma weylSupport_subset_of_mem_span {Q : Set (WeylMonomial (Fin 3))}
    {a : WeylAlgebra ℚ (Fin 3)} (ha : a ∈ Submodule.span ℚ (universalPbwBasis ℚ (Fin 3) '' Q))
    {τ : WeylMonomial (Fin 3)} (hτ : τ ∈ weylSupport ℚ a) : τ ∈ Q := by
  rw [mem_weylSupport_iff, weylCoeff_def] at hτ; revert hτ
  induction ha using Submodule.span_induction with
  | mem _ h => rcases h with ⟨σ, hσ, rfl⟩; intro h; rw [Module.Basis.repr_self,
      Finsupp.single_apply] at h; split_ifs at h with heq; exacts [heq ▸ hσ, absurd rfl h]
  | zero => simp
  | add _ _ _ _ hx hy =>
    intro h; by_contra hq; simp [not_not.mp (mt hx hq), not_not.mp (mt hy hq)] at h
  | smul _ _ _ hx =>
    intro h; simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_ne_zero_iff] at h
    exact hx h.2
private lemma pbwBasis_mul_X_eq (θ : WeylMonomial (Fin 3)) (i : Fin 3) :
    universalPbwBasis ℚ (Fin 3) θ * X ℚ i =
      universalPbwBasis ℚ (Fin 3) (θ.1 + Finsupp.single i 1, θ.2) +
        (θ.2 i : ℚ) • universalPbwBasis ℚ (Fin 3) (θ.1, θ.2 - Finsupp.single i 1) := by
  rw [universalPbwBasis_apply, mul_assoc, DMonomial_mul_X, mul_add, ← mul_assoc,
    ← XMonomial_single_one, ← XMonomial_add, mul_smul_comm,
    ← universalPbwBasis_apply (k := ℚ) (p := (θ.1 + Finsupp.single i 1, θ.2)),
    ← universalPbwBasis_apply (k := ℚ) (p := (θ.1, θ.2 - Finsupp.single i 1))]
private lemma weyl_split_right_X2 (a : WeylAlgebra ℚ (Fin 3)) :
    ∃ a₁ q : WeylAlgebra ℚ (Fin 3), a = a₁ + q * X ℚ 2 ∧
      ∀ θ ∈ weylSupport ℚ a₁, θ.1 2 = 0 := by
  let S := Submodule.span ℚ
    (universalPbwBasis ℚ (Fin 3) '' {τ : WeylMonomial (Fin 3) | τ.1 2 = 0})
  have hmon : ∀ n : ℕ, ∀ θ : WeylMonomial (Fin 3), θ.1 2 = n →
      ∃ a₁ ∈ S, ∃ q, universalPbwBasis ℚ (Fin 3) θ = a₁ + q * X ℚ 2 := fun n ↦ by
    induction n with
    | zero => exact fun θ h0 ↦ ⟨_, Submodule.subset_span ⟨θ, h0, rfl⟩, 0, by simp⟩
    | succ k ih =>
      intro θ hk; let θ' : WeylMonomial (Fin 3) := (θ.1 - Finsupp.single 2 1, θ.2)
      obtain ⟨a₁', ha₁', q', hrec⟩ := ih (θ'.1, θ.2 - Finsupp.single 2 1) (by simp [θ', hk])
      have hmul := pbwBasis_mul_X_eq θ' 2
      rw [show (θ'.1 + Finsupp.single 2 1, θ'.2) = θ from
        Prod.ext (Finsupp.sub_add_single_one_cancel (by omega)) rfl] at hmul
      refine ⟨-(θ.2 2 : ℚ) • a₁', S.smul_mem _ ha₁',
        universalPbwBasis ℚ (Fin 3) θ' - (θ.2 2 : ℚ) • q', ?_⟩
      rw [eq_sub_of_add_eq hmul.symm, hrec, sub_mul, smul_mul_assoc, smul_add, neg_smul]; abel
  choose a₁ ha₁ q heq using fun θ : WeylMonomial (Fin 3) ↦ hmon (θ.1 2) θ rfl
  exact ⟨∑ θ ∈ weylSupport ℚ a, weylCoeff ℚ a θ • a₁ θ,
    ∑ θ ∈ weylSupport ℚ a, weylCoeff ℚ a θ • q θ, by
      conv_lhs => rw [← sum_weylSupport ℚ a]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun θ _ ↦ by rw [heq θ, smul_add, smul_mul_assoc],
    fun _ ↦ weylSupport_subset_of_mem_span (S.sum_mem fun θ _ ↦ S.smul_mem _ (ha₁ θ))⟩
private lemma mem_ceN_split {f : FreeWeyl ℚ (Fin 3) 1} (hf : f ∈ ceN) :
    ∃ a₁ a₂ : WeylAlgebra ℚ (Fin 3),
      f = a₁ • ceG₁ + a₂ • ceG₂ ∧ ∀ θ ∈ weylSupport ℚ a₁, θ.1 2 = 0 := by
  rw [ceN_def, show (ceG : Set (FreeWeyl ℚ (Fin 3) 1)) = {ceG₁, ceG₂} by ext; simp] at hf
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hf
  obtain ⟨a₁, q, rfl, hsupp⟩ := weyl_split_right_X2 a
  have hq : (q * X ℚ (2 : Fin 3)) • ceG₁ = (q * (X ℚ 0 + X ℚ 1)) • ceG₂ := by
    rw [ceG₁_def, ceG₂_def, smul_smul, smul_smul, mul_assoc, show X ℚ (2 : Fin 3) *
      (X ℚ 0 + X ℚ 1) = (X ℚ 0 + X ℚ 1) * X ℚ 2 by
        rw [mul_add, add_mul, X_mul_X 2 0, X_mul_X 2 1], ← mul_assoc]
  exact ⟨a₁, b + q * (X ℚ 0 + X ℚ 1), by rw [add_smul, hq, add_smul]; abel, hsupp⟩
private lemma span_pbw_mul_X (Q₁ Q₂ : Set (WeylMonomial (Fin 3))) {a : WeylAlgebra ℚ (Fin 3)}
    (ha : ∀ θ ∈ weylSupport ℚ a, θ ∈ Q₁) (i : Fin 3)
    (h1 : ∀ θ ∈ Q₁, (θ.1 + Finsupp.single i 1, θ.2) ∈ Q₂)
    (h2 : ∀ θ ∈ Q₁, θ.2 i ≠ 0 → (θ.1, θ.2 - Finsupp.single i 1) ∈ Q₂) :
    a * X ℚ i ∈ Submodule.span ℚ (universalPbwBasis ℚ (Fin 3) '' Q₂) := by
  rw [← sum_weylSupport ℚ a, Finset.sum_mul]; refine Submodule.sum_mem _ fun θ hθ ↦ ?_
  rw [smul_mul_assoc, pbwBasis_mul_X_eq]
  refine Submodule.smul_mem _ _ (add_mem (Submodule.subset_span ⟨_, h1 θ (ha θ hθ), rfl⟩) ?_)
  by_cases hd : θ.2 i = 0; · simp [hd]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h2 θ (ha θ hθ) hd, rfl⟩)
private lemma termSupport_smul_ceG₁_x2_zero {a₁ : WeylAlgebra ℚ (Fin 3)}
    (ha₁ : ∀ θ ∈ weylSupport ℚ a₁, θ.1 2 = 0) :
    ∀ w ∈ termSupport ℚ (a₁ • ceG₁), w.1.1 2 = 0 := fun w hw ↦
  let Q : Set (WeylMonomial (Fin 3)) := {τ | τ.1 2 = 0}
  have hmem : (a₁ • ceG₁) 0 ∈ Submodule.span ℚ (universalPbwBasis ℚ (Fin 3) '' Q) := by
    rw [show (a₁ • ceG₁) 0 = a₁ * X ℚ 0 + a₁ * X ℚ 1 by simp [ceG₁_def, smul_eq_mul, mul_add]]
    exact add_mem
      (span_pbw_mul_X Q Q ha₁ 0 (fun _ h ↦ by dsimp [Q] at h; simp [Q, h]) (fun _ h _ ↦ h))
      (span_pbw_mul_X Q Q ha₁ 1 (fun _ h ↦ by dsimp [Q] at h; simp [Q, h]) (fun _ h _ ↦ h))
  weylSupport_subset_of_mem_span hmem ((mem_weylSupport_iff ℚ).mpr (by
    simpa [weylCoeff_def, termCoeff_eq_weyl_repr, Fin.eq_zero w.2] using
      (mem_termSupport_iff ℚ).mp hw))
private lemma termSupport_smul_ceG₂_x2_zero_lt {b : WeylAlgebra ℚ (Fin 3)} (hb : b ≠ 0)
    {w : Term (Fin 3) 1} (hw : w ∈ termSupport ℚ (b • ceG₂)) (hw0 : w.1.1 2 = 0) :
    termBlockOrder cePart 1 w <
      termBlockOrder cePart 1 (leader ℚ cePart 1 (weyl_smul_ne_zero hb ceG₂_ne_zero)) := by
  let L := leader ℚ cePart 1 (weyl_smul_ne_zero hb ceG₂_ne_zero)
  have hLord : termBlockOrder cePart 1 L =
      monBlockOrder cePart 1 (weylLeader ℚ cePart 1 hb) + 1 := by
    dsimp only [L]; rw [weyl_smul_leader cePart 1 hb ceG₂_ne_zero, leader_ceG₂,
      termBlockOrder_termMulMon, termBlockOrder_apply, ceX, monBlockOrder_single_X]; simp [cePart]
  have hmem := span_pbw_mul_X (weylSupport ℚ b : Set (WeylMonomial (Fin 3)))
    {τ | τ.1 2 ≠ 0 ∨ monBlockOrder cePart 1 τ < termBlockOrder cePart 1 L} (fun _ h ↦ h) 2
    (fun _ _ ↦ .inl (by simp)) fun θ hθ _ ↦ .inr (by
      have := monBlockOrder_le_of_monDivides cePart 1 (θ := (θ.1, θ.2 - Finsupp.single 2 1))
        (θ' := θ) ((monDivides_iff).mpr ⟨le_rfl, fun _ ↦ Nat.sub_le _ _⟩)
      have := monBlockOrder_le_weylLeader_of_mem cePart 1 hb hθ; rw [hLord]; omega)
  rw [← show (b • ceG₂) 0 = b * X ℚ 2 by simp [ceG₂_def, smul_eq_mul]] at hmem
  simpa [termBlockOrder_apply] using (weylSupport_subset_of_mem_span hmem
    ((mem_weylSupport_iff ℚ).mpr (by
      simpa [weylCoeff_def, termCoeff_eq_weyl_repr, Fin.eq_zero w.2] using
        (mem_termSupport_iff ℚ).mp hw))).resolve_left (not_not.mpr hw0)
private lemma gammaDivides_of_smul_leaders {f g : FreeWeyl ℚ (Fin 3) 1} (hf : f ≠ 0) (hg : g ≠ 0)
    {a : WeylAlgebra ℚ (Fin 3)} (ha : a ≠ 0)
    (h0 : leader ℚ cePart 0 hf = leader ℚ cePart 0 (weyl_smul_ne_zero ha hg))
    (h1 : termBlockOrder cePart 1 (leader ℚ cePart 1 (weyl_smul_ne_zero ha hg)) ≤
      termBlockOrder cePart 1 (leader ℚ cePart 1 hf)) :
    gammaDivides (rhoMap ℚ cePart hg) (rhoMap ℚ cePart hf) :=
  (gammaDivides_rhoMap_iff cePart hf hg).mpr
    ⟨by rw [h0, weyl_smul_leader cePart 0 ha hg]; exact termDivides_termMulMon _ _, fun j _ ↦ by
      obtain rfl : j = 1 := by omega
      rw [h0, weyl_smul_leader cePart 0 ha hg, termQuo_termMulMon]
      have := monBlockOrder_le_weylLeader_of_mem cePart 1 ha
        (weylLeader_mem_weylSupport cePart 0 ha)
      have := congrArg (termBlockOrder cePart 1) (weyl_smul_leader cePart 1 ha hg)
      rw [termBlockOrder_termMulMon] at this; omega⟩

/-- `ceG = {ceG₁, ceG₂}` is a generalized Gröbner basis of `ceN = span {ceG₁, ceG₂}`. -/
theorem ceG_isMultiGrobnerBasis : IsMultiGrobnerBasis ℚ cePart ceN ceG := by
  refine (isMultiGrobnerBasis_iff ℚ cePart ceN ceG).mpr ⟨Submodule.subset_span, fun g hg ↦ by
    rcases mem_ceG_iff.mp hg with rfl | rfl <;> [exact ceG₁_ne_zero; exact ceG₂_ne_zero], ?_⟩
  have hsingle {f' g : FreeWeyl ℚ (Fin 3) 1} (hf' : f' ≠ 0) (hg : g ≠ 0) (hgG : g ∈ ceG)
      {a : WeylAlgebra ℚ (Fin 3)} (ha : a ≠ 0) (heq : f' = a • g) : ∃ g ∈ ceG, ∃ hg : g ≠ 0,
        gammaDivides (rhoMap ℚ cePart hg) (rhoMap ℚ cePart hf') :=
    ⟨g, hgG, hg, gammaDivides_of_smul_leaders hf' hg ha (leader_congr cePart 0 heq hf' _)
      (le_of_eq (congrArg _ (leader_congr cePart 1 heq.symm (weyl_smul_ne_zero ha hg) hf')))⟩
  intro f hf hfN; obtain ⟨a₁, a₂, rfl, ha₁⟩ := mem_ceN_split hfN
  by_cases ha₂ : a₂ = 0
  · exact hsingle hf ceG₁_ne_zero (by simp) (a := a₁) (fun h ↦ hf (by simp [h, ha₂]))
      (by simp [ha₂])
  by_cases ha₁0 : a₁ = 0
  · exact hsingle hf ceG₂_ne_zero (by simp) ha₂ (by simp [ha₁0])
  let f₁ := a₁ • ceG₁; let f₂ := a₂ • ceG₂
  have hf₁ := weyl_smul_ne_zero ha₁0 ceG₁_ne_zero; have hf₂ := weyl_smul_ne_zero ha₂ ceG₂_ne_zero
  have hx2_1 j := termSupport_smul_ceG₁_x2_zero ha₁ _ (leader_mem_termSupport cePart j hf₁)
  have hx2_2 j : 1 ≤ (leader ℚ cePart j hf₂).1.1 2 := by
    rw [weyl_smul_leader cePart j ha₂ ceG₂_ne_zero, leader_ceG₂]; simp [termMulMon_fst, ceX]
  have hsupp_add {u} {g₁ g₂ : FreeWeyl ℚ (Fin 3) 1} (h1 : u ∈ termSupport ℚ g₁)
      (h2 : u ∉ termSupport ℚ g₂) : u ∈ termSupport ℚ (g₁ + g₂) := (mem_termSupport_iff ℚ).mpr (by
    rw [termCoeff_add, not_ne_iff.mp ((mem_termSupport_iff ℚ).not.mp h2), add_zero]
    exact (mem_termSupport_iff ℚ).mp h1)
  have hL₂_supp j : leader ℚ cePart j hf₂ ∈ termSupport ℚ (f₁ + f₂) := by
    rw [add_comm]; exact hsupp_add (leader_mem_termSupport cePart j hf₂) fun hm ↦ by
      have := termSupport_smul_ceG₁_x2_zero ha₁ _ hm; have := hx2_2 j; omega
  have hL₁₀_ne : leader ℚ cePart 0 hf₁ ≠ leader ℚ cePart 0 hf₂ := fun h ↦ by
    have := hx2_1 0; have := hx2_2 0; rw [h] at *; omega
  have hadd_gt {g₁ g₂ : FreeWeyl ℚ (Fin 3) 1} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) (hne : g₁ + g₂ ≠ 0)
      (hs : leader ℚ cePart 0 hg₁ ∈ termSupport ℚ (g₁ + g₂))
      (hgt : termLT cePart 0 (leader ℚ cePart 0 hg₂) (leader ℚ cePart 0 hg₁)) :
      leader ℚ cePart 0 hne = leader ℚ cePart 0 hg₁ :=
    eq_leader_of_mem_of_forall hne hs fun _ hw ↦ (mem_termSupport_add_subset ℚ hw).elim
      (termLT_or_eq_leader_of_mem cePart 0 hg₁) fun h2 ↦
        (termLT_or_eq_leader_of_mem cePart 0 hg₂ h2).elim
          (fun hlt ↦ .inl (termLT_trans hlt hgt)) fun h ↦ .inl (h ▸ hgt)
  rcases termLT_trichotomous cePart 0 (leader ℚ cePart 0 hf₁) (leader ℚ cePart 0 hf₂) with
    hlt | heq | hgt
  · have hne' : f₂ + f₁ ≠ 0 := by rwa [add_comm]
    exact ⟨ceG₂, by simp, ceG₂_ne_zero, gammaDivides_of_smul_leaders hf ceG₂_ne_zero ha₂
      ((leader_congr cePart 0 (add_comm f₁ f₂) hf hne').trans
        (hadd_gt hf₂ hf₁ hne' (by rw [add_comm]; exact hL₂_supp 0) hlt))
      (termBlockOrder_le_leader_of_mem cePart 1 hf (hL₂_supp 1))⟩
  · exact absurd heq hL₁₀_ne
  · refine ⟨ceG₁, by simp, ceG₁_ne_zero, gammaDivides_of_smul_leaders hf ceG₁_ne_zero ha₁0
      (hadd_gt hf₁ hf₂ hf (hsupp_add (leader_mem_termSupport cePart 0 hf₁) fun hm ↦
        (termLT_or_eq_leader_of_mem cePart 0 hf₂ hm).elim (termLT_asymm hgt) hL₁₀_ne) hgt) ?_⟩
    by_cases hmem : leader ℚ cePart 1 hf₁ ∈ termSupport ℚ (f₁ + f₂)
    · exact termBlockOrder_le_leader_of_mem cePart 1 hf hmem
    · refine (termSupport_smul_ceG₂_x2_zero_lt ha₂ ?_ (hx2_1 1)).le.trans
        (termBlockOrder_le_leader_of_mem cePart 1 hf (hL₂_supp 1))
      have h0 := not_ne_iff.mp ((mem_termSupport_iff ℚ).not.mp hmem); rw [termCoeff_add] at h0
      exact (mem_termSupport_iff ℚ).mpr fun h20 ↦ (mem_termSupport_iff ℚ).mp
        (leader_mem_termSupport cePart 1 hf₁) (by rwa [h20, add_zero] at h0)

/-- Witness term `x₀ x₂^{r₁} e₀` showing `ceWitnessTerm r ∈ levinVSet ℚ cePart ceG₁_ne_zero {1} r`
yet `ceWitnessTerm r ∉ avoidingTermsVPrime ℚ cePart 1 ceG r` for all `r ≥ ![1, 1]`. -/
noncomputable def ceWitnessTerm (r : Fin 2 → ℕ) : Term (Fin 3) 1 :=
  ((Finsupp.single 0 1 + Finsupp.single 2 (r 1), 0), 0)
/-- Definitional formula for `ceWitnessTerm`. -/
theorem ceWitnessTerm_def (r : Fin 2 → ℕ) :
    ceWitnessTerm r = ((Finsupp.single 0 1 + Finsupp.single 2 (r 1), 0), 0) := by rfl

private lemma ceWitnessTerm_order (r : Fin 2 → ℕ) (j : Fin 2) :
    monBlockOrder cePart j (ceWitnessTerm r).1 = if j = 0 then 1 else r 1 := by
  rw [ceWitnessTerm_def, monBlockOrder_def, monBlockOrderX_def, monBlockOrderD_def,
    Finset.sum_filter, Finset.sum_filter]; fin_cases j <;> simp [cePart, Fin.sum_univ_three]

/-- For every `r` with `1 ≤ r 0`, `ceWitnessTerm r ∈ levinVSet ... ceG₁ {1} r`. -/
theorem ceWitnessTerm_mem_levinVSet {r : Fin 2 → ℕ} (hr0 : 1 ≤ r 0) :
    ceWitnessTerm r ∈ levinVSet ℚ cePart ceG₁_ne_zero {1} r := by
  refine (mem_levinVSet_iff ℚ).mpr ⟨(Finsupp.single 2 (r 1), 0),
    by rw [ceWitnessTerm_def, termMulMon_def, leader_ceG₁]; simp [ceX, monMul_def, add_comm],
    fun i ↦ ?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
    rw [leader_ceG₁, termBlockOrder_apply, ceX, monBlockOrder_single_X, monBlockOrder_single_X]
  · fin_cases i <;> simp [cePart, hr0]
  · have h0 : cePart 0 = 0 := rfl; have h2 : cePart 2 = 1 := rfl
    simp only [h0, h2, ite_true, ite_false, Finset.mem_singleton, Fin.reduceEq, iff_false, not_lt]
    exact hr0
  · simp [cePart]

/-- For every `r` with `1 ≤ r 1`, `ceWitnessTerm r ∉ avoidingTermsVPrime ℚ cePart 1 ceG r`
because `ceG₂ = x₂ e₀` reduces it. -/
theorem ceWitnessTerm_notMem_avoidingTermsVPrime {r : Fin 2 → ℕ} (hr1 : 1 ≤ r 1) :
    ceWitnessTerm r ∉ avoidingTermsVPrime ℚ cePart 1 ceG r := fun hv ↦ by
  have hdiv : termDivides (leader ℚ cePart 0 ceG₂_ne_zero) (ceWitnessTerm r) := by
    rw [termDivides_iff, leader_ceG₂, monDivides_iff]; refine ⟨rfl, fun i ↦ ?_, fun _ ↦ le_rfl⟩
    fin_cases i <;> simp [ceWitnessTerm_def, ceX, hr1]
  obtain ⟨j, _, hjgt⟩ := ((mem_avoidingTermsU_iff ℚ).mp (.inr hv)).2 ceG₂ (by simp) _ hdiv
  obtain rfl : j = 1 := by omega
  have hq := termBlockOrder_termQuo cePart 1 hdiv
  simp only [leader_ceG₂, termBlockOrder_apply, ceWitnessTerm_order, ite_false,
    show (1 : Fin 2) ≠ 0 by decide] at hq hjgt; omega

/-- `levinVSet ℚ cePart ceG₂_ne_zero {1} r = ∅` for all `r : Fin 2 → ℕ`. -/
theorem levinVSet_ceG₂_eq_empty (r : Fin 2 → ℕ) : levinVSet ℚ cePart ceG₂_ne_zero {1} r = ∅ := by
  ext u; simp only [Set.mem_empty_iff_false, iff_false]; rintro ⟨θ, _, hle, hlt⟩
  have h1 := hle 1; have h2 := (hlt 1).mpr (Finset.mem_singleton_self _)
  rw [leader_ceG₂ 0] at h1; rw [leader_ceG₂ 1] at h2; omega

/-- Strict subset `avoidingTermsVPrime ℚ cePart 1 ceG r ⊂ levinVSet ... ceG₁ {1} r ∪ ...`
(i.e. `V'_r ⊊ V_{1; {2}}(r) ∪ V_{2; {2}}(r)`) for all `r ≥ ![1, 1]`. -/
theorem avoidingTermsVPrime_ceG_ssubset_union {r : Fin 2 → ℕ} (hr0 : 1 ≤ r 0) (hr1 : 1 ≤ r 1) :
    avoidingTermsVPrime ℚ cePart 1 ceG r ⊂
      levinVSet ℚ cePart ceG₁_ne_zero {1} r ∪ levinVSet ℚ cePart ceG₂_ne_zero {1} r := by
  refine ⟨fun u hu ↦ .inl ?_, fun h ↦ ceWitnessTerm_notMem_avoidingTermsVPrime hr1
    (h (.inl (ceWitnessTerm_mem_levinVSet hr0)))⟩
  obtain ⟨⟨hblk, hv⟩, hred⟩ := (mem_avoidingTermsVPrime_iff ℚ).mp hu
  rw [mem_avoidingTermsV_iff] at hv; push Not at hv; obtain ⟨g, hg, hg0, hdiv⟩ := hv hblk
  rcases mem_ceG_iff.mp hg with rfl | rfl
  · rw [leader_congr cePart 0 rfl hg0 ceG₁_ne_zero] at hdiv
    obtain ⟨θ, rfl⟩ := termDivides_iff_exists_termMulMon.mp hdiv
    refine (mem_levinVSet_iff ℚ).mpr ⟨θ, rfl, fun i ↦ by
      simpa [termBlockOrder_apply] using mem_blockTerms_iff.mp hblk i, Fin.forall_fin_two.mpr
        ⟨⟨fun _ ↦ by
            have := mem_blockTerms_iff.mp hblk 0; rw [termBlockOrder_termMulMon] at this; omega,
          fun h0 ↦ absurd h0 (by decide)⟩, ⟨fun _ ↦ Finset.mem_singleton_self _, fun _ ↦
          let ⟨j, _, hjgt⟩ := hred ceG₁ (by simp) ceG₁_ne_zero (termDivides_termMulMon _ _)
          by obtain rfl : j = 1 := (by omega); simpa [termQuo_termMulMon] using hjgt⟩⟩⟩
  · obtain ⟨j, _, hjgt⟩ := hred ceG₂ (by simp) ceG₂_ne_zero hdiv; obtain rfl : j = 1 := by omega
    have hu1 := mem_blockTerms_iff.mp hblk 1; have hq := termBlockOrder_termQuo cePart 1 hdiv
    simp only [leader_ceG₂, termBlockOrder_apply] at hu1 hq hjgt; omega

/-- Strict cardinality gap between `avoidingTermsVPrime` and
`levinVSet ... ceG₁ {1} r ∪ levinVSet ... ceG₂ {1} r` for all `r ≥ ![1, 1]` (`main.tex:480–493`).
-/
theorem ncard_avoidingTermsVPrime_ceG_lt_union {r : Fin 2 → ℕ} (hr0 : 1 ≤ r 0) (hr1 : 1 ≤ r 1) :
    (avoidingTermsVPrime ℚ cePart 1 ceG r).ncard <
      (levinVSet ℚ cePart ceG₁_ne_zero {1} r ∪ levinVSet ℚ cePart ceG₂_ne_zero {1} r).ncard :=
  have hfin {g} (hg : g ≠ 0) : (levinVSet ℚ cePart hg {1} r).Finite :=
    (finite_blockTerms cePart 1 r).subset fun _ hu ↦ let ⟨_, h⟩ := (mem_levinVSet_iff ℚ).mp hu
      h.1 ▸ mem_blockTerms_iff.mpr fun j ↦ by simpa [termBlockOrder_apply] using h.2.1 j
  Set.ncard_lt_ncard (avoidingTermsVPrime_ceG_ssubset_union hr0 hr1)
    ((hfin ceG₁_ne_zero).union (hfin ceG₂_ne_zero))

private lemma blockCard_cePart (j : Fin 2) :
    Order.blockCard cePart j = if j = 0 then 1 else 2 := by
  rw [Order.blockCard_def, Finset.card_filter, Fin.sum_univ_three]; fin_cases j <;> simp [cePart]
private lemma componentGen_ceG : componentGen ℚ cePart 1 ceG 0 = ceG := by
  ext g; simp only [mem_componentGen_iff, mem_ceG_iff]
  exact ⟨(·.1), (·.elim (fun h ↦ ⟨.inl h, h ▸ ceG₁_ne_zero, Fin.eq_zero _⟩)
    fun h ↦ ⟨.inr h, h ▸ ceG₂_ne_zero, Fin.eq_zero _⟩)⟩
private lemma dCoeff_ceG₁ (j : Fin 2) :
    dCoeff ℚ cePart ceG₁_ne_zero j = if j = 0 then 0 else 1 := by
  rw [dCoeff_def, termBlockOrder_apply, termBlockOrder_apply, leader_ceG₁, leader_ceG₁]
  fin_cases j <;> exact (by
    dsimp only [ceX]; rw [monBlockOrder_single_X, monBlockOrder_single_X]; simp [cePart])
private lemma sum_powerset_pair_ie {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (f : Finset α → MvPolynomial (Fin 2) ℚ) :
    ∑ s ∈ ({a, b} : Finset α).powerset, (-1 : ℚ) ^ s.card • f s =
      f ∅ - f {b} - f {a} + f {a, b} := by
  have hd : Disjoint ({b} : Finset α).powerset (({b} : Finset α).powerset.image (insert a)) :=
    Finset.disjoint_left.mpr fun _ hs h ↦ let ⟨_, _, he⟩ := Finset.mem_image.mp h
      hab (Finset.mem_singleton.mp (Finset.mem_powerset.mp hs (he ▸ Finset.mem_insert_self a _)))
  rw [Finset.powerset_insert, Finset.sum_union hd,
    show ({b} : Finset α).powerset = {∅, {b}} by ext; simp [Finset.subset_singleton_iff],
    Finset.image_insert, Finset.image_singleton,
    Finset.sum_pair (Finset.singleton_ne_empty b).symm,
    Finset.sum_pair fun h ↦ hab.symm (by simpa using congrArg (b ∈ ·) h),
    show insert a (∅ : Finset α) = {a} from rfl]
  simp only [Finset.card_empty, pow_zero, one_smul, Finset.card_singleton, pow_one, neg_smul,
    Finset.card_pair hab, show (-1 : ℚ) ^ 2 = 1 by norm_num]; abel
private lemma shiftBound_ceG_cases (j : Fin 2) :
    shiftBound ℚ cePart {ceG₁} j = 1 ∧ shiftBound ℚ cePart {ceG₂} j = (if j = 0 then 0 else 1) ∧
      shiftBound ℚ cePart ceG j = if j = 0 then 1 else 2 := by
  classical
  have hs {g : FreeWeyl ℚ (Fin 3) 1} (hg : g ≠ 0) :
      lcmMon ℚ cePart {g} = (leader ℚ cePart 0 hg).1 := by
    rw [lcmMon_def, Finset.sup_singleton, Finset.sup_singleton, dite_eq_left hg, dite_eq_left hg]
    ext i <;> rfl
  have hlcm : lcmMon ℚ cePart ceG = (Finsupp.single 0 1 + Finsupp.single 2 1, 0) := by
    rw [lcmMon_def, ceG_def]; simp_rw [Finset.sup_insert, Finset.sup_singleton,
      dite_eq_left ceG₁_ne_zero, dite_eq_left ceG₂_ne_zero, leader_ceG₁, leader_ceG₂]
    ext i <;> fin_cases i <;> simp [ceX]
  have hd2 : ∀ k, dCoeff ℚ cePart ceG₂_ne_zero k = 0 := fun _ ↦ by simp [dCoeff_def, leader_ceG₂]
  refine ⟨?_, ?_, ?_⟩ <;> [rw [shiftBound_def, hs ceG₁_ne_zero, leader_ceG₁, ceX,
      monBlockOrder_single_X, Finset.sup_singleton, dite_eq_left ceG₁_ne_zero, dCoeff_ceG₁];
    rw [shiftBound_def, hs ceG₂_ne_zero, leader_ceG₂, ceX, monBlockOrder_single_X,
      Finset.sup_singleton, dite_eq_left ceG₂_ne_zero, hd2];
    rw [shiftBound_def, hlcm, monBlockOrder_def, monBlockOrderX_def, monBlockOrderD_def, ceG_def,
      Finset.sup_insert, Finset.sup_singleton, dite_eq_left ceG₁_ne_zero,
      dite_eq_left ceG₂_ne_zero, dCoeff_ceG₁, hd2, Finset.sum_filter, Finset.sum_filter,
      Fin.sum_univ_three, Fin.sum_univ_three]] <;> fin_cases j <;> simp [cePart]
private lemma X_add_sub_eq (j : Fin 2) (a b c : MvPolynomial (Fin 2) ℚ) (h : a - b = c) :
    MvPolynomial.X j + a - b = MvPolynomial.X j + c := by subst h; ring
private lemma pascal_fin2 (j : Fin 2) (a b : MvPolynomial (Fin 2) ℚ) (k : ℕ) (hab : a + 1 = b) :
    Ring.choose (MvPolynomial.X j + b) (k + 1) - Ring.choose (MvPolynomial.X j + a) (k + 1) =
      Ring.choose (MvPolynomial.X j + a) k := by
  subst hab; rw [← add_assoc, Ring.choose_succ_succ, add_sub_cancel_right]
private noncomputable def ceCh (s0 s1 : ℕ) : MvPolynomial (Fin 2) ℚ :=
  Ring.choose (MvPolynomial.X 0 + 2 - (s0 : MvPolynomial (Fin 2) ℚ)) 2 *
    Ring.choose (MvPolynomial.X 1 + 4 - (s1 : MvPolynomial (Fin 2) ℚ)) 4
private lemma ceProd_eq (s : Fin 2 → ℕ) :
    ∏ j : Fin 2, Ring.choose (MvPolynomial.X j +
      ((2 * Order.blockCard cePart j : ℕ) : MvPolynomial (Fin 2) ℚ) -
      (s j : MvPolynomial (Fin 2) ℚ)) (2 * Order.blockCard cePart j) = ceCh (s 0) (s 1) := by
  rw [Fin.prod_univ_two, blockCard_cePart 0, blockCard_cePart 1, ceCh]; norm_num

/-- Exact closed form of `dimPolyVPrime` for the counterexample:
`choose (X 0 + 1) 2 * choose (X 1 + 2) 2`. -/
theorem dimPolyVPrime_ceG_eq : dimPolyVPrime ℚ cePart 1 ceG =
    Ring.choose (MvPolynomial.X 0 + 1) 2 * Ring.choose (MvPolynomial.X 1 + 2) 2 := by
  classical
  let a₁ : Fin 3 ⊕ Fin 3 → ℕ := Sum.elim (Finsupp.single 0 1) 0
  let a₂ : Fin 3 ⊕ Fin 3 → ℕ := Sum.elim (Finsupp.single 2 1) 0
  have ha₁₂ : a₁ ≠ a₂ := fun h ↦ by have := congrFun h (.inl 0); simp [a₁, a₂] at this
  have hobs : obstructionsV ℚ cePart 1 ceG 0 = {a₁, a₂} := by
    rw [obstructionsV_def, componentGen_ceG, ceG_def, Finset.image_insert, Finset.image_singleton,
      dite_eq_left ceG₁_ne_zero, dite_eq_left ceG₂_ne_zero, leader_ceG₁, leader_ceG₂]; rfl
  have hbs (j : Fin 2) :
      Order.blockSup (Sum.elim cePart cePart) {a₁} j = (if j = 0 then 1 else 0) ∧
      Order.blockSup (Sum.elim cePart cePart) {a₂} j = (if j = 0 then 0 else 1) ∧
      Order.blockSup (Sum.elim cePart cePart) {a₁, a₂} j = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      [rw [Order.blockSup_singleton]; rw [Order.blockSup_singleton]; rw [Order.blockSup_def]] <;>
      rw [Finset.sum_filter, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three] <;>
      (try rw [Finset.sup_insert, Finset.sup_singleton]) <;> fin_cases j <;> simp [a₁, a₂, cePart]
  have hU : dimPolyU ℚ cePart 1 ceG = ceCh 0 0 - ceCh 0 1 - ceCh 1 1 + ceCh 1 2 := by
    rw [dimPolyU_def, Fin.sum_univ_one, componentGen_ceG, ceG_def,
      sum_powerset_pair_ie ceG₁_ne_ceG₂, ← ceG_def]
    simp only [ceProd_eq, shiftBound_empty, (shiftBound_ceG_cases _).1,
      (shiftBound_ceG_cases _).2.1, (shiftBound_ceG_cases _).2.2, Fin.isValue,
      show ((1 : Fin 2) = 0) ↔ False by decide, ite_true, ite_false]
  have hV : dimPolyV ℚ cePart 1 ceG = ceCh 0 0 - ceCh 0 1 - ceCh 1 0 + ceCh 1 1 := by
    rw [dimPolyV_def, Fin.sum_univ_one, hobs, Order.dimensionPolyIE_def,
      sum_powerset_pair_ie ha₁₂]
    simp only [blockCard_sumElim, ceProd_eq, Order.blockSup_empty, (hbs _).1, (hbs _).2.1,
      (hbs _).2.2, Fin.isValue, show ((1 : Fin 2) = 0) ↔ False by decide, ite_true, ite_false]
  rw [dimPolyVPrime_def, hU, hV]
  simp only [ceCh, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero]
  rw [X_add_sub_eq 1 4 1 3 (by norm_num), X_add_sub_eq 1 4 2 2 (by norm_num),
    X_add_sub_eq 0 2 1 1 (by norm_num)]
  linear_combination Ring.choose (MvPolynomial.X 0 + 1) 2 * (pascal_fin2 1 3 4 3 (by norm_num) -
    pascal_fin2 1 2 3 3 (by norm_num) + pascal_fin2 1 2 3 2 (by norm_num))

private lemma levinPhi_ceG₁_one : levinPhi ℚ cePart ceG₁_ne_zero {1} =
    Ring.choose (MvPolynomial.X 0 + 1) 2 * Ring.choose (MvPolynomial.X 1 + 3) 3 := by
  rw [levinPhi_def, Fin.prod_univ_two]; dsimp only
  rw [ite_eq_right_iff.mpr (by decide), ite_eq_left_iff.mpr (fun h ↦ absurd (by simp) h),
    blockCard_cePart 0, blockCard_cePart 1, leader_ceG₁, leader_ceG₁]
  simp only [termBlockOrder_apply, ceX, monBlockOrder_single_X, Fin.isValue,
    show ((1 : Fin 2) = 0) ↔ False by decide, show ((0 : Fin 2) = 1) ↔ False by decide,
    ite_true, ite_false, show cePart 0 = 0 by rfl, show cePart 1 = 1 by rfl,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero,
    show (2 * 1 : ℕ) = 2 by decide, show (2 * 2 : ℕ) = 4 by decide]
  rw [X_add_sub_eq 1 4 1 3 (by norm_num), X_add_sub_eq 0 2 1 1 (by norm_num),
    pascal_fin2 1 3 4 3 (by norm_num)]
private lemma levinPhi_ceG₂_nonempty (S : Finset (Fin 2)) (hS : S.Nonempty) :
    levinPhi ℚ cePart ceG₂_ne_zero S = 0 := by
  rw [levinPhi_def]; obtain ⟨j, hj⟩ := hS; refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  dsimp only; rw [ite_eq_left_iff.mpr (absurd hj ·), leader_ceG₂ 0, leader_ceG₂ j, sub_self]
private lemma sum_ceG_nonempty (f : ∀ g : FreeWeyl ℚ (Fin 3) 1, g ≠ 0 → Finset (Fin 2) →
    MvPolynomial (Fin 2) ℚ) : (by classical exact (∑ g ∈ ceG, if hg : g ≠ 0 then
    ∑ S ∈ (Finset.univ.erase (0 : Fin 2)).powerset.filter Finset.Nonempty, f g hg S else 0)) =
    f ceG₁ ceG₁_ne_zero {1} + f ceG₂ ceG₂_ne_zero {1} := by
  classical rw [ceG_def, Finset.sum_insert (Finset.notMem_singleton.mpr ceG₁_ne_ceG₂),
    Finset.sum_singleton, dite_eq_left ceG₁_ne_zero, dite_eq_left ceG₂_ne_zero,
    show (Finset.univ.erase (0 : Fin 2)).powerset.filter Finset.Nonempty = {{1}} by decide,
    Finset.sum_singleton, Finset.sum_singleton]

/-- Exact closed form of `levinSingleSum` for the counterexample:
`choose (X 0 + 1) 2 * choose (X 1 + 3) 3`. -/
theorem levinSingleSum_ceG_eq : levinSingleSum ℚ cePart ceG =
    Ring.choose (MvPolynomial.X 0 + 1) 2 * Ring.choose (MvPolynomial.X 1 + 3) 3 := by
  rw [levinSingleSum_def, sum_ceG_nonempty (fun _ hg S ↦ levinPhi ℚ cePart hg S),
    levinPhi_ceG₁_one, levinPhi_ceG₂_nonempty {1} (Finset.singleton_nonempty 1), add_zero]

private lemma eval_fin2_choose (j : Fin 2) (a k : ℕ) (r : Fin 2 → ℕ) :
    MvPolynomial.eval (Nat.cast ∘ r) (Ring.choose (MvPolynomial.X j +
      (a : MvPolynomial (Fin 2) ℚ)) k) = (((r j + a).choose k : ℕ) : ℚ) := by
  rw [Ring.map_choose, map_add, MvPolynomial.eval_X, map_natCast, Function.comp_apply,
    show (r j : ℚ) + a = ((r j + a : ℕ) : ℚ) by push_cast; rfl, Ring.choose_natCast]

/-- Explicit evaluation discrepancies between `dimPolyVPrime` and `levinSingleSum` at `![1, 1]`,
`![1, 2]`, and `![2, 1]`. -/
theorem ceG_eval_mismatch :
    (MvPolynomial.eval (Nat.cast ∘ (![1, 1] : Fin 2 → ℕ)) (dimPolyVPrime ℚ cePart 1 ceG) = 3 ∧
      MvPolynomial.eval (Nat.cast ∘ (![1, 1] : Fin 2 → ℕ)) (levinSingleSum ℚ cePart ceG) = 4) ∧
    (MvPolynomial.eval (Nat.cast ∘ (![1, 2] : Fin 2 → ℕ)) (dimPolyVPrime ℚ cePart 1 ceG) = 6 ∧
      MvPolynomial.eval (Nat.cast ∘ (![1, 2] : Fin 2 → ℕ)) (levinSingleSum ℚ cePart ceG) = 10) ∧
    (MvPolynomial.eval (Nat.cast ∘ (![2, 1] : Fin 2 → ℕ)) (dimPolyVPrime ℚ cePart 1 ceG) = 9 ∧
      MvPolynomial.eval (Nat.cast ∘ (![2, 1] : Fin 2 → ℕ)) (levinSingleSum ℚ cePart ceG) =
        12) := by
  rw [dimPolyVPrime_ceG_eq, levinSingleSum_ceG_eq]
  simp only [map_mul, show (1 : MvPolynomial (Fin 2) ℚ) = ((1 : ℕ) : MvPolynomial (Fin 2) ℚ) from
      rfl, show (2 : MvPolynomial (Fin 2) ℚ) = ((2 : ℕ) : MvPolynomial (Fin 2) ℚ) from rfl,
    show (3 : MvPolynomial (Fin 2) ℚ) = ((3 : ℕ) : MvPolynomial (Fin 2) ℚ) from rfl,
    eval_fin2_choose]
  norm_num [show Nat.choose 3 2 = 3 by decide, show Nat.choose 4 2 = 6 by decide,
    show Nat.choose 4 3 = 4 by decide, show Nat.choose 5 3 = 10 by decide]

private lemma totalDegree_fin2_choose_mul (a b k l : ℕ) :
    (Ring.choose (MvPolynomial.X (0 : Fin 2) + (a : MvPolynomial (Fin 2) ℚ)) k *
      Ring.choose (MvPolynomial.X 1 + (b : MvPolynomial (Fin 2) ℚ)) l).totalDegree = k + l := by
  let P : MvPolynomial (Fin 2) ℚ := Ring.choose (MvPolynomial.X 0 +
    (a : MvPolynomial (Fin 2) ℚ)) k * Ring.choose (MvPolynomial.X 1 +
      (b : MvPolynomial (Fin 2) ℚ)) l
  have hpoly (c n : ℕ) : (Ring.choose (Polynomial.X + (c : Polynomial ℚ)) n).natDegree = n ∧
      Ring.choose (Polynomial.X + (c : Polynomial ℚ)) n ≠ 0 := by
    have heq := ringChoose_add_C_eq_prod Polynomial.X (Polynomial.C (c : ℚ)) n
    simp_rw [← map_natCast Polynomial.C, ← map_sub Polynomial.C] at heq
    have hm : ∀ t ∈ Finset.range n, (Polynomial.X + Polynomial.C ((c : ℚ) - t)).Monic :=
      fun _ _ ↦ Polynomial.monic_X_add_C _
    have hinv : (n.factorial : ℚ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    rw [← Polynomial.C_eq_natCast, heq, Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul hinv,
      Polynomial.natDegree_prod_of_monic _ _ hm]
    exact ⟨by simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_range,
        smul_eq_mul, mul_one], mul_ne_zero (Polynomial.C_ne_zero.mpr hinv)
      (Polynomial.monic_prod_of_monic _ _ hm).ne_zero⟩
  rw [← MvPolynomial.totalDegree_eval_diag_eq_of_eventually_mono P ⟨0, fun r s _ hrs ↦
    ⟨by simp only [P, map_mul, eval_fin2_choose]; positivity, by
      simp only [P, map_mul, eval_fin2_choose, ← Nat.cast_mul]; exact Nat.cast_le.mpr
        (Nat.mul_le_mul (Nat.choose_le_choose _ (Nat.add_le_add_right (hrs 0) a))
          (Nat.choose_le_choose _ (Nat.add_le_add_right (hrs 1) b)))⟩⟩]
  dsimp only [P]; rw [map_mul, Ring.map_choose, Ring.map_choose, map_add, map_add,
    MvPolynomial.aeval_X, MvPolynomial.aeval_X, map_natCast, map_natCast,
    Polynomial.natDegree_mul (hpoly a k).2 (hpoly b l).2, (hpoly a k).1, (hpoly b l).1]

/-- Exact total degree mismatch: `dimPolyVPrime` has total degree `4` whereas `levinSingleSum` has
total degree `5`. -/
theorem ceG_totalDegree_mismatch :
    (dimPolyVPrime ℚ cePart 1 ceG).totalDegree = 4 ∧
      (levinSingleSum ℚ cePart ceG).totalDegree = 5 := by
  rw [dimPolyVPrime_ceG_eq, levinSingleSum_ceG_eq]
  exact ⟨by simpa using totalDegree_fin2_choose_mul 1 2 2 2,
    by simpa using totalDegree_fin2_choose_mul 1 3 2 3⟩

/-- Non-representability: no `ℚ`-linear combination whatsoever of the polynomials `levinPhi`
(`main.tex:490–491`) equals `dimPolyVPrime ℚ cePart 1 ceG`. -/
theorem not_exists_linear_comb_levinPhi (c : FreeWeyl ℚ (Fin 3) 1 → Finset (Fin 2) → ℚ) :
    dimPolyVPrime ℚ cePart 1 ceG ≠ (by classical exact (∑ g ∈ ceG, if hg : g ≠ 0 then
      ∑ S ∈ (Finset.univ.erase (0 : Fin 2)).powerset.filter Finset.Nonempty,
        c g S • levinPhi ℚ cePart hg S else 0)) := by
  intro heq
  rw [sum_ceG_nonempty (fun g hg S ↦ c g S • levinPhi ℚ cePart hg S), levinPhi_ceG₁_one,
    levinPhi_ceG₂_nonempty {1} (Finset.singleton_nonempty 1), smul_zero, add_zero,
    ← levinSingleSum_ceG_eq] at heq
  have he1 := congrArg (MvPolynomial.eval (Nat.cast ∘ (![1, 1] : Fin 2 → ℕ))) heq
  have he2 := congrArg (MvPolynomial.eval (Nat.cast ∘ (![1, 2] : Fin 2 → ℕ))) heq
  simp only [MvPolynomial.smul_eval, ceG_eval_mismatch] at he1 he2; linarith

end ErratumCounterexample

end Papers.arxiv_2404_02069
