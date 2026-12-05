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

public import Papers.arxiv_2404_02069.GrobnerBasis
public import Papers.arxiv_2404_02069.DimensionCounting
public import PaperLib.AlgebraicGeometry.DModules.GoodFiltration.Equivalence
public import PaperLib.AlgebraicGeometry.DModules.Holonomic.Multiplicity

import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Multivariate Bernstein-Type Polynomials (Theorems 4.1, 4.2, Definition 4.3, Theorem 2.1)

This module formalizes the existence, degree bounds, canonical numerical expansion, and holonomicity
characterization of the multivariate Bernstein-type dimension polynomial `φ_M`, together with the
`p = 1` specialization recovering the classical univariate Bernstein polynomial `ψ_M`:

1. **Basis theorem (Theorem 4.1, `main.tex:430–450`)**: `freeWeylEval`, `stdMultiFiltBasis`, and
   `finrank_stdMultiFilt_eq_ncard_avoidingTermsU`.
2. **Existence, degree bounds, and holonomicity (Theorem 4.2 & Definition 4.3,
   `main.tex:452–514`)**: `multiDimPoly`, `multiDimPoly_unique`, `thm_4_2_i`, `thm_4_2_ii`,
   and `thm_4_2_iii`.
3. **Classical univariate Bernstein polynomial (Theorem 2.1, `main.tex:114–131`)**:
   `bernsteinPoly`, `bernsteinDim`, `bernsteinMult`, `thm_2_1_i`, `thm_2_1_ii`, `thm_2_1_iii`,
   and `isHolonomic_iff_bernsteinDim_eq`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2404_02069

open WeylAlgebra
open scoped Polynomial

section BasisTheorem

/-- Natural `WeylAlgebra K σ`-linear map `FreeWeyl K σ m →ₗ[WeylAlgebra K σ] M` sending the `i`-th
free generator `freeWeylBasis K σ m i` to `f i` (`main.tex:431–432`). -/
def freeWeylEval (K σ : Type*) {m : ℕ} [CommRing K] {M : Type*} [AddCommGroup M]
    [Module (WeylAlgebra K σ) M] (f : Fin m → M) : FreeWeyl K σ m →ₗ[WeylAlgebra K σ] M where
  toFun u := ∑ i : Fin m, u i • f i
  map_add' u v := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a u := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- Evaluation formula for `freeWeylEval`. -/
theorem freeWeylEval_apply (K σ : Type*) {m : ℕ} [CommRing K] {M : Type*} [AddCommGroup M]
    [Module (WeylAlgebra K σ) M] (f : Fin m → M) (u : FreeWeyl K σ m) :
    freeWeylEval K σ f u = ∑ i : Fin m, u i • f i := by rfl

/-- Evaluating `freeWeylEval` on a free Weyl basis element `freeWeylBasis K σ m i` returns `f i`.
-/
@[grind =] theorem freeWeylEval_freeWeylBasis (K σ : Type*) {m : ℕ} [CommRing K]
    {M : Type*} [AddCommGroup M] [Module (WeylAlgebra K σ) M] (f : Fin m → M) (i : Fin m) :
    freeWeylEval K σ f (freeWeylBasis K σ m i) = f i := by
  rw [freeWeylEval_apply, freeWeylBasis_apply]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
    (fun h ↦ absurd (Finset.mem_univ i) h), Pi.single_eq_same, one_smul]

/-- Evaluating `freeWeylEval` on a basis term `freeTermBasis K σ m u` yields
`(universalPbwBasis K σ u.1) • f u.2`. -/
@[grind =] theorem freeWeylEval_freeTermBasis (K σ : Type*) {m : ℕ} [CommRing K]
    {M : Type*} [AddCommGroup M] [Module (WeylAlgebra K σ) M] (f : Fin m → M) (u : Term σ m) :
    freeWeylEval K σ f (freeTermBasis K σ m u) = (universalPbwBasis K σ u.1) • f u.2 := by
  rw [freeTermBasis_eq_smul_freeWeylBasis, map_smul, freeWeylEval_freeWeylBasis]

/-- Surjectivity of `freeWeylEval K σ f` when `f` generates `M`. -/
theorem freeWeylEval_surjective {K σ : Type*} {m : ℕ} [CommRing K] {M : Type*} [AddCommGroup M]
    [Module (WeylAlgebra K σ) M] {f : Fin m → M}
    (hf : Submodule.span (WeylAlgebra K σ) (Set.range f) = ⊤) :
    Function.Surjective (freeWeylEval K σ f) := fun x ↦ by
  have hx : x ∈ Submodule.span (WeylAlgebra K σ) (Set.range f) := hf ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun y _ ↦ ∃ u, freeWeylEval K σ f u = y) ?_
    ⟨0, map_zero _⟩ (fun _ _ _ _ ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨u + v, by rw [map_add, hu, hv]⟩)
    (fun a _ _ ⟨u, hu⟩ ↦ ⟨a • u, by rw [map_smul, hu]⟩) hx
  rintro _ ⟨i, rfl⟩; exact ⟨freeWeylBasis K σ m i, freeWeylEval_freeWeylBasis K σ f i⟩

private lemma submodule_single_le_sum {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    {ι : Type*} (s : Finset ι) (F : ι → Submodule K M) {i : ι} (hi : i ∈ s) :
    F i ≤ ∑ j ∈ s, F j := by
  classical
  rw [← Finset.add_sum_erase s F hi, Submodule.add_eq_sup]
  exact le_sup_left

private lemma freeTermCoeff_sum {K σ : Type*} {m : ℕ} [CommRing K] {ι : Type*} (s : Finset ι)
    (g : ι → FreeWeyl K σ m) (u : Term σ m) :
    termCoeff K (∑ x ∈ s, g x) u = ∑ x ∈ s, termCoeff K (g x) u := by
  classical
  induction s using Finset.induction with
  | empty => simp [termCoeff_zero]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, termCoeff_add, ih]

private lemma freeWeylEval_freeTermBasis_mem_stdMultiFilt {K σ : Type*} {p m : ℕ} [CommRing K]
    [Fintype σ] (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M] (f : Fin m → M)
    {r : Fin p → ℕ} {u : Term σ m} (hu : u ∈ blockTerms part m r) :
    freeWeylEval K σ f (freeTermBasis K σ m u) ∈ stdMultiFilt K part f (Nat.cast ∘ r) := by
  rw [freeWeylEval_freeTermBasis, stdMultiFilt_def]
  refine submodule_single_le_sum Finset.univ _ (Finset.mem_univ u.2) ?_
  refine Submodule.mem_map.mpr ⟨universalPbwBasis K σ u.1, ?_, rfl⟩
  refine universalPbwBasis_mem_weylMultiFilt part u.1 fun j ↦ Int.ofNat_le.mpr ?_
  rw [← termBlockOrder_apply part j u]; exact mem_blockTerms_iff.mp hu j

private lemma span_freeWeylEval_blockTerms {K σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] (f : Fin m → M) (r : Fin p → ℕ) :
    Submodule.span K ((fun u ↦ freeWeylEval K σ f (freeTermBasis K σ m u)) ''
        blockTerms part m r) =
      stdMultiFilt K part f (Nat.cast ∘ r) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact freeWeylEval_freeTermBasis_mem_stdMultiFilt part f hu
  · rw [stdMultiFilt_def]
    refine Finset.sum_induction _ (fun S : Submodule K M ↦ S ≤ Submodule.span K _)
      (fun _ _ h₁ h₂ ↦ sup_le h₁ h₂) bot_le fun i _ ↦ ?_
    rintro _ ⟨a, ha, rfl⟩
    change a • f i ∈ Submodule.span K _
    have ha' : a ∈ weylMultiFilt K part (fun j ↦ (r j : ℤ)) := ha
    rw [weylMultiFilt_of_nonneg K part (fun j ↦ Int.natCast_nonneg (r j))] at ha'
    refine Submodule.span_induction (p := fun w _ ↦ w • f i ∈ Submodule.span K _) ?_
      (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [add_smul]; exact add_mem h₁ h₂)
      (fun c _ _ hw ↦ by rw [smul_assoc]; exact Submodule.smul_mem _ c hw) ha'
    rintro _ ⟨θ, hθ, rfl⟩
    refine Submodule.subset_span ⟨(θ, i), mem_blockTerms_iff.mpr fun j ↦ ?_,
      freeWeylEval_freeTermBasis K σ f (θ, i)⟩
    have hθ' := mem_blockMonomials_iff.mp hθ j; simp only [Int.toNat_natCast] at hθ'
    simpa only [termBlockOrder_apply] using hθ'

/-- **Theorem 4.1 (linear independence, `main.tex:440–442`)**: images under `freeWeylEval K σ f`
of terms in `avoidingTermsU K part m G r` are `K`-linearly independent whenever `G` is a generalized
Gröbner basis of `LinearMap.ker (freeWeylEval K σ f)`. -/
theorem linearIndependent_freeWeylEval_avoidingTermsU {K σ : Type*} {p m : ℕ} [CommRing K]
    [Fintype σ] [LinearOrder σ] [NeZero p] (part : σ → Fin p) {M : Type*} [AddCommGroup M]
    [Module K M] [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    (f : Fin m → M) {G : Finset (FreeWeyl K σ m)}
    (hG : IsMultiGrobnerBasis K part (LinearMap.ker (freeWeylEval K σ f)) G) (r : Fin p → ℕ) :
    LinearIndependent K (fun u : avoidingTermsU K part m G r ↦
      freeWeylEval K σ f (freeTermBasis K σ m u.1)) := by
  classical
  refine linearIndependent_iff'.mpr fun S c hsum u huS ↦ ?_
  let h : FreeWeyl K σ m := ∑ v ∈ S, c v • freeTermBasis K σ m v.1
  have hker : h ∈ LinearMap.ker (freeWeylEval K σ f) := by
    rw [LinearMap.mem_ker, map_sum]
    simpa [h, LinearMap.map_smul_of_tower] using hsum
  have hsupp_sub : ∀ w ∈ termSupport K h, w ∈ avoidingTermsU K part m G r :=
    termSupport_subset_of_mem_span_freeTermBasis (Submodule.sum_mem _ fun v _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨v.1, v.2, rfl⟩))
  have hred : IsMultiReducedSet K part 0 (Finset.univ.erase 0) h (G : Set _) := by
    rw [isMultiReducedSet_iff]; intro g hgG
    rw [isMultiReducedFor_iff]; intro hg hh w hw hdiv
    obtain ⟨_, hred⟩ := (mem_avoidingTermsU_iff K).mp (hsupp_sub w hw)
    obtain ⟨j, hj0, hjgt⟩ := hred g (Finset.mem_coe.mp hgG) hg hdiv
    refine ⟨j, Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩, ?_⟩
    have hle := mem_blockTerms_iff.mp (avoidingTermsU_subset_blockTerms K part m G r
      (hsupp_sub (leader K part j hh) (leader_mem_termSupport part j hh))) j
    omega
  have hh0 : h = 0 := prop_3_6_ii hG hker hred
  have hcoeff := congrArg (fun z ↦ termCoeff K z u.1) hh0
  rw [termCoeff_zero, freeTermCoeff_sum, Finset.sum_eq_single u (fun v _ hvu ↦ by
      rw [termCoeff_smul, termCoeff_freeTermBasis]
      split_ifs with h
      · exact absurd (Subtype.ext h) hvu
      · exact mul_zero _)
    (fun h ↦ absurd huS h), termCoeff_smul, termCoeff_freeTermBasis_self, mul_one] at hcoeff
  exact hcoeff

/-- **Theorem 4.1 (generation, `main.tex:444–449`)**: images under `freeWeylEval K σ f` of terms
in `avoidingTermsU K part m G r` span `stdMultiFilt K part f (Nat.cast ∘ r)` over `K`. -/
theorem span_freeWeylEval_avoidingTermsU {K σ : Type*} {p m : ℕ} [Field K] [Fintype σ]
    [LinearOrder σ] [NeZero p] (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M] (f : Fin m → M)
    {G : Finset (FreeWeyl K σ m)}
    (hG : IsMultiGrobnerBasis K part (LinearMap.ker (freeWeylEval K σ f)) G) (r : Fin p → ℕ) :
    Submodule.span K (Set.range fun u : avoidingTermsU K part m G r ↦
        freeWeylEval K σ f (freeTermBasis K σ m u.1)) =
      stdMultiFilt K part f (Nat.cast ∘ r) := by
  classical
  let T := Submodule.span K (Set.range fun u : avoidingTermsU K part m G r ↦
    freeWeylEval K σ f (freeTermBasis K σ m u.1))
  rw [← span_freeWeylEval_blockTerms part f r]
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨u, rfl⟩; exact ⟨u.1, avoidingTermsU_subset_blockTerms K part m G r u.2, rfl⟩
  · suffices hwf : ∀ u : Term σ m, u ∈ blockTerms part m r →
        freeWeylEval K σ f (freeTermBasis K σ m u) ∈ T by
      rintro _ ⟨u, hu, rfl⟩; exact hwf u hu
    intro u
    induction u using (wellFoundedLT_termLT (m := m) part 0).induction with
    | h u ih =>
      intro hu
      by_cases huU : u ∈ avoidingTermsU K part m G r
      · exact Submodule.subset_span ⟨⟨u, huU⟩, rfl⟩
      · have hnot := (mem_avoidingTermsU_iff K).not.mp huU
        rw [not_and_or] at hnot
        have hex := hnot.resolve_left (not_not.mpr hu); push Not at hex
        obtain ⟨g, hgG, hg0, hdiv, hord⟩ := hex
        let θ := termQuo u (leader K part 0 hg0)
        let P : FreeWeyl K σ m :=
          (leadingCoeff K part 0 hg0)⁻¹ • ((universalPbwBasis K σ θ) • g)
        have hP_ker : freeWeylEval K σ f P = 0 := by
          have hgker : g ∈ LinearMap.ker (freeWeylEval K σ f) :=
            ((isMultiGrobnerBasis_iff K part _ G).mp hG).1 (Finset.mem_coe.mpr hgG)
          rw [LinearMap.mem_ker] at hgker
          dsimp only [P]
          rw [LinearMap.map_smul_of_tower, map_smul, hgker, smul_zero, smul_zero]
        have hcoeff_u : termCoeff K P u = 1 := by
          dsimp only [P]
          rw [termCoeff_smul, show u = termMulMon θ (leader K part 0 hg0) from
              (termMulMon_termQuo hdiv).symm,
            termCoeff_pbwBasis_smul_leader,
            inv_mul_cancel₀ (leadingCoeff_ne_zero K part 0 hg0)]
        let R : FreeWeyl K σ m := freeTermBasis K σ m u - P
        have hR_eq : freeWeylEval K σ f (freeTermBasis K σ m u) = freeWeylEval K σ f R := by
          dsimp only [R]; rw [map_sub, hP_ker, sub_zero]
        rw [hR_eq, ← sum_termSupport K R, map_sum]
        refine Submodule.sum_mem _ fun v hv ↦ ?_
        rw [LinearMap.map_smul_of_tower]
        refine Submodule.smul_mem _ _ (ih v ?_ ?_)
        · have hne : v ≠ u := by
            intro hvu; subst hvu
            apply (mem_termSupport_iff K).mp hv
            rw [termCoeff_sub, termCoeff_freeTermBasis_self, hcoeff_u, sub_self]
          rcases mem_termSupport_sub_subset K hv with hvu | hvP
          · exfalso; apply hne; rwa [termSupport_freeTermBasis, Finset.mem_singleton] at hvu
          · have hvP' := termSupport_smul_subset K _ _ hvP
            rcases (termSupport_pbwBasis_smul_bound part 0 θ hg0 v hvP').1 with hlt | heq
            · rwa [← termMulMon_termQuo hdiv]
            · exact absurd (heq.trans (termMulMon_termQuo hdiv)) hne
        · rcases mem_termSupport_sub_subset K hv with hvu | hvP
          · rw [termSupport_freeTermBasis, Finset.mem_singleton] at hvu; exact hvu ▸ hu
          · have hvP' := termSupport_smul_subset K _ _ hvP
            refine mem_blockTerms_iff.mpr fun j ↦ ?_
            have hbd := (termSupport_pbwBasis_smul_bound part 0 θ hg0 v hvP').2 j
            rcases eq_or_ne j 0 with rfl | hj0
            · dsimp only [θ] at hbd
              have hq := termBlockOrder_termQuo part 0 hdiv
              have hu0 := mem_blockTerms_iff.mp hu 0
              omega
            · exact hbd.trans (hord j hj0)

/-- **Theorem 4.1 (`main.tex:436`, basis construction)**: when `G` is a generalized Gröbner
basis of `LinearMap.ker (freeWeylEval K σ f)`, the images of `avoidingTermsU K part m G r` under
`freeWeylEval K σ f` form a `K`-vector space basis of `stdMultiFilt K part f (Nat.cast ∘ r)`. -/
noncomputable def stdMultiFiltBasis {K σ : Type*} {p m : ℕ} [Field K] [Fintype σ] [LinearOrder σ]
    [NeZero p] (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M] (f : Fin m → M)
    {G : Finset (FreeWeyl K σ m)}
    (hG : IsMultiGrobnerBasis K part (LinearMap.ker (freeWeylEval K σ f)) G) (r : Fin p → ℕ) :
    Module.Basis (avoidingTermsU K part m G r) K (stdMultiFilt K part f (Nat.cast ∘ r)) :=
  let v : avoidingTermsU K part m G r → stdMultiFilt K part f (Nat.cast ∘ r) := fun u ↦
    ⟨freeWeylEval K σ f (freeTermBasis K σ m u.1),
      freeWeylEval_freeTermBasis_mem_stdMultiFilt part f
        (avoidingTermsU_subset_blockTerms K part m G r u.2)⟩
  Module.Basis.mk (v := v)
    (LinearIndependent.of_comp (stdMultiFilt K part f (Nat.cast ∘ r)).subtype
      (linearIndependent_freeWeylEval_avoidingTermsU part f hG r))
    (fun ⟨x, hx⟩ _ ↦ by
      have hx' : x ∈ Submodule.span K (Set.range fun u : avoidingTermsU K part m G r ↦
          freeWeylEval K σ f (freeTermBasis K σ m u.1)) := by
        rw [span_freeWeylEval_avoidingTermsU part f hG r]; exact hx
      refine Submodule.span_induction (p := fun y hy ↦ (⟨y, (span_freeWeylEval_avoidingTermsU
        part f hG r ▸ hy : y ∈ stdMultiFilt K part f (Nat.cast ∘ r))⟩ :
        stdMultiFilt K part f (Nat.cast ∘ r)) ∈ Submodule.span K (Set.range v))
        ?_ (Submodule.zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _)
        (fun c _ _ ↦ Submodule.smul_mem _ c) hx'
      rintro _ ⟨u, rfl⟩; exact Submodule.subset_span ⟨u, rfl⟩)

/-- **Theorem 4.1 (`main.tex:430–450`)**: `finrank K (stdMultiFilt K part f (Nat.cast ∘ r))`
equals `(avoidingTermsU K part m G r).ncard`. -/
theorem finrank_stdMultiFilt_eq_ncard_avoidingTermsU {K σ : Type*} {p m : ℕ} [Field K]
    [Fintype σ] [LinearOrder σ] [NeZero p] (part : σ → Fin p) {M : Type*} [AddCommGroup M]
    [Module K M] [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    (f : Fin m → M) {G : Finset (FreeWeyl K σ m)}
    (hG : IsMultiGrobnerBasis K part (LinearMap.ker (freeWeylEval K σ f)) G) (r : Fin p → ℕ) :
    Module.finrank K (stdMultiFilt K part f (Nat.cast ∘ r)) =
      (avoidingTermsU K part m G r).ncard := by
  let _ : Fintype (avoidingTermsU K part m G r) :=
    (finite_avoidingTermsU K part m G r).fintype
  rw [Module.finrank_eq_card_basis (stdMultiFiltBasis part f hG r), ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]

end BasisTheorem

section DimensionPolynomialTheorem

/-- **Definition 4.3 (`main.tex:512–514`)**: the multivariate Bernstein-type dimension polynomial
`φ_M` of a `WeylAlgebra K σ`-module `M` relative to a partition `part : σ → Fin p` and a finite
system of generators `f : Fin m → M`. -/
noncomputable def multiDimPoly (K : Type*) {σ : Type*} {p m : ℕ} [Field K] [Fintype σ] [NeZero p]
    (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module (WeylAlgebra K σ) M]
    (f : Fin m → M) : MvPolynomial (Fin p) ℚ :=
  let lo0 : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  let G := @Classical.choose _ _ (@exists_isMultiGrobnerBasis K σ p m _ _ lo0 _ part
    (LinearMap.ker (freeWeylEval K σ f)))
  @dimPolyU K σ p _ _ lo0 _ part m G

private lemma dimPolyU_eq_dimPolyU_of_lo {K σ : Type*} {p m : ℕ} [Field K] [Fintype σ] [NeZero p]
    (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] (f : Fin m → M) (lo₁ lo₂ : LinearOrder σ)
    {G₁ G₂ : Finset (FreeWeyl K σ m)}
    (hG₁ : @IsMultiGrobnerBasis K σ p m _ _ lo₁ _ part (LinearMap.ker (freeWeylEval K σ f)) G₁)
    (hG₂ : @IsMultiGrobnerBasis K σ p m _ _ lo₂ _ part (LinearMap.ker (freeWeylEval K σ f)) G₂) :
    @dimPolyU K σ p _ _ lo₁ _ part m G₁ = @dimPolyU K σ p _ _ lo₂ _ part m G₂ := by
  obtain ⟨r1, hr1⟩ := @exists_forall_ge_ncard_avoidingTermsU_eq_eval K σ p _ _ lo₁ _ part m G₁
  obtain ⟨r2, hr2⟩ := @exists_forall_ge_ncard_avoidingTermsU_eq_eval K σ p _ _ lo₂ _ part m G₂
  refine Order.eq_of_forall_ge_eval_natCast_eq (s := r1 ⊔ r2) fun r hr ↦ ?_
  have h1 : MvPolynomial.eval (Nat.cast ∘ r) (@dimPolyU K σ p _ _ lo₁ _ part m G₁) =
      ((@avoidingTermsU K σ p _ _ lo₁ _ part m G₁ r).ncard : ℚ) :=
    (hr1 r (le_sup_left.trans hr)).symm
  have h2 : ((@avoidingTermsU K σ p _ _ lo₁ _ part m G₁ r).ncard : ℚ) =
      (Module.finrank K (stdMultiFilt K part f (Nat.cast ∘ r)) : ℚ) :=
    congrArg Nat.cast (@finrank_stdMultiFilt_eq_ncard_avoidingTermsU K σ p m _ _ lo₁ _ part M _ _
      _ _ f G₁ hG₁ r).symm
  have h3 : (Module.finrank K (stdMultiFilt K part f (Nat.cast ∘ r)) : ℚ) =
      ((@avoidingTermsU K σ p _ _ lo₂ _ part m G₂ r).ncard : ℚ) :=
    congrArg Nat.cast (@finrank_stdMultiFilt_eq_ncard_avoidingTermsU K σ p m _ _ lo₂ _ part M _ _
      _ _ f G₂ hG₂ r)
  have h4 : ((@avoidingTermsU K σ p _ _ lo₂ _ part m G₂ r).ncard : ℚ) =
      MvPolynomial.eval (Nat.cast ∘ r) (@dimPolyU K σ p _ _ lo₂ _ part m G₂) :=
    hr2 r (le_sup_right.trans hr)
  exact h1.trans (h2.trans (h3.trans h4))

private lemma multiDimPoly_eq_dimPolyU_aux {K σ : Type*} {p m : ℕ} [Field K] [Fintype σ]
    [NeZero p] (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M] (f : Fin m → M)
    [lo : LinearOrder σ] {G : Finset (FreeWeyl K σ m)}
    (hG : IsMultiGrobnerBasis K part (LinearMap.ker (freeWeylEval K σ f)) G) :
    dimPolyU K part m G = multiDimPoly K part f :=
  dimPolyU_eq_dimPolyU_of_lo part f lo
    (LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective) hG
    (@Classical.choose_spec _ _ (@exists_isMultiGrobnerBasis K σ p m _ _
      (LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective) _ part
      (LinearMap.ker (freeWeylEval K σ f))))

/-- Agreement of `multiDimPoly K part f` with `dimPolyU K part m G` for any `[LinearOrder σ]` and
any generalized Gröbner basis `G` of `LinearMap.ker (freeWeylEval K σ f)`. -/
theorem multiDimPoly_eq_dimPolyU {K σ : Type*} {p m : ℕ} [Field K] [Fintype σ] [LinearOrder σ]
    [NeZero p] (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M] (f : Fin m → M)
    {G : Finset (FreeWeyl K σ m)}
    (hG : IsMultiGrobnerBasis K part (LinearMap.ker (freeWeylEval K σ f)) G) :
    multiDimPoly K part f = dimPolyU K part m G :=
  (multiDimPoly_eq_dimPolyU_aux part f hG).symm

/-- Uniqueness of `multiDimPoly K part f`: any polynomial in `MvPolynomial (Fin p) ℚ` agreeing
with `finrank K (stdMultiFilt K part f (Nat.cast ∘ r))` on a cone `s ≤ r` equals
`multiDimPoly K part f`. -/
theorem multiDimPoly_unique {K σ : Type*} {p m : ℕ} [Field K] [Fintype σ] [NeZero p]
    (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] (f : Fin m → M) {Q : MvPolynomial (Fin p) ℚ}
    {s : Fin p → ℕ}
    (hQ : ∀ r : Fin p → ℕ, s ≤ r →
      (Module.finrank K (stdMultiFilt K part f (Nat.cast ∘ r)) : ℚ) =
        MvPolynomial.eval (Nat.cast ∘ r) Q) :
    Q = multiDimPoly K part f := by
  let _ : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  let G := Classical.choose (exists_isMultiGrobnerBasis K part (LinearMap.ker (freeWeylEval K σ f)))
  have hG : IsMultiGrobnerBasis K part (LinearMap.ker (freeWeylEval K σ f)) G :=
    Classical.choose_spec (exists_isMultiGrobnerBasis K part (LinearMap.ker (freeWeylEval K σ f)))
  obtain ⟨r₀, hr₀⟩ := exists_forall_ge_ncard_avoidingTermsU_eq_eval K part m G
  refine Order.eq_of_forall_ge_eval_natCast_eq (s := s ⊔ r₀) fun r hr ↦ ?_
  rw [multiDimPoly_eq_dimPolyU part f hG, ← hr₀ r (le_sup_right.trans hr),
    ← finrank_stdMultiFilt_eq_ncard_avoidingTermsU part f hG r, hQ r (le_sup_left.trans hr)]

/-- `multiDimPoly K part f` is a multivariate numerical polynomial. -/
theorem isNumericalPoly_multiDimPoly (K : Type*) {σ : Type*} {p m : ℕ} [Field K] [Fintype σ]
    [NeZero p] (part : σ → Fin p) {M : Type*} [AddCommGroup M]
    [Module (WeylAlgebra K σ) M] (f : Fin m → M) :
    MvPolynomial.IsNumericalPoly (multiDimPoly K part f) := by
  let lo0 : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  exact @isNumericalPoly_dimPolyU K σ p _ _ lo0 _ part m _

/-- **Theorem 4.2(i) (`main.tex:457`)**: for all sufficiently large `r : Fin p → ℤ`,
`(Module.finrank K (stdMultiFilt K part f r) : ℚ) =
  MvPolynomial.eval (Int.cast ∘ r) (multiDimPoly K part f)`. -/
theorem thm_4_2_i {K σ : Type*} {p m : ℕ} [Field K] [Fintype σ] [NeZero p]
    (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] (f : Fin m → M) :
    ∃ r₀ : Fin p → ℤ, ∀ r : Fin p → ℤ, r₀ ≤ r →
      (Module.finrank K (stdMultiFilt K part f r) : ℚ) =
        MvPolynomial.eval (Int.cast ∘ r) (multiDimPoly K part f) := by
  let _ : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  let G := Classical.choose (exists_isMultiGrobnerBasis K part (LinearMap.ker (freeWeylEval K σ f)))
  have hG : IsMultiGrobnerBasis K part (LinearMap.ker (freeWeylEval K σ f)) G :=
    Classical.choose_spec (exists_isMultiGrobnerBasis K part (LinearMap.ker (freeWeylEval K σ f)))
  obtain ⟨r₀, hr₀⟩ := exists_forall_ge_ncard_avoidingTermsU_eq_eval K part m G
  refine ⟨Nat.cast ∘ r₀, fun r hr ↦ ?_⟩
  have hrnn : 0 ≤ r := fun j ↦ (Int.natCast_nonneg (r₀ j)).trans (hr j)
  let rN : Fin p → ℕ := fun j ↦ (r j).toNat
  have hr_eq : r = Nat.cast ∘ rN := funext fun j ↦ (Int.toNat_of_nonneg (hrnn j)).symm
  have hrN_ge : r₀ ≤ rN := fun j ↦ Int.ofNat_le.mp (by
    have hj := hr j; rw [hr_eq, Function.comp_apply] at hj; exact hj)
  rw [hr_eq, finrank_stdMultiFilt_eq_ncard_avoidingTermsU part f hG rN,
    multiDimPoly_eq_dimPolyU part f hG]
  exact hr₀ rN hrN_ge

private lemma stdMultiFilt_mono {K σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] (f : Fin m → M) {r s : Fin p → ℤ} (hrs : r ≤ s) :
    stdMultiFilt K part f r ≤ stdMultiFilt K part f s := by
  rw [stdMultiFilt_def, stdMultiFilt_def]
  exact Finset.sum_le_sum fun i _ ↦ Submodule.map_mono (weylMultiFilt_mono hrs)

/-- Every step `stdMultiFilt K part f r` is finite-dimensional over `K`. -/
lemma finite_stdMultiFilt {K σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ] (part : σ → Fin p)
    {M : Type*} [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] (f : Fin m → M) (r : Fin p → ℤ) :
    Module.Finite K (stdMultiFilt K part f r) := by
  rw [stdMultiFilt_def]
  refine Finset.sum_induction _ (fun S : Submodule K M ↦ Module.Finite K S)
    (fun _ _ h₁ h₂ ↦ by rw [Submodule.add_eq_sup]; exact Submodule.finite_sup _ _)
    (by rw [Submodule.zero_eq_bot]; infer_instance) fun i _ ↦ Module.Finite.map _ _

private lemma eval_intCast_natCast {p : ℕ} (P : MvPolynomial (Fin p) ℚ) (r : Fin p → ℕ) :
    MvPolynomial.eval (Int.cast ∘ (Nat.cast ∘ r)) P = MvPolynomial.eval (Nat.cast ∘ r) P :=
  congrArg (fun x ↦ MvPolynomial.eval x P) (funext fun _ ↦ by simp)

/-- Eventual nonnegativity and coordinatewise monotonicity of `multiDimPoly K part f` on
`Fin p → ℕ`. -/
theorem multiDimPoly_eventually_nonneg_mono {K σ : Type*} {p m : ℕ} [Field K] [Fintype σ]
    [NeZero p] (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M] (f : Fin m → M) :
    ∃ r₀ : Fin p → ℕ, ∀ r s : Fin p → ℕ, r₀ ≤ r → r ≤ s →
      0 ≤ MvPolynomial.eval (Nat.cast ∘ r) (multiDimPoly K part f) ∧
        MvPolynomial.eval (Nat.cast ∘ r) (multiDimPoly K part f) ≤
          MvPolynomial.eval (Nat.cast ∘ s) (multiDimPoly K part f) := by
  obtain ⟨z₀, hz₀⟩ := thm_4_2_i (K := K) part f
  let r₀ : Fin p → ℕ := fun j ↦ (z₀ j).toNat
  refine ⟨r₀, fun r s hr hrs ↦ ?_⟩
  have hzr : z₀ ≤ Nat.cast ∘ r := fun j ↦
    (Int.self_le_toNat (z₀ j)).trans (Int.ofNat_le.mpr (hr j))
  have hzs : z₀ ≤ Nat.cast ∘ s := fun j ↦ (hzr j).trans (Int.ofNat_le.mpr (hrs j))
  rw [← eval_intCast_natCast _ r, ← eval_intCast_natCast _ s, ← hz₀ _ hzr, ← hz₀ _ hzs]
  have _ : Module.Finite K (stdMultiFilt K part f (Nat.cast ∘ s)) := finite_stdMultiFilt part f _
  refine ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Submodule.finrank_mono ?_)⟩
  exact stdMultiFilt_mono part f fun j ↦ Int.ofNat_le.mpr (hrs j)

/-- Coordinate degree upper bound `(multiDimPoly K part f).degreeOf j ≤ 2 * Order.blockCard part j`
(`main.tex:461`). -/
theorem degreeOf_multiDimPoly_le (K : Type*) {σ : Type*} {p m : ℕ} [Field K] [Fintype σ]
    [NeZero p] (part : σ → Fin p) {M : Type*} [AddCommGroup M]
    [Module (WeylAlgebra K σ) M] (f : Fin m → M) (j : Fin p) :
    (multiDimPoly K part f).degreeOf j ≤ 2 * Order.blockCard part j := by
  let lo0 : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  exact @degreeOf_dimPolyU_le K σ p _ _ lo0 _ part m _ j

/-- Total degree upper bound `(multiDimPoly K part f).totalDegree ≤ 2 * Fintype.card σ`
(`main.tex:461`). -/
theorem totalDegree_multiDimPoly_le (K : Type*) {σ : Type*} {p m : ℕ} [Field K] [Fintype σ]
    [NeZero p] (part : σ → Fin p) {M : Type*} [AddCommGroup M]
    [Module (WeylAlgebra K σ) M] (f : Fin m → M) :
    (multiDimPoly K part f).totalDegree ≤ 2 * Fintype.card σ := by
  let lo0 : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  exact @totalDegree_dimPolyU_le K σ p _ _ lo0 _ part m _

/-- **Canonical expansion in Theorem 4.2(ii) (`main.tex:462–465`)**: `multiDimPoly K part f`
expands uniquely over `Finset.Iic (fun j ↦ 2 * Order.blockCard part j)` with integer coefficients
in the shifted binomial basis. -/
theorem multiDimPoly_canonical_rep (K : Type*) {σ : Type*} {p m : ℕ} [Field K] [Fintype σ]
    [NeZero p] (part : σ → Fin p) {M : Type*} [AddCommGroup M]
    [Module (WeylAlgebra K σ) M] (f : Fin m → M) :
    ∃! a : (Fin p → ℕ) → ℤ,
      (∀ i, i ∉ Finset.Iic (fun j ↦ 2 * Order.blockCard part j) → a i = 0) ∧
      multiDimPoly K part f = ∑ i ∈ Finset.Iic (fun j ↦ 2 * Order.blockCard part j),
        (a i : ℚ) • ∏ j : Fin p,
          Ring.choose (MvPolynomial.X j + (i j : MvPolynomial (Fin p) ℚ)) (i j) :=
  (isNumericalPoly_multiDimPoly K part f).existsUnique_upperChooseProd_sum_Iic
    (degreeOf_multiDimPoly_le K part f)

private lemma ringChoose_X_add_C_props (c : ℚ) (k : ℕ) :
    (Ring.choose (Polynomial.X + Polynomial.C c) k).natDegree = k ∧
      (Ring.choose (Polynomial.X + Polynomial.C c) k).leadingCoeff = (k.factorial : ℚ)⁻¹ ∧
      0 < (Ring.choose (Polynomial.X + Polynomial.C c) k).leadingCoeff := by
  let P : Polynomial ℚ := ∏ t ∈ Finset.range k, (Polynomial.X + Polynomial.C (c - t))
  have hm : ∀ t : ℕ, (Polynomial.X + Polynomial.C (c - t)).Monic :=
    fun _ ↦ Polynomial.monic_X_add_C _
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ (fun t _ ↦ hm t)
  have hP_deg : P.natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun t _ ↦ hm t)]
    simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one]
  have hdesc_all : ∀ n : ℕ, (n.factorial : ℚ) • Ring.choose (Polynomial.X + Polynomial.C c) n =
      ∏ t ∈ Finset.range n, (Polynomial.X + Polynomial.C (c - t)) := fun n ↦ by
    rw [show (n.factorial : ℚ) • Ring.choose (Polynomial.X + Polynomial.C c) n =
        n.factorial • Ring.choose (Polynomial.X + Polynomial.C c) n by simp [Algebra.smul_def],
      ← Ring.descPochhammer_eq_factorial_smul_choose]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ]
      simp [Polynomial.smeval_X, Polynomial.smeval_natCast, add_sub_assoc]
  have hdesc : (k.factorial : ℚ) • Ring.choose (Polynomial.X + Polynomial.C c) k = P := hdesc_all k
  have hunit : IsUnit ((k.factorial : ℚ)⁻¹) :=
    isUnit_iff_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero))
  have hch : Ring.choose (Polynomial.X + Polynomial.C c) k =
      Polynomial.C ((k.factorial : ℚ)⁻¹) * P := by
    rw [← Polynomial.smul_eq_C_mul, ← hdesc,
      inv_smul_smul₀ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]
  rw [hch, Polynomial.natDegree_C_mul_of_isUnit hunit,
    Polynomial.leadingCoeff_C_mul_of_isUnit hunit, hP_deg, hP_monic.leadingCoeff, mul_one]
  exact ⟨rfl, rfl, inv_pos.mpr (Nat.cast_pos.mpr k.factorial_pos)⟩

private lemma natDegree_le_of_eventually_le {u v : Polynomial ℚ} {k₀ : ℕ}
    (hu_nn : ∀ k ≥ k₀, 0 ≤ u.eval (k : ℚ)) (hle : ∀ k ≥ k₀, u.eval (k : ℚ) ≤ v.eval (k : ℚ))
    (hu_ne : u ≠ 0) : u.natDegree ≤ v.natDegree := by
  have hu_pos : 0 < u.leadingCoeff := leadingCoeff_pos_of_eventually_nonneg hu_ne hu_nn
  by_cases hv0 : v = 0
  · exfalso
    have hev : ∀ k ≥ k₀, u.eval (k : ℚ) = 0 := fun k hk ↦
      le_antisymm (by simpa [hv0] using hle k hk) (hu_nn k hk)
    exact hu_ne (Polynomial.eq_zero_of_infinite_isRoot u (Set.Infinite.mono
      (fun y hy ↦ by rcases hy with ⟨k, rfl⟩; exact hev (k + k₀) (Nat.le_add_left k₀ k))
      (Set.infinite_range_of_injective fun a b h ↦ by
        have := Nat.cast_injective (R := ℚ) h; omega)))
  by_contra hlt; push Not at hlt
  have hdeg : v.degree < u.degree := Polynomial.degree_lt_degree hlt
  have hne : v - u ≠ 0 := sub_ne_zero.mpr fun h ↦ by subst h; exact lt_irrefl _ hdeg
  have hpos := leadingCoeff_pos_of_eventually_nonneg hne fun k hk ↦ by
    rw [Polynomial.eval_sub, sub_nonneg]; exact hle k hk
  have hlc : (v - u).leadingCoeff = -u.leadingCoeff := by
    rw [← neg_sub u v, Polynomial.leadingCoeff_neg,
      Polynomial.leadingCoeff_sub_of_degree_lt hdeg]
  linarith

private lemma natDegree_aeval_coord_le {p : ℕ} (P : MvPolynomial (Fin p) ℚ) (j : Fin p)
    (c : Fin p → ℚ) (a : ℚ) :
    (MvPolynomial.aeval (fun k ↦ if k = j then a • Polynomial.X else Polynomial.C (c k))
      P).natDegree ≤ P.degreeOf j := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, ← Polynomial.C_eq_algebraMap]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_; rw [Finsupp.prod, map_prod]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hterm : ∀ k ∈ m.support, (MvPolynomial.aeval (fun k ↦
      if k = j then a • Polynomial.X else Polynomial.C (c k))
      ((MvPolynomial.X k : MvPolynomial (Fin p) ℚ) ^ m k)).natDegree ≤
      if k = j then m j else 0 := fun k _ ↦ by
    rw [map_pow, MvPolynomial.aeval_X]
    split_ifs with hkj
    · subst hkj; refine Polynomial.natDegree_pow_le.trans ?_
      rw [Algebra.smul_def, ← Polynomial.C_eq_algebraMap]
      exact (Nat.mul_le_mul_left _ ((Polynomial.natDegree_C_mul_le _ _).trans
        (by simp))).trans_eq (mul_one _)
    · rw [← Polynomial.C_pow, Polynomial.natDegree_C]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_ite_eq']
  split_ifs with hj
  · exact MvPolynomial.monomial_le_degreeOf j hm
  · exact Nat.zero_le _

private lemma natDegree_aeval_diag_le {ι : Type*} (P : MvPolynomial ι ℚ) (a : ℚ) :
    (MvPolynomial.aeval (fun _ : ι ↦ a • (Polynomial.X : ℚ[X])) P).natDegree ≤
      P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, ← Polynomial.C_eq_algebraMap]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_; rw [Finsupp.prod, map_prod]
  refine (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans
    (by rw [← Finsupp.degree_apply]; exact MvPolynomial.le_totalDegree hm))
  rw [map_pow, MvPolynomial.aeval_X]
  refine Polynomial.natDegree_pow_le.trans ?_
  rw [Algebra.smul_def, ← Polynomial.C_eq_algebraMap]
  exact (Nat.mul_le_mul_left _ ((Polynomial.natDegree_C_mul_le _ _).trans
    (by simp))).trans_eq (mul_one _)

private lemma eval_aeval_coord_eq {p : ℕ} (P : MvPolynomial (Fin p) ℚ) (j : Fin p)
    (r₀ : Fin p → ℕ) (a t : ℕ) :
    (MvPolynomial.aeval (fun k ↦
        if k = j then ((a : ℚ) • Polynomial.X) else Polynomial.C ((a * r₀ k : ℕ) : ℚ))
      P).eval (t : ℚ) =
      MvPolynomial.eval (Nat.cast ∘ fun k ↦ if k = j then a * t else a * r₀ k) P := by
  change ((Polynomial.evalRingHom (t : ℚ)).comp (MvPolynomial.aeval (fun k ↦
    if k = j then ((a : ℚ) • Polynomial.X) else Polynomial.C ((a * r₀ k : ℕ) : ℚ))).toRingHom)
    P = MvPolynomial.eval (Nat.cast ∘ fun k ↦ if k = j then a * t else a * r₀ k) P
  congr 1; apply MvPolynomial.ringHom_ext <;> intro k
  · simp
  · simp only [RingHom.coe_comp, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, Function.comp_apply,
      MvPolynomial.aeval_X, MvPolynomial.eval_X]
    split_ifs <;> simp [Algebra.smul_def]

private lemma eval_aeval_diag_eq {ι : Type*} (P : MvPolynomial ι ℚ) (a t : ℕ) :
    (MvPolynomial.aeval (fun _ : ι ↦ (a : ℚ) • (Polynomial.X : ℚ[X])) P).eval (t : ℚ) =
      MvPolynomial.eval (Nat.cast ∘ fun _ : ι ↦ a * t) P := by
  change ((Polynomial.evalRingHom (t : ℚ)).comp (MvPolynomial.aeval (fun _ : ι ↦
    (a : ℚ) • (Polynomial.X : ℚ[X]))).toRingHom) P =
    MvPolynomial.eval (Nat.cast ∘ fun _ : ι ↦ a * t) P
  congr 1; apply MvPolynomial.ringHom_ext <;> simp [Algebra.smul_def]

/-- **Theorem 4.2(ii), coordinate degree lower bound (`main.tex:461, 495–506`)**:
`Order.blockCard part j ≤ (multiDimPoly K part f).degreeOf j` in characteristic zero when `M`
is nontrivial and generated by `f`. -/
theorem blockCard_le_degreeOf_multiDimPoly (K : Type*) {σ : Type*} {p m : ℕ} [Field K]
    [CharZero K] [Fintype σ] [NeZero p] (part : σ → Fin p) {M : Type*} [AddCommGroup M]
    [Module K M] [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    [Nontrivial M] {f : Fin m → M} (hf : Submodule.span (WeylAlgebra K σ) (Set.range f) = ⊤)
    (j : Fin p) :
    Order.blockCard part j ≤ (multiDimPoly K part f).degreeOf j := by
  obtain ⟨z₀, hz₀⟩ := thm_4_2_i (K := K) part f
  let r₀ : Fin p → ℕ := fun k ↦ (z₀ k).toNat
  let φ := multiDimPoly K part f
  let hF := (isExcellentMultiFiltration_stdMultiFilt K part hf).toIsMultiFiltration
  let hF0 := stdMultiFilt_zero_ne_bot K part hf
  let C_other : ℚ := ∏ k ∈ Finset.univ.erase j,
    (((r₀ k + 2 * Order.blockCard part k).choose (2 * Order.blockCard part k) : ℕ) : ℚ)
  have hC_pos : 0 < C_other := Finset.prod_pos fun k _ ↦ Nat.cast_pos.mpr
    (Nat.choose_pos (Nat.le_add_left _ _))
  let L : ℚ[X] := Polynomial.C C_other *
    Ring.choose (Polynomial.X + Polynomial.C ((2 * Order.blockCard part j : ℕ) : ℚ))
      (2 * Order.blockCard part j)
  obtain ⟨hdegC, _, hlcC⟩ := ringChoose_X_add_C_props ((2 * Order.blockCard part j : ℕ) : ℚ)
    (2 * Order.blockCard part j)
  have hL_deg : L.natDegree = 2 * Order.blockCard part j := by
    rw [Polynomial.natDegree_C_mul hC_pos.ne', hdegC]
  have hL_ne : L ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hC_pos.ne')
    (Polynomial.leadingCoeff_ne_zero.mp hlcC.ne')
  let R₁ : ℚ[X] := MvPolynomial.aeval
    (fun k ↦ if k = j then ((1 : ℕ) : ℚ) • Polynomial.X else Polynomial.C ((1 * r₀ k : ℕ) : ℚ))
    φ
  let R₂ : ℚ[X] := MvPolynomial.aeval
    (fun k ↦ if k = j then ((2 : ℕ) : ℚ) • Polynomial.X else Polynomial.C ((2 * r₀ k : ℕ) : ℚ))
    φ
  have hbound : ∀ t ≥ r₀ j, 0 ≤ L.eval (t : ℚ) ∧ L.eval (t : ℚ) ≤ (R₁ * R₂).eval (t : ℚ) := by
    intro t ht
    let rt : Fin p → ℕ := fun k ↦ if k = j then t else r₀ k
    have hrt : r₀ ≤ rt := fun k ↦ by dsimp [rt]; split_ifs with h <;> [exact h ▸ ht; exact le_rfl]
    have hzr₁ : z₀ ≤ Nat.cast ∘ rt := fun k ↦
      (Int.self_le_toNat (z₀ k)).trans (Int.ofNat_le.mpr (hrt k))
    have hzr₂ : z₀ ≤ Nat.cast ∘ (2 • rt) := fun k ↦
      (hzr₁ k).trans (Int.ofNat_le.mpr (by dsimp; omega))
    have _ : Module.Finite K (stdMultiFilt K part f (Nat.cast ∘ (2 • rt))) :=
      finite_stdMultiFilt part f _
    have hjoseph : (∏ k : Fin p, ((rt k + 2 * Order.blockCard part k).choose
        (2 * Order.blockCard part k) : ℚ)) ≤
        MvPolynomial.eval (Nat.cast ∘ rt) φ * MvPolynomial.eval (Nat.cast ∘ (2 • rt)) φ := by
      dsimp only [φ]
      rw [← eval_intCast_natCast _ rt, ← eval_intCast_natCast _ (2 • rt), ← hz₀ _ hzr₁,
        ← hz₀ _ hzr₂, ← Nat.cast_prod, ← Nat.cast_mul]
      exact Nat.cast_le.mpr (prod_choose_le_finrank_mul_finrank K part hF hF0 rt)
    have hL_eval : L.eval (t : ℚ) = ∏ k : Fin p,
        ((rt k + 2 * Order.blockCard part k).choose (2 * Order.blockCard part k) : ℚ) := by
      have hev_ch : (Ring.choose (Polynomial.X +
          Polynomial.C ((2 * Order.blockCard part j : ℕ) : ℚ))
          (2 * Order.blockCard part j)).eval (t : ℚ) =
          (((t + 2 * Order.blockCard part j).choose (2 * Order.blockCard part j) : ℕ) : ℚ) := by
        rw [← Polynomial.coe_evalRingHom, Ring.map_choose, map_add, Polynomial.coe_evalRingHom,
          Polynomial.eval_X, Polynomial.eval_C, show (t : ℚ) + ↑(2 * Order.blockCard part j) =
            ((t + 2 * Order.blockCard part j : ℕ) : ℚ) by push_cast; rfl, Ring.choose_natCast]
      dsimp only [L]
      rw [Polynomial.eval_mul, Polynomial.eval_C, hev_ch,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm C_other]
      congr 1
      · simp [rt]
      · refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        simp [rt, hkj]
    have hR₁_eq : R₁.eval (t : ℚ) = MvPolynomial.eval (Nat.cast ∘ rt) φ := by
      dsimp only [R₁]; rw [eval_aeval_coord_eq]
      exact congrArg (fun x ↦ MvPolynomial.eval x φ) (funext fun k ↦ by
        dsimp [rt]; split_ifs <;> simp)
    have hR₂_eq : R₂.eval (t : ℚ) = MvPolynomial.eval (Nat.cast ∘ (2 • rt)) φ := by
      dsimp only [R₂]; rw [eval_aeval_coord_eq]
      exact congrArg (fun x ↦ MvPolynomial.eval x φ) (funext fun k ↦ by
        dsimp [rt]; split_ifs <;> simp [two_mul])
    rw [hL_eval, Polynomial.eval_mul, hR₁_eq, hR₂_eq]
    exact ⟨Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _, hjoseph⟩
  have hle_deg := natDegree_le_of_eventually_le (fun t ht ↦ (hbound t ht).1)
    (fun t ht ↦ (hbound t ht).2) hL_ne
  rw [hL_deg] at hle_deg
  have hR₁_deg : R₁.natDegree ≤ φ.degreeOf j := by
    dsimp only [R₁]; exact natDegree_aeval_coord_le φ j (fun k ↦ ((1 * r₀ k : ℕ) : ℚ)) 1
  have hR₂_deg : R₂.natDegree ≤ φ.degreeOf j := by
    dsimp only [R₂]; exact natDegree_aeval_coord_le φ j (fun k ↦ ((2 * r₀ k : ℕ) : ℚ)) 2
  have hmul_deg : (R₁ * R₂).natDegree ≤ 2 * (multiDimPoly K part f).degreeOf j :=
    Polynomial.natDegree_mul_le.trans (by dsimp only [φ] at hR₁_deg hR₂_deg; omega)
  omega

/-- **Theorem 4.2(ii), total degree lower bound (`main.tex:461, 506`)**:
`Fintype.card σ ≤ (multiDimPoly K part f).totalDegree` in characteristic zero when `M` is
nontrivial and generated by `f`. -/
theorem card_le_totalDegree_multiDimPoly (K : Type*) {σ : Type*} {p m : ℕ} [Field K]
    [CharZero K] [Fintype σ] [NeZero p] (part : σ → Fin p) {M : Type*} [AddCommGroup M]
    [Module K M] [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    [Nontrivial M] {f : Fin m → M} (hf : Submodule.span (WeylAlgebra K σ) (Set.range f) = ⊤) :
    Fintype.card σ ≤ (multiDimPoly K part f).totalDegree := by
  obtain ⟨z₀, hz₀⟩ := thm_4_2_i (K := K) part f
  let r₀ : ℕ := Finset.univ.sup fun k ↦ (z₀ k).toNat
  let φ := multiDimPoly K part f
  let hF := (isExcellentMultiFiltration_stdMultiFilt K part hf).toIsMultiFiltration
  let hF0 := stdMultiFilt_zero_ne_bot K part hf
  let L : ℚ[X] := ∏ k : Fin p,
    Ring.choose (Polynomial.X + Polynomial.C ((2 * Order.blockCard part k : ℕ) : ℚ))
      (2 * Order.blockCard part k)
  have hL_deg : L.natDegree = 2 * Fintype.card σ := by
    have hprod_ne : ∀ k ∈ (Finset.univ : Finset (Fin p)),
        Ring.choose (Polynomial.X + Polynomial.C ((2 * Order.blockCard part k : ℕ) : ℚ))
          (2 * Order.blockCard part k) ≠ 0 := fun k _ ↦ Polynomial.leadingCoeff_ne_zero.mp
      (ringChoose_X_add_C_props _ _).2.2.ne'
    rw [Polynomial.natDegree_prod _ _ hprod_ne]
    simp_rw [fun k ↦ (ringChoose_X_add_C_props ((2 * Order.blockCard part k : ℕ) : ℚ)
      (2 * Order.blockCard part k)).1, ← Finset.mul_sum, Order.sum_blockCard]
  have hL_ne : L ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦
    Polynomial.leadingCoeff_ne_zero.mp (ringChoose_X_add_C_props _ _).2.2.ne'
  let R₁ : ℚ[X] := MvPolynomial.aeval (fun _ : Fin p ↦ ((1 : ℕ) : ℚ) • (Polynomial.X : ℚ[X])) φ
  let R₂ : ℚ[X] := MvPolynomial.aeval (fun _ : Fin p ↦ ((2 : ℕ) : ℚ) • (Polynomial.X : ℚ[X])) φ
  have hbound : ∀ t ≥ r₀, 0 ≤ L.eval (t : ℚ) ∧ L.eval (t : ℚ) ≤ (R₁ * R₂).eval (t : ℚ) := by
    intro t ht
    let rt : Fin p → ℕ := fun _ ↦ t
    have hzr₁ : z₀ ≤ Nat.cast ∘ rt := fun k ↦
      (Int.self_le_toNat (z₀ k)).trans (Int.ofNat_le.mpr
        ((Finset.le_sup (Finset.mem_univ k)).trans ht))
    have hzr₂ : z₀ ≤ Nat.cast ∘ (2 • rt) := fun k ↦
      (hzr₁ k).trans (Int.ofNat_le.mpr (by dsimp; omega))
    have _ : Module.Finite K (stdMultiFilt K part f (Nat.cast ∘ (2 • rt))) :=
      finite_stdMultiFilt part f _
    have hjoseph : (∏ k : Fin p, ((rt k + 2 * Order.blockCard part k).choose
        (2 * Order.blockCard part k) : ℚ)) ≤
        MvPolynomial.eval (Nat.cast ∘ rt) φ * MvPolynomial.eval (Nat.cast ∘ (2 • rt)) φ := by
      dsimp only [φ]
      rw [← eval_intCast_natCast _ rt, ← eval_intCast_natCast _ (2 • rt), ← hz₀ _ hzr₁,
        ← hz₀ _ hzr₂, ← Nat.cast_prod, ← Nat.cast_mul]
      exact Nat.cast_le.mpr (prod_choose_le_finrank_mul_finrank K part hF hF0 rt)
    have hL_eval : L.eval (t : ℚ) = ∏ k : Fin p,
        ((rt k + 2 * Order.blockCard part k).choose (2 * Order.blockCard part k) : ℚ) := by
      dsimp only [L]
      rw [Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [← Polynomial.coe_evalRingHom, Ring.map_choose, map_add, Polynomial.coe_evalRingHom,
        Polynomial.eval_X, Polynomial.eval_C, show (t : ℚ) + ↑(2 * Order.blockCard part k) =
          ((rt k + 2 * Order.blockCard part k : ℕ) : ℚ) by dsimp [rt]; push_cast; rfl,
        Ring.choose_natCast]
    have hR₁_eq : R₁.eval (t : ℚ) = MvPolynomial.eval (Nat.cast ∘ rt) φ := by
      dsimp only [R₁]; rw [eval_aeval_diag_eq]
      exact congrArg (fun x ↦ MvPolynomial.eval x φ) (funext fun k ↦ by simp [rt])
    have hR₂_eq : R₂.eval (t : ℚ) = MvPolynomial.eval (Nat.cast ∘ (2 • rt)) φ := by
      dsimp only [R₂]; rw [eval_aeval_diag_eq]
      exact congrArg (fun x ↦ MvPolynomial.eval x φ) (funext fun k ↦ by simp [rt, two_mul])
    rw [hL_eval, Polynomial.eval_mul, hR₁_eq, hR₂_eq]
    exact ⟨Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _, hjoseph⟩
  have hle_deg := natDegree_le_of_eventually_le (fun t ht ↦ (hbound t ht).1)
    (fun t ht ↦ (hbound t ht).2) hL_ne
  rw [hL_deg] at hle_deg
  have hR₁_deg : R₁.natDegree ≤ φ.totalDegree := by
    dsimp only [R₁]; simpa only [Nat.cast_one] using natDegree_aeval_diag_le φ 1
  have hR₂_deg : R₂.natDegree ≤ φ.totalDegree := by
    dsimp only [R₂]; simpa only [Nat.cast_ofNat] using natDegree_aeval_diag_le φ 2
  have hmul_deg : (R₁ * R₂).natDegree ≤ 2 * (multiDimPoly K part f).totalDegree :=
    Polynomial.natDegree_mul_le.trans (by dsimp only [φ] at hR₁_deg hR₂_deg; omega)
  omega

/-- **Theorem 4.2(ii) (`main.tex:461–466`)**: combined coordinate and total degree bounds
`blockCard part j ≤ degreeOf j φ ≤ 2 * blockCard part j`,
`card σ ≤ totalDegree φ ≤ 2 * card σ`, and unique integer `upperChooseProd` expansion. -/
theorem thm_4_2_ii (K : Type*) {σ : Type*} {p m : ℕ} [Field K] [CharZero K] [Fintype σ]
    [NeZero p] (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M] [Nontrivial M]
    {f : Fin m → M} (hf : Submodule.span (WeylAlgebra K σ) (Set.range f) = ⊤) :
    (∀ j : Fin p, Order.blockCard part j ≤ (multiDimPoly K part f).degreeOf j ∧
        (multiDimPoly K part f).degreeOf j ≤ 2 * Order.blockCard part j) ∧
      (Fintype.card σ ≤ (multiDimPoly K part f).totalDegree ∧
        (multiDimPoly K part f).totalDegree ≤ 2 * Fintype.card σ) ∧
      (∃! a : (Fin p → ℕ) → ℤ,
        (∀ i, i ∉ Finset.Iic (fun j ↦ 2 * Order.blockCard part j) → a i = 0) ∧
        multiDimPoly K part f = ∑ i ∈ Finset.Iic (fun j ↦ 2 * Order.blockCard part j),
          (a i : ℚ) • ∏ j : Fin p,
            Ring.choose (MvPolynomial.X j + (i j : MvPolynomial (Fin p) ℚ)) (i j)) :=
  ⟨fun j ↦ ⟨blockCard_le_degreeOf_multiDimPoly K part hf j,
      degreeOf_multiDimPoly_le K part f j⟩,
    ⟨card_le_totalDegree_multiDimPoly K part hf, totalDegree_multiDimPoly_le K part f⟩,
    multiDimPoly_canonical_rep K part f⟩

end DimensionPolynomialTheorem

section BernsteinSpecializationAndHolonomic

/-- Finite set of image elements `{f i | i : Fin m}` avoiding `[DecidableEq M]`. -/
noncomputable def genFinset {M : Type*} {m : ℕ} (f : Fin m → M) : Finset M := by
  classical exact Finset.univ.image f

/-- Coercion of `genFinset f` to `Set M` equals `Set.range f`. -/
@[simp, grind =] theorem coe_genFinset {M : Type*} {m : ℕ} (f : Fin m → M) :
    (genFinset f : Set M) = Set.range f := by
  classical simp [genFinset]

/-- **Classical univariate Bernstein polynomial (`Theorem 2.1`, `main.tex:114–130`)** as the `p = 1`
specialization of `multiDimPoly`. -/
noncomputable def bernsteinPoly (K σ : Type*) {m : ℕ} [Field K] [Fintype σ] {M : Type*}
    [AddCommGroup M] [Module (WeylAlgebra K σ) M] (f : Fin m → M) : ℚ[X] :=
  MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X)
    (multiDimPoly K (fun _ : σ ↦ (0 : Fin 1)) f)

/-- Definitional formula for `bernsteinPoly`. -/
theorem bernsteinPoly_def (K σ : Type*) {m : ℕ} [Field K] [Fintype σ] {M : Type*}
    [AddCommGroup M] [Module (WeylAlgebra K σ) M] (f : Fin m → M) :
    bernsteinPoly K σ f = MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X)
      (multiDimPoly K (fun _ : σ ↦ (0 : Fin 1)) f) := by rfl

/-- Evaluation of `bernsteinPoly K σ f` at `(r : ℚ)` matches evaluating `multiDimPoly` at
`fun _ : Fin 1 ↦ (r : ℚ)`. -/
theorem eval_bernsteinPoly (K σ : Type*) {m : ℕ} [Field K] [Fintype σ] {M : Type*}
    [AddCommGroup M] [Module (WeylAlgebra K σ) M] (f : Fin m → M) (r : ℚ) :
    (bernsteinPoly K σ f).eval r =
      MvPolynomial.eval (fun _ : Fin 1 ↦ r) (multiDimPoly K (fun _ : σ ↦ (0 : Fin 1)) f) := by
  change ((Polynomial.evalRingHom r).comp
    (MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X)).toRingHom)
      (multiDimPoly K (fun _ : σ ↦ (0 : Fin 1)) f) = _
  congr 1; apply MvPolynomial.ringHom_ext <;> simp

/-- Degree equality `(bernsteinPoly K σ f).natDegree =
(multiDimPoly K (fun _ : σ ↦ (0 : Fin 1)) f).totalDegree`. -/
theorem natDegree_bernsteinPoly_eq_totalDegree (K σ : Type*) {m : ℕ} [Field K] [Fintype σ]
    {M : Type*} [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] (f : Fin m → M) :
    (bernsteinPoly K σ f).natDegree =
      (multiDimPoly K (fun _ : σ ↦ (0 : Fin 1)) f).totalDegree :=
  MvPolynomial.totalDegree_eval_diag_eq_of_eventually_mono _
    (multiDimPoly_eventually_nonneg_mono (K := K) (fun _ : σ ↦ (0 : Fin 1)) f)

/-- **Univariate filtration bridge**: for `p = 1`, `stdMultiFilt K (fun _ ↦ 0) f (fun _ ↦ m)`
equals `Algebra.Filtration.stdModuleFiltration (bernsteinFiltration K σ) (genFinset f) m`. -/
theorem stdMultiFilt_one_eq_stdModuleFiltration (K σ : Type*) {m : ℕ} [CommRing K] [Fintype σ]
    {M : Type*} [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] (f : Fin m → M) (k : ℕ) :
    stdMultiFilt K (fun _ : σ ↦ (0 : Fin 1)) f (fun _ ↦ (k : ℤ)) =
      Algebra.Filtration.stdModuleFiltration (bernsteinFiltration K σ) (genFinset f) k := by
  classical
  rw [stdMultiFilt_def, Algebra.Filtration.stdModuleFiltration_apply,
    weylMultiFilt_one_eq_bernsteinFiltration]
  let F : M → Submodule K M := fun x ↦ (bernsteinFiltration K σ k).map
    ((LinearMap.toSpanSingleton (WeylAlgebra K σ) M x).restrictScalars K)
  have hsum : ∀ s : Finset (Fin m), ∑ i ∈ s, F (f i) = s.sup (fun i ↦ F (f i)) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp [Submodule.zero_eq_bot]
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sup_insert, ih, Submodule.add_eq_sup]
  rw [hsum Finset.univ]
  refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (iSup₂_le fun x hx ↦ ?_)
  · exact le_iSup₂_of_le (f i) (Finset.mem_coe.mpr (by simp [genFinset])) le_rfl
  · have hx' : x ∈ Set.range f := by simpa [genFinset] using hx
    obtain ⟨i, rfl⟩ := hx'
    exact Finset.le_sup (f := fun j ↦ F (f j)) (Finset.mem_univ i)

/-- `bernsteinPoly K σ f` is a Hilbert–Bernstein polynomial for
`stdModuleFiltration (bernsteinFiltration K σ) (genFinset f)`. -/
theorem hasHilbertBernsteinPoly_stdModuleFiltration (K σ : Type*) {m : ℕ} [Field K] [Fintype σ]
    {M : Type*} [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] (f : Fin m → M) :
    HasHilbertBernsteinPoly K
      (Algebra.Filtration.stdModuleFiltration (bernsteinFiltration K σ) (genFinset f))
      (bernsteinPoly K σ f) := by
  obtain ⟨z₀, hz₀⟩ := thm_4_2_i (K := K) (fun _ : σ ↦ (0 : Fin 1)) f
  refine (hasHilbertBernsteinPoly_iff _ _).mpr ⟨fun k ↦ ?_, (z₀ 0).toNat, fun k hk ↦ ?_⟩
  · rw [← stdMultiFilt_one_eq_stdModuleFiltration]; exact finite_stdMultiFilt _ f _
  · have hzk : z₀ ≤ fun _ : Fin 1 ↦ (k : ℤ) := fun j ↦ by
      rw [Fin.eq_zero j]
      exact (Int.self_le_toNat (z₀ 0)).trans (Int.ofNat_le.mpr hk)
    have hev := hz₀ _ hzk
    rw [show (Int.cast ∘ fun _ : Fin 1 ↦ (k : ℤ) : Fin 1 → ℚ) = fun _ : Fin 1 ↦ (k : ℚ) by
      ext; simp] at hev
    rw [← stdMultiFilt_one_eq_stdModuleFiltration, eval_bernsteinPoly, ← hev]

/-- **Theorem 2.1(i) (`main.tex:119`)**: for all sufficiently large `r : ℕ`,
`(Module.finrank K (stdModuleFiltration (bernsteinFiltration K σ) (genFinset f) r) : ℚ) =
  (bernsteinPoly K σ f).eval (r : ℚ)`. -/
theorem thm_2_1_i (K σ : Type*) {m : ℕ} [Field K] [Fintype σ] {M : Type*} [AddCommGroup M]
    [Module K M] [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    (f : Fin m → M) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀,
      (Module.finrank K (Algebra.Filtration.stdModuleFiltration (bernsteinFiltration K σ)
        (genFinset f) r) : ℚ) = (bernsteinPoly K σ f).eval (r : ℚ) :=
  ((hasHilbertBernsteinPoly_iff _ _).mp (hasHilbertBernsteinPoly_stdModuleFiltration K σ f)).2

/-- **Theorem 2.1(ii) (`main.tex:123`)**: `Fintype.card σ ≤ (bernsteinPoly K σ f).natDegree ≤
2 * Fintype.card σ` in characteristic zero when `M` is nontrivial and generated by `f`. -/
theorem thm_2_1_ii (K σ : Type*) {m : ℕ} [Field K] [CharZero K] [Fintype σ] {M : Type*}
    [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] [Nontrivial M] {f : Fin m → M}
    (hf : Submodule.span (WeylAlgebra K σ) (Set.range f) = ⊤) :
    Fintype.card σ ≤ (bernsteinPoly K σ f).natDegree ∧
      (bernsteinPoly K σ f).natDegree ≤ 2 * Fintype.card σ := by
  have h := thm_4_2_ii K (fun _ : σ ↦ (0 : Fin 1)) hf
  rw [natDegree_bernsteinPoly_eq_totalDegree]
  exact h.2.1

private lemma bernsteinPoly_pos_leadingCoeff_of_nontrivial {K σ : Type*} {m : ℕ} [Field K]
    [CharZero K] [Fintype σ] {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M] [Nontrivial M]
    {f : Fin m → M} (hf : Submodule.span (WeylAlgebra K σ) (Set.range f) = ⊤) :
    bernsteinPoly K σ f ≠ 0 ∧ 0 < (bernsteinPoly K σ f).leadingCoeff := by
  have hχ := hasHilbertBernsteinPoly_stdModuleFiltration K σ f
  let Γ := Algebra.Filtration.stdModuleFiltration (bernsteinFiltration K σ) (genFinset f)
  have hΓ : IsBernsteinFiltration K σ Γ :=
    (isBernsteinFiltration_iff K σ Γ).mpr ⟨Algebra.Filtration.moduleMono Γ,
      fun {p q a} ha {m} hm ↦ SetLike.GradedSMul.smul_mem ha hm⟩
  have hΓ0 : Γ 0 ≠ ⊥ := by
    dsimp only [Γ]
    rw [← stdMultiFilt_one_eq_stdModuleFiltration]; exact stdMultiFilt_zero_ne_bot K _ hf
  have h := hχ.bernstein_inequality hΓ hΓ0
  exact ⟨h.1, h.2.1⟩

private lemma bernsteinPoly_eq_zero_of_subsingleton {K σ : Type*} {m : ℕ} [Field K] [Fintype σ]
    {M : Type*} [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] [Subsingleton M] (f : Fin m → M) :
    bernsteinPoly K σ f = 0 := by
  let Γ := Algebra.Filtration.stdModuleFiltration (bernsteinFiltration K σ) (genFinset f)
  have h0 : HasHilbertBernsteinPoly K Γ 0 := (hasHilbertBernsteinPoly_iff Γ 0).mpr
    ⟨fun _ ↦ inferInstance, 0, fun k _ ↦ by
      have hbot : Γ k = ⊥ := Subsingleton.elim _ _
      simp [hbot]⟩
  exact (hasHilbertBernsteinPoly_stdModuleFiltration K σ f).unique h0

private lemma bernsteinPoly_natDegree_eq_and_mult_eq {K σ : Type*} {m₁ m₂ : ℕ} [Field K]
    [CharZero K] [Fintype σ] {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    {f₁ : Fin m₁ → M} {f₂ : Fin m₂ → M}
    (hf₁ : Submodule.span (WeylAlgebra K σ) (Set.range f₁) = ⊤)
    (hf₂ : Submodule.span (WeylAlgebra K σ) (Set.range f₂) = ⊤) :
    (bernsteinPoly K σ f₁).natDegree = (bernsteinPoly K σ f₂).natDegree ∧
      WeylAlgebra.bernsteinMultiplicity (bernsteinPoly K σ f₁).natDegree
          (bernsteinPoly K σ f₁) =
        WeylAlgebra.bernsteinMultiplicity (bernsteinPoly K σ f₂).natDegree
          (bernsteinPoly K σ f₂) := by
  rcases subsingleton_or_nontrivial M with hsub | hnt
  · simp [bernsteinPoly_eq_zero_of_subsingleton]
  · let Γ₁ := Algebra.Filtration.stdModuleFiltration (bernsteinFiltration K σ) (genFinset f₁)
    let Γ₂ := Algebra.Filtration.stdModuleFiltration (bernsteinFiltration K σ) (genFinset f₂)
    have hsp₁ : Submodule.span (WeylAlgebra K σ) (genFinset f₁ : Set M) = ⊤ := by simpa using hf₁
    have hsp₂ : Submodule.span (WeylAlgebra K σ) (genFinset f₂ : Set M) = ⊤ := by simpa using hf₂
    have hgood₁ := Algebra.Filtration.isGoodModuleFiltration_stdModuleFiltration
      (bernsteinFiltration K σ) hsp₁
    have hgood₂ := Algebra.Filtration.isGoodModuleFiltration_stdModuleFiltration
      (bernsteinFiltration K σ) hsp₂
    obtain ⟨d, hd⟩ := (Algebra.Filtration.areBoundedlyEquivalent_iff _ _).mp
      (Algebra.Filtration.areBoundedlyEquivalent_of_isGoodModuleFiltration hgood₁ hgood₂)
    have hχ₁ := hasHilbertBernsteinPoly_stdModuleFiltration K σ f₁
    have hχ₂ := hasHilbertBernsteinPoly_stdModuleFiltration K σ f₂
    obtain ⟨_, k₁, hk₁⟩ := (hasHilbertBernsteinPoly_iff Γ₁ _).mp hχ₁
    obtain ⟨_, k₂, hk₂⟩ := (hasHilbertBernsteinPoly_iff Γ₂ _).mp hχ₂
    obtain ⟨hne₁, _⟩ := bernsteinPoly_pos_leadingCoeff_of_nontrivial hf₁
    obtain ⟨hne₂, _⟩ := bernsteinPoly_pos_leadingCoeff_of_nontrivial hf₂
    have hshift : ∀ (P₁ P₂ : ℚ[X]) (F₁ F₂ : ℕ → Submodule K M) (m₁ m₂ : ℕ),
        P₁ ≠ 0 → (∀ k ≥ m₁, (Module.finrank K (F₁ k) : ℚ) = P₁.eval (k : ℚ)) →
        (∀ k ≥ m₂, (Module.finrank K (F₂ k) : ℚ) = P₂.eval (k : ℚ)) →
        (∀ k, F₁ k ≤ F₂ (k + d)) → (∀ k, Module.Finite K (F₂ k)) →
        P₁.natDegree ≤ P₂.natDegree := fun P₁ P₂ F₁ F₂ m₁ m₂ hP₁ hF₁ hF₂ hle hfin₂ ↦ by
      have hev1 : ∀ k ≥ max m₁ m₂, 0 ≤ P₁.eval (k : ℚ) := fun k hk ↦ by
        rw [← hF₁ k ((le_max_left m₁ m₂).trans hk)]; exact Nat.cast_nonneg _
      have hev2 : ∀ k ≥ max m₁ m₂,
          P₁.eval (k : ℚ) ≤ (P₂.comp (Polynomial.X + Polynomial.C (d : ℚ))).eval (k : ℚ) :=
        fun k hk ↦ by
          rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
            ← Nat.cast_add, ← hF₁ k ((le_max_left m₁ m₂).trans hk),
            ← hF₂ (k + d) ((le_max_right m₁ m₂).trans (hk.trans (Nat.le_add_right k d)))]
          exact Nat.cast_le.mpr (Submodule.finrank_mono (hle k))
      have hdeg := natDegree_le_of_eventually_le hev1 hev2 hP₁
      rwa [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one] at hdeg
    have hdeg_eq : (bernsteinPoly K σ f₁).natDegree = (bernsteinPoly K σ f₂).natDegree :=
      le_antisymm
        (hshift _ _ Γ₁ Γ₂ k₁ k₂ hne₁ hk₁ hk₂ (fun k ↦ (hd k).1) fun _ ↦ inferInstance)
        (hshift _ _ Γ₂ Γ₁ k₂ k₁ hne₂ hk₂ hk₁ (fun k ↦ (hd k).2) fun _ ↦ inferInstance)
    refine ⟨hdeg_eq, ?_⟩
    rw [← hdeg_eq]
    exact WeylAlgebra.bernsteinMultiplicity_eq_of_boundedly_equivalent ⟨d, hd⟩ hχ₁ hχ₂ le_rfl
      hdeg_eq.symm.le

private noncomputable def chosenFinGen {K σ M : Type*} [Field K] [AddCommGroup M]
    [Module (WeylAlgebra K σ) M] (hfin : Module.Finite (WeylAlgebra K σ) M) :
    Σ m : ℕ, {f : Fin m → M // Submodule.span (WeylAlgebra K σ) (Set.range f) = ⊤} :=
  let s : Finset M := Classical.choose hfin.fg_top
  ⟨s.card, fun i ↦ (s.equivFin.symm i).1, by
    have hrange : Set.range (fun i : Fin s.card ↦ (s.equivFin.symm i).1) = (s : Set M) := by
      ext x; refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (s.equivFin.symm i).2, fun hx ↦ ?_⟩
      exact ⟨s.equivFin ⟨x, hx⟩, by simp⟩
    rw [hrange]; exact Classical.choose_spec hfin.fg_top⟩

/-- **Bernstein dimension `d(M)` (`main.tex:127`)** of a finitely generated left
`WeylAlgebra K σ`-module `M`. -/
noncomputable def bernsteinDim (K σ M : Type*) [Field K] [Fintype σ] [AddCommGroup M]
    [Module (WeylAlgebra K σ) M] [hfin : Module.Finite (WeylAlgebra K σ) M] : ℕ :=
  let cfg := chosenFinGen hfin
  (bernsteinPoly K σ cfg.2.1).natDegree

/-- **Bernstein multiplicity `e(M)` (`main.tex:127`)** of a finitely generated left
`WeylAlgebra K σ`-module `M`. -/
noncomputable def bernsteinMult (K σ M : Type*) [Field K] [Fintype σ] [AddCommGroup M]
    [Module K M] [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    [hfin : Module.Finite (WeylAlgebra K σ) M] : ℕ :=
  let cfg := chosenFinGen hfin
  let ψ := bernsteinPoly K σ cfg.2.1
  Classical.choose (WeylAlgebra.exists_nat_bernsteinMultiplicity
    (hasHilbertBernsteinPoly_stdModuleFiltration K σ cfg.2.1) (le_refl ψ.natDegree))

/-- **Theorem 2.1(iii) (`main.tex:127–128`)**: for any finite generating tuple `f : Fin m → M`
of `M`, both `(bernsteinPoly K σ f).natDegree` and
`bernsteinMultiplicity (bernsteinPoly K σ f).natDegree (bernsteinPoly K σ f)` are independent of
`f`, equalling `bernsteinDim K σ M` and `(bernsteinMult K σ M : ℚ)` respectively; furthermore
`1 ≤ bernsteinMult K σ M` when `M` is nontrivial. -/
theorem thm_2_1_iii (K σ : Type*) {m : ℕ} [Field K] [CharZero K] [Fintype σ] {M : Type*}
    [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] [hfin : Module.Finite (WeylAlgebra K σ) M]
    {f : Fin m → M} (hf : Submodule.span (WeylAlgebra K σ) (Set.range f) = ⊤) :
    (bernsteinPoly K σ f).natDegree = bernsteinDim K σ M ∧
      WeylAlgebra.bernsteinMultiplicity (bernsteinPoly K σ f).natDegree (bernsteinPoly K σ f) =
        (bernsteinMult K σ M : ℚ) ∧
      (Nontrivial M → 1 ≤ bernsteinMult K σ M) := by
  let cfg := chosenFinGen hfin
  obtain ⟨hdeg, hmult⟩ := bernsteinPoly_natDegree_eq_and_mult_eq hf cfg.2.2
  have hspec := Classical.choose_spec (WeylAlgebra.exists_nat_bernsteinMultiplicity
    (hasHilbertBernsteinPoly_stdModuleFiltration K σ cfg.2.1)
    (le_refl (bernsteinPoly K σ cfg.2.1).natDegree))
  refine ⟨hdeg, hmult.trans hspec, fun hnt ↦ ?_⟩
  obtain ⟨hne, hlc⟩ := bernsteinPoly_pos_leadingCoeff_of_nontrivial hf
  have hpos : (0 : ℚ) < (bernsteinMult K σ M : ℚ) := by
    dsimp only [bernsteinMult]
    rw [← hspec, WeylAlgebra.bernsteinMultiplicity_def, ← Polynomial.leadingCoeff]
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (bernsteinPoly_pos_leadingCoeff_of_nontrivial cfg.2.2).2
  have hnat : 0 < bernsteinMult K σ M := by exact_mod_cast hpos
  omega

/-- **Holonomic characterization via univariate Bernstein dimension (`main.tex:131`)**:
in characteristic zero, a nontrivial finitely generated module `M` is holonomic iff
`bernsteinDim K σ M = Fintype.card σ`. -/
theorem isHolonomic_iff_bernsteinDim_eq (K σ M : Type*) [Field K] [CharZero K] [Fintype σ]
    [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
    [IsScalarTower K (WeylAlgebra K σ) M] [hfin : Module.Finite (WeylAlgebra K σ) M]
    [Nontrivial M] :
    IsHolonomic K σ M ↔ bernsteinDim K σ M = Fintype.card σ := by
  let cfg := chosenFinGen hfin
  let f := cfg.2.1
  let hf := cfg.2.2
  let ψ := bernsteinPoly K σ f
  let Γ_std := Algebra.Filtration.stdModuleFiltration (bernsteinFiltration K σ) (genFinset f)
  have hχ := hasHilbertBernsteinPoly_stdModuleFiltration K σ f
  have hΓ_std : IsBernsteinFiltration K σ Γ_std :=
    (isBernsteinFiltration_iff K σ Γ_std).mpr ⟨Algebra.Filtration.moduleMono Γ_std,
      fun {p q a} ha {m} hm ↦ SetLike.GradedSMul.smul_mem ha hm⟩
  have hsp : Submodule.span (WeylAlgebra K σ) (genFinset f : Set M) = ⊤ := by simpa using hf
  have hexh : (⨆ k : ℕ, Γ_std k) = ⊤ :=
    (Algebra.Filtration.isExhaustiveModule_stdModuleFiltration (bernsteinFiltration K σ)
      hsp).iSup_eq_top
  change IsHolonomic K σ M ↔ ψ.natDegree = Fintype.card σ
  constructor
  · intro hM
    obtain ⟨Γ, hΓ_hol⟩ := (isHolonomic_iff K σ M).mp hM
    obtain ⟨hΓ, htop, _, C, k₀, hb⟩ := (isHolonomicFiltration_iff K σ Γ).mp hΓ_hol
    let _ : SetLike.GradedSMul (bernsteinFiltration K σ) Γ :=
      ⟨fun _ _ _ _ ha hm ↦ hΓ.smul_mem ha hm⟩
    let _ := Algebra.Filtration.isModuleFiltration (F := bernsteinFiltration K σ) hΓ.mono
    let _ : Algebra.Filtration.IsExhaustiveModule Γ := ⟨htop⟩
    have hgood := Algebra.Filtration.isGoodModuleFiltration_stdModuleFiltration
      (bernsteinFiltration K σ) hsp
    obtain ⟨d, hd⟩ := (Algebra.Filtration.isModuleFiltrationDominated_iff _ _).mp
      (Algebra.Filtration.exists_le_shift_of_isGoodModuleFiltration
        (Γ := Γ_std) (Γ' := Γ) hgood)
    obtain ⟨_, r₀, hr₀⟩ := (hasHilbertBernsteinPoly_iff Γ_std ψ).mp hχ
    let B : ℚ := (C : ℚ) * ((d + 2 : ℕ) : ℚ) ^ Fintype.card σ
    let major : ℚ[X] := Polynomial.C B * Polynomial.X ^ Fintype.card σ
    have hbound : ∀ k ≥ max (max r₀ k₀) 1,
        0 ≤ ψ.eval (k : ℚ) ∧ ψ.eval (k : ℚ) ≤ major.eval (k : ℚ) := fun k hk ↦ by
      have hk_r : r₀ ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
      have hk_0 : k₀ ≤ k + d := le_trans ((le_max_right _ _).trans ((le_max_left _ _).trans hk))
        (Nat.le_add_right k d)
      rw [← hr₀ k hk_r]
      refine ⟨Nat.cast_nonneg _, ?_⟩
      have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
      have hkd : k + d + 1 ≤ (d + 2) * k := by nlinarith
      have hfin_le :
          Module.finrank K (Γ_std k) ≤ C * (d + 2) ^ Fintype.card σ * k ^ Fintype.card σ :=
        (Submodule.finrank_mono (hd k)).trans ((hb (k + d) hk_0).trans
          ((Nat.mul_le_mul_left C (Nat.pow_le_pow_left hkd _)).trans_eq
            (by rw [mul_pow, mul_assoc])))
      have hq : (Module.finrank K (Γ_std k) : ℚ) ≤
          ((C * (d + 2) ^ Fintype.card σ * k ^ Fintype.card σ : ℕ) : ℚ) := by
        exact_mod_cast hfin_le
      simpa [major, B] using hq
    obtain ⟨hne, _⟩ := bernsteinPoly_pos_leadingCoeff_of_nontrivial hf
    have hle_deg : ψ.natDegree ≤ Fintype.card σ := by
      refine (natDegree_le_of_eventually_le (fun k hk ↦ (hbound k hk).1)
        (fun k hk ↦ (hbound k hk).2) hne).trans ?_
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    exact le_antisymm hle_deg (thm_2_1_ii K σ hf).1
  · intro hdeg
    let S : ℚ := ∑ i ∈ Finset.range (ψ.natDegree + 1), |ψ.coeff i|
    obtain ⟨C, hC⟩ := exists_nat_gt S
    obtain ⟨_, r₀, hr₀⟩ := (hasHilbertBernsteinPoly_iff Γ_std ψ).mp hχ
    refine (isHolonomic_iff K σ M).mpr ⟨Γ_std, (isHolonomicFiltration_iff K σ Γ_std).mpr
      ⟨hΓ_std, hexh, fun _ ↦ inferInstance, C, r₀, fun k hk ↦ ?_⟩⟩
    have hq_le :
        (Module.finrank K (Γ_std k) : ℚ) ≤ ((C * (k + 1) ^ Fintype.card σ : ℕ) : ℚ) := by
      rw [hr₀ k hk, Polynomial.eval_eq_sum_range, ← hdeg]
      have hk1 : (1 : ℚ) ≤ ((k + 1 : ℕ) : ℚ) := by norm_cast; omega
      have hkle : (k : ℚ) ≤ ((k + 1 : ℕ) : ℚ) := by push_cast; linarith
      calc (∑ i ∈ Finset.range (ψ.natDegree + 1), ψ.coeff i * (k : ℚ) ^ i)
          ≤ ∑ i ∈ Finset.range (ψ.natDegree + 1),
              |ψ.coeff i| * ((k + 1 : ℕ) : ℚ) ^ ψ.natDegree :=
            Finset.sum_le_sum fun i hi ↦ by
              have hi_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              exact (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (Nat.cast_nonneg k)
                _)).trans (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (Nat.cast_nonneg k) hkle
                i).trans (pow_le_pow_right₀ hk1 hi_le)) (abs_nonneg _))
        _ = S * ((k + 1 : ℕ) : ℚ) ^ ψ.natDegree := (Finset.sum_mul _ _ _).symm
        _ ≤ (C : ℚ) * ((k + 1 : ℕ) : ℚ) ^ ψ.natDegree :=
            mul_le_mul_of_nonneg_right hC.le (pow_nonneg (by positivity) _)
        _ = ((C * (k + 1) ^ ψ.natDegree : ℕ) : ℚ) := by push_cast; rfl
    exact_mod_cast hq_le

/-- **Theorem 4.2(iii) (`main.tex:469, 508–510`)**: in characteristic zero, a nontrivial module `M`
generated by `f : Fin m → M` is holonomic if and only if
`(multiDimPoly K part f).totalDegree = Fintype.card σ`. -/
theorem thm_4_2_iii (K : Type*) {σ : Type*} {p m : ℕ} [Field K] [CharZero K] [Fintype σ]
    [NeZero p] (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M] [Nontrivial M]
    {f : Fin m → M} (hf : Submodule.span (WeylAlgebra K σ) (Set.range f) = ⊤) :
    IsHolonomic K σ M ↔ (multiDimPoly K part f).totalDegree = Fintype.card σ := by
  have _ : Module.Finite (WeylAlgebra K σ) M := by
    refine ⟨⟨genFinset f, ?_⟩⟩
    simpa using hf
  have hdim_eq : bernsteinDim K σ M = (bernsteinPoly K σ f).natDegree :=
    (thm_2_1_iii K σ hf).1.symm
  rw [isHolonomic_iff_bernsteinDim_eq, hdim_eq]
  let φ := multiDimPoly K part f
  let ψ := bernsteinPoly K σ f
  let P_diag : ℚ[X] := MvPolynomial.aeval (fun _ : Fin p ↦ (Polynomial.X : ℚ[X])) φ
  have hP_deg : P_diag.natDegree = φ.totalDegree :=
    MvPolynomial.totalDegree_eval_diag_eq_of_eventually_mono φ
      (multiDimPoly_eventually_nonneg_mono (K := K) part f)
  let Γ_std := Algebra.Filtration.stdModuleFiltration (bernsteinFiltration K σ) (genFinset f)
  have hsand : ∀ r : ℕ,
      Γ_std r ≤ stdMultiFilt K part f (fun _ ↦ (r : ℤ)) ∧
      stdMultiFilt K part f (fun _ ↦ (r : ℤ)) ≤ Γ_std (p * r) := fun r ↦ by
    dsimp only [Γ_std]
    rw [← stdMultiFilt_one_eq_stdModuleFiltration, ← stdMultiFilt_one_eq_stdModuleFiltration,
      stdMultiFilt_def, stdMultiFilt_def, stdMultiFilt_def]
    have h1 : weylMultiFilt K (fun _ : σ ↦ (0 : Fin 1)) (fun _ ↦ (r : ℤ)) ≤
        weylMultiFilt K part (fun _ ↦ (r : ℤ)) := by
      rw [weylMultiFilt_one_eq_bernsteinFiltration,
        weylMultiFilt_of_nonneg K part (fun _ ↦ Int.natCast_nonneg r), bernsteinFiltration_def,
        Submodule.span_le]
      rintro _ ⟨α, β, hab, rfl⟩
      refine Submodule.subset_span ⟨(α, β), mem_blockMonomials_iff.mpr fun j ↦ ?_,
        universalPbwBasis_apply (k := K) (α, β)⟩
      rw [Int.toNat_natCast]
      have hle : monBlockOrder part j (α, β) ≤ monTotalOrder (α, β) := by
        rw [← sum_monBlockOrder part (α, β)]
        exact Finset.single_le_sum (fun (j' : Fin p) _ ↦ Nat.zero_le (monBlockOrder part j' (α, β)))
          (Finset.mem_univ j)
      rw [monTotalOrder_eq_finsupp_sum] at hle
      exact hle.trans hab
    have h2 : weylMultiFilt K part (fun _ ↦ (r : ℤ)) ≤
        weylMultiFilt K (fun _ : σ ↦ (0 : Fin 1)) (fun _ ↦ ((p * r : ℕ) : ℤ)) := by
      rw [weylMultiFilt_one_eq_bernsteinFiltration,
        weylMultiFilt_of_nonneg K part (fun _ ↦ Int.natCast_nonneg r), Submodule.span_le]
      rintro _ ⟨θ, hθ, rfl⟩
      have htot : monTotalOrder θ ≤ p * r := by
        rw [← sum_monBlockOrder part θ]
        exact (Finset.sum_le_sum fun j _ ↦
          (mem_blockMonomials_iff.mp hθ j).trans_eq (Int.toNat_natCast r)).trans_eq
          (show (∑ _j : Fin p, r) = p * r by simp)
      rw [← sum_monBlockOrder (fun _ : σ ↦ (0 : Fin 1)) θ, Fin.sum_univ_one] at htot
      exact (weylMultiFilt_one_eq_bernsteinFiltration (σ := σ) K (p * r) ▸
        universalPbwBasis_mem_weylMultiFilt (K := K) (fun _ : σ ↦ (0 : Fin 1)) θ fun j ↦ by
          rw [Fin.eq_zero j]; exact Int.ofNat_le.mpr htot)
    exact ⟨Finset.sum_le_sum fun _ _ ↦ Submodule.map_mono h1,
      Finset.sum_le_sum fun _ _ ↦ Submodule.map_mono h2⟩
  obtain ⟨z₀, hz₀⟩ := thm_4_2_i (K := K) part f
  obtain ⟨r₁, hr₁⟩ := thm_2_1_i K σ f
  let k₀ : ℕ := max r₁ (Finset.univ.sup fun j ↦ (z₀ j).toNat)
  have hP_eval : ∀ r : ℕ, P_diag.eval (r : ℚ) =
      MvPolynomial.eval (Nat.cast ∘ fun _ : Fin p ↦ r) φ := fun r ↦ by
    simpa only [Nat.one_mul, Nat.cast_one, one_smul] using eval_aeval_diag_eq φ 1 r
  have hp_pos : 0 < p := NeZero.pos p
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  have hfin_std : ∀ k : ℕ, Module.Finite K (Γ_std k) := fun k ↦ by
    let S := stdMultiFilt K (fun _ : σ ↦ (0 : Fin 1)) f (fun _ ↦ (k : ℤ))
    have hS : S = Γ_std k := stdMultiFilt_one_eq_stdModuleFiltration K σ f k
    exact hS ▸ (finite_stdMultiFilt (fun _ : σ ↦ (0 : Fin 1)) f _ : Module.Finite K S)
  have hbound : ∀ r ≥ k₀,
      (0 ≤ ψ.eval (r : ℚ) ∧ ψ.eval (r : ℚ) ≤ P_diag.eval (r : ℚ)) ∧
      (0 ≤ P_diag.eval (r : ℚ) ∧
        P_diag.eval (r : ℚ) ≤ (ψ.comp ((p : ℚ) • Polynomial.X)).eval (r : ℚ)) := fun r hr ↦ by
    have hrr₁ : r₁ ≤ r := (le_max_left _ _).trans hr
    have hrpr₁ : r₁ ≤ p * r := hrr₁.trans (Nat.le_mul_of_pos_left r hp_pos)
    have hzr : z₀ ≤ Nat.cast ∘ fun _ : Fin p ↦ r := fun j ↦
      (Int.self_le_toNat (z₀ j)).trans (Int.ofNat_le.mpr
        ((Finset.le_sup (Finset.mem_univ j)).trans ((le_max_right _ _).trans hr)))
    have _ : Module.Finite K (stdMultiFilt K part f (Nat.cast ∘ fun _ : Fin p ↦ r)) :=
      finite_stdMultiFilt part f _
    have _ : Module.Finite K (Γ_std (p * r)) := hfin_std (p * r)
    rw [← hr₁ r hrr₁, hP_eval r, ← eval_intCast_natCast φ, ← hz₀ _ hzr, Polynomial.eval_comp,
      Polynomial.eval_smul, Polynomial.eval_X, smul_eq_mul, ← Nat.cast_mul,
      ← hr₁ (p * r) hrpr₁]
    exact ⟨⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Submodule.finrank_mono (hsand r).1)⟩,
      ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Submodule.finrank_mono (hsand r).2)⟩⟩
  obtain ⟨hψ_ne, _⟩ := bernsteinPoly_pos_leadingCoeff_of_nontrivial hf
  have hP_ne : P_diag ≠ 0 := by
    intro h0
    have hev_all : ∀ r ≥ k₀, ψ.eval (r : ℚ) = 0 := fun r hr ↦ by
      have h1 := (hbound r hr).1.1; have h2 := (hbound r hr).1.2
      rw [h0, Polynomial.eval_zero] at h2; linarith
    exact hψ_ne (Polynomial.eq_zero_of_infinite_isRoot ψ (Set.Infinite.mono
      (fun y hy ↦ by rcases hy with ⟨r, rfl⟩; exact hev_all (r + k₀) (Nat.le_add_left k₀ r))
      (Set.infinite_range_of_injective fun a b h ↦ by
        have := Nat.cast_injective (R := ℚ) h; omega)))
  have hdeg₁ : ψ.natDegree ≤ P_diag.natDegree :=
    natDegree_le_of_eventually_le (fun r hr ↦ (hbound r hr).1.1)
      (fun r hr ↦ (hbound r hr).1.2) hψ_ne
  have hdeg₂ : P_diag.natDegree ≤ (ψ.comp ((p : ℚ) • Polynomial.X)).natDegree :=
    natDegree_le_of_eventually_le (fun r hr ↦ (hbound r hr).2.1)
      (fun r hr ↦ (hbound r hr).2.2) hP_ne
  have hcomp_deg : (ψ.comp ((p : ℚ) • Polynomial.X)).natDegree = ψ.natDegree := by
    rw [Polynomial.natDegree_comp, Algebra.smul_def, ← Polynomial.C_eq_algebraMap,
      Polynomial.natDegree_C_mul hpq, Polynomial.natDegree_X, mul_one]
  have heq_deg : ψ.natDegree = φ.totalDegree := by rw [← hP_deg]; omega
  rw [heq_deg]

end BernsteinSpecializationAndHolonomic

end Papers.arxiv_2404_02069
