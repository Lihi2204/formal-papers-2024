module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaohui Niu, Wenxi Li, Zhongzhi Wang, "On
   Grobner-Shirshov bases for Markov semirings", arXiv:2401.05731,
   https://arxiv.org/abs/2401.05731. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2401_05731.SemiringAlgebra

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.Congruence.Basic

/-!
# Composition-Diamond Lemma for Commutative Semirings

This module formalizes Definitions 2.2–2.3, Lemma 2.1 (the Composition-Diamond lemma for
commutative semirings, Bokut–Chen–Mo 2013, Theorem 4.4), and the existence and uniqueness of
reduced Gröbner-Shirshov bases (Bokut–Chen–Mo 2013, Theorem 3.5) from Section 2 of
Xiaohui Niu, Wenxi Li, and Zhongzhi Wang, *On Gröbner-Shirshov bases for Markov semirings*
(`arXiv:2401.05731`).

## Main definitions

- `composition`, `compositionAmbiguity`: composition `(f, g)_w` and its ambiguity `w`
  (Definition 2.2).
- `IsTrivialMod`, `IsGroebnerShirshovBasis`, `Irr`, `IsReducedGroebnerShirshovBasis`:
  Gröbner-Shirshov bases and irreducible monomials (Definition 2.3).
- `IsSemiringIdeal`: subspace of `k Rig[X]` closed under `monomialMul` and `circAdd`.

## Main results

- `composition_mem_semiringIdeal`, `leadingMonomial_composition_lt`: fundamental properties of
  compositions.
- `lemma2_1_compositionDiamond`: Lemma 2.1 (C-D lemma for commutative semirings).
- `isGroebnerShirshovBasis_of_linearIndependent_irr`, `irrBasis`, `irr_bijective_to_quotient`:
  canonical `k`-linear basis and normal-form bijection.
- `existsUnique_reducedGroebnerShirshovBasis`: unique reduced Gröbner-Shirshov basis for any
  semiring-algebra ideal.
-/

public section

namespace Papers.arxiv_2401_05731

universe u v

section CompositionDiamond

variable {k : Type v} {X : Type u}

/-- The ambiguity `w = lcm_∘(a_{ij} f̄, b_{ij} ḡ)` of the composition of `f` and `g`
determined by summands `u_i ∈ supp(f̄)` and `v_j ∈ supp(ḡ)` (Definition 2.2). -/
noncomputable def compositionAmbiguity [Semiring k] (ord : SemiringMonomialOrder X)
    (f g : SemiringAlgebra k X) (u_i v_j : X →₀ ℕ) : MvPolynomial X ℕ :=
  rigLcm (MvPolynomial.monomial (v_j - u_i) 1 * ord.leadingMonomial f)
    (MvPolynomial.monomial (u_i - v_j) 1 * ord.leadingMonomial g)

/-- The composition `(f, g)_w = a f ∘ u - b g ∘ v` of two polynomials `f, g ∈ k Rig[X]`
determined by summands `u_i ∈ supp(f̄)` and `v_j ∈ supp(ḡ)` (Definition 2.2). -/
noncomputable def composition [Ring k] (ord : SemiringMonomialOrder X)
    (f g : SemiringAlgebra k X) (u_i v_j : X →₀ ℕ) : SemiringAlgebra k X :=
  let a := v_j - u_i
  let b := u_i - v_j
  let af := MvPolynomial.monomial a 1 * ord.leadingMonomial f
  let bg := MvPolynomial.monomial b 1 * ord.leadingMonomial g
  circAdd (monomialMul a f) (rigSub bg af) - circAdd (monomialMul b g) (rigSub af bg)

/-- Every composition `(f, g)_w` lies in `Id({f, g})` (Section 2, after Definition 2.2). -/
theorem composition_mem_semiringIdeal [CommRing k] (ord : SemiringMonomialOrder X)
    (f g : SemiringAlgebra k X) (u_i v_j : X →₀ ℕ) :
    composition ord f g u_i v_j ∈ semiringIdeal ({f, g} : Set (SemiringAlgebra k X)) := by
  unfold composition
  exact Submodule.sub_mem _
    (generator_mem_semiringIdeal (by simp) _ _)
    (generator_mem_semiringIdeal (by simp) _ _)

/-- Every nonzero composition `(f, g)_w` of monic polynomials satisfies `overline{(f, g)_w} < w`
(Section 2, after Definition 2.2). -/
theorem leadingMonomial_composition_lt [Ring k] (ord : SemiringMonomialOrder X)
    {f g : SemiringAlgebra k X} (hf : ord.IsMonic f) (hg : ord.IsMonic g)
    (u_i v_j : X →₀ ℕ) (hne : composition ord f g u_i v_j ≠ 0) :
    ord.lt (ord.leadingMonomial (composition ord f g u_i v_j))
      (compositionAmbiguity ord f g u_i v_j) := by
  unfold composition at hne ⊢
  dsimp only at hne ⊢
  set a := v_j - u_i
  set b := u_i - v_j
  set af := MvPolynomial.monomial a 1 * ord.leadingMonomial f
  set bg := MvPolynomial.monomial b 1 * ord.leadingMonomial g
  set p₁ := circAdd (monomialMul a f) (rigSub bg af)
  set p₂ := circAdd (monomialMul b g) (rigSub af bg)
  have hp₁ : ord.IsMonic p₁ := ord.isMonic_circAdd (ord.isMonic_monomialMul a hf) _
  have hp₂ : ord.IsMonic p₂ := ord.isMonic_circAdd (ord.isMonic_monomialMul b hg) _
  have hlm₁ : ord.leadingMonomial p₁ = compositionAmbiguity ord f g u_i v_j := by
    rw [ord.leadingMonomial_circAdd_monomialMul a _ hf.ne_zero]
    exact add_rigSub_eq_rigLcm af bg
  have hlm₂ : ord.leadingMonomial p₂ = compositionAmbiguity ord f g u_i v_j := by
    rw [ord.leadingMonomial_circAdd_monomialMul b _ hg.ne_zero]
    exact rigLcm_eq_add_rigSub_right af bg
  have hlt := ord.leadingMonomial_sub_lt (hlm₁.trans hlm₂.symm)
    (hp₁.leadingCoeff_eq_one.trans hp₂.leadingCoeff_eq_one.symm) hne
  rwa [hlm₁] at hlt

/-- Triviality modulo `(R, w)`: `h ≡ 0 mod (R, w)` iff `h` is a `k`-linear combination of terms
`a_i · r_i ∘ u_i` with `r_i ∈ R` and `a_i · r̄_i ∘ u_i < w` (Definition 2.3). -/
def IsTrivialMod [CommRing k] (ord : SemiringMonomialOrder X)
    (R : Set (SemiringAlgebra k X)) (w : MvPolynomial X ℕ) (h : SemiringAlgebra k X) : Prop :=
  h ∈ Submodule.span k
    { g | ∃ r ∈ R, ∃ a : X →₀ ℕ, ∃ u : MvPolynomial X ℕ,
        ord.lt (MvPolynomial.monomial a 1 * ord.leadingMonomial r + u) w ∧
        g = circAdd (monomialMul a r) u }

/-- A set `R` of monic polynomials in `k Rig[X]` is a Gröbner-Shirshov basis if every composition
of elements of `R` is trivial modulo `(R, w)` (Definition 2.3). -/
def IsGroebnerShirshovBasis [CommRing k] (ord : SemiringMonomialOrder X)
    (R : Set (SemiringAlgebra k X)) : Prop :=
  (∀ r ∈ R, ord.IsMonic r) ∧
    ∀ f ∈ R, ∀ g ∈ R,
      ∀ u_i ∈ (ord.leadingMonomial f).support, ∀ v_j ∈ (ord.leadingMonomial g).support,
        IsTrivialMod ord R (compositionAmbiguity ord f g u_i v_j) (composition ord f g u_i v_j)

/-- The set `Irr(R)` of `R`-irreducible monomials in `Rig[X]` (Definition 2.3 and Lemma 2.1). -/
def Irr [Semiring k] (ord : SemiringMonomialOrder X) (R : Set (SemiringAlgebra k X)) :
    Set (MvPolynomial X ℕ) :=
  { w | ∀ r ∈ R, ∀ a : X →₀ ℕ, ∀ u : MvPolynomial X ℕ,
      w ≠ MvPolynomial.monomial a 1 * ord.leadingMonomial r + u }

/-- A Gröbner-Shirshov basis `R` is reduced if `supp(r) ⊆ Irr(R \ {r})` for every `r ∈ R`
(Definition 2.3). -/
def IsReducedGroebnerShirshovBasis [CommRing k] (ord : SemiringMonomialOrder X)
    (R : Set (SemiringAlgebra k X)) : Prop :=
  IsGroebnerShirshovBasis ord R ∧
    ∀ r ∈ R, (r.support : Set (MvPolynomial X ℕ)) ⊆ Irr ord (R \ {r})

/-- Canonical image of `w ∈ Irr(R)` in the quotient `k Rig[X | R]`. -/
noncomputable def irrQuotVec (k : Type v) [CommRing k] (ord : SemiringMonomialOrder X)
    (R : Set (SemiringAlgebra k X)) (w : Irr ord R) : SemiringAlgebraQuot k X R :=
  Submodule.Quotient.mk (Finsupp.single w.1 1)

theorem mem_irr_iff [Semiring k] {ord : SemiringMonomialOrder X}
    {R : Set (SemiringAlgebra k X)} {w : MvPolynomial X ℕ} :
    w ∈ Irr ord R ↔
      ∀ r ∈ R, ∀ a : X →₀ ℕ, ∀ u : MvPolynomial X ℕ,
        w ≠ MvPolynomial.monomial a 1 * ord.leadingMonomial r + u :=
  Iff.rfl

theorem isReducedGroebnerShirshovBasis_iff [CommRing k] {ord : SemiringMonomialOrder X}
    {R : Set (SemiringAlgebra k X)} :
    IsReducedGroebnerShirshovBasis ord R ↔
      IsGroebnerShirshovBasis ord R ∧
        ∀ r ∈ R, (r.support : Set (MvPolynomial X ℕ)) ⊆ Irr ord (R \ {r}) :=
  Iff.rfl

theorem irrQuotVec_apply [CommRing k] (ord : SemiringMonomialOrder X)
    (R : Set (SemiringAlgebra k X)) (w : Irr ord R) :
    irrQuotVec k ord R w = Submodule.Quotient.mk (Finsupp.single w.1 1) := by
  rfl

theorem isTrivialMod_zero [CommRing k] (ord : SemiringMonomialOrder X)
    (R : Set (SemiringAlgebra k X)) (w : MvPolynomial X ℕ) :
    IsTrivialMod ord R w 0 :=
  Submodule.zero_mem _

theorem isTrivialMod_add [CommRing k] (ord : SemiringMonomialOrder X)
    (R : Set (SemiringAlgebra k X)) (w : MvPolynomial X ℕ) {h₁ h₂ : SemiringAlgebra k X}
    (hh₁ : IsTrivialMod ord R w h₁) (hh₂ : IsTrivialMod ord R w h₂) :
    IsTrivialMod ord R w (h₁ + h₂) :=
  Submodule.add_mem _ hh₁ hh₂

theorem isTrivialMod_sub [CommRing k] (ord : SemiringMonomialOrder X)
    (R : Set (SemiringAlgebra k X)) (w : MvPolynomial X ℕ) {h₁ h₂ : SemiringAlgebra k X}
    (hh₁ : IsTrivialMod ord R w h₁) (hh₂ : IsTrivialMod ord R w h₂) :
    IsTrivialMod ord R w (h₁ - h₂) :=
  Submodule.sub_mem _ hh₁ hh₂

theorem isTrivialMod_smul [CommRing k] (ord : SemiringMonomialOrder X)
    (R : Set (SemiringAlgebra k X)) (w : MvPolynomial X ℕ) (c : k) {h : SemiringAlgebra k X}
    (hh : IsTrivialMod ord R w h) :
    IsTrivialMod ord R w (c • h) :=
  Submodule.smul_mem _ c hh

theorem isTrivialMod_mono [CommRing k] (ord : SemiringMonomialOrder X)
    (R : Set (SemiringAlgebra k X)) {w₁ w₂ : MvPolynomial X ℕ} (hw : ord.lt w₁ w₂)
    {h : SemiringAlgebra k X} (hh : IsTrivialMod ord R w₁ h) :
    IsTrivialMod ord R w₂ h := by
  refine Submodule.span_mono ?_ hh
  rintro _ ⟨r, hr, a, u, hlt, rfl⟩
  exact ⟨r, hr, a, u, ord.trans hlt hw, rfl⟩

private theorem isTrivialMod_monomialMul_circAdd [CommRing k] (ord : SemiringMonomialOrder X)
    (R : Set (SemiringAlgebra k X)) {w : MvPolynomial X ℕ} {h : SemiringAlgebra k X}
    (hh : IsTrivialMod ord R w h) (c : X →₀ ℕ) (z : MvPolynomial X ℕ) :
    IsTrivialMod ord R (MvPolynomial.monomial c 1 * w + z) (circAdd (monomialMul c h) z) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
  · rintro _ ⟨r, hr, a, u, hlt, rfl⟩
    rw [monomialMul_circAdd, monomialMul_monomialMul, circAdd_circAdd]
    refine Submodule.subset_span ⟨r, hr, c + a, MvPolynomial.monomial c 1 * u + z, ?_, rfl⟩
    have hlt' := ord.add_lt_add_right z (ord.mul_monomial_lt c hlt)
    simpa [mul_add, ← mul_assoc, MvPolynomial.monomial_mul_monomial, add_assoc] using hlt'
  · simp [isTrivialMod_zero]
  · intro x y _ _ hx hy
    rw [monomialMul_add, circAdd_add]
    exact isTrivialMod_add ord R _ hx hy
  · intro α x _ hx
    rw [monomialMul_smul, circAdd_smul]
    exact isTrivialMod_smul ord R _ α hx

private theorem circAdd_finset_sum [Semiring k] {ι : Type*} (s : Finset ι)
    (g : ι → SemiringAlgebra k X) (z : MvPolynomial X ℕ) :
    circAdd (∑ i ∈ s, g i) z = ∑ i ∈ s, circAdd (g i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, circAdd_add, ih]

private theorem list_exists_max_wt {α : Type*} (ord : SemiringMonomialOrder X)
    (wt : α → MvPolynomial X ℕ) (L : List α) (hL : L ≠ []) :
    ∃ w : MvPolynomial X ℕ, (∃ t ∈ L, wt t = w) ∧ ∀ t ∈ L, wt t = w ∨ ord.lt (wt t) w := by
  induction L with
  | nil => exact (hL rfl).elim
  | cons t ts ih =>
    by_cases hts : ts = []
    · subst hts
      exact ⟨wt t, ⟨t, List.mem_cons_self, rfl⟩,
        fun s hs ↦ Or.inl (congrArg wt (List.mem_singleton.1 hs))⟩
    · obtain ⟨w, ⟨t₀, ht₀, hwt₀⟩, hmax⟩ := ih hts
      rcases ord.trichotomous (wt t) w with hlt | heq | hgt
      · refine ⟨w, ⟨t₀, List.mem_cons_of_mem t ht₀, hwt₀⟩, fun s hs ↦ ?_⟩
        rcases List.mem_cons.1 hs with rfl | hst
        · exact Or.inr hlt
        · exact hmax s hst
      · refine ⟨w, ⟨t, List.mem_cons_self, heq⟩, fun s hs ↦ ?_⟩
        rcases List.mem_cons.1 hs with rfl | hst
        · exact Or.inl heq
        · exact hmax s hst
      · refine ⟨wt t, ⟨t, List.mem_cons_self, rfl⟩, fun s hs ↦ ?_⟩
        rcases List.mem_cons.1 hs with rfl | hst
        · exact Or.inl rfl
        · rcases hmax s hst with heq' | hlt'
          · exact Or.inr (heq' ▸ hgt)
          · exact Or.inr (ord.trans hlt' hgt)

/-- Key reduction lemma for `(1) ⇒ (2)` of the Composition-Diamond Lemma: if two normal
`R`-words have the same leading monomial `w`, their difference is trivial modulo `(R, w)`. -/
private theorem normalWord_sub_isTrivialMod [CommRing k] (ord : SemiringMonomialOrder X)
    {R : Set (SemiringAlgebra k X)} (hGS : IsGroebnerShirshovBasis ord R)
    {r₁ r₂ : SemiringAlgebra k X} (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R)
    {a₁ a₂ : X →₀ ℕ} {u₁ u₂ w : MvPolynomial X ℕ}
    (hw₁ : MvPolynomial.monomial a₁ 1 * ord.leadingMonomial r₁ + u₁ = w)
    (hw₂ : MvPolynomial.monomial a₂ 1 * ord.leadingMonomial r₂ + u₂ = w) :
    IsTrivialMod ord R w (circAdd (monomialMul a₁ r₁) u₁ - circAdd (monomialMul a₂ r₂) u₂) := by
  classical
  set A := MvPolynomial.monomial a₁ 1 * ord.leadingMonomial r₁
  set B := MvPolynomial.monomial a₂ 1 * ord.leadingMonomial r₂
  by_cases hdisj : rigLe (A + B) w
  · -- Subcase A: `A` and `B` fit disjointly inside `w`.
    obtain ⟨z, hz⟩ := rigLe_iff_exists.1 hdisj
    have hu₁ : u₁ = B + z := add_left_cancel (a := A) (by rw [hw₁, ← hz, add_assoc])
    have hu₂ : u₂ = A + z := add_left_cancel (a := B) (by
      rw [hw₂, ← hz, add_comm A B, add_assoc])
    set f₁ := monomialMul a₁ r₁
    set f₂ := monomialMul a₂ r₂
    set r₁' := f₁ - Finsupp.single A (1 : k)
    set r₂' := f₂ - Finsupp.single B (1 : k)
    have hf₁_monic : ord.IsMonic f₁ := ord.isMonic_monomialMul a₁ (hGS.1 r₁ hr₁)
    have hf₂_monic : ord.IsMonic f₂ := ord.isMonic_monomialMul a₂ (hGS.1 r₂ hr₂)
    have hlm₁ : ord.leadingMonomial f₁ = A :=
      ord.leadingMonomial_monomialMul a₁ (hGS.1 r₁ hr₁).ne_zero
    have hlm₂ : ord.leadingMonomial f₂ = B :=
      ord.leadingMonomial_monomialMul a₂ (hGS.1 r₂ hr₂).ne_zero
    have hident : circAdd f₁ u₁ - circAdd f₂ u₂ =
        circAdd (circMul r₁' f₂ - circMul f₁ r₂') z := by
      have hf₁_eq : f₁ = Finsupp.single A (1 : k) + r₁' := by simp [r₁']
      have hf₂_eq : f₂ = Finsupp.single B (1 : k) + r₂' := by simp [r₂']
      have hcalc : circMul r₁' f₂ - circMul f₁ r₂' = circAdd f₁ B - circAdd f₂ A := by
        calc
          circMul r₁' f₂ - circMul f₁ r₂'
              = circMul r₁' (Finsupp.single B 1 + r₂') -
                  circMul (Finsupp.single A 1 + r₁') r₂' := by
                conv_lhs => rw [hf₂_eq, hf₁_eq]
          _ = (circMul r₁' (Finsupp.single B 1) + circMul r₁' r₂') -
                (circMul (Finsupp.single A 1) r₂' + circMul r₁' r₂') := by
                rw [circMul_add_right, circMul_add_left]
          _ = circMul r₁' (Finsupp.single B 1) - circMul (Finsupp.single A 1) r₂' := by abel
          _ = circAdd r₁' B - circAdd r₂' A := by rw [circMul_single_right, circMul_single_left]
          _ = (circAdd f₁ B - Finsupp.single (A + B) 1) -
                (circAdd f₂ A - Finsupp.single (B + A) 1) := by
                simp only [r₁', r₂', circAdd_sub, circAdd_single]
          _ = circAdd f₁ B - circAdd f₂ A := by rw [add_comm B A]; abel
      rw [hcalc, circAdd_sub, circAdd_circAdd, circAdd_circAdd, ← hu₁, ← hu₂]
    rw [hident, circAdd_sub]
    apply isTrivialMod_sub
    · rw [circMul_eq_sum_circAdd_left, Finsupp.sum, circAdd_finset_sum]
      refine Submodule.sum_mem _ fun s hs ↦ ?_
      rw [circAdd_smul, circAdd_circAdd]
      refine Submodule.smul_mem _ (r₁' s) (Submodule.subset_span ⟨r₂, hr₂, a₂, s + z, ?_, rfl⟩)
      have hs_lt : ord.lt s A := by
        have hne_s : s ≠ A := by
          intro heq
          subst heq
          exact Finsupp.mem_support_iff.1 hs (by simp [r₁', ← hlm₁, hf₁_monic.leadingCoeff_eq_one])
        have hs_f₁ : s ∈ f₁.support := by
          rw [Finsupp.mem_support_iff] at hs ⊢
          simpa [r₁', hne_s] using hs
        rw [← hlm₁]
        exact ord.lt_leadingMonomial hs_f₁ (hlm₁.symm ▸ hne_s)
      have hlt' := ord.add_lt_add_left B (ord.add_lt_add_right z hs_lt)
      have hring2 : B + (A + z) = w := by rw [← hz]; abel
      rw [hring2] at hlt'
      exact hlt'
    · rw [circMul_eq_sum_circAdd_right, Finsupp.sum, circAdd_finset_sum]
      refine Submodule.sum_mem _ fun s hs ↦ ?_
      rw [circAdd_smul, circAdd_circAdd]
      refine Submodule.smul_mem _ (r₂' s)
        (Submodule.subset_span ⟨r₁, hr₁, a₁, s + z, ?_, rfl⟩)
      have hs_lt : ord.lt s B := by
        have hne_s : s ≠ B := by
          intro heq
          subst heq
          exact Finsupp.mem_support_iff.1 hs
            (by simp [r₂', ← hlm₂, hf₂_monic.leadingCoeff_eq_one])
        have hs_f₂ : s ∈ f₂.support := by
          rw [Finsupp.mem_support_iff] at hs ⊢
          simpa [r₂', hne_s] using hs
        rw [← hlm₂]
        exact ord.lt_leadingMonomial hs_f₂ (hlm₂.symm ▸ hne_s)
      have hlt' := ord.add_lt_add_left A (ord.add_lt_add_right z hs_lt)
      have hring : A + (B + z) = w := by rw [← hz, add_assoc]
      rw [hring] at hlt'
      exact hlt'
  · -- Subcase B: `A` and `B` share a summand `s` inside `w`, reducing to a composition.
    rw [rigLe_iff_coeff_le] at hdisj
    push Not at hdisj
    obtain ⟨s, hs⟩ := hdisj
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hs
    have hAw : A.coeff s ≤ w.coeff s := by
      rw [← hw₁, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact Nat.le_add_right _ _
    have hBw : B.coeff s ≤ w.coeff s := by
      rw [← hw₂, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact Nat.le_add_right _ _
    have hAs : s ∈ A.support := MvPolynomial.mem_support_iff.2 (by omega)
    have hBs : s ∈ B.support := MvPolynomial.mem_support_iff.2 (by omega)
    obtain ⟨u_i, hu_i, hsu⟩ := mem_support_monomial_one_mul.1 hAs
    obtain ⟨v_j, hv_j, hsv⟩ := mem_support_monomial_one_mul.1 hBs
    set a_ij := v_j - u_i
    set b_ij := u_i - v_j
    set c := s - (u_i ⊔ v_j)
    have ha₁_eq : c + a_ij = a₁ := by
      ext x
      have hsx : a₁ x + u_i x = s x := by simpa [Finsupp.add_apply] using congrArg (· x) hsu
      have htx : a₂ x + v_j x = s x := by simpa [Finsupp.add_apply] using congrArg (· x) hsv
      simp only [c, a_ij, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.sup_apply]
      omega
    have ha₂_eq : c + b_ij = a₂ := by
      ext x
      have hsx : a₁ x + u_i x = s x := by simpa [Finsupp.add_apply] using congrArg (· x) hsu
      have htx : a₂ x + v_j x = s x := by simpa [Finsupp.add_apply] using congrArg (· x) hsv
      simp only [c, b_ij, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.sup_apply]
      omega
    set af := MvPolynomial.monomial a_ij 1 * ord.leadingMonomial r₁
    set bg := MvPolynomial.monomial b_ij 1 * ord.leadingMonomial r₂
    set w₀ := compositionAmbiguity ord r₁ r₂ u_i v_j
    have hA_eq : A = MvPolynomial.monomial c 1 * af := by
      simp only [A, af, ← mul_assoc, MvPolynomial.monomial_mul_monomial, one_mul, ha₁_eq]
    have hB_eq : B = MvPolynomial.monomial c 1 * bg := by
      simp only [B, bg, ← mul_assoc, MvPolynomial.monomial_mul_monomial, one_mul, ha₂_eq]
    have hcw₀_le : rigLe (MvPolynomial.monomial c 1 * w₀) w := by
      change rigLe (MvPolynomial.monomial c 1 * rigLcm af bg) w
      rw [monomial_one_mul_rigLcm, ← hA_eq, ← hB_eq]
      exact rigLcm_rigLe (rigLe_iff_exists.2 ⟨u₁, hw₁⟩) (rigLe_iff_exists.2 ⟨u₂, hw₂⟩)
    obtain ⟨z, hz⟩ := rigLe_iff_exists.1 hcw₀_le
    have hu₁_eq : MvPolynomial.monomial c 1 * rigSub bg af + z = u₁ := by
      apply add_left_cancel (a := A)
      calc
        A + (MvPolynomial.monomial c 1 * rigSub bg af + z)
            = MvPolynomial.monomial c 1 * (af + rigSub bg af) + z := by
              rw [hA_eq, mul_add, add_assoc]
        _ = MvPolynomial.monomial c 1 * w₀ + z := by rw [add_rigSub_eq_rigLcm]; rfl
        _ = w := hz
        _ = A + u₁ := hw₁.symm
    have hu₂_eq : MvPolynomial.monomial c 1 * rigSub af bg + z = u₂ := by
      apply add_left_cancel (a := B)
      calc
        B + (MvPolynomial.monomial c 1 * rigSub af bg + z)
            = MvPolynomial.monomial c 1 * (bg + rigSub af bg) + z := by
              rw [hB_eq, mul_add, add_assoc]
        _ = MvPolynomial.monomial c 1 * w₀ + z := by rw [rigLcm_eq_add_rigSub_right]; rfl
        _ = w := hz
        _ = B + u₂ := hw₂.symm
    have htriv := hGS.2 r₁ hr₁ r₂ hr₂ u_i hu_i v_j hv_j
    have htriv' := isTrivialMod_monomialMul_circAdd ord R htriv c z
    rw [hz] at htriv'
    have hcomp_eq : circAdd (monomialMul c (composition ord r₁ r₂ u_i v_j)) z =
        circAdd (monomialMul a₁ r₁) u₁ - circAdd (monomialMul a₂ r₂) u₂ := by
      unfold composition
      dsimp only
      rw [monomialMul_sub, circAdd_sub, monomialMul_circAdd, monomialMul_circAdd,
        monomialMul_monomialMul, monomialMul_monomialMul, circAdd_circAdd, circAdd_circAdd]
      rw [show c + (v_j - u_i) = a₁ from ha₁_eq, show c + (u_i - v_j) = a₂ from ha₂_eq,
        hu₁_eq, hu₂_eq]
    rwa [hcomp_eq] at htriv'

private theorem mem_support_single_eq {α M : Type*} [Zero M] {w u : α} {c : M}
    (hu : u ∈ (Finsupp.single w c).support) : u = w := by
  classical
  rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hu
  by_contra hne
  simp [Ne.symm hne] at hu

/-- Any polynomial `f ∈ k Rig[X]` can be reduced modulo `Id(R)` to a `k`-linear combination
of elements of `Irr(R)` whose support lies `≤ f̄`. -/
theorem exists_irr_congr_le [CommRing k] (ord : SemiringMonomialOrder X)
    {R : Set (SemiringAlgebra k X)} (hR : ∀ r ∈ R, ord.IsMonic r)
    (f : SemiringAlgebra k X) :
    ∃ g : SemiringAlgebra k X,
      (g.support : Set (MvPolynomial X ℕ)) ⊆ Irr ord R ∧
      f - g ∈ semiringIdeal R ∧
      (∀ u ∈ g.support, f ≠ 0 → u = ord.leadingMonomial f ∨ ord.lt u (ord.leadingMonomial f)) := by
  classical
  let P : MvPolynomial X ℕ → Prop := fun w ↦
    ∀ f : SemiringAlgebra k X, (f ≠ 0 → ord.leadingMonomial f = w) →
      ∃ g : SemiringAlgebra k X,
        (g.support : Set (MvPolynomial X ℕ)) ⊆ Irr ord R ∧
        f - g ∈ semiringIdeal R ∧
        (∀ u ∈ g.support, f ≠ 0 → u = w ∨ ord.lt u w)
  have hP : ∀ w, P w := fun w ↦ WellFounded.induction (C := P) ord.wf w fun w ih f hfw ↦ by
    by_cases hf : f = 0
    · exact ⟨0, by simp, by simp [hf], fun u hu ↦ by simp at hu⟩
    · have hlm : ord.leadingMonomial f = w := hfw hf
      by_cases hw : w ∈ Irr ord R
      · set f₁ := f - Finsupp.single w (f w)
        by_cases hf₁ : f₁ = 0
        · refine ⟨Finsupp.single w (f w), fun u hu ↦ (mem_support_single_eq hu) ▸ hw,
            by rw [show f - Finsupp.single w (f w) = f₁ from rfl, hf₁]; exact Submodule.zero_mem _,
            fun u hu _ ↦ Or.inl (mem_support_single_eq hu)⟩
        · have htail : ord.lt (ord.leadingMonomial f₁) w := by
            have hmem := ord.leadingMonomial_mem_support hf₁
            have hne_w : ord.leadingMonomial f₁ ≠ w := fun heq ↦
              Finsupp.mem_support_iff.1 hmem (heq ▸ by simp [f₁])
            have hmem_f : ord.leadingMonomial f₁ ∈ f.support := by
              rw [Finsupp.mem_support_iff] at hmem ⊢
              simpa [f₁, hne_w] using hmem
            rw [← hlm]
            exact ord.lt_leadingMonomial hmem_f (hlm.symm ▸ hne_w)
          obtain ⟨g₁, hg₁_irr, hg₁_id, hg₁_le⟩ := ih (ord.leadingMonomial f₁) htail f₁ (fun _ ↦ rfl)
          refine ⟨Finsupp.single w (f w) + g₁, ?_, ?_, ?_⟩
          · intro u hu
            rcases Finset.mem_union.1 (Finsupp.support_add hu) with huw | hug
            · exact (mem_support_single_eq huw) ▸ hw
            · exact hg₁_irr hug
          · rw [show f - (Finsupp.single w (f w) + g₁) = f₁ - g₁ by simp only [f₁]; abel]
            exact hg₁_id
          · intro u hu _
            rcases Finset.mem_union.1 (Finsupp.support_add hu) with huw | hug
            · exact Or.inl (mem_support_single_eq huw)
            · right
              rcases hg₁_le u hug hf₁ with rfl | hlt
              · exact htail
              · exact ord.trans hlt htail
      · unfold Irr at hw
        simp only [Set.mem_ofPred_eq, not_forall, not_not] at hw
        obtain ⟨r, hr, a, u, hwu⟩ := hw
        set p := circAdd (monomialMul a r) u
        have hp_monic : ord.IsMonic p := ord.isMonic_circAdd (ord.isMonic_monomialMul a (hR r hr)) u
        have hlm_p : ord.leadingMonomial p = w := by
          rw [ord.leadingMonomial_circAdd_monomialMul a u (hR r hr).ne_zero, ← hwu]
        set f₁ := f - f w • p
        by_cases hf₁ : f₁ = 0
        · refine ⟨0, by simp, ?_, fun u hu ↦ by simp at hu⟩
          rw [sub_zero, sub_eq_zero.1 hf₁]
          exact Submodule.smul_mem _ (f w) (generator_mem_semiringIdeal hr a u)
        · have hlt_f₁ : ord.lt (ord.leadingMonomial f₁) w := by
            rw [← hlm]
            have hsub := ord.leadingMonomial_sub_smul_lt hf hp_monic (hlm_p.trans hlm.symm)
            simpa [f₁, hlm] using hsub (by simpa [f₁, hlm] using hf₁)
          obtain ⟨g₁, hg₁_irr, hg₁_id, hg₁_le⟩ :=
            ih (ord.leadingMonomial f₁) hlt_f₁ f₁ (fun _ ↦ rfl)
          refine ⟨g₁, hg₁_irr, ?_, ?_⟩
          · rw [show f - g₁ = f w • p + (f₁ - g₁) by simp only [f₁]; abel]
            exact Submodule.add_mem _
              (Submodule.smul_mem _ (f w) (generator_mem_semiringIdeal hr a u)) hg₁_id
          · intro u hu _
            right
            rcases hg₁_le u hu hf₁ with rfl | hlt
            · exact hlt_f₁
            · exact ord.trans hlt hlt_f₁
  exact hP (ord.leadingMonomial f) f (fun _ ↦ rfl)

/-- The images of `Irr(R)` always span `k Rig[X | R]` whenever `R` consists of monic polynomials. -/
theorem span_irrQuotVec_eq_top [CommRing k] (ord : SemiringMonomialOrder X)
    {R : Set (SemiringAlgebra k X)} (hR : ∀ r ∈ R, ord.IsMonic r) :
    Submodule.span k (Set.range (irrQuotVec k ord R)) = ⊤ := by
  rw [eq_top_iff]
  intro q _
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨g, hg_irr, hfg, _⟩ := exists_irr_congr_le ord hR f
  have hmk : (Submodule.Quotient.mk f : SemiringAlgebraQuot k X R) = Submodule.Quotient.mk g :=
    (Submodule.Quotient.eq _).2 hfg
  rw [hmk, ← Finsupp.sum_single g, Finsupp.sum]
  change (semiringIdeal R).mkQ (∑ a ∈ g.support, Finsupp.single a (g a)) ∈ _
  rw [map_sum]
  refine Submodule.sum_mem _ fun w hw ↦ ?_
  have hmem : w ∈ Irr ord R := hg_irr hw
  have hsmul : (semiringIdeal R).mkQ (Finsupp.single w (g w)) =
      g w • irrQuotVec k ord R ⟨w, hmem⟩ := by
    rw [irrQuotVec]
    change (semiringIdeal R).mkQ (Finsupp.single w (g w)) =
      g w • (semiringIdeal R).mkQ (Finsupp.single w 1)
    rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsmul]
  exact Submodule.smul_mem _ (g w) (Submodule.subset_span ⟨⟨w, hmem⟩, rfl⟩)

/-- Direction `(1) ⇒ (2)` of Lemma 2.1. -/
private theorem cd_one_imp_two [CommRing k] (ord : SemiringMonomialOrder X)
    {R : Set (SemiringAlgebra k X)} (hGS : IsGroebnerShirshovBasis ord R) :
    ∀ f ∈ semiringIdeal R, f ≠ 0 →
      ∃ r ∈ R, ∃ a : X →₀ ℕ, ∃ u : MvPolynomial X ℕ,
        ord.leadingMonomial f = MvPolynomial.monomial a 1 * ord.leadingMonomial r + u := by
  classical
  let Term := { t : k × SemiringAlgebra k X × (X →₀ ℕ) × MvPolynomial X ℕ // t.2.1 ∈ R }
  let termVal : Term → SemiringAlgebra k X :=
    fun t ↦ t.1.1 • circAdd (monomialMul t.1.2.2.1 t.1.2.1) t.1.2.2.2
  let termWt : Term → MvPolynomial X ℕ :=
    fun t ↦ MvPolynomial.monomial t.1.2.2.1 1 * ord.leadingMonomial t.1.2.1 + t.1.2.2.2
  have hsmul_list : ∀ (c : k) (L : List Term),
      ((L.map fun t : Term ↦ (⟨(c * t.1.1, t.1.2), t.2⟩ : Term)).map termVal).sum =
        c • (L.map termVal).sum := by
    intro c L
    induction L with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, smul_add]
      rw [ih]
      simp [termVal, mul_smul]
  have hrepr : ∀ f ∈ semiringIdeal R, ∃ L : List Term, (L.map termVal).sum = f := by
    intro f hf
    refine semiringIdeal_induction
      (p := fun x _ ↦ ∃ L : List Term, (L.map termVal).sum = x)
      (fun r hr a u ↦ ⟨[⟨(1, r, a, u), hr⟩], by simp [termVal]⟩)
      ⟨[], by simp⟩
      (fun _ _ _ _ ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩ ↦ ⟨L₁ ++ L₂, by simp [hL₁, hL₂]⟩)
      (fun c _ _ ⟨L, hL⟩ ↦ ⟨L.map fun t ↦ ⟨(c * t.1.1, t.1.2), t.2⟩, by rw [hsmul_list, hL]⟩) hf
  have htriv_list : ∀ (w : MvPolynomial X ℕ) (h : SemiringAlgebra k X),
      IsTrivialMod ord R w h →
      ∃ L : List Term, (L.map termVal).sum = h ∧ ∀ t ∈ L, ord.lt (termWt t) w := by
    intro w h hh
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨r, hr, a, u, hlt, rfl⟩
      exact ⟨[⟨(1, r, a, u), hr⟩], by simp [termVal], by simpa [termWt] using hlt⟩
    · exact ⟨[], by simp, by simp⟩
    · rintro _ _ _ _ ⟨L₁, hL₁, hw₁⟩ ⟨L₂, hL₂, hw₂⟩
      refine ⟨L₁ ++ L₂, by simp [hL₁, hL₂], fun t ht ↦ ?_⟩
      rcases List.mem_append.1 ht with h1 | h2
      · exact hw₁ t h1
      · exact hw₂ t h2
    · rintro c _ _ ⟨L, hL, hLw⟩
      refine ⟨L.map fun t ↦ ⟨(c * t.1.1, t.1.2), t.2⟩, by rw [hsmul_list, hL], fun t ht ↦ ?_⟩
      rcases List.mem_map.1 ht with ⟨t', ht', rfl⟩
      exact hLw t' ht'
  have htermVal_zero_of_lt : ∀ (t : Term) (w : MvPolynomial X ℕ),
      ord.lt (termWt t) w → termVal t w = 0 := by
    intro t w hlt
    by_contra hw0
    have hu' : w ∈ (circAdd (monomialMul t.1.2.2.1 t.1.2.1) t.1.2.2.2).support :=
      Finsupp.support_smul (Finsupp.mem_support_iff.2 hw0)
    have hlm_t : ord.leadingMonomial (circAdd (monomialMul t.1.2.2.1 t.1.2.1) t.1.2.2.2) =
        termWt t :=
      ord.leadingMonomial_circAdd_monomialMul _ _ (hGS.1 _ t.2).ne_zero
    have hne_tw : w ≠ termWt t := fun heq ↦ ord.irrefl w (heq ▸ hlt)
    exact ord.asymm hlt (hlm_t ▸ ord.lt_leadingMonomial hu' (hlm_t.symm ▸ hne_tw))
  have hlist_zero_of_lt : ∀ (M : List Term) (w : MvPolynomial X ℕ),
      (∀ t ∈ M, ord.lt (termWt t) w) → (M.map termVal).sum w = 0 := by
    intro M w
    induction M with
    | nil => intro _; simp
    | cons t ts ihM =>
      intro hM
      simp [htermVal_zero_of_lt t w (hM t List.mem_cons_self),
        ihM fun s hs ↦ hM s (List.mem_cons_of_mem t hs)]
  let P : MvPolynomial X ℕ → Prop := fun w ↦
    ∀ L : List Term, (∀ t ∈ L, termWt t = w ∨ ord.lt (termWt t) w) →
      (L.map termVal).sum ≠ 0 →
      ∃ r ∈ R, ∃ a : X →₀ ℕ, ∃ u : MvPolynomial X ℕ,
        ord.leadingMonomial (L.map termVal).sum =
          MvPolynomial.monomial a 1 * ord.leadingMonomial r + u
  have hP : ∀ w, P w := fun w ↦ WellFounded.induction (C := P) ord.wf w fun w ih ↦ by
    suffices ∀ m : ℕ, ∀ L : List Term,
        (∀ t ∈ L, termWt t = w ∨ ord.lt (termWt t) w) →
        L.countP (fun t ↦ decide (termWt t = w)) ≤ m →
        (L.map termVal).sum ≠ 0 →
        ∃ r ∈ R, ∃ a : X →₀ ℕ, ∃ u : MvPolynomial X ℕ,
          ord.leadingMonomial (L.map termVal).sum =
            MvPolynomial.monomial a 1 * ord.leadingMonomial r + u by
      intro L hLw hne
      exact this _ L hLw le_rfl hne
    intro m
    induction m with
    | zero =>
      intro L hLw hcnt hne
      have hstrict : ∀ t ∈ L, ord.lt (termWt t) w := by
        intro t ht
        rcases hLw t ht with heq | hlt
        · have hpos : 0 < L.countP (fun t ↦ decide (termWt t = w)) :=
            List.countP_pos_iff.2 ⟨t, ht, by simp [heq]⟩
          omega
        · exact hlt
      have hLne : L ≠ [] := fun h0 ↦ hne (by simp [h0])
      obtain ⟨w', ⟨t₀, ht₀, rfl⟩, hw'⟩ := list_exists_max_wt ord termWt L hLne
      exact ih (termWt t₀) (hstrict t₀ ht₀) L hw' hne
    | succ m ihm =>
      intro L hLw hcnt hne
      set f := (L.map termVal).sum
      have hsupp_le : ∀ u ∈ f.support, u = w ∨ ord.lt u w := by
        intro u hu
        have hmem_exists : ∀ M : List Term, u ∈ (M.map termVal).sum.support →
            ∃ t ∈ M, u ∈ (termVal t).support := by
          intro M
          induction M with
          | nil => simp
          | cons t ts ihM =>
            intro h
            simp only [List.map_cons, List.sum_cons] at h
            rcases Finset.mem_union.1 (Finsupp.support_add h) with h1 | h2
            · exact ⟨t, List.mem_cons_self, h1⟩
            · obtain ⟨t', ht', hu'⟩ := ihM h2
              exact ⟨t', List.mem_cons_of_mem t ht', hu'⟩
        obtain ⟨t, ht, hut⟩ := hmem_exists L hu
        have hlm_t : ord.leadingMonomial (circAdd (monomialMul t.1.2.2.1 t.1.2.1) t.1.2.2.2) =
            termWt t :=
          ord.leadingMonomial_circAdd_monomialMul _ _ (hGS.1 _ t.2).ne_zero
        have hu' : u ∈ (circAdd (monomialMul t.1.2.2.1 t.1.2.1) t.1.2.2.2).support :=
          Finsupp.support_smul hut
        by_cases htu : u = termWt t
        · exact htu ▸ hLw t ht
        · right
          have hlt1 : ord.lt u (termWt t) := by
            rw [← hlm_t]
            exact ord.lt_leadingMonomial hu' (hlm_t.symm ▸ htu)
          rcases hLw t ht with heq | hlt2
          · exact heq ▸ hlt1
          · exact ord.trans hlt1 hlt2
      by_cases hfw : f w ≠ 0
      · have hlm_f : ord.leadingMonomial f = w := by
          apply ord.leadingMonomial_eq_of_isLeadingMonomial
          rw [ord.isLeadingMonomial_iff]
          refine ⟨Finsupp.mem_support_iff.2 hfw, fun u hu hne_u ↦ ?_⟩
          rcases hsupp_le u hu with rfl | hlt
          · exact (hne_u rfl).elim
          · exact hlt
        have hex_wt : ∃ t ∈ L, termWt t = w := by
          by_contra hnone
          push Not at hnone
          exact hfw (hlist_zero_of_lt L w fun t ht ↦ (hLw t ht).resolve_left (hnone t ht))
        obtain ⟨t, _, htw⟩ := hex_wt
        exact ⟨t.1.2.1, t.2, t.1.2.2.1, t.1.2.2.2, hlm_f.trans htw.symm⟩
      · push Not at hfw
        let top := L.filter (fun t ↦ decide (termWt t = w))
        let rest := L.filter (fun t ↦ !decide (termWt t = w))
        have htop_cnt : top.length = L.countP (fun t ↦ decide (termWt t = w)) := by
          exact (List.countP_eq_length_filter ..).symm
        have hsplit : (L.map termVal).sum = (top.map termVal).sum + (rest.map termVal).sum := by
          have hgen : ∀ M : List Term, (M.map termVal).sum =
              ((M.filter (fun t ↦ decide (termWt t = w))).map termVal).sum +
              ((M.filter (fun t ↦ !decide (termWt t = w))).map termVal).sum := by
            intro M
            induction M with
            | nil => simp
            | cons t ts ihM =>
              by_cases htw : termWt t = w
              · simp only [List.map_cons, List.sum_cons, List.filter_cons, decide_eq_true htw,
                  Bool.not_true, ↓reduceIte, Bool.false_eq_true]
                rw [ihM, add_assoc]
              · simp only [List.map_cons, List.sum_cons, List.filter_cons, decide_eq_false htw,
                  Bool.not_false, Bool.false_eq_true, ↓reduceIte]
                rw [ihM]; abel
          exact hgen L
        cases htop_eq : top with
        | nil =>
          have hcnt0 : L.countP (fun t ↦ decide (termWt t = w)) = 0 := by
            rw [← htop_cnt, htop_eq]; rfl
          exact ihm L hLw (by omega) hne
        | cons t₁ top' =>
          cases htop'_eq : top' with
          | nil =>
            have ht₁_top : t₁ ∈ top := by rw [htop_eq]; exact List.mem_cons_self
            have ht₁_wt : termWt t₁ = w := of_decide_eq_true (List.mem_filter.1 ht₁_top).2
            have hrest_zero : (rest.map termVal).sum w = 0 :=
              hlist_zero_of_lt rest w fun t ht ↦
                (hLw t (List.mem_filter.1 ht).1).resolve_left
                  (of_decide_eq_false (by simpa using (List.mem_filter.1 ht).2))
            have ht₁_coeff : t₁.1.1 = 0 := by
              have h1 : f w = termVal t₁ w + (rest.map termVal).sum w := by
                simp [f, hsplit, htop_eq, htop'_eq]
              have hmon := ord.isMonic_circAdd
                (ord.isMonic_monomialMul t₁.1.2.2.1 (hGS.1 t₁.1.2.1 t₁.2)) t₁.1.2.2.2
              have hlm_t₁ :
                  ord.leadingMonomial (circAdd (monomialMul t₁.1.2.2.1 t₁.1.2.1) t₁.1.2.2.2) = w :=
                (ord.leadingMonomial_circAdd_monomialMul _ _ (hGS.1 _ t₁.2).ne_zero).trans ht₁_wt
              have hval : termVal t₁ w = t₁.1.1 := by
                change t₁.1.1 * (circAdd (monomialMul t₁.1.2.2.1 t₁.1.2.1) t₁.1.2.2.2) w = t₁.1.1
                rw [← hlm_t₁, hmon.leadingCoeff_eq_one, mul_one]
              rw [hval, hrest_zero, add_zero] at h1
              exact h1.symm.trans hfw
            have hrest_eq : (rest.map termVal).sum = f := by
              simp [f, hsplit, htop_eq, htop'_eq, termVal, ht₁_coeff]
            have hrest_cnt : rest.countP (fun t ↦ decide (termWt t = w)) ≤ m := by
              have h0 : rest.countP (fun t ↦ decide (termWt t = w)) = 0 := by
                rw [List.countP_eq_zero]
                intro t ht
                simpa using (List.mem_filter.1 ht).2
              omega
            rw [← hrest_eq]
            exact ihm rest (fun t ht ↦ hLw t (List.mem_filter.1 ht).1) hrest_cnt
              (hrest_eq.symm ▸ hne)
          | cons t₂ top'' =>
            have ht₁_top : t₁ ∈ top := by rw [htop_eq]; exact List.mem_cons_self
            have ht₂_top : t₂ ∈ top := by
              rw [htop_eq, htop'_eq]; exact List.mem_cons_of_mem t₁ List.mem_cons_self
            have ht₁_wt : termWt t₁ = w := of_decide_eq_true (List.mem_filter.1 ht₁_top).2
            have ht₂_wt : termWt t₂ = w := of_decide_eq_true (List.mem_filter.1 ht₂_top).2
            have hdiff_triv := normalWord_sub_isTrivialMod ord hGS t₁.2 t₂.2 ht₁_wt ht₂_wt
            obtain ⟨L_low, hL_low_sum, hL_low_lt⟩ := htriv_list w _
              (isTrivialMod_smul ord R w t₁.1.1 hdiff_triv)
            let t₂' : Term := ⟨(t₁.1.1 + t₂.1.1, t₂.1.2), t₂.2⟩
            let L' : List Term := t₂' :: (top'' ++ L_low ++ rest)
            have hL'_sum : (L'.map termVal).sum = f := by
              have hcomb : termVal t₁ + termVal t₂ = termVal t₂' + (L_low.map termVal).sum := by
                rw [hL_low_sum]
                simp only [termVal, t₂', smul_sub, add_smul]
                abel
              have htop_sum : (top.map termVal).sum =
                  termVal t₁ + termVal t₂ + (top''.map termVal).sum := by
                simp [htop_eq, htop'_eq, add_assoc]
              simp only [L', List.map_cons, List.sum_cons, List.map_append, List.sum_append]
              rw [show f = (top.map termVal).sum + (rest.map termVal).sum from hsplit, htop_sum,
                hcomb]
              abel
            have hL'_wt : ∀ t ∈ L', termWt t = w ∨ ord.lt (termWt t) w := by
              intro t ht
              rcases List.mem_cons.1 ht with rfl | ht
              · exact Or.inl ht₂_wt
              · rcases List.mem_append.1 ht with ht | ht
                · rcases List.mem_append.1 ht with ht | ht
                  · have hmem : t ∈ top := by
                      rw [htop_eq, htop'_eq]
                      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)
                    exact Or.inl (of_decide_eq_true (List.mem_filter.1 hmem).2)
                  · exact Or.inr (hL_low_lt t ht)
                · exact hLw t (List.mem_filter.1 ht).1
            have hL'_cnt : L'.countP (fun t ↦ decide (termWt t = w)) ≤ m := by
              have hc_low : L_low.countP (fun t ↦ decide (termWt t = w)) = 0 := by
                rw [List.countP_eq_zero]
                intro t ht
                simp only [decide_eq_true_eq]
                exact fun heq ↦ ord.irrefl w (heq ▸ hL_low_lt t ht)
              have hc_rest : rest.countP (fun t ↦ decide (termWt t = w)) = 0 := by
                rw [List.countP_eq_zero]
                intro t ht
                simpa using (List.mem_filter.1 ht).2
              have hc_top'' : top''.countP (fun t ↦ decide (termWt t = w)) ≤ top''.length :=
                List.countP_le_length
              have hlen : top.length = top''.length + 2 := by simp [htop_eq, htop'_eq]
              simp only [L', List.countP_cons, List.countP_append, hc_low, hc_rest, add_zero]
              rw [decide_eq_true ht₂_wt]
              simp only [↓reduceIte]
              omega
            rw [← hL'_sum]
            exact ihm L' hL'_wt hL'_cnt (hL'_sum.symm ▸ hne)
  intro f hf hne
  obtain ⟨L, hL⟩ := hrepr f hf
  have hLne : L ≠ [] := fun h0 ↦ hne (hL ▸ by simp [h0])
  obtain ⟨w, _, hw⟩ := list_exists_max_wt ord termWt L hLne
  rw [← hL]
  exact hP w L hw (hL.symm ▸ hne)

/-- Direction `(2) ⇒ (1)` of Lemma 2.1. -/
private theorem cd_two_imp_one [CommRing k] (ord : SemiringMonomialOrder X)
    {R : Set (SemiringAlgebra k X)} (hR : ∀ r ∈ R, ord.IsMonic r)
    (h2 : ∀ f ∈ semiringIdeal R, f ≠ 0 →
      ∃ r ∈ R, ∃ a : X →₀ ℕ, ∃ u : MvPolynomial X ℕ,
        ord.leadingMonomial f = MvPolynomial.monomial a 1 * ord.leadingMonomial r + u) :
    IsGroebnerShirshovBasis ord R := by
  have htriv_of_lt : ∀ w : MvPolynomial X ℕ, ∀ h ∈ semiringIdeal R,
      (h ≠ 0 → ord.lt (ord.leadingMonomial h) w) → IsTrivialMod ord R w h := by
    intro w
    let P : MvPolynomial X ℕ → Prop := fun v ↦
      ∀ h ∈ semiringIdeal R, (h ≠ 0 → ord.leadingMonomial h = v) →
        (h ≠ 0 → ord.lt v w) → IsTrivialMod ord R w h
    have hP : ∀ v, P v := fun v ↦
      WellFounded.induction (C := P) ord.wf v fun v ih h hh hhv hvlt ↦ by
      by_cases h0 : h = 0
      · rw [h0]; exact isTrivialMod_zero ord R w
      · have hlm : ord.leadingMonomial h = v := hhv h0
        obtain ⟨r, hr, a, u, hdiv⟩ := h2 h hh h0
        set p := circAdd (monomialMul a r) u
        have hp_monic : ord.IsMonic p := ord.isMonic_circAdd (ord.isMonic_monomialMul a (hR r hr)) u
        have hlm_p : ord.leadingMonomial p = v := by
          rw [ord.leadingMonomial_circAdd_monomialMul a u (hR r hr).ne_zero, ← hdiv, hlm]
        have hp_triv : IsTrivialMod ord R w (h v • p) := by
          refine isTrivialMod_smul ord R w (h v) (Submodule.subset_span ⟨r, hr, a, u, ?_, rfl⟩)
          rw [← hdiv, hlm]
          exact hvlt h0
        set h' := h - h v • p
        have hh'_id : h' ∈ semiringIdeal R :=
          Submodule.sub_mem _ hh (Submodule.smul_mem _ (h v) (generator_mem_semiringIdeal hr a u))
        by_cases hh'0 : h' = 0
        · exact (sub_eq_zero.1 hh'0) ▸ hp_triv
        · have hlt' : ord.lt (ord.leadingMonomial h') v := by
            rw [← hlm]
            have hsub := ord.leadingMonomial_sub_smul_lt h0 hp_monic (hlm_p.trans hlm.symm)
            simpa [h', hlm] using hsub (by simpa [h', hlm] using hh'0)
          have hh'_triv := ih (ord.leadingMonomial h') hlt' h' hh'_id (fun _ ↦ rfl)
            (fun _ ↦ ord.trans hlt' (hvlt h0))
          rw [show h = h v • p + h' by simp [h']]
          exact isTrivialMod_add ord R w hp_triv hh'_triv
    intro h hh hlt
    exact hP (ord.leadingMonomial h) h hh (fun _ ↦ rfl) hlt
  refine ⟨hR, fun f hf g hg u_i _ v_j _ ↦ ?_⟩
  apply htriv_of_lt _ _
    (semiringIdeal_mono (by intro x hx; rcases hx with rfl | rfl <;> assumption)
      (composition_mem_semiringIdeal ord f g u_i v_j))
  exact fun hne ↦ leadingMonomial_composition_lt ord (hR f hf) (hR g hg) u_i v_j hne

/-- Direction `(2) ⇒ (3)` of Lemma 2.1. -/
private theorem cd_two_imp_three [CommRing k] (ord : SemiringMonomialOrder X)
    {R : Set (SemiringAlgebra k X)} (hR : ∀ r ∈ R, ord.IsMonic r)
    (h2 : ∀ f ∈ semiringIdeal R, f ≠ 0 →
      ∃ r ∈ R, ∃ a : X →₀ ℕ, ∃ u : MvPolynomial X ℕ,
        ord.leadingMonomial f = MvPolynomial.monomial a 1 * ord.leadingMonomial r + u) :
    LinearIndependent k (irrQuotVec k ord R) ∧
      Submodule.span k (Set.range (irrQuotVec k ord R)) = ⊤ := by
  classical
  refine ⟨?_, span_irrQuotVec_eq_top ord hR⟩
  rw [linearIndependent_iff]
  intro l hl
  set f : SemiringAlgebra k X := l.sum fun w c ↦ Finsupp.single w.1 c
  have hf_map : (Submodule.Quotient.mk f : SemiringAlgebraQuot k X R) = 0 := by
    have hlc : Finsupp.linearCombination k (irrQuotVec k ord R) l =
        Submodule.Quotient.mk f := by
      rw [Finsupp.linearCombination_apply]
      change (∑ w ∈ l.support, l w • irrQuotVec k ord R w) =
        (semiringIdeal R).mkQ (∑ w ∈ l.support, Finsupp.single w.1 (l w))
      rw [map_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      change l w • (semiringIdeal R).mkQ (Finsupp.single w.1 1) =
        (semiringIdeal R).mkQ (Finsupp.single w.1 (l w))
      rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact hlc.symm.trans hl
  have hf_mem : f ∈ semiringIdeal R := (Submodule.Quotient.mk_eq_zero _).1 hf_map
  have hf_zero : f = 0 := by
    by_contra hne
    obtain ⟨r, hr, a, u, hlm⟩ := h2 f hf_mem hne
    have hsupp := ord.leadingMonomial_mem_support hne
    have hmem_irr : ord.leadingMonomial f ∈ Irr ord R := by
      have hsub : f.support ⊆ l.support.image Subtype.val := by
        intro u hu
        rw [Finsupp.mem_support_iff] at hu
        have hsum : f u = ∑ w ∈ l.support, (Finsupp.single w.1 (l w)) u := by
          simp only [f, Finsupp.sum, Finset.sum_apply']
        rw [hsum] at hu
        obtain ⟨w, hw, hw0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
        have hwu : u = w.1 := mem_support_single_eq (Finsupp.mem_support_iff.2 hw0)
        exact Finset.mem_image.2 ⟨w, hw, hwu.symm⟩
      obtain ⟨w, _, hw_eq⟩ := Finset.mem_image.1 (hsub hsupp)
      exact hw_eq ▸ w.2
    exact hmem_irr r hr a u hlm
  ext w
  have hval : f w.1 = l w := by
    simp only [f, Finsupp.sum, Finset.sum_apply']
    by_cases hw : w ∈ l.support
    · rw [Finset.sum_eq_single w]
      · simp
      · intro w' _ hne'
        have hne_val : w.1 ≠ w'.1 := fun h ↦ hne' (Subtype.ext h.symm)
        exact Finsupp.single_eq_of_ne hne_val
      · intro hnot
        exact (hnot hw).elim
    · rw [Finsupp.notMem_support_iff.1 hw]
      refine Finset.sum_eq_zero fun w' hw' ↦ ?_
      have hne_val : w.1 ≠ w'.1 := fun h ↦ hw (Subtype.ext h ▸ hw')
      exact Finsupp.single_eq_of_ne hne_val
  rw [← hval, hf_zero, Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_zero, Pi.zero_apply]

/-- Direction `(3) ⇒ (2)` of Lemma 2.1 (linear independence of `Irr(R)` alone suffices). -/
private theorem cd_three_imp_two [CommRing k] (ord : SemiringMonomialOrder X)
    {R : Set (SemiringAlgebra k X)} (hR : ∀ r ∈ R, ord.IsMonic r)
    (hli : LinearIndependent k (irrQuotVec k ord R)) :
    ∀ f ∈ semiringIdeal R, f ≠ 0 →
      ∃ r ∈ R, ∃ a : X →₀ ℕ, ∃ u : MvPolynomial X ℕ,
        ord.leadingMonomial f = MvPolynomial.monomial a 1 * ord.leadingMonomial r + u := by
  classical
  intro f hf hne
  by_contra hnot
  push Not at hnot
  have hlm_irr : ord.leadingMonomial f ∈ Irr ord R := fun r hr a u ↦ hnot r hr a u
  set w := ord.leadingMonomial f
  set tail := f - Finsupp.single w (f w)
  by_cases htail0 : tail = 0
  · have hsingle : Finsupp.single w (f w) ∈ semiringIdeal R := (sub_eq_zero.1 htail0) ▸ hf
    have hmk : f w • irrQuotVec k ord R ⟨w, hlm_irr⟩ = 0 := by
      change f w • (semiringIdeal R).mkQ (Finsupp.single w 1) = 0
      rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      exact (Submodule.Quotient.mk_eq_zero _).2 hsingle
    have hlc_zero : f w = 0 := by
      have hlin := linearIndependent_iff.1 hli (Finsupp.single ⟨w, hlm_irr⟩ (f w))
      have h0 : Finsupp.linearCombination k (irrQuotVec k ord R)
          (Finsupp.single ⟨w, hlm_irr⟩ (f w)) = 0 := by
        simpa using hmk
      have := congrArg (fun l : Irr ord R →₀ k ↦ l ⟨w, hlm_irr⟩) (hlin h0)
      simpa using this
    exact ord.coeff_leadingMonomial_ne_zero hne hlc_zero
  · obtain ⟨g, hg_irr, htg, hg_le⟩ := exists_irr_congr_le ord hR tail
    have htail_lt : ord.lt (ord.leadingMonomial tail) w := by
      have hmem := ord.leadingMonomial_mem_support htail0
      have hne_w : ord.leadingMonomial tail ≠ w := fun heq ↦
        Finsupp.mem_support_iff.1 hmem (heq ▸ by simp [tail])
      have hmem_f : ord.leadingMonomial tail ∈ f.support := by
        rw [Finsupp.mem_support_iff] at hmem ⊢
        simpa [tail, hne_w] using hmem
      exact ord.lt_leadingMonomial hmem_f hne_w
    have hg_lt : ∀ u ∈ g.support, ord.lt u w := by
      intro u hu
      rcases hg_le u hu htail0 with rfl | hlt
      · exact htail_lt
      · exact ord.trans hlt htail_lt
    set h := Finsupp.single w (f w) + g
    have hh_mem : h ∈ semiringIdeal R := by
      rw [show h = f - (tail - g) by simp only [h, tail]; abel]
      exact Submodule.sub_mem _ hf htg
    have hh_supp : (h.support : Set (MvPolynomial X ℕ)) ⊆ Irr ord R := by
      intro u hu
      rcases Finset.mem_union.1 (Finsupp.support_add hu) with huw | hug
      · exact (mem_support_single_eq huw) ▸ hlm_irr
      · exact hg_irr hug
    let l : Irr ord R →₀ k :=
      h.sum fun u c ↦ if hu : u ∈ Irr ord R then Finsupp.single ⟨u, hu⟩ c else 0
    have hl_lc : Finsupp.linearCombination k (irrQuotVec k ord R) l = 0 := by
      have hl_eq : Finsupp.linearCombination k (irrQuotVec k ord R) l =
          Submodule.Quotient.mk h := by
        simp only [l, Finsupp.sum, map_sum]
        conv_rhs => rw [← Finsupp.sum_single h, Finsupp.sum]
        change (∑ u ∈ h.support, Finsupp.linearCombination k (irrQuotVec k ord R)
            (if hu : u ∈ Irr ord R then Finsupp.single ⟨u, hu⟩ (h u) else 0)) =
          (semiringIdeal R).mkQ (∑ u ∈ h.support, Finsupp.single u (h u))
        rw [map_sum]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hu_irr : u ∈ Irr ord R := hh_supp hu
        rw [dite_eq_left hu_irr, Finsupp.linearCombination_single]
        change h u • (semiringIdeal R).mkQ (Finsupp.single u 1) =
          (semiringIdeal R).mkQ (Finsupp.single u (h u))
        rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hl_eq, Submodule.Quotient.mk_eq_zero]
      exact hh_mem
    have hl_zero : l = 0 := linearIndependent_iff.1 hli l hl_lc
    have hgw : g w = 0 := by
      by_contra hgw_ne
      exact ord.irrefl w (hg_lt w (Finsupp.mem_support_iff.2 hgw_ne))
    have hhw : h w = f w := by simp [h, hgw]
    have hhw_ne : h w ≠ 0 := hhw ▸ ord.coeff_leadingMonomial_ne_zero hne
    have hlw : l ⟨w, hlm_irr⟩ = h w := by
      simp only [l, Finsupp.sum, Finset.sum_apply']
      rw [Finset.sum_eq_single w]
      · simp [hlm_irr]
      · intro u hu hne_u
        simp only [hh_supp hu, ↓reduceDIte]
        exact Finsupp.single_eq_of_ne (fun heq ↦ hne_u (congrArg Subtype.val heq).symm)
      · intro hnot
        exact (hnot (Finsupp.mem_support_iff.2 hhw_ne)).elim
    exact hhw_ne (by rw [← hlw, hl_zero, Finsupp.coe_zero, Pi.zero_apply])

/-- **Lemma 2.1** (Composition-Diamond lemma for commutative semirings; Bokut–Chen–Mo 2013,
Theorem 4.4): for any set `R` of monic polynomials in `k Rig[X]` and any monomial ordering `<`
on `Rig[X]`, the following are equivalent:
1. `R` is a Gröbner-Shirshov basis in `k Rig[X]`.
2. Every nonzero `f ∈ Id(R)` has `f̄ = a · r̄ ∘ u` for some `r ∈ R`, `a ∈ [X]`, `u ∈ Rig[X]`.
3. `Irr(R)` maps to a `k`-linear basis of `k Rig[X | R] = k Rig[X] / Id(R)`. -/
theorem lemma2_1_compositionDiamond [Field k] (ord : SemiringMonomialOrder X)
    {R : Set (SemiringAlgebra k X)} (hR : ∀ r ∈ R, ord.IsMonic r) :
    List.TFAE
      [ IsGroebnerShirshovBasis ord R,
        ∀ f ∈ semiringIdeal R, f ≠ 0 →
          ∃ r ∈ R, ∃ a : X →₀ ℕ, ∃ u : MvPolynomial X ℕ,
            ord.leadingMonomial f = MvPolynomial.monomial a 1 * ord.leadingMonomial r + u,
        LinearIndependent k (irrQuotVec k ord R) ∧
          Submodule.span k (Set.range (irrQuotVec k ord R)) = ⊤ ] := by
  tfae_have 1 → 2 := fun h ↦ cd_one_imp_two ord h
  tfae_have 2 → 3 := fun h ↦ cd_two_imp_three ord hR h
  tfae_have 3 → 2 := fun h ↦ cd_three_imp_two ord hR h.1
  tfae_have 2 → 1 := fun h ↦ cd_two_imp_one ord hR h
  tfae_finish

/-- Direct characterization: if `R` consists of monic polynomials and the images of `Irr(R)` in
`k Rig[X | R]` are `k`-linearly independent, then `R` is a Gröbner-Shirshov basis. -/
theorem isGroebnerShirshovBasis_of_linearIndependent_irr [CommRing k]
    (ord : SemiringMonomialOrder X) {R : Set (SemiringAlgebra k X)}
    (hR : ∀ r ∈ R, ord.IsMonic r) (hli : LinearIndependent k (irrQuotVec k ord R)) :
    IsGroebnerShirshovBasis ord R :=
  cd_two_imp_one ord hR (cd_three_imp_two ord hR hli)

/-- The canonical `k`-linear basis `Irr(R)` of `k Rig[X | R]` for a Gröbner-Shirshov basis `R`. -/
noncomputable def irrBasis [CommRing k] (ord : SemiringMonomialOrder X)
    {R : Set (SemiringAlgebra k X)} (hGS : IsGroebnerShirshovBasis ord R) :
    Module.Basis (Irr ord R) k (SemiringAlgebraQuot k X R) :=
  let h3 := cd_two_imp_three ord hGS.1 (cd_one_imp_two ord hGS)
  Module.Basis.mk h3.1 (le_of_eq h3.2.symm)

theorem irrBasis_apply [CommRing k] (ord : SemiringMonomialOrder X)
    {R : Set (SemiringAlgebra k X)} (hGS : IsGroebnerShirshovBasis ord R) (w : Irr ord R) :
    irrBasis ord hGS w = Submodule.Quotient.mk (Finsupp.single w.1 1) := by
  simp [irrBasis, irrQuotVec]

/-- Normal-form bijection for a congruence presentation: if `R = relPolys k r` is a
Gröbner-Shirshov basis, then `Irr(R)` maps bijectively onto the quotient semiring
`Rig[X] / ≡_r`. -/
theorem irr_bijective_to_quotient [Field k] (ord : SemiringMonomialOrder X)
    {r : MvPolynomial X ℕ → MvPolynomial X ℕ → Prop}
    (hGS : IsGroebnerShirshovBasis ord (relPolys k r)) :
    Function.Bijective (fun w : Irr ord (relPolys k r) ↦ (ringConGen r).mk' w.1) := by
  classical
  have h3 := cd_two_imp_three ord hGS.1 (cd_one_imp_two ord hGS)
  constructor
  · intro w₁ w₂ heq
    have hrel : ringConGen r w₁.1 w₂.1 :=
      (ringConGen r).eq.1 (by simpa [RingCon.coe_mk'] using heq)
    have hsub : Finsupp.single w₁.1 (1 : k) - Finsupp.single w₂.1 1 ∈
        semiringIdeal (relPolys k r) :=
      (ringConGen_iff_sub_mem_semiringIdeal r w₁.1 w₂.1).1 hrel
    have hq : irrQuotVec k ord (relPolys k r) w₁ = irrQuotVec k ord (relPolys k r) w₂ :=
      (Submodule.Quotient.eq _).2 hsub
    exact h3.1.injective hq
  · intro q
    obtain ⟨w, rfl⟩ := (ringConGen r).mk'_surjective q
    obtain ⟨g, hg_irr, hwg, _⟩ := exists_irr_congr_le ord hGS.1 (Finsupp.single w (1 : k))
    have hmap : congrQuotLinearMap (k := k) (ringConGen r) (Finsupp.single w 1 - g) = 0 := by
      rw [← LinearMap.mem_ker, ker_congrQuotLinearMap_eq_semiringIdeal]
      exact hwg
    have hg_map : congrQuotLinearMap (k := k) (ringConGen r) g =
        Finsupp.single ((ringConGen r).mk' w) (1 : k) := by
      have hsub0 : congrQuotLinearMap (k := k) (ringConGen r) (Finsupp.single w 1) =
          congrQuotLinearMap (k := k) (ringConGen r) g :=
            sub_eq_zero.1 (by simpa [map_sub] using hmap)
      rw [← hsub0, congrQuotLinearMap_apply, Finsupp.mapDomain_single]
    have hne : congrQuotLinearMap (k := k) (ringConGen r) g ((ringConGen r).mk' w) ≠ 0 := by
      rw [hg_map, Finsupp.single_eq_same]
      exact one_ne_zero
    rw [congrQuotLinearMap_apply, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum] at hne
    obtain ⟨u, hu, hu0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have huq : (ringConGen r).mk' u = (ringConGen r).mk' w :=
      (mem_support_single_eq (Finsupp.mem_support_iff.2 hu0)).symm
    exact ⟨⟨u, hg_irr hu⟩, huq⟩

/-- A `k`-subspace of `k Rig[X]` closed under `monomialMul` and `circAdd` (a semiring-algebra
ideal). -/
def IsSemiringIdeal [CommRing k] (I : Submodule k (SemiringAlgebra k X)) : Prop :=
  (∀ (a : X →₀ ℕ) {f}, f ∈ I → monomialMul a f ∈ I) ∧
  (∀ {f} (u : MvPolynomial X ℕ), f ∈ I → circAdd f u ∈ I)

theorem isSemiringIdeal_semiringIdeal [CommRing k] (R : Set (SemiringAlgebra k X)) :
    IsSemiringIdeal (semiringIdeal R) :=
  ⟨fun a _ hf ↦ monomialMul_mem_semiringIdeal a hf,
   fun u hf ↦ circAdd_mem_semiringIdeal hf u⟩

/-- Existence and uniqueness of the reduced Gröbner-Shirshov basis for any semiring-algebra
ideal `I` of `k Rig[X]` (Section 2, Bokut–Chen–Mo 2013, Theorem 3.5). -/
theorem existsUnique_reducedGroebnerShirshovBasis [Field k] (ord : SemiringMonomialOrder X)
    {I : Submodule k (SemiringAlgebra k X)} (hI : IsSemiringIdeal I) :
    ∃! R : Set (SemiringAlgebra k X),
      semiringIdeal R = I ∧ IsReducedGroebnerShirshovBasis ord R := by
  classical
  let L : Set (MvPolynomial X ℕ) := { w | ∃ f ∈ I, f ≠ 0 ∧ ord.leadingMonomial f = w }
  let M : Set (MvPolynomial X ℕ) :=
    { w ∈ L | ∀ v ∈ L, (∃ (a : X →₀ ℕ) (u : MvPolynomial X ℕ),
        w = MvPolynomial.monomial a 1 * v + u) → v = w }
  have hL_div : ∀ w ∈ L, ∃ v ∈ M, ∃ (a : X →₀ ℕ) (u : MvPolynomial X ℕ),
      w = MvPolynomial.monomial a 1 * v + u := by
    let P : MvPolynomial X ℕ → Prop := fun w ↦ w ∈ L →
      ∃ v ∈ M, ∃ (a : X →₀ ℕ) (u : MvPolynomial X ℕ), w = MvPolynomial.monomial a 1 * v + u
    exact fun w ↦ WellFounded.induction (C := P) ord.wf w fun w ih hw ↦ by
      by_cases hwM : w ∈ M
      · exact ⟨w, hwM, 0, 0, by simp⟩
      · simp only [M, Set.mem_ofPred_eq, hw, true_and, not_forall] at hwM
        obtain ⟨v, hvL, ⟨a, u, hwv⟩, hne⟩ := hwM
        obtain ⟨v₀, hv₀M, b, z, hv_eq⟩ := ih v (ord.lt_of_div_ne a u hwv hne) hvL
        refine ⟨v₀, hv₀M, a + b, MvPolynomial.monomial a 1 * z + u, ?_⟩
        rw [hwv, hv_eq, mul_add, ← mul_assoc, MvPolynomial.monomial_mul_monomial, one_mul,
          add_assoc]
  have hex_rem : ∀ f : SemiringAlgebra k X,
      ∃ g : SemiringAlgebra k X, (g.support : Set (MvPolynomial X ℕ)) ⊆ Lᶜ ∧ f - g ∈ I ∧
        (∀ u ∈ g.support, f ≠ 0 →
          u = ord.leadingMonomial f ∨ ord.lt u (ord.leadingMonomial f)) := by
    let P : MvPolynomial X ℕ → Prop := fun w ↦
      ∀ f : SemiringAlgebra k X, (f ≠ 0 → ord.leadingMonomial f = w) →
        ∃ g : SemiringAlgebra k X, (g.support : Set (MvPolynomial X ℕ)) ⊆ Lᶜ ∧ f - g ∈ I ∧
          (∀ u ∈ g.support, f ≠ 0 → u = w ∨ ord.lt u w)
    have hP : ∀ w, P w := fun w ↦ WellFounded.induction (C := P) ord.wf w fun w ih f hfw ↦ by
      by_cases hf : f = 0
      · exact ⟨0, by simp, by simp [hf], fun u hu ↦ by simp at hu⟩
      · have hlm : ord.leadingMonomial f = w := hfw hf
        by_cases hwL : w ∈ L
        · obtain ⟨p, hpI, hpne, hplm⟩ := hwL
          set p' := (p w)⁻¹ • p
          have hpw_ne : p w ≠ 0 := hplm ▸ ord.coeff_leadingMonomial_ne_zero hpne
          have hp'I : p' ∈ I := Submodule.smul_mem _ _ hpI
          have hlm_p' : ord.leadingMonomial p' = w := by
            apply ord.leadingMonomial_eq_of_isLeadingMonomial
            rw [ord.isLeadingMonomial_iff]
            refine ⟨?_, fun u hu hne_u ↦ ?_⟩
            · rw [Finsupp.mem_support_iff, Finsupp.smul_apply, smul_eq_mul, inv_mul_cancel₀ hpw_ne]
              exact one_ne_zero
            · rw [← hplm]
              exact ord.lt_leadingMonomial (Finsupp.support_smul hu) (hplm.symm ▸ hne_u)
          have hp'_monic : ord.IsMonic p' := ord.isMonic_iff.2 ⟨fun h0 ↦ by
            have := congrArg (fun q : SemiringAlgebra k X ↦ q w) h0
            simp [p', inv_mul_cancel₀ hpw_ne] at this,
            by rw [hlm_p', Finsupp.smul_apply, smul_eq_mul, inv_mul_cancel₀ hpw_ne]⟩
          set f₁ := f - f w • p'
          by_cases hf₁ : f₁ = 0
          · refine ⟨0, by simp, ?_, fun u hu ↦ by simp at hu⟩
            rw [sub_zero, sub_eq_zero.1 hf₁]; exact Submodule.smul_mem _ _ hp'I
          · have hlt₁ : ord.lt (ord.leadingMonomial f₁) w := by
              rw [← hlm]
              have := ord.leadingMonomial_sub_smul_lt hf hp'_monic (hlm_p'.trans hlm.symm)
              simpa [f₁, hlm] using this (by simpa [f₁, hlm] using hf₁)
            obtain ⟨g₁, hg₁_supp, hg₁_I, hg₁_le⟩ :=
              ih (ord.leadingMonomial f₁) hlt₁ f₁ (fun _ ↦ rfl)
            refine ⟨g₁, hg₁_supp, ?_, fun u hu _ ↦ Or.inr ?_⟩
            · rw [show f - g₁ = f w • p' + (f₁ - g₁) by simp only [f₁]; abel]
              exact Submodule.add_mem _ (Submodule.smul_mem _ _ hp'I) hg₁_I
            · rcases hg₁_le u hu hf₁ with rfl | hlt
              · exact hlt₁
              · exact ord.trans hlt hlt₁
        · set f₁ := f - Finsupp.single w (f w)
          by_cases hf₁ : f₁ = 0
          · refine ⟨Finsupp.single w (f w), fun u hu ↦ (mem_support_single_eq hu) ▸ hwL,
              by rw [show f - Finsupp.single w (f w) =
                f₁ from rfl, hf₁]; exact Submodule.zero_mem _,
              fun u hu _ ↦ Or.inl (mem_support_single_eq hu)⟩
          · have hlt₁ : ord.lt (ord.leadingMonomial f₁) w := by
              have hmem := ord.leadingMonomial_mem_support hf₁
              have hne_w : ord.leadingMonomial f₁ ≠ w := fun heq ↦
                Finsupp.mem_support_iff.1 hmem (heq ▸ by simp [f₁])
              have hmem_f : ord.leadingMonomial f₁ ∈ f.support := by
                rw [Finsupp.mem_support_iff] at hmem ⊢
                simpa [f₁, hne_w] using hmem
              rw [← hlm]
              exact ord.lt_leadingMonomial hmem_f (hlm.symm ▸ hne_w)
            obtain ⟨g₁, hg₁_supp, hg₁_I, hg₁_le⟩ :=
              ih (ord.leadingMonomial f₁) hlt₁ f₁ (fun _ ↦ rfl)
            refine ⟨Finsupp.single w (f w) + g₁, ?_, ?_, ?_⟩
            · intro u hu
              rcases Finset.mem_union.1 (Finsupp.support_add hu) with huw | hug
              · exact (mem_support_single_eq huw) ▸ hwL
              · exact hg₁_supp hug
            · rw [show f - (Finsupp.single w (f w) + g₁) = f₁ - g₁ by simp only [f₁]; abel]
              exact hg₁_I
            · intro u hu _
              rcases Finset.mem_union.1 (Finsupp.support_add hu) with huw | hug
              · exact Or.inl (mem_support_single_eq huw)
              · right
                rcases hg₁_le u hug hf₁ with rfl | hlt
                · exact hlt₁
                · exact ord.trans hlt hlt₁
    exact fun f ↦ hP (ord.leadingMonomial f) f (fun _ ↦ rfl)
  let R₀ : Set (SemiringAlgebra k X) :=
    { r | r ∈ I ∧ ord.IsMonic r ∧ ord.leadingMonomial r ∈ M ∧
      ∀ u ∈ r.support, u ≠ ord.leadingMonomial r → u ∉ L }
  have hR₀_exists : ∀ w ∈ M, ∃ r ∈ R₀, ord.leadingMonomial r = w := by
    intro w hwM
    obtain ⟨g, hg_supp, hwg_I, hg_le⟩ := hex_rem (Finsupp.single w (1 : k))
    have hgw : g w = 0 := by
      by_contra hgw_ne
      exact hg_supp (Finsupp.mem_support_iff.2 hgw_ne) hwM.1
    set r := Finsupp.single w (1 : k) - g
    have hr_ne : r ≠ 0 := fun h0 ↦ by
      have := congrArg (fun p : SemiringAlgebra k X ↦ p w) h0
      simp [r, hgw] at this
    have hsingle_ne : Finsupp.single w (1 : k) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
    have hlm_single : ord.leadingMonomial (Finsupp.single w (1 : k)) = w :=
      ord.leadingMonomial_single one_ne_zero
    have hr_lm : ord.leadingMonomial r = w := by
      apply ord.leadingMonomial_eq_of_isLeadingMonomial
      rw [ord.isLeadingMonomial_iff]
      refine ⟨?_, fun u hu hne_u ↦ ?_⟩
      · rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_eq_same, hgw, sub_zero]
        exact one_ne_zero
      · have hug : u ∈ g.support := by
          rw [Finsupp.mem_support_iff] at hu ⊢
          simpa [r, hne_u] using hu
        rcases hg_le u hug hsingle_ne with heq | hlt
        · exact (hne_u (heq.trans hlm_single)).elim
        · exact hlm_single ▸ hlt
    have hr_monic : ord.IsMonic r := ord.isMonic_iff.2 ⟨hr_ne, by
      rw [hr_lm, Finsupp.sub_apply, Finsupp.single_eq_same, hgw, sub_zero]⟩
    refine ⟨r, ⟨hwg_I, hr_monic, hr_lm ▸ hwM, fun u hu hne_u ↦ ?_⟩, hr_lm⟩
    have hug : u ∈ g.support := by
      rw [Finsupp.mem_support_iff] at hu ⊢
      simpa [r, hr_lm ▸ hne_u] using hu
    exact hg_supp hug
  have hR₀_le : semiringIdeal R₀ ≤ I := by
    rw [semiringIdeal_eq_span, Submodule.span_le]
    rintro _ ⟨r, hr, a, u, rfl⟩
    exact hI.2 u (hI.1 a hr.1)
  have hR₀_ideal : semiringIdeal R₀ = I := by
    apply le_antisymm hR₀_le
    intro f hfI
    obtain ⟨g, hg_irr, hfg, _⟩ := exists_irr_congr_le ord (fun r (hr : r ∈ R₀) ↦ hr.2.1) f
    have hgI : g ∈ I := by
      rw [show g = f - (f - g) by abel]
      exact Submodule.sub_mem _ hfI (hR₀_le hfg)
    have hg0 : g = 0 := by
      by_contra hgne
      obtain ⟨v, hvM, a, u, hdiv⟩ := hL_div _ ⟨g, hgI, hgne, rfl⟩
      obtain ⟨r, hrR₀, hrlm⟩ := hR₀_exists v hvM
      exact hg_irr (ord.leadingMonomial_mem_support hgne) r hrR₀ a u (by rw [hrlm, hdiv])
    simpa [hg0] using hfg
  have hR₀_gs : IsGroebnerShirshovBasis ord R₀ := by
    refine cd_two_imp_one ord (fun r hr ↦ hr.2.1) fun f hf hne ↦ ?_
    rw [hR₀_ideal] at hf
    obtain ⟨v, hvM, a, u, hdiv⟩ := hL_div (ord.leadingMonomial f) ⟨f, hf, hne, rfl⟩
    obtain ⟨r, hrR₀, hrlm⟩ := hR₀_exists v hvM
    exact ⟨r, hrR₀, a, u, by rw [hrlm, hdiv]⟩
  have hR₀_red : IsReducedGroebnerShirshovBasis ord R₀ := by
    refine ⟨hR₀_gs, fun r hr u hu s hs a z heq ↦ ?_⟩
    by_cases hur : u = ord.leadingMonomial r
    · have hsL : ord.leadingMonomial s ∈ L := ⟨s, hs.1.1, hs.1.2.1.ne_zero, rfl⟩
      have hlm_eq : ord.leadingMonomial s = ord.leadingMonomial r :=
        hr.2.2.1.2 (ord.leadingMonomial s) hsL ⟨a, z, hur ▸ heq⟩
      have hdiff_I : r - s ∈ I := Submodule.sub_mem _ hr.1 hs.1.1
      have hdiff_ne : r - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs.2)
      have hdiff_lm_L : ord.leadingMonomial (r - s) ∈ L := ⟨r - s, hdiff_I, hdiff_ne, rfl⟩
      have hdiff_lt : ord.lt (ord.leadingMonomial (r - s)) (ord.leadingMonomial r) :=
        ord.leadingMonomial_sub_lt hlm_eq.symm
          (hr.2.1.leadingCoeff_eq_one.trans hs.1.2.1.leadingCoeff_eq_one.symm) hdiff_ne
      have hmem_rs := ord.leadingMonomial_mem_support hdiff_ne
      rcases Finset.mem_union.1 (Finsupp.support_sub hmem_rs) with h1 | h2
      · exact hr.2.2.2 _ h1 (fun h ↦ ord.irrefl _ (h ▸ hdiff_lt)) hdiff_lm_L
      · exact hs.1.2.2.2 _ h2 (fun h ↦ ord.irrefl _ (hlm_eq ▸ h ▸ hdiff_lt)) hdiff_lm_L
    · have huL : u ∈ L := by
        have hps : circAdd (monomialMul a s) z ∈ I := hI.2 z (hI.1 a hs.1.1)
        have hps_ne : circAdd (monomialMul a s) z ≠ 0 :=
          (ord.isMonic_circAdd (ord.isMonic_monomialMul a hs.1.2.1) z).ne_zero
        have hps_lm : ord.leadingMonomial (circAdd (monomialMul a s) z) = u := by
          rw [ord.leadingMonomial_circAdd_monomialMul a z hs.1.2.1.ne_zero, ← heq]
        exact ⟨_, hps, hps_ne, hps_lm⟩
      exact hr.2.2.2 u hu hur huL
  refine ⟨R₀, ⟨hR₀_ideal, hR₀_red⟩, ?_⟩
  rintro R ⟨hRI, hRred⟩
  have hR_lm_M : ∀ r ∈ R, ord.leadingMonomial r ∈ M := by
    intro r hr
    have hrI : r ∈ I := hRI ▸ mem_semiringIdeal_of_mem hr
    have hrL : ord.leadingMonomial r ∈ L := ⟨r, hrI, (hRred.1.1 r hr).ne_zero, rfl⟩
    refine ⟨hrL, fun v hvL ⟨a, u, hdiv⟩ ↦ ?_⟩
    obtain ⟨f, hfI, hfne, hflm⟩ := hvL
    rw [← hRI] at hfI
    obtain ⟨s, hsR, b, z, hdiv_f⟩ := cd_one_imp_two ord hRred.1 f hfI hfne
    rw [hflm] at hdiv_f
    have hdiv_r : ord.leadingMonomial r =
        MvPolynomial.monomial (a + b) 1 * ord.leadingMonomial s +
          (MvPolynomial.monomial a 1 * z + u) := by
      rw [hdiv, hdiv_f, mul_add, ← mul_assoc, MvPolynomial.monomial_mul_monomial, one_mul,
        add_assoc]
    by_cases hsr : s = r
    · subst hsr
      by_contra hne_vr
      have h1 : ord.lt v (ord.leadingMonomial s) := ord.lt_of_div_ne a u hdiv hne_vr
      by_cases hvs : ord.leadingMonomial s = v
      · exact hne_vr hvs.symm
      · exact ord.asymm h1 (ord.lt_of_div_ne b z hdiv_f hvs)
    · exfalso
      exact hRred.2 r hr (ord.leadingMonomial_mem_support (hRred.1.1 r hr).ne_zero) s ⟨hsR, hsr⟩
        (a + b) (MvPolynomial.monomial a 1 * z + u) hdiv_r
  have hR_tail_notL : ∀ r ∈ R, ∀ u ∈ r.support, u ≠ ord.leadingMonomial r → u ∉ L := by
    intro r hr u hu hne_u huL
    obtain ⟨f, hfI, hfne, hflm⟩ := huL
    rw [← hRI] at hfI
    obtain ⟨s, hsR, a, z, hdiv⟩ := cd_one_imp_two ord hRred.1 f hfI hfne
    rw [hflm] at hdiv
    by_cases hsr : s = r
    · subst hsr
      exact ord.asymm (ord.lt_leadingMonomial hu hne_u) (ord.lt_of_div_ne a z hdiv (Ne.symm hne_u))
    · exact hRred.2 r hr hu s ⟨hsR, hsr⟩ a z hdiv
  ext r
  constructor
  · intro hr
    exact ⟨hRI ▸ mem_semiringIdeal_of_mem hr, hRred.1.1 r hr, hR_lm_M r hr, hR_tail_notL r hr⟩
  · intro hr₀
    have hrI : r ∈ semiringIdeal R := hRI.symm ▸ hr₀.1
    obtain ⟨s, hsR, a, z, hdiv⟩ := cd_one_imp_two ord hRred.1 r hrI hr₀.2.1.ne_zero
    have hsL : ord.leadingMonomial s ∈ L :=
      ⟨s, hRI ▸ mem_semiringIdeal_of_mem hsR, (hRred.1.1 s hsR).ne_zero, rfl⟩
    have hlm_eq : ord.leadingMonomial s = ord.leadingMonomial r :=
      hr₀.2.2.1.2 (ord.leadingMonomial s) hsL ⟨a, z, hdiv⟩
    have hrs : r = s := by
      by_contra hne
      have hdiff_I : r - s ∈ I := Submodule.sub_mem _ hr₀.1 (hRI ▸ mem_semiringIdeal_of_mem hsR)
      have hdiff_ne : r - s ≠ 0 := sub_ne_zero.2 hne
      have hdiff_lm_L : ord.leadingMonomial (r - s) ∈ L := ⟨r - s, hdiff_I, hdiff_ne, rfl⟩
      have hdiff_lt : ord.lt (ord.leadingMonomial (r - s)) (ord.leadingMonomial r) :=
        ord.leadingMonomial_sub_lt hlm_eq.symm
          (hr₀.2.1.leadingCoeff_eq_one.trans (hRred.1.1 s hsR).leadingCoeff_eq_one.symm) hdiff_ne
      have hmem_rs := ord.leadingMonomial_mem_support hdiff_ne
      rcases Finset.mem_union.1 (Finsupp.support_sub hmem_rs) with h1 | h2
      · exact hr₀.2.2.2 _ h1 (fun h ↦ ord.irrefl _ (h ▸ hdiff_lt)) hdiff_lm_L
      · exact hR_tail_notL s hsR _ h2 (fun h ↦ ord.irrefl _ (hlm_eq ▸ h ▸ hdiff_lt)) hdiff_lm_L
    exact hrs ▸ hsR

end CompositionDiamond

end Papers.arxiv_2401_05731
