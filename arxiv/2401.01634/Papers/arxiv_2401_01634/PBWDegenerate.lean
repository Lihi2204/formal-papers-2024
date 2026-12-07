module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghislain Fourier, León van Eß, "A minimal
   Gr\"obner basis for simple $\mathfrak{sl}_n$- or $\mathfrak{sp}_n$-modules", arXiv:2401.01634
   (v2), https://arxiv.org/abs/2401.01634. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.SemiDirect
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2401_01634.PBWGroebner

import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.AssociatedGraded
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.LeadingTerm

/-!
# Adjoint-Derivation Leading Monomials and PBW-Degenerate Lie Algebras

Triangular `degRevLex` leading-monomial projection, iterated adjoint-commutator leading-monomial
tracking, and the PBW-degenerate Lie algebra $\mathfrak{g}^a = \mathfrak{n}^{-,a} \rtimes
\mathfrak{b}$ for `UniversalEnvelopingAlgebra K L`, proved under standard Lean axioms.

## Main declarations

* `degRevLex_lt_of_eq_degree_of_pure`, `pbwDegree_of_top_pure_component`: triangular `degRevLex`
  leading-monomial comparison and top pure-`P` component leading-monomial theorem.
* `adU`, `lieDeriv`, `projPure`, `lieDerivPure`, `iterated_adU_top_pure_component`,
  `pbwDegree_iterated_adU`: adjoint commutator derivations and iterated commutator leading-monomial
  theorem.
* `AbelianCarrier`, `pbwDegenerateProjLeft`, `pbwDegenerateAction`, `PBWDegenerateLie`,
  `pbwDegenerateLinearEquiv`, `pbwDegenerateBasis`, `lieDerivPure_pbwDegenerateBasis_eq`,
  `pbwDegree_iterated_adU_pbwDegenerate_eq`: PBW-degenerate Lie algebra
  $\mathfrak{n}^{-,a} \rtimes \mathfrak{b}$, coincidence of pure-`P` adjoint derivations, and
  coincidence of iterated commutator `degRevLex` leading data across `U(L)` and
  `U(PBWDegenerateLie N B hcompl)`.

## Source correspondence

Sections 2.1, 2.2 (Corollary 6), and 3 of `arXiv:2401.01634v2`.
-/

public section

namespace Papers.arxiv_2401_01634

open MvPolynomial TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra (SemiDirectSum)
open TauCeti.MonomialOrder (degRevLex)
open scoped MonomialOrder

/-! ### Triangular `degRevLex` leading-monomial projection and adjoint derivations -/

section TriangularDegRevLex

private theorem degree_le_of_mem_support_sub {K : Type*} {L : Type*} {ι : Type*}
    [CommRing K] [LieRing L] [LieAlgebra K L] [LinearOrder ι]
    (b : Module.Basis ι K L) {d : ℕ} {u : UniversalEnvelopingAlgebra K L} {p : MvPolynomial ι K}
    (hu : u ∈ pbwFiltration K L d) (hp : p.IsHomogeneous d)
    {γ : ι →₀ ℕ} (hγ : γ ∈ (b.pbwEquiv u - p).support) : γ.degree ≤ d := by
  by_contra hgt; push Not at hgt
  have h1 : (b.pbwEquiv u).coeff γ = 0 := by_contra fun hne ↦ not_le_of_gt hgt <|
    (mem_pbwFiltration_iff_pbwEquiv b).mp hu γ (MvPolynomial.mem_support_iff.mpr hne)
  exact (MvPolynomial.mem_support_iff.mp hγ)
    (by rw [MvPolynomial.coeff_sub, h1, hp.coeff_eq_zero (ne_of_gt hgt), sub_self])

/-- **Triangular `degRevLex` comparison**: when indices satisfying `P` precede all indices
violating `P`, any monomial `γ` of the same degree as a pure-`P` monomial `α` that involves at
least one non-`P` variable satisfies `γ ≺[degRevLex] α`. -/
theorem degRevLex_lt_of_eq_degree_of_pure {ι : Type*} [LinearOrder ι] [WellFoundedGT ι]
    {P : ι → Prop} (hP : ∀ i j, P i → ¬ P j → i < j) {α γ : ι →₀ ℕ}
    (hdeg : γ.degree = α.degree) (hα : ∀ i ∈ α.support, P i) (hγ : ∃ j ∈ γ.support, ¬ P j) :
    γ ≺[TauCeti.MonomialOrder.degRevLex] α := by
  classical
  let S : Finset ι := γ.support.filter fun j ↦ ¬ P j
  have hS : S.Nonempty := let ⟨j, hj1, hj2⟩ := hγ; ⟨j, Finset.mem_filter.mpr ⟨hj1, hj2⟩⟩
  let jmax : ι := S.max' hS
  have ⟨hjmax_supp, hjmax_neg⟩ := Finset.mem_filter.mp (Finset.max'_mem S hS)
  rw [TauCeti.MonomialOrder.degRevLex_lt_iff, TauCeti.DegRevLex.lt_iff_exists]
  simp only [TauCeti.ofDegRevLex_toDegRevLex]
  refine Or.inr ⟨hdeg, jmax, fun k hk ↦ ?_, ?_⟩
  · have hk_neg : ¬ P k := fun hkP ↦ not_lt_of_gt hk (hP k jmax hkP hjmax_neg)
    rw [Finsupp.notMem_support_iff.mp fun hkγ ↦
        not_le_of_gt hk (Finset.le_max' S k (Finset.mem_filter.mpr ⟨hkγ, hk_neg⟩)),
      Finsupp.notMem_support_iff.mp fun hkα ↦ hk_neg (hα k hkα)]
  · rw [Finsupp.notMem_support_iff.mp fun h ↦ hjmax_neg (hα jmax h)]
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hjmax_supp)

/-- **Top pure-`P` component leading-monomial theorem**: if `u ∈ pbwFiltration K L d` agrees with
a nonzero degree-`d` homogeneous pure-`P` polynomial `p` modulo monomials of degree `< d` and
monomials involving non-`P` variables, then `u ≠ 0` and its `degRevLex` PBW leading degree and
leading coefficient equal those of `p`. -/
theorem pbwDegree_of_top_pure_component {K : Type*} {L : Type*} {ι : Type*}
    [CommRing K] [LieRing L] [LieAlgebra K L] [LinearOrder ι] [WellFoundedGT ι]
    (b : Module.Basis ι K L) {P : ι → Prop} (hP : ∀ i j, P i → ¬ P j → i < j)
    {d : ℕ} {u : UniversalEnvelopingAlgebra K L} {p : MvPolynomial ι K}
    (hu : u ∈ pbwFiltration K L d) (hp_hom : p.IsHomogeneous d) (hp_ne : p ≠ 0)
    (hp_pure : ∀ α ∈ p.support, ∀ i ∈ α.support, P i)
    (hrem : ∀ γ ∈ (b.pbwEquiv u - p).support, γ.degree < d ∨ ∃ j ∈ γ.support, ¬ P j) :
    u ≠ 0 ∧
      pbwDegree TauCeti.MonomialOrder.degRevLex b u =
        TauCeti.MonomialOrder.degRevLex.degree p ∧
      pbwLeadingCoeff TauCeti.MonomialOrder.degRevLex b u =
        TauCeti.MonomialOrder.degRevLex.leadingCoeff p := by
  set m := TauCeti.MonomialOrder.degRevLex (σ := ι)
  set r := b.pbwEquiv u - p
  have heq : b.pbwEquiv u = p + r := (add_sub_cancel p (b.pbwEquiv u)).symm
  by_cases hr : r = 0
  · have hEq : b.pbwEquiv u = p := by simpa [hr] using heq
    exact ⟨fun h0 ↦ hp_ne (by simpa [h0] using hEq.symm),
      by rw [pbwDegree_def, hEq], by rw [pbwLeadingCoeff_def, hEq]⟩
  · have hα₀_mem := m.degree_mem_support hp_ne; have hγ₀_mem := m.degree_mem_support hr
    have hα₀_deg : (m.degree p).degree = d := by
      rw [Finsupp.degree_eq_weight_one]; exact hp_hom (MvPolynomial.mem_support_iff.mp hα₀_mem)
    have hlt : m.degree r ≺[m] m.degree p := by
      rcases hrem (m.degree r) hγ₀_mem with hlt_deg | hnot_pure
      · rw [TauCeti.MonomialOrder.degRevLex_lt_iff, TauCeti.DegRevLex.lt_iff]
        exact Or.inl (lt_of_lt_of_eq hlt_deg hα₀_deg.symm)
      · rcases lt_or_eq_of_le (degree_le_of_mem_support_sub b hu hp_hom hγ₀_mem) with hlt_d | heq_d
        · rw [TauCeti.MonomialOrder.degRevLex_lt_iff, TauCeti.DegRevLex.lt_iff]
          exact Or.inl (lt_of_lt_of_eq hlt_d hα₀_deg.symm)
        · exact degRevLex_lt_of_eq_degree_of_pure hP (heq_d.trans hα₀_deg.symm)
            (hp_pure _ hα₀_mem) hnot_pure
    have hlc_eq : pbwLeadingCoeff m b u = m.leadingCoeff p := by
      rw [pbwLeadingCoeff_def, heq]; exact m.leadingCoeff_add_of_lt hlt
    exact ⟨by
        rw [← pbwLeadingCoeff_ne_zero_iff m b, hlc_eq]; exact m.leadingCoeff_ne_zero_iff.mpr hp_ne,
      by rw [pbwDegree_def, heq]; exact m.degree_add_of_lt hlt, hlc_eq⟩

end TriangularDegRevLex

section AdjointDerivation

variable {K : Type*} {L : Type*} {ι : Type*}
  [CommRing K] [LieRing L] [LieAlgebra K L]

/-- The adjoint commutator linear endomorphism `u ↦ ι(x) * u - u * ι(x)` on `U(L)`. -/
def adU (x : L) : UniversalEnvelopingAlgebra K L →ₗ[K] UniversalEnvelopingAlgebra K L where
  toFun u :=
    _root_.UniversalEnvelopingAlgebra.ι K x * u - u * _root_.UniversalEnvelopingAlgebra.ι K x
  map_add' _ _ := by simp only [mul_add, add_mul]; abel
  map_smul' _ _ := by simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply, smul_sub]

@[simp] theorem adU_apply (x : L) (u : UniversalEnvelopingAlgebra K L) :
    adU x u =
      _root_.UniversalEnvelopingAlgebra.ι K x * u - u * _root_.UniversalEnvelopingAlgebra.ι K x :=
  (rfl)
theorem adU_one (x : L) : adU x (1 : UniversalEnvelopingAlgebra K L) = 0 := by
  simp [adU_apply]
theorem adU_ι (x y : L) :
    adU x (_root_.UniversalEnvelopingAlgebra.ι K y) =
      _root_.UniversalEnvelopingAlgebra.ι K ⁅x, y⁆ := by
  simpa [adU_apply] using mul_sub_mul_eq_map_ι_lie (R := K) (RingHom.id _) x y

/-- Leibniz rule for the adjoint commutator `adU x` on products in `UniversalEnvelopingAlgebra`. -/
theorem adU_mul (x : L) (u v : UniversalEnvelopingAlgebra K L) :
    adU x (u * v) = adU x u * v + u * adU x v := by
  simp only [adU_apply, mul_sub, sub_mul, mul_assoc]; abel

/-- The adjoint commutator `adU x` preserves every step of the PBW filtration. -/
theorem adU_mem_pbwFiltration (x : L) {d : ℕ} {u : UniversalEnvelopingAlgebra K L}
    (hu : u ∈ pbwFiltration K L d) : adU x u ∈ pbwFiltration K L d := by
  have h := mul_sub_mul_mem_pbwFiltrationPrevious K L (ι_mem_pbwFiltration_one K L x) hu
  rwa [Nat.add_comm, pbwFiltrationPrevious_succ] at h

/-- The adjoint commutator `adU x` preserves every preceding step `pbwFiltrationPrevious K L d`. -/
theorem adU_mem_pbwFiltrationPrevious (x : L) {d : ℕ} {u : UniversalEnvelopingAlgebra K L}
    (hu : u ∈ pbwFiltrationPrevious K L d) : adU x u ∈ pbwFiltrationPrevious K L d := by
  cases d with
  | zero => simp only [pbwFiltrationPrevious_zero, Submodule.mem_bot] at hu ⊢; simp [hu]
  | succ d => simp only [pbwFiltrationPrevious_succ] at hu ⊢; exact adU_mem_pbwFiltration x hu

/-- The polynomial derivation on `MvPolynomial ι K` induced by `ad x` in basis `b`, sending
`X i ↦ ∑ j, (b.repr ⁅x, b i⁆ j) • X j`. -/
noncomputable def lieDeriv (b : Module.Basis ι K L) (x : L) :
    Derivation K (MvPolynomial ι K) (MvPolynomial ι K) :=
  MvPolynomial.mkDerivation K fun i ↦ (b.repr ⁅x, b i⁆).sum fun j c ↦ c • X j

/-- Unfolding lemma for `lieDeriv`. -/
theorem lieDeriv_def (b : Module.Basis ι K L) (x : L) :
    lieDeriv b x =
      MvPolynomial.mkDerivation K fun i ↦ (b.repr ⁅x, b i⁆).sum fun j c ↦ c • X j := (rfl)

@[simp] theorem lieDeriv_X (b : Module.Basis ι K L) (x : L) (i : ι) :
    lieDeriv b x (X i) = (b.repr ⁅x, b i⁆).sum fun j c ↦ c • X j :=
  MvPolynomial.mkDerivation_X _ _ _

private theorem lieDeriv_X_isHomogeneous (b : Module.Basis ι K L) (x : L) (i : ι) :
    (lieDeriv b x (X i)).IsHomogeneous 1 := by
  rw [lieDeriv_X]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ by
    dsimp only; rw [smul_eq_C_mul]; exact (MvPolynomial.isHomogeneous_X K j).C_mul _

/-- `lieDeriv b x` preserves homogeneous polynomials of degree `d`. -/
theorem lieDeriv_isHomogeneous (b : Module.Basis ι K L) (x : L) {d : ℕ}
    {p : MvPolynomial ι K} (hp : p.IsHomogeneous d) : (lieDeriv b x p).IsHomogeneous d := by
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α hα ↦ ?_
  have hαd : α.degree = d := by
    rw [Finsupp.degree_eq_weight_one]; exact hp (MvPolynomial.mem_support_iff.mp hα)
  rw [← hαd, lieDeriv_def, MvPolynomial.mkDerivation_monomial, smul_eq_C_mul]
  refine MvPolynomial.IsHomogeneous.C_mul (MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi ↦ ?_) _
  have hdeg_sub : (α - Finsupp.single i 1).degree + 1 = α.degree := by
    simpa only [map_add, Finsupp.degree_single] using congrArg Finsupp.degree
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
        (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)))))
  dsimp only
  rw [smul_eq_mul, ← hdeg_sub, ← lieDeriv_X]
  exact MvPolynomial.IsHomogeneous.mul (MvPolynomial.isHomogeneous_monomial _ rfl)
    (lieDeriv_X_isHomogeneous b x i)

/-- `lieDeriv b x` commutes with taking the degree-`d` homogeneous component. -/
theorem homogeneousComponent_lieDeriv (b : Module.Basis ι K L) (x : L) (d : ℕ)
    (p : MvPolynomial ι K) :
    MvPolynomial.homogeneousComponent d (lieDeriv b x p) =
      lieDeriv b x (MvPolynomial.homogeneousComponent d p) := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (φ := p)]
  rw [map_sum, map_sum, Finset.sum_congr rfl fun k _ ↦ MvPolynomial.homogeneousComponent_of_mem
      (lieDeriv_isHomogeneous b x (MvPolynomial.homogeneousComponent_isHomogeneous k p)),
    Finset.sum_ite_eq _ d (fun k ↦ lieDeriv b x (MvPolynomial.homogeneousComponent k p))]
  by_cases hd : d ∈ Finset.range (p.totalDegree + 1)
  · rw [ite_eq_left hd]
  · rw [ite_eq_right hd, MvPolynomial.homogeneousComponent_eq_zero d p (by
      simpa only [Finset.mem_range, Nat.lt_succ_iff, not_le] using hd), map_zero]

private theorem pbwFiltrationPrevious_mono {m n : ℕ} (h : m ≤ n) :
    pbwFiltrationPrevious K L m ≤ pbwFiltrationPrevious K L n := by
  cases m with
  | zero => simp
  | succ m =>
      cases n with
      | zero => exact absurd h (Nat.not_succ_le_zero m)
      | succ n => simpa only [pbwFiltrationPrevious_succ] using
          pbwFiltration_mono K L (Nat.le_of_succ_le_succ h)

/-- For homogeneous polynomials `p` (degree `d₁`) and `q` (degree `d₂`),
`b.pbwEquiv.symm p * b.pbwEquiv.symm q - b.pbwEquiv.symm (p * q)` lies in
`pbwFiltrationPrevious K L (d₁ + d₂)`. -/
theorem pbwEquiv_symm_mul_sub_mem_pbwFiltrationPrevious [LinearOrder ι]
    (b : Module.Basis ι K L) {d₁ d₂ : ℕ} {p q : MvPolynomial ι K}
    (hp : p.IsHomogeneous d₁) (hq : q.IsHomogeneous d₂) :
    b.pbwEquiv.symm p * b.pbwEquiv.symm q - b.pbwEquiv.symm (p * q) ∈
      pbwFiltrationPrevious K L (d₁ + d₂) := by
  have hsymm : ∀ f : MvPolynomial ι K,
      b.pbwEquiv.symm f = ∑ α ∈ f.support, f.coeff α • b.pbwBasis α := fun f ↦ by
    simpa only [b.pbwEquiv.apply_symm_apply] using eq_sum_pbwBasis b (b.pbwEquiv.symm f)
  have hmul_poly : b.pbwEquiv.symm (p * q) =
      ∑ α ∈ p.support, ∑ β ∈ q.support, (p.coeff α * q.coeff β) • b.pbwBasis (α + β) := by
    conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ by
      rw [Finset.mul_sum, map_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [monomial_mul_monomial, ← mul_one (p.coeff α * q.coeff β), ← C_mul_monomial,
        ← smul_eq_C_mul, map_smul, b.pbwEquiv_symm_monomial, mul_one]
  rw [hsymm p, hsymm q, hmul_poly, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun α hα ↦ by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun β hβ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← smul_sub]
    have hαd : α.degree = d₁ := by
      rw [Finsupp.degree_eq_weight_one]; exact hp (MvPolynomial.mem_support_iff.mp hα)
    have hβd : β.degree = d₂ := by
      rw [Finsupp.degree_eq_weight_one]; exact hq (MvPolynomial.mem_support_iff.mp hβ)
    have hdeg : (α + β).degree = d₁ + d₂ := by rw [map_add, hαd, hβd]
    exact Submodule.smul_mem _ _ (hdeg ▸ pbwBasis_mul_sub_mem_pbwFiltrationPrevious b α β)

private theorem pbwEquiv_ι_eq_sum_X [LinearOrder ι] (b : Module.Basis ι K L) (y : L) :
    b.pbwEquiv (_root_.UniversalEnvelopingAlgebra.ι K y) =
      (b.repr y).sum fun j c ↦ c • X j := by
  conv_lhs => rw [← b.linearCombination_repr y]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by
    rw [map_smul, map_smul, ← pow_one (_root_.UniversalEnvelopingAlgebra.ι K (b j)),
      ← b.pbwBasis_single j 1, b.pbwEquiv_apply, b.pbwEval_pbwBasis]; rfl

private theorem adU_pbwBasis_sub_lieDeriv [LinearOrder ι] (b : Module.Basis ι K L)
    (x : L) (n : ℕ) :
    ∀ α : ι →₀ ℕ, α.degree = n →
      adU x (b.pbwBasis α) - b.pbwEquiv.symm (lieDeriv b x (monomial α 1)) ∈
        pbwFiltrationPrevious K L n := by
  induction n with
  | zero =>
      intro α hα
      have hα0 : α = 0 := Finsupp.ext fun i ↦ by_contra fun h ↦
        h (Finset.sum_eq_zero_iff.mp (hα : ∑ j ∈ α.support, α j = 0) i
          (Finsupp.mem_support_iff.mpr h))
      subst hα0
      rw [b.pbwBasis_zero, adU_one, show monomial (0 : ι →₀ ℕ) (1 : K) = 1 from rfl,
        Derivation.map_one_eq_zero, map_zero, sub_self]; exact Submodule.zero_mem _
  | succ n ih =>
      intro β hβ
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr (fun h ↦ by simp [h] at hβ : β ≠ 0)
      set α := β - Finsupp.single i 1
      set xᵢ := _root_.UniversalEnvelopingAlgebra.ι K (b i)
      have hα_add : Finsupp.single i 1 + α = β := by
        rw [add_comm]; exact tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
          (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))))
      have hα_deg : α.degree = n := Nat.succ.inj <| by
        have h := congrArg Finsupp.degree hα_add
        rwa [map_add, Finsupp.degree_single, hβ, Nat.add_comm] at h
      have hstep0 : adU x (b.pbwBasis β) - adU x (xᵢ * b.pbwBasis α) ∈
          pbwFiltrationPrevious K L (n + 1) := by
        rw [← map_sub, ← neg_sub, map_neg]
        refine Submodule.neg_mem _ (adU_mem_pbwFiltrationPrevious x ?_)
        rw [← pow_one xᵢ, ← b.pbwBasis_single i 1, ← hβ, ← hα_add]
        exact pbwBasis_mul_sub_mem_pbwFiltrationPrevious b (Finsupp.single i 1) α
      have hDX_eq : adU x xᵢ = b.pbwEquiv.symm (lieDeriv b x (X i)) := b.pbwEquiv.injective <| by
        rw [adU_ι, pbwEquiv_ι_eq_sum_X, b.pbwEquiv.apply_symm_apply, lieDeriv_X]
      have hX_eq : xᵢ = b.pbwEquiv.symm (X i) := b.pbwEquiv.injective <| by
        rw [b.pbwEquiv.apply_symm_apply, ← pow_one xᵢ, ← b.pbwBasis_single i 1,
          b.pbwEquiv_apply, b.pbwEval_pbwBasis]; rfl
      have hα_hom : (monomial α (1 : K)).IsHomogeneous n :=
        MvPolynomial.isHomogeneous_monomial _ hα_deg
      have hterm1 : adU x xᵢ * b.pbwBasis α -
          b.pbwEquiv.symm (lieDeriv b x (X i) * monomial α 1) ∈
          pbwFiltrationPrevious K L (n + 1) := by
        rw [hDX_eq, ← b.pbwEquiv_symm_monomial α, Nat.add_comm n 1]
        exact pbwEquiv_symm_mul_sub_mem_pbwFiltrationPrevious b
          (lieDeriv_X_isHomogeneous b x i) hα_hom
      have hterm2 : xᵢ * adU x (b.pbwBasis α) -
          b.pbwEquiv.symm (X i * lieDeriv b x (monomial α 1)) ∈
          pbwFiltrationPrevious K L (n + 1) := by
        rw [show xᵢ * adU x (b.pbwBasis α) - b.pbwEquiv.symm (X i * lieDeriv b x (monomial α 1)) =
            xᵢ * (adU x (b.pbwBasis α) - b.pbwEquiv.symm (lieDeriv b x (monomial α 1))) +
            (b.pbwEquiv.symm (X i) * b.pbwEquiv.symm (lieDeriv b x (monomial α 1)) -
              b.pbwEquiv.symm (X i * lieDeriv b x (monomial α 1))) by rw [mul_sub, ← hX_eq]; abel,
          Nat.add_comm n 1]
        exact Submodule.add_mem _
          (mul_mem_pbwFiltrationPrevious_right K L
            (ι_mem_pbwFiltration_one K L (b i)) (ih α hα_deg))
          (pbwEquiv_symm_mul_sub_mem_pbwFiltrationPrevious b
            (MvPolynomial.isHomogeneous_X K i) (lieDeriv_isHomogeneous b x hα_hom))
      rw [show adU x (b.pbwBasis β) - b.pbwEquiv.symm (lieDeriv b x (monomial β 1)) =
          (adU x (b.pbwBasis β) - adU x (xᵢ * b.pbwBasis α)) +
          ((adU x xᵢ * b.pbwBasis α - b.pbwEquiv.symm (lieDeriv b x (X i) * monomial α 1)) +
          (xᵢ * adU x (b.pbwBasis α) - b.pbwEquiv.symm (X i * lieDeriv b x (monomial α 1)))) by
        rw [adU_mul, show monomial β (1 : K) = X i * monomial α 1 by
          rw [X, monomial_mul_monomial, one_mul, hα_add], (lieDeriv b x).leibniz,
          smul_eq_mul, smul_eq_mul, mul_comm (monomial α 1), map_add]; abel]
      exact Submodule.add_mem _ hstep0 (Submodule.add_mem _ hterm1 hterm2)

/-- For any `u ∈ pbwFiltration K L d`, `adU x u` differs from
`b.pbwEquiv.symm (lieDeriv b x (b.pbwEquiv u))` by an element of `pbwFiltrationPrevious K L d`. -/
theorem adU_sub_pbwEquiv_symm_lieDeriv_mem_pbwFiltrationPrevious [LinearOrder ι]
    (b : Module.Basis ι K L) (x : L) {d : ℕ} {u : UniversalEnvelopingAlgebra K L}
    (hu : u ∈ pbwFiltration K L d) :
    adU x u - b.pbwEquiv.symm (lieDeriv b x (b.pbwEquiv u)) ∈ pbwFiltrationPrevious K L d := by
  have hrewrite : adU x u - b.pbwEquiv.symm (lieDeriv b x (b.pbwEquiv u)) =
      ∑ α ∈ (b.pbwEquiv u).support, (b.pbwEquiv u).coeff α •
        (adU x (b.pbwBasis α) - b.pbwEquiv.symm (lieDeriv b x (monomial α 1))) := by
    conv_lhs => rw [eq_sum_pbwBasis b u]
    simp only [map_sum, map_smul, Derivation.map_smul, b.pbwEquiv_apply (b.pbwBasis _),
      b.pbwEval_pbwBasis, ← Finset.sum_sub_distrib, ← smul_sub]
  rw [hrewrite]
  exact Submodule.sum_mem _ fun α hα ↦ Submodule.smul_mem _ _ <|
    pbwFiltrationPrevious_mono ((mem_pbwFiltration_iff_pbwEquiv b).mp hu α hα)
      (adU_pbwBasis_sub_lieDeriv b x α.degree α rfl)

/-- **Adjoint commutator action modulo lower PBW degree**: for `u ∈ pbwFiltration K L d`, every
monomial in `(b.pbwEquiv (adU x u) - lieDeriv b x (b.pbwEquiv u)).support` has degree `< d`. -/
theorem pbwEquiv_adU_sub_lieDeriv [LinearOrder ι] (b : Module.Basis ι K L) (x : L)
    {d : ℕ} {u : UniversalEnvelopingAlgebra K L} (hu : u ∈ pbwFiltration K L d) :
    ∀ γ ∈ (b.pbwEquiv (adU x u) - lieDeriv b x (b.pbwEquiv u)).support, γ.degree < d := by
  simpa only [map_sub, b.pbwEquiv.apply_symm_apply] using
    (mem_pbwFiltrationPrevious_iff_pbwEquiv b).mp
      (adU_sub_pbwEquiv_symm_lieDeriv_mem_pbwFiltrationPrevious b x hu)

/-- The `K`-algebra projection preserving variables satisfying `P` and sending others to `0`. -/
noncomputable def projPure (P : ι → Prop) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
  have := Classical.decPred P
  MvPolynomial.aeval fun i ↦ if P i then X i else 0

/-- Unfolding lemma for `projPure`. -/
theorem projPure_def (P : ι → Prop) [DecidablePred P] :
    projPure (K := K) P = MvPolynomial.aeval fun i ↦ if P i then X i else 0 := by
  apply MvPolynomial.algHom_ext; intro i
  simp only [projPure, MvPolynomial.aeval_X]; split_ifs <;> rfl

theorem projPure_X_of_pos {P : ι → Prop} {i : ι} (hi : P i) :
    projPure (K := K) P (X i) = X i := by
  classical rw [projPure_def, MvPolynomial.aeval_X, ite_eq_left hi]

theorem projPure_X_of_neg {P : ι → Prop} {i : ι} (hi : ¬ P i) :
    projPure (K := K) P (X i) = 0 := by
  classical rw [projPure_def, MvPolynomial.aeval_X, ite_eq_right hi]

theorem projPure_monomial_of_pure {P : ι → Prop} {α : ι →₀ ℕ} (hα : ∀ i ∈ α.support, P i)
    (c : K) : projPure P (monomial α c) = monomial α c := by
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    Finsupp.prod, map_prod]
  congr 1; exact Finset.prod_congr rfl fun i hi ↦ by rw [map_pow, projPure_X_of_pos (hα i hi)]

theorem projPure_monomial_of_not_pure {P : ι → Prop} {α : ι →₀ ℕ}
    (hα : ∃ j ∈ α.support, ¬ P j) (c : K) : projPure P (monomial α c) = 0 := by
  obtain ⟨j, hj1, hj2⟩ := hα
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod, Finset.prod_eq_zero hj1 (by
    rw [map_pow, projPure_X_of_neg hj2, zero_pow (Finsupp.mem_support_iff.mp hj1)]), mul_zero]

/-- Coefficient formula for `projPure P`: preserves pure-`P` coefficients and zeroes all others. -/
theorem coeff_projPure {P : ι → Prop} [DecidablePred P] (p : MvPolynomial ι K) (α : ι →₀ ℕ) :
    (projPure P p).coeff α = if ∀ i ∈ α.support, P i then p.coeff α else 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial β c =>
      by_cases hβ : ∀ i ∈ β.support, P i
      · rw [projPure_monomial_of_pure hβ, MvPolynomial.coeff_monomial]
        by_cases hβα : β = α
        · subst hβα; rw [ite_eq_left rfl, ite_eq_left hβ]
        · rw [ite_eq_right hβα]; split_ifs <;> rfl
      · push Not at hβ
        rw [projPure_monomial_of_not_pure hβ, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        split_ifs with hα
        · rw [MvPolynomial.coeff_monomial, ite_eq_right fun h ↦ by
            obtain ⟨j, hj1, hj2⟩ := hβ; exact hj2 (hα j (h ▸ hj1))]
        · rfl
  | add _ _ hp hq =>
      simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
      split_ifs <;> simp

theorem coeff_projPure_of_pure {P : ι → Prop} (p : MvPolynomial ι K) {α : ι →₀ ℕ}
    (hα : ∀ i ∈ α.support, P i) : (projPure P p).coeff α = p.coeff α := by
  classical rw [coeff_projPure, ite_eq_left hα]

theorem coeff_projPure_of_not_pure {P : ι → Prop} (p : MvPolynomial ι K) {α : ι →₀ ℕ}
    (hα : ∃ j ∈ α.support, ¬ P j) : (projPure P p).coeff α = 0 := by
  classical rw [coeff_projPure, ite_eq_right (by push Not; exact hα)]

/-- Every monomial in the support of `projPure P p` is pure-`P`. -/
theorem support_projPure_pure {P : ι → Prop} (p : MvPolynomial ι K) :
    ∀ α ∈ (projPure P p).support, ∀ i ∈ α.support, P i :=
  fun _ hα i hi ↦ by_contra fun hneg ↦
    (MvPolynomial.mem_support_iff.mp hα) (coeff_projPure_of_not_pure p ⟨i, hi, hneg⟩)

/-- `projPure P` preserves homogeneity of degree `d`. -/
theorem projPure_isHomogeneous {P : ι → Prop} {d : ℕ} {p : MvPolynomial ι K}
    (hp : p.IsHomogeneous d) : (projPure P p).IsHomogeneous d := fun α hα ↦
  hp <| by rwa [coeff_projPure_of_pure p
    (support_projPure_pure p α (MvPolynomial.mem_support_iff.mpr hα))] at hα

/-- The truncated pure-`P` polynomial derivation sending `X i` to `projPure P (lieDeriv b x (X i))`
when `P i` holds and to `0` otherwise. -/
noncomputable def lieDerivPure (P : ι → Prop) (b : Module.Basis ι K L) (x : L) :
    Derivation K (MvPolynomial ι K) (MvPolynomial ι K) :=
  have := Classical.decPred P
  MvPolynomial.mkDerivation K fun i ↦
    if P i then (b.repr ⁅x, b i⁆).sum fun j c ↦ if P j then c • X j else 0 else 0

/-- Unfolding lemma for `lieDerivPure`. -/
theorem lieDerivPure_def (P : ι → Prop) [DecidablePred P] (b : Module.Basis ι K L) (x : L) :
    lieDerivPure P b x =
      MvPolynomial.mkDerivation K fun i ↦
        if P i then (b.repr ⁅x, b i⁆).sum fun j c ↦ if P j then c • X j else 0 else 0 := by
  apply MvPolynomial.derivation_ext; intro i
  simp only [lieDerivPure, MvPolynomial.mkDerivation_X]
  split_ifs with hP
  · exact Finset.sum_congr rfl fun j _ ↦ by dsimp only; split_ifs <;> rfl
  · rfl

theorem lieDerivPure_X_of_pos {P : ι → Prop} (b : Module.Basis ι K L) (x : L)
    {i : ι} (hi : P i) : lieDerivPure P b x (X i) = projPure P (lieDeriv b x (X i)) := by
  classical
  rw [lieDerivPure_def, MvPolynomial.mkDerivation_X, ite_eq_left hi, lieDeriv_X, Finsupp.sum,
    Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by
    rw [map_smul]; by_cases hj : P j
    · rw [ite_eq_left hj, projPure_X_of_pos hj]
    · rw [ite_eq_right hj, projPure_X_of_neg hj, smul_zero]

theorem lieDerivPure_X_of_neg {P : ι → Prop} (b : Module.Basis ι K L) (x : L)
    {i : ι} (hi : ¬ P i) : lieDerivPure P b x (X i) = 0 := by
  classical rw [lieDerivPure_def, MvPolynomial.mkDerivation_X, ite_eq_right hi]

/-- When `ad x` preserves the `¬ P`-subspace, `projPure P` intertwines `lieDeriv b x` with
`lieDerivPure P b x`. -/
theorem projPure_lieDeriv {P : ι → Prop} (b : Module.Basis ι K L) {x : L}
    (hx : ∀ i, ¬ P i → ∀ j, P j → b.repr ⁅x, b i⁆ j = 0) (f : MvPolynomial ι K) :
    projPure P (lieDeriv b x f) = lieDerivPure P b x (projPure P f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
      rw [MvPolynomial.derivation_C, map_zero, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
        MvPolynomial.algebraMap_eq, MvPolynomial.derivation_C]
  | add _ _ hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
      rw [(lieDeriv b x).leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul,
        (lieDerivPure P b x).leibniz, smul_eq_mul, smul_eq_mul, hp]
      congr 1; congr 1
      by_cases hi : P i
      · rw [projPure_X_of_pos hi, lieDerivPure_X_of_pos b x hi]
      · rw [projPure_X_of_neg hi, map_zero, lieDeriv_X, Finsupp.sum, map_sum]
        refine Finset.sum_eq_zero fun j _ ↦ by
          rw [map_smul]; by_cases hj : P j
          · rw [hx i hi j hj, zero_smul]
          · rw [projPure_X_of_neg hj, smul_zero]

/-- **Iterated adjoint-commutator top pure-`P` invariant**: for any list `xs` preserving the
`¬ P`-subspace and `u ∈ pbwFiltration K L d`, `xs.foldr (fun x v ↦ adU x v) u` stays in
`pbwFiltration K L d` and its degree-`d` pure-`P` component equals the iterated `lieDerivPure P b`
applied to the degree-`d` pure-`P` component of `b.pbwEquiv u`. -/
theorem iterated_adU_top_pure_component [LinearOrder ι] (b : Module.Basis ι K L)
    {P : ι → Prop} {d : ℕ} {u : UniversalEnvelopingAlgebra K L}
    (hu : u ∈ pbwFiltration K L d) (xs : List L)
    (hxs : ∀ x ∈ xs, ∀ i, ¬ P i → ∀ j, P j → b.repr ⁅x, b i⁆ j = 0) :
    xs.foldr (fun x v ↦ adU x v) u ∈ pbwFiltration K L d ∧
      projPure P (MvPolynomial.homogeneousComponent d
          (b.pbwEquiv (xs.foldr (fun x v ↦ adU x v) u))) =
        xs.foldr (fun x q ↦ lieDerivPure P b x q)
          (projPure P (MvPolynomial.homogeneousComponent d (b.pbwEquiv u))) := by
  induction xs with
  | nil => exact ⟨hu, rfl⟩
  | cons x tl ih =>
      have htl := ih fun y hy ↦ hxs y (List.mem_cons_of_mem x hy)
      set u₁ := tl.foldr (fun y v ↦ adU y v) u
      refine ⟨adU_mem_pbwFiltration x htl.1, ?_⟩
      have hdiff0 := MvPolynomial.homogeneousComponent_eq_zero' d
        (b.pbwEquiv (adU x u₁) - lieDeriv b x (b.pbwEquiv u₁)) fun γ hγ ↦
          ne_of_lt (pbwEquiv_adU_sub_lieDeriv b x htl.1 γ hγ)
      rw [map_sub, sub_eq_zero] at hdiff0
      change projPure P (MvPolynomial.homogeneousComponent d (b.pbwEquiv (adU x u₁))) = _
      rw [hdiff0, homogeneousComponent_lieDeriv,
        projPure_lieDeriv b (hxs x List.mem_cons_self), htl.2]; rfl

/-- **Iterated adjoint-commutator `degRevLex` leading-monomial theorem**: if
`p' := xs.foldr (fun x q ↦ lieDerivPure P b x q) (projPure P (homogeneousComponent d
(b.pbwEquiv u)))` is nonzero, then `u' := xs.foldr (fun x v ↦ adU x v) u` is nonzero in
`pbwFiltration K L d` and has `degRevLex` PBW degree and leading coefficient equal to those of
`p'`. -/
theorem pbwDegree_iterated_adU [LinearOrder ι] [WellFoundedGT ι] (b : Module.Basis ι K L)
    {P : ι → Prop} (hP : ∀ i j, P i → ¬ P j → i < j)
    {d : ℕ} {u : UniversalEnvelopingAlgebra K L}
    (hu : u ∈ pbwFiltration K L d) (xs : List L)
    (hxs : ∀ x ∈ xs, ∀ i, ¬ P i → ∀ j, P j → b.repr ⁅x, b i⁆ j = 0)
    (hp' : xs.foldr (fun x q ↦ lieDerivPure P b x q)
        (projPure P (MvPolynomial.homogeneousComponent d (b.pbwEquiv u))) ≠ 0) :
    xs.foldr (fun x v ↦ adU x v) u ∈ pbwFiltration K L d ∧
      xs.foldr (fun x v ↦ adU x v) u ≠ 0 ∧
      pbwDegree TauCeti.MonomialOrder.degRevLex b (xs.foldr (fun x v ↦ adU x v) u) =
        TauCeti.MonomialOrder.degRevLex.degree
          (xs.foldr (fun x q ↦ lieDerivPure P b x q)
            (projPure P (MvPolynomial.homogeneousComponent d (b.pbwEquiv u)))) ∧
      pbwLeadingCoeff TauCeti.MonomialOrder.degRevLex b (xs.foldr (fun x v ↦ adU x v) u) =
        TauCeti.MonomialOrder.degRevLex.leadingCoeff
          (xs.foldr (fun x q ↦ lieDerivPure P b x q)
            (projPure P (MvPolynomial.homogeneousComponent d (b.pbwEquiv u)))) := by
  have ⟨hu'_filt, htop⟩ := iterated_adU_top_pure_component b hu xs hxs
  set u' := xs.foldr (fun x v ↦ adU x v) u
  set p' := xs.foldr (fun x q ↦ lieDerivPure P b x q)
    (projPure P (MvPolynomial.homogeneousComponent d (b.pbwEquiv u)))
  have hp'_hom : p'.IsHomogeneous d :=
    htop ▸ projPure_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous d _)
  have hrem : ∀ γ ∈ (b.pbwEquiv u' - p').support, γ.degree < d ∨ ∃ j ∈ γ.support, ¬ P j := by
    intro γ hγ
    rcases lt_or_eq_of_le (degree_le_of_mem_support_sub b hu'_filt hp'_hom hγ) with hlt | heq
    · exact Or.inl hlt
    · right; by_contra hall; push Not at hall
      have hc : p'.coeff γ = (b.pbwEquiv u').coeff γ := by
        rw [← htop, coeff_projPure_of_pure _ hall, MvPolynomial.coeff_homogeneousComponent,
          ite_eq_left heq]
      exact (MvPolynomial.mem_support_iff.mp hγ) (by rw [MvPolynomial.coeff_sub, hc, sub_self])
  exact ⟨hu'_filt, pbwDegree_of_top_pure_component b hP hu'_filt hp'_hom hp'
    (htop ▸ support_projPure_pure _) hrem⟩

/-- On a pure-`P` generator power `ι (b i) ^ d` (`P i`), the degree-`d` pure-`P` component of its
PBW polynomial image is `X i ^ d`. -/
theorem projPure_homogeneousComponent_pbwEquiv_ι_pow [LinearOrder ι] (b : Module.Basis ι K L)
    {P : ι → Prop} {i : ι} (hi : P i) (d : ℕ) :
    projPure P (MvPolynomial.homogeneousComponent d
        (b.pbwEquiv (_root_.UniversalEnvelopingAlgebra.ι K (b i) ^ d))) = X i ^ d := by
  rw [← b.pbwBasis_single i d, b.pbwEquiv_apply, b.pbwEval_pbwBasis,
    MvPolynomial.homogeneousComponent_eq_self
      (MvPolynomial.isHomogeneous_monomial _ (Finsupp.degree_single i d)),
    projPure_monomial_of_pure fun j hj ↦
      (Finset.mem_singleton.mp (Finsupp.support_single_subset hj)) ▸ hi,
    MvPolynomial.X_pow_eq_monomial]

end AdjointDerivation

/-! ### PBW-degenerate Lie algebra $\mathfrak{g}^a = \mathfrak{n}^{-,a} \rtimes \mathfrak{b}$ -/

section PBWDegenerate

/-- Wrapper structure equipping any `K`-module `M` with the abelian Lie algebra structure
(`⁅x, y⁆ = 0`), avoiding typeclass diamonds with any pre-existing Lie bracket on `M`. -/
@[ext] structure AbelianCarrier (M : Type*) where
  /-- The underlying element of `M`. -/
  val : M

namespace AbelianCarrier

variable {K : Type*} {M : Type*}

instance instAddCommGroup [AddCommGroup M] : AddCommGroup (AbelianCarrier M) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  add_assoc _ _ _ := AbelianCarrier.ext (add_assoc _ _ _)
  zero_add _ := AbelianCarrier.ext (zero_add _)
  add_zero _ := AbelianCarrier.ext (add_zero _)
  nsmul_zero _ := AbelianCarrier.ext (zero_nsmul _)
  nsmul_succ _ _ := AbelianCarrier.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := AbelianCarrier.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := AbelianCarrier.ext (zero_zsmul _)
  zsmul_succ' _ _ := AbelianCarrier.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := AbelianCarrier.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := AbelianCarrier.ext (neg_add_cancel _)
  add_comm _ _ := AbelianCarrier.ext (add_comm _ _)

instance instModule [CommRing K] [AddCommGroup M] [Module K M] :
    Module K (AbelianCarrier M) where
  smul c x := ⟨c • x.val⟩
  one_smul _ := AbelianCarrier.ext (one_smul K _)
  mul_smul r s _ := AbelianCarrier.ext (mul_smul r s _)
  smul_zero r := AbelianCarrier.ext (smul_zero r)
  smul_add r _ _ := AbelianCarrier.ext (smul_add r _ _)
  add_smul r s _ := AbelianCarrier.ext (add_smul r s _)
  zero_smul _ := AbelianCarrier.ext (zero_smul K _)

@[simp] theorem val_zero [AddCommGroup M] : (0 : AbelianCarrier M).val = 0 := (rfl)
@[simp] theorem val_add [AddCommGroup M] (x y : AbelianCarrier M) :
    (x + y).val = x.val + y.val := (rfl)
@[simp] theorem val_neg [AddCommGroup M] (x : AbelianCarrier M) : (-x).val = -x.val := (rfl)
@[simp] theorem val_sub [AddCommGroup M] (x y : AbelianCarrier M) :
    (x - y).val = x.val - y.val := (rfl)
@[simp] theorem val_smul [CommRing K] [AddCommGroup M] [Module K M] (c : K)
    (x : AbelianCarrier M) : (c • x).val = c • x.val := (rfl)

instance instBracket [AddCommGroup M] : Bracket (AbelianCarrier M) (AbelianCarrier M) :=
  ⟨fun _ _ ↦ 0⟩
@[simp] theorem bracket_eq_zero [AddCommGroup M] (x y : AbelianCarrier M) : ⁅x, y⁆ = 0 := (rfl)

instance instLieRing [AddCommGroup M] : LieRing (AbelianCarrier M) where
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  lie_self _ := rfl
  leibniz_lie _ _ _ := by simp

instance instLieAlgebra [CommRing K] [AddCommGroup M] [Module K M] :
    LieAlgebra K (AbelianCarrier M) where
  lie_smul _ _ _ := by simp

end AbelianCarrier

variable {K : Type*} {L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]

/-- Linear projection from `L` onto `N` along a complementary Lie subalgebra `B`, landing in `N`. -/
noncomputable def pbwDegenerateProjLeft (N B : LieSubalgebra K L)
    (hcompl : IsCompl N.toSubmodule B.toSubmodule) : L →ₗ[K] N where
  toFun x := ⟨(N.toSubmodule.projectionOnto B.toSubmodule hcompl x : L),
    (N.toSubmodule.projectionOnto B.toSubmodule hcompl x).2⟩
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)

/-- Unfolding lemma for the underlying `L`-value of `pbwDegenerateProjLeft`. -/
theorem coe_pbwDegenerateProjLeft (N B : LieSubalgebra K L)
    (hcompl : IsCompl N.toSubmodule B.toSubmodule) (x : L) :
    (pbwDegenerateProjLeft N B hcompl x : L) =
      N.toSubmodule.projection B.toSubmodule hcompl x := (rfl)

@[simp] theorem pbwDegenerateProjLeft_apply_of_mem_left (N B : LieSubalgebra K L)
    (hcompl : IsCompl N.toSubmodule B.toSubmodule) {x : L} (hx : x ∈ N) :
    pbwDegenerateProjLeft N B hcompl x = ⟨x, hx⟩ :=
  Subtype.ext (Submodule.projection_apply_of_mem_left hcompl hx)

@[simp] theorem pbwDegenerateProjLeft_apply_of_mem_right (N B : LieSubalgebra K L)
    (hcompl : IsCompl N.toSubmodule B.toSubmodule) {x : L} (hx : x ∈ B) :
    pbwDegenerateProjLeft N B hcompl x = 0 :=
  Subtype.ext (Submodule.projection_apply_of_mem_right hcompl hx)

/-- The residual component `x - pbwDegenerateProjLeft N B hcompl x` lies in `B`. -/
theorem sub_pbwDegenerateProjLeft_mem_right (N B : LieSubalgebra K L)
    (hcompl : IsCompl N.toSubmodule B.toSubmodule) (x : L) :
    x - (pbwDegenerateProjLeft N B hcompl x : L) ∈ B := by
  rw [show x - (pbwDegenerateProjLeft N B hcompl x : L) =
      B.toSubmodule.projection N.toSubmodule hcompl.symm x by
    rw [coe_pbwDegenerateProjLeft]
    exact (eq_sub_of_add_eq' (Submodule.projection_add_projection_eq_self hcompl x)).symm]
  exact Submodule.projection_apply_mem hcompl.symm x

/-- The quotient adjoint action of `B` on `AbelianCarrier N`, sending `b ↦ (f ↦ proj_N ⁅b, f⁆)`. -/
noncomputable def pbwDegenerateAction (N B : LieSubalgebra K L)
    (hcompl : IsCompl N.toSubmodule B.toSubmodule) :
    B →ₗ⁅K⁆ LieDerivation K (AbelianCarrier N) (AbelianCarrier N) where
  toFun b :=
    { toFun := fun f ↦ ⟨pbwDegenerateProjLeft N B hcompl ⁅(b : L), (f.val : L)⁆⟩
      map_add' := fun _ _ ↦ AbelianCarrier.ext (by simp [lie_add])
      map_smul' := fun _ _ ↦ AbelianCarrier.ext (by simp [lie_smul])
      leibniz' := fun _ _ ↦ AbelianCarrier.ext (Subtype.ext (by simp)) }
  map_add' _ _ := by ext f; simp [add_lie]
  map_smul' _ _ := by ext f; simp [smul_lie]
  map_lie' {b₁ b₂} := by
    ext f
    have hkill : ∀ (b' : B) (y : L),
        (pbwDegenerateProjLeft N B hcompl
          ⁅(b' : L), (pbwDegenerateProjLeft N B hcompl y : L)⁆ : L) =
          (pbwDegenerateProjLeft N B hcompl ⁅(b' : L), y⁆ : L) := fun b' y ↦ by
      have h0 := congrArg Subtype.val <| pbwDegenerateProjLeft_apply_of_mem_right N B hcompl
        (B.lie_mem b'.2 (sub_pbwDegenerateProjLeft_mem_right N B hcompl y))
      rw [lie_sub, map_sub, AddSubgroupClass.coe_sub, ZeroMemClass.coe_zero, sub_eq_zero] at h0
      exact h0.symm
    simp only [LieDerivation.lie_apply, AbelianCarrier.val_sub, AddSubgroupClass.coe_sub,
      LieSubalgebra.coe_bracket]
    symm
    change (pbwDegenerateProjLeft N B hcompl
        ⁅(b₁ : L), (pbwDegenerateProjLeft N B hcompl ⁅(b₂ : L), (f.val : L)⁆ : L)⁆ : L) -
      (pbwDegenerateProjLeft N B hcompl
        ⁅(b₂ : L), (pbwDegenerateProjLeft N B hcompl ⁅(b₁ : L), (f.val : L)⁆ : L)⁆ : L) =
      (pbwDegenerateProjLeft N B hcompl ⁅⁅(b₁ : L), (b₂ : L)⁆, (f.val : L)⁆ : L)
    rw [hkill b₁ _, hkill b₂ _, ← AddSubgroupClass.coe_sub, ← map_sub, ← lie_lie]

@[simp] theorem pbwDegenerateAction_apply (N B : LieSubalgebra K L)
    (hcompl : IsCompl N.toSubmodule B.toSubmodule) (b : B) (f : AbelianCarrier N) :
    pbwDegenerateAction N B hcompl b f =
      ⟨pbwDegenerateProjLeft N B hcompl ⁅(b : L), (f.val : L)⁆⟩ := (rfl)

/-- The PBW-degenerate Lie algebra $\mathfrak{g}^a = \mathfrak{n}^{-,a} \rtimes \mathfrak{b}$
whose universal enveloping algebra is $S(\mathfrak{n}^-) U(\mathfrak{b})$. -/
abbrev PBWDegenerateLie (N B : LieSubalgebra K L)
    (hcompl : IsCompl N.toSubmodule B.toSubmodule) : Type _ :=
  LieAlgebra.SemiDirectSum (AbelianCarrier N) B (pbwDegenerateAction N B hcompl)

/-- Elements of the abelianized subalgebra `AbelianCarrier N` commute in `PBWDegenerateLie`. -/
theorem pbwDegenerate_lie_inl_inl (N B : LieSubalgebra K L)
    (hcompl : IsCompl N.toSubmodule B.toSubmodule) (f₁ f₂ : AbelianCarrier N) :
    ⁅LieAlgebra.SemiDirectSum.inl (pbwDegenerateAction N B hcompl) f₁,
      LieAlgebra.SemiDirectSum.inl (pbwDegenerateAction N B hcompl) f₂⁆ = 0 := by
  simp [LieAlgebra.SemiDirectSum.lie_eq_mk]

/-- The right factor `B` embeds as a Lie subalgebra in `PBWDegenerateLie`. -/
theorem pbwDegenerate_lie_inr_inr (N B : LieSubalgebra K L)
    (hcompl : IsCompl N.toSubmodule B.toSubmodule) (b₁ b₂ : B) :
    ⁅LieAlgebra.SemiDirectSum.inr (pbwDegenerateAction N B hcompl) b₁,
      LieAlgebra.SemiDirectSum.inr (pbwDegenerateAction N B hcompl) b₂⁆ =
      LieAlgebra.SemiDirectSum.inr (pbwDegenerateAction N B hcompl) ⁅b₁, b₂⁆ := by
  simp [LieAlgebra.SemiDirectSum.lie_eq_mk]

/-- The bracket of `inr b` and `inl f` in `PBWDegenerateLie` is the `N`-projection of `⁅b, f⁆`. -/
theorem pbwDegenerate_lie_inr_inl (N B : LieSubalgebra K L)
    (hcompl : IsCompl N.toSubmodule B.toSubmodule) (b : B) (f : AbelianCarrier N) :
    ⁅LieAlgebra.SemiDirectSum.inr (pbwDegenerateAction N B hcompl) b,
      LieAlgebra.SemiDirectSum.inl (pbwDegenerateAction N B hcompl) f⁆ =
      LieAlgebra.SemiDirectSum.inl (pbwDegenerateAction N B hcompl)
        ⟨pbwDegenerateProjLeft N B hcompl ⁅(b : L), (f.val : L)⁆⟩ := by
  simp [LieAlgebra.SemiDirectSum.lie_eq_mk]

/-- The canonical `K`-linear equivalence identifying `PBWDegenerateLie N B hcompl` with `L`. -/
noncomputable def pbwDegenerateLinearEquiv (N B : LieSubalgebra K L)
    (hcompl : IsCompl N.toSubmodule B.toSubmodule) : PBWDegenerateLie N B hcompl ≃ₗ[K] L where
  toFun x := (x.left.val : L) + (x.right : L)
  invFun y := ⟨⟨pbwDegenerateProjLeft N B hcompl y⟩,
    ⟨B.toSubmodule.projection N.toSubmodule hcompl.symm y,
      Submodule.projection_apply_mem hcompl.symm y⟩⟩
  map_add' _ _ := by
    simp only [LieAlgebra.SemiDirectSum.add_eq_mk, AbelianCarrier.val_add, AddMemClass.coe_add]
    abel
  map_smul' _ _ := by
    simp only [LieAlgebra.SemiDirectSum.smul_eq_mk, AbelianCarrier.val_smul, SetLike.val_smul,
      RingHom.id_apply, smul_add]
  left_inv x := by
    ext
    · simp only [map_add, pbwDegenerateProjLeft_apply_of_mem_left N B hcompl x.left.val.2,
        pbwDegenerateProjLeft_apply_of_mem_right N B hcompl x.right.2, add_zero]
    · simp only [map_add, Submodule.projection_apply_of_mem_right hcompl.symm x.left.val.2,
        Submodule.projection_apply_of_mem_left hcompl.symm x.right.2, zero_add]
  right_inv y := by
    simp only [coe_pbwDegenerateProjLeft]
    exact Submodule.projection_add_projection_eq_self hcompl y

/-- Unfolding lemma for `pbwDegenerateLinearEquiv`. -/
theorem pbwDegenerateLinearEquiv_apply (N B : LieSubalgebra K L)
    (hcompl : IsCompl N.toSubmodule B.toSubmodule) (x : PBWDegenerateLie N B hcompl) :
    pbwDegenerateLinearEquiv N B hcompl x = (x.left.val : L) + (x.right : L) := (rfl)

@[simp] theorem pbwDegenerateLinearEquiv_mk (N B : LieSubalgebra K L)
    (hcompl : IsCompl N.toSubmodule B.toSubmodule) (f : AbelianCarrier N) (y : B) :
    pbwDegenerateLinearEquiv N B hcompl ⟨f, y⟩ = (f.val : L) + (y : L) := (rfl)

theorem pbwDegenerateLinearEquiv_inl (N B : LieSubalgebra K L)
    (hcompl : IsCompl N.toSubmodule B.toSubmodule) (f : AbelianCarrier N) :
    pbwDegenerateLinearEquiv N B hcompl
        (LieAlgebra.SemiDirectSum.inl (pbwDegenerateAction N B hcompl) f) = (f.val : L) := by
  simp

theorem pbwDegenerateLinearEquiv_inr (N B : LieSubalgebra K L)
    (hcompl : IsCompl N.toSubmodule B.toSubmodule) (y : B) :
    pbwDegenerateLinearEquiv N B hcompl
        (LieAlgebra.SemiDirectSum.inr (pbwDegenerateAction N B hcompl) y) = (y : L) := by
  simp

theorem pbwDegenerateLinearEquiv_symm_of_mem_left (N B : LieSubalgebra K L)
    (hcompl : IsCompl N.toSubmodule B.toSubmodule) {x : L} (hx : x ∈ N) :
    (pbwDegenerateLinearEquiv N B hcompl).symm x =
      LieAlgebra.SemiDirectSum.inl (pbwDegenerateAction N B hcompl) ⟨⟨x, hx⟩⟩ :=
  (pbwDegenerateLinearEquiv N B hcompl).injective <| by
    rw [LinearEquiv.apply_symm_apply, pbwDegenerateLinearEquiv_inl]

theorem pbwDegenerateLinearEquiv_symm_of_mem_right (N B : LieSubalgebra K L)
    (hcompl : IsCompl N.toSubmodule B.toSubmodule) {x : L} (hx : x ∈ B) :
    (pbwDegenerateLinearEquiv N B hcompl).symm x =
      LieAlgebra.SemiDirectSum.inr (pbwDegenerateAction N B hcompl) ⟨x, hx⟩ :=
  (pbwDegenerateLinearEquiv N B hcompl).injective <| by
    rw [LinearEquiv.apply_symm_apply, pbwDegenerateLinearEquiv_inr]

/-- Transport of `b : Module.Basis ι K L` across `pbwDegenerateLinearEquiv` to a basis of
`PBWDegenerateLie N B hcompl` with the same index set `ι`. -/
noncomputable def pbwDegenerateBasis {ι : Type*} (N B : LieSubalgebra K L)
    (hcompl : IsCompl N.toSubmodule B.toSubmodule) (b : Module.Basis ι K L) :
    Module.Basis ι K (PBWDegenerateLie N B hcompl) :=
  b.map (pbwDegenerateLinearEquiv N B hcompl).symm

@[simp] theorem pbwDegenerateBasis_apply {ι : Type*} (N B : LieSubalgebra K L)
    (hcompl : IsCompl N.toSubmodule B.toSubmodule) (b : Module.Basis ι K L) (i : ι) :
    pbwDegenerateBasis N B hcompl b i = (pbwDegenerateLinearEquiv N B hcompl).symm (b i) :=
  b.map_apply _ i

@[simp] theorem pbwDegenerateBasis_repr {ι : Type*} (N B : LieSubalgebra K L)
    (hcompl : IsCompl N.toSubmodule B.toSubmodule) (b : Module.Basis ι K L)
    (x : PBWDegenerateLie N B hcompl) :
    (pbwDegenerateBasis N B hcompl b).repr x = b.repr (pbwDegenerateLinearEquiv N B hcompl x) := by
  simp [pbwDegenerateBasis]

private theorem basis_repr_eq_zero_of_mem_right {ι : Type*} {N B : LieSubalgebra K L}
    (hcompl : IsCompl N.toSubmodule B.toSubmodule) {b : Module.Basis ι K L} {P : ι → Prop}
    (hN : ∀ i, P i → b i ∈ N) (hB : ∀ i, ¬ P i → b i ∈ B)
    {z : L} (hz : z ∈ B) {j : ι} (hj : P j) : b.repr z j = 0 := by
  classical
  set zN : L := ∑ i ∈ (b.repr z).support.filter P, b.repr z i • b i
  have hsum : zN + ∑ i ∈ (b.repr z).support.filter (fun i ↦ ¬ P i), b.repr z i • b i = z := by
    rw [Finset.sum_filter_add_sum_filter_not]; exact b.linearCombination_repr z
  have hzN : zN = 0 := Submodule.disjoint_def.mp hcompl.disjoint zN
    (Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (hN i (Finset.mem_filter.mp hi).2))
    (eq_sub_of_add_eq hsum ▸ Submodule.sub_mem _ hz
      (Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (hB i (Finset.mem_filter.mp hi).2)))
  have hcoord' : b.repr zN j = b.repr z j := by
    rw [map_sum, Finset.sum_apply']
    by_cases hjm : j ∈ (b.repr z).support
    · rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij])
        (fun h ↦ absurd (Finset.mem_filter.mpr ⟨hjm, hj⟩) h)]; simp
    · rw [Finsupp.notMem_support_iff.mp hjm]
      exact Finset.sum_eq_zero fun i hi ↦ by
        have hij : i ≠ j := fun h ↦ hjm (h ▸ (Finset.mem_filter.mp hi).1); simp [hij]
  rw [← hcoord', hzN, map_zero, Finsupp.zero_apply]

/-- For a basis `b` adapted to `N ⊕ B`, `ad (x : B)` preserves the `¬ P`-subspace in both `L` and
`PBWDegenerateLie N B hcompl`. -/
theorem repr_bracket_eq_zero_of_adapted {ι : Type*} (N B : LieSubalgebra K L)
    (hcompl : IsCompl N.toSubmodule B.toSubmodule) (b : Module.Basis ι K L) {P : ι → Prop}
    (hN : ∀ i, P i → b i ∈ N) (hB : ∀ i, ¬ P i → b i ∈ B) (x : B) :
    (∀ i, ¬ P i → ∀ j, P j → b.repr ⁅(x : L), b i⁆ j = 0) ∧
      (∀ i, ¬ P i → ∀ j, P j →
        (pbwDegenerateBasis N B hcompl b).repr
          ⁅LieAlgebra.SemiDirectSum.inr (pbwDegenerateAction N B hcompl) x,
            pbwDegenerateBasis N B hcompl b i⁆ j = 0) := by
  refine ⟨fun i hi j hj ↦
      basis_repr_eq_zero_of_mem_right hcompl hN hB (B.lie_mem x.2 (hB i hi)) hj,
    fun i hi j hj ↦ ?_⟩
  rw [pbwDegenerateBasis_apply, pbwDegenerateLinearEquiv_symm_of_mem_right N B hcompl (hB i hi),
    pbwDegenerate_lie_inr_inr, pbwDegenerateBasis_repr, pbwDegenerateLinearEquiv_inr]
  exact basis_repr_eq_zero_of_mem_right hcompl hN hB (B.lie_mem x.2 (hB i hi)) hj

/-- **Exact coincidence of pure-`P` adjoint derivations on `L` and `PBWDegenerateLie`**: for any
basis `b` adapted to `N ⊕ B` and any `x : B`, the pure-`P` derivation of `inr x` on
`PBWDegenerateLie N B hcompl` equals the pure-`P` derivation of `(x : L)` on `L`. -/
theorem lieDerivPure_pbwDegenerateBasis_eq {ι : Type*} (N B : LieSubalgebra K L)
    (hcompl : IsCompl N.toSubmodule B.toSubmodule) (b : Module.Basis ι K L) {P : ι → Prop}
    (hN : ∀ i, P i → b i ∈ N) (hB : ∀ i, ¬ P i → b i ∈ B) (x : B) :
    lieDerivPure P (pbwDegenerateBasis N B hcompl b)
        (LieAlgebra.SemiDirectSum.inr (pbwDegenerateAction N B hcompl) x) =
      lieDerivPure P b (x : L) := by
  apply MvPolynomial.derivation_ext; intro i
  by_cases hi : P i
  · classical
    rw [lieDerivPure_X_of_pos _ _ hi, lieDerivPure_X_of_pos _ _ hi, lieDeriv_X, lieDeriv_X,
      pbwDegenerateBasis_apply, pbwDegenerateLinearEquiv_symm_of_mem_left N B hcompl (hN i hi),
      pbwDegenerate_lie_inr_inl, pbwDegenerateBasis_repr, pbwDegenerateLinearEquiv_inl]
    set v₁ := b.repr (pbwDegenerateProjLeft N B hcompl ⁅(x : L), b i⁆ : L)
    set v₂ := b.repr ⁅(x : L), b i⁆
    simp only [Finsupp.sum, map_sum, map_smul]
    conv_lhs =>
      rw [Finset.sum_subset (Finset.subset_union_left (s₁ := v₁.support) (s₂ := v₂.support))
        fun j _ hj ↦ by rw [Finsupp.notMem_support_iff.mp hj, zero_smul]]
    conv_rhs =>
      rw [Finset.sum_subset (Finset.subset_union_right (s₁ := v₁.support) (s₂ := v₂.support))
        fun j _ hj ↦ by rw [Finsupp.notMem_support_iff.mp hj, zero_smul]]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : P j
    · have h0 := basis_repr_eq_zero_of_mem_right hcompl hN hB
        (sub_pbwDegenerateProjLeft_mem_right N B hcompl ⁅(x : L), b i⁆) hj
      rw [map_sub, Finsupp.sub_apply, sub_eq_zero] at h0; rw [h0]
    · rw [projPure_X_of_neg hj, smul_zero, smul_zero]
  · rw [lieDerivPure_X_of_neg _ _ hi, lieDerivPure_X_of_neg _ _ hi]

private theorem ι_pow_mem_pbwFiltration {M : Type*} [LieRing M] [LieAlgebra K M]
    {ι : Type*} [LinearOrder ι] (b : Module.Basis ι K M) (i : ι) (d : ℕ) :
    _root_.UniversalEnvelopingAlgebra.ι K (b i) ^ d ∈ pbwFiltration K M d := by
  rw [← b.pbwBasis_single i d, mem_pbwFiltration_iff_pbwEquiv b, b.pbwEquiv_apply,
    b.pbwEval_pbwBasis]
  intro γ hγ
  classical
  rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγ), Finsupp.degree_single]

/-- **Simultaneous `degRevLex` leading-monomial theorem on `U(L)` and `U(PBWDegenerateLie)`**:
for any basis `b` adapted to `N ⊕ B` with pure-`P` indices preceding `¬ P` indices, any list
`xs : List B`, any `i : ι` with `P i`, and `d : ℕ`, if the pure-`P` polynomial
`p' := xs.foldr (fun (x : B) q ↦ lieDerivPure P b (x : L) q) (X i ^ d)` is nonzero, then the
iterated adjoint commutators applied to `ι (b i) ^ d` in `U(L)` and to
`ι (pbwDegenerateBasis N B hcompl b i) ^ d` in `U(PBWDegenerateLie N B hcompl)` are both nonzero
and share the exact same `degRevLex` PBW degree (`degRevLex.degree p'`) and leading coefficient
(`degRevLex.leadingCoeff p'`). -/
theorem pbwDegree_iterated_adU_pbwDegenerate_eq {ι : Type*} [LinearOrder ι] [WellFoundedGT ι]
    (N B : LieSubalgebra K L) (hcompl : IsCompl N.toSubmodule B.toSubmodule)
    (b : Module.Basis ι K L) {P : ι → Prop}
    (hP : ∀ i j, P i → ¬ P j → i < j)
    (hN : ∀ i, P i → b i ∈ N) (hB : ∀ i, ¬ P i → b i ∈ B)
    (xs : List B) {i : ι} (hi : P i) (d : ℕ)
    (hp' : xs.foldr (fun (x : B) q ↦ lieDerivPure P b (x : L) q) (X i ^ d) ≠ 0) :
    xs.foldr (fun (x : B) v ↦ adU (x : L) v)
        (_root_.UniversalEnvelopingAlgebra.ι K (b i) ^ d) ≠ 0 ∧
      xs.foldr
          (fun (x : B) v ↦ adU (LieAlgebra.SemiDirectSum.inr (pbwDegenerateAction N B hcompl) x) v)
          (_root_.UniversalEnvelopingAlgebra.ι K (pbwDegenerateBasis N B hcompl b i) ^ d) ≠ 0 ∧
      pbwDegree TauCeti.MonomialOrder.degRevLex b
          (xs.foldr (fun (x : B) v ↦ adU (x : L) v)
            (_root_.UniversalEnvelopingAlgebra.ι K (b i) ^ d)) =
        TauCeti.MonomialOrder.degRevLex.degree
          (xs.foldr (fun (x : B) q ↦ lieDerivPure P b (x : L) q) (X i ^ d)) ∧
      pbwDegree TauCeti.MonomialOrder.degRevLex (pbwDegenerateBasis N B hcompl b)
          (xs.foldr
            (fun (x : B) v ↦
              adU (LieAlgebra.SemiDirectSum.inr (pbwDegenerateAction N B hcompl) x) v)
            (_root_.UniversalEnvelopingAlgebra.ι K (pbwDegenerateBasis N B hcompl b i) ^ d)) =
        TauCeti.MonomialOrder.degRevLex.degree
          (xs.foldr (fun (x : B) q ↦ lieDerivPure P b (x : L) q) (X i ^ d)) ∧
      pbwLeadingCoeff TauCeti.MonomialOrder.degRevLex b
          (xs.foldr (fun (x : B) v ↦ adU (x : L) v)
            (_root_.UniversalEnvelopingAlgebra.ι K (b i) ^ d)) =
        TauCeti.MonomialOrder.degRevLex.leadingCoeff
          (xs.foldr (fun (x : B) q ↦ lieDerivPure P b (x : L) q) (X i ^ d)) ∧
      pbwLeadingCoeff TauCeti.MonomialOrder.degRevLex (pbwDegenerateBasis N B hcompl b)
          (xs.foldr
            (fun (x : B) v ↦
              adU (LieAlgebra.SemiDirectSum.inr (pbwDegenerateAction N B hcompl) x) v)
            (_root_.UniversalEnvelopingAlgebra.ι K (pbwDegenerateBasis N B hcompl b i) ^ d)) =
        TauCeti.MonomialOrder.degRevLex.leadingCoeff
          (xs.foldr (fun (x : B) q ↦ lieDerivPure P b (x : L) q) (X i ^ d)) := by
  set b' := pbwDegenerateBasis N B hcompl b
  set inrB := LieAlgebra.SemiDirectSum.inr (pbwDegenerateAction N B hcompl)
  have hinit₁ := projPure_homogeneousComponent_pbwEquiv_ι_pow (P := P) b hi d
  have hinit₂ := projPure_homogeneousComponent_pbwEquiv_ι_pow (P := P) b' hi d
  have hfold_p₂ : (xs.map inrB).foldr (fun y q ↦ lieDerivPure P b' y q) (X i ^ d) =
      xs.foldr (fun (x : B) q ↦ lieDerivPure P b (x : L) q) (X i ^ d) := by
    rw [List.foldr_map]
    congr 1; funext x q
    rw [lieDerivPure_pbwDegenerateBasis_eq N B hcompl b hN hB x]
  have ⟨_, hne₁, hdeg₁, hlc₁⟩ := pbwDegree_iterated_adU b hP (ι_pow_mem_pbwFiltration b i d)
    (xs.map fun x : B ↦ (x : L))
    (fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
      exact (repr_bracket_eq_zero_of_adapted N B hcompl b hN hB x).1)
    (by rwa [hinit₁, List.foldr_map])
  have ⟨_, hne₂, hdeg₂, hlc₂⟩ := pbwDegree_iterated_adU b' hP (ι_pow_mem_pbwFiltration b' i d)
    (xs.map inrB)
    (fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
      exact (repr_bracket_eq_zero_of_adapted N B hcompl b hN hB x).2)
    (by rwa [hinit₂, hfold_p₂])
  simp only [List.foldr_map, hinit₁, hinit₂, hfold_p₂] at hne₁ hdeg₁ hlc₁ hne₂ hdeg₂ hlc₂
  exact ⟨hne₁, hne₂, hdeg₁, hdeg₂, hlc₁, hlc₂⟩

end PBWDegenerate

end Papers.arxiv_2401_01634
