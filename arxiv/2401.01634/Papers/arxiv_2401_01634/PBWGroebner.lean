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

public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis
public import TauCeti.Data.Finsupp.MonomialOrder.DegRevLex

import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.LeadingTerm

/-!
# PBW Monomial Orders, Compatibility, and Left Gröbner Bases

Monomial orders, leading terms, PBW-compatible orders, normal-form reduction, left PBW Gröbner
bases, and permutation reordering for `UniversalEnvelopingAlgebra K L`, proved under standard Lean
axioms.

## Main declarations

* `pbwDegree`, `pbwWithBotDegree`, `pbwLeadingCoeff`, `pbwLeadingTerm`: monomial-order leading
  data transported along `b.pbwEquiv`.
* `IsPBWCompatibleOrder`, `isPBWCompatibleOrder_degRevLex`, `pbwDegree_mul`, `pbwLeadingCoeff_mul`,
  `pbwDegree_pow`, `pbwLeadingCoeff_pow`: PBW compatibility, universal `degRevLex` compatibility,
  and multiplicativity over a field.
* `IsPBWLeftGrobnerBasis`, `IsMinimalPBWLeftGrobnerBasis`, `pbwStandardMonomials`,
  `exists_pbwStandard_sub_mem_span`, `isPBWLeftGrobnerBasis_of_linearIndependent_standard`,
  `pbwStandardMonomialBasis`: left PBW Gröbner bases, normal-form reduction, linear-independence
  Gröbner criterion, and standard monomial basis of `U(L) ⧸ I`.
* `pbwMonomial_perm_sub_mem_pbwFiltrationPrevious`,
  `pbwMonomial_perm_eq_add_mem_pbwFiltrationPrevious`: PBW permutation reordering modulo lower
  degree.

## Source correspondence

Sections 1, 2.2 (Definition 4), and 3 (Proposition 1 and Step 2) of `arXiv:2401.01634v2`.
-/

public section

namespace Papers.arxiv_2401_01634

open MvPolynomial TauCeti.UniversalEnvelopingAlgebra
open TauCeti.MonomialOrder (degRevLex)
open scoped MonomialOrder

/-! ### PBW monomial orders, leading terms, and filtration support -/

section PBWMonomialOrder

variable {K : Type*} {L : Type*} {ι : Type*}
  [CommRing K] [LieRing L] [LieAlgebra K L] [LinearOrder ι]
  (m : MonomialOrder ι) (b : Module.Basis ι K L)

/-- The PBW leading exponent vector of `u : UniversalEnvelopingAlgebra K L` for `(m, b)`. -/
noncomputable def pbwDegree (u : UniversalEnvelopingAlgebra K L) : ι →₀ ℕ :=
  m.degree (b.pbwEquiv u)

/-- The `WithBot`-valued PBW leading exponent vector of `u`, taking value `⊥` at `0`. -/
noncomputable def pbwWithBotDegree (u : UniversalEnvelopingAlgebra K L) : WithBot (ι →₀ ℕ) :=
  m.withBotDegree (b.pbwEquiv u)

/-- The PBW leading coefficient of `u : UniversalEnvelopingAlgebra K L` for `(m, b)`. -/
noncomputable def pbwLeadingCoeff (u : UniversalEnvelopingAlgebra K L) : K :=
  m.leadingCoeff (b.pbwEquiv u)

/-- The PBW leading term of `u : UniversalEnvelopingAlgebra K L` for `(m, b)`. -/
noncomputable def pbwLeadingTerm (u : UniversalEnvelopingAlgebra K L) :
    UniversalEnvelopingAlgebra K L :=
  b.pbwEquiv.symm (m.leadingTerm (b.pbwEquiv u))

/-- Unfolding lemma for `pbwDegree`. -/
theorem pbwDegree_def (u : UniversalEnvelopingAlgebra K L) :
    pbwDegree m b u = m.degree (b.pbwEquiv u) := (rfl)
/-- Unfolding lemma for `pbwWithBotDegree`. -/
theorem pbwWithBotDegree_def (u : UniversalEnvelopingAlgebra K L) :
    pbwWithBotDegree m b u = m.withBotDegree (b.pbwEquiv u) := (rfl)
/-- Unfolding lemma for `pbwLeadingCoeff`. -/
theorem pbwLeadingCoeff_def (u : UniversalEnvelopingAlgebra K L) :
    pbwLeadingCoeff m b u = m.leadingCoeff (b.pbwEquiv u) := (rfl)
/-- Unfolding lemma for `pbwLeadingTerm`. -/
theorem pbwLeadingTerm_def (u : UniversalEnvelopingAlgebra K L) :
    pbwLeadingTerm m b u = b.pbwEquiv.symm (m.leadingTerm (b.pbwEquiv u)) := (rfl)

@[simp] theorem pbwDegree_zero : pbwDegree m b 0 = 0 := by simp [pbwDegree_def]
@[simp] theorem pbwWithBotDegree_zero : pbwWithBotDegree m b 0 = ⊥ := by simp [pbwWithBotDegree_def]
@[simp] theorem pbwLeadingCoeff_zero : pbwLeadingCoeff m b 0 = 0 := by simp [pbwLeadingCoeff_def]
@[simp] theorem pbwLeadingTerm_zero : pbwLeadingTerm m b 0 = 0 := by simp [pbwLeadingTerm_def]

@[simp] theorem pbwDegree_pbwBasis [Nontrivial K] (α : ι →₀ ℕ) :
    pbwDegree m b (b.pbwBasis α) = α := by classical simp [pbwDegree_def, m.degree_monomial]
@[simp] theorem pbwWithBotDegree_pbwBasis [Nontrivial K] (α : ι →₀ ℕ) :
    pbwWithBotDegree m b (b.pbwBasis α) = α := by
  classical simp [pbwWithBotDegree_def, m.withBotDegree_monomial]
@[simp] theorem pbwLeadingCoeff_pbwBasis (α : ι →₀ ℕ) :
    pbwLeadingCoeff m b (b.pbwBasis α) = 1 := by simp [pbwLeadingCoeff_def]
@[simp] theorem pbwLeadingTerm_pbwBasis (α : ι →₀ ℕ) :
    pbwLeadingTerm m b (b.pbwBasis α) = b.pbwBasis α := by simp [pbwLeadingTerm_def]

theorem pbwLeadingCoeff_ne_zero_iff {u : UniversalEnvelopingAlgebra K L} :
    pbwLeadingCoeff m b u ≠ 0 ↔ u ≠ 0 := by
  rw [pbwLeadingCoeff_def, m.leadingCoeff_ne_zero_iff, b.pbwEquiv.map_ne_zero_iff]
@[simp] theorem pbwLeadingCoeff_eq_zero_iff {u : UniversalEnvelopingAlgebra K L} :
    pbwLeadingCoeff m b u = 0 ↔ u = 0 := by
  rw [pbwLeadingCoeff_def, m.leadingCoeff_eq_zero_iff, b.pbwEquiv.map_eq_zero_iff]
@[simp] theorem pbwLeadingTerm_eq_zero_iff {u : UniversalEnvelopingAlgebra K L} :
    pbwLeadingTerm m b u = 0 ↔ u = 0 := by
  rw [pbwLeadingTerm_def, b.pbwEquiv.symm.map_eq_zero_iff, m.leadingTerm_eq_zero_iff,
    b.pbwEquiv.map_eq_zero_iff]
@[simp] theorem pbwWithBotDegree_eq_bot_iff {u : UniversalEnvelopingAlgebra K L} :
    pbwWithBotDegree m b u = ⊥ ↔ u = 0 := by
  rw [pbwWithBotDegree_def, m.withBotDegree_eq_bot_iff, b.pbwEquiv.map_eq_zero_iff]
@[simp] theorem pbwWithBotDegree_eq_coe_pbwDegree_iff {u : UniversalEnvelopingAlgebra K L} :
    pbwWithBotDegree m b u = pbwDegree m b u ↔ u ≠ 0 := by
  rw [pbwWithBotDegree_def, pbwDegree_def, m.withBotDegree_eq_coe_degree_iff,
    b.pbwEquiv.map_ne_zero_iff]

theorem pbwWithBotDegree_lt_pbwWithBotDegree_iff {u v : UniversalEnvelopingAlgebra K L} :
    pbwWithBotDegree m b u ≺'[m] pbwWithBotDegree m b v ↔
      (pbwDegree m b u ≺[m] pbwDegree m b v ∨ (u = 0 ∧ v ≠ 0)) := by
  rw [pbwWithBotDegree_def, pbwWithBotDegree_def, pbwDegree_def, pbwDegree_def,
    m.withBotDegree_lt_withBotDegree_iff, b.pbwEquiv.map_eq_zero_iff, b.pbwEquiv.map_ne_zero_iff]

/-- The PBW leading term expressed as `pbwLeadingCoeff m b u • b.pbwBasis (pbwDegree m b u)`. -/
theorem pbwLeadingTerm_eq_smul_pbwBasis (u : UniversalEnvelopingAlgebra K L) :
    pbwLeadingTerm m b u = pbwLeadingCoeff m b u • b.pbwBasis (pbwDegree m b u) := by
  rw [pbwLeadingTerm_def, ← MonomialOrder.C_mul_leadingCoeff_monomial_degree, ← smul_eq_C_mul,
    map_smul, b.pbwEquiv_symm_monomial, pbwLeadingCoeff_def, pbwDegree_def]

@[simp] theorem pbwDegree_neg (u : UniversalEnvelopingAlgebra K L) :
    pbwDegree m b (-u) = pbwDegree m b u := by simp [pbwDegree_def]
@[simp] theorem pbwWithBotDegree_neg (u : UniversalEnvelopingAlgebra K L) :
    pbwWithBotDegree m b (-u) = pbwWithBotDegree m b u := by simp [pbwWithBotDegree_def]

theorem pbwDegree_add_le (u v : UniversalEnvelopingAlgebra K L) :
    m.toSyn (pbwDegree m b (u + v)) ≤ m.toSyn (pbwDegree m b u) ⊔ m.toSyn (pbwDegree m b v) := by
  simpa [pbwDegree_def] using m.degree_add_le (f := b.pbwEquiv u) (g := b.pbwEquiv v)
theorem pbwDegree_add_of_lt {u v : UniversalEnvelopingAlgebra K L}
    (h : pbwDegree m b v ≺[m] pbwDegree m b u) : pbwDegree m b (u + v) = pbwDegree m b u := by
  simpa [pbwDegree_def] using m.degree_add_of_lt h
theorem pbwLeadingCoeff_add_of_lt {u v : UniversalEnvelopingAlgebra K L}
    (h : pbwDegree m b v ≺[m] pbwDegree m b u) :
    pbwLeadingCoeff m b (u + v) = pbwLeadingCoeff m b u := by
  simpa [pbwLeadingCoeff_def] using m.leadingCoeff_add_of_lt h
theorem pbwDegree_sub_le (u v : UniversalEnvelopingAlgebra K L) :
    m.toSyn (pbwDegree m b (u - v)) ≤ m.toSyn (pbwDegree m b u) ⊔ m.toSyn (pbwDegree m b v) := by
  simpa [pbwDegree_def] using m.degree_sub_le (f := b.pbwEquiv u) (g := b.pbwEquiv v)
theorem pbwDegree_sub_of_lt {u v : UniversalEnvelopingAlgebra K L}
    (h : pbwDegree m b v ≺[m] pbwDegree m b u) : pbwDegree m b (u - v) = pbwDegree m b u := by
  simpa [pbwDegree_def] using m.degree_sub_of_lt h
theorem pbwLeadingCoeff_sub_of_lt {u v : UniversalEnvelopingAlgebra K L}
    (h : pbwDegree m b v ≺[m] pbwDegree m b u) :
    pbwLeadingCoeff m b (u - v) = pbwLeadingCoeff m b u := by
  simpa [pbwLeadingCoeff_def] using m.leadingCoeff_sub_of_lt h

theorem pbwDegree_sub_pbwLeadingTerm_lt_iff {u : UniversalEnvelopingAlgebra K L} :
    pbwDegree m b (u - pbwLeadingTerm m b u) ≺[m] pbwDegree m b u ↔ pbwDegree m b u ≠ 0 := by
  rw [pbwDegree_def, pbwDegree_def, map_sub, pbwLeadingTerm_def, b.pbwEquiv.apply_symm_apply]
  exact m.degree_sub_leadingTerm_lt_iff (f := b.pbwEquiv u)

/-- Subtracting the PBW leading term of a nonzero element strictly lowers its `WithBot` degree. -/
theorem pbwWithBotDegree_sub_pbwLeadingTerm_lt {u : UniversalEnvelopingAlgebra K L} (hu : u ≠ 0) :
    pbwWithBotDegree m b (u - pbwLeadingTerm m b u) ≺'[m] pbwWithBotDegree m b u := by
  rw [pbwWithBotDegree_lt_pbwWithBotDegree_iff]
  by_cases hdeg : pbwDegree m b u = 0
  · refine Or.inr ⟨b.pbwEquiv.injective ?_, hu⟩
    have hEq : b.pbwEquiv u = m.leadingTerm (b.pbwEquiv u) := by
      rw [MonomialOrder.leadingTerm, show m.degree (b.pbwEquiv u) = 0 from hdeg, ← C_apply]
      exact m.eq_C_of_degree_eq_zero hdeg
    rw [map_sub, map_zero, pbwLeadingTerm_def, b.pbwEquiv.apply_symm_apply, ← hEq, sub_self]
  · exact Or.inl ((pbwDegree_sub_pbwLeadingTerm_lt_iff m b).mpr hdeg)

/-- If `u ≠ 0` and `v` has the same PBW leading term as `u`, then `u - v` has strictly smaller
`WithBot` PBW degree than `u`. -/
theorem pbwWithBotDegree_sub_lt_of_pbwLeadingTerm_eq {u v : UniversalEnvelopingAlgebra K L}
    (hu : u ≠ 0) (hlt : pbwLeadingTerm m b u = pbwLeadingTerm m b v) :
    pbwWithBotDegree m b (u - v) ≺'[m] pbwWithBotDegree m b u := by
  have hv : v ≠ 0 := fun hv0 ↦ hu <| by
    rw [← pbwLeadingTerm_eq_zero_iff m b, hlt, hv0, pbwLeadingTerm_zero]
  have hlt' : pbwWithBotDegree m b v = pbwWithBotDegree m b u := by
    rw [pbwWithBotDegree_def, ← m.withBotDegree_leadingTerm,
      ← b.pbwEquiv.apply_symm_apply (m.leadingTerm (b.pbwEquiv v)), ← pbwLeadingTerm_def, ← hlt,
      pbwLeadingTerm_def, b.pbwEquiv.apply_symm_apply, m.withBotDegree_leadingTerm,
      pbwWithBotDegree_def]
  rw [show u - v = (u - pbwLeadingTerm m b u) - (v - pbwLeadingTerm m b v) by rw [← hlt]; abel,
    sub_eq_add_neg, pbwWithBotDegree_def, map_add, map_neg]
  refine lt_of_le_of_lt (m.withBotDegree_add_le _ _) ?_
  rw [m.withBotDegree_neg]
  exact sup_lt_iff.mpr ⟨pbwWithBotDegree_sub_pbwLeadingTerm_lt m b hu,
    hlt' ▸ pbwWithBotDegree_sub_pbwLeadingTerm_lt m b hv⟩

theorem pbwDegree_smul [NoZeroDivisors K] {c : K} (hc : c ≠ 0)
    (u : UniversalEnvelopingAlgebra K L) : pbwDegree m b (c • u) = pbwDegree m b u := by
  have : Nontrivial K := nontrivial_of_ne c 0 hc
  simpa [pbwDegree_def] using m.degree_smul_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_ne_zero.mpr hc) (f := b.pbwEquiv u)

theorem pbwLeadingCoeff_smul [NoZeroDivisors K] (c : K) (u : UniversalEnvelopingAlgebra K L) :
    pbwLeadingCoeff m b (c • u) = c * pbwLeadingCoeff m b u := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [pbwLeadingCoeff_def, MonomialOrder.leadingCoeff, ← pbwDegree_def, pbwDegree_smul m b hc,
      map_smul, coeff_smul, smul_eq_mul, pbwDegree_def, pbwLeadingCoeff_def,
      MonomialOrder.leadingCoeff]

/-- Expansion of `u : UniversalEnvelopingAlgebra K L` along the ordered PBW basis `b.pbwBasis`
indexed by `(b.pbwEquiv u).support`. -/
theorem eq_sum_pbwBasis (u : UniversalEnvelopingAlgebra K L) :
    u = ∑ α ∈ (b.pbwEquiv u).support, (b.pbwEquiv u).coeff α • b.pbwBasis α := by
  apply b.pbwEquiv.injective; rw [map_sum]
  conv_lhs => rw [(b.pbwEquiv u).as_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_smul, b.pbwEquiv_apply (b.pbwBasis α), b.pbwEval_pbwBasis, smul_eq_C_mul,
    C_mul_monomial, mul_one]

/-- The polynomial coefficient of `b.pbwEquiv u` at `α` agrees with `b.pbwBasis.repr u α`. -/
theorem pbwEquiv_coeff_eq_pbwBasis_repr (u : UniversalEnvelopingAlgebra K L) (α : ι →₀ ℕ) :
    (b.pbwEquiv u).coeff α = b.pbwBasis.repr u α := by
  classical
  have h : (MvPolynomial.lcoeff K α).comp b.pbwEquiv.toLinearMap =
      (Finsupp.lapply α).comp b.pbwBasis.repr.toLinearMap :=
    b.pbwBasis.ext fun γ ↦ by
      simp [b.pbwEquiv_apply, b.pbwEval_pbwBasis, MvPolynomial.coeff_monomial,
        Finsupp.single_apply, eq_comm]
  exact LinearMap.congr_fun h u

/-- Membership in `pbwFiltration K L d` characterized by the support of `b.pbwEquiv u`. -/
theorem mem_pbwFiltration_iff_pbwEquiv {d : ℕ} {u : UniversalEnvelopingAlgebra K L} :
    u ∈ pbwFiltration K L d ↔ ∀ γ ∈ (b.pbwEquiv u).support, γ.degree ≤ d := by
  have hsupp : (b.pbwEquiv u).support = (b.pbwBasis.repr u).support := Finset.ext fun α ↦ by
    rw [MvPolynomial.mem_support_iff, Finsupp.mem_support_iff, pbwEquiv_coeff_eq_pbwBasis_repr]
  rw [b.mem_pbwFiltration_iff_pbwBasis_repr, hsupp]

/-- Membership in `pbwFiltrationPrevious K L d` characterized by the support of `b.pbwEquiv u`. -/
theorem mem_pbwFiltrationPrevious_iff_pbwEquiv {d : ℕ} {u : UniversalEnvelopingAlgebra K L} :
    u ∈ pbwFiltrationPrevious K L d ↔ ∀ γ ∈ (b.pbwEquiv u).support, γ.degree < d := by
  cases d with
  | zero =>
      simp only [pbwFiltrationPrevious_zero, Submodule.mem_bot, Nat.not_lt_zero, imp_false]
      refine ⟨fun hu γ hγ ↦ by simp [hu] at hγ, fun h ↦ b.pbwEquiv.injective ?_⟩
      rw [map_zero, ← MvPolynomial.support_eq_empty]
      exact Finset.eq_empty_iff_forall_notMem.mpr h
  | succ d =>
      rw [pbwFiltrationPrevious_succ, mem_pbwFiltration_iff_pbwEquiv b]; simp only [Nat.lt_succ_iff]

/-- Every exponent vector in the support of `u ∈ pbwFiltrationPrevious K L d` has degree `< d`. -/
theorem degree_lt_of_mem_pbwFiltrationPrevious {d : ℕ} {u : UniversalEnvelopingAlgebra K L}
    (hu : u ∈ pbwFiltrationPrevious K L d) {γ : ι →₀ ℕ} (hγ : γ ∈ (b.pbwEquiv u).support) :
    γ.degree < d := (mem_pbwFiltrationPrevious_iff_pbwEquiv b).mp hu γ hγ

/-- If `u ∈ pbwFiltration K L d`, then `(pbwDegree m b u).degree ≤ d`. -/
theorem pbwDegree_mem_pbwFiltration_le {d : ℕ} {u : UniversalEnvelopingAlgebra K L}
    (hu : u ∈ pbwFiltration K L d) : (pbwDegree m b u).degree ≤ d := by
  by_cases h0 : u = 0
  · simp [h0]
  · exact (mem_pbwFiltration_iff_pbwEquiv b).mp hu _
      (m.degree_mem_support (b.pbwEquiv.map_ne_zero_iff.mpr h0))

/-- If `u ∈ pbwFiltrationPrevious K L d` is nonzero, then `(pbwDegree m b u).degree < d`. -/
theorem pbwDegree_mem_pbwFiltrationPrevious_lt {d : ℕ} {u : UniversalEnvelopingAlgebra K L}
    (hu : u ∈ pbwFiltrationPrevious K L d) (hne : u ≠ 0) : (pbwDegree m b u).degree < d :=
  degree_lt_of_mem_pbwFiltrationPrevious b hu
    (m.degree_mem_support (b.pbwEquiv.map_ne_zero_iff.mpr hne))

end PBWMonomialOrder

/-! ### PBW-compatible monomial orders and `degRevLex` compatibility -/

section PBWCompatibility

variable {K : Type*} {L : Type*} {ι : Type*}
  [CommRing K] [LieRing L] [LieAlgebra K L] [LinearOrder ι]

/-- A monomial order `m` on `ι` is *PBW-compatible* with respect to `b` if for all `α, β`,
`b.pbwBasis α * b.pbwBasis β - b.pbwBasis (α + β)` has `WithBot` PBW degree `< α + β`. -/
def IsPBWCompatibleOrder (m : MonomialOrder ι) (b : Module.Basis ι K L) : Prop :=
  ∀ α β : ι →₀ ℕ,
    pbwWithBotDegree m b (b.pbwBasis α * b.pbwBasis β - b.pbwBasis (α + β)) ≺'[m]
      ((α + β : ι →₀ ℕ) : WithBot (ι →₀ ℕ))

/-- Unfolding lemma for `IsPBWCompatibleOrder`. -/
theorem isPBWCompatibleOrder_def (m : MonomialOrder ι) (b : Module.Basis ι K L) :
    IsPBWCompatibleOrder m b ↔
      ∀ α β : ι →₀ ℕ,
        pbwWithBotDegree m b (b.pbwBasis α * b.pbwBasis β - b.pbwBasis (α + β)) ≺'[m]
          ((α + β : ι →₀ ℕ) : WithBot (ι →₀ ℕ)) := Iff.rfl

private theorem perm_sort_toMultiset_append (α β : ι →₀ ℕ) :
    ((α.toMultiset.sort (· ≤ ·)) ++ (β.toMultiset.sort (· ≤ ·))).Perm
      ((α + β).toMultiset.sort (· ≤ ·)) := by
  rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, Multiset.sort_eq, Multiset.sort_eq,
    Multiset.sort_eq, Finsupp.toMultiset_add]

/-- Multiplying two ordered PBW basis monomials differs from `b.pbwBasis (α + β)` by an element
of strictly smaller PBW filtration degree. -/
theorem pbwBasis_mul_sub_mem_pbwFiltrationPrevious (b : Module.Basis ι K L) (α β : ι →₀ ℕ) :
    b.pbwBasis α * b.pbwBasis β - b.pbwBasis (α + β) ∈
      pbwFiltrationPrevious K L (α + β).degree := by
  rw [b.pbwBasis_apply, b.pbwBasis_apply, b.pbwBasis_apply, ← pbwMonomial_append]
  have hlen : ((α.toMultiset.sort (· ≤ ·)) ++ (β.toMultiset.sort (· ≤ ·))).length =
      (α + β).degree := by
    rw [List.length_append, Multiset.length_sort, Multiset.length_sort,
      Finsupp.card_toMultiset_eq_degree, Finsupp.card_toMultiset_eq_degree, map_add]
  rw [← hlen]
  exact pbwMonomial_sub_pbwMonomial_mem_pbwFiltrationPrevious_of_perm K L b
    (perm_sort_toMultiset_append α β)

private theorem prod_map_ι_eq_of_perm_of_trivialBracket
    (hbr : ∀ x y : L, ⁅x, y⁆ = 0) {l₁ l₂ : List L} (h : l₁.Perm l₂) :
    (l₁.map ⇑(_root_.UniversalEnvelopingAlgebra.ι K)).prod =
      (l₂.map ⇑(_root_.UniversalEnvelopingAlgebra.ι K)).prod := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.prod_cons, ih]
  | swap x y _ =>
      simp only [List.map_cons, List.prod_cons, ← mul_assoc]
      exact congrArg (· * _) (commute_of_lie_eq_zero (RingHom.id _) (hbr y x)).eq
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Any monomial order is PBW-compatible when `L` has trivial Lie bracket. -/
theorem isPBWCompatibleOrder_of_trivialBracket
    (m : MonomialOrder ι) (b : Module.Basis ι K L) (hbr : ∀ x y : L, ⁅x, y⁆ = 0) :
    IsPBWCompatibleOrder m b := fun α β ↦ by
  have hmul : b.pbwBasis α * b.pbwBasis β = b.pbwBasis (α + β) := by
    rw [b.pbwBasis_apply, b.pbwBasis_apply, b.pbwBasis_apply, ← pbwMonomial_append,
      pbwMonomial_def, pbwMonomial_def]
    exact prod_map_ι_eq_of_perm_of_trivialBracket hbr ((perm_sort_toMultiset_append α β).map b)
  rw [hmul, sub_self, pbwWithBotDegree_zero, m.toWithBotSyn_apply_bot, m.toWithBotSyn_apply_coe]
  exact WithBot.bot_lt_coe _

/-- `TauCeti.MonomialOrder.degRevLex` is PBW-compatible for every Lie algebra and every ordered
basis indexed by a linear order with `WellFoundedGT`. -/
theorem isPBWCompatibleOrder_degRevLex [WellFoundedGT ι] (b : Module.Basis ι K L) :
    IsPBWCompatibleOrder (TauCeti.MonomialOrder.degRevLex (σ := ι)) b := fun α β ↦ by
  set m := TauCeti.MonomialOrder.degRevLex (σ := ι)
  set r := b.pbwBasis α * b.pbwBasis β - b.pbwBasis (α + β)
  by_cases hr : r = 0
  · rw [hr, pbwWithBotDegree_zero, m.toWithBotSyn_apply_bot, m.toWithBotSyn_apply_coe]
    exact WithBot.bot_lt_coe _
  · rw [(pbwWithBotDegree_eq_coe_pbwDegree_iff m b).mpr hr, m.toWithBotSyn_apply_coe,
      m.toWithBotSyn_apply_coe, WithBot.coe_lt_coe, TauCeti.MonomialOrder.degRevLex_lt_iff,
      TauCeti.DegRevLex.lt_iff]
    exact Or.inl (pbwDegree_mem_pbwFiltrationPrevious_lt m b
      (pbwBasis_mul_sub_mem_pbwFiltrationPrevious b α β) hr)

end PBWCompatibility

section PBWCompatibilityField

variable {K : Type*} {L : Type*} {ι : Type*}
  [Field K] [LieRing L] [LieAlgebra K L] [LinearOrder ι]
  (m : MonomialOrder ι) (b : Module.Basis ι K L)

private theorem pbwEquiv_pbwBasis_mul (α β : ι →₀ ℕ) :
    b.pbwEquiv (b.pbwBasis α * b.pbwBasis β) =
      monomial (α + β) 1 + b.pbwEquiv (b.pbwBasis α * b.pbwBasis β - b.pbwBasis (α + β)) := by
  rw [← b.pbwEval_pbwBasis, ← b.pbwEquiv_apply, ← map_add, add_sub_cancel]

/-- Under a PBW-compatible monomial order over a field, the product of two ordered PBW basis
monomials has PBW degree equal to the sum of their exponent vectors. -/
theorem pbwDegree_pbwBasis_mul_pbwBasis (hcompat : IsPBWCompatibleOrder m b) (α β : ι →₀ ℕ) :
    pbwDegree m b (b.pbwBasis α * b.pbwBasis β) = α + β := by
  classical
  have hmon : m.withBotDegree (monomial (α + β) (1 : K)) =
      ((α + β : ι →₀ ℕ) : WithBot (ι →₀ ℕ)) := by
    rw [m.withBotDegree_monomial, ite_eq_right one_ne_zero]
  have hwbd : m.withBotDegree (b.pbwEquiv (b.pbwBasis α * b.pbwBasis β)) =
      ((α + β : ι →₀ ℕ) : WithBot (ι →₀ ℕ)) := by
    rw [pbwEquiv_pbwBasis_mul, m.withBotDegree_add_of_lt (hmon ▸ hcompat α β), hmon]
  have hne : b.pbwEquiv (b.pbwBasis α * b.pbwBasis β) ≠ 0 := fun h0 ↦
    WithBot.bot_ne_coe (by rwa [h0, m.withBotDegree_zero] at hwbd)
  rw [pbwDegree_def, ← WithBot.coe_inj, ← (m.withBotDegree_eq_coe_degree_iff _).mpr hne, hwbd]

/-- Under a PBW-compatible monomial order over a field, the product of two ordered PBW basis
monomials has PBW leading coefficient `1`. -/
theorem pbwLeadingCoeff_pbwBasis_mul_pbwBasis (hcompat : IsPBWCompatibleOrder m b)
    (α β : ι →₀ ℕ) : pbwLeadingCoeff m b (b.pbwBasis α * b.pbwBasis β) = 1 := by
  classical
  rw [pbwLeadingCoeff_def, pbwEquiv_pbwBasis_mul]
  by_cases hr : b.pbwEquiv (b.pbwBasis α * b.pbwBasis β - b.pbwBasis (α + β)) = 0
  · simp [hr]
  · have hlt : m.degree (b.pbwEquiv (b.pbwBasis α * b.pbwBasis β - b.pbwBasis (α + β))) ≺[m]
        m.degree (monomial (α + β) (1 : K)) := by
      rw [← m.withBotDegree_lt_withBotDegree_iff_of_ne_zero (g := monomial (α + β) (1 : K)) hr,
        m.withBotDegree_monomial, ite_eq_right one_ne_zero]; exact hcompat α β
    rw [m.leadingCoeff_add_of_lt hlt, m.leadingCoeff_monomial]

private theorem pbwWithBotDegree_mul_and_leadingCoeff (hcompat : IsPBWCompatibleOrder m b)
    {u v : UniversalEnvelopingAlgebra K L} (hu : u ≠ 0) (hv : v ≠ 0) :
    pbwWithBotDegree m b (u * v) = ((pbwDegree m b u + pbwDegree m b v : ι →₀ ℕ) :
        WithBot (ι →₀ ℕ)) ∧
      pbwLeadingCoeff m b (u * v) = pbwLeadingCoeff m b u * pbwLeadingCoeff m b v := by
  classical
  set f := b.pbwEquiv u; set g := b.pbwEquiv v
  have hf : f ≠ 0 := b.pbwEquiv.map_ne_zero_iff.mpr hu
  have hg : g ≠ 0 := b.pbwEquiv.map_ne_zero_iff.mpr hv
  set α₀ := m.degree f; set β₀ := m.degree g
  let term : (ι →₀ ℕ) × (ι →₀ ℕ) → UniversalEnvelopingAlgebra K L :=
    fun p ↦ (f.coeff p.1 * g.coeff p.2) • (b.pbwBasis p.1 * b.pbwBasis p.2)
  have huv_sum : u * v = ∑ p ∈ f.support ×ˢ g.support, term p := by
    conv_lhs => rw [eq_sum_pbwBasis b u, eq_sum_pbwBasis b v]
    rw [Finset.sum_mul, Finset.sum_product]
    refine Finset.sum_congr rfl fun α _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by
        dsimp only [term]; rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have hp₀ : (α₀, β₀) ∈ f.support ×ˢ g.support :=
    Finset.mem_product.mpr ⟨m.degree_mem_support hf, m.degree_mem_support hg⟩
  set rest := ∑ p ∈ (f.support ×ˢ g.support).erase (α₀, β₀), term p
  have hsplit : u * v = term (α₀, β₀) + rest := by rw [huv_sum, ← Finset.add_sum_erase _ _ hp₀]
  have hc₀ : f.coeff α₀ * g.coeff β₀ ≠ 0 :=
    mul_ne_zero (m.coeff_degree_ne_zero_iff.mpr hf) (m.coeff_degree_ne_zero_iff.mpr hg)
  have hterm₀_ne : term (α₀, β₀) ≠ 0 := fun h0 ↦ (smul_eq_zero.mp h0).elim hc₀ fun h ↦ by
    have hlc := pbwLeadingCoeff_pbwBasis_mul_pbwBasis m b hcompat α₀ β₀; simp [h] at hlc
  have hterm₀_wbd : pbwWithBotDegree m b (term (α₀, β₀)) =
      ((α₀ + β₀ : ι →₀ ℕ) : WithBot (ι →₀ ℕ)) := by
    rw [(pbwWithBotDegree_eq_coe_pbwDegree_iff m b).mpr hterm₀_ne]
    dsimp only [term]; rw [pbwDegree_smul m b hc₀, pbwDegree_pbwBasis_mul_pbwBasis m b hcompat]
  have hterm₀_lc : pbwLeadingCoeff m b (term (α₀, β₀)) = f.coeff α₀ * g.coeff β₀ := by
    dsimp only [term]
    rw [pbwLeadingCoeff_smul m b, pbwLeadingCoeff_pbwBasis_mul_pbwBasis m b hcompat, mul_one]
  have hrest_lt : pbwWithBotDegree m b rest ≺'[m] pbwWithBotDegree m b (term (α₀, β₀)) := by
    rw [hterm₀_wbd, pbwWithBotDegree_def, map_sum]
    refine lt_of_le_of_lt m.withBotDegree_sum_le ?_
    rw [Finset.sup_lt_iff (by rw [m.toWithBotSyn_apply_coe]; exact WithBot.bot_lt_coe _)]
    intro p hp
    rcases Finset.mem_erase.mp hp with ⟨hp_ne, hp_mem⟩
    rcases Finset.mem_product.mp hp_mem with ⟨hp1, hp2⟩
    by_cases htp : term p = 0
    · rw [htp, map_zero, m.withBotDegree_zero, m.toWithBotSyn_apply_bot, m.toWithBotSyn_apply_coe]
      exact WithBot.bot_lt_coe _
    · have hcp : f.coeff p.1 * g.coeff p.2 ≠ 0 := fun h0 ↦ htp (by simp [term, h0])
      have hp_deg : pbwDegree m b (term p) = p.1 + p.2 := by
        dsimp only [term]; rw [pbwDegree_smul m b hcp, pbwDegree_pbwBasis_mul_pbwBasis m b hcompat]
      have hwbd_p : m.withBotDegree (b.pbwEquiv (term p)) =
          ((p.1 + p.2 : ι →₀ ℕ) : WithBot (ι →₀ ℕ)) := by
        rw [← hp_deg, ← pbwWithBotDegree_def, (pbwWithBotDegree_eq_coe_pbwDegree_iff m b).mpr htp]
      rw [hwbd_p, m.toWithBotSyn_apply_coe, m.toWithBotSyn_apply_coe, WithBot.coe_lt_coe,
        map_add, map_add]
      rcases (m.le_degree hp1).lt_or_eq with h1 | h1 <;>
        rcases (m.le_degree hp2).lt_or_eq with h2 | h2
      · exact add_lt_add h1 h2
      · exact h2 ▸ add_lt_add_left h1 _
      · exact h1 ▸ add_lt_add_right h2 _
      · exact absurd (Prod.ext (m.toSyn.injective h1) (m.toSyn.injective h2)) hp_ne
  refine ⟨by rw [hsplit, pbwWithBotDegree_def, map_add, m.withBotDegree_add_of_lt hrest_lt,
      ← pbwWithBotDegree_def, hterm₀_wbd]; rfl, ?_⟩
  rw [hsplit, pbwLeadingCoeff_def, map_add]
  by_cases hrest0 : b.pbwEquiv rest = 0
  · rw [hrest0, add_zero, ← pbwLeadingCoeff_def, hterm₀_lc]; rfl
  · rw [m.leadingCoeff_add_of_lt ((m.withBotDegree_lt_withBotDegree_iff_of_ne_zero
        (f := b.pbwEquiv rest) (g := b.pbwEquiv (term (α₀, β₀))) hrest0).mp hrest_lt),
      ← pbwLeadingCoeff_def, hterm₀_lc]; rfl

/-- Under a PBW-compatible monomial order over a field, the PBW degree of a product of nonzero
elements is the sum of their PBW degrees. -/
theorem pbwDegree_mul (hcompat : IsPBWCompatibleOrder m b)
    {u v : UniversalEnvelopingAlgebra K L} (hu : u ≠ 0) (hv : v ≠ 0) :
    pbwDegree m b (u * v) = pbwDegree m b u + pbwDegree m b v := by
  have ⟨hwbd, _⟩ := pbwWithBotDegree_mul_and_leadingCoeff m b hcompat hu hv
  have huv : u * v ≠ 0 := fun h0 ↦ WithBot.bot_ne_coe (by rwa [h0, pbwWithBotDegree_zero] at hwbd)
  rw [← WithBot.coe_inj, ← (pbwWithBotDegree_eq_coe_pbwDegree_iff m b).mpr huv, hwbd]

/-- Under a PBW-compatible monomial order over a field, the PBW leading coefficient of a product
is the product of the PBW leading coefficients. -/
theorem pbwLeadingCoeff_mul (hcompat : IsPBWCompatibleOrder m b)
    (u v : UniversalEnvelopingAlgebra K L) :
    pbwLeadingCoeff m b (u * v) = pbwLeadingCoeff m b u * pbwLeadingCoeff m b v := by
  rcases eq_or_ne u 0 with rfl | hu; · simp
  rcases eq_or_ne v 0 with rfl | hv; · simp
  exact (pbwWithBotDegree_mul_and_leadingCoeff m b hcompat hu hv).2

/-- Under a PBW-compatible monomial order over a field,
`pbwLeadingCoeff m b (u ^ k) = (pbwLeadingCoeff m b u) ^ k`. -/
theorem pbwLeadingCoeff_pow (hcompat : IsPBWCompatibleOrder m b)
    (u : UniversalEnvelopingAlgebra K L) (k : ℕ) :
    pbwLeadingCoeff m b (u ^ k) = (pbwLeadingCoeff m b u) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, ← b.pbwBasis_zero, pbwLeadingCoeff_pbwBasis]
  | succ k ih => rw [pow_succ, pow_succ, pbwLeadingCoeff_mul m b hcompat, ih]

/-- Under a PBW-compatible monomial order over a field,
`pbwDegree m b (u ^ k) = k • pbwDegree m b u` for nonzero `u`. -/
theorem pbwDegree_pow (hcompat : IsPBWCompatibleOrder m b)
    {u : UniversalEnvelopingAlgebra K L} (hu : u ≠ 0) (k : ℕ) :
    pbwDegree m b (u ^ k) = k • pbwDegree m b u := by
  induction k with
  | zero => rw [pow_zero, zero_smul, ← b.pbwBasis_zero, pbwDegree_pbwBasis]
  | succ k ih =>
      have hk : u ^ k ≠ 0 := fun h0 ↦ pow_ne_zero k ((pbwLeadingCoeff_ne_zero_iff m b).mpr hu) <| by
        rw [← pbwLeadingCoeff_pow m b hcompat, h0, pbwLeadingCoeff_zero]
      rw [pow_succ, pbwDegree_mul m b hcompat hk hu, ih, succ_nsmul]

end PBWCompatibilityField

/-! ### Left PBW Gröbner bases, normal-form reduction, and the standard monomial basis -/

section LeftGrobnerBasis

variable {K : Type*} {L : Type*} {ι : Type*}
  [CommRing K] [LieRing L] [LieAlgebra K L] [LinearOrder ι]
  (m : MonomialOrder ι) (b : Module.Basis ι K L)

/-- A subset `G` of a left ideal `I` of `U(L)` is a *left PBW Gröbner basis* of `I` for `(m, b)`
if `G ⊆ I` and every nonzero `u ∈ I` has PBW degree ≥ that of some nonzero `g ∈ G`. -/
def IsPBWLeftGrobnerBasis
    (I : Submodule (UniversalEnvelopingAlgebra K L) (UniversalEnvelopingAlgebra K L))
    (G : Set (UniversalEnvelopingAlgebra K L)) : Prop :=
  G ⊆ I ∧ ∀ u ∈ I, u ≠ 0 → ∃ g ∈ G, g ≠ 0 ∧ pbwDegree m b g ≤ pbwDegree m b u

/-- Unfolding lemma for `IsPBWLeftGrobnerBasis`. -/
theorem isPBWLeftGrobnerBasis_def
    {I : Submodule (UniversalEnvelopingAlgebra K L) (UniversalEnvelopingAlgebra K L)}
    {G : Set (UniversalEnvelopingAlgebra K L)} :
    IsPBWLeftGrobnerBasis m b I G ↔
      G ⊆ I ∧ ∀ u ∈ I, u ≠ 0 → ∃ g ∈ G, g ≠ 0 ∧ pbwDegree m b g ≤ pbwDegree m b u := Iff.rfl

/-- A left PBW Gröbner basis `G` of `I` is *minimal* if `0 ∉ G` and no distinct elements of `G`
have comparable PBW leading monomials under componentwise divisibility. -/
def IsMinimalPBWLeftGrobnerBasis
    (I : Submodule (UniversalEnvelopingAlgebra K L) (UniversalEnvelopingAlgebra K L))
    (G : Set (UniversalEnvelopingAlgebra K L)) : Prop :=
  IsPBWLeftGrobnerBasis m b I G ∧ (∀ g ∈ G, g ≠ 0) ∧
    (∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → ¬ (pbwDegree m b g₁ ≤ pbwDegree m b g₂))

/-- Unfolding lemma for `IsMinimalPBWLeftGrobnerBasis`. -/
theorem isMinimalPBWLeftGrobnerBasis_def
    {I : Submodule (UniversalEnvelopingAlgebra K L) (UniversalEnvelopingAlgebra K L)}
    {G : Set (UniversalEnvelopingAlgebra K L)} :
    IsMinimalPBWLeftGrobnerBasis m b I G ↔
      IsPBWLeftGrobnerBasis m b I G ∧ (∀ g ∈ G, g ≠ 0) ∧
        (∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → ¬ (pbwDegree m b g₁ ≤ pbwDegree m b g₂)) := Iff.rfl

/-- Distinct elements of a minimal left PBW Gröbner basis have distinct PBW degrees. -/
theorem IsMinimalPBWLeftGrobnerBasis.injOn_pbwDegree
    {I : Submodule (UniversalEnvelopingAlgebra K L) (UniversalEnvelopingAlgebra K L)}
    {G : Set (UniversalEnvelopingAlgebra K L)} (hmin : IsMinimalPBWLeftGrobnerBasis m b I G) :
    Set.InjOn (pbwDegree m b) G := fun g₁ hg₁ g₂ hg₂ hdeg ↦ by
  by_contra hne; exact hmin.2.2 g₁ hg₁ g₂ hg₂ hne (le_of_eq hdeg)

/-- The set of *standard monomial exponents* with respect to `G`: exponent vectors not divisible
by `pbwDegree m b g` for any nonzero `g ∈ G`. -/
def pbwStandardMonomials (G : Set (UniversalEnvelopingAlgebra K L)) : Set (ι →₀ ℕ) :=
  { α | ∀ g ∈ G, g ≠ 0 → ¬ (pbwDegree m b g ≤ α) }

@[simp] theorem mem_pbwStandardMonomials_iff {G : Set (UniversalEnvelopingAlgebra K L)}
    {α : ι →₀ ℕ} :
    α ∈ pbwStandardMonomials m b G ↔ ∀ g ∈ G, g ≠ 0 → ¬ (pbwDegree m b g ≤ α) := Iff.rfl

end LeftGrobnerBasis

section LeftGrobnerBasisField

variable {K : Type*} {L : Type*} {ι : Type*}
  [Field K] [LieRing L] [LieAlgebra K L] [LinearOrder ι]
  (m : MonomialOrder ι) (b : Module.Basis ι K L)

/-- **Normal-form reduction modulo a set of generators**: for any subset `G ⊆ U(L)` and any
`u ∈ U(L)` under a PBW-compatible monomial order over a field, there exists `v ∈ U(L)` supported
on `pbwStandardMonomials m b G` with `u - v ∈ Submodule.span (UniversalEnvelopingAlgebra K L) G`;
moreover, if `u ≠ 0` and `pbwDegree m b u ∈ pbwStandardMonomials m b G`, then `v ≠ 0` and `v` has
the same PBW leading term as `u`. -/
theorem exists_pbwStandard_sub_mem_span (hcompat : IsPBWCompatibleOrder m b)
    (G : Set (UniversalEnvelopingAlgebra K L)) (u : UniversalEnvelopingAlgebra K L) :
    ∃ v : UniversalEnvelopingAlgebra K L,
      u - v ∈ Submodule.span (UniversalEnvelopingAlgebra K L) G ∧
      (∀ α ∈ (b.pbwEquiv v).support, α ∈ pbwStandardMonomials m b G) ∧
      (u ≠ 0 → pbwDegree m b u ∈ pbwStandardMonomials m b G →
        v ≠ 0 ∧ pbwLeadingTerm m b v = pbwLeadingTerm m b u) := by
  let J : Submodule (UniversalEnvelopingAlgebra K L) (UniversalEnvelopingAlgebra K L) :=
    Submodule.span (UniversalEnvelopingAlgebra K L) G
  suffices hred : ∀ (d : WithBot m.syn) (u : UniversalEnvelopingAlgebra K L),
      m.toWithBotSyn (pbwWithBotDegree m b u) = d →
      ∃ v : UniversalEnvelopingAlgebra K L,
        u - v ∈ J ∧
        (∀ α ∈ (b.pbwEquiv v).support, α ∈ pbwStandardMonomials m b G) ∧
        m.toWithBotSyn (pbwWithBotDegree m b v) ≤ m.toWithBotSyn (pbwWithBotDegree m b u) ∧
        (u ≠ 0 → pbwDegree m b u ∈ pbwStandardMonomials m b G →
          v ≠ 0 ∧ pbwLeadingTerm m b v = pbwLeadingTerm m b u) by
    obtain ⟨v, h1, h2, _, h4⟩ := hred _ u rfl
    exact ⟨v, h1, h2, h4⟩
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
      intro u hd
      rcases eq_or_ne u 0 with rfl | hu
      · exact ⟨0, by simp, by simp, le_rfl, fun h ↦ absurd rfl h⟩
      · set β := pbwDegree m b u
        by_cases hstd : β ∈ pbwStandardMonomials m b G
        · have hlt_u' : pbwWithBotDegree m b (u - pbwLeadingTerm m b u) ≺'[m]
              pbwWithBotDegree m b u :=
            pbwWithBotDegree_sub_pbwLeadingTerm_lt m b hu
          obtain ⟨v', hv'_mem, hv'_supp, hv'_wbd, _⟩ :=
            ih _ (hd ▸ hlt_u') (u - pbwLeadingTerm m b u) rfl
          let t := pbwLeadingTerm m b u
          have ht_wbd : pbwWithBotDegree m b t = pbwWithBotDegree m b u := by
            dsimp only [t]
            rw [pbwWithBotDegree_def, pbwLeadingTerm_def, b.pbwEquiv.apply_symm_apply,
              m.withBotDegree_leadingTerm, pbwWithBotDegree_def]
          refine ⟨t + v', ?_, ?_, ?_, ?_⟩
          · rw [show u - (t + v') = (u - t) - v' by abel]; exact hv'_mem
          · intro α hα; classical
            rw [map_add] at hα
            rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with hαt | hαv'
            · dsimp only [t] at hαt
              rw [pbwLeadingTerm_def, b.pbwEquiv.apply_symm_apply,
                MonomialOrder.leadingTerm] at hαt
              rwa [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hαt)]
            · exact hv'_supp α hαv'
          · rw [pbwWithBotDegree_def, map_add]
            refine le_trans (m.withBotDegree_add_le _ _) (sup_le ?_ ?_)
            · rw [← pbwWithBotDegree_def, ht_wbd]
            · exact le_of_lt (lt_of_le_of_lt hv'_wbd hlt_u')
          · intro _ _
            have ht_ne : t ≠ 0 := fun h0 ↦ hu ((pbwLeadingTerm_eq_zero_iff m b).mp h0)
            have ht_lt : pbwLeadingTerm m b t = t := by
              have hc : pbwLeadingCoeff m b u ≠ 0 := (pbwLeadingCoeff_ne_zero_iff m b).mpr hu
              dsimp only [t]
              rw [pbwLeadingTerm_eq_smul_pbwBasis m b u, pbwLeadingTerm_eq_smul_pbwBasis,
                pbwDegree_smul m b hc, pbwDegree_pbwBasis, pbwLeadingCoeff_smul m b,
                pbwLeadingCoeff_pbwBasis, mul_one]
            by_cases hv'0 : v' = 0
            · subst hv'0; rw [add_zero]; exact ⟨ht_ne, ht_lt⟩
            · have hv'_lt_t : pbwDegree m b v' ≺[m] pbwDegree m b t := by
                have hlt_wbd : pbwWithBotDegree m b v' ≺'[m] pbwWithBotDegree m b t :=
                  ht_wbd.symm ▸ lt_of_le_of_lt hv'_wbd hlt_u'
                rcases (pbwWithBotDegree_lt_pbwWithBotDegree_iff m b).mp hlt_wbd with h | ⟨h0, _⟩
                · exact h
                · exact absurd h0 hv'0
              have hlt_eq : pbwLeadingTerm m b (t + v') = t := by
                rw [pbwLeadingTerm_eq_smul_pbwBasis, pbwDegree_add_of_lt m b hv'_lt_t,
                  pbwLeadingCoeff_add_of_lt m b hv'_lt_t, ← pbwLeadingTerm_eq_smul_pbwBasis, ht_lt]
              exact ⟨fun h0 ↦ ht_ne (by rw [h0, pbwLeadingTerm_zero] at hlt_eq; exact hlt_eq.symm),
                hlt_eq⟩
        · simp only [mem_pbwStandardMonomials_iff, not_forall, not_not] at hstd
          obtain ⟨g, hgG, hg0, hle⟩ := hstd
          set w := (pbwLeadingCoeff m b u / pbwLeadingCoeff m b g) •
            (b.pbwBasis (β - pbwDegree m b g) * g)
          have hw_mem_J : w ∈ J := by
            change (_ : K) • (_ * g) ∈ J; rw [Algebra.smul_def]
            exact J.smul_mem _ (J.smul_mem _ (Submodule.subset_span hgG))
          have hlt_eq : pbwLeadingTerm m b w = pbwLeadingTerm m b u := by
            have hc_ne : pbwLeadingCoeff m b u / pbwLeadingCoeff m b g ≠ 0 := div_ne_zero
              ((pbwLeadingCoeff_ne_zero_iff m b).mpr hu) ((pbwLeadingCoeff_ne_zero_iff m b).mpr hg0)
            rw [pbwLeadingTerm_eq_smul_pbwBasis, pbwLeadingTerm_eq_smul_pbwBasis,
              pbwDegree_smul m b hc_ne, pbwDegree_mul m b hcompat (b.pbwBasis.ne_zero _) hg0,
              pbwDegree_pbwBasis, tsub_add_cancel_of_le hle, pbwLeadingCoeff_smul m b,
              pbwLeadingCoeff_mul m b hcompat, pbwLeadingCoeff_pbwBasis, one_mul,
              div_mul_cancel₀ _ ((pbwLeadingCoeff_ne_zero_iff m b).mpr hg0)]
          have hlt_uw : pbwWithBotDegree m b (u - w) ≺'[m] pbwWithBotDegree m b u :=
            pbwWithBotDegree_sub_lt_of_pbwLeadingTerm_eq m b hu hlt_eq.symm
          obtain ⟨v, hv_mem, hv_supp, hv_wbd, _⟩ := ih _ (hd ▸ hlt_uw) (u - w) rfl
          refine ⟨v, ?_, hv_supp, le_of_lt (lt_of_le_of_lt hv_wbd hlt_uw),
            fun _ h ↦ absurd h ?_⟩
          · rw [show u - v = ((u - w) - v) + w by abel]
            exact J.add_mem hv_mem hw_mem_J
          · rw [mem_pbwStandardMonomials_iff]; push Not; exact ⟨g, hgG, hg0, hle⟩

/-- **Gröbner basis criterion from standard monomial linear independence**: if `G ⊆ I` and the
quotient images of `pbwStandardMonomials m b G` are `K`-linearly independent in `U(L) ⧸ I` under a
PBW-compatible monomial order over a field, then `G` is a left PBW Gröbner basis of `I`. -/
theorem isPBWLeftGrobnerBasis_of_linearIndependent_standard (hcompat : IsPBWCompatibleOrder m b)
    {I : Submodule (UniversalEnvelopingAlgebra K L) (UniversalEnvelopingAlgebra K L)}
    {G : Set (UniversalEnvelopingAlgebra K L)} (hGI : G ⊆ I)
    (hLI : LinearIndependent K (fun α : pbwStandardMonomials m b G ↦
      (Submodule.Quotient.mk (b.pbwBasis α.1) : UniversalEnvelopingAlgebra K L ⧸ I))) :
    IsPBWLeftGrobnerBasis m b I G := by
  refine ⟨hGI, fun u huI hu0 ↦ ?_⟩
  by_contra hnostd
  have hstd : pbwDegree m b u ∈ pbwStandardMonomials m b G :=
    fun g hgG hg0 hle ↦ hnostd ⟨g, hgG, hg0, hle⟩
  obtain ⟨v, huv_span, hv_supp, hv_lt⟩ := exists_pbwStandard_sub_mem_span m b hcompat G u
  obtain ⟨hv0, _⟩ := hv_lt hu0 hstd
  have hvI : v ∈ I := by
    rw [show v = u - (u - v) by abel]
    exact I.sub_mem huI (Submodule.span_le.mpr hGI huv_span)
  classical
  set s := (b.pbwEquiv v).support
  obtain ⟨α₀, hα₀⟩ := MvPolynomial.support_nonempty.mpr (b.pbwEquiv.map_ne_zero_iff.mpr hv0)
  let emb : { α // α ∈ s } ↪ pbwStandardMonomials m b G :=
    ⟨fun x ↦ ⟨x.1, hv_supp x.1 x.2⟩, fun _ _ h ↦ by injection h with h'; exact Subtype.ext h'⟩
  let t : Finset (pbwStandardMonomials m b G) := s.attach.map emb
  have hemb_val : ∀ x : { α // α ∈ s }, (emb x).1 = x.1 := fun _ ↦ rfl
  have hv_sum : v = ∑ γ ∈ t, (b.pbwEquiv v).coeff γ.1 • b.pbwBasis γ.1 := by
    rw [Finset.sum_map]
    simp only [hemb_val]
    rw [Finset.sum_attach s (fun α ↦ (b.pbwEquiv v).coeff α • b.pbwBasis α)]
    exact eq_sum_pbwBasis b v
  have hq0 : ∑ γ ∈ t, (b.pbwEquiv v).coeff γ.1 •
      (Submodule.Quotient.mk (b.pbwBasis γ.1) : UniversalEnvelopingAlgebra K L ⧸ I) = 0 := by
    have hmk : (Submodule.Quotient.mk v : UniversalEnvelopingAlgebra K L ⧸ I) = 0 :=
      (Submodule.Quotient.mk_eq_zero I).mpr hvI
    conv_rhs => rw [← hmk, hv_sum]
    change _ = I.mkQ _
    rw [map_sum]
    exact Finset.sum_congr rfl fun γ _ ↦ (Submodule.Quotient.mk_smul I _ _).symm
  have hcoeff0 := linearIndependent_iff'.mp hLI t (fun γ ↦ (b.pbwEquiv v).coeff γ.1) hq0
    (emb ⟨α₀, hα₀⟩) (Finset.mem_map_of_mem emb (Finset.mem_attach s ⟨α₀, hα₀⟩))
  exact (MvPolynomial.mem_support_iff.mp hα₀) hcoeff0

/-- **Standard Monomial Linear Independence**: if `G` is a left PBW Gröbner basis of `I` over a
field, then the quotient images of the standard PBW monomials are `K`-linearly independent in
`UniversalEnvelopingAlgebra K L ⧸ I`. -/
theorem linearIndependent_quotient_pbwStandardMonomials
    {I : Submodule (UniversalEnvelopingAlgebra K L) (UniversalEnvelopingAlgebra K L)}
    {G : Set (UniversalEnvelopingAlgebra K L)} (hG : IsPBWLeftGrobnerBasis m b I G) :
    LinearIndependent K (fun α : pbwStandardMonomials m b G ↦
      (Submodule.Quotient.mk (b.pbwBasis α.1) : UniversalEnvelopingAlgebra K L ⧸ I)) := by
  rw [linearIndependent_iff']; intro s c hc α₀ hα₀; by_contra hcα₀
  let u : UniversalEnvelopingAlgebra K L := ∑ α ∈ s, c α • b.pbwBasis α.1
  have hu_mem : u ∈ I := by
    rw [← Submodule.Quotient.mk_eq_zero]; refine Eq.trans ?_ hc
    change I.mkQ (∑ α ∈ s, c α • b.pbwBasis α.1) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun α _ ↦ Submodule.Quotient.mk_smul I (c α) (b.pbwBasis α.1)
  have hpoly : b.pbwEquiv u = ∑ α ∈ s, monomial α.1 (c α) := by
    simp only [u, map_sum, map_smul, b.pbwEquiv_apply, b.pbwEval_pbwBasis, smul_eq_C_mul,
      C_mul_monomial, mul_one]
  have hu_ne : u ≠ 0 := fun hu0 ↦ hcα₀ <| by
    have hcoeff : (b.pbwEquiv u).coeff α₀.1 = 0 := by simp [hu0]
    rw [hpoly, coeff_sum, Finset.sum_eq_single α₀ (fun α _ hne ↦ by
      simp [coeff_monomial, Subtype.coe_inj.ne.mpr hne]) (fun h ↦ absurd hα₀ h)] at hcoeff
    simpa using hcoeff
  have hdeg_mem : pbwDegree m b u ∈ (b.pbwEquiv u).support :=
    m.degree_mem_support (b.pbwEquiv.map_ne_zero_iff.mpr hu_ne)
  rw [hpoly, mem_support_iff, coeff_sum] at hdeg_mem
  obtain ⟨α, _, hα_coeff⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdeg_mem
  have hα_eq : α.1 = pbwDegree m b u := by
    by_contra hne; simp [coeff_monomial, hne] at hα_coeff
  obtain ⟨g, hgG, hg0, hgle⟩ := hG.2 u hu_mem hu_ne
  exact α.2 g hgG hg0 (hα_eq ▸ hgle)

/-- **Standard Monomial Spanning**: if `G` is a left PBW Gröbner basis of `I` for a PBW-compatible
order over a field, then the quotient images of the standard PBW monomials span `U(L) ⧸ I`. -/
theorem span_quotient_pbwStandardMonomials (hcompat : IsPBWCompatibleOrder m b)
    {I : Submodule (UniversalEnvelopingAlgebra K L) (UniversalEnvelopingAlgebra K L)}
    {G : Set (UniversalEnvelopingAlgebra K L)} (hG : IsPBWLeftGrobnerBasis m b I G) :
    Submodule.span K (Set.range (fun α : pbwStandardMonomials m b G ↦
      (Submodule.Quotient.mk (b.pbwBasis α.1) : UniversalEnvelopingAlgebra K L ⧸ I))) = ⊤ := by
  rw [eq_top_iff]; rintro q -
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨v, huv_span, hv_supp, _⟩ := exists_pbwStandard_sub_mem_span m b hcompat G u
  have hmk : (Submodule.Quotient.mk u : UniversalEnvelopingAlgebra K L ⧸ I) =
      Submodule.Quotient.mk v :=
    (Submodule.Quotient.eq I).mpr (Submodule.span_le.mpr hG.1 huv_span)
  rw [hmk, eq_sum_pbwBasis b v]
  change I.mkQ _ ∈ _
  rw [map_sum]
  exact Submodule.sum_mem _ fun α hα ↦ by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨α, hv_supp α hα⟩, rfl⟩)

/-- The standard monomial basis of `UniversalEnvelopingAlgebra K L ⧸ I` associated with a left
PBW Gröbner basis `G` under a PBW-compatible monomial order over a field. -/
noncomputable def pbwStandardMonomialBasis (hcompat : IsPBWCompatibleOrder m b)
    {I : Submodule (UniversalEnvelopingAlgebra K L) (UniversalEnvelopingAlgebra K L)}
    {G : Set (UniversalEnvelopingAlgebra K L)} (hG : IsPBWLeftGrobnerBasis m b I G) :
    Module.Basis (pbwStandardMonomials m b G) K (UniversalEnvelopingAlgebra K L ⧸ I) :=
  Module.Basis.mk (linearIndependent_quotient_pbwStandardMonomials m b hG)
    (span_quotient_pbwStandardMonomials m b hcompat hG).ge

@[simp] theorem pbwStandardMonomialBasis_apply (hcompat : IsPBWCompatibleOrder m b)
    {I : Submodule (UniversalEnvelopingAlgebra K L) (UniversalEnvelopingAlgebra K L)}
    {G : Set (UniversalEnvelopingAlgebra K L)} (hG : IsPBWLeftGrobnerBasis m b I G)
    (α : pbwStandardMonomials m b G) :
    pbwStandardMonomialBasis m b hcompat hG α = Submodule.Quotient.mk (b.pbwBasis α.1) :=
  Module.Basis.mk_apply _ _ α

end LeftGrobnerBasisField

/-! ### Permutation reordering of PBW power products -/

section PermutationReordering

variable {R : Type*} {L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

private theorem pbwMonomial_flatMap_replicate {k : ℕ} (f : Fin k → L) (s : Fin k → ℕ)
    (l : List (Fin k)) :
    pbwMonomial R L f (l.flatMap fun i ↦ List.replicate (s i) i) =
      (l.map fun i ↦ _root_.UniversalEnvelopingAlgebra.ι R (f i) ^ s i).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
      rw [List.flatMap_cons, pbwMonomial_append, ih, List.map_cons, List.prod_cons]
      congr 1; simp [pbwMonomial_def, List.map_replicate, List.prod_replicate]

private theorem length_flatMap_replicate {k : ℕ} (s : Fin k → ℕ) (l : List (Fin k)) :
    (l.flatMap fun i ↦ List.replicate (s i) i).length = (l.map s).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [List.flatMap_cons, ih]

private theorem sum_finRange_map {k : ℕ} (s : Fin k → ℕ) :
    ((List.finRange k).map s).sum = ∑ i : Fin k, s i := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
      exact congrArg (s 0 + ·) (ih fun i ↦ s i.succ)

/-- **PBW permutation reordering**: permuting factors in `∏ i, ι (f i) ^ s i` changes the product
only by an element of `pbwFiltrationPrevious R L (∑ i, s i)`. -/
theorem pbwMonomial_perm_sub_mem_pbwFiltrationPrevious
    {k : ℕ} (f : Fin k → L) (s : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) :
    ((List.finRange k).map fun i ↦ _root_.UniversalEnvelopingAlgebra.ι R (f i) ^ s i).prod -
      ((List.finRange k).map fun i ↦
        _root_.UniversalEnvelopingAlgebra.ι R (f (σ i)) ^ s (σ i)).prod ∈
      pbwFiltrationPrevious R L (∑ i : Fin k, s i) := by
  have hw₂ : pbwMonomial R L f (((List.finRange k).map σ).flatMap fun i ↦ List.replicate (s i) i) =
      ((List.finRange k).map fun i ↦
        _root_.UniversalEnvelopingAlgebra.ι R (f (σ i)) ^ s (σ i)).prod := by
    rw [pbwMonomial_flatMap_replicate, List.map_map]; rfl
  have hperm : (List.finRange k).Perm ((List.finRange k).map σ) := by
    have hnd := (List.nodup_finRange k).map σ.injective
    rw [List.perm_ext_iff_of_nodup (List.nodup_finRange k) hnd]
    exact fun i ↦ by
      simp only [List.mem_finRange, List.mem_map, true_and, true_iff]
      exact ⟨σ.symm i, σ.apply_symm_apply i⟩
  rw [← pbwMonomial_flatMap_replicate (R := R) f s (List.finRange k), ← hw₂,
    ← (length_flatMap_replicate s (List.finRange k)).trans (sum_finRange_map s)]
  exact pbwMonomial_sub_pbwMonomial_mem_pbwFiltrationPrevious_of_perm R L f
    (hperm.flatMap fun _ _ ↦ List.Perm.refl _)

/-- Additive form of `pbwMonomial_perm_sub_mem_pbwFiltrationPrevious`. -/
theorem pbwMonomial_perm_eq_add_mem_pbwFiltrationPrevious
    {k : ℕ} (f : Fin k → L) (s : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) :
    ∃ rem ∈ pbwFiltrationPrevious R L (∑ i : Fin k, s i),
      ((List.finRange k).map fun i ↦ _root_.UniversalEnvelopingAlgebra.ι R (f i) ^ s i).prod =
        ((List.finRange k).map fun i ↦
          _root_.UniversalEnvelopingAlgebra.ι R (f (σ i)) ^ s (σ i)).prod + rem :=
  ⟨_, pbwMonomial_perm_sub_mem_pbwFiltrationPrevious f s σ, (add_sub_cancel _ _).symm⟩

end PermutationReordering

end Papers.arxiv_2401_01634
