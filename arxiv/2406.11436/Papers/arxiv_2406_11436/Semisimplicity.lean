module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Robert Christian Subroto, "Wedderburn decomposition of commutative semisimple group algebras using
the Combinatorial Nullstellensatz", arXiv:2406.11436 (v1), https://arxiv.org/abs/2406.11436.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2406_11436/README.md. -/

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
public import Papers.arxiv_2406_11436.CirculantRing

import PaperLib.Algebra.MonoidAlgebra.ConnellArtinian
import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Standard Representatives, Invariant-Factor Reduction, and Maschke's Criterion

This module formalizes the standard partial-degree-bounded polynomial representatives and monomial
$k$-basis of a circulant ring $\mathcal{C}_{\vec{m}/k}$, the invariant-factor reduction of
arbitrary finite abelian group algebras $k[G]$ (in both additive and multiplicative forms) to
circulant rings, and Maschke's semisimplicity criterion for circulant rings over fields.

## Main declarations

- `Papers.arxiv_2406_11436.standardRepresentatives`,
  `Papers.arxiv_2406_11436.CirculantRing.bijOn_mk_standardRepresentatives`,
  `Papers.arxiv_2406_11436.CirculantRing.monomialBasis`,
  `Papers.arxiv_2406_11436.CirculantRing.finrank_eq_prod`: standard partial-degree-bounded
  representatives, monomial $k$-basis, freeness, finiteness, and $k$-dimension $\prod_{i=1}^n m_i$.
- `Papers.arxiv_2406_11436.existsUnique_invariantFactorTuple`,
  `Papers.arxiv_2406_11436.CirculantRing.exists_algEquiv_of_finite_addCommGroup`,
  `Papers.arxiv_2406_11436.CirculantRing.exists_algEquiv_of_finite_commGroup`: invariant-factor
  classification of finite abelian groups and reduction of $k[G]$ to a circulant ring.
- `Papers.arxiv_2406_11436.CirculantRing.isSemisimpleRing_iff_forall_natCast_ne_zero`,
  `Papers.arxiv_2406_11436.CirculantRing.isSemisimpleRing_iff_forall_coprime_expChar`,
  `Papers.arxiv_2406_11436.CirculantRing.isSemisimpleRing_iff_forall_coprime_charP`: Maschke's
  semisimplicity criterion for circulant rings over fields.

## Source correspondence

- `CiA_paper4_v1.tex` (`arXiv:2406.11436v1`, lines 339–440):
  - Section 2.1 (Proposition 2.2, lines 339–350):
    `standardRepresentatives`, `standardRepresentatives_def`,
    `mem_standardRepresentatives_iff`, `CirculantRing.bijOn_mk_standardRepresentatives`,
    `CirculantRing.monomialBasis`, `CirculantRing.monomialBasis_def`,
    `CirculantRing.monomialBasis_apply`, `CirculantRing.free_of_pos`,
    `CirculantRing.instModuleFree`, `CirculantRing.finite_of_pos`,
    `CirculantRing.instModuleFinite`, `CirculantRing.finrank_eq_prod`.
  - Section 2.2 (Theorem 2.4, lines 409–416):
    `existsUnique_invariantFactorTuple`, `not_existsUnique_dvd_chain_without_one_lt`,
    `CirculantRing.exists_algEquiv_of_finite_addCommGroup`,
    `CirculantRing.exists_algEquiv_of_finite_commGroup`.
  - Section 3 (Lemma 3.1, lines 430–440):
    `CirculantRing.isSemisimpleRing_iff_forall_natCast_ne_zero`,
    `CirculantRing.isSemisimpleRing_iff_forall_coprime_expChar`,
    `CirculantRing.isSemisimpleRing_iff_forall_coprime_charP`,
    `CirculantRing.isSemisimpleRing_rat_two`,
    `CirculantRing.isSemisimpleRing_zmod_two_five_five`,
    `CirculantRing.not_isSemisimpleRing_zmod_two_two`.

## Formalization Notes

- Formalization note on Theorem 2.4 (`\label{Thm-FundThmGroup}`, `CiA_paper4_v1.tex` lines
  409–416, `arXiv:2406.11436v1`): the invariant-factor uniqueness statement omits the standard
  condition $m_i > 1$ (without which prepending $1$ produces distinct divisibility chains such as
  $[2]$ and $[1, 2]$ for $\mathbb{Z}/2\mathbb{Z}$; see
  `not_existsUnique_dvd_chain_without_one_lt`). In `existsUnique_invariantFactorTuple`, the
  standard condition `∀ x ∈ m, 1 < x` is included, with the empty list representing trivial groups.
- Formalization note on Lemma 3.1 (`\label{LEMMA:semisimple_condition}`, `CiA_paper4_v1.tex` lines
  430–440, `arXiv:2406.11436v1`): in characteristic $p = 0$, literal integer coprimality
  $\gcd(m_i, 0) = 1$ holds only for $m_i = 1$, whereas $\mathcal{C}_{\vec{m}/k}$ is semisimple for
  all positive $m_i$ in characteristic $0$ (see `CirculantRing.isSemisimpleRing_rat_two`). All
  three standard formulations are provided: invertibility `(m i : k) ≠ 0`
  (`CirculantRing.isSemisimpleRing_iff_forall_natCast_ne_zero`), coprimality to the exponential
  characteristic `ExpChar k p` (`CirculantRing.isSemisimpleRing_iff_forall_coprime_expChar`), and
  coprimality to a nonzero characteristic `CharP k p` with `[NeZero p]`
  (`CirculantRing.isSemisimpleRing_iff_forall_coprime_charP`).
-/

public section

namespace Papers.arxiv_2406_11436

/-! ### Standard representatives, monomial basis, and dimension -/

/-- The standard set of representatives $\{f \in k[X_0, \dots, X_{n-1}] \mid \forall i,\,
\deg_i(f) < m_i\}$ for the circulant ring with parameters `m`. -/
def standardRepresentatives (k : Type*) [CommSemiring k] {n : ℕ} (m : Fin n → ℕ) :
    Set (MvPolynomial (Fin n) k) :=
  {f | ∀ i : Fin n, f.degreeOf i < m i}

/-- Definitional unfolding of `Papers.arxiv_2406_11436.standardRepresentatives`. -/
theorem standardRepresentatives_def (k : Type*) [CommSemiring k] {n : ℕ} (m : Fin n → ℕ) :
    standardRepresentatives k m = {f | ∀ i : Fin n, f.degreeOf i < m i} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2406_11436.standardRepresentatives`. -/
@[simp, grind =]
theorem mem_standardRepresentatives_iff {k : Type*} [CommSemiring k] {n : ℕ}
    {m : Fin n → ℕ} {f : MvPolynomial (Fin n) k} :
    f ∈ standardRepresentatives k m ↔ ∀ i : Fin n, f.degreeOf i < m i := by
  rfl

namespace CirculantRing

private noncomputable def expOfTuple {n : ℕ} {m : Fin n → ℕ}
    (g : ∀ i : Fin n, ZMod (m i)) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ (g i).val

private lemma expOfTuple_injective {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i : Fin n, 0 < m i) :
    Function.Injective (expOfTuple (m := m)) := by
  have : ∀ i : Fin n, NeZero (m i) := fun i ↦ ⟨(hm i).ne'⟩
  intro g₁ g₂ h
  ext i
  exact ZMod.val_injective (m i) (congrArg (fun d : Fin n →₀ ℕ ↦ d i) h)

private noncomputable def stdRepMap (k : Type*) [CommRing k] {n : ℕ} (m : Fin n → ℕ)
    (f : AddMonoidAlgebra k (∀ i : Fin n, ZMod (m i))) : MvPolynomial (Fin n) k :=
  ∑ g ∈ f.coeff.support, MvPolynomial.C (f.coeff g) * ∏ i : Fin n, MvPolynomial.X i ^ (g i).val

private lemma stdRepMap_eq_sum_monomial (k : Type*) [CommRing k] {n : ℕ} (m : Fin n → ℕ)
    (f : AddMonoidAlgebra k (∀ i : Fin n, ZMod (m i))) :
    stdRepMap k m f = ∑ g ∈ f.coeff.support, MvPolynomial.monomial (expOfTuple g) (f.coeff g) := by
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [MvPolynomial.prod_X_pow, MvPolynomial.C_mul_monomial, mul_one]
  exact congrArg (fun d ↦ MvPolynomial.monomial d (f.coeff g)) (by ext i; simp [expOfTuple])

private lemma coeff_stdRepMap_expOfTuple (k : Type*) [CommRing k] {n : ℕ} (m : Fin n → ℕ)
    (hm : ∀ i : Fin n, 0 < m i) (f : AddMonoidAlgebra k (∀ i : Fin n, ZMod (m i)))
    (g : ∀ i : Fin n, ZMod (m i)) :
    (stdRepMap k m f).coeff (expOfTuple g) = f.coeff g := by
  classical
  rw [stdRepMap_eq_sum_monomial, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, (expOfTuple_injective hm).eq_iff]
  by_cases hg : g ∈ f.coeff.support
  · rw [Finset.sum_eq_single g]
    · simp
    · intro g' _ hg'
      simp [hg']
    · exact fun hnot ↦ False.elim (hnot hg)
  · rw [Finsupp.notMem_support_iff.mp hg]
    refine Finset.sum_eq_zero fun g' hg' ↦ ?_
    have hne : g' ≠ g := fun h ↦ hg (h ▸ hg')
    simp [hne]

private lemma stdRepMap_mem_standardRepresentatives (k : Type*) [CommRing k] {n : ℕ}
    (m : Fin n → ℕ) (hm : ∀ i : Fin n, 0 < m i)
    (f : AddMonoidAlgebra k (∀ i : Fin n, ZMod (m i))) :
    stdRepMap k m f ∈ standardRepresentatives k m := by
  have : ∀ i : Fin n, NeZero (m i) := fun i ↦ ⟨(hm i).ne'⟩
  rw [mem_standardRepresentatives_iff]
  intro i
  rw [MvPolynomial.degreeOf_lt_iff (hm i)]
  intro d hd
  rw [MvPolynomial.mem_support_iff, stdRepMap_eq_sum_monomial, MvPolynomial.coeff_sum] at hd
  obtain ⟨g, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  classical
  rw [MvPolynomial.coeff_monomial] at hne
  by_cases heq : expOfTuple g = d
  · subst heq
    exact ZMod.val_lt (g i)
  · simp [heq] at hne

private lemma exists_stdRepMap_eq_of_mem_standardRepresentatives (k : Type*) [CommRing k]
    {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i : Fin n, 0 < m i) {p : MvPolynomial (Fin n) k}
    (hp : p ∈ standardRepresentatives k m) :
    ∃ f : AddMonoidAlgebra k (∀ i : Fin n, ZMod (m i)), stdRepMap k m f = p := by
  let f : AddMonoidAlgebra k (∀ i : Fin n, ZMod (m i)) :=
    AddMonoidAlgebra.ofCoeff (p.coeff.comapDomain expOfTuple (expOfTuple_injective hm).injOn)
  have hf_coeff : ∀ g : ∀ i : Fin n, ZMod (m i), f.coeff g = p.coeff (expOfTuple g) := fun g ↦ by
    simp [f]
  refine ⟨f, MvPolynomial.ext _ _ fun d ↦ ?_⟩
  by_cases hlt : ∀ i : Fin n, d i < m i
  · let g : ∀ i : Fin n, ZMod (m i) := fun i ↦ (d i : ZMod (m i))
    have hexp : expOfTuple g = d := by
      ext i
      exact ZMod.val_natCast_of_lt (hlt i)
    rw [← hexp, coeff_stdRepMap_expOfTuple k m hm f g, hf_coeff]
  · push Not at hlt
    obtain ⟨i₀, hi₀⟩ := hlt
    have hp_zero : p.coeff d = 0 := by
      by_contra hne
      have hd_lt := (MvPolynomial.degreeOf_lt_iff (hm i₀)).mp
        (mem_standardRepresentatives_iff.mp hp i₀) d
        (MvPolynomial.mem_support_iff.mpr hne)
      omega
    rw [hp_zero, stdRepMap_eq_sum_monomial, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    classical
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
    intro heq
    subst heq
    have : NeZero (m i₀) := ⟨(hm i₀).ne'⟩
    exact absurd (ZMod.val_lt (g i₀)) (not_lt_of_ge hi₀)

/-- When all parameters $m_i$ are positive, the quotient map onto `CirculantRing k m` restricts to
a bijection from `standardRepresentatives k m` onto `Set.univ`. -/
theorem bijOn_mk_standardRepresentatives (k : Type*) [CommRing k] {n : ℕ} (m : Fin n → ℕ)
    (hm : ∀ i : Fin n, 0 < m i) :
    Set.BijOn (Ideal.Quotient.mk (cyclotomicIdeal k m))
      (standardRepresentatives k m) Set.univ := by
  refine ⟨Set.mapsTo_univ _ _, ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ hmk
    obtain ⟨f₁, rfl⟩ := exists_stdRepMap_eq_of_mem_standardRepresentatives k m hm hp₁
    obtain ⟨f₂, rfl⟩ := exists_stdRepMap_eq_of_mem_standardRepresentatives k m hm hp₂
    have heq : groupAlgebraEquiv k m hm f₁ = groupAlgebraEquiv k m hm f₂ := by
      rw [groupAlgebraEquiv_apply, groupAlgebraEquiv_apply]
      exact hmk
    rw [(groupAlgebraEquiv k m hm).injective heq]
  · intro x _
    let f := (groupAlgebraEquiv k m hm).symm x
    refine ⟨stdRepMap k m f, stdRepMap_mem_standardRepresentatives k m hm f, ?_⟩
    dsimp only [stdRepMap]
    rw [← groupAlgebraEquiv_apply k m hm f]
    exact (groupAlgebraEquiv k m hm).apply_symm_apply x

/-- The standard monomial $k$-basis of `CirculantRing k m`, indexed by
`∀ i : Fin n, ZMod (m i)` and sending $g$ to the residue class of $\prod_{i=0}^{n-1} X_i^{g_i}$. -/
noncomputable def monomialBasis (k : Type*) [CommRing k] {n : ℕ} (m : Fin n → ℕ)
    (hm : ∀ i : Fin n, 0 < m i) :
    Module.Basis (∀ i : Fin n, ZMod (m i)) k (CirculantRing k m) :=
  (AddMonoidAlgebra.basis (∀ i : Fin n, ZMod (m i)) k).map (groupAlgebraEquiv k m hm).toLinearEquiv

/-- Definitional unfolding of `CirculantRing.monomialBasis`. -/
theorem monomialBasis_def (k : Type*) [CommRing k] {n : ℕ} (m : Fin n → ℕ)
    (hm : ∀ i : Fin n, 0 < m i) :
    monomialBasis k m hm =
      (AddMonoidAlgebra.basis (∀ i : Fin n, ZMod (m i)) k).map
        (groupAlgebraEquiv k m hm).toLinearEquiv := by
  rfl

/-- Evaluation of `CirculantRing.monomialBasis` at $g \in \prod_i \mathbb{Z}/m_i\mathbb{Z}$. -/
@[simp]
theorem monomialBasis_apply (k : Type*) [CommRing k] {n : ℕ} (m : Fin n → ℕ)
    (hm : ∀ i : Fin n, 0 < m i) (g : ∀ i : Fin n, ZMod (m i)) :
    monomialBasis k m hm g = mk k m (∏ i : Fin n, MvPolynomial.X i ^ (g i).val) := by
  rw [monomialBasis_def]
  simp

/-- When all parameters $m_i$ are positive, `CirculantRing k m` is a free $k$-module. -/
theorem free_of_pos (k : Type*) [CommRing k] {n : ℕ} (m : Fin n → ℕ)
    (hm : ∀ i : Fin n, 0 < m i) : Module.Free k (CirculantRing k m) :=
  Module.Free.of_basis (monomialBasis k m hm)

/-- Typeclass instance witnessing that `CirculantRing k m` is a free $k$-module when each `m i` is
nonzero. -/
scoped instance instModuleFree (k : Type*) [CommRing k] {n : ℕ} (m : Fin n → ℕ)
    [∀ i : Fin n, NeZero (m i)] : Module.Free k (CirculantRing k m) :=
  free_of_pos k m fun i ↦ NeZero.pos (m i)

/-- When all parameters $m_i$ are positive, `CirculantRing k m` is a finite $k$-module. -/
theorem finite_of_pos (k : Type*) [CommRing k] {n : ℕ} (m : Fin n → ℕ)
    (hm : ∀ i : Fin n, 0 < m i) : Module.Finite k (CirculantRing k m) := by
  have : ∀ i : Fin n, NeZero (m i) := fun i ↦ ⟨(hm i).ne'⟩
  exact Module.Finite.of_basis (monomialBasis k m hm)

/-- Typeclass instance witnessing that `CirculantRing k m` is a finite $k$-module when each `m i`
is nonzero. -/
scoped instance instModuleFinite (k : Type*) [CommRing k] {n : ℕ} (m : Fin n → ℕ)
    [∀ i : Fin n, NeZero (m i)] : Module.Finite k (CirculantRing k m) :=
  finite_of_pos k m fun i ↦ NeZero.pos (m i)

/-- Over any commutative ring `k` satisfying `StrongRankCondition k` (including every field and
every nontrivial commutative ring), the $k$-rank of `CirculantRing k m` for positive parameters
$m_i$ equals $\prod_{i=0}^{n-1} m_i$. -/
theorem finrank_eq_prod (k : Type*) [CommRing k] [StrongRankCondition k] {n : ℕ}
    (m : Fin n → ℕ) (hm : ∀ i : Fin n, 0 < m i) :
    Module.finrank k (CirculantRing k m) = ∏ i : Fin n, m i := by
  have : ∀ i : Fin n, NeZero (m i) := fun i ↦ ⟨(hm i).ne'⟩
  rw [Module.finrank_eq_card_basis (monomialBasis k m hm), Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ ↦ ZMod.card (m i)

end CirculantRing

/-! ### Invariant-factor classification and reduction of finite abelian group algebras -/

/-- **Fundamental Theorem of Finite Abelian Groups (Indexed Tuple Form)**: every finite additive
abelian group `G` admits a unique list `m : List ℕ` of integers $> 1$ such that consecutive entries
satisfy `m[i] ∣ m[i + 1]` and `G ≃+ ∀ i : Fin m.length, ZMod m[i]`. -/
theorem existsUnique_invariantFactorTuple (G : Type*) [AddCommGroup G] [Finite G] :
    ∃! m : List ℕ, (∀ x ∈ m, 1 < x) ∧
      (∀ (i : ℕ) (hi : i + 1 < m.length), m[i] ∣ m[i + 1]) ∧
      Nonempty (G ≃+ ∀ i : Fin m.length, ZMod m[i]) := by
  simpa only [AddCommGroup.isInvariantFactorChain_iff, List.isChain_iff_getElem, and_assoc] using
    AddCommGroup.existsUnique_invariantFactors G

private def zmodTwoSingletonEquiv :
    ZMod 2 ≃+ ∀ i : Fin ([2] : List ℕ).length, ZMod ([2] : List ℕ)[i] where
  toFun x i := Fin.cases x (fun j ↦ Fin.elim0 j) i
  invFun f := f ⟨0, by decide⟩
  left_inv _ := rfl
  right_inv f := funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.elim0 j) i
  map_add' _ _ := funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.elim0 j) i

private def zmodTwoOneTwoEquiv :
    ZMod 2 ≃+ ∀ i : Fin ([1, 2] : List ℕ).length, ZMod ([1, 2] : List ℕ)[i] where
  toFun x i := Fin.cases (0 : ZMod 1) (fun j ↦ Fin.cases x (fun k ↦ Fin.elim0 k) j) i
  invFun f := f ⟨1, by decide⟩
  left_inv _ := rfl
  right_inv f := funext fun i ↦ Fin.cases (@Subsingleton.elim (ZMod 1) inferInstance _ _)
    (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i
  map_add' _ _ := funext fun i ↦ Fin.cases (@Subsingleton.elim (ZMod 1) inferInstance _ _)
    (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i

/-- Without the lower bound `1 < x`, invariant-factor divisibility chains are not unique: on the
finite cyclic group `ZMod 2`, both `[2]` and `[1, 2]` have positive entries satisfying
`m[i] ∣ m[i + 1]` and `ZMod 2 ≃+ ∀ i : Fin m.length, ZMod m[i]`. -/
theorem not_existsUnique_dvd_chain_without_one_lt :
    ¬ ∃! m : List ℕ, (∀ x ∈ m, 0 < x) ∧
      (∀ (i : ℕ) (hi : i + 1 < m.length), m[i] ∣ m[i + 1]) ∧
      Nonempty (ZMod 2 ≃+ ∀ i : Fin m.length, ZMod m[i]) := by
  rintro ⟨m₀, -, hm₀_uniq⟩
  have h1 : (∀ x ∈ ([2] : List ℕ), 0 < x) ∧
      (∀ (i : ℕ) (hi : i + 1 < ([2] : List ℕ).length), ([2] : List ℕ)[i] ∣ ([2] : List ℕ)[i + 1]) ∧
      Nonempty (ZMod 2 ≃+ ∀ i : Fin ([2] : List ℕ).length, ZMod ([2] : List ℕ)[i]) :=
    ⟨by decide, fun i hi ↦ by simp at hi, ⟨zmodTwoSingletonEquiv⟩⟩
  have h2 : (∀ x ∈ ([1, 2] : List ℕ), 0 < x) ∧
      (∀ (i : ℕ) (hi : i + 1 < ([1, 2] : List ℕ).length),
        ([1, 2] : List ℕ)[i] ∣ ([1, 2] : List ℕ)[i + 1]) ∧
      Nonempty (ZMod 2 ≃+ ∀ i : Fin ([1, 2] : List ℕ).length, ZMod ([1, 2] : List ℕ)[i]) := by
    refine ⟨by decide, fun i hi ↦ ?_, ⟨zmodTwoOneTwoEquiv⟩⟩
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    exact one_dvd 2
  have heq : ([2] : List ℕ) = [1, 2] := (hm₀_uniq [2] h1).trans (hm₀_uniq [1, 2] h2).symm
  simp at heq

namespace CirculantRing

/-- Every commutative group algebra `AddMonoidAlgebra k G` of a finite additive abelian group `G`
over a commutative ring `k` is isomorphic as a $k$-algebra to a circulant ring `CirculantRing k m`
whose parameters satisfy $1 < m_i$ and $m_i \mid m_{i+1}$. -/
theorem exists_algEquiv_of_finite_addCommGroup (k G : Type*) [CommRing k] [AddCommGroup G]
    [Finite G] :
    ∃ (n : ℕ) (m : Fin n → ℕ),
      (∀ i, 1 < m i) ∧
      (∀ (i : ℕ) (hi : i + 1 < n), m ⟨i, Nat.lt_of_succ_lt hi⟩ ∣ m ⟨i + 1, hi⟩) ∧
      Nonempty (AddMonoidAlgebra k G ≃ₐ[k] CirculantRing k m) := by
  obtain ⟨d, ⟨hgt, hdvd, ⟨eG⟩⟩, -⟩ := existsUnique_invariantFactorTuple G
  refine ⟨d.length, fun i ↦ d[i], fun i ↦ hgt d[i] (List.getElem_mem i.2),
    fun i hi ↦ hdvd i hi, ⟨?_⟩⟩
  have hm : ∀ i : Fin d.length, 0 < d[i] :=
    fun i ↦ Nat.zero_lt_of_lt (hgt d[i] (List.getElem_mem i.2))
  exact (AddMonoidAlgebra.domCongr k k eG).trans (groupAlgebraEquiv k (fun i ↦ d[i]) hm)

/-- Every commutative group algebra `MonoidAlgebra k G` of a finite multiplicative commutative
group `G` over a commutative ring `k` is isomorphic as a $k$-algebra to a circulant ring
`CirculantRing k m` whose parameters satisfy $1 < m_i$ and $m_i \mid m_{i+1}$. -/
theorem exists_algEquiv_of_finite_commGroup (k G : Type*) [CommRing k] [CommGroup G]
    [Finite G] :
    ∃ (n : ℕ) (m : Fin n → ℕ),
      (∀ i, 1 < m i) ∧
      (∀ (i : ℕ) (hi : i + 1 < n), m ⟨i, Nat.lt_of_succ_lt hi⟩ ∣ m ⟨i + 1, hi⟩) ∧
      Nonempty (MonoidAlgebra k G ≃ₐ[k] CirculantRing k m) := by
  obtain ⟨n, m, hgt, hdvd, ⟨e⟩⟩ := exists_algEquiv_of_finite_addCommGroup k (Additive G)
  exact ⟨n, m, hgt, hdvd, ⟨(MonoidAlgebra.toAdditiveAlgEquiv k k G).trans e⟩⟩

/-! ### Maschke's theorem for circulant rings -/

/-- **Maschke's Theorem for Circulant Rings (Invertibility Form)**: over a field `k` and positive
parameters `m : Fin n → ℕ`, the circulant ring `CirculantRing k m` is semisimple if and only if
every parameter `m i` is nonzero in `k`. -/
theorem isSemisimpleRing_iff_forall_natCast_ne_zero {k : Type*} [Field k] {n : ℕ}
    {m : Fin n → ℕ} (hm : ∀ i : Fin n, 0 < m i) :
    IsSemisimpleRing (CirculantRing k m) ↔ ∀ i : Fin n, (m i : k) ≠ 0 := by
  have : ∀ i : Fin n, NeZero (m i) := fun i ↦ ⟨(hm i).ne'⟩
  have hfin : Finite (Multiplicative (∀ i : Fin n, ZMod (m i))) :=
    Finite.of_equiv (∀ i : Fin n, ZMod (m i)) Multiplicative.ofAdd
  have hcard : Nat.card (Multiplicative (∀ i : Fin n, ZMod (m i))) = ∏ i : Fin n, m i := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_pi]
    exact Finset.prod_congr rfl fun i _ ↦ Nat.card_zmod (m i)
  rw [← (mulGroupAlgebraEquiv k m hm).toRingEquiv.isSemisimpleRing_iff,
    MonoidAlgebra.isSemisimpleRing_iff_of_nontrivial]
  simp only [true_and, hfin, isUnit_iff_ne_zero, hcard, Nat.cast_prod, Finset.prod_ne_zero_iff,
    Finset.mem_univ, forall_true_left]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨inferInstance, h⟩⟩

/-- **Maschke's Theorem for Circulant Rings (Exponential Characteristic Form)**: over a field `k`
of exponential characteristic `p` ($p = 1$ in characteristic $0$, $p = \mathrm{char}(k)$ in prime
characteristic) and positive parameters `m : Fin n → ℕ`, `CirculantRing k m` is semisimple if and
only if every `m i` is coprime to `p`. -/
theorem isSemisimpleRing_iff_forall_coprime_expChar {k : Type*} [Field k] {p : ℕ}
    [ExpChar k p] {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i : Fin n, 0 < m i) :
    IsSemisimpleRing (CirculantRing k m) ↔ ∀ i : Fin n, (m i).Coprime p := by
  rw [isSemisimpleRing_iff_forall_natCast_ne_zero hm]
  refine forall_congr' fun i ↦ ?_
  obtain _ | ⟨hp⟩ := ‹ExpChar k p›
  · simp [(hm i).ne']
  · rw [ne_eq, CharP.cast_eq_zero_iff k _ (m i), Nat.coprime_comm, hp.coprime_iff_not_dvd]

/-- **Maschke's Theorem for Circulant Rings (Prime Characteristic Form)**: over a field `k` of
nonzero characteristic `p` and positive parameters `m : Fin n → ℕ`, `CirculantRing k m` is
semisimple if and only if every `m i` is coprime to `p`. -/
theorem isSemisimpleRing_iff_forall_coprime_charP {k : Type*} [Field k] {p : ℕ}
    [CharP k p] [NeZero p] {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i : Fin n, 0 < m i) :
    IsSemisimpleRing (CirculantRing k m) ↔ ∀ i : Fin n, (m i).Coprime p := by
  have hp : p.Prime := (CharP.char_is_prime_or_zero k p).resolve_right (NeZero.ne p)
  have : ExpChar k p := ExpChar.prime hp
  exact isSemisimpleRing_iff_forall_coprime_expChar hm

/-- In characteristic $0$, `CirculantRing ℚ (fun _ : Fin 1 ↦ 2)` is semisimple even though
`¬ (2 : ℕ).Coprime 0`. -/
theorem isSemisimpleRing_rat_two :
    IsSemisimpleRing (CirculantRing ℚ (fun _ : Fin 1 ↦ 2)) ∧ ¬ (2 : ℕ).Coprime 0 :=
  ⟨(isSemisimpleRing_iff_forall_natCast_ne_zero (k := ℚ) (m := fun _ : Fin 1 ↦ 2)
    (fun _ ↦ Nat.zero_lt_two)).mpr (fun _ ↦ by norm_num), by decide⟩

/-- Over $\mathbb{F}_2$, the bivariate circulant ring
$\mathcal{C}_{(5, 5)/\mathbb{F}_2}$ (`CirculantRing (ZMod 2) (fun _ : Fin 2 ↦ 5)`) is semisimple
since $\gcd(5, 2) = 1$. -/
theorem isSemisimpleRing_zmod_two_five_five :
    IsSemisimpleRing (CirculantRing (ZMod 2) (fun _ : Fin 2 ↦ 5)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (isSemisimpleRing_iff_forall_coprime_charP (k := ZMod 2) (p := 2)
    (m := fun _ : Fin 2 ↦ 5) (fun _ ↦ by decide)).mpr (fun _ ↦ by decide)

/-- Over $\mathbb{F}_2$, `CirculantRing (ZMod 2) (fun _ : Fin 1 ↦ 2)` is not semisimple since
$2 \mid 2$. -/
theorem not_isSemisimpleRing_zmod_two_two :
    ¬ IsSemisimpleRing (CirculantRing (ZMod 2) (fun _ : Fin 1 ↦ 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hss
  have hcop := (isSemisimpleRing_iff_forall_coprime_charP (k := ZMod 2) (p := 2)
    (m := fun _ : Fin 1 ↦ 2) (fun _ ↦ Nat.zero_lt_two)).mp hss 0
  exact absurd hcop (by decide)

end CirculantRing

end Papers.arxiv_2406_11436
