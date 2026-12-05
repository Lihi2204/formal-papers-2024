module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "On $z$-ideals and
   $z$-closure operations of semirings, I", arXiv:2410.09052, https://arxiv.org/abs/2410.09052.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Ideal.ZIdeal
public import Papers.arxiv_2410_09052.Preliminaries
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# $z$-Ideals and $z$-Closure Operations of Commutative Semirings

This module formalizes Section 3 of Amartya Goswami's *"On $z$-ideals and
$z$-closure operations of semirings, I"* (`arXiv:2410.09052`), developing:

1. **Maximal-ideal containment characterizations and basic properties**: defines
   `maxIdealsContaining`, connects it to `Ideal.maximalIdealInter`, establishes the equality and
   inclusion characterizations of $z$-ideals, proves intersection and Jacobson-radical closure of
   $z$-ideals, and shows that no proper ideal strictly below a unique maximal ideal is a $z$-ideal.
2. **Multiplicative separation, minimal primes over $z$-ideals, and BZI-semirings**: proves
   Krull's maximal-disjoint-ideal lemma and primality of such ideals, shows every minimal prime over
   a $z$-ideal is a $z$-ideal, characterizes product closure of $z$-ideals via idempotence of basic
   $z$-ideals, and verifies that idempotent semirings are bzi-semirings while $\mathbb{Z}$ is not.
3. **Examples and colon stability**: verifies that maximal ideals are $z$-ideals, constructs the
   unit-interval topological semiring `UnitIntervalSemiring` $([0, 1], \max, \cdot)$ and the
   prime zero ideal $\mathcal{O}_P$ in both $C(X, \mathrm{UnitIntervalSemiring})$ and
   $C(X, \mathbb{R})$ (proving that $\mathcal{O}_P$ is a $z$-ideal in $C(X, \mathbb{R})$), shows
   that $(0)$ is a $z$-ideal in any semisimple semiring and minimal primes are $z$-ideals whenever
   $(0)$ is a $z$-ideal (in particular, when $S$ is semisimple), and establishes colon-ideal
   stability.
4. **$z$-closure calculus and additive closure equivalences**: establishes all sixteen identities
   and inclusions for `Ideal.zClosure` together with the four-way equivalence for closure of
   $z$-ideals under binary and arbitrary nonempty ideal sums.

## Main declarations

- `maxIdealsContaining`, `maxIdealsContaining_def`, `mem_maxIdealsContaining_iff`,
  `maximalIdealInter_eq_sInf_maxIdealsContaining`, `isZIdeal_iff_maxIdealsContaining_eq`,
  `isZIdeal_iff_maxIdealsContaining_subset`.
- `isZIdeal_iInf`, `isZIdeal_sInf`, `isZIdeal_inf`, `isZIdeal_jacobsonRadical`,
  `not_isZIdeal_of_lt_unique_maximal`.
- `exists_le_maximal_disjoint`, `isPrime_of_maximal_disjoint`, `isZIdeal_of_mem_minimalPrimes`,
  `mul_isZIdeal_iff_basicZIdeal_idempotent`, `isBZISemiring_of_mul_self_eq`,
  `int_not_isBZISemiring`.
- `isMaximal_isZIdeal`, `UnitIntervalSemiring`, `unitIntervalPrimeZeroIdeal`,
  `continuousMap_primeZeroIdeal`, `continuousMap_primeZeroIdeal_isZIdeal`,
  `bot_isZIdeal_of_isSemisimple`, `minimalPrime_isZIdeal_of_bot_isZIdeal`,
  `minimalPrime_isZIdeal_of_isSemisimple`, `colon_isZIdeal`, `colon_operations_isZIdeal`.
- `zClosure_isLeast`, `zClosure_top`, `zClosure_bot_of_isSemisimple`, `zClosure_idem`,
  `zClosure_mono`, `zClosure_le_zClosure_sup`, `zClosure_sup_eq`, `isZIdeal_iff_eq_zClosure`,
  `radical_le_zClosure`, `zClosure_radical`, `zClosure_radical_of_isZIdeal`, `radical_zClosure`,
  `zClosure_mul_eq_zClosure_inf`, `zClosure_mul_zClosure_right`, `zClosure_pow`,
  `zClosure_mul_of_isBZISemiring`.
- `zIdeal_add_closed_tfae` and its universe-polymorphic pairwise corollaries.

## Source correspondence

- Section `\label{zid}` (lines 143–378) of `zisr.tex`:
  - $\mathcal{M}_a$: `maxIdealsContaining`, `maxIdealsContaining_def`,
    `mem_maxIdealsContaining_iff`, `maximalIdealInter_eq_sInf_maxIdealsContaining`.
  - Proposition `\label{ald}`: `isZIdeal_iff_maxIdealsContaining_eq`.
  - Remark (lines 168–170): `isZIdeal_iff_maxIdealsContaining_subset`.
  - Proposition `\label{epzi}`(1)–(3): `isZIdeal_iInf`, `isZIdeal_sInf`,
    `isZIdeal_inf`, `isZIdeal_jacobsonRadical`, `not_isZIdeal_of_lt_unique_maximal`.
  - Lemma `\label{mds}`: `exists_le_maximal_disjoint`, `isPrime_of_maximal_disjoint`.
  - Proposition `\label{mpz}`: `isZIdeal_of_mem_minimalPrimes`.
  - Theorem `\label{prdz}`: `mul_isZIdeal_iff_basicZIdeal_idempotent`.
  - Idempotent and integer bzi examples: `isBZISemiring_of_mul_self_eq`, `int_not_isBZISemiring`.
  - Examples `\label{exm}`(1)–(4): `isMaximal_isZIdeal`, `UnitIntervalSemiring`,
    `unitIntervalPrimeZeroIdeal`, `continuousMap_primeZeroIdeal`,
    `continuousMap_primeZeroIdeal_isZIdeal`, `bot_isZIdeal_of_isSemisimple`,
    `minimalPrime_isZIdeal_of_bot_isZIdeal`, `minimalPrime_isZIdeal_of_isSemisimple`.
  - Proposition `\label{icj}` and Corollary (lines 256–258): `colon_isZIdeal`,
    `colon_operations_isZIdeal`.
  - Lemma `\label{lclk}`(1)–(16): `zClosure_isLeast`, `zClosure_top`,
    `zClosure_bot_of_isSemisimple`, `zClosure_idem`, `zClosure_mono`, `zClosure_le_zClosure_sup`,
    `zClosure_sup_eq`, `isZIdeal_iff_eq_zClosure`, `radical_le_zClosure`, `zClosure_radical`,
    `zClosure_radical_of_isZIdeal`, `radical_zClosure`, `zClosure_mul_eq_zClosure_inf`,
    `zClosure_mul_zClosure_right`, `zClosure_pow`, `zClosure_mul_of_isBZISemiring`.
  - Proposition `\label{cujo}`(1)–(4): `zIdeal_add_closed_tfae` and pairwise corollaries.

## Formalization Notes

1. **Examples `\label{exm}`(2) (lines 236–240 of `zisr.tex`, `arXiv:2410.09052`)**: The source
   states that for every topological space $X$ and prime ideal $\mathfrak{p}$ of
   $\mathcal{C}(X, \mathbb{I})$, where $\mathbb{I} = ([0, 1], \vee, \cdot)$ with pointwise addition
   $\vee = \max$ and multiplication $\cdot$, the ideal $\mathcal{O}_{\mathfrak{p}}$ is a $z$-ideal
   of $\mathcal{C}(X, \mathbb{I})$. Under the maximal-ideal intersection definition
   (`Ideal.IsZIdeal`), this does not hold in general: $\mathbb{I}$ has unique maximal ideal
   $[0, 1)$ rather than $\{0\}$, so for the one-point space $X = \mathrm{Unit}$ and
   $\mathfrak{p} = (0)$, $\mathcal{C}(\mathrm{Unit}, \mathbb{I}) \cong \mathbb{I}$ has unique
   maximal ideal $\{f \mid f(()) < 1\}$ and $\mathcal{O}_{(0)} = (0)$ fails to be a $z$-ideal
   (`unitIntervalPrimeZeroIdeal_not_isZIdeal_unit`). In $\mathcal{C}(X, \mathbb{I})$,
   $\mathcal{O}_{\mathfrak{p}}$ is closed under zero-set containment
   (`unitIntervalPrimeZeroIdeal_zeroSet_closed`), whereas in the ring $C(X, \mathbb{R})$ of
   real-valued continuous functions (where $\mathbb{R}$ is a field), $\mathcal{O}_{\mathfrak{p}}$ is
   a genuine $z$-ideal (`continuousMap_primeZeroIdeal_isZIdeal`).
2. **Examples `\label{exm}`(4) (line 243 of `zisr.tex`, `arXiv:2410.09052`)**: The source states
   unconditionally that every minimal prime ideal of a semiring $S$ is a $z$-ideal, citing
   Proposition `\label{mpz}`. Since minimal prime ideals of $S$ are minimal prime ideals over
   $(0)$, applying Proposition `\label{mpz}` requires $(0) \in \mathrm{Id}_z(S)$. In the local
   domain $S = \mathbb{Z}_{(2)}$, $(0)$ is the unique minimal prime ideal and lies strictly below
   the unique maximal ideal $(2)$, so $(0)$ is not a $z$-ideal by Proposition `\label{epzi}`(3)
   (`localizationAtTwo_bot_minimalPrime_not_isZIdeal`). Repaired in
   `minimalPrime_isZIdeal_of_bot_isZIdeal` and `minimalPrime_isZIdeal_of_isSemisimple`.
3. **Proposition `\label{cujo}`(3)–(4) (lines 366–377 of `zisr.tex`, `arXiv:2410.09052`)**:
   Items (3) and (4) quantify over an arbitrary index set $\Lambda$ without assuming
   $\Lambda \neq \emptyset$. For $\Lambda = \emptyset$, the empty ideal sum is $(0)$, so (3) and (4)
   require $(0) \in \mathrm{Id}_z(S)$; in $S = \mathbb{Z}_{(2)}$, whose only $z$-ideals are $(2)$
   and $S$, items (1) and (2) hold whereas (3) and (4) fail for $\Lambda = \emptyset$
   (`localizationAtTwo_empty_iSup_not_isZIdeal`). Repaired in `zIdeal_add_closed_tfae` by
   assuming `[Nonempty ι]`.
-/

@[expose] public section

namespace Papers.arxiv_2410_09052

/-! ### 1. Maximal-Ideal Containment Characterizations and Basic Properties -/

section MaximalIdealContainment

variable {S : Type*} [CommSemiring S]

/-- The set $\mathcal{M}_a := \{\mathfrak{m} \in \mathrm{Max}(S) \mid a \in \mathfrak{m}\}$ of all
maximal ideals of a commutative semiring `S` containing `a`. -/
def maxIdealsContaining (a : S) : Set (Ideal S) :=
  { M : Ideal S | M.IsMaximal ∧ a ∈ M }

/-- Definitional unfolding of `maxIdealsContaining`. -/
lemma maxIdealsContaining_def (a : S) :
    maxIdealsContaining a = { M : Ideal S | M.IsMaximal ∧ a ∈ M } :=
  rfl

/-- Membership characterization for `maxIdealsContaining`. -/
@[simp, grind =]
theorem mem_maxIdealsContaining_iff {a : S} {M : Ideal S} :
    M ∈ maxIdealsContaining a ↔ M.IsMaximal ∧ a ∈ M :=
  Iff.rfl

/-- The basic $z$-ideal `Ideal.maximalIdealInter a` coincides with the infimum of
`maxIdealsContaining a`. -/
theorem maximalIdealInter_eq_sInf_maxIdealsContaining (a : S) :
    Ideal.maximalIdealInter a = sInf (maxIdealsContaining a) := by
  ext b
  rw [Ideal.mem_maximalIdealInter_iff, Submodule.mem_sInf]
  simp only [mem_maxIdealsContaining_iff, and_imp]

/-- An ideal `I` of a commutative semiring `S` is a $z$-ideal if and only if for all `a, b : S`,
`maxIdealsContaining a = maxIdealsContaining b` and `b ∈ I` imply `a ∈ I`. -/
theorem isZIdeal_iff_maxIdealsContaining_eq {I : Ideal S} :
    I.IsZIdeal ↔ ∀ a b : S, maxIdealsContaining a = maxIdealsContaining b → b ∈ I → a ∈ I := by
  rw [Ideal.isZIdeal_iff]
  refine ⟨fun hI a b hab hb ↦ hI hb fun M hM hbM ↦ ?_, fun h b a hb hmax ↦ ?_⟩
  · have hMb : M ∈ maxIdealsContaining b := ⟨hM, hbM⟩
    rw [← hab] at hMb
    exact hMb.2
  · have heq : maxIdealsContaining a = maxIdealsContaining (b * a) := by
      ext M
      simp only [mem_maxIdealsContaining_iff]
      refine ⟨fun ⟨hM, haM⟩ ↦ ⟨hM, M.mul_mem_left b haM⟩, fun ⟨hM, hbaM⟩ ↦ ⟨hM, ?_⟩⟩
      exact (hM.isPrime.mem_or_mem hbaM).elim (hmax hM) id
    exact h a (b * a) heq (I.mul_mem_right a hb)

/-- An ideal `I` of a commutative semiring `S` is a $z$-ideal if and only if for all `a, b : S`,
`maxIdealsContaining b ⊆ maxIdealsContaining a` and `b ∈ I` imply `a ∈ I`. -/
theorem isZIdeal_iff_maxIdealsContaining_subset {I : Ideal S} :
    I.IsZIdeal ↔ ∀ a b : S, maxIdealsContaining b ⊆ maxIdealsContaining a → b ∈ I → a ∈ I := by
  rw [Ideal.isZIdeal_iff]
  exact ⟨fun hI a b hsub hb ↦ hI hb fun M hM hbM ↦ (hsub ⟨hM, hbM⟩).2,
    fun h b a hb hmax ↦ h a b (fun _ ⟨hM, hbM⟩ ↦ ⟨hM, hmax hM hbM⟩) hb⟩

/-- An indexed intersection of $z$-ideals of a commutative semiring is a $z$-ideal. -/
theorem isZIdeal_iInf {ι : Sort*} {I : ι → Ideal S} (hI : ∀ i, (I i).IsZIdeal) :
    (⨅ i, I i).IsZIdeal :=
  Ideal.IsZIdeal.iInf hI

/-- An arbitrary intersection of $z$-ideals of a commutative semiring is a $z$-ideal. -/
theorem isZIdeal_sInf {ℱ : Set (Ideal S)} (hℱ : ∀ I ∈ ℱ, I.IsZIdeal) :
    (sInf ℱ).IsZIdeal :=
  Ideal.IsZIdeal.sInf hℱ

/-- The binary intersection of two $z$-ideals of a commutative semiring is a $z$-ideal. -/
theorem isZIdeal_inf {I J : Ideal S} (hI : I.IsZIdeal) (hJ : J.IsZIdeal) :
    (I ⊓ J).IsZIdeal :=
  hI.inf hJ

/-- The Jacobson radical `jacobsonRadical S` of any commutative semiring `S` is a $z$-ideal. -/
theorem isZIdeal_jacobsonRadical :
    (jacobsonRadical S).IsZIdeal := by
  rw [Ideal.isZIdeal_iff]
  intro a b ha hmax
  rw [mem_jacobsonRadical_iff] at ha ⊢
  exact fun M hM ↦ hmax hM (ha hM)

/-- If a commutative semiring `S` has a unique maximal ideal `M` and `A` is an ideal strictly
contained in `M`, then `A` is not a $z$-ideal. -/
theorem not_isZIdeal_of_lt_unique_maximal {M A : Ideal S} (hM : M.IsMaximal)
    (huniq : ∀ N : Ideal S, N.IsMaximal → N = M) (hAM : A < M) : ¬ A.IsZIdeal := by
  intro hA
  obtain ⟨x, hxM, hxA⟩ := IsConcreteLE.exists_of_lt hAM
  have hx_set : maxIdealsContaining x = {M} := by
    ext N
    simp only [mem_maxIdealsContaining_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hN, _⟩ ↦ huniq N hN, fun hNM ↦ hNM ▸ ⟨hM, hxM⟩⟩
  have h0_set : maxIdealsContaining (0 : S) = {M} := by
    ext N
    simp only [mem_maxIdealsContaining_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hN, _⟩ ↦ huniq N hN, fun hNM ↦ hNM ▸ ⟨hM, M.zero_mem⟩⟩
  exact hxA (isZIdeal_iff_maxIdealsContaining_eq.mp hA x 0 (hx_set.trans h0_set.symm) A.zero_mem)

end MaximalIdealContainment

/-! ### 2. Multiplicative Separation, Minimal Primes, and BZI-Semirings -/

section SeparationAndBZI

variable {S : Type*} [CommSemiring S]

/-- Given an ideal `A` of a commutative semiring `S` and a multiplicatively closed subset `T`
disjoint from `A`, there exists an ideal `B` of `S` maximal with respect to containing `A` and
being disjoint from `T`. -/
theorem exists_le_maximal_disjoint {A : Ideal S} {T : Submonoid S}
    (hdisj : Disjoint (A : Set S) T) :
    ∃ B : Ideal S, Maximal (fun J : Ideal S ↦ A ≤ J ∧ Disjoint (J : Set S) T) B := by
  obtain ⟨B, -, hBmax⟩ := zorn_le_nonempty₀ {J : Ideal S | A ≤ J ∧ Disjoint (J : Set S) T}
    (fun C hC hchain J₀ hJ₀ ↦
      ⟨sSup C, ⟨(hC hJ₀).1.trans (le_sSup hJ₀), Set.disjoint_left.mpr fun x hx hxT ↦ by
        obtain ⟨J, hJC, hxJ⟩ :=
          (Submodule.mem_sSup_of_directed ⟨J₀, hJ₀⟩ hchain.directedOn).mp hx
        exact Set.disjoint_left.mp (hC hJC).2 hxJ hxT⟩,
      fun _ hJ ↦ le_sSup hJ⟩)
    A ⟨le_rfl, hdisj⟩
  exact ⟨B, hBmax⟩

/-- Every ideal `B` of a commutative semiring `S` that is maximal with respect to containing an
ideal `A` and being disjoint from a multiplicatively closed subset `T` is prime. -/
theorem isPrime_of_maximal_disjoint {A B : Ideal S} {T : Submonoid S}
    (hmax : Maximal (fun J : Ideal S ↦ A ≤ J ∧ Disjoint (J : Set S) T) B) :
    B.IsPrime :=
  Ideal.isPrime_of_maximally_disjoint B T hmax.prop.2 fun _ hBJ hJ ↦
    absurd (hmax.le_of_ge ⟨hmax.prop.1.trans hBJ.le, hJ⟩ hBJ.le) hBJ.not_ge

/-- Every minimal prime ideal over a $z$-ideal `A` of a commutative semiring is a $z$-ideal. -/
theorem isZIdeal_of_mem_minimalPrimes {A P : Ideal S} (hA : A.IsZIdeal)
    (hP : P ∈ A.minimalPrimes) : P.IsZIdeal := by
  have hP_prime : P.IsPrime := hP.isPrime
  have hdisj : Disjoint (A : Set S) (P.primeCompl : Set S) :=
    Set.disjoint_left.mpr fun _ hxA hxP ↦ hxP (hP.le hxA)
  obtain ⟨Q, hAQ, hQ_prime, hQ_z, hQ_disj⟩ :=
    Ideal.exists_isPrime_isZIdeal_le_disjoint hA hdisj
  have hQP : Q ≤ P := fun x hxQ ↦ by
    by_contra hxP
    exact Set.disjoint_left.mp hQ_disj hxQ hxP
  exact (hP.2 ⟨hQ_prime, hAQ⟩ hQP).antisymm hQP ▸ hQ_z

/-- The product of any two $z$-ideals of a commutative semiring `S` is a $z$-ideal if and only if
every basic $z$-ideal `Ideal.maximalIdealInter x` is idempotent. -/
theorem mul_isZIdeal_iff_basicZIdeal_idempotent :
    (∀ A B : Ideal S, A.IsZIdeal → B.IsZIdeal → (A * B).IsZIdeal) ↔
      ∀ x : S, Ideal.maximalIdealInter x ^ 2 = Ideal.maximalIdealInter x := by
  rw [← Ring.isBZISemiring_iff, Ring.isBZISemiring_iff_forall_isZIdeal_mul]

/-- Every multiplicatively idempotent commutative semiring is a bzi-semiring. -/
theorem isBZISemiring_of_mul_self_eq (h : ∀ x : S, x * x = x) : Ring.IsBZISemiring S := by
  rw [Ring.isBZISemiring_iff]
  intro x
  refine le_antisymm
    (pow_two (Ideal.maximalIdealInter x) ▸ Ideal.mul_le_inf.trans inf_le_left)
    fun a ha ↦ ?_
  rw [pow_two, ← h a]
  exact Ideal.mul_mem_mul ha ha

/-- The ring of integers $\mathbb{Z}$ is not a bzi-semiring. -/
theorem int_not_isBZISemiring : ¬ Ring.IsBZISemiring ℤ :=
  Int.not_isBZISemiring

end SeparationAndBZI

/-! ### 3. Examples and Colon Stability -/

section ExamplesAndColon

/-- Every maximal ideal of a commutative semiring is a $z$-ideal. -/
theorem isMaximal_isZIdeal {S : Type*} [CommSemiring S] {M : Ideal S} (hM : M.IsMaximal) :
    M.IsZIdeal :=
  hM.isZIdeal

/-- The unit interval $[0, 1] \subseteq \mathbb{R}$ equipped with pointwise maximum as addition
and standard multiplication as product, forming a topological commutative semiring. -/
def UnitIntervalSemiring : Type :=
  Subtype (fun x : ℝ ↦ 0 ≤ x ∧ x ≤ 1)

namespace UnitIntervalSemiring

/-- Extensionality for `UnitIntervalSemiring`. -/
@[ext]
theorem ext {a b : UnitIntervalSemiring} (h : a.1 = b.1) : a = b :=
  Subtype.ext h

instance : TopologicalSpace UnitIntervalSemiring :=
  TopologicalSpace.induced Subtype.val inferInstance

instance : Zero UnitIntervalSemiring :=
  ⟨⟨0, le_rfl, zero_le_one⟩⟩

instance : One UnitIntervalSemiring :=
  ⟨⟨1, zero_le_one, le_rfl⟩⟩

instance : Add UnitIntervalSemiring :=
  ⟨fun a b ↦ ⟨max a.1 b.1, le_max_of_le_left a.2.1, max_le a.2.2 b.2.2⟩⟩

instance : Mul UnitIntervalSemiring :=
  ⟨fun a b ↦ ⟨a.1 * b.1, mul_nonneg a.2.1 b.2.1,
    (mul_le_of_le_one_left b.2.1 a.2.2).trans b.2.2⟩⟩

@[simp]
lemma val_zero : (0 : UnitIntervalSemiring).1 = 0 := rfl

@[simp]
lemma val_one : (1 : UnitIntervalSemiring).1 = 1 := rfl

@[simp]
lemma val_add (a b : UnitIntervalSemiring) : (a + b).1 = max a.1 b.1 := rfl

@[simp]
lemma val_mul (a b : UnitIntervalSemiring) : (a * b).1 = a.1 * b.1 := rfl

instance : CommSemiring UnitIntervalSemiring where
  add_assoc a b c := ext (max_assoc a.1 b.1 c.1)
  zero_add a := ext (max_eq_right a.2.1)
  add_zero a := ext (max_eq_left a.2.1)
  nsmul := nsmulRec
  add_comm a b := ext (max_comm a.1 b.1)
  left_distrib a b c := ext (mul_max_of_nonneg b.1 c.1 a.2.1)
  right_distrib a b c := ext (max_mul_of_nonneg a.1 b.1 c.2.1)
  zero_mul a := ext (zero_mul a.1)
  mul_zero a := ext (mul_zero a.1)
  mul_assoc a b c := ext (mul_assoc a.1 b.1 c.1)
  one_mul a := ext (one_mul a.1)
  mul_one a := ext (mul_one a.1)
  mul_comm a b := ext (mul_comm a.1 b.1)
  natCast n := if n = 0 then 0 else 1
  natCast_zero := rfl
  natCast_succ n := by
    by_cases hn : n = 0
    · subst hn
      simp only [Nat.zero_add, Nat.succ_ne_zero, ↓reduceIte]
      exact ext (max_eq_right zero_le_one).symm
    · simp only [Nat.succ_ne_zero, ↓reduceIte, hn]
      exact ext (max_self 1).symm

instance : ContinuousAdd UnitIntervalSemiring where
  continuous_add := by
    rw [continuous_induced_rng]
    exact (continuous_induced_dom.comp continuous_fst).max
      (continuous_induced_dom.comp continuous_snd)

instance : ContinuousMul UnitIntervalSemiring where
  continuous_mul := by
    rw [continuous_induced_rng]
    exact (continuous_induced_dom.comp continuous_fst).mul
      (continuous_induced_dom.comp continuous_snd)

instance : IsTopologicalSemiring UnitIntervalSemiring where

end UnitIntervalSemiring

/-- For a topological space `X` and a prime ideal `P` of $C(X, \mathrm{UnitIntervalSemiring})$,
the ideal $\mathcal{O}_P := \{ f \mid \exists g \notin P, f g = 0 \}$. -/
def unitIntervalPrimeZeroIdeal {X : Type*} [TopologicalSpace X]
    (P : Ideal C(X, UnitIntervalSemiring)) [P.IsPrime] :
    Ideal C(X, UnitIntervalSemiring) where
  carrier := { f : C(X, UnitIntervalSemiring) |
    ∃ g : C(X, UnitIntervalSemiring), g ∉ P ∧ f * g = 0 }
  zero_mem' := ⟨1, P.ne_top_iff_one.mp ‹P.IsPrime›.ne_top, zero_mul 1⟩
  add_mem' := fun {f₁ f₂} ⟨g₁, hg₁, hfg₁⟩ ⟨g₂, hg₂, hfg₂⟩ ↦
    ⟨g₁ * g₂, fun hmul ↦ (‹P.IsPrime›.mem_or_mem hmul).elim hg₁ hg₂, by
      calc (f₁ + f₂) * (g₁ * g₂)
          = (f₁ * g₁) * g₂ + (f₂ * g₂) * g₁ := by ring
        _ = 0 := by rw [hfg₁, hfg₂, zero_mul, zero_mul, add_zero]⟩
  smul_mem' := fun c {f} ⟨g, hg, hfg⟩ ↦
    ⟨g, hg, by rw [smul_eq_mul, mul_assoc, hfg, mul_zero]⟩

/-- Definitional unfolding of `unitIntervalPrimeZeroIdeal`. -/
lemma unitIntervalPrimeZeroIdeal_def {X : Type*} [TopologicalSpace X]
    (P : Ideal C(X, UnitIntervalSemiring)) [P.IsPrime] :
    unitIntervalPrimeZeroIdeal P =
      { carrier := { f : C(X, UnitIntervalSemiring) |
          ∃ g : C(X, UnitIntervalSemiring), g ∉ P ∧ f * g = 0 }
        zero_mem' := ⟨1, P.ne_top_iff_one.mp ‹P.IsPrime›.ne_top, zero_mul 1⟩
        add_mem' := fun {f₁ f₂} ⟨g₁, hg₁, hfg₁⟩ ⟨g₂, hg₂, hfg₂⟩ ↦
          ⟨g₁ * g₂, fun hmul ↦ (‹P.IsPrime›.mem_or_mem hmul).elim hg₁ hg₂, by
            calc (f₁ + f₂) * (g₁ * g₂)
                = (f₁ * g₁) * g₂ + (f₂ * g₂) * g₁ := by ring
              _ = 0 := by rw [hfg₁, hfg₂, zero_mul, zero_mul, add_zero]⟩
        smul_mem' := fun c {f} ⟨g, hg, hfg⟩ ↦
          ⟨g, hg, by rw [smul_eq_mul, mul_assoc, hfg, mul_zero]⟩ } :=
  rfl

/-- Membership characterization for `unitIntervalPrimeZeroIdeal`. -/
@[simp, grind =]
theorem mem_unitIntervalPrimeZeroIdeal_iff {X : Type*} [TopologicalSpace X]
    {P : Ideal C(X, UnitIntervalSemiring)} [P.IsPrime] {f : C(X, UnitIntervalSemiring)} :
    f ∈ unitIntervalPrimeZeroIdeal P ↔
      ∃ g : C(X, UnitIntervalSemiring), g ∉ P ∧ f * g = 0 :=
  Iff.rfl

/-- In $C(X, \mathrm{UnitIntervalSemiring})$, `unitIntervalPrimeZeroIdeal P` is closed under
zero-set containment: if $f \in \mathcal{O}_P$ and every zero of $f$ is a zero of $h$, then
$h \in \mathcal{O}_P$. -/
theorem unitIntervalPrimeZeroIdeal_zeroSet_closed {X : Type*} [TopologicalSpace X]
    {P : Ideal C(X, UnitIntervalSemiring)} [P.IsPrime]
    {f h : C(X, UnitIntervalSemiring)} (hf : f ∈ unitIntervalPrimeZeroIdeal P)
    (hzero : ∀ x : X, f x = 0 → h x = 0) :
    h ∈ unitIntervalPrimeZeroIdeal P := by
  rw [mem_unitIntervalPrimeZeroIdeal_iff] at hf ⊢
  obtain ⟨g, hgP, hfg⟩ := hf
  refine ⟨g, hgP, ContinuousMap.ext fun x ↦ ?_⟩
  rw [ContinuousMap.mul_apply, ContinuousMap.zero_apply]
  have hfgx : (f x).1 * (g x).1 = 0 :=
    congrArg Subtype.val (DFunLike.congr_fun hfg x)
  rcases mul_eq_zero.mp hfgx with hfx | hgx
  · have hhx : h x = 0 := hzero x (UnitIntervalSemiring.ext hfx)
    rw [hhx, zero_mul]
  · have hgx' : g x = 0 := UnitIntervalSemiring.ext hgx
    rw [hgx', mul_zero]

/-- For a topological space `X` and a prime ideal `P` of $C(X, \mathbb{R})$, the ideal
$\mathcal{O}_P := \{ f \in C(X, \mathbb{R}) \mid \exists g \notin P, f g = 0 \}$. -/
def continuousMap_primeZeroIdeal {X : Type*} [TopologicalSpace X]
    (P : Ideal C(X, ℝ)) [P.IsPrime] : Ideal C(X, ℝ) where
  carrier := { f : C(X, ℝ) | ∃ g : C(X, ℝ), g ∉ P ∧ f * g = 0 }
  zero_mem' := ⟨1, P.ne_top_iff_one.mp ‹P.IsPrime›.ne_top, zero_mul 1⟩
  add_mem' := fun {f₁ f₂} ⟨g₁, hg₁, hfg₁⟩ ⟨g₂, hg₂, hfg₂⟩ ↦
    ⟨g₁ * g₂, fun hmul ↦ (‹P.IsPrime›.mem_or_mem hmul).elim hg₁ hg₂, by
      calc (f₁ + f₂) * (g₁ * g₂)
          = (f₁ * g₁) * g₂ + (f₂ * g₂) * g₁ := by ring
        _ = 0 := by rw [hfg₁, hfg₂, zero_mul, zero_mul, add_zero]⟩
  smul_mem' := fun c {f} ⟨g, hg, hfg⟩ ↦
    ⟨g, hg, by rw [smul_eq_mul, mul_assoc, hfg, mul_zero]⟩

/-- Definitional unfolding of `continuousMap_primeZeroIdeal`. -/
lemma continuousMap_primeZeroIdeal_def {X : Type*} [TopologicalSpace X]
    (P : Ideal C(X, ℝ)) [P.IsPrime] :
    continuousMap_primeZeroIdeal P =
      { carrier := { f : C(X, ℝ) | ∃ g : C(X, ℝ), g ∉ P ∧ f * g = 0 }
        zero_mem' := ⟨1, P.ne_top_iff_one.mp ‹P.IsPrime›.ne_top, zero_mul 1⟩
        add_mem' := fun {f₁ f₂} ⟨g₁, hg₁, hfg₁⟩ ⟨g₂, hg₂, hfg₂⟩ ↦
          ⟨g₁ * g₂, fun hmul ↦ (‹P.IsPrime›.mem_or_mem hmul).elim hg₁ hg₂, by
            calc (f₁ + f₂) * (g₁ * g₂)
                = (f₁ * g₁) * g₂ + (f₂ * g₂) * g₁ := by ring
              _ = 0 := by rw [hfg₁, hfg₂, zero_mul, zero_mul, add_zero]⟩
        smul_mem' := fun c {f} ⟨g, hg, hfg⟩ ↦
          ⟨g, hg, by rw [smul_eq_mul, mul_assoc, hfg, mul_zero]⟩ } :=
  rfl

/-- Membership characterization for `continuousMap_primeZeroIdeal`. -/
@[simp, grind =]
theorem mem_continuousMap_primeZeroIdeal_iff {X : Type*} [TopologicalSpace X]
    {P : Ideal C(X, ℝ)} [P.IsPrime] {f : C(X, ℝ)} :
    f ∈ continuousMap_primeZeroIdeal P ↔ ∃ g : C(X, ℝ), g ∉ P ∧ f * g = 0 :=
  Iff.rfl

/-- For every topological space `X` and every prime ideal `P` of $C(X, \mathbb{R})$, the ideal
`continuousMap_primeZeroIdeal P` is a $z$-ideal of $C(X, \mathbb{R})$. -/
theorem continuousMap_primeZeroIdeal_isZIdeal {X : Type*} [TopologicalSpace X]
    (P : Ideal C(X, ℝ)) [P.IsPrime] :
    (continuousMap_primeZeroIdeal P).IsZIdeal := by
  rw [Ideal.isZIdeal_iff]
  intro f h hf hmax
  rw [mem_continuousMap_primeZeroIdeal_iff] at hf ⊢
  obtain ⟨g, hgP, hfg⟩ := hf
  refine ⟨g, hgP, ContinuousMap.ext fun x ↦ ?_⟩
  rw [ContinuousMap.mul_apply, ContinuousMap.zero_apply]
  rcases eq_or_ne (g x) 0 with hgx | hgx
  · rw [hgx, mul_zero]
  · have hfgx : f x * g x = 0 := DFunLike.congr_fun hfg x
    have hfx : f x = 0 := (mul_eq_zero.mp hfgx).resolve_right hgx
    let ev : C(X, ℝ) →+* ℝ :=
      { toFun := fun φ ↦ φ x
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have hev_surj : Function.Surjective ev := fun r ↦ ⟨ContinuousMap.const X r, rfl⟩
    have hker_max : (RingHom.ker ev).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective ev hev_surj
    have hf_ker : f ∈ RingHom.ker ev := hfx
    have hh_ker : h ∈ RingHom.ker ev := hmax hker_max hf_ker
    have hhx : h x = 0 := hh_ker
    rw [hhx, zero_mul]

/-- In any semisimple commutative semiring `S`, the zero ideal `(⊥ : Ideal S)` is a $z$-ideal. -/
theorem bot_isZIdeal_of_isSemisimple {S : Type*} [CommSemiring S] (hS : IsSemisimple S) :
    (⊥ : Ideal S).IsZIdeal := by
  rw [isSemisimple_iff] at hS
  exact hS ▸ isZIdeal_jacobsonRadical

/-- Every minimal prime ideal of a commutative semiring `S` whose zero ideal is a $z$-ideal is a
$z$-ideal. -/
theorem minimalPrime_isZIdeal_of_bot_isZIdeal {S : Type*} [CommSemiring S]
    (hbot : (⊥ : Ideal S).IsZIdeal) {P : Ideal S} (hP : P ∈ minimalPrimes S) :
    P.IsZIdeal :=
  isZIdeal_of_mem_minimalPrimes hbot hP

/-- Every minimal prime ideal of a semisimple commutative semiring `S` is a $z$-ideal. -/
theorem minimalPrime_isZIdeal_of_isSemisimple {S : Type*} [CommSemiring S]
    (hS : IsSemisimple S) {P : Ideal S} (hP : P ∈ minimalPrimes S) :
    P.IsZIdeal :=
  minimalPrime_isZIdeal_of_bot_isZIdeal (bot_isZIdeal_of_isSemisimple hS) hP

/-- If `A` is a $z$-ideal and `B` is an ideal of a commutative semiring `S`, then the colon ideal
`A.colon (B : Set S)` is a $z$-ideal. -/
theorem colon_isZIdeal {S : Type*} [CommSemiring S] {A : Ideal S} (hA : A.IsZIdeal)
    (B : Ideal S) : (A.colon (B : Set S)).IsZIdeal :=
  hA.colon_set (B : Set S)

/-- Iterated colon ideals, products in the denominator, intersections in the numerator, and
indexed sums in the denominator preserve $z$-ideals. -/
theorem colon_operations_isZIdeal {S : Type*} [CommSemiring S] {ι κ : Sort*}
    {A : Ideal S} (hA : A.IsZIdeal) (B C : Ideal S)
    {A_fam : κ → Ideal S} (hAfam : ∀ j, (A_fam j).IsZIdeal) (B_fam : ι → Ideal S) :
    (A.colon (B : Set S)).IsZIdeal ∧
      ((A.colon (B : Set S)).colon (C : Set S)).IsZIdeal ∧
      (A.colon ((B * C : Ideal S) : Set S)).IsZIdeal ∧
      ((A.colon (C : Set S)).colon (B : Set S)).IsZIdeal ∧
      ((⨅ j, A_fam j).colon (B : Set S)).IsZIdeal ∧
      (⨅ j, (A_fam j).colon (B : Set S)).IsZIdeal ∧
      (A.colon ((⨆ i, B_fam i : Ideal S) : Set S)).IsZIdeal ∧
      (⨅ i, A.colon (B_fam i : Set S)).IsZIdeal :=
  ⟨colon_isZIdeal hA B,
    colon_isZIdeal (colon_isZIdeal hA B) C,
    colon_isZIdeal hA (B * C),
    colon_isZIdeal (colon_isZIdeal hA C) B,
    colon_isZIdeal (isZIdeal_iInf hAfam) B,
    isZIdeal_iInf fun j ↦ colon_isZIdeal (hAfam j) B,
    colon_isZIdeal hA (⨆ i, B_fam i),
    isZIdeal_iInf fun i ↦ colon_isZIdeal hA (B_fam i)⟩

end ExamplesAndColon

/-! ### 4. $z$-Closure Calculus and Additive Closure Equivalences -/

section ZClosureCalculus

variable {S : Type*} [CommSemiring S]

/-- `A.zClosure` is the least $z$-ideal of `S` containing `A`. -/
theorem zClosure_isLeast (A : Ideal S) :
    IsLeast { Z : Ideal S | Z.IsZIdeal ∧ A ≤ Z } A.zClosure :=
  ⟨⟨Ideal.zClosure_isZIdeal A, Ideal.le_zClosure A⟩,
    fun _ ⟨hZ, hAZ⟩ ↦ (Ideal.zClosure_le_iff hZ).mpr hAZ⟩

/-- The $z$-closure of the improper ideal `⊤` is `⊤`. -/
theorem zClosure_top : (⊤ : Ideal S).zClosure = ⊤ :=
  Ideal.zClosure_top

/-- In a semisimple commutative semiring `S`, the $z$-closure of `⊥` is `⊥`. -/
theorem zClosure_bot_of_isSemisimple (hS : IsSemisimple S) :
    (⊥ : Ideal S).zClosure = ⊥ :=
  (bot_isZIdeal_of_isSemisimple hS).zClosure_eq

/-- $z$-closure is idempotent: `A.zClosure.zClosure = A.zClosure`. -/
theorem zClosure_idem (A : Ideal S) : A.zClosure.zClosure = A.zClosure :=
  Ideal.zClosure_idem A

/-- $z$-closure is monotone: `A ≤ B → A.zClosure ≤ B.zClosure`. -/
theorem zClosure_mono {A B : Ideal S} (h : A ≤ B) : A.zClosure ≤ B.zClosure :=
  Ideal.zClosure_mono h

/-- Both `A.zClosure` and `B.zClosure` are contained in `(A ⊔ B).zClosure`. -/
theorem zClosure_le_zClosure_sup (A B : Ideal S) :
    A.zClosure ≤ (A ⊔ B).zClosure ∧ B.zClosure ≤ (A ⊔ B).zClosure :=
  ⟨Ideal.zClosure_mono le_sup_left, Ideal.zClosure_mono le_sup_right⟩

/-- `(A ⊔ B).zClosure = (A.zClosure ⊔ B.zClosure).zClosure`. -/
theorem zClosure_sup_eq (A B : Ideal S) :
    (A ⊔ B).zClosure = (A.zClosure ⊔ B.zClosure).zClosure :=
  le_antisymm
    (Ideal.zClosure_mono
      (sup_le ((Ideal.le_zClosure A).trans le_sup_left) ((Ideal.le_zClosure B).trans le_sup_right)))
    ((Ideal.zClosure_le_iff (Ideal.zClosure_isZIdeal (A ⊔ B))).mpr
      (sup_le (Ideal.zClosure_mono le_sup_left) (Ideal.zClosure_mono le_sup_right)))

/-- An ideal `A` is a $z$-ideal if and only if `A = A.zClosure`. -/
theorem isZIdeal_iff_eq_zClosure (A : Ideal S) : A.IsZIdeal ↔ A = A.zClosure :=
  Ideal.zClosure_eq_self_iff.symm.trans eq_comm

/-- The radical `A.radical` of an ideal `A` is contained in `A.zClosure`. -/
theorem radical_le_zClosure (A : Ideal S) : A.radical ≤ A.zClosure :=
  (Ideal.radical_mono (Ideal.le_zClosure A)).trans (Ideal.zClosure_isZIdeal A).isRadical.radical.le

/-- Taking the $z$-closure of `A.radical` yields `A.zClosure`. -/
theorem zClosure_radical (A : Ideal S) : A.radical.zClosure = A.zClosure :=
  le_antisymm
    ((Ideal.zClosure_le_iff (Ideal.zClosure_isZIdeal A)).mpr (radical_le_zClosure A))
    (Ideal.zClosure_mono Ideal.le_radical)

/-- If `A` is a $z$-ideal, then `A.radical.zClosure = A`. -/
theorem zClosure_radical_of_isZIdeal {A : Ideal S} (hA : A.IsZIdeal) :
    A.radical.zClosure = A := by
  rw [zClosure_radical, hA.zClosure_eq]

/-- The radical of `A.zClosure` equals the $z$-closure of `A.radical`. -/
theorem radical_zClosure (A : Ideal S) : A.zClosure.radical = A.radical.zClosure := by
  rw [(Ideal.zClosure_isZIdeal A).isRadical.radical, zClosure_radical]

/-- `(A * B).zClosure = (A ⊓ B).zClosure` and `(A ⊓ B).zClosure = A.zClosure ⊓ B.zClosure`. -/
theorem zClosure_mul_eq_zClosure_inf (A B : Ideal S) :
    (A * B).zClosure = (A ⊓ B).zClosure ∧ (A ⊓ B).zClosure = A.zClosure ⊓ B.zClosure := by
  refine ⟨le_antisymm (Ideal.zClosure_mono Ideal.mul_le_inf) ?_, Ideal.zClosure_inf A B⟩
  rw [Ideal.zClosure_inf]
  intro x hx
  have hsq : x ^ 2 ∈ (A * B).zClosure := by
    rw [pow_two]
    exact Ideal.zClosure_mul_zClosure_le A B (Ideal.mul_mem_mul hx.1 hx.2)
  exact (Ideal.zClosure_isZIdeal (A * B)).isRadical ⟨2, hsq⟩

/-- `(A * B).zClosure = (A * B.zClosure).zClosure` and
`(A * B.zClosure).zClosure = (A.zClosure * B.zClosure).zClosure`. -/
theorem zClosure_mul_zClosure_right (A B : Ideal S) :
    (A * B).zClosure = (A * B.zClosure).zClosure ∧
      (A * B.zClosure).zClosure = (A.zClosure * B.zClosure).zClosure := by
  have h1 : (A * B).zClosure ≤ (A * B.zClosure).zClosure :=
    Ideal.zClosure_mono (Ideal.mul_mono_right (Ideal.le_zClosure B))
  have h2 : (A * B.zClosure).zClosure ≤ (A.zClosure * B.zClosure).zClosure :=
    Ideal.zClosure_mono (Ideal.mul_mono_left (Ideal.le_zClosure A))
  have h3 : (A.zClosure * B.zClosure).zClosure = (A * B).zClosure :=
    Ideal.zClosure_zClosure_mul_zClosure A B
  exact ⟨le_antisymm h1 (h2.trans h3.le), le_antisymm h2 (h3.le.trans h1)⟩

/-- For every positive integer `n`, `(A ^ n).zClosure = A.zClosure`. -/
theorem zClosure_pow (A : Ideal S) : ∀ n : ℕ, 0 < n → (A ^ n).zClosure = A.zClosure := by
  intro n hn
  refine le_antisymm (Ideal.zClosure_mono (Ideal.pow_le_self hn.ne'))
    ((Ideal.zClosure_le_iff (Ideal.zClosure_isZIdeal (A ^ n))).mpr fun x hx ↦ ?_)
  exact (Ideal.zClosure_isZIdeal (A ^ n)).isRadical
    ⟨n, Ideal.le_zClosure (A ^ n) (Ideal.pow_mem_pow hx n)⟩

end ZClosureCalculus

section ZClosureBZI

/-- In a bzi-semiring `S`, $z$-closure commutes with ideal multiplication:
`(A * B).zClosure = A.zClosure * B.zClosure`. -/
theorem zClosure_mul_of_isBZISemiring (S : Type*) [CommSemiring S] [Ring.IsBZISemiring S]
    (A B : Ideal S) :
    (A * B).zClosure = A.zClosure * B.zClosure := by
  rw [(zClosure_mul_eq_zClosure_inf A B).1, (zClosure_mul_eq_zClosure_inf A B).2]
  exact (Ring.IsBZISemiring.mul_eq_inf_of_isZIdeal
    (Ideal.zClosure_isZIdeal A) (Ideal.zClosure_isZIdeal B)).symm

end ZClosureBZI

section ZClosureCalculusHelpers

variable {S : Type*} [CommSemiring S]

private lemma isZIdeal_biSup_finset {ι : Type*} (A : ι → Ideal S)
    (hsup : ∀ I J : Ideal S, I.IsZIdeal → J.IsZIdeal → (I ⊔ J).IsZIdeal)
    (hA : ∀ i, (A i).IsZIdeal) :
    ∀ s : Finset ι, s.Nonempty → (⨆ i ∈ s, A i).IsZIdeal := by
  classical
  intro s hs
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rw [Finset.iSup_insert]
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simp only [Finset.notMem_empty, iSup_false, iSup_bot, sup_bot_eq]
      exact hA a
    · exact hsup (A a) (⨆ x ∈ s, A x) (hA a) (ih hs')

end ZClosureCalculusHelpers

section AdditiveClosure

/-- Four-way equivalence for additive closure of $z$-ideals: closure under binary sums,
commutativity of $z$-closure with binary sums, closure under arbitrary nonempty indexed sums, and
commutativity of $z$-closure with arbitrary nonempty indexed sums. -/
theorem zIdeal_add_closed_tfae.{u} (S : Type*) [CommSemiring S] :
    List.TFAE
      [ ∀ A B : Ideal S, A.IsZIdeal → B.IsZIdeal → (A ⊔ B).IsZIdeal,
        ∀ A B : Ideal S, (A ⊔ B).zClosure = A.zClosure ⊔ B.zClosure,
        ∀ {ι : Type u} [Nonempty ι] (A : ι → Ideal S),
          (∀ i, (A i).IsZIdeal) → (⨆ i, A i).IsZIdeal,
        ∀ {ι : Type u} [Nonempty ι] (A : ι → Ideal S),
          (⨆ i, A i).zClosure = ⨆ i, (A i).zClosure ] := by
  classical
  tfae_have 1 → 3 := fun h1 {ι : Type u} hne A hA ↦ by
    obtain ⟨i₀⟩ := hne
    rw [Ideal.isZIdeal_iff]
    intro x y hx hmax
    obtain ⟨s, hxs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hx
    let s' : Finset ι := insert i₀ s
    have hle : (⨆ i ∈ s, A i) ≤ ⨆ i ∈ s', A i :=
      iSup₂_le fun i hi ↦ le_iSup_of_le i (le_iSup_of_le (Finset.subset_insert i₀ s hi) le_rfl)
    have hxs' : x ∈ ⨆ i ∈ s', A i := hle hxs
    have hy' : y ∈ ⨆ i ∈ s', A i :=
      isZIdeal_biSup_finset A h1 hA s' (Finset.insert_nonempty i₀ s) hxs' hmax
    exact iSup_le (fun i ↦ iSup_le fun _ ↦ le_iSup A i) hy'
  tfae_have 3 → 4 := fun h3 {ι : Type u} hne A ↦ by
    refine le_antisymm ?_ (iSup_le fun i ↦ Ideal.zClosure_mono (le_iSup A i))
    have hZ : (⨆ i, (A i).zClosure).IsZIdeal :=
      h3 (fun i ↦ (A i).zClosure) (fun i ↦ Ideal.zClosure_isZIdeal (A i))
    exact (Ideal.zClosure_le_iff hZ).mpr (iSup_mono fun i ↦ Ideal.le_zClosure (A i))
  tfae_have 4 → 2 := fun h4 A B ↦ by
    let f : ULift.{u} Bool → Ideal S := fun b ↦ if b.down then A else B
    have hf1 : (⨆ b, f b) = A ⊔ B := by
      refine le_antisymm (iSup_le fun b ↦ ?_) (sup_le ?_ ?_)
      · cases b with
        | up b => cases b <;> simp [f]
      · exact le_iSup f ⟨true⟩
      · exact le_iSup f ⟨false⟩
    have hf2 : (⨆ b, (f b).zClosure) = A.zClosure ⊔ B.zClosure := by
      refine le_antisymm (iSup_le fun b ↦ ?_) (sup_le ?_ ?_)
      · cases b with
        | up b => cases b <;> simp [f]
      · exact le_iSup (fun b ↦ (f b).zClosure) ⟨true⟩
      · exact le_iSup (fun b ↦ (f b).zClosure) ⟨false⟩
    have hne : Nonempty (ULift.{u} Bool) := ⟨⟨true⟩⟩
    have heq := h4 f
    rwa [hf1, hf2] at heq
  tfae_have 2 → 1 := fun h2 A B hA hB ↦ by
    have heq : (A ⊔ B).zClosure = A ⊔ B := by
      rw [h2 A B, hA.zClosure_eq, hB.zClosure_eq]
    exact heq ▸ Ideal.zClosure_isZIdeal (A ⊔ B)
  tfae_finish

/-- Binary sum closure of $z$-ideals is equivalent to commutativity of $z$-closure with binary
sums. -/
theorem isZIdeal_sup_iff_zClosure_sup {S : Type*} [CommSemiring S] :
    (∀ A B : Ideal S, A.IsZIdeal → B.IsZIdeal → (A ⊔ B).IsZIdeal) ↔
      (∀ A B : Ideal S, (A ⊔ B).zClosure = A.zClosure ⊔ B.zClosure) :=
  (zIdeal_add_closed_tfae.{0} S).out 1 2

/-- Binary sum closure of $z$-ideals is equivalent to closure under arbitrary nonempty indexed
sums in universe `u`. -/
theorem isZIdeal_sup_iff_isZIdeal_iSup.{u} {S : Type*} [CommSemiring S] :
    (∀ A B : Ideal S, A.IsZIdeal → B.IsZIdeal → (A ⊔ B).IsZIdeal) ↔
      (∀ {ι : Type u} [Nonempty ι] (A : ι → Ideal S),
        (∀ i, (A i).IsZIdeal) → (⨆ i, A i).IsZIdeal) :=
  (zIdeal_add_closed_tfae.{u} S).out 1 3

/-- Binary sum closure of $z$-ideals is equivalent to commutativity of $z$-closure with
arbitrary nonempty indexed sums in universe `u`. -/
theorem isZIdeal_sup_iff_zClosure_iSup.{u} {S : Type*} [CommSemiring S] :
    (∀ A B : Ideal S, A.IsZIdeal → B.IsZIdeal → (A ⊔ B).IsZIdeal) ↔
      (∀ {ι : Type u} [Nonempty ι] (A : ι → Ideal S),
        (⨆ i, A i).zClosure = ⨆ i, (A i).zClosure) :=
  (zIdeal_add_closed_tfae.{u} S).out 1 4

/-- Commutativity of $z$-closure with binary sums is equivalent to commutativity of $z$-closure
with arbitrary nonempty indexed sums in universe `u`. -/
theorem zClosure_sup_iff_zClosure_iSup.{u} {S : Type*} [CommSemiring S] :
    (∀ A B : Ideal S, (A ⊔ B).zClosure = A.zClosure ⊔ B.zClosure) ↔
      (∀ {ι : Type u} [Nonempty ι] (A : ι → Ideal S),
        (⨆ i, A i).zClosure = ⨆ i, (A i).zClosure) :=
  (zIdeal_add_closed_tfae.{u} S).out 2 4

/-- Closure of $z$-ideals under arbitrary nonempty indexed sums is equivalent to commutativity of
$z$-closure with arbitrary nonempty indexed sums in universe `u`. -/
theorem isZIdeal_iSup_iff_zClosure_iSup.{u} {S : Type*} [CommSemiring S] :
    (∀ {ι : Type u} [Nonempty ι] (A : ι → Ideal S),
      (∀ i, (A i).IsZIdeal) → (⨆ i, A i).IsZIdeal) ↔
      (∀ {ι : Type u} [Nonempty ι] (A : ι → Ideal S),
        (⨆ i, A i).zClosure = ⨆ i, (A i).zClosure) :=
  (zIdeal_add_closed_tfae.{u} S).out 3 4

/-- Closure of $z$-ideals under arbitrary nonempty indexed sums is universe-invariant. -/
theorem isZIdeal_iSup_universe_iff.{u, v} {S : Type*} [CommSemiring S] :
    (∀ {ι : Type u} [Nonempty ι] (A : ι → Ideal S),
      (∀ i, (A i).IsZIdeal) → (⨆ i, A i).IsZIdeal) ↔
      (∀ {κ : Type v} [Nonempty κ] (B : κ → Ideal S),
        (∀ j, (B j).IsZIdeal) → (⨆ j, B j).IsZIdeal) :=
  (isZIdeal_sup_iff_isZIdeal_iSup.{u}).symm.trans isZIdeal_sup_iff_isZIdeal_iSup.{v}

/-- Commutativity of $z$-closure with arbitrary nonempty indexed sums is universe-invariant. -/
theorem zClosure_iSup_universe_iff.{u, v} {S : Type*} [CommSemiring S] :
    (∀ {ι : Type u} [Nonempty ι] (A : ι → Ideal S),
      (⨆ i, A i).zClosure = ⨆ i, (A i).zClosure) ↔
      (∀ {κ : Type v} [Nonempty κ] (B : κ → Ideal S),
        (⨆ j, B j).zClosure = ⨆ j, (B j).zClosure) :=
  (isZIdeal_sup_iff_zClosure_iSup.{u}).symm.trans isZIdeal_sup_iff_zClosure_iSup.{v}

/-- If binary sums of $z$-ideals of `S` are $z$-ideals, then any nonempty indexed sum of
$z$-ideals of `S` is a $z$-ideal. -/
theorem isZIdeal_iSup_of_isZIdeal_sup {S : Type*} [CommSemiring S]
    (hsup : ∀ A B : Ideal S, A.IsZIdeal → B.IsZIdeal → (A ⊔ B).IsZIdeal)
    {ι : Type*} [Nonempty ι] (A : ι → Ideal S) (hA : ∀ i, (A i).IsZIdeal) :
    (⨆ i, A i).IsZIdeal :=
  isZIdeal_sup_iff_isZIdeal_iSup.mp hsup A hA

/-- If $z$-closure commutes with binary sums in `S`, then $z$-closure commutes with any nonempty
indexed sum in `S`. -/
theorem zClosure_iSup_of_zClosure_sup {S : Type*} [CommSemiring S]
    (hsup : ∀ A B : Ideal S, (A ⊔ B).zClosure = A.zClosure ⊔ B.zClosure)
    {ι : Type*} [Nonempty ι] (A : ι → Ideal S) :
    (⨆ i, A i).zClosure = ⨆ i, (A i).zClosure :=
  zClosure_sup_iff_zClosure_iSup.mp hsup A

end AdditiveClosure

/-! ### 5. Source Discrepancy Counterexamples -/

section ErrataCounterexamples

/-- Counterexample to the un-repaired unit-interval claim: over the one-point space `Unit`,
the zero ideal `⊥` of `C(Unit, UnitIntervalSemiring)` is prime, yet `unitIntervalPrimeZeroIdeal ⊥`
is not a `z`-ideal under the maximal-ideal intersection definition because
`C(Unit, UnitIntervalSemiring)` has a unique maximal ideal strictly above `⊥`. -/
theorem unitIntervalPrimeZeroIdeal_not_isZIdeal_unit :
    ∃ (P : Ideal C(Unit, UnitIntervalSemiring)) (_ : P.IsPrime),
      ¬ (unitIntervalPrimeZeroIdeal P).IsZIdeal := by
  have hP : (⊥ : Ideal C(Unit, UnitIntervalSemiring)).IsPrime := by
    refine ⟨?_, fun {f g} hfg ↦ ?_⟩
    · intro htop
      have h1 : (1 : C(Unit, UnitIntervalSemiring)) ∈
          (⊥ : Ideal C(Unit, UnitIntervalSemiring)) :=
        htop ▸ Submodule.mem_top
      have h10 : ((1 : C(Unit, UnitIntervalSemiring)) ()).1 =
          ((0 : C(Unit, UnitIntervalSemiring)) ()).1 :=
        congrArg (fun φ : C(Unit, UnitIntervalSemiring) ↦ (φ ()).1) (Ideal.mem_bot.mp h1)
      norm_num at h10
    · have hfg0 : (f ()).1 * (g ()).1 = 0 :=
        congrArg (fun φ : C(Unit, UnitIntervalSemiring) ↦ (φ ()).1) (Ideal.mem_bot.mp hfg)
      rcases mul_eq_zero.mp hfg0 with hf0 | hg0
      · exact Or.inl (Ideal.mem_bot.mpr (ContinuousMap.ext fun () ↦ UnitIntervalSemiring.ext hf0))
      · exact Or.inr (Ideal.mem_bot.mpr (ContinuousMap.ext fun () ↦ UnitIntervalSemiring.ext hg0))
  refine ⟨⊥, hP, ?_⟩
  let M : Ideal C(Unit, UnitIntervalSemiring) :=
    { carrier := { f : C(Unit, UnitIntervalSemiring) | (f ()).1 < 1 }
      zero_mem' := by change (0 : ℝ) < 1; norm_num
      add_mem' := fun {f₁ f₂} hf₁ hf₂ ↦ by
        change max (f₁ ()).1 (f₂ ()).1 < 1
        exact max_lt hf₁ hf₂
      smul_mem' := fun c {f} hf ↦ by
        change (c ()).1 * (f ()).1 < 1
        exact (mul_le_of_le_one_left (f ()).2.1 (c ()).2.2).trans_lt hf }
  have hM_max : M.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 ↦ lt_irrefl (1 : ℝ) h1, fun J f hMJ hfM hfJ ↦ ?_⟩
    have hf_ge : (1 : ℝ) ≤ (f ()).1 := not_lt.mp hfM
    have hf_eq : f = 1 :=
      ContinuousMap.ext fun () ↦ UnitIntervalSemiring.ext (le_antisymm (f ()).2.2 hf_ge)
    exact hf_eq ▸ hfJ
  have hM_uniq : ∀ N : Ideal C(Unit, UnitIntervalSemiring), N.IsMaximal → N = M := by
    intro N hN
    have hNM : N ≤ M := fun f hfN ↦ by
      by_contra hfM
      have hf_eq : f = 1 :=
        ContinuousMap.ext fun () ↦
          UnitIntervalSemiring.ext (le_antisymm (f ()).2.2 (not_lt.mp hfM))
      exact hN.ne_top (N.eq_top_of_isUnit_mem (hf_eq ▸ hfN) isUnit_one)
    exact hN.eq_of_le hM_max.ne_top hNM
  have hO_lt : unitIntervalPrimeZeroIdeal (⊥ : Ideal C(Unit, UnitIntervalSemiring)) < M := by
    refine lt_of_le_of_ne (fun f hf ↦ ?_) fun hEq ↦ ?_
    · rw [mem_unitIntervalPrimeZeroIdeal_iff] at hf
      obtain ⟨g, hg_bot, hfg⟩ := hf
      have hfg0 : (f ()).1 * (g ()).1 = 0 :=
        congrArg Subtype.val (DFunLike.congr_fun hfg ())
      rcases mul_eq_zero.mp hfg0 with hf0 | hg0
      · change (f ()).1 < 1
        linarith
      · exact False.elim (hg_bot (Ideal.mem_bot.mpr
          (ContinuousMap.ext fun () ↦ UnitIntervalSemiring.ext hg0)))
    · let half : C(Unit, UnitIntervalSemiring) :=
        ContinuousMap.const Unit ⟨1 / 2, by norm_num, by norm_num⟩
      have hhalf_M : half ∈ M := by change (1 / 2 : ℝ) < 1; norm_num
      rw [← hEq, mem_unitIntervalPrimeZeroIdeal_iff] at hhalf_M
      obtain ⟨g, hg_bot, hhg⟩ := hhalf_M
      have hg0 : g = 0 := by
        refine ContinuousMap.ext fun () ↦ UnitIntervalSemiring.ext ?_
        have hmul : (1 / 2 : ℝ) * (g ()).1 = 0 :=
          congrArg Subtype.val (DFunLike.congr_fun hhg ())
        change (g ()).1 = 0
        linarith
      exact hg_bot (Ideal.mem_bot.mpr hg0)
  exact not_isZIdeal_of_lt_unique_maximal hM_max hM_uniq hO_lt

private lemma two_span_isPrime : (Ideal.span {(2 : ℤ)}).IsPrime := by
  refine ⟨fun h ↦ ?_, fun {a b} hab ↦ ?_⟩
  · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (h ▸ Submodule.mem_top : (1 : ℤ) ∈ _)
    omega
  · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hab
    rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    rcases Int.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact Or.inl ⟨m, by ring⟩
    · rcases Int.even_or_odd b with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · exact Or.inr ⟨n, by ring⟩
      · have hprod : (2 * m + 1) * (2 * n + 1) = 2 * (2 * m * n + m + n) + 1 := by ring
        omega

private theorem localizationAtTwo_bot_not_isZIdeal :
    ¬ (⊥ : Ideal (@Localization.AtPrime ℤ _ (Ideal.span {(2 : ℤ)}) two_span_isPrime)).IsZIdeal := by
  have : (Ideal.span {(2 : ℤ)}).IsPrime := two_span_isPrime
  let R := Localization.AtPrime (Ideal.span {(2 : ℤ)})
  have hM_max : (IsLocalRing.maximalIdeal R).IsMaximal :=
    IsLocalRing.maximalIdeal.isMaximal R
  have hM_uniq : ∀ N : Ideal R, N.IsMaximal → N = IsLocalRing.maximalIdeal R :=
    fun N hN ↦ IsLocalRing.eq_maximalIdeal hN
  have hlt : (⊥ : Ideal R) < IsLocalRing.maximalIdeal R := by
    refine bot_lt_iff_ne_bot.mpr fun hbot ↦ ?_
    have h2_mem : algebraMap ℤ R 2 ∈ IsLocalRing.maximalIdeal R :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff R (Ideal.span {(2 : ℤ)}) 2).mpr
        (Ideal.subset_span (Set.mem_singleton (2 : ℤ)))
    have h2_bot : algebraMap ℤ R 2 ∈ (⊥ : Ideal R) := hbot ▸ h2_mem
    rw [Ideal.mem_bot] at h2_bot
    have hinj : Function.Injective (algebraMap ℤ R) :=
      IsLocalization.injective R (Ideal.span {(2 : ℤ)}).primeCompl_le_nonZeroDivisors
    have h20 : (2 : ℤ) = 0 := hinj (h2_bot.trans (map_zero _).symm)
    omega
  exact not_isZIdeal_of_lt_unique_maximal hM_max hM_uniq hlt

/-- Counterexample to the un-repaired minimal-prime claim: in the local domain
$\mathbb{Z}_{(2)}$, the zero ideal `⊥` is a minimal prime ideal that is not a `z`-ideal. -/
theorem localizationAtTwo_bot_minimalPrime_not_isZIdeal :
    ∃ (R : Type) (_ : CommRing R),
      (⊥ : Ideal R) ∈ minimalPrimes R ∧ ¬ (⊥ : Ideal R).IsZIdeal := by
  have : (Ideal.span {(2 : ℤ)}).IsPrime := two_span_isPrime
  let R := Localization.AtPrime (Ideal.span {(2 : ℤ)})
  have : IsDomain R :=
    IsLocalization.isDomain_localization (Ideal.span {(2 : ℤ)}).primeCompl_le_nonZeroDivisors
  exact ⟨R, inferInstance,
    (IsDomain.minimalPrimes_eq_singleton_bot R).symm ▸ Set.mem_singleton ⊥,
    localizationAtTwo_bot_not_isZIdeal⟩

/-- Counterexample showing that nonempty index assumption is necessary in the indexed-sum
characterization of additive $z$-ideal closure: in $\mathbb{Z}_{(2)}$, binary sums of $z$-ideals
are $z$-ideals, yet the empty indexed sum `⨆ i : Empty, A i` (which equals `⊥`) fails to be a
$z$-ideal. -/
theorem localizationAtTwo_empty_iSup_not_isZIdeal :
    ∃ (R : Type) (_ : CommRing R),
      (∀ A B : Ideal R, A.IsZIdeal → B.IsZIdeal → (A ⊔ B).IsZIdeal) ∧
        ¬ (⨆ i : Empty, (Empty.elim i : Ideal R)).IsZIdeal := by
  have : (Ideal.span {(2 : ℤ)}).IsPrime := two_span_isPrime
  let R := Localization.AtPrime (Ideal.span {(2 : ℤ)})
  have hM_max : (IsLocalRing.maximalIdeal R).IsMaximal :=
    IsLocalRing.maximalIdeal.isMaximal R
  have hM_uniq : ∀ N : Ideal R, N.IsMaximal → N = IsLocalRing.maximalIdeal R :=
    fun N hN ↦ IsLocalRing.eq_maximalIdeal hN
  have h_only : ∀ I : Ideal R, I.IsZIdeal → I = IsLocalRing.maximalIdeal R ∨ I = ⊤ := by
    intro I hI
    rcases eq_or_ne I ⊤ with rfl | hne
    · exact Or.inr rfl
    · obtain ⟨M, hM, hIM⟩ := I.exists_le_maximal hne
      rw [hM_uniq M hM] at hIM
      rcases eq_or_lt_of_le hIM with rfl | hlt
      · exact Or.inl rfl
      · exact absurd hI (not_isZIdeal_of_lt_unique_maximal hM_max hM_uniq hlt)
  refine ⟨R, inferInstance, fun A B hA hB ↦ ?_, ?_⟩
  · rcases h_only A hA with rfl | rfl <;> rcases h_only B hB with rfl | rfl
    · simpa using hM_max.isZIdeal
    · simpa using Ideal.IsZIdeal.top
    · simpa using Ideal.IsZIdeal.top
    · simpa using Ideal.IsZIdeal.top
  · have hemp : (⨆ i : Empty, (Empty.elim i : Ideal R)) = ⊥ := by simp
    rw [hemp]
    exact localizationAtTwo_bot_not_isZIdeal

end ErrataCounterexamples

end Papers.arxiv_2410_09052
