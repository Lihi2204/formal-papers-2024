module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Robert Christian Subroto, "Wedderburn decomposition of commutative semisimple group algebras using
the Combinatorial Nullstellensatz", arXiv:2406.11436 (v1), https://arxiv.org/abs/2406.11436.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2406_11436/README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Nullstellensatz
public import Papers.arxiv_2406_11436.Semisimplicity

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Combinatorial Nullstellensatz, Vanishing Sets, and Split Wedderburn Decomposition

This module formalizes the Combinatorial Nullstellensatz over fields, the vanishing set
$\mathcal{V}(\mathfrak{a}_{\vec{m}}) = \mu_{m_0} \times \cdots \times \mu_{m_{n-1}}$ of a
cyclotomic ideal in $\overline{k}^n$, and the split Wedderburn $k$-algebra isomorphism
$\mathcal{C}_{\vec{m}/k} \simeq_{\mathrm{Alg}[k]} (\mathcal{V}(\mathfrak{a}_{\vec{m}}) \to k)$
when $\mu_{m_i} \subseteq k$ for all $i$.

## Main declarations

- `Papers.arxiv_2406_11436.exists_sum_mul_prod_X_sub_C`: the Combinatorial Nullstellensatz over
  fields (recording finite grids `S : Fin n → Finset k` and both the product and truncated-degree
  bounds).
- `Papers.arxiv_2406_11436.CirculantRing.muSet`,
  `Papers.arxiv_2406_11436.CirculantRing.vanishingSet`,
  `Papers.arxiv_2406_11436.CirculantRing.vanishingSet_eq_pi_muSet`,
  `Papers.arxiv_2406_11436.CirculantRing.natCard_vanishingSet`: $m$-th roots of unity in
  $\overline{k}$ and the product characterization and cardinality of
  $\mathcal{V}(\mathfrak{a}_{\vec{m}})$.
- `Papers.arxiv_2406_11436.CirculantRing.generalSplitWedderburnEquiv`,
  `Papers.arxiv_2406_11436.CirculantRing.splitWedderburnEquiv`,
  `Papers.arxiv_2406_11436.CirculantRing.splitWedderburn_zmod_five_four_two`: explicit
  split Wedderburn $k$-algebra isomorphism and concrete benchmark over $\mathbb{F}_5$ with
  $\vec{m} = (4, 2)$.

## Source correspondence

- `CiA_paper4_v1.tex` (`arXiv:2406.11436v1`, lines 447–517):
  - Section 3.1, Theorem 3.2 (`\label{THM:CombNullSatz}`, lines 455–464):
    `exists_sum_mul_prod_X_sub_C`.
  - Section 3.1, Lemma 3.3 (unlabelled, lines 469–479):
    `CirculantRing.muSet`, `CirculantRing.muSet_def`, `CirculantRing.mem_muSet_iff`,
    `CirculantRing.muSet_eq_rootSet`, `CirculantRing.finite_muSet`,
    `CirculantRing.natCard_muSet_eq`, `CirculantRing.vanishingSet`,
    `CirculantRing.vanishingSet_def`, `CirculantRing.mem_vanishingSet_iff`,
    `CirculantRing.vanishingSet_eq_pi_muSet`, `CirculantRing.coord_mem_muSet`,
    `CirculantRing.vanishingSet_apply_pow`, `CirculantRing.finite_vanishingSet`,
    `CirculantRing.natCard_vanishingSet_of_forall_ne_zero`,
    `CirculantRing.natCard_vanishingSet`, `CirculantRing.natCard_vanishingSet_of_coprime`,
    `CirculantRing.instFiniteVanishingSet`.
  - Section 3.1, Theorem 3.4 (`\label{THM:decom_prelude}`, lines 482–517):
    `CirculantRing.generalSplitWedderburnEquiv`,
    `CirculantRing.algebraMap_generalSplitWedderburnEquiv_mk`,
    `CirculantRing.splitWedderburnEquiv`, `CirculantRing.splitWedderburnEquiv_def`,
    `CirculantRing.algebraMap_splitWedderburnEquiv_apply`,
    `CirculantRing.algebraMap_splitWedderburnEquiv_mk`,
    `CirculantRing.splitWedderburn_zmod_five_four_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_11436

/-! ### Combinatorial Nullstellensatz -/

section CombinatorialNullstellensatz

open MvPolynomial

private lemma prod_X_sub_C_ne_zero {k : Type*} [Field k] {n : ℕ} (i : Fin n) (S : Finset k) :
    (∏ s ∈ S, (X i - C s : MvPolynomial (Fin n) k)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun s _ hzero ↦ ?_
  have h1 := congrArg (eval fun _ : Fin n ↦ s + 1) hzero
  simp at h1

/-- **Combinatorial Nullstellensatz**: if $f \in k[X_0, \dots, X_{n-1}]$ over a field `k` vanishes
on $\prod_{i=0}^{n-1} S_i$ for nonempty finite subsets $S_i \subseteq k$, then
$f = \sum_{i=0}^{n-1} h_i \prod_{s \in S_i} (X_i - s)$ for polynomials $h_i$ satisfying both
$(h_i g_i).\mathrm{totalDegree} \le f.\mathrm{totalDegree}$ and
$h_i.\mathrm{totalDegree} \le f.\mathrm{totalDegree} - g_i.\mathrm{totalDegree}$, where
$g_i = \prod_{s \in S_i} (X_i - s)$. -/
theorem exists_sum_mul_prod_X_sub_C {k : Type*} [Field k] {n : ℕ}
    (f : MvPolynomial (Fin n) k) (S : Fin n → Finset k) (hS : ∀ i : Fin n, (S i).Nonempty)
    (heval : ∀ x : Fin n → k, (∀ i : Fin n, x i ∈ S i) → eval x f = 0) :
    ∃ h : Fin n → MvPolynomial (Fin n) k,
      (∀ i : Fin n, (h i * ∏ s ∈ S i, (X i - C s)).totalDegree ≤ f.totalDegree) ∧
      (∀ i : Fin n, (h i).totalDegree ≤
        f.totalDegree - (∏ s ∈ S i, (X i - C s) : MvPolynomial (Fin n) k).totalDegree) ∧
      f = ∑ i : Fin n, h i * ∏ s ∈ S i, (X i - C s) := by
  obtain ⟨h₀, hdeg, hf⟩ := combinatorial_nullstellensatz_exists_linearCombination S hS f heval
  refine ⟨fun i ↦ h₀ i, fun i ↦ by rw [mul_comm]; exact hdeg i, fun i ↦ ?_, ?_⟩
  · by_cases hzero : h₀ i = 0
    · simp [hzero]
    · refine Nat.le_sub_of_add_le ?_
      rw [← totalDegree_mul_of_isDomain hzero (prod_X_sub_C_ne_zero i (S i)), mul_comm]
      exact hdeg i
  · rw [hf, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl

end CombinatorialNullstellensatz

namespace CirculantRing

open Polynomial

/-! ### Roots of unity in the algebraic closure and vanishing sets -/

/-- The set $\mu_m \subseteq \overline{k}$ of $m$-th roots of unity in `AlgebraicClosure k`. -/
def muSet (k : Type*) [Field k] (m : ℕ) : Set (AlgebraicClosure k) :=
  {z : AlgebraicClosure k | z ^ m = 1}

/-- Definitional unfolding of `CirculantRing.muSet`. -/
theorem muSet_def (k : Type*) [Field k] (m : ℕ) :
    muSet k m = {z : AlgebraicClosure k | z ^ m = 1} := by rfl

/-- Membership characterization for `CirculantRing.muSet`. -/
@[simp, grind =]
theorem mem_muSet_iff {k : Type*} [Field k] {m : ℕ} {z : AlgebraicClosure k} :
    z ∈ muSet k m ↔ z ^ m = 1 := by rfl

/-- For $m > 0$, `CirculantRing.muSet k m` equals the root set of $X^m - 1 \in k[X]$ in
`AlgebraicClosure k`. -/
theorem muSet_eq_rootSet {k : Type*} [Field k] {m : ℕ} (hm : 0 < m) :
    muSet k m = (X ^ m - 1 : k[X]).rootSet (AlgebraicClosure k) := by
  ext z
  have hne : (X ^ m - 1 : k[X]) ≠ 0 := by simpa using X_pow_sub_C_ne_zero hm (1 : k)
  rw [mem_muSet_iff, mem_rootSet_of_ne hne]
  simp [sub_eq_zero]

/-- For $m > 0$, `CirculantRing.muSet k m` is finite. -/
theorem finite_muSet {k : Type*} [Field k] {m : ℕ} (hm : 0 < m) : (muSet k m).Finite := by
  rw [muSet_eq_rootSet hm]; exact Finset.finite_toSet _

/-- When $m > 0$ and $(m : k) \ne 0$, there are $m$ distinct $m$-th roots of unity in
`AlgebraicClosure k`. -/
theorem natCard_muSet_eq {k : Type*} [Field k] {m : ℕ} (hm : 0 < m) (hmk : (m : k) ≠ 0) :
    Nat.card (muSet k m) = m := by
  rw [muSet_eq_rootSet hm, Nat.card_eq_fintype_card,
    Polynomial.card_rootSet_eq_natDegree (X_pow_sub_one_separable_iff.mpr hmk)
      (IsAlgClosed.splits _)]
  simpa using natDegree_X_pow_sub_C (n := m) (a := (1 : k))

/-- The vanishing set $\mathcal{V}(\mathfrak{a}_{\vec{m}}) \subseteq \overline{k}^n$ of
`cyclotomicIdeal k m` in `AlgebraicClosure k`. -/
noncomputable def vanishingSet (k : Type*) [Field k] {n : ℕ} (m : Fin n → ℕ) :
    Set (Fin n → AlgebraicClosure k) :=
  MvPolynomial.zeroLocus (AlgebraicClosure k) (cyclotomicIdeal k m)

/-- Definitional unfolding of `CirculantRing.vanishingSet`. -/
theorem vanishingSet_def (k : Type*) [Field k] {n : ℕ} (m : Fin n → ℕ) :
    vanishingSet k m =
      MvPolynomial.zeroLocus (AlgebraicClosure k) (cyclotomicIdeal k m) := by rfl

/-- Membership characterization for `CirculantRing.vanishingSet`. -/
@[simp, grind =]
theorem mem_vanishingSet_iff {k : Type*} [Field k] {n : ℕ} {m : Fin n → ℕ}
    {x : Fin n → AlgebraicClosure k} :
    x ∈ vanishingSet k m ↔ ∀ p ∈ cyclotomicIdeal k m, MvPolynomial.aeval x p = 0 := by rfl

/-- The vanishing set $\mathcal{V}(\mathfrak{a}_{\vec{m}})$ equals
$\mu_{m_0} \times \cdots \times \mu_{m_{n-1}}$ in `AlgebraicClosure k`. -/
theorem vanishingSet_eq_pi_muSet (k : Type*) [Field k] {n : ℕ} (m : Fin n → ℕ) :
    vanishingSet k m = {x : Fin n → AlgebraicClosure k | ∀ i : Fin n, x i ∈ muSet k (m i)} := by
  rw [vanishingSet_def, cyclotomicIdeal_def, MvPolynomial.zeroLocus_span]
  ext x; simp [sub_eq_zero]

section VanishingSetProps

variable {k : Type*} [Field k] {n : ℕ} {m : Fin n → ℕ}

/-- Each coordinate $x_i$ of a point `x : vanishingSet k m` belongs to `muSet k (m i)`. -/
theorem coord_mem_muSet (x : vanishingSet k m) (i : Fin n) : x.1 i ∈ muSet k (m i) :=
  (Set.ext_iff.mp (vanishingSet_eq_pi_muSet k m) x.1).mp x.2 i

/-- Every coordinate of `x : vanishingSet k m` satisfies $x_i^{m_i} = 1$. -/
@[simp]
theorem vanishingSet_apply_pow (x : vanishingSet k m) (i : Fin n) : x.1 i ^ m i = 1 :=
  coord_mem_muSet x i

/-- When all parameters $m_i$ are positive, `CirculantRing.vanishingSet k m` is finite. -/
theorem finite_vanishingSet (hm : ∀ i : Fin n, 0 < m i) : (vanishingSet k m).Finite := by
  rw [vanishingSet_eq_pi_muSet]
  exact Set.Finite.pi' fun i ↦ finite_muSet (k := k) (hm i)

/-- When all $m_i > 0$ and $(m_i : k) \ne 0$, `Nat.card (vanishingSet k m) = ∏ i, m i`. -/
theorem natCard_vanishingSet_of_forall_ne_zero (hm : ∀ i : Fin n, 0 < m i)
    (hmk : ∀ i : Fin n, (m i : k) ≠ 0) :
    Nat.card (vanishingSet k m) = ∏ i : Fin n, m i := by
  let e : vanishingSet k m ≃ ∀ i : Fin n, muSet k (m i) :=
    { toFun := fun x i ↦ ⟨x.1 i, coord_mem_muSet x i⟩
      invFun := fun f ↦ ⟨fun i ↦ (f i).1, by
        rw [vanishingSet_eq_pi_muSet]; exact fun i ↦ (f i).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ ↦ natCard_muSet_eq (hm i) (hmk i)

/-- For a semisimple circulant ring with positive parameters $m_i$,
`Nat.card (vanishingSet k m) = ∏ i, m i`. -/
theorem natCard_vanishingSet (hm : ∀ i : Fin n, 0 < m i)
    [IsSemisimpleRing (CirculantRing k m)] :
    Nat.card (vanishingSet k m) = ∏ i : Fin n, m i :=
  natCard_vanishingSet_of_forall_ne_zero hm
    ((isSemisimpleRing_iff_forall_natCast_ne_zero hm).mp ‹_›)

/-- Over a field `k` of exponential characteristic `p`, if all $m_i > 0$ are coprime to `p`, then
`Nat.card (vanishingSet k m) = ∏ i, m i`. -/
theorem natCard_vanishingSet_of_coprime {p : ℕ} [ExpChar k p] (hm : ∀ i : Fin n, 0 < m i)
    (hcop : ∀ i : Fin n, (m i).Coprime p) :
    Nat.card (vanishingSet k m) = ∏ i : Fin n, m i := by
  have : IsSemisimpleRing (CirculantRing k m) :=
    (isSemisimpleRing_iff_forall_coprime_expChar hm).mpr hcop
  exact natCard_vanishingSet hm

end VanishingSetProps

/-- Typeclass instance witnessing finiteness of `CirculantRing.vanishingSet k m` when every `m i`
is nonzero. -/
instance instFiniteVanishingSet (k : Type*) [Field k] {n : ℕ} (m : Fin n → ℕ)
    [∀ i : Fin n, NeZero (m i)] : Finite (vanishingSet k m) :=
  (finite_vanishingSet (k := k) fun i ↦ NeZero.pos (m i)).to_subtype

/-! ### Split Wedderburn decomposition when $\mu_{m_i} \subseteq k$ -/

section SplitWedderburn

private noncomputable def liftVanishingCoord {k E : Type*} [Field k] [Field E]
    [Algebra E (AlgebraicClosure k)] {n : ℕ} {m : Fin n → ℕ}
    (hmu : ∀ i : Fin n, muSet k (m i) ⊆ Set.range (algebraMap E (AlgebraicClosure k)))
    (x : vanishingSet k m) (i : Fin n) : E :=
  (hmu i (coord_mem_muSet x i)).choose

private lemma algebraMap_liftVanishingCoord {k E : Type*} [Field k] [Field E]
    [Algebra E (AlgebraicClosure k)] {n : ℕ} {m : Fin n → ℕ}
    (hmu : ∀ i : Fin n, muSet k (m i) ⊆ Set.range (algebraMap E (AlgebraicClosure k)))
    (x : vanishingSet k m) (i : Fin n) :
    algebraMap E (AlgebraicClosure k) (liftVanishingCoord hmu x i) = x.1 i :=
  (hmu i (coord_mem_muSet x i)).choose_spec

private lemma algebraMap_eval_liftVanishingCoord {k E : Type*} [Field k] [Field E]
    [Algebra E (AlgebraicClosure k)] {n : ℕ} {m : Fin n → ℕ}
    (hmu : ∀ i : Fin n, muSet k (m i) ⊆ Set.range (algebraMap E (AlgebraicClosure k)))
    (x : vanishingSet k m) (f : MvPolynomial (Fin n) E) :
    algebraMap E (AlgebraicClosure k) (MvPolynomial.eval (liftVanishingCoord hmu x) f) =
      MvPolynomial.aeval x.1 f := by
  have hhom : (algebraMap E (AlgebraicClosure k)).comp
      (MvPolynomial.eval (liftVanishingCoord hmu x)) =
      (MvPolynomial.aeval (R := E) x.1).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; simp [algebraMap_liftVanishingCoord]
  exact RingHom.congr_fun hhom f

private noncomputable def splitEvalPolyHom {k E : Type*} [Field k] [Field E]
    [Algebra E (AlgebraicClosure k)] {n : ℕ} {m : Fin n → ℕ}
    (hmu : ∀ i : Fin n, muSet k (m i) ⊆ Set.range (algebraMap E (AlgebraicClosure k))) :
    MvPolynomial (Fin n) E →ₐ[E] (vanishingSet k m → E) :=
  AlgHom.pi fun x ↦ MvPolynomial.aeval (liftVanishingCoord hmu x)

private lemma cyclotomicIdeal_le_ker_splitEvalPolyHom {k E : Type*} [Field k] [Field E]
    [Algebra E (AlgebraicClosure k)] {n : ℕ} {m : Fin n → ℕ}
    (hmu : ∀ i : Fin n, muSet k (m i) ⊆ Set.range (algebraMap E (AlgebraicClosure k))) :
    cyclotomicIdeal E m ≤ RingHom.ker (splitEvalPolyHom hmu).toRingHom := by
  rw [cyclotomicIdeal_def, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker]
  ext x
  apply (algebraMap E (AlgebraicClosure k)).injective
  rw [Pi.zero_apply, map_zero]
  change algebraMap E (AlgebraicClosure k)
    (MvPolynomial.eval (liftVanishingCoord hmu x) (MvPolynomial.X i ^ m i - 1)) = 0
  rw [algebraMap_eval_liftVanishingCoord]; simp [vanishingSet_apply_pow]

private lemma exists_finset_roots_X_pow_sub_one {k E : Type*} [Field k] [Field E]
    [Algebra E (AlgebraicClosure k)] {m : ℕ} (hm : 0 < m) (hmE : (m : E) ≠ 0)
    (hmu : muSet k m ⊆ Set.range (algebraMap E (AlgebraicClosure k))) :
    ∃ S : Finset E, S.Nonempty ∧ (∀ s : E, s ∈ S ↔ s ^ m = 1) ∧
      (∏ s ∈ S, (X - C s : E[X])) = X ^ m - 1 := by
  classical
  let p : E[X] := X ^ m - 1
  have hne : p ≠ 0 := by simpa [p] using X_pow_sub_C_ne_zero hm (1 : E)
  have hmon : p.Monic := by simpa [p] using monic_X_pow_sub_C (1 : E) hm.ne'
  have hsep : p.Separable := X_pow_sub_one_separable_iff.mpr hmE
  have hsplit : p.Splits := by
    refine Splits.of_splits_algebraMap (A := AlgebraicClosure k) (IsAlgClosed.splits _) ?_
    intro z hz; apply hmu
    rw [mem_rootSet_of_ne hne] at hz; rw [mem_muSet_iff]; simpa [p, sub_eq_zero] using hz
  let S : Finset E := p.roots.toFinset
  have hmem : ∀ s : E, s ∈ S ↔ s ^ m = 1 := fun s ↦ by
    simp [S, p, mem_roots hne, IsRoot.def, sub_eq_zero]
  have hval : S.val = p.roots := by
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (nodup_roots hsep)]
  refine ⟨S, ⟨1, (hmem 1).mpr (one_pow m)⟩, hmem, ?_⟩
  rw [Finset.prod_eq_multiset_prod, hval, ← hsplit.eq_prod_roots_of_monic hmon]

/-- General split Wedderburn isomorphism over any intermediate field `E` between `k` and
`AlgebraicClosure k` containing $\mu_{m_i}$ for all $i$ and invertible $m_i$ in `E`. -/
noncomputable def generalSplitWedderburnEquiv {k E : Type*} [Field k] [Field E]
    [Algebra k E] [Algebra E (AlgebraicClosure k)]
    {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i : Fin n, 0 < m i) (hmE : ∀ i : Fin n, (m i : E) ≠ 0)
    (hmu : ∀ i : Fin n, muSet k (m i) ⊆ Set.range (algebraMap E (AlgebraicClosure k))) :
    CirculantRing E m ≃ₐ[E] (vanishingSet k m → E) := by
  let τ : CirculantRing E m →ₐ[E] (vanishingSet k m → E) :=
    Ideal.Quotient.liftₐ (cyclotomicIdeal E m) (splitEvalPolyHom hmu)
      (fun f hf ↦ RingHom.mem_ker.mp (cyclotomicIdeal_le_ker_splitEvalPolyHom hmu hf))
  have hinj : Function.Injective τ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨f, rfl⟩ := mk_surjective E m z
    choose S hSne hSmem hSprod_poly using
      fun i : Fin n ↦ exists_finset_roots_X_pow_sub_one (hm i) (hmE i) (hmu i)
    have hSprod : ∀ i : Fin n,
        (∏ s ∈ S i, (MvPolynomial.X i - MvPolynomial.C s : MvPolynomial (Fin n) E)) =
          MvPolynomial.X i ^ m i - 1 := fun i ↦ by
      simpa [map_prod] using
        congrArg (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) E)) (hSprod_poly i)
    have heval : ∀ s : Fin n → E, (∀ i : Fin n, s i ∈ S i) → MvPolynomial.eval s f = 0 := by
      intro s hs
      let x₀ : Fin n → AlgebraicClosure k := fun i ↦ algebraMap E (AlgebraicClosure k) (s i)
      have hx₀ : x₀ ∈ vanishingSet k m := by
        rw [vanishingSet_eq_pi_muSet]
        intro i; rw [mem_muSet_iff, ← map_pow, (hSmem i (s i)).mp (hs i), map_one]
      have hcoord : liftVanishingCoord hmu ⟨x₀, hx₀⟩ = s :=
        funext fun i ↦ (algebraMap E (AlgebraicClosure k)).injective
          (algebraMap_liftVanishingCoord hmu ⟨x₀, hx₀⟩ i)
      have hτx := congrFun hz ⟨x₀, hx₀⟩
      rw [mk_eq_quotientMk] at hτx
      change MvPolynomial.eval (liftVanishingCoord hmu ⟨x₀, hx₀⟩) f = 0 at hτx
      rwa [hcoord] at hτx
    obtain ⟨h, -, -, hf_eq⟩ := exists_sum_mul_prod_X_sub_C f S hSne heval
    rw [mk_eq_zero_iff, hf_eq]
    refine Ideal.sum_mem _ fun i _ ↦ ?_
    rw [hSprod i]; exact Ideal.mul_mem_left _ _ (X_pow_sub_one_mem_cyclotomicIdeal m i)
  have hmk : ∀ i : Fin n, (m i : k) ≠ 0 := fun i h0 ↦
    hmE i (by rw [← map_natCast (algebraMap k E), h0, map_zero])
  have : Finite (vanishingSet k m) := (finite_vanishingSet (k := k) hm).to_subtype
  let _ : Fintype (vanishingSet k m) := Fintype.ofFinite (vanishingSet k m)
  have : FiniteDimensional E (CirculantRing E m) := finite_of_pos E m hm
  have hdim : Module.finrank E (CirculantRing E m) = Module.finrank E (vanishingSet k m → E) := by
    rw [finrank_eq_prod E m hm, Module.finrank_pi,
      ← Nat.card_eq_fintype_card, natCard_vanishingSet_of_forall_ne_zero hm hmk]
  have hlin_inj : Function.Injective τ.toLinearMap := hinj
  exact AlgEquiv.ofBijective τ
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hlin_inj⟩

/-- Evaluation of `CirculantRing.generalSplitWedderburnEquiv` on the quotient class of a
polynomial `f`. -/
@[simp]
theorem algebraMap_generalSplitWedderburnEquiv_mk {k E : Type*} [Field k] [Field E]
    [Algebra k E] [Algebra E (AlgebraicClosure k)]
    {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i : Fin n, 0 < m i) (hmE : ∀ i : Fin n, (m i : E) ≠ 0)
    (hmu : ∀ i : Fin n, muSet k (m i) ⊆ Set.range (algebraMap E (AlgebraicClosure k)))
    (f : MvPolynomial (Fin n) E) (x : vanishingSet k m) :
    algebraMap E (AlgebraicClosure k) (generalSplitWedderburnEquiv hm hmE hmu (mk E m f) x) =
      MvPolynomial.aeval x.1 f := by
  rw [mk_eq_quotientMk]; exact algebraMap_eval_liftVanishingCoord hmu x f

/-- **Split Wedderburn Decomposition**: if `CirculantRing k m` is semisimple with positive
parameters $m_i$ and every $m_i$-th root of unity in `AlgebraicClosure k` lies in `k`, evaluation
at points of `CirculantRing.vanishingSet k m` induces a $k$-algebra isomorphism
$\mathcal{C}_{\vec{m}/k} \simeq_{\mathrm{Alg}[k]} (\mathcal{V}(\mathfrak{a}_{\vec{m}}) \to k)$. -/
noncomputable def splitWedderburnEquiv {k : Type*} [Field k] {n : ℕ} {m : Fin n → ℕ}
    (hm : ∀ i : Fin n, 0 < m i) [IsSemisimpleRing (CirculantRing k m)]
    (hmu : ∀ i : Fin n, muSet k (m i) ⊆ Set.range (algebraMap k (AlgebraicClosure k))) :
    CirculantRing k m ≃ₐ[k] (vanishingSet k m → k) :=
  generalSplitWedderburnEquiv hm ((isSemisimpleRing_iff_forall_natCast_ne_zero hm).mp ‹_›) hmu

/-- Definitional unfolding of `CirculantRing.splitWedderburnEquiv`. -/
theorem splitWedderburnEquiv_def {k : Type*} [Field k] {n : ℕ} {m : Fin n → ℕ}
    (hm : ∀ i : Fin n, 0 < m i) [IsSemisimpleRing (CirculantRing k m)]
    (hmu : ∀ i : Fin n, muSet k (m i) ⊆ Set.range (algebraMap k (AlgebraicClosure k))) :
    splitWedderburnEquiv hm hmu =
      generalSplitWedderburnEquiv hm
        ((isSemisimpleRing_iff_forall_natCast_ne_zero hm).mp ‹_›) hmu := by
  rfl

/-- Evaluation of `CirculantRing.splitWedderburnEquiv` on an arbitrary element `f`, viewed in
`AlgebraicClosure k`. -/
theorem algebraMap_splitWedderburnEquiv_apply {k : Type*} [Field k] {n : ℕ} {m : Fin n → ℕ}
    (hm : ∀ i : Fin n, 0 < m i) [IsSemisimpleRing (CirculantRing k m)]
    (hmu : ∀ i : Fin n, muSet k (m i) ⊆ Set.range (algebraMap k (AlgebraicClosure k)))
    (f : CirculantRing k m) (x : vanishingSet k m) :
    algebraMap k (AlgebraicClosure k) (splitWedderburnEquiv hm hmu f x) =
      Ideal.Quotient.liftₐ (cyclotomicIdeal k m) (MvPolynomial.aeval x.1)
        (fun _ hf ↦ mem_vanishingSet_iff.mp x.2 _ hf) f := by
  obtain ⟨P, rfl⟩ := mk_surjective k m f
  rw [splitWedderburnEquiv_def, algebraMap_generalSplitWedderburnEquiv_mk, mk_eq_quotientMk]
  rfl

/-- Evaluation of `CirculantRing.splitWedderburnEquiv` on the quotient class of a polynomial
`f`, viewed in `AlgebraicClosure k`. -/
@[simp]
theorem algebraMap_splitWedderburnEquiv_mk {k : Type*} [Field k] {n : ℕ} {m : Fin n → ℕ}
    (hm : ∀ i : Fin n, 0 < m i) [IsSemisimpleRing (CirculantRing k m)]
    (hmu : ∀ i : Fin n, muSet k (m i) ⊆ Set.range (algebraMap k (AlgebraicClosure k)))
    (f : MvPolynomial (Fin n) k) (x : vanishingSet k m) :
    algebraMap k (AlgebraicClosure k) (splitWedderburnEquiv hm hmu (mk k m f) x) =
      MvPolynomial.aeval x.1 f :=
  algebraMap_generalSplitWedderburnEquiv_mk hm
    ((isSemisimpleRing_iff_forall_natCast_ne_zero hm).mp ‹_›) hmu f x

/-- Concrete split Wedderburn benchmark over $\mathbb{F}_5$ (`ZMod 5`) with parameters
$\vec{m} = (4, 2)$: $\mathcal{C}_{(4, 2)/\mathbb{F}_5}$ is semisimple, all $4$-th and $2$-nd roots
of unity lie in $\mathbb{F}_5$, $\#\mathcal{V}(\mathfrak{a}_{(4, 2)}) = 8$, and
`splitWedderburnEquiv` yields $\mathcal{C}_{(4, 2)/\mathbb{F}_5} \simeq_{\mathrm{Alg}[\mathbb{F}_5]}
(\mathcal{V}(\mathfrak{a}_{(4, 2)}) \to \mathbb{F}_5)$. -/
theorem splitWedderburn_zmod_five_four_two :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    IsSemisimpleRing (CirculantRing (ZMod 5) ![4, 2]) ∧
      (∀ i : Fin 2,
        muSet (ZMod 5) (![4, 2] i) ⊆
          Set.range (algebraMap (ZMod 5) (AlgebraicClosure (ZMod 5)))) ∧
      Nat.card (vanishingSet (ZMod 5) ![4, 2]) = 8 ∧
      Nonempty (CirculantRing (ZMod 5) ![4, 2] ≃ₐ[ZMod 5]
        (vanishingSet (ZMod 5) ![4, 2] → ZMod 5)) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hm : ∀ i : Fin 2, 0 < (![4, 2] : Fin 2 → ℕ) i := by decide
  have hss : IsSemisimpleRing (CirculantRing (ZMod 5) ![4, 2]) :=
    (isSemisimpleRing_iff_forall_coprime_charP (p := 5) hm).mpr (by decide)
  have hchar : CharP (AlgebraicClosure (ZMod 5)) 5 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 5) (AlgebraicClosure (ZMod 5))).injective 5
  have hmu4 : muSet (ZMod 5) 4 ⊆ Set.range (algebraMap (ZMod 5) (AlgebraicClosure (ZMod 5))) := by
    intro z hz
    rw [mem_muSet_iff] at hz
    have hprod : (z - 1) * (z - 2) * (z - 3) * (z - 4) =
        (z ^ 4 - 1) +
          (5 : AlgebraicClosure (ZMod 5)) * (-2 * z ^ 3 + 7 * z ^ 2 - 10 * z + 5) := by ring
    have h5 : (5 : AlgebraicClosure (ZMod 5)) = 0 := by
      simpa using CharP.cast_eq_zero (AlgebraicClosure (ZMod 5)) 5
    rw [hz, sub_self, h5, zero_mul, add_zero] at hprod
    simp only [mul_eq_zero, sub_eq_zero] at hprod
    rcases hprod with (((rfl | rfl) | rfl) | rfl)
    · exact ⟨1, map_one _⟩
    · exact ⟨2, map_ofNat _ 2⟩
    · exact ⟨3, map_ofNat _ 3⟩
    · exact ⟨4, map_ofNat _ 4⟩
  have hmu : ∀ i : Fin 2, muSet (ZMod 5) (![4, 2] i) ⊆
      Set.range (algebraMap (ZMod 5) (AlgebraicClosure (ZMod 5))) := by
    intro i; fin_cases i
    · exact hmu4
    · intro z hz; change z ∈ muSet (ZMod 5) 2 at hz
      apply hmu4; rw [mem_muSet_iff] at hz ⊢
      calc z ^ 4 = (z ^ 2) ^ 2 := by ring
        _ = 1 := by rw [hz, one_pow]
  have hcard : Nat.card (vanishingSet (ZMod 5) ![4, 2]) = 8 := by
    rw [natCard_vanishingSet hm]; decide
  exact ⟨hss, hmu, hcard, ⟨splitWedderburnEquiv hm hmu⟩⟩

end SplitWedderburn

end CirculantRing

end Papers.arxiv_2406_11436
