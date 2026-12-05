module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thierry Coquand, "The Regular Element Property in Constructive Mathematics", arXiv:2401.15671v1
(staged source dated 2024-01-28), https://arxiv.org/abs/2401.15671v1. Original paper copyright (c)
2024 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/
public import Papers.arxiv_2401_15671.Defs

import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Classical Proof of Kaplansky's Regular Element Property

This module formalizes the classical proof of Kaplansky's regular element property for Noetherian
commutative rings presented in Section 1 of `main.tex`
(lines 277–306), together with concrete non-domain, non-reduced, and negative witnesses.

## Main declarations

- **Incomparable primes and maximal orthogonal ideals**:
  - `Ideal.isIndependentIdeals_of_pairwise_not_le_of_isPrime`
  - `Ideal.IsMaximalOrthogonalIdeal.isPrime`
  - `Ideal.IsMaximalOrthogonalIdeal.incomparable`
  - `Ideal.isIndependentIdeals_of_isMaximalOrthogonalIdeal`
  - `Ideal.isIndependent_of_isMaximalOrthogonalIdeal`
- **Span containment, Noetherian existence, and finiteness**:
  - `Ideal.iInf_orthogonalIdeal_le_of_mem_span`
  - `Ideal.finsetInf_orthogonalIdeal_le_of_mem_span`
  - `Ideal.iInf_orthogonalIdeal_le_of_mem_span_list`
  - `Ideal.not_isIndependent_snoc_of_mem_span`
  - `Ideal.exists_isMaximalOrthogonalIdeal_ge`
  - `Ideal.finite_isMaximalOrthogonalIdeal`
  - `Ideal.exists_all_maximalOrthogonal_splitting`
- **Kaplansky's regular element property**:
  - `Ideal.exists_isRegular_mem_of_isNoetherianRing_of_span`
  - `Ideal.exists_isRegular_mem_of_isNoetherianRing`
  - `Ideal.isRegularIdeal_iff_exists_isRegular_mem_of_isNoetherianRing`
- **Concrete witnesses**:
  - `Ideal.exists_isRegular_mem_int_prod_int`
  - `Ideal.exists_isRegular_mem_int_prod_zmod_six`
  - `Ideal.not_isRegularIdeal_span_two_zmod_four`

## Source correspondence

Corresponds to Section 1 (`\section{Classical Proof}`, lines 277–306) of
`main.tex`:

- Incomparable prime ideals are independent (lines 279–280):
  `Ideal.isIndependentIdeals_of_pairwise_not_le_of_isPrime`.
- Maximal orthogonal ideals are prime (lines 285–286):
  `Ideal.IsMaximalOrthogonalIdeal.isPrime`.
- Distinct maximal orthogonal ideals are incomparable, prime, and independent (lines 288–291):
  `Ideal.IsMaximalOrthogonalIdeal.incomparable`,
  `Ideal.isIndependentIdeals_of_isMaximalOrthogonalIdeal`,
  `Ideal.isIndependent_of_isMaximalOrthogonalIdeal`.
- Span containment, Noetherian existence, and finiteness of maximal orthogonal ideals
  (lines 293–297): `Ideal.iInf_orthogonalIdeal_le_of_mem_span`,
  `Ideal.finsetInf_orthogonalIdeal_le_of_mem_span`,
  `Ideal.iInf_orthogonalIdeal_le_of_mem_span_list`, `Ideal.not_isIndependent_snoc_of_mem_span`,
  `Ideal.exists_isMaximalOrthogonalIdeal_ge`, `Ideal.finite_isMaximalOrthogonalIdeal`.
- Splitting elements for all maximal orthogonal ideals (lines 297–298):
  `Ideal.exists_all_maximalOrthogonal_splitting`.
- Kaplansky's regular element property (lines 302–305):
  `Ideal.exists_isRegular_mem_of_isNoetherianRing_of_span`,
  `Ideal.exists_isRegular_mem_of_isNoetherianRing`,
  `Ideal.isRegularIdeal_iff_exists_isRegular_mem_of_isNoetherianRing`.
-/

public section

namespace Papers.arxiv_2401_15671

namespace Ideal

section PrimeAndMaximalOrthogonal

/-- Over a commutative semiring, any finite family of pairwise incomparable prime ideals is
independent. -/
theorem isIndependentIdeals_of_pairwise_not_le_of_isPrime
    {R ι : Type*} [CommSemiring R] [Finite ι] {P : ι → Ideal R}
    (hprime : ∀ i, (P i).IsPrime) (hincomp : ∀ i j, i ≠ j → ¬ P i ≤ P j) :
    IsIndependentIdeals P := by
  classical
  let instFintype : Fintype ι := Fintype.ofFinite ι
  rw [isIndependentIdeals_iff]
  intro k hle
  have hinf : (Finset.univ.erase k).inf P ≤ ⨅ (i : ι) (_ : i ≠ k), P i :=
    le_iInf₂ fun i hik ↦ Finset.inf_le (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩)
  obtain ⟨i, hi, hik_le⟩ := (hprime k).inf_le'.mp (hinf.trans hle)
  exact hincomp i k (Finset.mem_erase.mp hi).1 hik_le

/-- Every maximal orthogonal ideal in a commutative semiring is a prime ideal. -/
theorem IsMaximalOrthogonalIdeal.isPrime {R : Type*} [CommSemiring R] {P : Ideal R}
    (hP : IsMaximalOrthogonalIdeal P) : P.IsPrime := by
  obtain ⟨v, hv, rfl⟩ := isOrthogonalIdeal_iff.mp hP.isOrthogonalIdeal
  refine ⟨orthogonalIdeal_ne_top_iff.mpr hv, ?_⟩
  intro x y hxy
  by_cases hvx : v * x = 0
  · exact Or.inl (mem_orthogonalIdeal_iff.mpr hvx)
  · right
    have heq : orthogonalIdeal v = orthogonalIdeal (v * x) :=
      hP.eq_of_le
        (isOrthogonalIdeal_orthogonalIdeal hvx) (orthogonalIdeal_le_mul v x)
    rw [heq, mem_orthogonalIdeal_iff]
    rw [mem_orthogonalIdeal_iff] at hxy
    rw [mul_assoc, hxy]

/-- Distinct maximal orthogonal ideals in a commutative semiring are incomparable under
inclusion. -/
theorem IsMaximalOrthogonalIdeal.incomparable {R : Type*} [CommSemiring R] {P Q : Ideal R}
    (hP : IsMaximalOrthogonalIdeal P) (hQ : IsMaximalOrthogonalIdeal Q) (hPQ : P ≠ Q) :
    ¬ P ≤ Q :=
  fun hle ↦ hPQ (hP.eq_of_le hQ.isOrthogonalIdeal hle)

/-- Any finite pairwise distinct family of maximal orthogonal ideals in a commutative semiring is
independent. -/
theorem isIndependentIdeals_of_isMaximalOrthogonalIdeal
    {R ι : Type*} [CommSemiring R] [Finite ι] {P : ι → Ideal R}
    (hmax : ∀ i, IsMaximalOrthogonalIdeal (P i))
    (hinj : Pairwise (fun i j ↦ P i ≠ P j)) :
    IsIndependentIdeals P :=
  isIndependentIdeals_of_pairwise_not_le_of_isPrime
    (fun i ↦ (hmax i).isPrime)
    (fun i j hij ↦ (hmax i).incomparable (hmax j) (hinj hij))

/-- A list `α` of elements in a commutative semiring whose orthogonal ideals `(α[i])^⊥` are
maximal orthogonal and pairwise distinct is independent. -/
theorem isIndependent_of_isMaximalOrthogonalIdeal {R : Type*} [CommSemiring R] {α : List R}
    (hmax : ∀ i : Fin α.length, IsMaximalOrthogonalIdeal (orthogonalIdeal α[i]))
    (hinj : Pairwise (fun i j : Fin α.length ↦ orthogonalIdeal α[i] ≠ orthogonalIdeal α[j])) :
    IsIndependent α := by
  rw [isIndependent_def]
  exact isIndependentIdeals_of_isMaximalOrthogonalIdeal hmax hinj

end PrimeAndMaximalOrthogonal

section NoetherianFiniteness

/-- Over a commutative semiring, if `w` lies in `Ideal.span s`, then `⨅ v ∈ s, v^⊥` is
contained in `w^⊥`. -/
theorem iInf_orthogonalIdeal_le_of_mem_span {R : Type*} [CommSemiring R] {s : Set R} {w : R}
    (hw : w ∈ _root_.Ideal.span s) :
    (⨅ v ∈ s, orthogonalIdeal v) ≤ orthogonalIdeal w := by
  intro x hx
  simp only [Submodule.mem_iInf, mem_orthogonalIdeal_iff] at hx ⊢
  have hle : _root_.Ideal.span s ≤ orthogonalIdeal x := by
    rw [_root_.Ideal.span_le]
    intro v hv
    rw [SetLike.mem_coe, mem_orthogonalIdeal_iff, mul_comm]
    exact hx v hv
  rw [mul_comm]
  exact mem_orthogonalIdeal_iff.mp (hle hw)

/-- Over a commutative semiring, if `w` lies in `Ideal.span (s : Set R)` for a finite set `s`,
then `s.inf (·^⊥) ≤ w^⊥`. -/
theorem finsetInf_orthogonalIdeal_le_of_mem_span {R : Type*} [CommSemiring R] {s : Finset R}
    {w : R} (hw : w ∈ _root_.Ideal.span (s : Set R)) :
    s.inf orthogonalIdeal ≤ orthogonalIdeal w :=
  (le_iInf₂ fun _ hv ↦ Finset.inf_le hv).trans (iInf_orthogonalIdeal_le_of_mem_span hw)

/-- Over a commutative semiring, if `w` lies in the ideal generated by the entries of a list
`α`, then the intersection `⨅ i, (α[i])^⊥` is contained in `w^⊥`. -/
theorem iInf_orthogonalIdeal_le_of_mem_span_list {R : Type*} [CommSemiring R] {α : List R}
    {w : R} (hw : w ∈ _root_.Ideal.span {x : R | x ∈ α}) :
    (⨅ i : Fin α.length, orthogonalIdeal α[i]) ≤ orthogonalIdeal w := by
  refine (le_iInf₂ fun x hx ↦ ?_).trans (iInf_orthogonalIdeal_le_of_mem_span hw)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  exact iInf_le (fun j : Fin α.length ↦ orthogonalIdeal α[j]) ⟨i, hi⟩

/-- Over a commutative semiring, appending an element `w` already in `Ideal.span {x | x ∈ α}` to
`α` can never produce an independent list. -/
theorem not_isIndependent_snoc_of_mem_span {R : Type*} [CommSemiring R] {α : List R} {w : R}
    (hw : w ∈ _root_.Ideal.span {x : R | x ∈ α}) :
    ¬ IsIndependent (α ++ [w]) := by
  intro hind
  let k : Fin (α ++ [w]).length := ⟨α.length, by simp⟩
  have hle_list :
      (⨅ (i : Fin (α ++ [w]).length) (_ : i ≠ k), orthogonalIdeal (α ++ [w])[i]) ≤
        ⨅ j : Fin α.length, orthogonalIdeal α[j] := by
    refine le_iInf fun j ↦ ?_
    let j' : Fin (α ++ [w]).length := ⟨j.1, by simp [Nat.lt_succ_of_lt j.isLt]⟩
    have hjk : j' ≠ k := fun heq ↦ Nat.ne_of_lt j.isLt (congrArg Fin.val heq)
    have hget : (α ++ [w])[j'] = α[j] := by simp [j', List.getElem_append_left j.isLt]
    rw [← hget]
    exact iInf₂_le j' hjk
  have hk_get : (α ++ [w])[k] = w := by simp [k]
  have hcontra :
      (⨅ (i : Fin (α ++ [w]).length) (_ : i ≠ k), orthogonalIdeal (α ++ [w])[i]) ≤
        orthogonalIdeal (α ++ [w])[k] := by
    rw [hk_get]
    exact hle_list.trans (iInf_orthogonalIdeal_le_of_mem_span_list hw)
  exact isIndependent_iff.mp hind k hcontra

/-- In a Noetherian commutative semiring, every orthogonal ideal `v^⊥` (`v ≠ 0`) is contained in a
maximal orthogonal ideal. -/
theorem exists_isMaximalOrthogonalIdeal_ge {R : Type*} [CommSemiring R] [IsNoetherianRing R]
    {v : R} (hv : v ≠ 0) :
    ∃ P : Ideal R, IsMaximalOrthogonalIdeal P ∧ orthogonalIdeal v ≤ P := by
  let S : Set (Ideal R) := {I : Ideal R | IsOrthogonalIdeal I ∧ orthogonalIdeal v ≤ I}
  have hS : S.Nonempty := ⟨orthogonalIdeal v, isOrthogonalIdeal_orthogonalIdeal hv, le_rfl⟩
  obtain ⟨P, ⟨hP_orth, hvP⟩, hP_max⟩ :=
    set_has_maximal_iff_noetherian.mpr inferInstance S hS
  refine ⟨P, isMaximalOrthogonalIdeal_iff.mpr ⟨hP_orth, fun I hI hPI ↦ ?_⟩, hvP⟩
  by_contra hnot
  exact hP_max I ⟨hI, hvP.trans hPI⟩ (lt_of_le_not_ge hPI hnot)

/-- In a Noetherian commutative semiring, the set of all maximal orthogonal ideals is finite. -/
theorem finite_isMaximalOrthogonalIdeal {R : Type*} [CommSemiring R] [IsNoetherianRing R] :
    ({P : Ideal R | IsMaximalOrthogonalIdeal P}).Finite := by
  by_contra hinf
  have hinf' : ({P : Ideal R | IsMaximalOrthogonalIdeal P}).Infinite := hinf
  let emb : ℕ ↪ {P : Ideal R | IsMaximalOrthogonalIdeal P} := hinf'.natEmbedding
  have hv_ex : ∀ n : ℕ, ∃ v : R, v ≠ 0 ∧ (emb n).1 = orthogonalIdeal v :=
    fun n ↦ isOrthogonalIdeal_iff.mp (emb n).2.isOrthogonalIdeal
  choose v hv_ne hv_eq using hv_ex
  let chain : ℕ →o Ideal R :=
    ⟨fun n ↦ _root_.Ideal.span {x : R | x ∈ List.ofFn (fun i : Fin n ↦ v i)}, by
      intro m n hmn
      refine _root_.Ideal.span_mono fun x hx ↦ ?_
      simp only [Set.mem_ofPred_eq, List.mem_ofFn] at hx ⊢
      obtain ⟨i, rfl⟩ := hx
      exact ⟨⟨i.1, Nat.lt_of_lt_of_le i.isLt hmn⟩, rfl⟩⟩
  obtain ⟨m, hm⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance chain
  have hmem : v m ∈ _root_.Ideal.span {x : R | x ∈ List.ofFn (fun i : Fin m ↦ v i)} := by
    change v m ∈ chain m
    rw [hm (m + 1) (Nat.le_succ m)]
    refine _root_.Ideal.subset_span ?_
    simp only [Set.mem_ofPred_eq, List.mem_ofFn]
    exact ⟨⟨m, Nat.lt_succ_self m⟩, rfl⟩
  let α : List R := List.ofFn (fun i : Fin m ↦ v i) ++ [v m]
  have hnot_ind : ¬ IsIndependent α :=
    not_isIndependent_snoc_of_mem_span hmem
  apply hnot_ind
  have hlen : α.length = m + 1 := by simp [α]
  have hget : ∀ i : Fin α.length, α[i] = v i.1 := by
    intro i
    by_cases hi : i.1 < m
    · have hi' : i.1 < (List.ofFn (fun j : Fin m ↦ v j)).length := by simpa using hi
      simp [α, List.getElem_append_left hi']
    · have hlt : i.1 < m + 1 := hlen ▸ i.isLt
      have hi_eq : i.1 = m := by omega
      simp [α, hi_eq]
  refine isIndependent_of_isMaximalOrthogonalIdeal (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · rw [hget i, ← hv_eq i.1]
    exact (emb i.1).2
  · dsimp only
    rw [hget i, hget j, ← hv_eq i.1, ← hv_eq j.1]
    intro heq
    apply hij
    apply Fin.ext
    exact emb.injective (Subtype.ext heq)

/-- In a Noetherian commutative semiring, the maximal orthogonal ideals can be enumerated as
`(v k)^⊥` (`k : Fin m`) together with splitting elements `u k` satisfying `u k * v k ≠ 0` and
`u k * v i = 0` for `i ≠ k`. -/
theorem exists_all_maximalOrthogonal_splitting {R : Type*} [CommSemiring R] [IsNoetherianRing R] :
    ∃ (m : ℕ) (v u : Fin m → R),
      (∀ k, v k ≠ 0 ∧ IsMaximalOrthogonalIdeal (orthogonalIdeal (v k))) ∧
      (∀ P, IsMaximalOrthogonalIdeal P → ∃ k, P = orthogonalIdeal (v k)) ∧
      (∀ k, u k * v k ≠ 0 ∧ ∀ i, i ≠ k → u k * v i = 0) := by
  have hfin : Finite {P : Ideal R | IsMaximalOrthogonalIdeal P} :=
    finite_isMaximalOrthogonalIdeal.to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin {P : Ideal R | IsMaximalOrthogonalIdeal P}
  let inv : Fin m ≃ {P : Ideal R | IsMaximalOrthogonalIdeal P} := e.symm
  have hv_ex : ∀ k : Fin m, ∃ x : R, x ≠ 0 ∧ (inv k).1 = orthogonalIdeal x :=
    fun k ↦ isOrthogonalIdeal_iff.mp (inv k).2.isOrthogonalIdeal
  choose v hv_ne hv_eq using hv_ex
  have hmax : ∀ k : Fin m, IsMaximalOrthogonalIdeal (orthogonalIdeal (v k)) := by
    intro k
    rw [← hv_eq k]
    exact (inv k).2
  have hinj : Pairwise (fun i j : Fin m ↦ orthogonalIdeal (v i) ≠ orthogonalIdeal (v j)) := by
    intro i j hij heq
    apply hij
    apply inv.injective
    exact Subtype.ext (by rw [hv_eq i, hv_eq j, heq])
  have hind : IsIndependentIdeals (fun k : Fin m ↦ orthogonalIdeal (v k)) :=
    isIndependentIdeals_of_isMaximalOrthogonalIdeal hmax hinj
  have hu_ex : ∀ k : Fin m, ∃ uk : R, uk * v k ≠ 0 ∧ ∀ i, i ≠ k → uk * v i = 0 := by
    intro k
    obtain ⟨uk, huk_mem, huk_not⟩ := isIndependentIdeals_iff_exists.mp hind k
    refine ⟨uk, ?_, fun i hik ↦ ?_⟩
    · rw [mul_comm]
      exact fun hzero ↦ huk_not (mem_orthogonalIdeal_iff.mpr hzero)
    · rw [mul_comm]
      exact mem_orthogonalIdeal_iff.mp (huk_mem i hik)
  choose u hu_nz hu_zero using hu_ex
  refine ⟨m, v, u, fun k ↦ ⟨hv_ne k, hmax k⟩, fun P hP ↦ ?_, fun k ↦ ⟨hu_nz k, hu_zero k⟩⟩
  refine ⟨e ⟨P, hP⟩, ?_⟩
  rw [← hv_eq (e ⟨P, hP⟩)]
  simp [inv]

end NoetherianFiniteness

section RegularElementProperty

/-- Kaplansky's regular element property for finitely generated ideals over a Noetherian
commutative ring: if `Ideal.span (Set.range a)` is a regular ideal, some finite linear combination
`∑ k, u k * a (idx k)` in the ideal is a regular element. -/
theorem exists_isRegular_mem_of_isNoetherianRing_of_span
    {R : Type*} [CommRing R] [IsNoetherianRing R] {n : ℕ} (a : Fin n → R)
    (hI : IsRegularIdeal (_root_.Ideal.span (Set.range a))) :
    ∃ (m : ℕ) (u : Fin m → R) (idx : Fin m → Fin n),
      (∑ k : Fin m, u k * a (idx k)) ∈ _root_.Ideal.span (Set.range a) ∧
        IsRegular (∑ k : Fin m, u k * a (idx k)) := by
  obtain ⟨m, v, u, -, hcov, hsplit⟩ := exists_all_maximalOrthogonal_splitting (R := R)
  have hidx_ex : ∀ k : Fin m, ∃ j : Fin n, u k * v k * a j ≠ 0 := by
    intro k
    obtain ⟨x, hx, hne⟩ := isRegularIdeal_span_iff.mp hI (u k * v k) (hsplit k).1
    obtain ⟨j, rfl⟩ := hx
    exact ⟨j, hne⟩
  choose idx hidx using hidx_ex
  let s : R := ∑ k : Fin m, u k * a (idx k)
  refine ⟨m, u, idx, ?_, ?_⟩
  · refine _root_.Ideal.sum_mem _ fun k _ ↦ ?_
    exact _root_.Ideal.mul_mem_left _ (u k) (_root_.Ideal.subset_span (Set.mem_range_self (idx k)))
  · rw [isRegular_iff_forall_mul_ne_zero]
    intro w hw hsw
    obtain ⟨P, hP_max, hwP⟩ := exists_isMaximalOrthogonalIdeal_ge hw
    obtain ⟨k, rfl⟩ := hcov P hP_max
    have hs_mem : s ∈ orthogonalIdeal (v k) :=
      hwP (mem_orthogonalIdeal_iff.mpr (by rw [mul_comm, hsw]))
    have hvs : s * v k = 0 := by
      rw [mul_comm]
      exact mem_orthogonalIdeal_iff.mp hs_mem
    have hcalc : s * v k = u k * v k * a (idx k) := by
      calc
        s * v k = (∑ i : Fin m, u i * a (idx i)) * v k := rfl
        _ = ∑ i : Fin m, u i * v k * a (idx i) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        _ = u k * v k * a (idx k) := by
          refine Finset.sum_eq_single k (fun i _ hik ↦ ?_) (fun hk ↦ (hk (Finset.mem_univ k)).elim)
          rw [(hsplit i).2 k hik.symm, zero_mul]
    exact hidx k (hcalc ▸ hvs)

/-- Kaplansky's regular element property over a Noetherian commutative ring: every regular ideal
contains a regular element. -/
theorem exists_isRegular_mem_of_isNoetherianRing {R : Type*} [CommRing R] [IsNoetherianRing R]
    {I : Ideal R} (hI : IsRegularIdeal I) :
    ∃ a ∈ I, IsRegular a := by
  obtain ⟨s, hs⟩ := _root_.Ideal.fg_of_isNoetherianRing I
  let a : Fin s.card → R := fun i ↦ (s.equivFin.symm i).1
  have hrange : Set.range a = (s : Set R) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (s.equivFin.symm i).2
    · intro hx
      refine ⟨s.equivFin ⟨x, hx⟩, ?_⟩
      simp [a]
  have hspan : _root_.Ideal.span (Set.range a) = I := by rw [hrange, hs]
  have hI' : IsRegularIdeal (_root_.Ideal.span (Set.range a)) := hspan ▸ hI
  obtain ⟨m, u, idx, hmem, hreg⟩ := exists_isRegular_mem_of_isNoetherianRing_of_span a hI'
  exact ⟨∑ k : Fin m, u k * a (idx k), hspan ▸ hmem, hreg⟩

/-- Over a Noetherian commutative ring, an ideal is regular if and only if it contains a regular
element. -/
theorem isRegularIdeal_iff_exists_isRegular_mem_of_isNoetherianRing
    {R : Type*} [CommRing R] [IsNoetherianRing R] {I : Ideal R} :
    IsRegularIdeal I ↔ ∃ a ∈ I, IsRegular a :=
  ⟨exists_isRegular_mem_of_isNoetherianRing,
    fun ⟨_, ha, hreg⟩ ↦ isRegularIdeal_of_isRegular_mem ha hreg⟩

end RegularElementProperty

section Witnesses

/-- Concrete non-domain witness on `ℤ × ℤ`: the ideal `I = Ideal.span {(2, 0), (0, 3)}` is
regular even though neither generator is regular, `(2, 3) ∈ I` is regular, and Kaplansky's
theorem yields a regular element in `I`. -/
theorem exists_isRegular_mem_int_prod_int :
    let I : Ideal (ℤ × ℤ) := _root_.Ideal.span {(2, 0), (0, 3)}
    IsRegularIdeal I ∧
      ¬ IsRegular ((2, 0) : ℤ × ℤ) ∧
      ¬ IsRegular ((0, 3) : ℤ × ℤ) ∧
      ((2, 3) : ℤ × ℤ) ∈ I ∧
      IsRegular ((2, 3) : ℤ × ℤ) ∧
      ∃ a ∈ I, IsRegular a := by
  let I : Ideal (ℤ × ℤ) := _root_.Ideal.span {(2, 0), (0, 3)}
  have hregI : IsRegularIdeal I := by
    rw [isRegularIdeal_span_iff]
    intro v hv
    by_cases hv1 : v.1 = 0
    · have hv2 : v.2 ≠ 0 := fun h2 ↦ hv (_root_.Prod.ext hv1 h2)
      refine ⟨(0, 3), by simp, fun hmul ↦ hv2 ?_⟩
      have hsnd := congrArg _root_.Prod.snd hmul
      simp only [_root_.Prod.snd_mul, _root_.Prod.snd_zero] at hsnd
      omega
    · refine ⟨(2, 0), by simp, fun hmul ↦ hv1 ?_⟩
      have hfst := congrArg _root_.Prod.fst hmul
      simp only [_root_.Prod.fst_mul, _root_.Prod.fst_zero] at hfst
      omega
  have hnot20 : ¬ IsRegular ((2, 0) : ℤ × ℤ) := by
    rw [isRegular_iff_forall_mul_ne_zero]
    push Not
    exact ⟨(0, 1), by simp, by simp⟩
  have hnot03 : ¬ IsRegular ((0, 3) : ℤ × ℤ) := by
    rw [isRegular_iff_forall_mul_ne_zero]
    push Not
    exact ⟨(1, 0), by simp, by simp⟩
  have hmem23 : ((2, 3) : ℤ × ℤ) ∈ I := by
    have hsum : ((2, 3) : ℤ × ℤ) = (2, 0) + (0, 3) := by ext <;> norm_num
    rw [hsum]
    exact I.add_mem (_root_.Ideal.subset_span (by simp)) (_root_.Ideal.subset_span (by simp))
  have hreg23 : IsRegular ((2, 3) : ℤ × ℤ) := by
    rw [isRegular_iff_forall_mul_ne_zero]
    intro v hv hmul
    have h1 : (2 : ℤ) * v.1 = 0 := congrArg _root_.Prod.fst hmul
    have h2 : (3 : ℤ) * v.2 = 0 := congrArg _root_.Prod.snd hmul
    have hv1 : v.1 = 0 := by omega
    have hv2 : v.2 = 0 := by omega
    exact hv (_root_.Prod.ext hv1 hv2)
  exact ⟨hregI, hnot20, hnot03, hmem23, hreg23,
    exists_isRegular_mem_of_isNoetherianRing hregI⟩

/-- Concrete non-domain witness with torsion on `ℤ × ZMod 6`: the ideal
`I = Ideal.span {(2, 2), (0, 3)}` is regular, neither generator is regular, `(2, 5) ∈ I` is a
non-unit regular element, and Kaplansky's theorem yields a regular element in `I`. -/
theorem exists_isRegular_mem_int_prod_zmod_six :
    let I : Ideal (ℤ × ZMod 6) := _root_.Ideal.span {(2, 2), (0, 3)}
    IsRegularIdeal I ∧
      ¬ IsRegular ((2, 2) : ℤ × ZMod 6) ∧
      ¬ IsRegular ((0, 3) : ℤ × ZMod 6) ∧
      ((2, 5) : ℤ × ZMod 6) ∈ I ∧
      ¬ IsUnit ((2, 5) : ℤ × ZMod 6) ∧
      IsRegular ((2, 5) : ℤ × ZMod 6) ∧
      ∃ a ∈ I, IsRegular a := by
  let I : Ideal (ℤ × ZMod 6) := _root_.Ideal.span {(2, 2), (0, 3)}
  have hmod6 : ∀ y : ZMod 6, y ≠ 0 → y * 2 ≠ 0 ∨ y * 3 ≠ 0 := by decide
  have hregI : IsRegularIdeal I := by
    rw [isRegularIdeal_span_iff]
    intro v hv
    by_cases hv1 : v.1 = 0
    · have hv2 : v.2 ≠ 0 := fun h2 ↦ hv (_root_.Prod.ext hv1 h2)
      rcases hmod6 v.2 hv2 with h2 | h3
      · refine ⟨(2, 2), by simp, fun hmul ↦ h2 ?_⟩
        exact congrArg _root_.Prod.snd hmul
      · refine ⟨(0, 3), by simp, fun hmul ↦ h3 ?_⟩
        exact congrArg _root_.Prod.snd hmul
    · refine ⟨(2, 2), by simp, fun hmul ↦ hv1 ?_⟩
      have hfst := congrArg _root_.Prod.fst hmul
      simp only [_root_.Prod.fst_mul, _root_.Prod.fst_zero] at hfst
      omega
  have hnot22 : ¬ IsRegular ((2, 2) : ℤ × ZMod 6) := by
    rw [isRegular_iff_forall_mul_ne_zero]
    push Not
    refine ⟨(0, 3), by intro h; exact absurd (congrArg _root_.Prod.snd h) (by decide), ?_⟩
    ext <;> decide
  have hnot03 : ¬ IsRegular ((0, 3) : ℤ × ZMod 6) := by
    rw [isRegular_iff_forall_mul_ne_zero]
    push Not
    exact ⟨(1, 0), by simp, by simp⟩
  have hmem25 : ((2, 5) : ℤ × ZMod 6) ∈ I := by
    have hsum : ((2, 5) : ℤ × ZMod 6) = (2, 2) + (0, 3) := by
      ext
      · norm_num
      · decide
    rw [hsum]
    exact I.add_mem (_root_.Ideal.subset_span (by simp)) (_root_.Ideal.subset_span (by simp))
  have hnonunit : ¬ IsUnit ((2, 5) : ℤ × ZMod 6) := by
    intro hu
    have h2 : IsUnit (2 : ℤ) := (_root_.Prod.isUnit_iff.mp hu).1
    rw [_root_.Int.isUnit_iff] at h2
    omega
  have hunit5 : ∀ y : ZMod 6, (5 : ZMod 6) * y = 0 → y = 0 := by decide
  have hreg25 : IsRegular ((2, 5) : ℤ × ZMod 6) := by
    rw [isRegular_iff_forall_mul_ne_zero]
    intro v hv hmul
    have h1 : (2 : ℤ) * v.1 = 0 := congrArg _root_.Prod.fst hmul
    have h2 : (5 : ZMod 6) * v.2 = 0 := congrArg _root_.Prod.snd hmul
    have hv1 : v.1 = 0 := by omega
    exact hv (_root_.Prod.ext hv1 (hunit5 v.2 h2))
  exact ⟨hregI, hnot22, hnot03, hmem25, hnonunit, hreg25,
    exists_isRegular_mem_of_isNoetherianRing hregI⟩

/-- Negative benchmark on the non-reduced ring `ZMod 4`: the ideal `Ideal.span {(2 : ZMod 4)}` is
not regular and contains no regular element. -/
theorem not_isRegularIdeal_span_two_zmod_four :
    let I : Ideal (ZMod 4) := _root_.Ideal.span {(2 : ZMod 4)}
    ¬ IsRegularIdeal I ∧ ∀ a ∈ I, ¬ IsRegular a := by
  let I : Ideal (ZMod 4) := _root_.Ideal.span {(2 : ZMod 4)}
  have hnot : ¬ IsRegularIdeal I := by
    rw [isRegularIdeal_span_iff]
    push Not
    refine ⟨2, by decide, fun x hx ↦ ?_⟩
    simp only [Set.mem_singleton_iff] at hx
    subst hx
    decide
  exact ⟨hnot, fun a ha hreg ↦ hnot (isRegularIdeal_of_isRegular_mem ha hreg)⟩

end Witnesses

end Ideal

end Papers.arxiv_2401_15671
