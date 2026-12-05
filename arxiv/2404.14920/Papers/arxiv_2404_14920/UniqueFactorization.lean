module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thaynara Arielly de Lima, Andréia Borges
   Avelar, André Luiz Galdino, Mauricio Ayala-Rincón, "Formalizing Factorization on Euclidean
   Domains and Abstract Euclidean Algorithms", arXiv:2404.14920 (v1),
   https://arxiv.org/abs/2404.14920v1, DOI: https://doi.org/10.4204/EPTCS.402.5. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
public import Papers.arxiv_2404_14920.Divisibility
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Order.Zorn
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Unique Factorization Domains and Factorization in Principal Ideal Domains

This module formalizes finite-sequence products, irreducible factorizations, unique factorization
domains, ascending chains of ideals, the theorem that every principal ideal domain is a unique
factorization domain, and the equivalence of prime and irreducible elements in unique factorization
domains, under standard Lean axioms.

## Main declarations

* Finite-sequence multiplication and irreducible sequences:
  `opFseq`, `opFseq_nil`, `opFseq_cons`, `opFseq_singleton`, `opFseq_append`, `opFseq_eq_prod`,
  `IsIrreducibleFinseq`, `isIrreducibleFinseq_def`, `isIrreducibleFinseq_iff`,
  `isIrreducibleFinseq_nil`, `isIrreducibleFinseq_cons`, `isIrreducibleFinseq_append`,
  `isIrreducibleFinseq_iff_forall_mem`.
* Unique factorization domains and Mathlib bridge:
  `IsUniqueFactorizationDomain`, `isUniqueFactorizationDomain_def`,
  `isUniqueFactorizationDomain_iff`, `IsUniqueFactorizationDomain.isDomain`,
  `ringPrime_of_ringIrreducible_of_isUniqueFactorizationDomain`,
  `ringIrreducible_iff_ringPrime_of_isUniqueFactorizationDomain`,
  `isUniqueFactorizationDomain_iff_isDomain_and_uniqueFactorizationMonoid`.
* Chains of ideals, Zorn's lemma, and ascending chains in principal ideal domains:
  `chain_twoSidedIdeal_union`, `chain_ideal_union`, `exists_isMaximal_ideal_ge`,
  `stable_chain_span`, `exists_ringIrreducible_ringDivides`, `nonFactElSet`, `nonFactElSet_def`,
  `mem_nonFactElSet_iff`, `exists_strict_span_gt_mem_nonFactElSet`, `nonFactChain`,
  `nonFactChain_zero`, `nonFactChain_succ_spec`, `strictMono_span_nonFactChain`,
  `nonFactElSet_eq_empty`.
* Prime divisibility of finite products and the principal ideal domain theorem:
  `ringPrime_ringDivides_opFseq`, `isUniqueFactorizationDomain_of_isPrincipalIdealRing`,
  `isUniqueFactorizationDomain_int`.

## Source correspondence

* `PostProc_LSFA2023Eucl_Domains.tex`, Section 2.2 ("Unique Factorization Domains",
  lines 254–330):
  - Specification 3 (`code:UFD_def`, lines 255–270): `opFseq`, `IsIrreducibleFinseq`,
    `IsUniqueFactorizationDomain`, and
    `isUniqueFactorizationDomain_iff_isDomain_and_uniqueFactorizationMonoid`.
  - Step 1 auxiliary lemmas and Specification 4 (`code:function_chain`, lines 286–315):
    `chain_twoSidedIdeal_union`, `chain_ideal_union`, `exists_isMaximal_ideal_ge`,
    `stable_chain_span`, `exists_ringIrreducible_ringDivides`, `nonFactElSet`,
    `exists_strict_span_gt_mem_nonFactElSet`, `nonFactChain`, `nonFactElSet_eq_empty`.
  - Step 2 uniqueness lemma and Theorem 2.3 (`theo:principal_domain_UFD`, lines 274 & 325–329):
    `ringPrime_ringDivides_opFseq`, `isUniqueFactorizationDomain_of_isPrincipalIdealRing`,
    `isUniqueFactorizationDomain_int`.
* `PostProc_LSFA2023Eucl_Domains.tex`, Section 4.1 ("Related work", lines 588–595):
  - Equivalence of irreducible and prime elements in unique factorization domains:
    `ringPrime_of_ringIrreducible_of_isUniqueFactorizationDomain`,
    `ringIrreducible_iff_ringPrime_of_isUniqueFactorizationDomain`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_14920

/-! ### Finite-Sequence Products and Irreducible Sequences -/

/-- Right-associated product of a finite sequence over an arbitrary type equipped with
multiplication and a multiplicative identity constant. -/
def opFseq {T : Type*} [Mul T] [One T] : List T → T
  | [] => 1
  | x :: xs => x * opFseq xs

/-- The product of the empty sequence under `opFseq` is `1`. -/
@[simp, grind =]
theorem opFseq_nil {T : Type*} [Mul T] [One T] : opFseq ([] : List T) = 1 := by
  rfl

/-- The product of a cons-cell `x :: xs` under `opFseq` is `x * opFseq xs`. -/
@[simp, grind =]
theorem opFseq_cons {T : Type*} [Mul T] [One T] (x : T) (xs : List T) :
    opFseq (x :: xs) = x * opFseq xs := by
  rfl

/-- Over a `MulOneClass`, the `opFseq` product of a singleton list `[x]` equals `x`. -/
theorem opFseq_singleton {T : Type*} [MulOneClass T] (x : T) : opFseq [x] = x :=
  mul_one x

/-- Over a monoid, `opFseq` distributes multiplicatively over list concatenation. -/
theorem opFseq_append {T : Type*} [Monoid T] (xs ys : List T) :
    opFseq (xs ++ ys) = opFseq xs * opFseq ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_assoc]

/-- Over a monoid, `opFseq` agrees with `List.prod`. -/
theorem opFseq_eq_prod {T : Type*} [Monoid T] (fs : List T) : opFseq fs = fs.prod := by
  induction fs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Over a commutative monoid, every entry of `fs` divides `opFseq fs`. -/
private theorem dvd_opFseq_of_mem {R : Type*} [CommMonoid R] {x : R} {fs : List R}
    (hx : x ∈ fs) : x ∣ opFseq fs := by
  rw [opFseq_eq_prod]
  exact List.dvd_prod hx

/-- Predicate asserting that every indexed entry of a finite sequence in a ring with identity is
irreducible in the sense of `RingIrreducible`. -/
def IsIrreducibleFinseq {R : Type*} [Ring R] (fsI : List R) : Prop :=
  ∀ i : Fin fsI.length, RingIrreducible (fsI.get i)

/-- Definitional unfolding of `IsIrreducibleFinseq`. -/
lemma isIrreducibleFinseq_def {R : Type*} [Ring R] (fsI : List R) :
    IsIrreducibleFinseq fsI = (∀ i : Fin fsI.length, RingIrreducible (fsI.get i)) := by
  rfl

/-- Logical characterization of `IsIrreducibleFinseq` by indexed entries. -/
@[grind =]
theorem isIrreducibleFinseq_iff {R : Type*} [Ring R] {fsI : List R} :
    IsIrreducibleFinseq fsI ↔ ∀ i : Fin fsI.length, RingIrreducible (fsI.get i) := by
  rfl

/-- The empty sequence vacuously consists of irreducible elements. -/
@[simp]
theorem isIrreducibleFinseq_nil {R : Type*} [Ring R] : IsIrreducibleFinseq ([] : List R) :=
  fun i ↦ Fin.elim0 i

/-- A sequence `x :: xs` consists of irreducible elements if and only if `x` is irreducible and
`xs` consists of irreducible elements. -/
@[simp]
theorem isIrreducibleFinseq_cons {R : Type*} [Ring R] {x : R} {xs : List R} :
    IsIrreducibleFinseq (x :: xs) ↔ RingIrreducible x ∧ IsIrreducibleFinseq xs := by
  constructor
  · intro h
    exact ⟨h ⟨0, Nat.zero_lt_succ _⟩, fun i ↦ h i.succ⟩
  · rintro ⟨hx, hxs⟩ ⟨k, hk⟩
    cases k with
    | zero => exact hx
    | succ k => exact hxs ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- List membership characterization of `IsIrreducibleFinseq`. -/
theorem isIrreducibleFinseq_iff_forall_mem {R : Type*} [Ring R] {fsI : List R} :
    IsIrreducibleFinseq fsI ↔ ∀ x ∈ fsI, RingIrreducible x := by
  induction fsI with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- Concatenation `xs ++ ys` consists of irreducible elements if and only if both `xs` and `ys`
consist of irreducible elements. -/
theorem isIrreducibleFinseq_append {R : Type*} [Ring R] {xs ys : List R} :
    IsIrreducibleFinseq (xs ++ ys) ↔ IsIrreducibleFinseq xs ∧ IsIrreducibleFinseq ys := by
  simp only [isIrreducibleFinseq_iff_forall_mem, List.mem_append, or_imp, forall_and]

/-! ### Unique Factorization Domains and Equivalence of Irreducibles and Primes -/

/-- A commutative ring with identity is a unique factorization domain if it is an integral domain
and every nonzero non-unit element factors as a product of a finite sequence of irreducible
elements, uniquely up to length-preserving index bijection and `RingAssociates`. -/
def IsUniqueFactorizationDomain (R : Type*) [CommRing R] : Prop :=
  IsDomain R ∧
  ∀ a : R, a ≠ 0 → ¬IsUnit a →
    ∃ fsI : List R, IsIrreducibleFinseq fsI ∧ a = opFseq fsI ∧
      ∀ fsIp : List R, IsIrreducibleFinseq fsIp → a = opFseq fsIp →
        ∃ hlen : fsI.length = fsIp.length,
          ∃ phi : Fin fsI.length → Fin fsI.length, Function.Bijective phi ∧
            ∀ i : Fin fsI.length, RingAssociates (fsIp.get ((phi i).cast hlen)) (fsI.get i)

/-- Definitional unfolding of `IsUniqueFactorizationDomain`. -/
lemma isUniqueFactorizationDomain_def (R : Type*) [CommRing R] :
    IsUniqueFactorizationDomain R =
      (IsDomain R ∧
        ∀ a : R, a ≠ 0 → ¬IsUnit a →
          ∃ fsI : List R, IsIrreducibleFinseq fsI ∧ a = opFseq fsI ∧
            ∀ fsIp : List R, IsIrreducibleFinseq fsIp → a = opFseq fsIp →
              ∃ hlen : fsI.length = fsIp.length,
                ∃ phi : Fin fsI.length → Fin fsI.length, Function.Bijective phi ∧
                  ∀ i : Fin fsI.length,
                    RingAssociates (fsIp.get ((phi i).cast hlen)) (fsI.get i)) := by
  rfl

/-- Logical characterization of `IsUniqueFactorizationDomain`. -/
@[simp, grind =]
theorem isUniqueFactorizationDomain_iff {R : Type*} [CommRing R] :
    IsUniqueFactorizationDomain R ↔
      IsDomain R ∧
        ∀ a : R, a ≠ 0 → ¬IsUnit a →
          ∃ fsI : List R, IsIrreducibleFinseq fsI ∧ a = opFseq fsI ∧
            ∀ fsIp : List R, IsIrreducibleFinseq fsIp → a = opFseq fsIp →
              ∃ hlen : fsI.length = fsIp.length,
                ∃ phi : Fin fsI.length → Fin fsI.length, Function.Bijective phi ∧
                  ∀ i : Fin fsI.length,
                    RingAssociates (fsIp.get ((phi i).cast hlen)) (fsI.get i) := by
  rfl

/-- Every unique factorization domain is an integral domain. -/
theorem IsUniqueFactorizationDomain.isDomain {R : Type*} [CommRing R]
    (hR : IsUniqueFactorizationDomain R) : IsDomain R :=
  hR.1

/-- In a unique factorization domain, every irreducible element is prime. -/
theorem ringPrime_of_ringIrreducible_of_isUniqueFactorizationDomain {R : Type*} [CommRing R]
    (hR : IsUniqueFactorizationDomain R) {p : R} (hp : RingIrreducible p) : RingPrime p := by
  have : IsDomain R := hR.isDomain
  rw [ringPrime_iff]
  refine ⟨hp.ne_zero, hp.not_isUnit, fun a b hdvd ↦ ?_⟩
  by_cases ha0 : a = 0
  · exact Or.inl (ha0 ▸ ringDivides_zero_right hp.ne_zero)
  by_cases hb0 : b = 0
  · exact Or.inr (hb0 ▸ ringDivides_zero_right hp.ne_zero)
  by_cases hua : IsUnit a
  · obtain ⟨u, rfl⟩ := hua
    refine Or.inr (ringDivides_iff_ne_zero_and_dvd.mpr ⟨hp.ne_zero, ?_⟩)
    obtain ⟨q, hpq⟩ := hdvd.dvd
    refine ⟨↑u⁻¹ * q, ?_⟩
    calc
      b = ↑u⁻¹ * (↑u * b) := (Units.inv_mul_cancel_left u b).symm
      _ = ↑u⁻¹ * (p * q) := by rw [hpq]
      _ = p * (↑u⁻¹ * q) := by ring
  by_cases hub : IsUnit b
  · obtain ⟨u, rfl⟩ := hub
    refine Or.inl (ringDivides_iff_ne_zero_and_dvd.mpr ⟨hp.ne_zero, ?_⟩)
    obtain ⟨q, hpq⟩ := hdvd.dvd
    refine ⟨q * ↑u⁻¹, ?_⟩
    calc
      a = a * (↑u * ↑u⁻¹) := by simp
      _ = (a * ↑u) * ↑u⁻¹ := (mul_assoc a _ _).symm
      _ = p * (q * ↑u⁻¹) := by rw [hpq, mul_assoc]
  obtain ⟨_, q, hpq⟩ := ringDivides_iff.mp hdvd
  have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hab0 (by simpa using hpq.symm)
  by_cases huq : IsUnit q
  · have hpq_irr : RingIrreducible (p * q) :=
      ringIrreducible_of_ringAssociates hp
        (ringAssociates_of_eq_mul_isUnit hp.ne_zero huq rfl).symm
    rcases hpq_irr.isUnit_or_isUnit hpq with ha_u | hb_u
    · exact absurd ha_u hua
    · exact absurd hb_u hub
  · have hnab : ¬IsUnit (a * b) := fun hab_u ↦ hua (isUnit_of_mul_isUnit_left hab_u)
    obtain ⟨fsA, hIrA, ha_eq, -⟩ := hR.2 a ha0 hua
    obtain ⟨fsB, hIrB, hb_eq, -⟩ := hR.2 b hb0 hub
    obtain ⟨fsQ, hIrQ, hq_eq, -⟩ := hR.2 q hq0 huq
    obtain ⟨fsI, _, _, huniq⟩ := hR.2 (a * b) hab0 hnab
    have hIr_pq : IsIrreducibleFinseq (p :: fsQ) := isIrreducibleFinseq_cons.mpr ⟨hp, hIrQ⟩
    have hpq_eq : a * b = opFseq (p :: fsQ) := by
      rw [opFseq_cons, ← hq_eq, hpq]
    have hIr_ab : IsIrreducibleFinseq (fsA ++ fsB) :=
      isIrreducibleFinseq_append.mpr ⟨hIrA, hIrB⟩
    have hab_eq : a * b = opFseq (fsA ++ fsB) := by
      rw [opFseq_append, ← ha_eq, ← hb_eq]
    obtain ⟨hlen₁, phi₁, hbij₁, hassoc₁⟩ := huniq (p :: fsQ) hIr_pq hpq_eq
    obtain ⟨hlen₂, phi₂, _, hassoc₂⟩ := huniq (fsA ++ fsB) hIr_ab hab_eq
    have hlen_pos : 0 < fsI.length := by simp [hlen₁]
    obtain ⟨i₀, hi₀⟩ := hbij₁.2 ⟨0, hlen_pos⟩
    have hcast₁ : (phi₁ i₀).cast hlen₁ = ⟨0, Nat.zero_lt_succ _⟩ := by
      ext
      simpa using congrArg Fin.val hi₀
    have hp_assoc_i₀ : RingAssociates p (fsI.get i₀) := by
      have h := hassoc₁ i₀
      rw [hcast₁] at h
      exact h
    let k : Fin (fsA ++ fsB).length := (phi₂ i₀).cast hlen₂
    have hp_assoc_k : RingAssociates p ((fsA ++ fsB).get k) :=
      hp_assoc_i₀.trans (hassoc₂ i₀).symm
    have hp_dvd_k : p ∣ (fsA ++ fsB).get k := (ringAssociates_iff.mp hp_assoc_k).1.dvd
    have hk_mem : (fsA ++ fsB).get k ∈ fsA ++ fsB := List.get_mem (fsA ++ fsB) k
    rcases List.mem_append.mp hk_mem with hkA | hkB
    · refine Or.inl (ringDivides_iff_ne_zero_and_dvd.mpr ⟨hp.ne_zero, ?_⟩)
      rw [ha_eq]
      exact hp_dvd_k.trans (dvd_opFseq_of_mem hkA)
    · refine Or.inr (ringDivides_iff_ne_zero_and_dvd.mpr ⟨hp.ne_zero, ?_⟩)
      rw [hb_eq]
      exact hp_dvd_k.trans (dvd_opFseq_of_mem hkB)

/-- In a unique factorization domain, an element is irreducible if and only if it is prime. -/
theorem ringIrreducible_iff_ringPrime_of_isUniqueFactorizationDomain {R : Type*} [CommRing R]
    (hR : IsUniqueFactorizationDomain R) {p : R} : RingIrreducible p ↔ RingPrime p := by
  have : IsDomain R := hR.isDomain
  exact ⟨ringPrime_of_ringIrreducible_of_isUniqueFactorizationDomain hR,
    ringIrreducible_of_ringPrime⟩

/-! ### Prime Divisibility of Finite Products and Uniqueness Induction -/

/-- If a prime element `p` of a commutative ring divides the finite-sequence product `opFseq fs`,
then `p` divides at least one entry `fs.get i` of the sequence. -/
theorem ringPrime_ringDivides_opFseq {R : Type*} [CommRing R] {p : R} {fs : List R}
    (hp : RingPrime p) (hdvd : RingDivides p (opFseq fs)) :
    ∃ i : Fin fs.length, RingDivides p (fs.get i) := by
  induction fs with
  | nil =>
    obtain ⟨_, x, hpx⟩ := ringDivides_iff.mp hdvd
    exact absurd (isUnit_iff_exists_inv.mpr ⟨x, hpx⟩) hp.not_isUnit
  | cons a fs ih =>
    rw [opFseq_cons] at hdvd
    rcases hp.ringDivides_or_ringDivides hdvd with ha | hfs
    · exact ⟨⟨0, Nat.zero_lt_succ _⟩, ha⟩
    · obtain ⟨i, hi⟩ := ih hfs
      exact ⟨i.succ, hi⟩

/-- Removes the entry at index `j` from a list `l`. -/
private def removeAt {T : Type*} : (l : List T) → Fin l.length → List T
  | _ :: xs, ⟨0, _⟩ => xs
  | x :: xs, ⟨k + 1, hk⟩ => x :: removeAt xs ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private theorem removeAt_length {T : Type*} :
    ∀ (l : List T) (j : Fin l.length), (removeAt l j).length + 1 = l.length
  | _ :: _, ⟨0, _⟩ => rfl
  | _ :: xs, ⟨k + 1, hk⟩ => congrArg (· + 1) (removeAt_length xs ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

private theorem opFseq_eq_mul_removeAt {R : Type*} [CommMonoid R] :
    ∀ (l : List R) (j : Fin l.length), opFseq l = l.get j * opFseq (removeAt l j)
  | _ :: _, ⟨0, _⟩ => rfl
  | x :: xs, ⟨k + 1, hk⟩ => by
    change x * opFseq xs = xs.get ⟨k, Nat.lt_of_succ_lt_succ hk⟩ *
      (x * opFseq (removeAt xs ⟨k, Nat.lt_of_succ_lt_succ hk⟩))
    rw [opFseq_eq_mul_removeAt xs ⟨k, Nat.lt_of_succ_lt_succ hk⟩, mul_left_comm]

/-- Embeds indices of `removeAt l j` back into indices of `l` skipping `j`. -/
private def removeAtIdx {T : Type*} :
    (l : List T) → (j : Fin l.length) → Fin (removeAt l j).length → Fin l.length
  | _ :: _, ⟨0, _⟩, i => i.succ
  | _ :: _, ⟨_ + 1, _⟩, ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
  | _ :: xs, ⟨k + 1, hk⟩, ⟨m + 1, hm⟩ =>
    (removeAtIdx xs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ ⟨m, Nat.lt_of_succ_lt_succ hm⟩).succ

private theorem get_removeAtIdx {T : Type*} :
    ∀ (l : List T) (j : Fin l.length) (i : Fin (removeAt l j).length),
      l.get (removeAtIdx l j i) = (removeAt l j).get i
  | _ :: _, ⟨0, _⟩, _ => rfl
  | _ :: _, ⟨_ + 1, _⟩, ⟨0, _⟩ => rfl
  | _ :: xs, ⟨k + 1, hk⟩, ⟨m + 1, hm⟩ =>
    get_removeAtIdx xs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ ⟨m, Nat.lt_of_succ_lt_succ hm⟩

private theorem removeAtIdx_ne {T : Type*} :
    ∀ (l : List T) (j : Fin l.length) (i : Fin (removeAt l j).length),
      removeAtIdx l j i ≠ j
  | _ :: _, ⟨0, _⟩, i => Fin.succ_ne_zero i
  | _ :: _, ⟨_ + 1, _⟩, ⟨0, _⟩ => fun h ↦ Nat.succ_ne_zero _ (congrArg Fin.val h).symm
  | _ :: xs, ⟨k + 1, hk⟩, ⟨m + 1, hm⟩ => fun h ↦
    removeAtIdx_ne xs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ ⟨m, Nat.lt_of_succ_lt_succ hm⟩
      (Fin.succ_inj.mp h)

private theorem removeAtIdx_injective {T : Type*} :
    ∀ (l : List T) (j : Fin l.length), Function.Injective (removeAtIdx l j)
  | _ :: _, ⟨0, _⟩, _, _, h => Fin.succ_inj.mp h
  | _ :: _, ⟨_ + 1, _⟩, ⟨0, _⟩, ⟨0, _⟩, _ => rfl
  | _ :: _, ⟨_ + 1, _⟩, ⟨0, _⟩, ⟨_ + 1, _⟩, h =>
    absurd (congrArg Fin.val h) (Nat.zero_ne_add_one _)
  | _ :: _, ⟨_ + 1, _⟩, ⟨_ + 1, _⟩, ⟨0, _⟩, h =>
    absurd (congrArg Fin.val h) (Nat.add_one_ne_zero _)
  | _ :: xs, ⟨k + 1, hk⟩, ⟨m₁ + 1, hm₁⟩, ⟨m₂ + 1, hm₂⟩, h => by
    have h' := removeAtIdx_injective xs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (Fin.succ_inj.mp h)
    ext
    exact congrArg (· + 1) (congrArg Fin.val h')

private theorem isIrreducibleFinseq_removeAt {R : Type*} [Ring R] {l : List R}
    (hl : IsIrreducibleFinseq l) (j : Fin l.length) : IsIrreducibleFinseq (removeAt l j) :=
  fun i ↦ get_removeAtIdx l j i ▸ hl (removeAtIdx l j i)

/-- In an integral domain, if a sequence `fsI` of prime elements and a sequence `fsIp` of
irreducible elements have associated products, then their lengths agree and their entries match up
to `RingAssociates` under a bijection of indices. -/
private theorem exists_bijective_of_ringPrime_associated {R : Type*} [CommRing R] [IsDomain R] :
    ∀ (fsI fsIp : List R),
      (∀ i : Fin fsI.length, RingPrime (fsI.get i)) →
      IsIrreducibleFinseq fsIp →
      Associated (opFseq fsI) (opFseq fsIp) →
      ∃ hlen : fsI.length = fsIp.length,
        ∃ phi : Fin fsI.length → Fin fsI.length, Function.Bijective phi ∧
          ∀ i : Fin fsI.length, RingAssociates (fsIp.get ((phi i).cast hlen)) (fsI.get i)
  | [], [], _, _, _ => ⟨rfl, id, Function.bijective_id, fun i ↦ Fin.elim0 i⟩
  | [], b :: bs, _, hIrp, hassoc => by
    have hu : IsUnit (b * opFseq bs) := associated_one_iff_isUnit.mp hassoc.symm
    exact absurd (isUnit_of_mul_isUnit_left hu) (isIrreducibleFinseq_cons.mp hIrp).1.not_isUnit
  | p :: ps, fsIp, hPr, hIrp, hassoc => by
    have hp : RingPrime p := hPr ⟨0, Nat.zero_lt_succ _⟩
    have hps : ∀ i : Fin ps.length, RingPrime (ps.get i) := fun i ↦ hPr i.succ
    obtain ⟨u, hu⟩ := hassoc
    have hdvd : RingDivides p (opFseq fsIp) := by
      refine ringDivides_iff.mpr ⟨hp.ne_zero, opFseq ps * ↑u, ?_⟩
      rw [← mul_assoc, ← opFseq_cons, hu]
    obtain ⟨j, hj_dvd⟩ := ringPrime_ringDivides_opFseq hp hdvd
    have hpj : RingAssociates p (fsIp.get j) :=
      (ringAssociates_or_isUnit_of_ringDivides_ringIrreducible (hIrp j) hj_dvd).resolve_right
        hp.not_isUnit
    have hpj_assoc : Associated p (fsIp.get j) := (ringAssociates_iff_associated.mp hpj).2
    have hprod_assoc : Associated (p * opFseq ps) (fsIp.get j * opFseq (removeAt fsIp j)) := by
      rw [← opFseq_cons, ← opFseq_eq_mul_removeAt fsIp j]
      exact ⟨u, hu⟩
    have hrem_assoc : Associated (opFseq ps) (opFseq (removeAt fsIp j)) :=
      Associated.of_mul_left hprod_assoc hpj_assoc hp.ne_zero
    obtain ⟨hlen', phi', hbij', hassoc'⟩ :=
      exists_bijective_of_ringPrime_associated ps (removeAt fsIp j) hps
        (isIrreducibleFinseq_removeAt hIrp j) hrem_assoc
    have hlen : (p :: ps).length = fsIp.length := by
      have hrem := removeAt_length fsIp j
      simp only [List.length_cons]
      omega
    let phi : Fin (p :: ps).length → Fin (p :: ps).length
      | ⟨0, _⟩ => j.cast hlen.symm
      | ⟨k + 1, hk⟩ =>
        (removeAtIdx fsIp j ((phi' ⟨k, Nat.lt_of_succ_lt_succ hk⟩).cast hlen')).cast hlen.symm
    have hphi_inj : Function.Injective phi := by
      intro a b hab
      have hv := congrArg Fin.val hab
      rcases a with ⟨_ | ka, hka⟩ <;> rcases b with ⟨_ | kb, hkb⟩
      · rfl
      · exfalso
        dsimp [phi] at hv
        exact removeAtIdx_ne fsIp j _ (Fin.ext hv.symm)
      · exfalso
        dsimp [phi] at hv
        exact removeAtIdx_ne fsIp j _ (Fin.ext hv)
      · dsimp [phi] at hv
        have hcast := removeAtIdx_injective fsIp j (Fin.ext hv)
        have hvc := congrArg Fin.val hcast
        have hk := hbij'.1 (Fin.ext hvc)
        ext
        exact congrArg (· + 1) (congrArg Fin.val hk)
    refine ⟨hlen, phi, Finite.injective_iff_bijective.mp hphi_inj, ?_⟩
    rintro ⟨_ | k, hk⟩
    · have h0 : (phi ⟨0, hk⟩).cast hlen = j := by
        ext
        rfl
      change RingAssociates (fsIp.get ((phi ⟨0, hk⟩).cast hlen)) p
      rw [h0]
      exact hpj.symm
    · have hk_eq : (phi ⟨k + 1, hk⟩).cast hlen =
          removeAtIdx fsIp j ((phi' ⟨k, Nat.lt_of_succ_lt_succ hk⟩).cast hlen') := by
        ext
        rfl
      change RingAssociates (fsIp.get ((phi ⟨k + 1, hk⟩).cast hlen))
        (ps.get ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
      rw [hk_eq, get_removeAtIdx]
      exact hassoc' ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Over a commutative ring, `IsUniqueFactorizationDomain R` is equivalent to `IsDomain R`
together with Mathlib's `UniqueFactorizationMonoid R`. -/
theorem isUniqueFactorizationDomain_iff_isDomain_and_uniqueFactorizationMonoid
    {R : Type*} [CommRing R] :
    IsUniqueFactorizationDomain R ↔ IsDomain R ∧ UniqueFactorizationMonoid R := by
  constructor
  · intro hR
    have : IsDomain R := hR.isDomain
    refine ⟨this, UniqueFactorizationMonoid.of_exists_prime_factors fun a ha0 ↦ ?_⟩
    by_cases hua : IsUnit a
    · obtain ⟨u, rfl⟩ := hua
      exact ⟨0, fun _ hb ↦ absurd hb (Multiset.notMem_zero _), ⟨u, by simp⟩⟩
    · obtain ⟨fsI, hIr, ha_eq, -⟩ := hR.2 a ha0 hua
      refine ⟨(fsI : Multiset R), fun b hb ↦ ?_, ?_⟩
      · rw [Multiset.mem_coe] at hb
        have hb_irr : RingIrreducible b := isIrreducibleFinseq_iff_forall_mem.mp hIr b hb
        exact ringPrime_iff_prime.mp
          (ringPrime_of_ringIrreducible_of_isUniqueFactorizationDomain hR hb_irr)
      · rw [Multiset.prod_coe, ← opFseq_eq_prod, ← ha_eq]
        exact Associated.refl a
  · rintro ⟨hdom, hufm⟩
    refine ⟨hdom, fun a ha0 hna ↦ ?_⟩
    obtain ⟨f, hf_irr, hf_prod, _⟩ := (WfDvdMonoid.not_isUnit_iff_exists_factors_eq a ha0).mp hna
    obtain ⟨fsI, rfl⟩ := Quotient.exists_rep f
    have hIr : IsIrreducibleFinseq fsI := by
      rw [isIrreducibleFinseq_iff_forall_mem]
      intro b hb
      exact ringIrreducible_iff_irreducible.mpr (hf_irr b (Multiset.mem_coe.mpr hb))
    have ha_eq : a = opFseq fsI := by
      rw [opFseq_eq_prod, ← Multiset.prod_coe]
      exact hf_prod.symm
    refine ⟨fsI, hIr, ha_eq, fun fsIp hIrp ha_eqp ↦ ?_⟩
    have hPr : ∀ i : Fin fsI.length, RingPrime (fsI.get i) := fun i ↦
      ringPrime_iff_prime.mpr
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp
          (ringIrreducible_iff_irreducible.mp (hIr i)))
    have hassoc : Associated (opFseq fsI) (opFseq fsIp) := by
      rw [← ha_eq, ← ha_eqp]
    exact exists_bijective_of_ringPrime_associated fsI fsIp hPr hIrp hassoc

/-! ### Chains of Ideals, Zorn's Lemma, and Ascending Chains in Principal Ideal Domains -/

/-- The set-theoretic union of a nonempty chain of two-sided ideals in a not-necessarily-unital
ring is the underlying set of a two-sided ideal. -/
theorem chain_twoSidedIdeal_union {R : Type*} [NonUnitalRing R]
    (C : Set (TwoSidedIdeal R)) (hC : IsChain (· ≤ ·) C) (hne : C.Nonempty) :
    ∃ U : TwoSidedIdeal R, (U : Set R) = ⋃ I ∈ C, (I : Set R) := by
  obtain ⟨I₀, hI₀⟩ := hne
  refine ⟨TwoSidedIdeal.mk' (⋃ I ∈ C, (I : Set R))
    (Set.mem_biUnion hI₀ I₀.zero_mem)
    (fun {x y} hx hy ↦ ?_)
    (fun {x} hx ↦ ?_)
    (fun {x y} hy ↦ ?_)
    (fun {x y} hx ↦ ?_), TwoSidedIdeal.coe_mk' _ _ _ _ _ _⟩
  · obtain ⟨I₁, hI₁, hx₁⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨I₂, hI₂, hy₂⟩ := Set.mem_iUnion₂.mp hy
    rcases hC.total hI₁ hI₂ with hle | hle
    · exact Set.mem_biUnion hI₂ (I₂.add_mem (hle hx₁) hy₂)
    · exact Set.mem_biUnion hI₁ (I₁.add_mem hx₁ (hle hy₂))
  · obtain ⟨I, hI, hxI⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_biUnion hI (I.neg_mem hxI)
  · obtain ⟨I, hI, hyI⟩ := Set.mem_iUnion₂.mp hy
    exact Set.mem_biUnion hI (I.mul_mem_left x y hyI)
  · obtain ⟨I, hI, hxI⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_biUnion hI (I.mul_mem_right x y hxI)

/-- The set-theoretic union of a nonempty chain of left ideals in a unital ring is the underlying
set of an ideal. -/
theorem chain_ideal_union {R : Type*} [Ring R]
    (C : Set (Ideal R)) (hC : IsChain (· ≤ ·) C) (hne : C.Nonempty) :
    ∃ U : Ideal R, (U : Set R) = ⋃ I ∈ C, (I : Set R) := by
  obtain ⟨I₀, hI₀⟩ := hne
  refine ⟨{
    carrier := ⋃ I ∈ C, (I : Set R)
    zero_mem' := Set.mem_biUnion hI₀ I₀.zero_mem
    add_mem' := fun {x y} hx hy ↦ by
      obtain ⟨I₁, hI₁, hx₁⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨I₂, hI₂, hy₂⟩ := Set.mem_iUnion₂.mp hy
      rcases hC.total hI₁ hI₂ with hle | hle
      · exact Set.mem_biUnion hI₂ (I₂.add_mem (hle hx₁) hy₂)
      · exact Set.mem_biUnion hI₁ (I₁.add_mem hx₁ (hle hy₂))
    smul_mem' := fun r {x} hx ↦ by
      obtain ⟨I, hI, hxI⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_biUnion hI (I.smul_mem r hxI)
  }, rfl⟩

/-- Every proper ideal `A` of a ring with identity is contained in a maximal ideal, proved via
`chain_ideal_union` and Zorn's lemma on `{B : Ideal R | B ≠ ⊤ ∧ A ≤ B}`. -/
theorem exists_isMaximal_ideal_ge {R : Type*} [Ring R] {A : Ideal R} (hA : A ≠ ⊤) :
    ∃ M : Ideal R, M.IsMaximal ∧ A ≤ M := by
  let S : Set (Ideal R) := {B : Ideal R | B ≠ ⊤ ∧ A ≤ B}
  have hmax : ∃ M, Maximal (· ∈ S) M := by
    refine zorn_le₀ S fun C hCS hC ↦ ?_
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨A, ⟨hA, le_rfl⟩, fun _ hz ↦ False.elim hz⟩
    · obtain ⟨U, hU⟩ := chain_ideal_union C hC hne
      have hU_ne_top : U ≠ ⊤ := by
        intro htop
        have h1 : (1 : R) ∈ (U : Set R) := htop ▸ Submodule.mem_top
        rw [hU] at h1
        obtain ⟨I, hIC, h1I⟩ := Set.mem_iUnion₂.mp h1
        exact (hCS hIC).1 (eq_top_iff.mpr fun r _ ↦ mul_one r ▸ I.smul_mem r h1I)
      have hle_U : ∀ I ∈ C, I ≤ U := fun I hIC x hxI ↦ by
        change x ∈ (U : Set R)
        rw [hU]
        exact Set.mem_biUnion hIC hxI
      obtain ⟨I₀, hI₀⟩ := hne
      exact ⟨U, ⟨hU_ne_top, (hCS hI₀).2.trans (hle_U I₀ hI₀)⟩, hle_U⟩
  obtain ⟨M, ⟨hM_ne_top, hAM⟩, hM_max⟩ := hmax
  refine ⟨M, Ideal.isMaximal_def.mpr ⟨hM_ne_top, fun J hMJ ↦ by_contra fun hJ_ne_top ↦ ?_⟩, hAM⟩
  exact not_le_of_gt hMJ (hM_max ⟨hJ_ne_top, hAM.trans hMJ.le⟩ hMJ.le)

/-- Every ascending chain of principal ideals `(a 0) ≤ (a 1) ≤ ⋯` in a principal ideal ring
stabilizes at some index `n`. -/
theorem stable_chain_span {R : Type*} [CommRing R] [IsPrincipalIdealRing R]
    {a : ℕ → R} (ha : Monotone (fun n ↦ Ideal.span {a n})) :
    ∃ n : ℕ, ∀ j ≥ n, Ideal.span {a j} = Ideal.span {a n} := by
  let f : ℕ → Ideal R := fun n ↦ Ideal.span {a n}
  let C : Set (Ideal R) := Set.range f
  have hC : IsChain (· ≤ ·) C := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact (le_total i j).imp (fun hij ↦ ha hij) (fun hji ↦ ha hji)
  obtain ⟨U, hU⟩ := chain_ideal_union C hC ⟨f 0, 0, rfl⟩
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal U).principal
  rw [Ideal.submodule_span_eq] at hd
  have hd_mem : d ∈ (U : Set R) := hd ▸ Ideal.subset_span rfl
  rw [hU] at hd_mem
  obtain ⟨_, ⟨n, rfl⟩, hdn⟩ := Set.mem_iUnion₂.mp hd_mem
  have hU_le : U ≤ f n := hd ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hdn)
  refine ⟨n, fun j hj ↦ le_antisymm ?_ (ha hj)⟩
  refine le_trans (fun x hxj ↦ ?_) hU_le
  change x ∈ (U : Set R)
  rw [hU]
  exact Set.mem_biUnion ⟨j, rfl⟩ hxj

/-- Every nonzero non-unit element of a principal ideal domain has an irreducible divisor in the
sense of `RingDivides`. -/
theorem exists_ringIrreducible_ringDivides {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {a : R} (ha0 : a ≠ 0) (hna : ¬IsUnit a) :
    ∃ c : R, RingIrreducible c ∧ RingDivides c a := by
  have ha_ne_top : Ideal.span {a} ≠ ⊤ := mt (isUnit_iff_span_eq_top a).mpr hna
  obtain ⟨M, hM_max, haM⟩ := exists_isMaximal_ideal_ge ha_ne_top
  obtain ⟨c, rfl⟩ := (IsPrincipalIdealRing.principal M).principal
  rw [Ideal.submodule_span_eq] at hM_max haM
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_zero, le_bot_iff, Ideal.span_singleton_eq_bot] at haM
    exact ha0 haM
  have hc_irr : RingIrreducible c :=
    (ringIrreducible_iff_maximal_properPrincipalIdeal hc0).mpr
      ((maximal_properPrincipalIdeal_iff_isMaximal c).mpr hM_max)
  exact ⟨c, hc_irr, (ringDivides_iff_span_le hc0 a).mpr haM⟩

/-- The set of nonzero non-unit elements of a commutative ring `R` that do not admit a finite
factorization into `RingIrreducible` elements. -/
def nonFactElSet (R : Type*) [CommRing R] : Set R :=
  {x : R | x ≠ 0 ∧ ¬IsUnit x ∧ ¬∃ fsI : List R, IsIrreducibleFinseq fsI ∧ x = opFseq fsI}

/-- Definitional unfolding of `nonFactElSet`. -/
lemma nonFactElSet_def (R : Type*) [CommRing R] :
    nonFactElSet R =
      {x : R | x ≠ 0 ∧ ¬IsUnit x ∧ ¬∃ fsI : List R, IsIrreducibleFinseq fsI ∧ x = opFseq fsI} := by
  rfl

/-- Membership characterization for `nonFactElSet`. -/
@[simp, grind =]
theorem mem_nonFactElSet_iff {R : Type*} [CommRing R] {x : R} :
    x ∈ nonFactElSet R ↔
      x ≠ 0 ∧ ¬IsUnit x ∧ ¬∃ fsI : List R, IsIrreducibleFinseq fsI ∧ x = opFseq fsI := by
  rfl

/-- For any hypothetical element `x` of `nonFactElSet R` in a principal ideal domain `R`, dividing
out an irreducible factor produces an element `y : nonFactElSet R` whose principal ideal strictly
contains `(x)`. -/
theorem exists_strict_span_gt_mem_nonFactElSet {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (x : nonFactElSet R) :
    ∃ y : nonFactElSet R, Ideal.span {(x : R)} < Ideal.span {(y : R)} := by
  obtain ⟨hx0, hnxu, hnxfac⟩ := mem_nonFactElSet_iff.mp x.2
  obtain ⟨c, hc_irr, hc_dvd⟩ := exists_ringIrreducible_ringDivides hx0 hnxu
  obtain ⟨_, y, hcy⟩ := ringDivides_iff.mp hc_dvd
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hx0 (by simpa using hcy.symm)
  have hnyu : ¬IsUnit y := by
    intro huy
    have hx_irr : RingIrreducible (x : R) :=
      ringIrreducible_of_ringAssociates hc_irr
        (ringAssociates_of_eq_mul_isUnit hc_irr.ne_zero huy hcy.symm).symm
    exact hnxfac ⟨[(x : R)], isIrreducibleFinseq_cons.mpr ⟨hx_irr, isIrreducibleFinseq_nil⟩,
      (opFseq_singleton (x : R)).symm⟩
  have hnyfac : ¬∃ fsI : List R, IsIrreducibleFinseq fsI ∧ y = opFseq fsI := by
    rintro ⟨fsI, hfsI, hy_eq⟩
    exact hnxfac ⟨c :: fsI, isIrreducibleFinseq_cons.mpr ⟨hc_irr, hfsI⟩, by
      rw [opFseq_cons, ← hy_eq, hcy]⟩
  have hy_dvd_x : RingDivides y (x : R) :=
    ringDivides_iff.mpr ⟨hy0, c, mul_comm y c ▸ hcy⟩
  have hspan_le : Ideal.span {(x : R)} ≤ Ideal.span {y} :=
    (ringDivides_iff_span_le hy0 (x : R)).mp hy_dvd_x
  have hspan_ne : Ideal.span {(x : R)} ≠ Ideal.span {y} := by
    intro heq
    have hx_dvd_y : RingDivides (x : R) y :=
      (ringDivides_iff_span_le hx0 y).mpr heq.symm.le
    obtain ⟨_, d, hxd⟩ := ringDivides_iff.mp hx_dvd_y
    have hcd : c * d = 1 := by
      apply mul_left_cancel₀ hy0
      calc
        y * (c * d) = (c * y) * d := by ring
        _ = y * 1 := by rw [hcy, hxd, mul_one]
    exact hc_irr.not_isUnit (isUnit_iff_exists_inv.mpr ⟨d, hcd⟩)
  exact ⟨⟨y, mem_nonFactElSet_iff.mpr ⟨hy0, hnyu, hnyfac⟩⟩, lt_of_le_of_ne hspan_le hspan_ne⟩

/-- Recursive sequence in `nonFactElSet R` starting at `a` whose generated principal ideals form a
strictly ascending chain. -/
noncomputable def nonFactChain {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (a : nonFactElSet R) : ℕ → nonFactElSet R
  | 0 => a
  | n + 1 => Classical.choose (exists_strict_span_gt_mem_nonFactElSet (nonFactChain a n))

/-- Base step of `nonFactChain`. -/
@[simp]
theorem nonFactChain_zero {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (a : nonFactElSet R) : nonFactChain a 0 = a := by
  rfl

/-- Each step of `nonFactChain` strictly enlarges the generated principal ideal. -/
theorem nonFactChain_succ_spec {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (a : nonFactElSet R) (n : ℕ) :
    Ideal.span {(nonFactChain a n : R)} < Ideal.span {(nonFactChain a (n + 1) : R)} :=
  Classical.choose_spec (exists_strict_span_gt_mem_nonFactElSet (nonFactChain a n))

/-- The principal ideals generated along `nonFactChain a` form a strictly monotone sequence. -/
theorem strictMono_span_nonFactChain {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (a : nonFactElSet R) :
    StrictMono (fun n ↦ Ideal.span {(nonFactChain a n : R)}) :=
  strictMono_nat_of_lt_succ (nonFactChain_succ_spec a)

/-- In every principal ideal domain `R`, the set `nonFactElSet R` of unfactorizable nonzero
non-unit elements is empty. -/
theorem nonFactElSet_eq_empty (R : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    nonFactElSet R = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  let a : nonFactElSet R := ⟨x, hx⟩
  obtain ⟨n, hn⟩ := stable_chain_span (strictMono_span_nonFactChain a).monotone
  exact (ne_of_gt (nonFactChain_succ_spec a n)) (hn (n + 1) (Nat.le_succ n))

/-! ### Principal Ideal Domains Are Unique Factorization Domains -/

/-- Every principal ideal domain is a unique factorization domain. -/
theorem isUniqueFactorizationDomain_of_isPrincipalIdealRing (R : Type*) [CommRing R]
    [IsDomain R] [IsPrincipalIdealRing R] : IsUniqueFactorizationDomain R := by
  refine ⟨inferInstance, fun a ha0 hna ↦ ?_⟩
  have ha_not_mem : a ∉ nonFactElSet R := by
    rw [nonFactElSet_eq_empty R]
    exact Set.notMem_empty a
  rw [mem_nonFactElSet_iff] at ha_not_mem
  push Not at ha_not_mem
  obtain ⟨fsI, hfsI, ha_eq⟩ := ha_not_mem ha0 hna
  refine ⟨fsI, hfsI, ha_eq, fun fsIp hfsIp ha_eqp ↦ ?_⟩
  have hPr : ∀ i : Fin fsI.length, RingPrime (fsI.get i) := fun i ↦
    ringPrime_iff_ringIrreducible_of_isPrincipalIdealRing.mpr (hfsI i)
  have hassoc : Associated (opFseq fsI) (opFseq fsIp) := by
    rw [← ha_eq, ← ha_eqp]
  exact exists_bijective_of_ringPrime_associated fsI fsIp hPr hfsIp hassoc

/-- The ring of integers $\mathbb{Z}$ is a unique factorization domain. -/
theorem isUniqueFactorizationDomain_int : IsUniqueFactorizationDomain ℤ :=
  isUniqueFactorizationDomain_of_isPrincipalIdealRing ℤ

end Papers.arxiv_2404_14920
