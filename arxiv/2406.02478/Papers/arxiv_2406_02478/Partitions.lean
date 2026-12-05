module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "A Schur-Weyl duality
   analogue based on a commutative bilinear operation", arXiv:2406.02478v1,
   https://arxiv.org/abs/2406.02478v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Sym.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import TauCeti.Data.Sym.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Sym.Card
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.Combinatorics.Young.Partitions

/-!
# Bounded Partitions and Symmetric Group Orbits

This module formalizes integer partitions of fixed length `k` with parts bounded by `n`
(i.e. partitions `λ` with `ℓ(λ) = k` and `ℓ(λ^T) ≤ n`), their stars-and-bars bijection with
`Sym (Fin n) k`, the diagonal action of `Equiv.Perm (Fin n)`, and the equivalence relation `∼` on
pairs of bounded partitions together with its multiplicity-multiset invariant.

## Main declarations

* `BoundedPartition`: integer partition `λ` with `k` parts and conjugate length at most `n`.
* `boundedPartitionEquivSym`: equivalence `BoundedPartition k n ≃ Sym (Fin n) k`, yielding the
  cardinality formula `(n + k - 1).choose (n - 1)` for `0 < n`.
* `BoundedPartition.partMult`, `BoundedPartition.partMultFin`: multiplicities of parts.
* `BoundedPartition.permAct` and `MulAction (Equiv.Perm (Fin n)) (BoundedPartition k n)`.
* `pairSim`, `pairSimSetoid`, `OrbitClass`: the `Equiv.Perm (Fin n)`-orbit relation on pairs of
  bounded partitions, characterized by `orbitMultiset` and `orbitMultisetPos`.

## Source correspondence

* `CommutativeTensorV91.tex`, lines 152--163, 218--238, 346--352: `BoundedPartition`,
  `boundedPartitionEquivSym`, `card_boundedPartition_eq_choose`.
* `CommutativeTensorV91.tex`, lines 412--420, 478--490: `BoundedPartition.partMult`,
  `BoundedPartition.permAct`, `pairSim`, `OrbitClass`.
-/

@[expose] public section

namespace Papers.arxiv_2406_02478

/-! ### Bounded partitions -/

/-- A partition `p` has conjugate length at most `n` if and only if every part of `p` is at most
`n`. -/
theorem conjugate_card_parts_le_iff_forall_le {m n : ℕ} (p : m.Partition) :
    p.conjugate.parts.card ≤ n ↔ ∀ i ∈ p.parts, i ≤ n := by
  have hcol : p.conjugate.parts.card = (YoungDiagram.ofPartition p).rowLen 0 := by
    rw [← YoungDiagram.colLen_zero_ofPartition p.conjugate, YoungDiagram.ofPartition_conjugate,
      YoungDiagram.colLen_transpose]
  rw [← not_lt, hcol, ← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen,
    YoungDiagram.colLen_ofPartition, Multiset.card_pos_iff_exists_mem]
  simp only [Multiset.mem_filter, not_exists, not_and, not_lt]

/-- An integer partition `λ` of length `k` whose conjugate has length at most `n`, equivalently
whose parts lie in `{1, ..., n}`. -/
@[ext]
structure BoundedPartition (k n : ℕ) where
  /-- The integer being partitioned. -/
  sum : ℕ
  /-- The underlying integer partition of `sum`. -/
  partition : Nat.Partition sum
  /-- The number of parts of `partition` equals `k`. -/
  card_parts_eq : partition.parts.card = k
  /-- The number of parts of the conjugate partition is at most `n`. -/
  conjugate_card_parts_le : partition.conjugate.parts.card ≤ n
deriving DecidableEq

namespace BoundedPartition

/-- Every part of a `BoundedPartition k n` is at most `n`. -/
theorem mem_parts_le {k n : ℕ} (lam : BoundedPartition k n) {p : ℕ}
    (hp : p ∈ lam.partition.parts) : p ≤ n :=
  (conjugate_card_parts_le_iff_forall_le lam.partition).mp lam.conjugate_card_parts_le p hp

/-- Every part of a `BoundedPartition k n` is positive. -/
theorem mem_parts_pos {k n : ℕ} (lam : BoundedPartition k n) {p : ℕ}
    (hp : p ∈ lam.partition.parts) : 0 < p :=
  lam.partition.parts_pos hp

/-- Two bounded partitions with the same parameters are equal if their multisets of parts are
equal. -/
theorem ext_parts {k n : ℕ} {lam mu : BoundedPartition k n}
    (h : lam.partition.parts = mu.partition.parts) : lam = mu := by
  have hsum : lam.sum = mu.sum := by
    rw [← lam.partition.parts_sum, ← mu.partition.parts_sum, h]
  rcases lam with ⟨s₁, p₁, hc₁, hconj₁⟩
  rcases mu with ⟨s₂, p₂, hc₂, hconj₂⟩
  dsimp at hsum h
  subst hsum
  congr 1
  exact Nat.Partition.ext h

/-- Construct a `BoundedPartition` from a list of parts in `{1, ..., n}`. -/
def ofList {n : ℕ} (l : List ℕ) (hlpos : ∀ x ∈ l, 0 < x) (hlle : ∀ x ∈ l, x ≤ n) :
    BoundedPartition l.length n where
  sum := l.sum
  partition :=
    { parts := (l : Multiset ℕ)
      parts_pos := fun {i} hi => hlpos i (Multiset.mem_coe.mp hi)
      parts_sum := by simp }
  card_parts_eq := by simp
  conjugate_card_parts_le := by
    rw [conjugate_card_parts_le_iff_forall_le]
    intro i hi
    exact hlle i (Multiset.mem_coe.mp hi)

/-- The parts multiset of `BoundedPartition.ofList l` is the multiset cast of `l`. -/
@[simp]
theorem ofList_parts {n : ℕ} (l : List ℕ) (hlpos : ∀ x ∈ l, 0 < x) (hlle : ∀ x ∈ l, x ≤ n) :
    (ofList l hlpos hlle).partition.parts = (l : Multiset ℕ) :=
  rfl

end BoundedPartition

/-! ### Stars-and-bars equivalence with `Sym (Fin n) k` -/

private theorem fin_val_succ_injective (n : ℕ) :
    Function.Injective (fun i : Fin n => i.1 + 1) :=
  fun _ _ h => Fin.ext (Nat.succ.inj h)

/-- Equivalence between `BoundedPartition k n` and unordered `k`-tuples in `Fin n`, sending each
part `p ∈ {1, ..., n}` to `p - 1 : Fin n`. -/
def boundedPartitionEquivSym (k n : ℕ) : BoundedPartition k n ≃ Sym (Fin n) k where
  toFun lam :=
    Sym.mk
      (lam.partition.parts.attach.map fun p =>
        ⟨p.1 - 1, by
          have hpos := lam.mem_parts_pos p.2
          have hle := lam.mem_parts_le p.2
          omega⟩)
      (by simp [lam.card_parts_eq])
  invFun s :=
    { sum := ((s : Multiset (Fin n)).map (fun i : Fin n => i.1 + 1)).sum
      partition :=
        { parts := (s : Multiset (Fin n)).map (fun i : Fin n => i.1 + 1)
          parts_pos := by
            intro i hi
            rw [Multiset.mem_map] at hi
            obtain ⟨j, _, rfl⟩ := hi
            exact Nat.succ_pos _
          parts_sum := rfl }
      card_parts_eq := by simp
      conjugate_card_parts_le := by
        rw [conjugate_card_parts_le_iff_forall_le]
        intro i hi
        rw [Multiset.mem_map] at hi
        obtain ⟨j, _, rfl⟩ := hi
        exact j.isLt }
  left_inv lam := by
    apply BoundedPartition.ext_parts
    dsimp only
    rw [Sym.coe_mk, Multiset.map_map]
    have hcongr :
        lam.partition.parts.attach.map
            ((fun i : Fin n => i.1 + 1) ∘
              fun p : { x // x ∈ lam.partition.parts } =>
                (⟨p.1 - 1, by
                  have hpos := lam.mem_parts_pos p.2
                  have hle := lam.mem_parts_le p.2
                  omega⟩ : Fin n)) =
          lam.partition.parts.attach.map Subtype.val := by
      refine Multiset.map_congr rfl fun p _ => ?_
      have hpos := lam.mem_parts_pos p.2
      dsimp
      omega
    rw [hcongr, Multiset.attach_map_val]
  right_inv s := by
    apply Sym.coe_injective
    apply Multiset.map_injective (fin_val_succ_injective n)
    dsimp only
    rw [Sym.coe_mk, Multiset.map_map]
    have hcongr :
        ((s : Multiset (Fin n)).map (fun i : Fin n => i.1 + 1)).attach.map
            ((fun i : Fin n => i.1 + 1) ∘ fun p =>
              (⟨p.1 - 1, by
                have hpos : 0 < p.1 := by
                  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp p.2
                  omega
                have hle : p.1 ≤ n := by
                  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp p.2
                  omega
                omega⟩ : Fin n)) =
          ((s : Multiset (Fin n)).map (fun i : Fin n => i.1 + 1)).attach.map Subtype.val := by
      refine Multiset.map_congr rfl fun p _ => ?_
      obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp p.2
      dsimp
      omega
    rw [hcongr, Multiset.attach_map_val]

/-- Mapping `i ↦ i.1 + 1` over the multiset of `boundedPartitionEquivSym k n lam` recovers
`lam.partition.parts`. -/
@[simp]
theorem coe_boundedPartitionEquivSym_apply {k n : ℕ} (lam : BoundedPartition k n) :
    ((boundedPartitionEquivSym k n lam : Sym (Fin n) k) : Multiset (Fin n)).map
        (fun i : Fin n => i.1 + 1) =
      lam.partition.parts :=
  congrArg (fun x : BoundedPartition k n => x.partition.parts)
    ((boundedPartitionEquivSym k n).left_inv lam)

/-- The parts multiset of `(boundedPartitionEquivSym k n).symm s` is the image of `s` under
`i ↦ i.1 + 1`. -/
@[simp]
theorem boundedPartitionEquivSym_symm_apply_parts {k n : ℕ} (s : Sym (Fin n) k) :
    ((boundedPartitionEquivSym k n).symm s).partition.parts =
      (s : Multiset (Fin n)).map (fun i : Fin n => i.1 + 1) :=
  rfl

/-- `BoundedPartition k n` is finite via the equivalence `boundedPartitionEquivSym k n`. -/
instance instFintypeBoundedPartition (k n : ℕ) : Fintype (BoundedPartition k n) :=
  Fintype.ofEquiv _ (boundedPartitionEquivSym k n).symm

/-- The number of bounded partitions of length `k` with parts at most `n` is `Nat.multichoose n k`.
-/
theorem card_boundedPartition (k n : ℕ) :
    Fintype.card (BoundedPartition k n) = Nat.multichoose n k := by
  rw [Fintype.card_congr (boundedPartitionEquivSym k n)]
  exact Sym.card_sym_fin_eq_multichoose n k

/-- For `n > 0`, the number of bounded partitions of length `k` with parts at most `n` equals
`Nat.choose (n + k - 1) (n - 1)`. -/
theorem card_boundedPartition_eq_choose (k : ℕ) {n : ℕ} (hn : 0 < n) :
    Fintype.card (BoundedPartition k n) = (n + k - 1).choose (n - 1) := by
  rw [card_boundedPartition, Nat.multichoose_eq, ← Nat.choose_symm (by omega)]
  congr 1
  omega

/-! ### Multiplicities and the `S_n` action -/

namespace BoundedPartition

/-- Multiplicity of `j` as a part of `lam`. -/
def partMult {k n : ℕ} (lam : BoundedPartition k n) (j : ℕ) : ℕ :=
  lam.partition.parts.count j

/-- Unfolding lemma for `BoundedPartition.partMult`. -/
theorem partMult_def {k n : ℕ} (lam : BoundedPartition k n) (j : ℕ) :
    lam.partMult j = lam.partition.parts.count j :=
  rfl

/-- Multiplicity of `i.1 + 1` as a part of `lam`, indexed by `i : Fin n`. -/
def partMultFin {k n : ℕ} (lam : BoundedPartition k n) (i : Fin n) : ℕ :=
  lam.partition.parts.count (i.1 + 1)

/-- Unfolding lemma for `BoundedPartition.partMultFin`. -/
theorem partMultFin_def {k n : ℕ} (lam : BoundedPartition k n) (i : Fin n) :
    lam.partMultFin i = lam.partition.parts.count (i.1 + 1) :=
  rfl

/-- The part multiplicity `lam.partMultFin i` equals the multiplicity of `i` in
`boundedPartitionEquivSym k n lam`. -/
theorem partMultFin_eq_count {k n : ℕ} (lam : BoundedPartition k n) (i : Fin n) :
    lam.partMultFin i = (boundedPartitionEquivSym k n lam : Multiset (Fin n)).count i := by
  rw [partMultFin, ← coe_boundedPartitionEquivSym_apply lam,
    Multiset.count_map_eq_count' _ _ (fin_val_succ_injective n)]

/-- Two bounded partitions in `BoundedPartition k n` are equal if and only if they have the same
`partMultFin` values at every `i : Fin n`. -/
theorem ext_iff_partMultFin {k n : ℕ} {lam mu : BoundedPartition k n} :
    lam = mu ↔ ∀ i : Fin n, lam.partMultFin i = mu.partMultFin i := by
  constructor
  · rintro rfl _
    rfl
  · intro h
    apply (boundedPartitionEquivSym k n).injective
    apply Sym.coe_injective
    rw [Multiset.ext]
    intro i
    rw [← partMultFin_eq_count, ← partMultFin_eq_count]
    exact h i

/-- The multiplicity of `j` in `BoundedPartition.ofList l` equals `l.count j`. -/
theorem ofList_partMult {n : ℕ} (l : List ℕ) (hlpos : ∀ x ∈ l, 0 < x) (hlle : ∀ x ∈ l, x ≤ n)
    (j : ℕ) : (ofList l hlpos hlle).partMult j = l.count j := by
  simp [partMult]

/-- The multiplicity of `i.1 + 1` in `BoundedPartition.ofList l` equals `l.count (i.1 + 1)`. -/
theorem ofList_partMultFin {n : ℕ} (l : List ℕ) (hlpos : ∀ x ∈ l, 0 < x)
    (hlle : ∀ x ∈ l, x ≤ n) (i : Fin n) :
    (ofList l hlpos hlle).partMultFin i = l.count (i.1 + 1) := by
  simp [partMultFin]

/-- Action of a permutation `σ : Equiv.Perm (Fin n)` on `BoundedPartition k n`, induced by
permuting part values in `{1, ..., n}`. -/
def permAct {k n : ℕ} (σ : Equiv.Perm (Fin n)) (lam : BoundedPartition k n) :
    BoundedPartition k n :=
  (boundedPartitionEquivSym k n).symm (Sym.map σ (boundedPartitionEquivSym k n lam))

/-- Unfolding lemma for `BoundedPartition.permAct`. -/
theorem permAct_def {k n : ℕ} (σ : Equiv.Perm (Fin n)) (lam : BoundedPartition k n) :
    permAct σ lam =
      (boundedPartitionEquivSym k n).symm (Sym.map σ (boundedPartitionEquivSym k n lam)) :=
  rfl

/-- The parts multiset of `permAct σ lam` is obtained by mapping `p ∈ lam.partition.parts` to
`(σ ⟨p - 1, _⟩).1 + 1` when `0 < p ∧ p ≤ n` and leaving `p` unchanged otherwise. -/
theorem permAct_parts {k n : ℕ} (σ : Equiv.Perm (Fin n)) (lam : BoundedPartition k n) :
    (permAct σ lam).partition.parts =
      lam.partition.parts.map fun p =>
        if h : 0 < p ∧ p ≤ n then (σ ⟨p - 1, by omega⟩).1 + 1 else p := by
  rw [permAct, boundedPartitionEquivSym_symm_apply_parts, Sym.coe_map, Multiset.map_map]
  have hcoe : (boundedPartitionEquivSym k n lam : Multiset (Fin n)) =
      lam.partition.parts.attach.map fun p =>
        ⟨p.1 - 1, by
          have hpos := lam.mem_parts_pos p.2
          have hle := lam.mem_parts_le p.2
          omega⟩ :=
    rfl
  rw [hcoe, Multiset.map_map]
  conv_rhs => rw [← lam.partition.parts.attach_map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ => ?_
  have hpos := lam.mem_parts_pos p.2
  have hle := lam.mem_parts_le p.2
  simp [hpos, hle]

/-- The parts multiset of `permAct σ lam` equals the underlying multiset of
`boundedPartitionEquivSym k n lam` mapped by `i ↦ (σ i).1 + 1`. -/
theorem permAct_parts_eq_map_sym {k n : ℕ} (σ : Equiv.Perm (Fin n)) (lam : BoundedPartition k n) :
    (permAct σ lam).partition.parts =
      (boundedPartitionEquivSym k n lam : Multiset (Fin n)).map fun i : Fin n => (σ i).1 + 1 := by
  rw [permAct, boundedPartitionEquivSym_symm_apply_parts, Sym.coe_map, Multiset.map_map]
  rfl

/-- The left group action of `Equiv.Perm (Fin n)` on `BoundedPartition k n` given by
`BoundedPartition.permAct`. -/
instance instMulActionPerm (k n : ℕ) : MulAction (Equiv.Perm (Fin n)) (BoundedPartition k n) where
  smul := permAct
  one_smul lam := by
    change permAct 1 lam = lam
    rw [permAct]
    have hmap : Sym.map (1 : Equiv.Perm (Fin n)) (boundedPartitionEquivSym k n lam) =
        boundedPartitionEquivSym k n lam := Sym.map_id' _
    rw [hmap, Equiv.symm_apply_apply]
  mul_smul σ τ lam := by
    change permAct (σ * τ) lam = permAct σ (permAct τ lam)
    simp only [permAct, Equiv.apply_symm_apply]
    congr 1
    rw [Sym.map_map]
    rfl

/-- The stars-and-bars bijection `boundedPartitionEquivSym k n` intertwines the
`Equiv.Perm (Fin n)`-action on `BoundedPartition k n` with `Sym.map`. -/
@[simp]
theorem boundedPartitionEquivSym_smul {k n : ℕ} (σ : Equiv.Perm (Fin n))
    (lam : BoundedPartition k n) :
    boundedPartitionEquivSym k n (σ • lam) = Sym.map σ (boundedPartitionEquivSym k n lam) :=
  (boundedPartitionEquivSym k n).apply_symm_apply _

/-- Acting by `σ` moves the multiplicity of part `i.1 + 1` to part `(σ i).1 + 1`. -/
@[simp]
theorem partMultFin_smul {k n : ℕ} (σ : Equiv.Perm (Fin n)) (lam : BoundedPartition k n)
    (i : Fin n) : (σ • lam).partMultFin (σ i) = lam.partMultFin i := by
  rw [partMultFin_eq_count, boundedPartitionEquivSym_smul, Sym.coe_map,
    Multiset.count_map_eq_count' σ _ σ.injective, ← partMultFin_eq_count]

/-- The multiplicity of `i.1 + 1` in `σ • lam` equals the multiplicity of `(σ⁻¹ i).1 + 1` in
`lam`. -/
theorem partMultFin_smul_inv {k n : ℕ} (σ : Equiv.Perm (Fin n)) (lam : BoundedPartition k n)
    (i : Fin n) : (σ • lam).partMultFin i = lam.partMultFin (σ⁻¹ i) := by
  simpa using partMultFin_smul σ lam (σ⁻¹ i)

end BoundedPartition

/-! ### Diagonal `S_n`-equivalence on pairs of bounded partitions -/

/-- Equivalence relation `∼` on pairs of bounded partitions `(a, b)` and `(c, d)`: there exists
`σ ∈ S_n` such that `a = σ • c` and `b = σ • d`. -/
def pairSim (k n : ℕ) (p q : BoundedPartition k n × BoundedPartition k n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), p.1 = σ • q.1 ∧ p.2 = σ • q.2

/-- Unfolding lemma for `pairSim`. -/
theorem pairSim_def (k n : ℕ) (p q : BoundedPartition k n × BoundedPartition k n) :
    pairSim k n p q ↔ ∃ σ : Equiv.Perm (Fin n), p.1 = σ • q.1 ∧ p.2 = σ • q.2 :=
  Iff.rfl

/-- `pairSim k n` is an equivalence relation on `BoundedPartition k n × BoundedPartition k n`. -/
theorem pairSim_equivalence (k n : ℕ) : Equivalence (pairSim k n) where
  refl p := ⟨1, (one_smul _ _).symm, (one_smul _ _).symm⟩
  symm := by
    rintro p q ⟨σ, h₁, h₂⟩
    exact ⟨σ⁻¹, (inv_smul_eq_iff.mpr h₁).symm, (inv_smul_eq_iff.mpr h₂).symm⟩
  trans := by
    rintro p q r ⟨σ, hp₁, hp₂⟩ ⟨τ, hq₁, hq₂⟩
    exact ⟨σ * τ, by rw [mul_smul, ← hq₁, hp₁], by rw [mul_smul, ← hq₂, hp₂]⟩

/-- The `Setoid` on `BoundedPartition k n × BoundedPartition k n` induced by `pairSim`. -/
def pairSimSetoid (k n : ℕ) : Setoid (BoundedPartition k n × BoundedPartition k n) where
  r := pairSim k n
  iseqv := pairSim_equivalence k n

/-- Orbit classes of pairs of bounded partitions under the diagonal `Equiv.Perm (Fin n)` action. -/
abbrev OrbitClass (k n : ℕ) : Type :=
  Quotient (pairSimSetoid k n)

/-- The multiset of joint part-multiplicity pairs `{(m_{i+1}(a), m_{i+1}(b)) : i ∈ Fin n}` of a
pair `(a, b)` of bounded partitions. -/
def orbitMultiset {k n : ℕ} (p : BoundedPartition k n × BoundedPartition k n) : Multiset (ℕ × ℕ) :=
  Finset.univ.val.map fun i : Fin n => (p.1.partMultFin i, p.2.partMultFin i)

/-- Unfolding lemma for `orbitMultiset`. -/
theorem orbitMultiset_def {k n : ℕ} (p : BoundedPartition k n × BoundedPartition k n) :
    orbitMultiset p =
      Finset.univ.val.map (fun i : Fin n => (p.1.partMultFin i, p.2.partMultFin i)) :=
  rfl

/-- The cardinality of `orbitMultiset p` equals `n`. -/
@[simp]
theorem card_orbitMultiset {k n : ℕ} (p : BoundedPartition k n × BoundedPartition k n) :
    (orbitMultiset p).card = n := by
  simp [orbitMultiset]

/-- `orbitMultiset p` equals the multiset underlying `Sym.ofFn` applied to the multiplicity-pair
function on `Fin n`. -/
theorem orbitMultiset_eq_coe_ofFn {k n : ℕ} (p : BoundedPartition k n × BoundedPartition k n) :
    orbitMultiset p =
      (Sym.ofFn fun i : Fin n => (p.1.partMultFin i, p.2.partMultFin i) : Multiset (ℕ × ℕ)) := by
  rw [orbitMultiset, Sym.coe_ofFn, Fin.univ_val_map]

/-- Two pairs of bounded partitions are `pairSim`-equivalent if and only if they have the same
multiset of joint multiplicity pairs. -/
theorem pairSim_iff_orbitMultiset_eq {k n : ℕ}
    (p q : BoundedPartition k n × BoundedPartition k n) :
    pairSim k n p q ↔ orbitMultiset p = orbitMultiset q := by
  rw [orbitMultiset_eq_coe_ofFn, orbitMultiset_eq_coe_ofFn, Sym.coe_inj, Sym.ofFn_eq_ofFn_iff]
  constructor
  · rintro ⟨σ, h₁, h₂⟩
    refine ⟨σ, funext fun i => ?_⟩
    dsimp [Function.comp]
    rw [h₁, h₂, BoundedPartition.partMultFin_smul, BoundedPartition.partMultFin_smul]
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, ?_, ?_⟩
    · rw [BoundedPartition.ext_iff_partMultFin]
      intro i
      have hi := congrFun hσ (σ⁻¹ i)
      dsimp [Function.comp] at hi
      simp only [Equiv.apply_symm_apply, Prod.mk.injEq] at hi
      rw [BoundedPartition.partMultFin_smul_inv]
      exact hi.1
    · rw [BoundedPartition.ext_iff_partMultFin]
      intro i
      have hi := congrFun hσ (σ⁻¹ i)
      dsimp [Function.comp] at hi
      simp only [Equiv.apply_symm_apply, Prod.mk.injEq] at hi
      rw [BoundedPartition.partMultFin_smul_inv]
      exact hi.2

/-- The multiset of nonzero joint part-multiplicity pairs of `(a, b)`. -/
def orbitMultisetPos {k n : ℕ} (p : BoundedPartition k n × BoundedPartition k n) :
    Multiset (ℕ × ℕ) :=
  (orbitMultiset p).filter (· ≠ (0, 0))

/-- Unfolding lemma for `orbitMultisetPos`. -/
theorem orbitMultisetPos_def {k n : ℕ} (p : BoundedPartition k n × BoundedPartition k n) :
    orbitMultisetPos p = (orbitMultiset p).filter (· ≠ (0, 0)) :=
  rfl

/-- Two pairs of bounded partitions are `pairSim`-equivalent if and only if they have the same
multiset of nonzero joint multiplicity pairs. -/
theorem pairSim_iff_orbitMultisetPos_eq {k n : ℕ}
    (p q : BoundedPartition k n × BoundedPartition k n) :
    pairSim k n p q ↔ orbitMultisetPos p = orbitMultisetPos q := by
  rw [pairSim_iff_orbitMultiset_eq]
  constructor
  · intro h
    simp [orbitMultisetPos, h]
  · intro h
    rw [Multiset.ext]
    intro x
    by_cases hx : x = (0, 0)
    · subst hx
      have hsplit (r : BoundedPartition k n × BoundedPartition k n) :
          (orbitMultiset r).count (0, 0) + (orbitMultisetPos r).card = n := by
        have hpart := congrArg Multiset.card
          (Multiset.filter_add_not (· = (0, 0)) (orbitMultiset r))
        rw [Multiset.card_add, card_orbitMultiset, Multiset.filter_eq',
          Multiset.card_replicate] at hpart
        simpa [orbitMultisetPos, ne_eq] using hpart
      have hp := hsplit p
      have hq := hsplit q
      rw [h] at hp
      omega
    · have hcnt := congrArg (Multiset.count x) h
      rw [orbitMultisetPos, orbitMultisetPos,
        Multiset.count_filter_of_pos (p := (· ≠ (0, 0))) hx,
        Multiset.count_filter_of_pos (p := (· ≠ (0, 0))) hx] at hcnt
      exact hcnt

/-- The sum of the part multiplicities `lam.partMultFin i` over all `i : Fin n` equals `k`. -/
theorem sum_partMultFin {k n : ℕ} (lam : BoundedPartition k n) :
    ∑ i : Fin n, lam.partMultFin i = k := by
  simp_rw [BoundedPartition.partMultFin_eq_count]
  let s : Multiset (Fin n) := (boundedPartitionEquivSym k n lam : Sym (Fin n) k)
  have hsub : s.toFinset ⊆ Finset.univ := Finset.subset_univ _
  have hsum : ∑ i ∈ s.toFinset, s.count i = ∑ i ∈ (Finset.univ : Finset (Fin n)), s.count i :=
    Finset.sum_subset hsub fun i _ hi => Multiset.count_eq_zero.mpr (by simpa using hi)
  rw [← hsum, Multiset.toFinset_sum_count_eq]
  exact Sym.card_coe

/-- The zero pair `(0, 0)` does not belong to `orbitMultisetPos p`. -/
@[simp]
theorem notMem_orbitMultisetPos_zero {k n : ℕ}
    (p : BoundedPartition k n × BoundedPartition k n) : (0, 0) ∉ orbitMultisetPos p := by
  simp [orbitMultisetPos]

/-- The number of nonzero joint multiplicity pairs in `orbitMultisetPos p` is at most `n`. -/
theorem card_orbitMultisetPos_le {k n : ℕ} (p : BoundedPartition k n × BoundedPartition k n) :
    (orbitMultisetPos p).card ≤ n :=
  (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq (card_orbitMultiset p)

/-- The sum of the first coordinates of `orbitMultiset p` equals `k`. -/
theorem orbitMultiset_fst_sum {k n : ℕ} (p : BoundedPartition k n × BoundedPartition k n) :
    ((orbitMultiset p).map Prod.fst).sum = k := by
  rw [orbitMultiset, Multiset.map_map]
  change (Finset.univ.val.map (fun i : Fin n => p.1.partMultFin i)).sum = k
  rw [← Finset.sum_eq_multiset_sum]
  exact sum_partMultFin p.1

/-- The sum of the second coordinates of `orbitMultiset p` equals `k`. -/
theorem orbitMultiset_snd_sum {k n : ℕ} (p : BoundedPartition k n × BoundedPartition k n) :
    ((orbitMultiset p).map Prod.snd).sum = k := by
  rw [orbitMultiset, Multiset.map_map]
  change (Finset.univ.val.map (fun i : Fin n => p.2.partMultFin i)).sum = k
  rw [← Finset.sum_eq_multiset_sum]
  exact sum_partMultFin p.2

/-- The sum of the first coordinates of `orbitMultisetPos p` equals `k`. -/
theorem orbitMultisetPos_fst_sum {k n : ℕ} (p : BoundedPartition k n × BoundedPartition k n) :
    ((orbitMultisetPos p).map Prod.fst).sum = k := by
  have hpart := congrArg (fun m : Multiset (ℕ × ℕ) => (m.map Prod.fst).sum)
    (Multiset.filter_add_not (· = (0, 0)) (orbitMultiset p))
  rw [Multiset.map_add, Multiset.sum_add] at hpart
  have hzero : (((orbitMultiset p).filter (· = (0, 0))).map Prod.fst).sum = 0 := by
    rw [Multiset.sum_eq_zero_iff]
    intro x hx
    rw [Multiset.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [(Multiset.mem_filter.mp hy).2]
  rw [hzero, zero_add] at hpart
  have hfilt : (orbitMultiset p).filter (fun a => ¬a = (0, 0)) = orbitMultisetPos p :=
    Multiset.filter_congr fun _ _ => Iff.rfl
  rw [hfilt, orbitMultiset_fst_sum] at hpart
  exact hpart

/-- The sum of the second coordinates of `orbitMultisetPos p` equals `k`. -/
theorem orbitMultisetPos_snd_sum {k n : ℕ} (p : BoundedPartition k n × BoundedPartition k n) :
    ((orbitMultisetPos p).map Prod.snd).sum = k := by
  have hpart := congrArg (fun m : Multiset (ℕ × ℕ) => (m.map Prod.snd).sum)
    (Multiset.filter_add_not (· = (0, 0)) (orbitMultiset p))
  rw [Multiset.map_add, Multiset.sum_add] at hpart
  have hzero : (((orbitMultiset p).filter (· = (0, 0))).map Prod.snd).sum = 0 := by
    rw [Multiset.sum_eq_zero_iff]
    intro x hx
    rw [Multiset.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [(Multiset.mem_filter.mp hy).2]
  rw [hzero, zero_add] at hpart
  have hfilt : (orbitMultiset p).filter (fun a => ¬a = (0, 0)) = orbitMultisetPos p :=
    Multiset.filter_congr fun _ _ => Iff.rfl
  rw [hfilt, orbitMultiset_snd_sum] at hpart
  exact hpart

/-- Decidability of `pairSim k n`, via equality of `orbitMultiset`. -/
instance instDecidableRelPairSim (k n : ℕ) : DecidableRel (pairSim k n) := fun p q =>
  decidable_of_iff (orbitMultiset p = orbitMultiset q) (pairSim_iff_orbitMultiset_eq p q).symm

/-- `OrbitClass k n` is finite as a decidable quotient of a finite type. -/
instance instFintypeOrbitClass (k n : ℕ) : Fintype (OrbitClass k n) :=
  @Quotient.fintype _ _ (pairSimSetoid k n) (instDecidableRelPairSim k n)

/-- Decidable equality on `OrbitClass k n`, induced by `instDecidableRelPairSim`. -/
instance instDecidableEqOrbitClass (k n : ℕ) : DecidableEq (OrbitClass k n) :=
  @Quotient.decidableEq _ (pairSimSetoid k n) (instDecidableRelPairSim k n)

end Papers.arxiv_2406_02478
