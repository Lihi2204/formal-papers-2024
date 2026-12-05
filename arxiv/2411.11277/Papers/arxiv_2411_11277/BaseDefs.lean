module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thai Bui, Hoa T. Vu, "Massively Parallel
   Maximum Coverage Revisited", arXiv:2411.11277, https://arxiv.org/abs/2411.11277. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Fin
public import CslibFrontier.Algorithms.Lean.Submodular.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum Coverage, LP Reformulation, and Bitstring Codecs

Core problem definitions, linear program formulations (`Π₀`, `Π₁`, `P`), Fact 1, LP rescaling, and
exact fixed-width bitstring codecs for *Massively Parallel Maximum Coverage Revisited*
(`arXiv:2411.11277`) by Thai Bui and Hoa T. Vu.

## Main definitions

- `covered`, `coverage`, `optCoverage`, `freq`, `AllCovered`, `activeUniverse`: Maximum `k`-coverage
  problem on `m` subsets of `Fin n`, bridged to `Cslib.Algorithms.Lean.Submodular.weightedCoverage`.
- `InUnitBox`, `Pi0Feasible`, `Pi1Feasible`, `ApproxPi1`, `ConvexRegionP`: Standard and
  reformulated maximum-coverage linear programs `Π₀`, `Π₁`, and convex domain `P`.
- `encodeNat`, `decodeNat`, `encodeInt`, `decodeInt`, `encodeFinset`, `decodeFinset`,
  `encodeVec`, `decodeVec`, `encodeNatVec`, `decodeNatVec`, `encodeIntVec`, `decodeIntVec`:
  Exact fixed-width bitstring codecs for local machine memory and messages.

## Main results

- `fact_equiv_lp`: Fact 1 (`fact:equiv-lp`, `main.tex:170-172`), equivalence of coverage
  constraints under `z j = 1 - y j`.
- `pi0_iff_pi1`: Equivalence of LPs `Π₀` and `Π₁` (`main.tex:175-182`).
- `lp_rescale`: Rescaling of an approximate `Π₁` solution to a bi-criteria `Π₀` solution
  (`main.tex:200-211`).
-/

public section

namespace Papers.arxiv_2411_11277

open scoped BigOperators

/-! ### Maximum Coverage Problem -/

/-- The union of sets indexed by `I`. -/
@[expose] def covered {n m : ℕ} (S : Fin m → Finset (Fin n)) (I : Finset (Fin m)) :
    Finset (Fin n) :=
  I.biUnion S

/-- The number of elements covered by the subcollection `I`. -/
@[expose] def coverage {n m : ℕ} (S : Fin m → Finset (Fin n)) (I : Finset (Fin m)) : ℕ :=
  (covered S I).card

/-- Coverage of an empty subcollection is zero. -/
@[simp] theorem coverage_empty {n m : ℕ} (S : Fin m → Finset (Fin n)) :
    coverage S ∅ = 0 := by
  simp [coverage, covered]

/-- Coverage is monotone in the chosen subcollection. -/
theorem coverage_mono {n m : ℕ} (S : Fin m → Finset (Fin n)) :
    Monotone (coverage S) := by
  intro I J hIJ
  exact Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left S hIJ)

/-- Coverage never exceeds the universe size `n`. -/
theorem coverage_le_n {n m : ℕ} (S : Fin m → Finset (Fin n)) (I : Finset (Fin m)) :
    coverage S I ≤ n := by
  simpa [coverage] using Finset.card_le_univ (covered S I)

/-- Real-valued coverage agrees with `Cslib.Algorithms.Lean.Submodular.weightedCoverage`
with unit element weights. -/
theorem coverage_eq_weightedCoverage {n m : ℕ} (S : Fin m → Finset (Fin n))
    (I : Finset (Fin m)) :
    (coverage S I : ℝ) =
      Cslib.Algorithms.Lean.Submodular.weightedCoverage S (fun _ ↦ (1 : ℝ)) I := by
  simp [coverage, covered, Cslib.Algorithms.Lean.Submodular.weightedCoverage]

/-- Real-valued coverage is submodular. -/
theorem isSubmodular_coverage {n m : ℕ} (S : Fin m → Finset (Fin n)) :
    Cslib.Algorithms.Lean.Submodular.IsSubmodular
      (fun I : Finset (Fin m) ↦ (coverage S I : ℝ)) := by
  have hsub := Cslib.Algorithms.Lean.Submodular.isSubmodular_weightedCoverage
    (α := Fin m) (U := Fin n) (β := ℝ) S (w := fun _ ↦ (1 : ℝ)) (fun _ ↦ by norm_num)
  have hfun : (fun I : Finset (Fin m) ↦ (coverage S I : ℝ)) =
      Cslib.Algorithms.Lean.Submodular.weightedCoverage S (fun _ ↦ (1 : ℝ)) := by
    ext I
    exact coverage_eq_weightedCoverage S I
  rwa [hfun]

/-- Optimal `k`-coverage value `OPT`: maximum number of elements covered by at most `k` sets. -/
def optCoverage {n m : ℕ} (S : Fin m → Finset (Fin n)) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun I : Finset (Fin m) ↦ I.card ≤ k)).sup (coverage S)

/-- Any subcollection of at most `k` sets has coverage at most `optCoverage S k`. -/
theorem coverage_le_optCoverage {n m : ℕ} (S : Fin m → Finset (Fin n)) {k : ℕ}
    {I : Finset (Fin m)} (hI : I.card ≤ k) :
    coverage S I ≤ optCoverage S k := by
  unfold optCoverage
  exact Finset.le_sup (f := coverage S) (Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI⟩)

/-- `optCoverage S k` is achieved by some subcollection of size at most `k`. -/
theorem exists_optCoverage {n m : ℕ} (S : Fin m → Finset (Fin n)) (k : ℕ) :
    ∃ I : Finset (Fin m), I.card ≤ k ∧ coverage S I = optCoverage S k := by
  let F := Finset.univ.filter (fun I : Finset (Fin m) ↦ I.card ≤ k)
  have hne : F.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, by simp⟩⟩
  obtain ⟨I, hIF, hImax⟩ := Finset.exists_mem_eq_sup F hne (coverage S)
  exact ⟨I, (Finset.mem_filter.mp hIF).2, hImax.symm⟩

/-- When `k ≤ m`, `optCoverage S k` is achieved by a subcollection of exact cardinality `k`. -/
theorem exists_optCoverage_card_eq {n m : ℕ} (S : Fin m → Finset (Fin n)) {k : ℕ}
    (hk : k ≤ m) :
    ∃ I : Finset (Fin m), I.card = k ∧ coverage S I = optCoverage S k := by
  obtain ⟨I, hIcard, hIcov⟩ := exists_optCoverage S k
  have hsub : k - I.card ≤ (Finset.univ \ I).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hsub
  have hdisj : Disjoint I J := Finset.disjoint_of_subset_right hJsub Finset.disjoint_sdiff
  refine ⟨I ∪ J, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, hJcard]
    omega
  · apply le_antisymm
    · apply coverage_le_optCoverage
      rw [Finset.card_union_of_disjoint hdisj, hJcard]
      omega
    · rw [← hIcov]
      exact coverage_mono S Finset.subset_union_left

/-- `optCoverage S k` never exceeds the universe size `n`. -/
theorem optCoverage_le_n {n m : ℕ} (S : Fin m → Finset (Fin n)) (k : ℕ) :
    optCoverage S k ≤ n := by
  obtain ⟨I, _, hI⟩ := exists_optCoverage S k
  rw [← hI]
  exact coverage_le_n S I

/-- `optCoverage` is monotone in `k`. -/
theorem optCoverage_mono {n m : ℕ} (S : Fin m → Finset (Fin n)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    optCoverage S k₁ ≤ optCoverage S k₂ := by
  obtain ⟨I, hI, hcov⟩ := exists_optCoverage S k₁
  rw [← hcov]
  exact coverage_le_optCoverage S (hI.trans hk)

/-- The frequency `f_i` of element `i`: number of sets `S_j` containing `i`. -/
@[expose] def freq {n m : ℕ} (S : Fin m → Finset (Fin n)) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j : Fin m ↦ i ∈ S j)).card

/-- The frequency of any element is at most the number of sets `m`. -/
theorem freq_le_m {n m : ℕ} (S : Fin m → Finset (Fin n)) (i : Fin n) :
    freq S i ≤ m := by
  simpa [freq] using Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun j ↦ i ∈ S j)

/-- Sum of frequencies equals sum of set sizes. -/
theorem sum_freq_eq_sum_card {n m : ℕ} (S : Fin m → Finset (Fin n)) :
    ∑ i : Fin n, freq S i = ∑ j : Fin m, (S j).card := by
  calc
    ∑ i : Fin n, freq S i
        = ∑ i : Fin n, ∑ j : Fin m, if i ∈ S j then 1 else 0 := by
          simp only [freq, Finset.card_filter]
    _ = ∑ j : Fin m, ∑ i : Fin n, if i ∈ S j then 1 else 0 := Finset.sum_comm
    _ = ∑ j : Fin m, (S j).card := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp

/-- Sum of frequencies is at most `n * m`. -/
theorem sum_freq_le {n m : ℕ} (S : Fin m → Finset (Fin n)) :
    ∑ i : Fin n, freq S i ≤ n * m := by
  calc
    ∑ i : Fin n, freq S i ≤ ∑ _i : Fin n, m :=
      Finset.sum_le_sum fun i _ ↦ freq_le_m S i
    _ = n * m := by simp

/-- Every element in the universe belongs to at least one set (`f_i ≥ 1`). -/
@[expose] def AllCovered {n m : ℕ} (S : Fin m → Finset (Fin n)) : Prop :=
  ∀ i : Fin n, 0 < freq S i

/-- Element `i` has positive frequency iff it lies in the union of all sets. -/
theorem freq_pos_iff_mem_covered_univ {n m : ℕ} (S : Fin m → Finset (Fin n)) (i : Fin n) :
    0 < freq S i ↔ i ∈ covered S Finset.univ := by
  simp [freq, covered, Finset.card_pos, Finset.mem_biUnion, Finset.Nonempty]

/-- The sub-universe of elements covered by at least one set. -/
@[expose] def activeUniverse {n m : ℕ} (S : Fin m → Finset (Fin n)) : Finset (Fin n) :=
  covered S Finset.univ

/-- Restrict a set family `S` to a subset `H` of the universe, reindexed by `Fin H.card`. -/
def restrictFamily {n m : ℕ} (S : Fin m → Finset (Fin n)) (H : Finset (Fin n)) :
    Fin m → Finset (Fin H.card) :=
  fun j ↦ Finset.univ.filter fun idx : Fin H.card ↦ (H.orderEmbOfFin rfl idx) ∈ S j

/-- Coverage in `restrictFamily S H` equals the intersection cardinality with `H`. -/
theorem coverage_restrictFamily {n m : ℕ} (S : Fin m → Finset (Fin n)) (H : Finset (Fin n))
    (I : Finset (Fin m)) :
    coverage (restrictFamily S H) I = (covered S I ∩ H).card := by
  unfold coverage covered restrictFamily
  let e := H.orderEmbOfFin rfl
  refine Finset.card_bij (fun idx _ ↦ e idx) ?_ ?_ ?_
  · intro idx hidx
    rw [Finset.mem_biUnion] at hidx
    obtain ⟨j, hjI, hjidx⟩ := hidx
    rw [Finset.mem_filter] at hjidx
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨j, hjI, hjidx.2⟩,
      Finset.orderEmbOfFin_mem H rfl idx⟩
  · intro a _ b _ hab
    exact e.injective hab
  · intro x hx
    rw [Finset.mem_inter] at hx
    obtain ⟨hxI, hxH⟩ := hx
    rw [Finset.mem_biUnion] at hxI
    obtain ⟨j, hjI, hxj⟩ := hxI
    have hmem : x ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hxH
    obtain ⟨idx, hidx⟩ := hmem
    refine ⟨idx, Finset.mem_biUnion.mpr ⟨j, hjI, ?_⟩, hidx⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hidx' : H.orderEmbOfFin rfl idx = x := hidx
    rw [hidx']
    exact hxj

/-- Restricting to `activeUniverse S` preserves coverage of every subcollection. -/
theorem coverage_restrict_activeUniverse {n m : ℕ} (S : Fin m → Finset (Fin n))
    (I : Finset (Fin m)) :
    coverage (restrictFamily S (activeUniverse S)) I = coverage S I := by
  rw [coverage_restrictFamily]
  have hsub : covered S I ⊆ activeUniverse S :=
    Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ I)
  rw [Finset.inter_eq_left.mpr hsub]
  rfl

/-- Restricting to `activeUniverse S` preserves `optCoverage`. -/
theorem optCoverage_restrict_activeUniverse {n m : ℕ} (S : Fin m → Finset (Fin n)) (k : ℕ) :
    optCoverage (restrictFamily S (activeUniverse S)) k = optCoverage S k := by
  unfold optCoverage
  congr 1
  ext I
  exact coverage_restrict_activeUniverse S I

/-- Every element in `restrictFamily S (activeUniverse S)` has positive frequency. -/
theorem allCovered_restrict_activeUniverse {n m : ℕ} (S : Fin m → Finset (Fin n)) :
    AllCovered (restrictFamily S (activeUniverse S)) := by
  intro idx
  have hmem : (activeUniverse S).orderEmbOfFin rfl idx ∈ covered S Finset.univ :=
    Finset.orderEmbOfFin_mem (activeUniverse S) rfl idx
  rw [covered, Finset.mem_biUnion] at hmem
  obtain ⟨j, _, hj⟩ := hmem
  refine Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
  simp [restrictFamily, hj]

/-! ### Linear Programming Formulations (`Π₀`, `Π₁`, `P`) and Fact 1 -/

/-- Box constraint `(x, y) ∈ [0, 1]^n × [0, 1]^m`. -/
@[expose] def InUnitBox {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) : Prop :=
  (∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ j : Fin m, y j ∈ Set.Icc (0 : ℝ) 1)

/-- Feasibility for the standard maximum-coverage LP `Π₀` (`main.tex:158-163`). -/
@[expose] def Pi0Feasible {n m : ℕ} (S : Fin m → Finset (Fin n)) (k : ℕ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) : Prop :=
  InUnitBox x y ∧
  (∀ i : Fin n, x i ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), y j) ∧
  ∑ j : Fin m, y j = (k : ℝ)

/-- Feasibility for the reformulated packing LP `Π₁` (`main.tex:177-182`). -/
@[expose] def Pi1Feasible {n m : ℕ} (S : Fin m → Finset (Fin n)) (k : ℕ)
    (x : Fin n → ℝ) (z : Fin m → ℝ) : Prop :=
  InUnitBox x z ∧
  (∀ i : Fin n,
    x i / (freq S i : ℝ) +
      (1 / (freq S i : ℝ)) * ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), z j ≤ 1) ∧
  ∑ j : Fin m, z j = (m : ℝ) - (k : ℝ)

/-- `(1 + ε)`-approximate feasibility for `Π₁` (`main.tex:186-195`). -/
@[expose] def ApproxPi1 {n m : ℕ} (S : Fin m → Finset (Fin n)) (k : ℕ) (ε : ℝ)
    (x : Fin n → ℝ) (z : Fin m → ℝ) : Prop :=
  InUnitBox x z ∧
  (∀ i : Fin n,
    x i / (freq S i : ℝ) +
      (1 / (freq S i : ℝ)) * ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), z j ≤ 1 + ε) ∧
  ∑ j : Fin m, z j = (m : ℝ) - (k : ℝ)

/-- The convex region `P` with fixed objective `L` (`main.tex:313-315`). -/
@[expose] def ConvexRegionP (n m k : ℕ) (L : ℝ) (x : Fin n → ℝ) (z : Fin m → ℝ) : Prop :=
  InUnitBox x z ∧ ∑ i : Fin n, x i = L ∧ ∑ j : Fin m, z j = (m : ℝ) - (k : ℝ)

/-- Fact 1 (`fact:equiv-lp`, `main.tex:170-172`): under `z j = 1 - y j`, the covering
inequality `x_i ≤ ∑_{S_j ∋ i} y_j` is equivalent to `x_i + ∑_{S_j ∋ i} z_j ≤ f_i`. -/
theorem fact_equiv_lp {n m : ℕ} (S : Fin m → Finset (Fin n))
    (x : Fin n → ℝ) (y z : Fin m → ℝ) (hz : ∀ j : Fin m, z j = 1 - y j) (i : Fin n) :
    (∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), (y j + z j) = (freq S i : ℝ)) ∧
    (x i ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), y j ↔
      x i + ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), z j ≤ (freq S i : ℝ)) := by
  have hsum : ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), (y j + z j) = (freq S i : ℝ) := by
    have h1 : ∀ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), y j + z j = (1 : ℝ) := by
      intro j _
      rw [hz j]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  refine ⟨hsum, ?_⟩
  have hsplit : ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), y j +
      ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), z j = (freq S i : ℝ) := by
    rw [← Finset.sum_add_distrib, hsum]
  constructor <;> intro h <;> linarith

/-- Equivalence of the standard LP `Π₀` and the reformulated LP `Π₁` (`main.tex:175-182`)
under `z j = 1 - y j` when every element has positive frequency. -/
theorem pi0_iff_pi1 {n m : ℕ} (S : Fin m → Finset (Fin n)) (hcov : AllCovered S)
    (k : ℕ) (x : Fin n → ℝ) (y z : Fin m → ℝ) (hz : ∀ j : Fin m, z j = 1 - y j) :
    Pi0Feasible S k x y ↔ Pi1Feasible S k x z := by
  have hbox : InUnitBox x y ↔ InUnitBox x z := by
    constructor <;> rintro ⟨hx, hy⟩ <;> refine ⟨hx, fun j ↦ ?_⟩
    · have hj := hy j
      rw [hz j]
      exact ⟨by linarith [hj.2], by linarith [hj.1]⟩
    · have hj := hy j
      rw [hz j] at hj
      exact ⟨by linarith [hj.2], by linarith [hj.1]⟩
  have hsum_yz : ∑ j : Fin m, z j = (m : ℝ) - ∑ j : Fin m, y j := by
    calc
      ∑ j : Fin m, z j = ∑ j : Fin m, (1 - y j) := Finset.sum_congr rfl fun j _ ↦ hz j
      _ = ∑ _j : Fin m, (1 : ℝ) - ∑ j : Fin m, y j :=
            Finset.sum_sub_distrib (f := fun _ ↦ (1 : ℝ)) (g := y)
      _ = (m : ℝ) - ∑ j : Fin m, y j := by simp
  have hsum_iff : ∑ j : Fin m, y j = (k : ℝ) ↔ ∑ j : Fin m, z j = (m : ℝ) - (k : ℝ) := by
    rw [hsum_yz]
    constructor <;> intro h <;> linarith
  have hcons : (∀ i, x i ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), y j) ↔
      (∀ i, x i / (freq S i : ℝ) +
        (1 / (freq S i : ℝ)) * ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), z j ≤ 1) := by
    refine forall_congr' fun i ↦ ?_
    have hfi : (0 : ℝ) < (freq S i : ℝ) := Nat.cast_pos.mpr (hcov i)
    rw [(fact_equiv_lp S x y z hz i).2]
    have hrew : x i / (freq S i : ℝ) +
        (1 / (freq S i : ℝ)) * ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), z j =
        (x i + ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), z j) / (freq S i : ℝ) := by
      ring
    rw [hrew, div_le_one hfi]
  exact and_congr hbox (and_congr hcons hsum_iff)

/-- The convex region `P` is closed under uniform averages (`main.tex:317`). -/
theorem convexRegionP_avg {n m k T : ℕ} {L : ℝ} (hT : 0 < T)
    (xs : Fin T → Fin n → ℝ) (zs : Fin T → Fin m → ℝ)
    (hmem : ∀ t : Fin T, ConvexRegionP n m k L (xs t) (zs t)) :
    ConvexRegionP n m k L
      (fun i ↦ (∑ t : Fin T, xs t i) / (T : ℝ))
      (fun j ↦ (∑ t : Fin T, zs t j) / (T : ℝ)) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hTne : (T : ℝ) ≠ 0 := ne_of_gt hTpos
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    refine ⟨div_nonneg (Finset.sum_nonneg fun t _ ↦ ((hmem t).1.1 i).1) hTpos.le, ?_⟩
    rw [div_le_one hTpos]
    calc
      ∑ t : Fin T, xs t i ≤ ∑ _t : Fin T, (1 : ℝ) :=
        Finset.sum_le_sum fun t _ ↦ ((hmem t).1.1 i).2
      _ = (T : ℝ) := by simp
  · intro j
    refine ⟨div_nonneg (Finset.sum_nonneg fun t _ ↦ ((hmem t).1.2 j).1) hTpos.le, ?_⟩
    rw [div_le_one hTpos]
    calc
      ∑ t : Fin T, zs t j ≤ ∑ _t : Fin T, (1 : ℝ) :=
        Finset.sum_le_sum fun t _ ↦ ((hmem t).1.2 j).2
      _ = (T : ℝ) := by simp
  · calc
      ∑ i : Fin n, (∑ t : Fin T, xs t i) / (T : ℝ)
          = (∑ i : Fin n, ∑ t : Fin T, xs t i) / (T : ℝ) := (Finset.sum_div ..).symm
      _ = (∑ t : Fin T, ∑ i : Fin n, xs t i) / (T : ℝ) := by rw [Finset.sum_comm]
      _ = (∑ _t : Fin T, L) / (T : ℝ) := by
            congr 1
            exact Finset.sum_congr rfl fun t _ ↦ (hmem t).2.1
      _ = ((T : ℝ) * L) / (T : ℝ) := by simp
      _ = L := mul_div_cancel_left₀ L hTne
  · calc
      ∑ j : Fin m, (∑ t : Fin T, zs t j) / (T : ℝ)
          = (∑ j : Fin m, ∑ t : Fin T, zs t j) / (T : ℝ) := (Finset.sum_div ..).symm
      _ = (∑ t : Fin T, ∑ j : Fin m, zs t j) / (T : ℝ) := by rw [Finset.sum_comm]
      _ = (∑ _t : Fin T, ((m : ℝ) - (k : ℝ))) / (T : ℝ) := by
            congr 1
            exact Finset.sum_congr rfl fun t _ ↦ (hmem t).2.2
      _ = ((T : ℝ) * ((m : ℝ) - (k : ℝ))) / (T : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (m : ℝ) - (k : ℝ) := mul_div_cancel_left₀ _ hTne

/-- For any integer `L ≤ optCoverage S k` (with `k ≤ m` and `AllCovered S`), there exists an
exact feasible solution `(x, z) ∈ P` to `Π₁` (`main.tex:325`). -/
theorem exists_pi1Feasible_of_le_opt {n m : ℕ} (S : Fin m → Finset (Fin n))
    (hcov : AllCovered S) {k L : ℕ} (hk : k ≤ m) (hL : L ≤ optCoverage S k) :
    ∃ x : Fin n → ℝ, ∃ z : Fin m → ℝ,
      ConvexRegionP n m k (L : ℝ) x z ∧ Pi1Feasible S k x z := by
  obtain ⟨I, hIcard, hIcov⟩ := exists_optCoverage_card_eq S hk
  have hLsub : L ≤ (covered S I).card := by
    unfold coverage at hIcov
    omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hLsub
  let x : Fin n → ℝ := fun i ↦ if i ∈ U then 1 else 0
  let y : Fin m → ℝ := fun j ↦ if j ∈ I then 1 else 0
  let z : Fin m → ℝ := fun j ↦ 1 - y j
  have hpi0 : Pi0Feasible S k x y := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro i
      by_cases hi : i ∈ U <;> simp [x, hi]
    · intro j
      by_cases hj : j ∈ I <;> simp [y, hj]
    · intro i
      by_cases hi : i ∈ U
      · have hiC : i ∈ covered S I := hUsub hi
        rw [covered, Finset.mem_biUnion] at hiC
        obtain ⟨j₀, hj₀I, hj₀i⟩ := hiC
        have hmem : j₀ ∈ Finset.univ.filter (fun j ↦ i ∈ S j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀i⟩
        have hle : y j₀ ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), y j :=
          Finset.single_le_sum (f := y) (fun j _ ↦ by by_cases hj : j ∈ I <;> simp [y, hj]) hmem
        simpa [x, y, hi, hj₀I] using hle
      · simp only [x, hi, ↓reduceIte]
        exact Finset.sum_nonneg fun j _ ↦ by by_cases hj : j ∈ I <;> simp [y, hj]
    · simp [y, hIcard]
  have hpi1 : Pi1Feasible S k x z := (pi0_iff_pi1 S hcov k x y z (fun _ ↦ rfl)).mp hpi0
  refine ⟨x, z, ⟨hpi1.1, ?_, hpi1.2.2⟩, hpi1⟩
  simp [x, hUcard]

/-- Rescaling an approximate `Π₁` solution (`main.tex:200-211`) yields a bi-criteria feasible
solution `(x', y')` to `Π₀` with `∑ x'_i ≥ (1 - 4ε) OPT`, `∑ y'_j ≤ k + 2ε m`, and
`x'_i ≤ ∑_{S_j ∋ i} y'_j`. -/
theorem lp_rescale {n m : ℕ} (S : Fin m → Finset (Fin n)) (hcov : AllCovered S)
    {k : ℕ} (hk : k ≤ m) {ε : ℝ} (hε : 0 ≤ ε)
    {x : Fin n → ℝ} {z : Fin m → ℝ}
    (happrox : ApproxPi1 S k ε x z)
    (hobj : (1 - ε) * (optCoverage S k : ℝ) ≤ ∑ i : Fin n, x i) :
    let x' : Fin n → ℝ := fun i ↦ x i / (1 + ε)
    let z' : Fin m → ℝ := fun j ↦ z j / (1 + ε)
    let y' : Fin m → ℝ := fun j ↦ 1 - z' j
    InUnitBox x' y' ∧
    (1 - 4 * ε) * (optCoverage S k : ℝ) ≤ ∑ i : Fin n, x' i ∧
    ∑ j : Fin m, y' j ≤ (k : ℝ) + 2 * ε * (m : ℝ) ∧
    (∀ i : Fin n, x' i ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), y' j) := by
  intro x' z' y'
  have h1ε : (0 : ℝ) < 1 + ε := by linarith
  have hbox : InUnitBox x' y' := by
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi := happrox.1.1 i
      refine ⟨div_nonneg hi.1 h1ε.le, ?_⟩
      rw [div_le_one h1ε]
      linarith [hi.2]
    · have hj := happrox.1.2 j
      have hz0 : 0 ≤ z' j := div_nonneg hj.1 h1ε.le
      have hz1 : z' j ≤ 1 := by
        rw [div_le_one h1ε]
        linarith [hj.2]
      exact ⟨by linarith, by linarith⟩
  have hobj' : (1 - 4 * ε) * (optCoverage S k : ℝ) ≤ ∑ i : Fin n, x' i := by
    have hsumx : ∑ i : Fin n, x' i = (∑ i : Fin n, x i) / (1 + ε) := (Finset.sum_div ..).symm
    rw [hsumx, le_div_iff₀ h1ε]
    have hopt_nn : (0 : ℝ) ≤ (optCoverage S k : ℝ) := Nat.cast_nonneg _
    have hcoeff : (1 - 4 * ε) * (1 + ε) ≤ 1 - ε := by nlinarith
    calc
      (1 - 4 * ε) * (optCoverage S k : ℝ) * (1 + ε)
          = ((1 - 4 * ε) * (1 + ε)) * (optCoverage S k : ℝ) := by ring
      _ ≤ (1 - ε) * (optCoverage S k : ℝ) := mul_le_mul_of_nonneg_right hcoeff hopt_nn
      _ ≤ ∑ i : Fin n, x i := hobj
  have hsumy' : ∑ j : Fin m, y' j ≤ (k : ℝ) + 2 * ε * (m : ℝ) := by
    have hsumz' : ∑ j : Fin m, z' j = ((m : ℝ) - (k : ℝ)) / (1 + ε) := by
      rw [show (∑ j : Fin m, z' j) = (∑ j : Fin m, z j) / (1 + ε) from (Finset.sum_div ..).symm,
        happrox.2.2]
    have hsumy_eq : ∑ j : Fin m, y' j = (m : ℝ) - ((m : ℝ) - (k : ℝ)) / (1 + ε) := by
      calc
        ∑ j : Fin m, y' j = ∑ j : Fin m, (1 - z' j) := rfl
        _ = ∑ _j : Fin m, (1 : ℝ) - ∑ j : Fin m, z' j :=
              Finset.sum_sub_distrib (f := fun _ ↦ (1 : ℝ)) (g := z')
        _ = (m : ℝ) - ((m : ℝ) - (k : ℝ)) / (1 + ε) := by simp [hsumz']
    rw [hsumy_eq]
    have hmk : (0 : ℝ) ≤ (m : ℝ) - (k : ℝ) := by
      have hk' : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hk
      linarith
    have hfrac : (1 - 2 * ε) * ((m : ℝ) - (k : ℝ)) ≤ ((m : ℝ) - (k : ℝ)) / (1 + ε) := by
      rw [le_div_iff₀ h1ε]
      have h1 : (1 - 2 * ε) * (1 + ε) ≤ 1 := by nlinarith
      calc
        (1 - 2 * ε) * ((m : ℝ) - (k : ℝ)) * (1 + ε)
            = ((1 - 2 * ε) * (1 + ε)) * ((m : ℝ) - (k : ℝ)) := by ring
        _ ≤ 1 * ((m : ℝ) - (k : ℝ)) := mul_le_mul_of_nonneg_right h1 hmk
        _ = (m : ℝ) - (k : ℝ) := one_mul _
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hcov' : ∀ i : Fin n, x' i ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), y' j := by
    intro i
    have hfi : (0 : ℝ) < (freq S i : ℝ) := Nat.cast_pos.mpr (hcov i)
    have hpi1 := happrox.2.1 i
    have hnum : x i + ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), z j ≤
        (1 + ε) * (freq S i : ℝ) := by
      have hrew : x i / (freq S i : ℝ) +
          (1 / (freq S i : ℝ)) * ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), z j =
          (x i + ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), z j) / (freq S i : ℝ) := by ring
      rw [hrew, div_le_iff₀ hfi] at hpi1
      exact hpi1
    have hscaled : x' i + ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), z' j ≤ (freq S i : ℝ) := by
      have hrew : x' i + ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), z' j =
          (x i + ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), z j) / (1 + ε) := by
        simp only [x', z', ← Finset.sum_div, add_div]
      rw [hrew, div_le_iff₀ h1ε]
      linarith
    have hzy : ∀ j : Fin m, z' j = 1 - y' j := fun j ↦ by simp [y']
    exact (fact_equiv_lp S x' y' z' hzy i).2.mpr hscaled
  exact ⟨hbox, hobj', hsumy', hcov'⟩

/-! ### Exact Fixed-Width Bitstring Codecs -/

/-- Encode a natural number `a` into `w` little-endian bits. -/
@[expose] def encodeNat : ℕ → ℕ → List Bool
  | 0, _ => []
  | w + 1, a => (a % 2 = 1) :: encodeNat w (a / 2)

/-- Decode a little-endian bitstring into a natural number. -/
def decodeNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * decodeNat bs

/-- `encodeNat w a` has exact length `w`. -/
@[simp] theorem length_encodeNat (w a : ℕ) : (encodeNat w a).length = w := by
  induction w generalizing a with
  | zero => simp [encodeNat]
  | succ w ih => simp [encodeNat, ih]

/-- Exact round-trip decoding for `encodeNat` when `a < 2 ^ w`. -/
theorem decodeNat_encodeNat {w a : ℕ} (ha : a < 2 ^ w) :
    decodeNat (encodeNat w a) = a := by
  induction w generalizing a with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at ha
    simp [encodeNat, decodeNat, ha]
  | succ w ih =>
    have hdiv : a / 2 < 2 ^ w := by
      rw [pow_succ'] at ha
      omega
    simp only [encodeNat, decodeNat, ih hdiv]
    rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
    · simp only [h0, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      omega
    · simp only [h1, decide_true, ↓reduceIte]
      omega

/-- Encode an integer `a` using 1 sign bit (`true` iff negative) plus `w` magnitude bits. -/
def encodeInt (w : ℕ) (a : ℤ) : List Bool :=
  decide (a < 0) :: encodeNat w a.natAbs

/-- Decode a sign-magnitude bitstring back to `ℤ`. -/
def decodeInt : List Bool → ℤ
  | [] => 0
  | neg :: bs => if neg then -(decodeNat bs : ℤ) else (decodeNat bs : ℤ)

/-- `encodeInt w a` has exact length `w + 1`. -/
@[simp] theorem length_encodeInt (w : ℕ) (a : ℤ) : (encodeInt w a).length = w + 1 := by
  simp [encodeInt]

/-- Exact round-trip decoding for `encodeInt` when `a.natAbs < 2 ^ w`. -/
theorem decodeInt_encodeInt {w : ℕ} {a : ℤ} (ha : a.natAbs < 2 ^ w) :
    decodeInt (encodeInt w a) = a := by
  simp only [encodeInt, decodeInt, decodeNat_encodeNat ha, decide_eq_true_eq]
  split_ifs with hneg
  · have := Int.ofNat_natAbs_of_nonpos hneg.le
    omega
  · have := Int.natAbs_of_nonneg (not_lt.mp hneg)
    omega

/-- Encode a subset `s : Finset (Fin n)` as its `n`-bit characteristic vector. -/
def encodeFinset {n : ℕ} (s : Finset (Fin n)) : List Bool :=
  List.ofFn (fun i : Fin n ↦ decide (i ∈ s))

/-- Decode an `n`-bit characteristic vector back to `Finset (Fin n)`. -/
def decodeFinset (n : ℕ) (bs : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ bs.getD i.val false

/-- `encodeFinset s` has exact length `n`. -/
@[simp] theorem length_encodeFinset {n : ℕ} (s : Finset (Fin n)) :
    (encodeFinset s).length = n := by
  simp [encodeFinset]

/-- Exact round-trip decoding for `encodeFinset`. -/
@[simp] theorem decodeFinset_encodeFinset {n : ℕ} (s : Finset (Fin n)) :
    decodeFinset n (encodeFinset s) = s := by
  ext i
  simp [decodeFinset, encodeFinset, List.getD_eq_getElem?_getD]

/-- Concatenate `k` bitstrings from a function `Fin k → List Bool`. -/
@[expose] def encodeVec {k : ℕ} (f : Fin k → List Bool) : List Bool :=
  (List.finRange k).flatMap f

/-- Slice a concatenated bitstring into `k` chunks of width `w`. -/
def decodeVec (k w : ℕ) (bs : List Bool) : Fin k → List Bool :=
  fun i ↦ (bs.drop (i.val * w)).take w

/-- Length of `encodeVec f` when every entry has length `w`. -/
theorem length_encodeVec {k w : ℕ} {f : Fin k → List Bool} (hf : ∀ i, (f i).length = w) :
    (encodeVec f).length = k * w := by
  unfold encodeVec
  rw [List.length_flatMap]
  have hmap : ((List.finRange k).map (fun i ↦ (f i).length)) = List.replicate k w := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp [hf]
  rw [hmap, List.sum_replicate, smul_eq_mul]

/-- Exact round-trip decoding for `encodeVec` when every chunk has width `w`. -/
theorem decodeVec_encodeVec {k w : ℕ} {f : Fin k → List Bool} (hf : ∀ i, (f i).length = w)
    (i : Fin k) :
    decodeVec k w (encodeVec f) i = f i := by
  have haux : ∀ (l : List (Fin k)) (idx : ℕ) (hidx : idx < l.length),
      (((l.flatMap f).drop (idx * w)).take w) = f l[idx] := by
    intro l
    induction l with
    | nil => intro idx hidx; simp at hidx
    | cons a t ih =>
      intro idx hidx
      cases idx with
      | zero =>
        simp only [zero_mul, List.drop_zero, List.flatMap_cons, List.getElem_cons_zero]
        rw [List.take_append_of_le_length (by rw [hf a])]
        exact List.take_of_length_le (hf a).le
      | succ idx =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [show (idx + 1) * w = w + idx * w by ring, ← List.drop_drop,
          List.drop_append_of_le_length (by rw [hf a]),
          List.drop_of_length_le (hf a).le, List.nil_append]
        exact ih idx (by simpa using hidx)
  have hi : i.val < (List.finRange k).length := by simp [i.isLt]
  have := haux (List.finRange k) i.val hi
  simpa [decodeVec, encodeVec] using this

/-- Encode a vector `Fin k → ℕ` using `w` bits per coordinate (`k * w` bits total). -/
@[expose] def encodeNatVec {k : ℕ} (w : ℕ) (v : Fin k → ℕ) : List Bool :=
  encodeVec (fun i ↦ encodeNat w (v i))

/-- Decode a `k * w`-bit vector back to `Fin k → ℕ`. -/
def decodeNatVec (k w : ℕ) (bs : List Bool) : Fin k → ℕ :=
  fun i ↦ decodeNat (decodeVec k w bs i)

/-- Length of `encodeNatVec w v` is `k * w`. -/
@[simp] theorem length_encodeNatVec {k : ℕ} (w : ℕ) (v : Fin k → ℕ) :
    (encodeNatVec w v).length = k * w :=
  length_encodeVec (fun i ↦ length_encodeNat w (v i))

/-- Exact round-trip decoding for `encodeNatVec`. -/
theorem decodeNatVec_encodeNatVec {k w : ℕ} {v : Fin k → ℕ} (hv : ∀ i, v i < 2 ^ w) :
    decodeNatVec k w (encodeNatVec w v) = v := by
  funext i
  simp only [decodeNatVec, encodeNatVec]
  rw [decodeVec_encodeVec (fun j ↦ length_encodeNat w (v j)) i]
  exact decodeNat_encodeNat (hv i)

/-- Encode a vector `Fin k → ℤ` using `w + 1` bits per coordinate (`k * (w + 1)` bits total). -/
def encodeIntVec {k : ℕ} (w : ℕ) (v : Fin k → ℤ) : List Bool :=
  encodeVec (fun i ↦ encodeInt w (v i))

/-- Decode a `k * (w + 1)`-bit vector back to `Fin k → ℤ`. -/
def decodeIntVec (k w : ℕ) (bs : List Bool) : Fin k → ℤ :=
  fun i ↦ decodeInt (decodeVec k (w + 1) bs i)

/-- Length of `encodeIntVec w v` is `k * (w + 1)`. -/
@[simp] theorem length_encodeIntVec {k : ℕ} (w : ℕ) (v : Fin k → ℤ) :
    (encodeIntVec w v).length = k * (w + 1) :=
  length_encodeVec (fun i ↦ length_encodeInt w (v i))

/-- Exact round-trip decoding for `encodeIntVec`. -/
theorem decodeIntVec_encodeIntVec {k w : ℕ} {v : Fin k → ℤ} (hv : ∀ i, (v i).natAbs < 2 ^ w) :
    decodeIntVec k w (encodeIntVec w v) = v := by
  funext i
  simp only [decodeIntVec, encodeIntVec]
  rw [decodeVec_encodeVec (fun j ↦ length_encodeInt w (v j)) i]
  exact decodeInt_encodeInt (hv i)


/-! ### Semantic API Lemmas for Coverage, Frequency, and Bitstring Codecs -/

/-- Membership in `covered S I` is equivalent to membership in some set `S j` with `j ∈ I`. -/
theorem mem_covered_iff {n m : ℕ} (S : Fin m → Finset (Fin n)) (I : Finset (Fin m)) (i : Fin n) :
    i ∈ covered S I ↔ ∃ j ∈ I, i ∈ S j := by
  simp [covered]

/-- The covered set of an empty subcollection is empty. -/
@[simp] theorem covered_empty {n m : ℕ} (S : Fin m → Finset (Fin n)) : covered S ∅ = ∅ := by
  simp [covered]

/-- Inserting a set into `I` unions that set into `covered S I`. -/
theorem covered_insert {n m : ℕ} (S : Fin m → Finset (Fin n)) (j : Fin m) (I : Finset (Fin m)) :
    covered S (insert j I) = S j ∪ covered S I := by
  simp [covered, Finset.biUnion_insert]

/-- `covered S` distributes over finite unions. -/
theorem covered_union {n m : ℕ} (S : Fin m → Finset (Fin n)) (I₁ I₂ : Finset (Fin m)) :
    covered S (I₁ ∪ I₂) = covered S I₁ ∪ covered S I₂ :=
  Finset.union_biUnion ..

/-- `covered S` is monotone in the chosen index set. -/
theorem covered_mono {n m : ℕ} (S : Fin m → Finset (Fin n)) {I₁ I₂ : Finset (Fin m)}
    (h : I₁ ⊆ I₂) : covered S I₁ ⊆ covered S I₂ :=
  Finset.biUnion_subset_biUnion_of_subset_left S h

/-- `covered S I` equals `I.biUnion S`. -/
theorem covered_eq_biUnion {n m : ℕ} (S : Fin m → Finset (Fin n)) (I : Finset (Fin m)) :
    covered S I = I.biUnion S := rfl

/-- `coverage S I` equals `(covered S I).card`. -/
theorem coverage_eq_card_covered {n m : ℕ} (S : Fin m → Finset (Fin n)) (I : Finset (Fin m)) :
    coverage S I = (covered S I).card := rfl

/-- Marginal coverage identity for inserting a set `j` into `I`. -/
theorem coverage_insert_sdiff {n m : ℕ} (S : Fin m → Finset (Fin n)) (I : Finset (Fin m))
    (j : Fin m) :
    coverage S (insert j I) = coverage S I + (S j \ covered S I).card := by
  rw [coverage_eq_card_covered, covered_insert, Finset.union_comm,
    ← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
  rfl

/-- Indicator-sum expansion of real-valued `coverage S I`. -/
theorem coverage_eq_sum_boole {n m : ℕ} (S : Fin m → Finset (Fin n)) (I : Finset (Fin m)) :
    (coverage S I : ℝ) = ∑ i : Fin n, if i ∈ covered S I then (1 : ℝ) else 0 := by
  rw [coverage_eq_card_covered, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- `freq S i` equals the cardinality of `{j | i ∈ S j}`. -/
theorem freq_eq_card_filter {n m : ℕ} (S : Fin m → Finset (Fin n)) (i : Fin n) :
    freq S i = (Finset.univ.filter (fun j : Fin m ↦ i ∈ S j)).card := rfl

/-- Indicator-sum form of `freq S i`. -/
theorem sum_ite_mem_eq_freq {n m : ℕ} (S : Fin m → Finset (Fin n)) (i : Fin n) :
    (∑ j : Fin m, if i ∈ S j then 1 else 0) = freq S i := by
  rw [freq_eq_card_filter, Finset.card_filter]

/-- `activeUniverse S` equals `covered S Finset.univ`. -/
theorem activeUniverse_eq_covered_univ {n m : ℕ} (S : Fin m → Finset (Fin n)) :
    activeUniverse S = covered S Finset.univ := rfl

/-- Membership in `activeUniverse S` holds iff `0 < freq S i`. -/
theorem mem_activeUniverse_iff {n m : ℕ} (S : Fin m → Finset (Fin n)) (i : Fin n) :
    i ∈ activeUniverse S ↔ 0 < freq S i :=
  (freq_pos_iff_mem_covered_univ S i).symm

/-- Filtering `Fin n` by `0 < freq S i` yields `activeUniverse S`. -/
theorem filter_freq_pos_eq_activeUniverse {n m : ℕ} (S : Fin m → Finset (Fin n)) :
    Finset.univ.filter (fun i : Fin n ↦ 0 < freq S i) = activeUniverse S := by
  ext i
  simp [mem_activeUniverse_iff]

/-- Zero-width `encodeNat` returns the empty bitstring. -/
@[simp] theorem encodeNat_zero_width (x : ℕ) : encodeNat 0 x = [] := rfl

/-- Successor-width step equation for `encodeNat`. -/
theorem encodeNat_succ_width (w x : ℕ) :
    encodeNat (w + 1) x = decide (x % 2 = 1) :: encodeNat w (x / 2) := rfl

/-- `encodeNat w x` depends only on `x % 2 ^ w`. -/
theorem encodeNat_mod (w x : ℕ) : encodeNat w x = encodeNat w (x % 2 ^ w) := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih =>
    rw [encodeNat_succ_width, encodeNat_succ_width]
    congr 1
    · simp [pow_succ']
    · rw [pow_succ, Nat.mod_mul_left_div_self, ← ih]

/-- Congruence for `encodeVec`. -/
theorem encodeVec_congr {k : ℕ} {f₁ f₂ : Fin k → List Bool} (h : ∀ i, f₁ i = f₂ i) :
    encodeVec f₁ = encodeVec f₂ := by
  unfold encodeVec
  congr 1
  exact funext h

/-- Congruence for `encodeNatVec` via coordinatewise `encodeNat` equality. -/
theorem encodeNatVec_congr {k w : ℕ} {v₁ v₂ : Fin k → ℕ}
    (h : ∀ i, encodeNat w (v₁ i) = encodeNat w (v₂ i)) :
    encodeNatVec w v₁ = encodeNatVec w v₂ :=
  encodeVec_congr h

end Papers.arxiv_2411_11277

end
