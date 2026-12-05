module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriy Tarannikov, "On the number of
   partitions of the hypercube ${\bf Z}_q^n$ into large subcubes", arXiv:2411.04479,
   https://arxiv.org/abs/2411.04479, DOI: https://doi.org/10.33048/semi.2024.21.096. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2411_04479.Fractal
public import Papers.arxiv_2411_04479.StarMatrix

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Logic.Equiv.Embedding
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Introduction Bounds, Exact Decomposition, and Recursive-Cut Lower Bound

This module formalizes Section 1 (`[Tar22]` Theorems 1–3 and preliminary bounds on
$N_q^{\mathrm{coord}}(m)$) and Section 3 (the recursive distinct-cut lower bound) of
Yuriy Tarannikov's preprint `arXiv:2411.04479`:

1. **Double-counting bound on A-primitive star matrices**: Every A-primitive equidimension
   codimension-$m$ partition matrix `M : StarMatrix q (q ^ m) n` with $q \ge 2$ satisfies
   $n \le m \cdot q^{m - 1}$ for $m \ge 1$ (and $n = 0$ for $m = 0$). This establishes
   finiteness of $N_q^{\mathrm{coord}}(m)$ (`exists_nCoord_bound`, `nCoord_le_mul_pow_sub_one`,
   `nCoord_le_mul_pow`).
2. **Decomposition by essential coordinates**: Defining `activeCoords P` as the set of
   coordinates fixed in at least one subcube of `P`, every codimension-$m$ subcube partition
   corresponds uniquely to a pair consisting of an $h$-element coordinate subset
   `H ⊆ Fin n` and an A-primitive codimension-$m$ subcube partition of $\mathbf{Z}_q^h$,
   with $m \le h \le N_q^{\mathrm{coord}}(m)$. This yields the exact summation formula
   `eq_coord_formula_modified`.
3. **General asymptotic formula**: Using `cCoordStar q (nCoord q m) m > 0` and
   `isEquivalent_choose`, we deduce that as $n \to \infty$,
   $c_q^{\mathrm{coord}}(n, m) \sim \frac{c_q^{\mathrm{coord}*}(N_q^{\mathrm{coord}}(m), m)}
   {N_q^{\mathrm{coord}}(m)!} \, n^{N_q^{\mathrm{coord}}(m)}$ (`cCoord_isEquivalent`).
4. **Section 3 recursive distinct-cut construction**: Defining `geomSum q m = ∑ i < m, q ^ i`
   (shown equal to $(q^m - 1)/(q - 1)$ for $q \ge 2$), each ordered tuple of `geomSum q m`
   distinct coordinates `f : Fin (geomSum q m) ↪ Fin n` specifies a recursive cutting tree
   producing a codimension-$m$ subcube partition `cutPartition f`. Injectivity of
   `cutPartition` yields the exact factorial lower bound `descFactorial_geomSum_le_cCoord`,
   the threshold lower bound `geomSum_le_nCoord`, and the asymptotic lower bound
   `n^{(q^m - 1)/(q - 1)} (1 + o(1)) \le c_q^{\mathrm{coord}}(n, m)`.

## Main declarations

- `Papers.arxiv_2411_04479.le_mul_pow_sub_one_of_isAPrimitive`,
  `Papers.arxiv_2411_04479.exists_nCoord_bound`,
  `Papers.arxiv_2411_04479.nCoord_le_mul_pow_sub_one`,
  `Papers.arxiv_2411_04479.nCoord_le_mul_pow`.
- `Papers.arxiv_2411_04479.activeCoords`,
  `Papers.arxiv_2411_04479.eq_coord_formula_modified`.
- `Papers.arxiv_2411_04479.cCoordStar_nCoord_pos`,
  `Papers.arxiv_2411_04479.cCoord_isEquivalent`.
- `Papers.arxiv_2411_04479.cutPartition`,
  `Papers.arxiv_2411_04479.descFactorial_geomSum_le_cCoord`,
  `Papers.arxiv_2411_04479.geomSum_le_nCoord`,
  `Papers.arxiv_2411_04479.cCoord_asymp_lower_bound`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.04479`):
- Section 1: `exists_nCoord_bound`, `nCoord_le_mul_pow_sub_one`,
  `nCoord_le_mul_pow`.
- Section 1: `eq_coord_formula_modified`.
- Section 1: `cCoord_isEquivalent`.
- Section 1 (`[Tar22]` lower bound) & Section 3: `geomSum_le_nCoord`,
  `descFactorial_geomSum_le_cCoord`,
  `cCoord_asymp_lower_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_04479

/-! ### Section 1: Upper Bounds on $N_q^{\mathrm{coord}}(m)$ -/

section UpperBounds

private lemma sum_colSize_eq_sum_fixedCount {q r n : ℕ} (M : StarMatrix q r n) :
    ∑ j : Fin n, colSize M j = ∑ i : Fin r, fixedCount (M i) := by
  classical
  calc
    ∑ j : Fin n, colSize M j
        = ∑ j : Fin n, ∑ i : Fin r, if (M i j).isSome then 1 else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [colSize_def, colSupp_def, Finset.card_filter]
    _ = ∑ i : Fin r, ∑ j : Fin n, if (M i j).isSome then 1 else 0 := Finset.sum_comm
    _ = ∑ i : Fin r, fixedCount (M i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [fixedCount_def, Finset.card_filter]

/-- Any A-primitive equidimension codimension-`m` partition matrix over $\mathbf{Z}_q^n$
($q \ge 2$) satisfies `n * q ≤ m * q ^ m`. -/
lemma mul_le_mul_pow_of_isAPrimitive {q r n m : ℕ} (hq : 2 ≤ q)
    {M : StarMatrix q r n} (hM : IsEquidimPartitionMatrix M m) (hprim : IsAPrimitiveMatrix M) :
    n * q ≤ m * q ^ m := by
  have hr : r = q ^ m := hM.rows_eq_pow (by omega)
  have hcol : n * q ≤ ∑ j : Fin n, colSize M j := by
    calc
      n * q = ∑ _j : Fin n, q := by simp
      _ ≤ ∑ j : Fin n, colSize M j :=
        Finset.sum_le_sum fun j _ ↦ le_colSize_of_isAPrimitive hM.isPartitionMatrix hprim j
  have hrow : ∑ i : Fin r, fixedCount (M i) = m * q ^ m := by
    calc
      ∑ i : Fin r, fixedCount (M i) = ∑ _i : Fin r, m :=
        Finset.sum_congr rfl fun i _ ↦ hM.fixedCount_eq i
      _ = r * m := by simp
      _ = m * q ^ m := by rw [hr, mul_comm]
  rw [sum_colSize_eq_sum_fixedCount, hrow] at hcol
  exact hcol

/-- For `q ≥ 2` and `1 ≤ m`, any A-primitive equidimension codimension-`m` partition matrix over
$\mathbf{Z}_q^n$ satisfies $n \le m \cdot q^{m - 1}$. -/
lemma le_mul_pow_sub_one_of_isAPrimitive {q r n m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m)
    {M : StarMatrix q r n} (hM : IsEquidimPartitionMatrix M m) (hprim : IsAPrimitiveMatrix M) :
    n ≤ m * q ^ (m - 1) := by
  have hmul := mul_le_mul_pow_of_isAPrimitive hq hM hprim
  have hpow : m * q ^ m = (m * q ^ (m - 1)) * q := by
    calc
      m * q ^ m = m * q ^ ((m - 1) + 1) := by rw [Nat.sub_add_cancel hm]
      _ = m * (q ^ (m - 1) * q) := by rw [pow_succ]
      _ = (m * q ^ (m - 1)) * q := by ring
  rw [hpow] at hmul
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

/-- For `q ≥ 2` and `1 ≤ m`, no A-primitive codimension-`m` subcube partition of $\mathbf{Z}_q^n$
exists when $n > m \cdot q^{m - 1}$. -/
lemma cCoordStar_eq_zero_of_lt_mul_pow_sub_one {q n m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m)
    (hn : m * q ^ (m - 1) < n) : cCoordStar q n m = 0 := by
  classical
  rw [cCoordStar_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro P hP
  rw [Finset.mem_filter] at hP
  obtain ⟨M, hM, hprim, _⟩ :=
    exists_aprimitive_starMatrix_of_isSubcubePartition hq hP.2.1 hP.2.2
  have hle := le_mul_pow_sub_one_of_isAPrimitive hq hm hM hprim
  omega

/-- Finiteness of the coordinate threshold: for $q \ge 2$ and any $m \ge 0$, there exists an upper
bound $N$ such that for all $n > N$ there are no A-primitive codimension-$m$ subcube partitions
of $\mathbf{Z}_q^n$. -/
theorem exists_nCoord_bound {q m : ℕ} (hq : 2 ≤ q) :
    ∃ N : ℕ, ∀ n > N, cCoordStar q n m = 0 := by
  by_cases hm : m = 0
  · subst hm
    exact ⟨0, fun n hn ↦ cCoordStar_pos_zero hq hn⟩
  · exact ⟨m * q ^ (m - 1), fun n hn ↦ cCoordStar_eq_zero_of_lt_mul_pow_sub_one hq (by omega) hn⟩

/-- Nonemptiness of the upper-bound set defining $N_q^{\mathrm{coord}}(m)$ when $q \ge 2$. -/
lemma nonempty_nCoord_set {q m : ℕ} (hq : 2 ≤ q) :
    { N : ℕ | ∀ n > N, cCoordStar q n m = 0 }.Nonempty :=
  exists_nCoord_bound hq

/-- Upper bound on the threshold dimension: for $q \ge 2$ and $m \ge 1$,
$N_q^{\mathrm{coord}}(m) \le m \cdot q^{m - 1}$. -/
theorem nCoord_le_mul_pow_sub_one {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    nCoord q m ≤ m * q ^ (m - 1) := by
  rw [nCoord_def]
  exact Nat.sInf_le fun n hn ↦ cCoordStar_eq_zero_of_lt_mul_pow_sub_one hq hm hn

/-- For $q \ge 2$ and all $m \ge 0$, $N_q^{\mathrm{coord}}(m) \le m \cdot q^m$. -/
theorem nCoord_le_mul_pow {q m : ℕ} (hq : 2 ≤ q) : nCoord q m ≤ m * q ^ m := by
  by_cases hm : m = 0
  · subst hm; simp [nCoord_zero hq]
  · calc
      nCoord q m ≤ m * q ^ (m - 1) := nCoord_le_mul_pow_sub_one hq (by omega)
      _ ≤ m * q ^ m := Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by omega) (Nat.sub_le m 1))

lemma cCoordStar_eq_zero_of_nCoord_lt' {q n m : ℕ} (hq : 2 ≤ q) (hn : nCoord q m < n) :
    cCoordStar q n m = 0 :=
  cCoordStar_eq_zero_of_nCoord_lt (nonempty_nCoord_set hq) hn

end UpperBounds

/-! ### Section 1: Exact Decomposition by Active Coordinates -/

section ExactFormula

/-- The set of active (essential) coordinates of a subcube collection `P`: coordinates `j` that
are constant on at least one subcube `S ∈ P`. -/
noncomputable def activeCoords {q n : ℕ} (P : Finset (Finset (Fin n → Fin q))) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j ↦ ∃ S ∈ P, ∃ a : Fin q, ∀ v ∈ S, v j = a

lemma activeCoords_def {q n : ℕ} (P : Finset (Finset (Fin n → Fin q))) :
    activeCoords P = (by
      classical
      exact Finset.univ.filter fun j ↦ ∃ S ∈ P, ∃ a : Fin q, ∀ v ∈ S, v j = a) := rfl

@[simp, grind =]
lemma mem_activeCoords_iff {q n : ℕ} (P : Finset (Finset (Fin n → Fin q))) (j : Fin n) :
    j ∈ activeCoords P ↔ ∃ S ∈ P, ∃ a : Fin q, ∀ v ∈ S, v j = a := by
  classical
  rw [activeCoords_def]
  simp

lemma activeCoords_eq_univ_iff {q n : ℕ} (P : Finset (Finset (Fin n → Fin q))) :
    activeCoords P = Finset.univ ↔ IsAPrimitivePartition P := by
  rw [Finset.eq_univ_iff_forall, isAPrimitivePartition_iff]
  refine forall_congr' fun j ↦ mem_activeCoords_iff P j

lemma card_activeCoords_ge_of_partition {q n m : ℕ} (hq : 2 ≤ q)
    {P : Finset (Finset (Fin n → Fin q))} (hP : IsSubcubePartition q n m P) :
    m ≤ (activeCoords P).card := by
  have hv : (fun _ : Fin n ↦ (⟨0, by omega⟩ : Fin q)) ∈ P.biUnion id := by
    rw [hP.2.2]; exact Finset.mem_univ _
  rw [Finset.mem_biUnion] at hv
  rcases hv with ⟨S, hSP, _⟩
  rcases (isSubcubeOfCodim_iff q n m S).mp (hP.1 S hSP) with ⟨p, hfp, rfl⟩
  rw [← hfp, fixedCount_def]
  refine Finset.card_le_card fun j hj ↦ ?_
  rw [Finset.mem_filter] at hj
  rw [mem_activeCoords_iff]
  obtain ⟨a, ha⟩ := (exists_forall_mem_subcubeFinset_eq_iff hq p j).mpr hj.2
  exact ⟨subcubeFinset p, hSP, a, ha⟩

private def restrictPattern {q n h : ℕ} (H : Finset (Fin n)) (hH : H.card = h)
    (p : StarPattern q n) : StarPattern q h :=
  fun i ↦ p (H.orderEmbOfFin hH i)

private def liftPattern {q n h : ℕ} (H : Finset (Fin n)) (hH : H.card = h)
    (p' : StarPattern q h) : StarPattern q n := by
  classical
  exact fun j ↦ if hj : j ∈ H then p' ((H.orderIsoOfFin hH).symm ⟨j, hj⟩) else none

private lemma liftPattern_apply_mem {q n h : ℕ} {H : Finset (Fin n)} {hH : H.card = h}
    (p' : StarPattern q h) {j : Fin n} (hj : j ∈ H) :
    liftPattern H hH p' j = p' ((H.orderIsoOfFin hH).symm ⟨j, hj⟩) := by
  classical
  simp [liftPattern, hj]

private lemma liftPattern_apply_notMem {q n h : ℕ} {H : Finset (Fin n)} {hH : H.card = h}
    (p' : StarPattern q h) {j : Fin n} (hj : j ∉ H) :
    liftPattern H hH p' j = none := by
  classical
  simp [liftPattern, hj]

private lemma restrictPattern_liftPattern {q n h : ℕ} (H : Finset (Fin n)) (hH : H.card = h)
    (p' : StarPattern q h) :
    restrictPattern H hH (liftPattern H hH p') = p' := by
  funext i
  rw [restrictPattern, liftPattern_apply_mem p' (H.orderEmbOfFin_mem hH i)]
  have hEq : (⟨H.orderEmbOfFin hH i, H.orderEmbOfFin_mem hH i⟩ : H) = H.orderIsoOfFin hH i := by
    ext; simp [Finset.coe_orderIsoOfFin_apply]
  rw [hEq]
  exact congrArg p' ((H.orderIsoOfFin hH).symm_apply_apply i)

private lemma liftPattern_restrictPattern {q n h : ℕ} {H : Finset (Fin n)} (hH : H.card = h)
    {p : StarPattern q n} (hp : ∀ j, j ∉ H → p j = none) :
    liftPattern H hH (restrictPattern H hH p) = p := by
  funext j
  by_cases hj : j ∈ H
  · rw [liftPattern_apply_mem _ hj, restrictPattern, ← Finset.coe_orderIsoOfFin_apply]
    exact congrArg p (congrArg Subtype.val ((H.orderIsoOfFin hH).apply_symm_apply ⟨j, hj⟩))
  · rw [liftPattern_apply_notMem _ hj, (hp j hj).symm]

private lemma fixedCount_liftPattern {q n h : ℕ} (H : Finset (Fin n)) (hH : H.card = h)
    (p' : StarPattern q h) : fixedCount (liftPattern H hH p') = fixedCount p' := by
  rw [fixedCount_def, fixedCount_def]
  symm
  refine Finset.card_bij (fun i _ ↦ H.orderEmbOfFin hH i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [liftPattern_apply_mem p' (H.orderEmbOfFin_mem hH i)]
    have hEq : (⟨H.orderEmbOfFin hH i, H.orderEmbOfFin_mem hH i⟩ : H) = H.orderIsoOfFin hH i := by
      ext; simp [Finset.coe_orderIsoOfFin_apply]
    rwa [hEq, (H.orderIsoOfFin hH).symm_apply_apply i]
  · intro i₁ _ i₂ _ heq
    exact (H.orderEmbOfFin hH).injective heq
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hjH : j ∈ H := by
      by_contra hnot
      rw [liftPattern_apply_notMem p' hnot] at hj
      simp at hj
    refine ⟨(H.orderIsoOfFin hH).symm ⟨j, hjH⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [liftPattern_apply_mem p' hjH] at hj
    · rw [← Finset.coe_orderIsoOfFin_apply]
      exact congrArg Subtype.val ((H.orderIsoOfFin hH).apply_symm_apply ⟨j, hjH⟩)

private lemma fixedCount_restrictPattern {q n h : ℕ} {H : Finset (Fin n)} (hH : H.card = h)
    {p : StarPattern q n} (hp : ∀ j, j ∉ H → p j = none) :
    fixedCount (restrictPattern H hH p) = fixedCount p := by
  have h1 := fixedCount_liftPattern H hH (restrictPattern H hH p)
  rw [liftPattern_restrictPattern hH hp] at h1
  exact h1.symm

private def liftSubcube {q n h : ℕ} (H : Finset (Fin n)) (hH : H.card = h)
    (S' : Finset (Fin h → Fin q)) : Finset (Fin n → Fin q) :=
  Finset.univ.filter fun v ↦ (fun i ↦ v (H.orderEmbOfFin hH i)) ∈ S'

private lemma mem_liftSubcube_iff {q n h : ℕ} (H : Finset (Fin n)) (hH : H.card = h)
    (S' : Finset (Fin h → Fin q)) (v : Fin n → Fin q) :
    v ∈ liftSubcube H hH S' ↔ (fun i ↦ v (H.orderEmbOfFin hH i)) ∈ S' := by
  simp [liftSubcube]

private lemma liftSubcube_subcubeFinset {q n h : ℕ} (H : Finset (Fin n)) (hH : H.card = h)
    (p' : StarPattern q h) :
    liftSubcube H hH (subcubeFinset p') = subcubeFinset (liftPattern H hH p') := by
  ext v
  rw [mem_liftSubcube_iff, mem_subcubeFinset_iff, mem_subcubeFinset_iff]
  constructor
  · intro hv j a hja
    by_cases hj : j ∈ H
    · rw [liftPattern_apply_mem p' hj] at hja
      have hv1 := hv ((H.orderIsoOfFin hH).symm ⟨j, hj⟩) a hja
      have hEq : H.orderEmbOfFin hH ((H.orderIsoOfFin hH).symm ⟨j, hj⟩) = j := by
        rw [← Finset.coe_orderIsoOfFin_apply]
        exact congrArg Subtype.val ((H.orderIsoOfFin hH).apply_symm_apply ⟨j, hj⟩)
      rwa [hEq] at hv1
    · rw [liftPattern_apply_notMem p' hj] at hja
      simp at hja
  · intro hv i a hia
    have hEq : (⟨H.orderEmbOfFin hH i, H.orderEmbOfFin_mem hH i⟩ : H) = H.orderIsoOfFin hH i := by
      ext; simp [Finset.coe_orderIsoOfFin_apply]
    have hja : liftPattern H hH p' (H.orderEmbOfFin hH i) = some a := by
      rw [liftPattern_apply_mem p' (H.orderEmbOfFin_mem hH i), hEq,
        (H.orderIsoOfFin hH).symm_apply_apply i]
      exact hia
    exact hv (H.orderEmbOfFin hH i) a hja

private lemma disjoint_liftSubcube {q n h : ℕ} (H : Finset (Fin n)) (hH : H.card = h)
    {S₁ S₂ : Finset (Fin h → Fin q)} (hdisj : Disjoint S₁ S₂) :
    Disjoint (liftSubcube H hH S₁) (liftSubcube H hH S₂) := by
  rw [Finset.disjoint_left] at hdisj ⊢
  intro v hv₁ hv₂
  rw [mem_liftSubcube_iff] at hv₁ hv₂
  exact hdisj hv₁ hv₂

private def liftPartition {q n h : ℕ} (H : Finset (Fin n)) (hH : H.card = h)
    (P' : Finset (Finset (Fin h → Fin q))) : Finset (Finset (Fin n → Fin q)) :=
  P'.image (liftSubcube H hH)

private lemma liftPartition_isSubcubePartition {q n m h : ℕ} (H : Finset (Fin n)) (hH : H.card = h)
    {P' : Finset (Finset (Fin h → Fin q))} (hP' : IsSubcubePartition q h m P') :
    IsSubcubePartition q n m (liftPartition H hH P') := by
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    rw [liftPartition, Finset.mem_image] at hS
    rcases hS with ⟨S', hS', rfl⟩
    rcases (isSubcubeOfCodim_iff q h m S').mp (hP'.1 S' hS') with ⟨p', hp', rfl⟩
    exact ⟨liftPattern H hH p', (fixedCount_liftPattern H hH p').trans hp',
      liftSubcube_subcubeFinset H hH p'⟩
  · intro S₁ hS₁ S₂ hS₂ hne
    rw [Finset.mem_coe, liftPartition, Finset.mem_image] at hS₁ hS₂
    rcases hS₁ with ⟨S₁', hS₁', rfl⟩
    rcases hS₂ with ⟨S₂', hS₂', rfl⟩
    have hne' : S₁' ≠ S₂' := fun h ↦ hne (congrArg (liftSubcube H hH) h)
    exact disjoint_liftSubcube H hH (hP'.2.1 hS₁' hS₂' hne')
  · ext v
    simp only [Finset.mem_biUnion, liftPartition, Finset.mem_image, id_eq, Finset.mem_univ,
      iff_true]
    have hw : (fun i ↦ v (H.orderEmbOfFin hH i)) ∈ P'.biUnion id := by
      rw [hP'.2.2]; exact Finset.mem_univ _
    rw [Finset.mem_biUnion] at hw
    rcases hw with ⟨S', hS', hwS'⟩
    exact ⟨liftSubcube H hH S', ⟨S', hS', rfl⟩, (mem_liftSubcube_iff H hH S' v).mpr hwS'⟩

private noncomputable def extendVec {q n h : ℕ} (H : Finset (Fin n)) (hH : H.card = h)
    (c : Fin q) (w : Fin h → Fin q) : Fin n → Fin q := fun j ↦ by
  classical
  exact if hj : j ∈ H then w ((H.orderIsoOfFin hH).symm ⟨j, hj⟩) else c

private lemma extendVec_apply_mem {q n h : ℕ} (H : Finset (Fin n)) (hH : H.card = h)
    (c : Fin q) (w : Fin h → Fin q) {j : Fin n} (hj : j ∈ H) :
    extendVec H hH c w j = w ((H.orderIsoOfFin hH).symm ⟨j, hj⟩) := by
  classical
  simp [extendVec, hj]

private lemma extendVec_apply_notMem {q n h : ℕ} (H : Finset (Fin n)) (hH : H.card = h)
    (c : Fin q) (w : Fin h → Fin q) {j : Fin n} (hj : j ∉ H) :
    extendVec H hH c w j = c := by
  classical
  simp [extendVec, hj]

private lemma restrictVec_extendVec {q n h : ℕ} (H : Finset (Fin n)) (hH : H.card = h)
    (c : Fin q) (w : Fin h → Fin q) :
    (fun i ↦ extendVec H hH c w (H.orderEmbOfFin hH i)) = w := by
  funext i
  have hi : H.orderEmbOfFin hH i ∈ H := H.orderEmbOfFin_mem hH i
  have hEq : (⟨H.orderEmbOfFin hH i, hi⟩ : H) = H.orderIsoOfFin hH i := by
    ext; simp [Finset.coe_orderIsoOfFin_apply]
  rw [extendVec_apply_mem H hH c w hi, hEq, (H.orderIsoOfFin hH).symm_apply_apply i]

private lemma activeCoords_liftPartition {q n m h : ℕ} (hq : 2 ≤ q) (H : Finset (Fin n))
    (hH : H.card = h) {P' : Finset (Finset (Fin h → Fin q))}
    (hP' : IsSubcubePartition q h m P') (hprim : IsAPrimitivePartition P') :
    activeCoords (liftPartition H hH P') = H := by
  ext j
  rw [mem_activeCoords_iff]
  constructor
  · rintro ⟨S, hS, a, ha⟩
    rw [liftPartition, Finset.mem_image] at hS
    rcases hS with ⟨S', hS', rfl⟩
    obtain ⟨w, hw⟩ := (hP'.1 S' hS').nonempty (by omega)
    by_contra hjH
    let v₀ : Fin n → Fin q := extendVec H hH ⟨0, by omega⟩ w
    let v₁ : Fin n → Fin q := extendVec H hH ⟨1, by omega⟩ w
    have hv₀ : v₀ ∈ liftSubcube H hH S' := by
      rw [mem_liftSubcube_iff, restrictVec_extendVec]; exact hw
    have hv₁ : v₁ ∈ liftSubcube H hH S' := by
      rw [mem_liftSubcube_iff, restrictVec_extendVec]; exact hw
    have h01 : (⟨0, by omega⟩ : Fin q) = ⟨1, by omega⟩ := by
      have e0 := ha v₀ hv₀
      have e1 := ha v₁ hv₁
      dsimp only [v₀] at e0
      dsimp only [v₁] at e1
      rw [extendVec_apply_notMem H hH _ w hjH] at e0
      rw [extendVec_apply_notMem H hH _ w hjH] at e1
      exact e0.trans e1.symm
    simp at h01
  · intro hj
    let i : Fin h := (H.orderIsoOfFin hH).symm ⟨j, hj⟩
    rcases hprim i with ⟨S', hS', a, ha⟩
    refine ⟨liftSubcube H hH S', Finset.mem_image_of_mem _ hS', a, fun v hv ↦ ?_⟩
    rw [mem_liftSubcube_iff] at hv
    have hva := ha _ hv
    have hjEq : H.orderEmbOfFin hH i = j := by
      dsimp only [i]
      rw [← Finset.coe_orderIsoOfFin_apply]
      exact congrArg Subtype.val ((H.orderIsoOfFin hH).apply_symm_apply ⟨j, hj⟩)
    rwa [hjEq] at hva

private noncomputable def restrictSubcube {q n h : ℕ} (H : Finset (Fin n))
    (hH : H.card = h) (S : Finset (Fin n → Fin q)) : Finset (Fin h → Fin q) :=
  S.image fun v i ↦ v (H.orderEmbOfFin hH i)

private lemma restrictSubcube_subcubeFinset {q n h : ℕ} (hq : 1 ≤ q) {H : Finset (Fin n)}
    (hH : H.card = h) {p : StarPattern q n} (hp : ∀ j, j ∉ H → p j = none) :
    restrictSubcube H hH (subcubeFinset p) = subcubeFinset (restrictPattern H hH p) := by
  ext w
  rw [restrictSubcube, Finset.mem_image, mem_subcubeFinset_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩ i a hia
    exact eq_of_mem_subcubeFinset_of_eq_some hv hia
  · intro hw
    refine ⟨extendVec H hH ⟨0, hq⟩ w, mem_subcubeFinset_iff.mpr fun j a hja ↦ ?_,
      restrictVec_extendVec H hH _ w⟩
    by_cases hj : j ∈ H
    · have hEq : restrictPattern H hH p ((H.orderIsoOfFin hH).symm ⟨j, hj⟩) = some a := by
        rw [restrictPattern, ← Finset.coe_orderIsoOfFin_apply]
        have hsub : (H.orderIsoOfFin hH ((H.orderIsoOfFin hH).symm ⟨j, hj⟩) : Fin n) = j :=
          congrArg Subtype.val ((H.orderIsoOfFin hH).apply_symm_apply ⟨j, hj⟩)
        rwa [hsub]
      rw [extendVec_apply_mem H hH _ w hj]
      exact hw ((H.orderIsoOfFin hH).symm ⟨j, hj⟩) a hEq
    · rw [hp j hj] at hja; simp at hja

private lemma restrictSubcube_liftSubcube {q n h : ℕ} (hq : 1 ≤ q) (H : Finset (Fin n))
    (hH : H.card = h) (S' : Finset (Fin h → Fin q)) :
    restrictSubcube H hH (liftSubcube H hH S') = S' := by
  ext w
  rw [restrictSubcube, Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rwa [mem_liftSubcube_iff] at hv
  · intro hw
    let v : Fin n → Fin q := extendVec H hH ⟨0, hq⟩ w
    have hvEq := restrictVec_extendVec H hH (⟨0, hq⟩ : Fin q) w
    exact ⟨v, (mem_liftSubcube_iff H hH S' v).mpr (hvEq ▸ hw), hvEq⟩

private noncomputable def restrictPartition {q n h : ℕ} (H : Finset (Fin n))
    (hH : H.card = h) (P : Finset (Finset (Fin n → Fin q))) : Finset (Finset (Fin h → Fin q)) :=
  P.image (restrictSubcube H hH)

private lemma restrictPartition_spec {q n m h : ℕ} (hq : 2 ≤ q)
    {P : Finset (Finset (Fin n → Fin q))} (hP : IsSubcubePartition q n m P)
    {H : Finset (Fin n)} (hAct : activeCoords P = H) (hH : H.card = h) :
    IsSubcubePartition q h m (restrictPartition H hH P) ∧
      IsAPrimitivePartition (restrictPartition H hH P) ∧
      liftPartition H hH (restrictPartition H hH P) = P := by
  have hnone : ∀ S ∈ P, ∀ p : StarPattern q n, S = subcubeFinset p →
      ∀ j, j ∉ H → p j = none := by
    intro S hSP p hSp j hj
    by_contra hne
    have hsome : (p j).isSome := Option.isSome_iff_ne_none.mpr hne
    obtain ⟨a, ha⟩ := (exists_forall_mem_subcubeFinset_eq_iff hq p j).mpr hsome
    apply hj
    rw [← hAct, mem_activeCoords_iff]
    exact ⟨S, hSP, a, hSp ▸ ha⟩
  have hleft : ∀ S ∈ P, liftSubcube H hH (restrictSubcube H hH S) = S := by
    intro S hSP
    rcases (isSubcubeOfCodim_iff q n m S).mp (hP.1 S hSP) with ⟨p, _, hSp⟩
    rw [hSp, restrictSubcube_subcubeFinset (by omega) hH (hnone S hSP p hSp),
      liftSubcube_subcubeFinset, liftPattern_restrictPattern hH (hnone S hSP p hSp)]
  have hpart : IsSubcubePartition q h m (restrictPartition H hH P) := by
    refine ⟨?_, ?_, ?_⟩
    · intro S' hS'
      rw [restrictPartition, Finset.mem_image] at hS'
      rcases hS' with ⟨S, hSP, rfl⟩
      rcases (isSubcubeOfCodim_iff q n m S).mp (hP.1 S hSP) with ⟨p, hfp, hSp⟩
      refine ⟨restrictPattern H hH p,
        (fixedCount_restrictPattern hH (hnone S hSP p hSp)).trans hfp, ?_⟩
      rw [hSp, restrictSubcube_subcubeFinset (by omega) hH (hnone S hSP p hSp)]
    · intro S₁' hS₁' S₂' hS₂' hne
      rw [Finset.mem_coe, restrictPartition, Finset.mem_image] at hS₁' hS₂'
      rcases hS₁' with ⟨S₁, hS₁, rfl⟩
      rcases hS₂' with ⟨S₂, hS₂, rfl⟩
      have hne12 : S₁ ≠ S₂ := fun h ↦ hne (congrArg _ h)
      have hdisj := hP.2.1 hS₁ hS₂ hne12
      change Disjoint S₁ S₂ at hdisj
      rw [← hleft S₁ hS₁, ← hleft S₂ hS₂, Finset.disjoint_left] at hdisj
      change Disjoint (restrictSubcube H hH S₁) (restrictSubcube H hH S₂)
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      let v : Fin n → Fin q := extendVec H hH ⟨0, by omega⟩ w
      have hvEq := restrictVec_extendVec H hH (⟨0, by omega⟩ : Fin q) w
      have hv₁ : v ∈ liftSubcube H hH (restrictSubcube H hH S₁) :=
        (mem_liftSubcube_iff H hH _ v).mpr (hvEq ▸ hw₁)
      have hv₂ : v ∈ liftSubcube H hH (restrictSubcube H hH S₂) :=
        (mem_liftSubcube_iff H hH _ v).mpr (hvEq ▸ hw₂)
      exact hdisj hv₁ hv₂
    · ext w
      simp only [Finset.mem_biUnion, restrictPartition, Finset.mem_image, id_eq,
        Finset.mem_univ, iff_true]
      let v : Fin n → Fin q := extendVec H hH ⟨0, by omega⟩ w
      have hvEq := restrictVec_extendVec H hH (⟨0, by omega⟩ : Fin q) w
      have hv : v ∈ P.biUnion id := by rw [hP.2.2]; exact Finset.mem_univ _
      rw [Finset.mem_biUnion] at hv
      rcases hv with ⟨S, hSP, hvS⟩
      refine ⟨restrictSubcube H hH S, ⟨S, hSP, rfl⟩, ?_⟩
      rw [restrictSubcube, Finset.mem_image]
      exact ⟨v, hvS, hvEq⟩
  have hprim : IsAPrimitivePartition (restrictPartition H hH P) := by
    rw [isAPrimitivePartition_iff]
    intro i
    have hjH : H.orderEmbOfFin hH i ∈ activeCoords P := by
      rw [hAct]; exact H.orderEmbOfFin_mem hH i
    rw [mem_activeCoords_iff] at hjH
    rcases hjH with ⟨S, hSP, a, ha⟩
    refine ⟨restrictSubcube H hH S, Finset.mem_image_of_mem _ hSP, a, fun w hw ↦ ?_⟩
    rw [restrictSubcube, Finset.mem_image] at hw
    rcases hw with ⟨v, hvS, rfl⟩
    exact ha v hvS
  have hlift : liftPartition H hH (restrictPartition H hH P) = P := by
    ext S
    rw [liftPartition, Finset.mem_image]
    constructor
    · rintro ⟨S', hS', rfl⟩
      rw [restrictPartition, Finset.mem_image] at hS'
      rcases hS' with ⟨T, hTP, rfl⟩
      rwa [hleft T hTP]
    · intro hSP
      exact ⟨restrictSubcube H hH S, Finset.mem_image_of_mem _ hSP, hleft S hSP⟩
  exact ⟨hpart, hprim, hlift⟩

private lemma restrictPartition_liftPartition {q n h : ℕ} (hq : 1 ≤ q) (H : Finset (Fin n))
    (hH : H.card = h) (P' : Finset (Finset (Fin h → Fin q))) :
    restrictPartition H hH (liftPartition H hH P') = P' := by
  ext S'
  rw [restrictPartition, liftPartition, Finset.mem_image]
  constructor
  · rintro ⟨S, hS, rfl⟩
    rw [Finset.mem_image] at hS
    rcases hS with ⟨T', hT', rfl⟩
    rwa [restrictSubcube_liftSubcube hq]
  · intro hS'
    exact ⟨liftSubcube H hH S', Finset.mem_image_of_mem _ hS',
      restrictSubcube_liftSubcube hq H hH S'⟩

lemma card_activeCoords_le_nCoord {q n m : ℕ} (hq : 2 ≤ q)
    {P : Finset (Finset (Fin n → Fin q))} (hP : IsSubcubePartition q n m P) :
    (activeCoords P).card ≤ nCoord q m := by
  by_contra hlt
  push Not at hlt
  have hspec := restrictPartition_spec hq hP (H := activeCoords P) rfl rfl
  have hc : 0 < cCoordStar q (activeCoords P).card m := by
    classical
    rw [cCoordStar_def, Finset.card_pos]
    exact ⟨restrictPartition (activeCoords P) rfl P,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.1, hspec.2.1⟩⟩
  have hz := cCoordStar_eq_zero_of_nCoord_lt' hq hlt
  omega

/-- Exact decomposition formula by number of essential coordinates: for $q \ge 2$ and all
$n, m \ge 0$,
$$c_q^{\mathrm{coord}}(n, m) = \sum_{h = m}^{N_q^{\mathrm{coord}}(m)}
  \binom{n}{h} \, c_q^{\mathrm{coord}*}(h, m).$$ -/
theorem eq_coord_formula_modified {q n m : ℕ} (hq : 2 ≤ q) :
    cCoord q n m = ∑ h ∈ Finset.Icc m (nCoord q m), n.choose h * cCoordStar q h m := by
  classical
  let partSet := Finset.univ.filter fun P : Finset (Finset (Fin n → Fin q)) ↦
    IsSubcubePartition q n m P
  have hcard_mem : ∀ P ∈ partSet, (activeCoords P).card ∈ Finset.Icc m (nCoord q m) := by
    intro P hP
    rw [Finset.mem_filter] at hP
    exact Finset.mem_Icc.mpr
      ⟨card_activeCoords_ge_of_partition hq hP.2, card_activeCoords_le_nCoord hq hP.2⟩
  rw [cCoord_def, Finset.card_eq_sum_card_fiberwise (f := fun P ↦ (activeCoords P).card)
    (s := partSet) (t := Finset.Icc m (nCoord q m)) hcard_mem]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  let fibH := Finset.univ.filter fun H : Finset (Fin n) ↦ H.card = h
  have hfib_card : fibH.card = n.choose h := by
    have hEq : fibH = (Finset.univ : Finset (Fin n)).powersetCard h := by
      ext H; simp [fibH, Finset.mem_powersetCard]
    rw [hEq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hHmem : ∀ P ∈ partSet.filter (fun P ↦ (activeCoords P).card = h),
      activeCoords P ∈ fibH := fun P hP ↦ by
    rw [Finset.mem_filter] at hP
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP.2⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := activeCoords)
    (s := partSet.filter fun P ↦ (activeCoords P).card = h) (t := fibH) hHmem]
  have hconst : ∀ H ∈ fibH,
      ((partSet.filter fun P ↦ (activeCoords P).card = h).filter
        fun P ↦ activeCoords P = H).card = cCoordStar q h m := by
    intro H hH
    rw [Finset.mem_filter] at hH
    let primSet := Finset.univ.filter fun P' : Finset (Finset (Fin h → Fin q)) ↦
      IsSubcubePartition q h m P' ∧ IsAPrimitivePartition P'
    rw [cCoordStar_def]
    refine Finset.card_bij (fun P hP ↦ restrictPartition H hH.2 P) ?_ ?_ ?_
    · intro P hP
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, partSet] at hP
      have hspec := restrictPartition_spec hq hP.1.1 hP.2 hH.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.1, hspec.2.1⟩
    · intro P₁ hP₁ P₂ hP₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, partSet] at hP₁ hP₂
      have hs₁ := restrictPartition_spec hq hP₁.1.1 hP₁.2 hH.2
      have hs₂ := restrictPartition_spec hq hP₂.1.1 hP₂.2 hH.2
      calc
        P₁ = liftPartition H hH.2 (restrictPartition H hH.2 P₁) := hs₁.2.2.symm
        _ = liftPartition H hH.2 (restrictPartition H hH.2 P₂) := by rw [heq]
        _ = P₂ := hs₂.2.2
    · intro P' hP'
      rw [Finset.mem_filter] at hP'
      refine ⟨liftPartition H hH.2 P', ?_, restrictPartition_liftPartition (by omega) H hH.2 P'⟩
      have hpart := liftPartition_isSubcubePartition H hH.2 hP'.2.1
      have hact := activeCoords_liftPartition hq H hH.2 hP'.2.1 hP'.2.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, partSet, hpart, hact, hH.2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hfib_card]

end ExactFormula

/-! ### Section 1: General Asymptotic Form -/

section GeneralAsymptotics

/-- The singleton-subcube partition of $\mathbf{Z}_q^m$ into $q^m$ subcubes of codimension `m`
(0-dimensional subcubes) is A-primitive for $q \ge 2$. -/
lemma cCoordStar_self_pos {q m : ℕ} (hq : 2 ≤ q) : 0 < cCoordStar q m m := by
  classical
  let P : Finset (Finset (Fin m → Fin q)) := Finset.univ.image fun w : Fin m → Fin q ↦ {w}
  have hP : IsSubcubePartition q m m P := by
    refine ⟨?_, ?_, ?_⟩
    · intro S hS
      rw [Finset.mem_image] at hS
      rcases hS with ⟨w, _, rfl⟩
      let p : StarPattern q m := fun j ↦ some (w j)
      have hfix : fixedCount p = m := by
        rw [fixedCount_def]; simp [p]
      have hsub : subcubeFinset p = {w} := by
        ext v
        rw [mem_subcubeFinset_iff, Finset.mem_singleton]
        exact ⟨fun hv ↦ funext fun j ↦ hv j (w j) rfl, fun hv j a hja ↦ by
          subst hv; exact Option.some.inj hja⟩
      exact ⟨p, hfix, hsub.symm⟩
    · intro S₁ hS₁ S₂ hS₂ hne
      rw [Finset.mem_coe, Finset.mem_image] at hS₁ hS₂
      rcases hS₁ with ⟨w₁, _, rfl⟩
      rcases hS₂ with ⟨w₂, _, rfl⟩
      change Disjoint ({w₁} : Finset (Fin m → Fin q)) {w₂}
      rw [Finset.disjoint_singleton]
      intro h; exact hne (congrArg singleton h)
    · ext v
      simp [P]
  have hprim : IsAPrimitivePartition P := by
    rw [isAPrimitivePartition_iff]
    intro j
    let w : Fin m → Fin q := fun _ ↦ ⟨0, by omega⟩
    exact ⟨{w}, Finset.mem_image_of_mem _ (Finset.mem_univ w), ⟨0, by omega⟩, fun v hv ↦ by
      rw [Finset.mem_singleton] at hv; subst hv; rfl⟩
  rw [cCoordStar_def, Finset.card_pos]
  exact ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ P, hP, hprim⟩⟩

lemma le_nCoord {q m : ℕ} (hq : 2 ≤ q) : m ≤ nCoord q m := by
  by_contra hlt
  push Not at hlt
  have hz := cCoordStar_eq_zero_of_nCoord_lt' hq hlt
  have hp := cCoordStar_self_pos (m := m) hq
  omega

/-- For $q \ge 2$ and every $m \ge 0$, $c_q^{\mathrm{coord}*}(N_q^{\mathrm{coord}}(m), m) > 0$. -/
theorem cCoordStar_nCoord_pos {q m : ℕ} (hq : 2 ≤ q) :
    0 < cCoordStar q (nCoord q m) m := by
  by_cases hn : nCoord q m = 0
  · have hm : m = 0 := by have := le_nCoord (m := m) hq; omega
    subst hm; rw [hn, cCoordStar_zero_zero (by omega)]; exact Nat.zero_lt_one
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hmem : ∀ n > nCoord q m, cCoordStar q n m = 0 := Nat.sInf_mem (nonempty_nCoord_set hq)
    by_contra hle
    have hzero : cCoordStar q (k + 1) m = 0 := by
      have h0 : cCoordStar q (nCoord q m) m = 0 := by omega
      rwa [hk] at h0
    have hkmem : k ∈ { N : ℕ | ∀ n > N, cCoordStar q n m = 0 } := fun n hn' ↦ by
      by_cases heq : n = k + 1
      · exact heq ▸ hzero
      · exact hmem n (by rw [hk]; omega)
    have hinf : nCoord q m ≤ k := Nat.sInf_le hkmem
    omega

/-- General asymptotic formula in terms of $N_q^{\mathrm{coord}}(m)$: for fixed $q \ge 2$ and
$m \ge 0$, as $n \to \infty$,
$$c_q^{\mathrm{coord}}(n, m) \sim \frac{c_q^{\mathrm{coord}*}(N_q^{\mathrm{coord}}(m), m)}
  {N_q^{\mathrm{coord}}(m)!} \, n^{N_q^{\mathrm{coord}}(m)}.$$ -/
theorem cCoord_isEquivalent {q m : ℕ} (hq : 2 ≤ q) :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ ↦ (cCoord q n m : ℝ))
      (fun n : ℕ ↦ ((cCoordStar q (nCoord q m) m : ℝ) /
        (Nat.factorial (nCoord q m) : ℝ)) * (n : ℝ) ^ nCoord q m) := by
  set N := nCoord q m
  set C : ℝ := (cCoordStar q N m : ℝ) / (Nat.factorial N : ℝ)
  have hCpos : 0 < C := by
    have h1 : 0 < (cCoordStar q N m : ℝ) := Nat.cast_pos.mpr (cCoordStar_nCoord_pos hq)
    have h2 : 0 < (Nat.factorial N : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    exact div_pos h1 h2
  have hCne : C ≠ 0 := hCpos.ne'
  have hmain : Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (n.choose N : ℝ) * (cCoordStar q N m : ℝ))
      (fun n : ℕ ↦ C * (n : ℝ) ^ N) := by
    have hch := (isEquivalent_choose N).mul
      (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ (cCoordStar q N m : ℝ)) (l := Filter.atTop))
    refine hch.trans_eventuallyEq (Filter.Eventually.of_forall fun n ↦ ?_)
    simp only [Pi.mul_apply, C, div_eq_mul_inv]
    ring
  have hsub : (fun n : ℕ ↦ ∑ h ∈ Finset.Ico m N,
      (n.choose h : ℝ) * (cCoordStar q h m : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ C * (n : ℝ) ^ N) := by
    have hsum : (∑ h ∈ Finset.Ico m N,
        fun n : ℕ ↦ (n.choose h : ℝ) * (cCoordStar q h m : ℝ)) =o[Filter.atTop]
        (fun n : ℕ ↦ C * (n : ℝ) ^ N) := by
      refine Asymptotics.IsLittleO.sum fun h hh ↦ ?_
      rw [Finset.mem_Ico] at hh
      have hlt : h < N := hh.2
      have hpow : (fun n : ℕ ↦ (n : ℝ) ^ h) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ N) :=
        (Asymptotics.isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) hlt).natCast_atTop
      have hbig : (fun n : ℕ ↦ (n.choose h : ℝ) * (cCoordStar q h m : ℝ)) =O[Filter.atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ h) :=
        ((isTheta_choose h).isBigO.const_mul_left (cCoordStar q h m : ℝ)).congr_left fun n ↦
          mul_comm _ _
      exact (hbig.trans_isLittleO hpow).trans_isBigO
        ((Asymptotics.isBigO_refl _ _).const_mul_right hCne)
    exact hsum.congr_left fun n ↦ by simp [Finset.sum_apply]
  have hsum_eq : (fun n : ℕ ↦ (cCoord q n m : ℝ)) =
      (fun n : ℕ ↦ ∑ h ∈ Finset.Ico m N, (n.choose h : ℝ) * (cCoordStar q h m : ℝ)) +
        (fun n : ℕ ↦ (n.choose N : ℝ) * (cCoordStar q N m : ℝ)) := by
    funext n
    simp only [Pi.add_apply, eq_coord_formula_modified hq, Nat.cast_sum, Nat.cast_mul]
    have hmN : m ≤ N := le_nCoord hq
    rw [Finset.Icc_eq_cons_Ico hmN, Finset.sum_cons, add_comm]
  rw [hsum_eq]
  exact hsub.add_isEquivalent hmain

end GeneralAsymptotics

/-! ### Section 3: Recursive Cutting Lower Bound -/

section RecursiveCutLowerBound

private lemma geomSum_mul_sub_one_add_one {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    geomSum q m * (q - 1) + 1 = q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [geomSum_succ']
    calc
      (1 + q * geomSum q m) * (q - 1) + 1
          = q - 1 + 1 + q * (geomSum q m * (q - 1)) := by ring
      _ = q + q * (geomSum q m * (q - 1)) := by omega
      _ = q * (geomSum q m * (q - 1) + 1) := by ring
      _ = q * q ^ m := by rw [ih]
      _ = q ^ (m + 1) := by rw [pow_succ']

lemma le_geomSum {q : ℕ} (hq : 1 ≤ q) (m : ℕ) : m ≤ geomSum q m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [geomSum_succ']
    have hq1 : 1 * m ≤ q * geomSum q m := Nat.mul_le_mul hq ih
    omega

/-- The $a$-th slice of a distinct-coordinate embedding `f : Fin (geomSum q (m + 1)) ↪ Fin n`,
selecting the `geomSum q m` coordinates for branch $a \in \mathrm{Fin}\,q$. -/
def branchSlice {q m n : ℕ} (f : Fin (geomSum q (m + 1)) ↪ Fin n) (a : Fin q) :
    Fin (geomSum q m) ↪ Fin n where
  toFun k := f ⟨1 + a.1 * geomSum q m + k.1, by
    have ha : a.1 + 1 ≤ q := a.2
    have hlt : 1 + a.1 * geomSum q m + k.1 < 1 + q * geomSum q m := by
      calc
        1 + a.1 * geomSum q m + k.1 < 1 + a.1 * geomSum q m + geomSum q m := by omega
        _ = 1 + (a.1 + 1) * geomSum q m := by ring
        _ ≤ 1 + q * geomSum q m := by
          gcongr
    rw [geomSum_succ']
    exact hlt⟩
  inj' k₁ k₂ heq := by
    have h := f.injective heq
    simp only [Fin.ext_iff] at h ⊢
    omega

lemma branchSlice_eq_apply {q m n : ℕ} (f : Fin (geomSum q (m + 1)) ↪ Fin n)
    (a : Fin q) (k : Fin (geomSum q m)) {j : Fin (geomSum q (m + 1))}
    (hj : j.1 = 1 + a.1 * geomSum q m + k.1) :
    branchSlice f a k = f j :=
  congrArg f (Fin.ext hj.symm)

private lemma branchSlice_ne_head {q m n : ℕ} (f : Fin (geomSum q (m + 1)) ↪ Fin n)
    (a : Fin q) (k : Fin (geomSum q m)) :
    branchSlice f a k ≠ f ⟨0, by rw [geomSum_succ']; omega⟩ := by
  intro heq
  have h := f.injective heq
  simp only [Fin.ext_iff] at h
  omega

private lemma branchSlice_disjoint {q m n : ℕ} (f : Fin (geomSum q (m + 1)) ↪ Fin n)
    {a b : Fin q} (hab : a ≠ b) (k₁ k₂ : Fin (geomSum q m)) :
    branchSlice f a k₁ ≠ branchSlice f b k₂ := by
  intro heq
  have h := f.injective heq
  simp only [Fin.ext_iff] at h
  have hne : a.1 ≠ b.1 := fun hval ↦ hab (Fin.ext hval)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h1 : a.1 * geomSum q m + k₁.1 < (a.1 + 1) * geomSum q m := by
      rw [add_mul, one_mul]; omega
    have h2 : (a.1 + 1) * geomSum q m ≤ b.1 * geomSum q m :=
      Nat.mul_le_mul_right (geomSum q m) hlt
    omega
  · have h1 : b.1 * geomSum q m + k₂.1 < (b.1 + 1) * geomSum q m := by
      rw [add_mul, one_mul]; omega
    have h2 : (b.1 + 1) * geomSum q m ≤ a.1 * geomSum q m :=
      Nat.mul_le_mul_right (geomSum q m) hlt
    omega

/-- The recursive cutting partition of $\mathbf{Z}_q^n$ associated with an ordered injection
`f : Fin (geomSum q m) ↪ Fin n`: for `m = 0`, `{Finset.univ}`; for `m + 1`, cut along `f 0`
into `q` hyperplanes and recursively partition each branch using disjoint slices of `f`. -/
noncomputable def cutPartition (q n : ℕ) :
    ∀ m : ℕ, (Fin (geomSum q m) ↪ Fin n) → Finset (Finset (Fin n → Fin q))
  | 0, _ => {Finset.univ}
  | m + 1, f =>
    (Finset.univ : Finset (Fin q)).biUnion fun a ↦
      (cutPartition q n m (branchSlice f a)).image fun S ↦
        S.filter fun v ↦ v (f ⟨0, by rw [geomSum_succ']; omega⟩) = a

lemma cutPartition_zero (q n : ℕ) (f : Fin (geomSum q 0) ↪ Fin n) :
    cutPartition q n 0 f = {Finset.univ} := rfl

lemma cutPartition_succ (q n m : ℕ) (f : Fin (geomSum q (m + 1)) ↪ Fin n) :
    cutPartition q n (m + 1) f =
      (Finset.univ : Finset (Fin q)).biUnion fun a ↦
        (cutPartition q n m (branchSlice f a)).image fun S ↦
          S.filter fun v ↦ v (f ⟨0, by rw [geomSum_succ']; omega⟩) = a := rfl

private lemma cutPartition_spec (q n : ℕ) :
    ∀ m : ℕ, ∀ f : Fin (geomSum q m) ↪ Fin n,
      IsSubcubePartition q n m (cutPartition q n m f) ∧
        ∀ S ∈ cutPartition q n m f, ∃ p : StarPattern q n,
          fixedCount p = m ∧ S = subcubeFinset p ∧
          ∀ j : Fin n, (p j).isSome → j ∈ Set.range f := by
  intro m
  induction m with
  | zero =>
    intro f
    refine ⟨⟨?_, by rw [cutPartition_zero, Finset.coe_singleton]; exact
        Set.pairwiseDisjoint_singleton _ _, by simp [cutPartition_zero]⟩, ?_⟩
    · intro S hS
      rw [cutPartition_zero, Finset.mem_singleton] at hS
      subst hS
      exact ⟨fun _ ↦ none, fixedCount_const_none q n, (subcubeFinset_const_none q n).symm⟩
    · intro S hS
      rw [cutPartition_zero, Finset.mem_singleton] at hS
      subst hS
      exact ⟨fun _ ↦ none, fixedCount_const_none q n, (subcubeFinset_const_none q n).symm,
        fun j hj ↦ by simp at hj⟩
  | succ m ih =>
    intro f
    set j₀ := f ⟨0, by rw [geomSum_succ']; omega⟩
    have ih' := fun a : Fin q ↦ ih (branchSlice f a)
    have hcodim : ∀ S ∈ cutPartition q n (m + 1) f, ∃ p : StarPattern q n,
        fixedCount p = m + 1 ∧ S = subcubeFinset p ∧
        ∀ j : Fin n, (p j).isSome → j ∈ Set.range f := by
      intro S hS
      rw [cutPartition_succ, Finset.mem_biUnion] at hS
      rcases hS with ⟨a, _, hSa⟩
      rw [Finset.mem_image] at hSa
      rcases hSa with ⟨T, hT, rfl⟩
      rcases (ih' a).2 T hT with ⟨p, hfp, rfl, hsupp⟩
      have hpj₀ : p j₀ = none := by
        by_contra hne
        have hsome : (p j₀).isSome := Option.isSome_iff_ne_none.mpr hne
        rcases hsupp j₀ hsome with ⟨k, hk⟩
        exact branchSlice_ne_head f a k hk
      refine ⟨Function.update p j₀ (some a), ?_, ?_, ?_⟩
      · rw [fixedCount_update_some_of_none hpj₀ a, hfp]
      · ext v
        rw [Finset.mem_filter, mem_subcubeFinset_update_iff_of_none hpj₀ a v]
      · intro j hj
        by_cases heq : j = j₀
        · subst heq; exact ⟨⟨0, by rw [geomSum_succ']; omega⟩, rfl⟩
        · rw [Function.update_of_ne heq] at hj
          rcases hsupp j hj with ⟨k, rfl⟩
          exact ⟨_, rfl⟩
    refine ⟨⟨fun S hS ↦ ?_, ?_, ?_⟩, hcodim⟩
    · rcases hcodim S hS with ⟨p, hfp, hSp, _⟩
      exact ⟨p, hfp, hSp⟩
    · intro S₁ hS₁ S₂ hS₂ hne
      rw [Finset.mem_coe, cutPartition_succ, Finset.mem_biUnion] at hS₁ hS₂
      rcases hS₁ with ⟨a₁, _, hS₁⟩
      rcases hS₂ with ⟨a₂, _, hS₂⟩
      rw [Finset.mem_image] at hS₁ hS₂
      rcases hS₁ with ⟨T₁, hT₁, rfl⟩
      rcases hS₂ with ⟨T₂, hT₂, rfl⟩
      by_cases ha : a₁ = a₂
      · subst ha
        have hneT : T₁ ≠ T₂ := fun h ↦ hne (congrArg (fun T ↦ T.filter fun v ↦ v j₀ = a₁) h)
        exact Finset.disjoint_filter_filter ((ih' a₁).1.2.1 hT₁ hT₂ hneT)
      · change Disjoint (T₁.filter fun v ↦ v j₀ = a₁) (T₂.filter fun v ↦ v j₀ = a₂)
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        rw [Finset.mem_filter] at hv₁ hv₂
        exact ha (hv₁.2.symm.trans hv₂.2)
    · ext v
      simp only [Finset.mem_biUnion, cutPartition_succ, Finset.mem_image, id_eq,
        Finset.mem_univ, iff_true]
      have hv : v ∈ (cutPartition q n m (branchSlice f (v j₀))).biUnion id := by
        rw [(ih' (v j₀)).1.2.2]; exact Finset.mem_univ v
      rw [Finset.mem_biUnion] at hv
      rcases hv with ⟨T, hT, hvT⟩
      exact ⟨T.filter (fun w ↦ w j₀ = v j₀),
        ⟨v j₀, trivial, T, hT, rfl⟩, Finset.mem_filter.mpr ⟨hvT, rfl⟩⟩

lemma cutPartition_isSubcubePartition {q n m : ℕ}
    (f : Fin (geomSum q m) ↪ Fin n) :
    IsSubcubePartition q n m (cutPartition q n m f) :=
  (cutPartition_spec q n m f).1

private lemma cutPartition_mem_eq_of_head {q n m : ℕ}
    (f : Fin (geomSum q (m + 1)) ↪ Fin n) :
    ∀ S ∈ cutPartition q n (m + 1) f,
      ∃ a : Fin q, ∀ v ∈ S, v (f ⟨0, by rw [geomSum_succ']; omega⟩) = a := by
  intro S hS
  rw [cutPartition_succ, Finset.mem_biUnion] at hS
  rcases hS with ⟨a, _, hSa⟩
  rw [Finset.mem_image] at hSa
  rcases hSa with ⟨_, _, rfl⟩
  exact ⟨a, fun _ hv ↦ (Finset.mem_filter.mp hv).2⟩

private lemma cutPartition_unique_all_fixed {q n m : ℕ} (hq : 2 ≤ q)
    (f : Fin (geomSum q (m + 1)) ↪ Fin n) {j : Fin n}
    (hj : ∀ S ∈ cutPartition q n (m + 1) f, ∃ a : Fin q, ∀ v ∈ S, v j = a) :
    j = f ⟨0, by rw [geomSum_succ']; omega⟩ := by
  by_contra hne
  have h1 : ∀ a : Fin q, ∃ S ∈ cutPartition q n m (branchSlice f a),
      ∃ c : Fin q, ∀ v ∈ S, v j = c := by
    intro a
    have hP := cutPartition_spec q n m (branchSlice f a)
    have hnon : (cutPartition q n m (branchSlice f a)).Nonempty := by
      have hcard := hP.1.card_eq (by omega)
      rw [← Finset.card_pos, hcard]
      exact pow_pos (by omega) m
    rcases hnon with ⟨T, hT⟩
    have hmem : T.filter (fun v ↦ v (f ⟨0, by rw [geomSum_succ']; omega⟩) = a) ∈
        cutPartition q n (m + 1) f := by
      rw [cutPartition_succ, Finset.mem_biUnion]
      exact ⟨a, Finset.mem_univ _, Finset.mem_image_of_mem _ hT⟩
    rcases hj _ hmem with ⟨c, hc⟩
    rcases hP.2 T hT with ⟨p, _, rfl, hsupp⟩
    have hpj₀ : p (f ⟨0, by rw [geomSum_succ']; omega⟩) = none := by
      by_contra hnot
      have hsome : (p (f ⟨0, by rw [geomSum_succ']; omega⟩)).isSome :=
        Option.isSome_iff_ne_none.mpr hnot
      rcases hsupp _ hsome with ⟨k, hk⟩
      exact branchSlice_ne_head f a k hk
    have hsub : subcubeFinset (Function.update p (f ⟨0, by rw [geomSum_succ']; omega⟩) (some a)) =
        (subcubeFinset p).filter (fun v ↦ v (f ⟨0, by rw [geomSum_succ']; omega⟩) = a) := by
      ext v; rw [Finset.mem_filter, mem_subcubeFinset_update_iff_of_none hpj₀ a v]
    rw [← hsub] at hc
    have hsomej := (exists_forall_mem_subcubeFinset_eq_iff hq _ j).mp ⟨c, hc⟩
    rw [Function.update_of_ne hne] at hsomej
    exact ⟨subcubeFinset p, hT, (exists_forall_mem_subcubeFinset_eq_iff hq p j).mpr hsomej⟩
  let a₀ : Fin q := ⟨0, by omega⟩
  let a₁ : Fin q := ⟨1, by omega⟩
  have ha01 : a₀ ≠ a₁ := by simp [a₀, a₁, Fin.ext_iff]
  rcases h1 a₀ with ⟨T₀, hT₀, c₀, hc₀⟩
  rcases h1 a₁ with ⟨T₁, hT₁, c₁, hc₁⟩
  rcases (cutPartition_spec q n m (branchSlice f a₀)).2 T₀ hT₀ with
    ⟨p₀, _, hT₀eq, hsupp₀⟩
  rcases (cutPartition_spec q n m (branchSlice f a₁)).2 T₁ hT₁ with
    ⟨p₁, _, hT₁eq, hsupp₁⟩
  rw [hT₀eq] at hc₀
  rw [hT₁eq] at hc₁
  have hs₀ := (exists_forall_mem_subcubeFinset_eq_iff hq p₀ j).mp ⟨c₀, hc₀⟩
  have hs₁ := (exists_forall_mem_subcubeFinset_eq_iff hq p₁ j).mp ⟨c₁, hc₁⟩
  rcases hsupp₀ j hs₀ with ⟨k₀, hk₀⟩
  rcases hsupp₁ j hs₁ with ⟨k₁, hk₁⟩
  exact branchSlice_disjoint f ha01 k₀ k₁ (hk₀.trans hk₁.symm)

private def freeCoordInCube {q n : ℕ} (j₀ : Fin n) (S : Finset (Fin n → Fin q)) :
    Finset (Fin n → Fin q) :=
  (Finset.univ : Finset (Fin q)).biUnion fun c ↦ S.image fun v ↦ Function.update v j₀ c

private lemma freeCoordInCube_filter {q n : ℕ} {p : StarPattern q n}
    {j₀ : Fin n} (hpj₀ : p j₀ = none) (a : Fin q) :
    freeCoordInCube j₀ ((subcubeFinset p).filter fun v ↦ v j₀ = a) = subcubeFinset p := by
  ext w
  rw [freeCoordInCube, Finset.mem_biUnion]
  constructor
  · rintro ⟨c, _, hc⟩
    rw [Finset.mem_image] at hc
    rcases hc with ⟨v, hv, rfl⟩
    rw [Finset.mem_filter] at hv
    rw [mem_subcubeFinset_iff]
    intro j b hjb
    have hne : j ≠ j₀ := by rintro rfl; simp [hpj₀] at hjb
    rw [Function.update_of_ne hne]
    exact eq_of_mem_subcubeFinset_of_eq_some hv.1 hjb
  · intro hw
    refine ⟨w j₀, Finset.mem_univ _, Finset.mem_image.mpr ⟨Function.update w j₀ a, ?_, ?_⟩⟩
    · rw [Finset.mem_filter]
      refine ⟨mem_subcubeFinset_iff.mpr fun j b hjb ↦ ?_, Function.update_self _ _ _⟩
      have hne : j ≠ j₀ := by rintro rfl; simp [hpj₀] at hjb
      rw [Function.update_of_ne hne]
      exact eq_of_mem_subcubeFinset_of_eq_some hw hjb
    · ext k
      by_cases hk : k = j₀
      · subst hk; simp
      · simp [Function.update_of_ne hk]

private lemma cutPartition_branch_eq {q n m : ℕ} (hq : 2 ≤ q)
    (f : Fin (geomSum q (m + 1)) ↪ Fin n) (a : Fin q) :
    cutPartition q n m (branchSlice f a) =
      ((cutPartition q n (m + 1) f).filter fun S ↦
        ∀ v ∈ S, v (f ⟨0, by rw [geomSum_succ']; omega⟩) = a).image
        (freeCoordInCube (f ⟨0, by rw [geomSum_succ']; omega⟩)) := by
  set j₀ := f ⟨0, by rw [geomSum_succ']; omega⟩
  have hP := cutPartition_spec q n m (branchSlice f a)
  ext T
  rw [Finset.mem_image]
  constructor
  · intro hT
    rcases hP.2 T hT with ⟨p, _, rfl, hsupp⟩
    have hpj₀ : p j₀ = none := by
      by_contra hnot
      have hsome : (p j₀).isSome := Option.isSome_iff_ne_none.mpr hnot
      rcases hsupp j₀ hsome with ⟨k, hk⟩
      exact branchSlice_ne_head f a k hk
    refine ⟨(subcubeFinset p).filter (fun v ↦ v j₀ = a), ?_,
      freeCoordInCube_filter hpj₀ a⟩
    rw [Finset.mem_filter]
    refine ⟨?_, fun _ hv ↦ (Finset.mem_filter.mp hv).2⟩
    rw [cutPartition_succ, Finset.mem_biUnion]
    exact ⟨a, Finset.mem_univ _, Finset.mem_image_of_mem _ hT⟩
  · rintro ⟨S, hS, rfl⟩
    rw [Finset.mem_filter, cutPartition_succ, Finset.mem_biUnion] at hS
    rcases hS with ⟨⟨b, _, hSb⟩, hSa⟩
    rw [Finset.mem_image] at hSb
    rcases hSb with ⟨T₀, hT₀, rfl⟩
    rcases (cutPartition_spec q n m (branchSlice f b)).2 T₀ hT₀ with
      ⟨p, _, hT₀eq, hsupp⟩
    rw [hT₀eq] at hT₀
    have hpj₀ : p j₀ = none := by
      by_contra hnot
      have hsome : (p j₀).isSome := Option.isSome_iff_ne_none.mpr hnot
      rcases hsupp j₀ hsome with ⟨k, hk⟩
      exact branchSlice_ne_head f b k hk
    obtain ⟨v₀, hv₀, hv₀j⟩ := exists_mem_subcubeFinset_update (by omega) p hpj₀ b
    have hv₀mem : v₀ ∈ T₀.filter (fun v ↦ v j₀ = b) :=
      Finset.mem_filter.mpr ⟨hT₀eq ▸ hv₀, hv₀j⟩
    have hba : b = a := hv₀j.symm.trans (hSa v₀ hv₀mem)
    subst hba
    rw [hT₀eq, freeCoordInCube_filter hpj₀ b]
    exact hT₀

/-- Distinct ordered tuples of `(q^m - 1)/(q - 1)` coordinates produce distinct codimension-`m`
subcube partitions under `cutPartition`. -/
lemma cutPartition_injective {q n : ℕ} (hq : 2 ≤ q) :
    ∀ m : ℕ, Function.Injective (cutPartition q n m) := by
  intro m
  induction m with
  | zero =>
    intro f₁ f₂ _
    ext k
    have hk : k.1 < 0 := by simpa [geomSum_zero] using k.2
    omega
  | succ m ih =>
    intro f₁ f₂ heq
    set j₁ := f₁ ⟨0, by rw [geomSum_succ']; omega⟩
    set j₂ := f₂ ⟨0, by rw [geomSum_succ']; omega⟩
    have hj₁_all : ∀ S ∈ cutPartition q n (m + 1) f₁, ∃ a : Fin q, ∀ v ∈ S, v j₁ = a :=
      cutPartition_mem_eq_of_head f₁
    have hj₁_in_f₂ : ∀ S ∈ cutPartition q n (m + 1) f₂, ∃ a : Fin q, ∀ v ∈ S, v j₁ = a := by
      rw [← heq]; exact hj₁_all
    have hj_eq : j₁ = j₂ := cutPartition_unique_all_fixed hq f₂ hj₁_in_f₂
    have hbranch : ∀ a : Fin q, branchSlice f₁ a = branchSlice f₂ a := by
      intro a
      apply ih
      rw [cutPartition_branch_eq hq f₁ a, cutPartition_branch_eq hq f₂ a]
      simp only [heq]
      change Finset.image (freeCoordInCube j₁)
          ({S ∈ cutPartition q n (m + 1) f₂ | ∀ v ∈ S, v j₁ = a}) =
        Finset.image (freeCoordInCube j₂)
          ({S ∈ cutPartition q n (m + 1) f₂ | ∀ v ∈ S, v j₂ = a})
      rw [hj_eq]
    ext k
    by_cases hk0 : k.1 = 0
    · have hk : k = ⟨0, by rw [geomSum_succ']; omega⟩ := Fin.ext hk0
      rw [hk]
      exact congrArg Fin.val hj_eq
    · have hpos : 0 < k.1 := Nat.pos_of_ne_zero hk0
      have hklt : k.1 < 1 + q * geomSum q m := by
        simpa only [geomSum_succ'] using k.2
      have hkm : k.1 - 1 < geomSum q m * q := by
        rw [mul_comm]; omega
      by_cases hgm : geomSum q m = 0
      · exfalso
        rw [hgm, zero_mul] at hkm
        omega
      · have hgm_pos : 0 < geomSum q m := Nat.pos_of_ne_zero hgm
        let a : Fin q := ⟨(k.1 - 1) / geomSum q m, Nat.div_lt_of_lt_mul hkm⟩
        let r : Fin (geomSum q m) := ⟨(k.1 - 1) % geomSum q m, Nat.mod_lt _ hgm_pos⟩
        have hkval : k = ⟨1 + a.1 * geomSum q m + r.1, by
            have hdm := Nat.div_add_mod (k.1 - 1) (geomSum q m)
            have h1 : 1 + a.1 * geomSum q m + r.1 = k.1 := by
              dsimp only [a, r]
              rw [mul_comm, add_assoc, hdm]
              omega
            rw [geomSum_succ']
            omega⟩ := by
          ext
          have hdm := Nat.div_add_mod (k.1 - 1) (geomSum q m)
          dsimp only [a, r]
          rw [mul_comm, add_assoc, hdm]
          omega
        have hba := congrArg (fun g : Fin (geomSum q m) ↪ Fin n ↦ (g r : ℕ)) (hbranch a)
        dsimp only [branchSlice, Function.Embedding.coeFn_mk] at hba
        have hEq1 : (⟨1 + a.1 * geomSum q m + r.1, by
            have hdm := Nat.div_add_mod (k.1 - 1) (geomSum q m)
            have h1 : 1 + a.1 * geomSum q m + r.1 = k.1 := by
              dsimp only [a, r]; rw [mul_comm, add_assoc, hdm]; omega
            rw [geomSum_succ']; omega⟩ : Fin (geomSum q (m + 1))) = k := hkval.symm
        calc
          (f₁ k : ℕ) = (f₁ ⟨1 + a.1 * geomSum q m + r.1, by
              have hdm := Nat.div_add_mod (k.1 - 1) (geomSum q m)
              have h1 : 1 + a.1 * geomSum q m + r.1 = k.1 := by
                dsimp only [a, r]; rw [mul_comm, add_assoc, hdm]; omega
              rw [geomSum_succ']; omega⟩ : ℕ) := congrArg (fun i ↦ (f₁ i : ℕ)) hEq1.symm
          _ = (f₂ ⟨1 + a.1 * geomSum q m + r.1, by
              have hdm := Nat.div_add_mod (k.1 - 1) (geomSum q m)
              have h1 : 1 + a.1 * geomSum q m + r.1 = k.1 := by
                dsimp only [a, r]; rw [mul_comm, add_assoc, hdm]; omega
              rw [geomSum_succ']; omega⟩ : ℕ) := hba
          _ = (f₂ k : ℕ) := congrArg (fun i ↦ (f₂ i : ℕ)) hEq1

private lemma cutPartition_isAPrimitive_of_eq {q m : ℕ} (hq : 2 ≤ q)
    (f : Fin (geomSum q m) ↪ Fin (geomSum q m)) :
    IsAPrimitivePartition (cutPartition q (geomSum q m) m f) := by
  have heq : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨f.injective, rfl⟩
  suffices h : ∀ k : ℕ, ∀ (n : ℕ) (g : Fin (geomSum q k) ↪ Fin n) (j : Fin n),
      j ∈ Set.range g → ∃ S ∈ cutPartition q n k g, ∃ a : Fin q, ∀ v ∈ S, v j = a by
    rw [isAPrimitivePartition_iff]
    intro j
    exact h m (geomSum q m) f j ((Equiv.ofBijective f heq).surjective j)
  intro k
  induction k with
  | zero =>
    rintro n g j ⟨i, _⟩
    have hi : i.1 < 0 := by simpa [geomSum_zero] using i.2
    omega
  | succ k ih =>
    rintro n g j ⟨i, rfl⟩
    by_cases hi0 : i.1 = 0
    · have hi : i = ⟨0, by rw [geomSum_succ']; omega⟩ := Fin.ext hi0
      rw [hi]
      have hne : (cutPartition q n (k + 1) g).Nonempty := by
        have hcard := (cutPartition_isSubcubePartition g).card_eq (by omega)
        rw [← Finset.card_pos, hcard]
        exact pow_pos (by omega) (k + 1)
      rcases hne with ⟨S, hS⟩
      obtain ⟨a, ha⟩ := cutPartition_mem_eq_of_head g S hS
      exact ⟨S, hS, a, ha⟩
    · have hpos : 0 < i.1 := Nat.pos_of_ne_zero hi0
      have hilt : i.1 < 1 + q * geomSum q k := by
        simpa only [geomSum_succ'] using i.2
      have him : i.1 - 1 < geomSum q k * q := by
        rw [mul_comm]; omega
      have hgk : 0 < geomSum q k := by
        by_contra h0
        have h0' : geomSum q k = 0 := by omega
        rw [h0', zero_mul] at him
        omega
      let a : Fin q := ⟨(i.1 - 1) / geomSum q k, Nat.div_lt_of_lt_mul him⟩
      let r : Fin (geomSum q k) := ⟨(i.1 - 1) % geomSum q k, Nat.mod_lt _ hgk⟩
      have hi_eq : (⟨1 + a.1 * geomSum q k + r.1, by
            have hdm := Nat.div_add_mod (i.1 - 1) (geomSum q k)
            have h1 : 1 + a.1 * geomSum q k + r.1 = i.1 := by
              dsimp only [a, r]; rw [mul_comm, add_assoc, hdm]; omega
            rw [geomSum_succ']; omega⟩ : Fin (geomSum q (k + 1))) = i := by
        ext
        have hdm := Nat.div_add_mod (i.1 - 1) (geomSum q k)
        dsimp only [a, r]
        rw [mul_comm, add_assoc, hdm]
        omega
      have hir : branchSlice g a r = g i := by
        dsimp only [branchSlice, Function.Embedding.coeFn_mk]
        exact congrArg g hi_eq
      rcases ih n (branchSlice g a) (g i) ⟨r, hir⟩ with ⟨T, hT, c, hc⟩
      refine ⟨T.filter (fun v ↦ v (g ⟨0, by rw [geomSum_succ']; omega⟩) = a), ?_, c,
        fun v hv ↦ hc v (Finset.mem_filter.mp hv).1⟩
      rw [cutPartition_succ, Finset.mem_biUnion]
      exact ⟨a, Finset.mem_univ _, Finset.mem_image_of_mem _ hT⟩

/-- Explicit falling-factorial lower bound from recursive distinct cuts: for $q \ge 2$ and all
$n, m \ge 0$,
$$\prod_{i=1}^{\frac{q^m - 1}{q - 1}} (n - i + 1) = n^{\underline{\mathrm{geomSum}(q, m)}}
  \le c_q^{\mathrm{coord}}(n, m).$$ -/
theorem descFactorial_geomSum_le_cCoord {q n m : ℕ} (hq : 2 ≤ q) :
    n.descFactorial (geomSum q m) ≤ cCoord q n m := by
  classical
  let partSet := Finset.univ.filter fun P : Finset (Finset (Fin n → Fin q)) ↦
    IsSubcubePartition q n m P
  calc
    n.descFactorial (geomSum q m)
        = (Finset.univ : Finset (Fin (geomSum q m) ↪ Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    _ ≤ partSet.card := Finset.card_le_card_of_injOn (cutPartition q n m)
      (fun f _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, cutPartition_isSubcubePartition f⟩)
      (fun f₁ _ f₂ _ h ↦ cutPartition_injective hq m h)
    _ = cCoord q n m := (cCoord_def q n m).symm

/-- Product form of the recursive-cut lower bound:
$$\prod_{i \in \mathrm{range}(\mathrm{geomSum}(q, m))} (n - i) \le c_q^{\mathrm{coord}}(n, m).$$ -/
theorem prod_sub_le_cCoord {q n m : ℕ} (hq : 2 ≤ q) :
    (∏ i ∈ Finset.range (geomSum q m), (n - i)) ≤ cCoord q n m := by
  rw [← Nat.descFactorial_eq_prod_range]
  exact descFactorial_geomSum_le_cCoord hq

/-- At $n = (q^m - 1)/(q - 1)$, `cCoordStar q n m ≥ n! > 0`. -/
theorem factorial_geomSum_le_cCoordStar {q m : ℕ} (hq : 2 ≤ q) :
    Nat.factorial (geomSum q m) ≤ cCoordStar q (geomSum q m) m := by
  classical
  let K := geomSum q m
  let primSet := Finset.univ.filter fun P : Finset (Finset (Fin K → Fin q)) ↦
    IsSubcubePartition q K m P ∧ IsAPrimitivePartition P
  calc
    Nat.factorial K = K.descFactorial K := (Nat.descFactorial_self K).symm
    _ = (Finset.univ : Finset (Fin K ↪ Fin K)).card := by
      rw [Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin]
    _ ≤ primSet.card := Finset.card_le_card_of_injOn (cutPartition q K m)
      (fun f _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, cutPartition_isSubcubePartition f,
          cutPartition_isAPrimitive_of_eq hq f⟩)
      (fun f₁ _ f₂ _ h ↦ cutPartition_injective hq m h)
    _ = cCoordStar q K m := (cCoordStar_def q K m).symm

/-- Lower bound on the threshold dimension: for $q \ge 2$ and every $m \ge 0$,
$\frac{q^m - 1}{q - 1} \le N_q^{\mathrm{coord}}(m)$. -/
theorem geomSum_le_nCoord {q m : ℕ} (hq : 2 ≤ q) : geomSum q m ≤ nCoord q m := by
  by_contra hlt
  push Not at hlt
  have hz := cCoordStar_eq_zero_of_nCoord_lt' hq hlt
  have hpos : 0 < cCoordStar q (geomSum q m) m :=
    lt_of_lt_of_le (Nat.factorial_pos _) (factorial_geomSum_le_cCoordStar hq)
  omega

/-- Combined lower and upper bounds on $N_q^{\mathrm{coord}}(m)$: for $q \ge 2$ and $m \ge 1$,
$\frac{q^m - 1}{q - 1} \le N_q^{\mathrm{coord}}(m) \le m \cdot q^{m - 1}$. -/
theorem nCoord_bounds {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    (q ^ m - 1) / (q - 1) ≤ nCoord q m ∧ nCoord q m ≤ m * q ^ (m - 1) :=
  ⟨geomSum_eq_div (m := m) hq ▸ geomSum_le_nCoord hq, nCoord_le_mul_pow_sub_one hq hm⟩

/-- Asymptotic lower bound from recursive distinct cuts: for $q \ge 2$ and
$m \ge 0$, there exists an explicit lower-bound sequence $L(n) \le c_q^{\mathrm{coord}}(n, m)$
satisfying $L(n) \sim n^{(q^m - 1)/(q - 1)}$ as $n \to \infty$ (hence for every $\varepsilon > 0$,
eventually $(1 - \varepsilon) n^{(q^m - 1)/(q - 1)} \le c_q^{\mathrm{coord}}(n, m)$). -/
theorem cCoord_asymp_lower_bound {q m : ℕ} (hq : 2 ≤ q) :
    (∃ L : ℕ → ℝ,
      Asymptotics.IsEquivalent Filter.atTop L
        (fun n : ℕ ↦ (n : ℝ) ^ ((q ^ m - 1) / (q - 1))) ∧
      ∀ n : ℕ, L n ≤ (cCoord q n m : ℝ)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      (1 - ε) * (n : ℝ) ^ ((q ^ m - 1) / (q - 1)) ≤ (cCoord q n m : ℝ) := by
  have hdiv : (q ^ m - 1) / (q - 1) = geomSum q m := (geomSum_eq_div (m := m) hq).symm
  rw [hdiv]
  refine ⟨⟨fun n ↦ (n.descFactorial (geomSum q m) : ℝ), isEquivalent_descFactorial _,
    fun n ↦ Nat.cast_le.mpr (descFactorial_geomSum_le_cCoord hq)⟩, ?_⟩
  intro ε hε
  obtain ⟨φ, hφ, hEq⟩ := (isEquivalent_descFactorial (geomSum q m)).exists_eq_mul
  have hφ_ge : ∀ᶠ n : ℕ in Filter.atTop, 1 - ε ≤ φ n :=
    (hφ.eventually (Ioi_mem_nhds (by linarith : (1 - ε : ℝ) < 1))).mono fun n hn ↦ le_of_lt hn
  filter_upwards [hφ_ge, hEq] with n hnφ hnEq
  have hle : (n.descFactorial (geomSum q m) : ℝ) ≤ (cCoord q n m : ℝ) :=
    Nat.cast_le.mpr (descFactorial_geomSum_le_cCoord hq)
  have hpow : 0 ≤ (n : ℝ) ^ geomSum q m := by positivity
  calc
    (1 - ε) * (n : ℝ) ^ geomSum q m ≤ φ n * (n : ℝ) ^ geomSum q m :=
      mul_le_mul_of_nonneg_right hnφ hpow
    _ = (n.descFactorial (geomSum q m) : ℝ) := by simpa [Pi.mul_apply] using hnEq.symm
    _ ≤ (cCoord q n m : ℝ) := hle

end RecursiveCutLowerBound

end Papers.arxiv_2411_04479
