module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esme Bajo, Matthias Beck, Andrés R.
   Vindas-Meléndez, "$q$-Chromatic polynomials", arXiv:2403.19573,
   https://arxiv.org/abs/2403.19573. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import PaperLib.Combinatorics.Derangements.MajorIndex
public import PaperLib.Combinatorics.OrderPolytope.Ehrhart
public import Papers.arxiv_2403_19573.Defs

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $q$-Ehrhart Theory of Order Polytopes, Kim–Stanton, and Chapoton Reciprocity

Weighted $q$-Ehrhart theory of $\mathcal{O}(P)$ and $\mathcal{O}(P)^\circ$ from Section 2 of
Bajo–Beck–Vindas-Meléndez: interior lattice points, $q$-Ehrhart counting functions and series,
$P$-partition decompositions, Kim–Stanton's formula, $q$-Ehrhart polynomials,
$[\Lambda]_q!$-integrality, and Chapoton reciprocity.

## Source correspondence

- `qchromatic.tex`:
  - Section 2 (`eq:chapotonqehr`, `eq:qehrseries`, `eq:qehrrec`, `lem:ehrpolcoeff`,
    `eq:kimstanton`, lines 290–353).
-/

public section

open scoped Polynomial Pointwise

namespace Papers.arxiv_2403_19573

section OpenOrderPolytope

/-- The interior of $\mathcal{O}(P)$ consists of strictly increasing maps $P \to (0, 1)$. -/
theorem mem_interior_orderPolytope_iff {P : Type*} [PartialOrder P] [Finite P] {x : P → ℝ} :
    x ∈ interior (Order.orderPolytope P) ↔
      (∀ i : P, 0 < x i ∧ x i < 1) ∧ ∀ ⦃i j : P⦄, i < j → x i < x j := by
  classical
  have := Fintype.ofFinite P
  constructor
  · intro hx
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    have hupd (i : P) (c : ℝ) (hc : |c| < ε) :
        Function.update x i (x i + c) ∈ Order.orderPolytope P :=
      hball ((Metric.mem_ball.trans (dist_pi_lt_iff hε)).mpr fun k ↦ by
        by_cases hki : k = i <;> simp [hki, Real.dist_eq, hc, hε])
    have hlt : |ε / 2| < ε := by rw [abs_of_pos (half_pos hε)]; exact half_lt_self hε
    refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
    · have h0 := ((hupd i (-(ε / 2)) (by rwa [abs_neg])).1 i).1
      rw [Function.update_self] at h0; linarith
    · have h1 := ((hupd i (ε / 2) hlt).1 i).2; rw [Function.update_self] at h1; linarith
    · have hm := (hupd i (ε / 2) hlt).2 hij.le
      rw [Function.update_self, Function.update_of_ne hij.ne'] at hm; linarith
  · rintro ⟨hb, hlt⟩
    let U : Set (P → ℝ) := (⋂ i : P, {y | 0 < y i ∧ y i < 1}) ∩
      ⋂ p : {p : P × P // p.1 < p.2}, {y | y p.1.1 < y p.1.2}
    have hUo : IsOpen U := (isOpen_iInter_of_finite fun i ↦
      (isOpen_lt continuous_const (continuous_apply i)).inter
        (isOpen_lt (continuous_apply i) continuous_const)).inter
      (isOpen_iInter_of_finite fun p ↦ isOpen_lt (continuous_apply p.1.1) (continuous_apply p.1.2))
    refine interior_maximal ?_ hUo ⟨Set.mem_iInter.mpr hb, Set.mem_iInter.mpr fun p ↦ hlt p.2⟩
    intro y hy
    obtain ⟨hy1, hy2⟩ := hy
    exact Order.mem_orderPolytope.mpr
      ⟨fun i ↦ ⟨(Set.mem_iInter.mp hy1 i).1.le, (Set.mem_iInter.mp hy1 i).2.le⟩,
        fun i j hij ↦ (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl) fun h ↦
          (Set.mem_iInter.mp hy2 ⟨(i, j), h⟩).le⟩

/-- Integer lattice points in the $n$-th dilation of $\mathcal{O}(P)^\circ$. -/
def openOrderPolytopeLatticeSet (P : Type*) [LT P] (n : ℕ) : Set (P → ℤ) :=
  {z | (∀ i : P, 0 < z i ∧ z i < (n : ℤ)) ∧ ∀ ⦃i j : P⦄, i < j → z i < z j}

/-- Definitional unfolding of `openOrderPolytopeLatticeSet`. -/
theorem openOrderPolytopeLatticeSet_def (P : Type*) [LT P] (n : ℕ) :
    openOrderPolytopeLatticeSet P n =
      {z | (∀ i : P, 0 < z i ∧ z i < (n : ℤ)) ∧ ∀ ⦃i j : P⦄, i < j → z i < z j} := by
  unfold openOrderPolytopeLatticeSet; rfl

@[simp, grind =] lemma mem_openOrderPolytopeLatticeSet {P : Type*} [LT P] {n : ℕ} {z : P → ℤ} :
    z ∈ openOrderPolytopeLatticeSet P n ↔
      (∀ i : P, 0 < z i ∧ z i < (n : ℤ)) ∧ ∀ ⦃i j : P⦄, i < j → z i < z j := by
  rw [openOrderPolytopeLatticeSet_def]; rfl

/-- For $n > 0$, `z ∈ openOrderPolytopeLatticeSet P n` iff `(fun i ↦ (z i : ℝ)) ∈ n •
interior (O(P))`. -/
theorem mem_openOrderPolytopeLatticeSet_iff_mem_smul {P : Type*} [PartialOrder P] [Finite P]
    {n : ℕ} (hn : 0 < n) {z : P → ℤ} :
    z ∈ openOrderPolytopeLatticeSet P n ↔
      (fun i : P ↦ (z i : ℝ)) ∈ (n : ℝ) • interior (Order.orderPolytope P) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Set.mem_smul_set, mem_openOrderPolytopeLatticeSet]
  refine ⟨fun hz ↦ ⟨fun i ↦ (z i : ℝ) / (n : ℝ), mem_interior_orderPolytope_iff.mpr ⟨fun i ↦
    ⟨div_pos (by exact_mod_cast (hz.1 i).1) hnR, by rw [div_lt_one hnR]; exact_mod_cast (hz.1 i).2⟩,
    fun i j hij ↦ div_lt_div_of_pos_right (by exact_mod_cast hz.2 hij) hnR⟩,
    funext fun i ↦ by simp [mul_div_cancel₀ _ hnR.ne']⟩, ?_⟩
  rintro ⟨x, hx, hnx⟩; rw [mem_interior_orderPolytope_iff] at hx
  have hval (i) : (z i : ℝ) = (n : ℝ) * x i := by
    simpa using (congrFun hnx i).symm
  exact ⟨fun i ↦ ⟨by exact_mod_cast (hval i).symm ▸ mul_pos hnR (hx.1 i).1,
      by exact_mod_cast (hval i).symm ▸
        (mul_lt_mul_of_pos_left (hx.1 i).2 hnR).trans_eq (mul_one _)⟩,
    fun i j hij ↦ by
      exact_mod_cast (hval i).symm ▸ (hval j).symm ▸ mul_lt_mul_of_pos_left (hx.2 hij) hnR⟩

/-- For finite `P`, `openOrderPolytopeLatticeSet P n` is finite. -/
theorem finite_openOrderPolytopeLatticeSet (P : Type*) [LT P] [Finite P] (n : ℕ) :
    (openOrderPolytopeLatticeSet P n).Finite := by
  have := Fintype.ofFinite P
  refine (Set.Finite.pi fun _ : P ↦ Set.finite_Icc (0 : ℤ) (n : ℤ)).subset fun z hz i _ ↦ ?_
  rw [mem_openOrderPolytopeLatticeSet] at hz; exact ⟨(hz.1 i).1.le, (hz.1 i).2.le⟩

/-- For nonempty `P`, `openOrderPolytopeLatticeSet P 0 = ∅`. -/
theorem openOrderPolytopeLatticeSet_zero_of_nonempty {P : Type*} [LT P] [Nonempty P] :
    openOrderPolytopeLatticeSet P 0 = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
    obtain ⟨_, _⟩ := (mem_openOrderPolytopeLatticeSet.mp hz).1 (Classical.arbitrary P); omega

/-- For nonempty `P`, `openOrderPolytopeLatticeSet P 1 = ∅`. -/
theorem openOrderPolytopeLatticeSet_one_of_nonempty {P : Type*} [LT P] [Nonempty P] :
    openOrderPolytopeLatticeSet P 1 = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
    obtain ⟨_, _⟩ := (mem_openOrderPolytopeLatticeSet.mp hz).1 (Classical.arbitrary P); omega

/-- Weighted $q$-Ehrhart counting function $\mathrm{ehr}_{\mathcal{O}(P)}^\lambda(q, n)$. -/
noncomputable def qOrderEhrCount (P : Type*) [PartialOrder P] [Fintype P] (lam : P → ℕ)
    {R : Type*} [CommSemiring R] (q : R) (n : ℕ) : R :=
  ∑ z ∈ (Set.finite_coe_iff.mp (Order.finite_orderPolytopeLatticeSet P n)).toFinset,
    q ^ (∑ i : P, lam i * (z i).toNat)

/-- Definitional unfolding of `qOrderEhrCount`. -/
theorem qOrderEhrCount_def (P : Type*) [PartialOrder P] [Fintype P] (lam : P → ℕ)
    {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    qOrderEhrCount P lam q n = ∑ z ∈ (Set.finite_coe_iff.mp
      (Order.finite_orderPolytopeLatticeSet P n)).toFinset, q ^ (∑ i : P, lam i * (z i).toNat) := by
  unfold qOrderEhrCount; rfl

/-- Evaluating `qOrderEhrCount` at $q = 1$ recovers `Order.orderPolytopeLatticeCount P n`. -/
@[simp, grind =] theorem qOrderEhrCount_one_left (P : Type*) [PartialOrder P] [Fintype P]
    (lam : P → ℕ) {R : Type*} [CommSemiring R] (n : ℕ) :
    qOrderEhrCount P lam (1 : R) n = (Order.orderPolytopeLatticeCount P n : R) := by
  rw [qOrderEhrCount_def, Order.orderPolytopeLatticeCount_def]
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_coe_finset,
    Set.Finite.coe_toFinset, Nat.card_coe_set_eq]

/-- At $n = 0$, `qOrderEhrCount P lam q 0 = 1`. -/
@[simp, grind =] theorem qOrderEhrCount_zero_right (P : Type*) [PartialOrder P] [Fintype P]
    (lam : P → ℕ) {R : Type*} [CommSemiring R] (q : R) : qOrderEhrCount P lam q 0 = 1 := by
  rw [qOrderEhrCount_def]
  have hset :
      (Set.finite_coe_iff.mp (Order.finite_orderPolytopeLatticeSet P 0)).toFinset = {0} := by
    ext z
    simp only [Set.Finite.mem_toFinset, Finset.mem_singleton, Order.mem_orderPolytopeLatticeSet]
    exact ⟨fun hz ↦ funext fun i ↦ le_antisymm (by simpa using (hz.1 i).2) (hz.1 i).1,
      fun h ↦ h ▸ ⟨fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ _ _ ↦ le_rfl⟩⟩
  rw [hset, Finset.sum_singleton]; simp

/-- Weighted $q$-Ehrhart counting function $\mathrm{ehr}_{\mathcal{O}(P)^\circ}^\lambda(q, n)$. -/
noncomputable def openQOrderEhrCount (P : Type*) [PartialOrder P] [Fintype P] (lam : P → ℕ)
    {R : Type*} [CommSemiring R] (q : R) (n : ℕ) : R :=
  ∑ z ∈ (finite_openOrderPolytopeLatticeSet P n).toFinset, q ^ (∑ i : P, lam i * (z i).toNat)

/-- Definitional unfolding of `openQOrderEhrCount`. -/
theorem openQOrderEhrCount_def (P : Type*) [PartialOrder P] [Fintype P] (lam : P → ℕ)
    {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    openQOrderEhrCount P lam q n = ∑ z ∈ (finite_openOrderPolytopeLatticeSet P n).toFinset,
      q ^ (∑ i : P, lam i * (z i).toNat) := by
  unfold openQOrderEhrCount; rfl

/-- Evaluating `openQOrderEhrCount` at $q = 1$ counts open order-polytope lattice points. -/
@[simp, grind =] theorem openQOrderEhrCount_one_left (P : Type*) [PartialOrder P] [Fintype P]
    (lam : P → ℕ) {R : Type*} [CommSemiring R] (n : ℕ) :
    openQOrderEhrCount P lam (1 : R) n = (Nat.card (openOrderPolytopeLatticeSet P n) : R) := by
  rw [openQOrderEhrCount_def]
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_coe_finset,
    Set.Finite.coe_toFinset, Nat.card_coe_set_eq]

/-- For nonempty $P$, `openQOrderEhrCount P lam q 0 = 0`. -/
@[simp, grind =] theorem openQOrderEhrCount_zero_right_of_nonempty (P : Type*) [PartialOrder P]
    [Fintype P] [Nonempty P] (lam : P → ℕ) {R : Type*} [CommSemiring R] (q : R) :
    openQOrderEhrCount P lam q 0 = 0 := by
  rw [openQOrderEhrCount_def, Set.Finite.toFinset_eq_empty.mpr
    openOrderPolytopeLatticeSet_zero_of_nonempty, Finset.sum_empty]

/-- For nonempty $P$, `openQOrderEhrCount P lam q 1 = 0`. -/
@[simp, grind =] theorem openQOrderEhrCount_one_right_of_nonempty (P : Type*) [PartialOrder P]
    [Fintype P] [Nonempty P] (lam : P → ℕ) {R : Type*} [CommSemiring R] (q : R) :
    openQOrderEhrCount P lam q 1 = 0 := by
  rw [openQOrderEhrCount_def, Set.Finite.toFinset_eq_empty.mpr
    openOrderPolytopeLatticeSet_one_of_nonempty, Finset.sum_empty]

/-- For empty $P$, `openQOrderEhrCount P lam q n = 1`. -/
@[simp, grind =] theorem openQOrderEhrCount_isEmpty (P : Type*) [PartialOrder P] [Fintype P]
    [IsEmpty P] (lam : P → ℕ) {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    openQOrderEhrCount P lam q n = 1 := by
  have hs : (finite_openOrderPolytopeLatticeSet P n).toFinset = {IsEmpty.elim ‹IsEmpty P›} := by
    ext z
    simp only [Set.Finite.mem_toFinset, Finset.mem_singleton, mem_openOrderPolytopeLatticeSet]
    exact ⟨fun _ ↦ funext fun p ↦ IsEmpty.elim ‹IsEmpty P› p,
      fun _ ↦ ⟨fun p ↦ IsEmpty.elim ‹IsEmpty P› p, fun p ↦ IsEmpty.elim ‹IsEmpty P› p⟩⟩
  rw [openQOrderEhrCount_def, hs, Finset.sum_singleton]; simp

end OpenOrderPolytope

section WeightsAndComaj

/-- Comajor index $\mathrm{comaj}(\sigma) = \sum_{j \in \mathrm{Des}(\sigma)} (d - (j + 1))$. -/
def comajIndex {d : ℕ} (σ : Equiv.Perm (Fin d)) : ℕ :=
  ∑ j ∈ σ.descentSet, (d - ((j : ℕ) + 1))

/-- Definitional unfolding of `comajIndex`. -/
theorem comajIndex_def {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    comajIndex σ = ∑ j ∈ σ.descentSet, (d - ((j : ℕ) + 1)) := by unfold comajIndex; rfl

/-- Complementary identity
$\mathrm{comaj}(\sigma) + \mathrm{maj}(\sigma) = d \cdot \mathrm{des}(\sigma)$. -/
theorem comajIndex_add_majorIndex {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    comajIndex σ + σ.majorIndex = d * σ.descentCount := by
  rw [comajIndex_def]; exact Equiv.Perm.sum_sub_succ_descentSet_add_majorIndex σ

/-- Tail weight $W_j(\sigma) = \sum_{i = j}^{d - 1} \lambda(\omega^{-1}(\sigma(i)))$. -/
def permWeightTail {P : Type*} {d : ℕ} (ω : P ≃ Fin d) (lam : P → ℕ)
    (σ : Equiv.Perm (Fin d)) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ j ≤ (i : ℕ)), lam (ω.symm (σ i))

/-- Definitional unfolding of `permWeightTail`. -/
theorem permWeightTail_def {P : Type*} {d : ℕ} (ω : P ≃ Fin d) (lam : P → ℕ)
    (σ : Equiv.Perm (Fin d)) (j : ℕ) : permWeightTail ω lam σ j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ j ≤ (i : ℕ)), lam (ω.symm (σ i)) := by
  unfold permWeightTail; rfl

/-- At $j = 0$, `permWeightTail` equals $\Lambda = \sum_{p \in P} \lambda(p)$. -/
@[simp, grind =] theorem permWeightTail_zero {P : Type*} [Fintype P] {d : ℕ} (ω : P ≃ Fin d)
    (lam : P → ℕ) (σ : Equiv.Perm (Fin d)) : permWeightTail ω lam σ 0 = ∑ p : P, lam p := by
  rw [permWeightTail_def, show (Finset.univ.filter fun i : Fin d ↦ 0 ≤ (i : ℕ)) = Finset.univ by
    ext i; simp]
  exact Fintype.sum_equiv (σ.trans ω.symm) _ _ fun _ ↦ rfl

/-- For $d \le j$, `permWeightTail ω lam σ j = 0`. -/
theorem permWeightTail_eq_zero_of_le {P : Type*} {d : ℕ} (ω : P ≃ Fin d) (lam : P → ℕ)
    (σ : Equiv.Perm (Fin d)) {j : ℕ} (hj : d ≤ j) : permWeightTail ω lam σ j = 0 := by
  rw [permWeightTail_def, Finset.filter_eq_empty_iff.mpr fun i _ ↦ by omega, Finset.sum_empty]

/-- At $j = d$, `permWeightTail ω lam σ d = 0`. -/
@[simp, grind =] theorem permWeightTail_self {P : Type*} {d : ℕ} (ω : P ≃ Fin d) (lam : P → ℕ)
    (σ : Equiv.Perm (Fin d)) : permWeightTail ω lam σ d = 0 :=
  permWeightTail_eq_zero_of_le ω lam σ le_rfl

/-- For $\lambda > 0$, `permWeightTail ω lam σ` is strictly decreasing on $\{0, \dots, d\}$. -/
theorem permWeightTail_strictAnti {P : Type*} {d : ℕ} (ω : P ≃ Fin d) {lam : P → ℕ}
    (hlam : ∀ p : P, 0 < lam p) (σ : Equiv.Perm (Fin d)) :
    StrictAntiOn (permWeightTail ω lam σ) (Set.Iic d) := by
  intro a _ b hb hab; rw [permWeightTail_def, permWeightTail_def]
  exact Finset.sum_lt_sum_of_subset
    (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
    (i := (⟨a, lt_of_lt_of_le hab hb⟩ : Fin d)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
    (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
    (hlam _) (fun _ _ _ ↦ Nat.zero_le _)

/-- For $\lambda = \mathbf{1}$, `permWeightTail ω (fun _ ↦ 1) σ j = d - j`. -/
@[simp, grind =] theorem permWeightTail_one_eq {P : Type*} {d : ℕ} (ω : P ≃ Fin d)
    (σ : Equiv.Perm (Fin d)) (j : ℕ) : permWeightTail ω (fun _ ↦ 1) σ j = d - j := by
  rw [permWeightTail_def, Finset.sum_const, smul_eq_mul, mul_one]
  have himg : (Finset.univ.filter fun i : Fin d ↦ j ≤ (i : ℕ)).image Fin.val = Finset.Ico j d := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    exact ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ ⟨hi, i.isLt⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨m, h2⟩, h1, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]

/-- When $\sigma \in \mathcal{L}(P, \omega)$, each `permWeightTail ω lam σ j` is
$\sum_{p \in U} \lambda(p)$ for an upper ideal $U \in \mathrm{UpperSet}\, P$. -/
theorem permWeightTail_eq_sum_upperSet {P : Type*} [PartialOrder P] [Finite P] {d : ℕ}
    {ω : P ≃ Fin d} {σ : Equiv.Perm (Fin d)} (hσ : σ ∈ Order.jordanHolderSet P ω)
    (lam : P → ℕ) (j : ℕ) :
    ∃ (U : UpperSet P) (s : Finset P), (s : Set P) = (U : Set P) ∧
      permWeightTail ω lam σ j = ∑ p ∈ s, lam p := by
  classical
  have := Fintype.ofFinite P
  let U : UpperSet P :=
    ⟨{p : P | j ≤ (σ.symm (ω p) : ℕ)}, fun p q hpq hp ↦ (eq_or_lt_of_le hpq).elim
      (fun h ↦ h ▸ hp) fun hlt ↦ Set.mem_ofPred_eq.mpr
        (le_trans (Set.mem_ofPred_eq.mp hp) (Order.mem_jordanHolderSet.mp hσ hlt).le)⟩
  let s : Finset P := Finset.univ.filter fun p ↦ p ∈ (U : Set P)
  refine ⟨U, s, by ext p; simp [s], ?_⟩; rw [permWeightTail_def]
  refine Finset.sum_bij (fun i _ ↦ ω.symm (σ i)) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ σ.injective (ω.symm.injective h))
    (fun p hp ↦ ⟨σ.symm (ω p), ?_, by simp⟩) (fun _ _ ↦ rfl)
  · simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    change j ≤ (σ.symm (ω (ω.symm (σ i))) : ℕ); simpa using (Finset.mem_filter.mp hi).2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (Finset.mem_filter.mp hp).2

/-- The weighted comajor index $\sum_{j \in \mathrm{Des}(\sigma)} W_{j + 1}(\sigma)$. -/
def weightedComaj {P : Type*} {d : ℕ} (ω : P ≃ Fin d) (lam : P → ℕ)
    (σ : Equiv.Perm (Fin d)) : ℕ :=
  ∑ j ∈ σ.descentSet, permWeightTail ω lam σ ((j : ℕ) + 1)

/-- Definitional unfolding of `weightedComaj`. -/
theorem weightedComaj_def {P : Type*} {d : ℕ} (ω : P ≃ Fin d) (lam : P → ℕ)
    (σ : Equiv.Perm (Fin d)) :
    weightedComaj ω lam σ = ∑ j ∈ σ.descentSet, permWeightTail ω lam σ ((j : ℕ) + 1) := by
  unfold weightedComaj; rfl

/-- For $\lambda = \mathbf{1}$, `weightedComaj` recovers `comajIndex`. -/
@[simp, grind =] theorem weightedComaj_one_eq {P : Type*} {d : ℕ} (ω : P ≃ Fin d)
    (σ : Equiv.Perm (Fin d)) : weightedComaj ω (fun _ ↦ 1) σ = comajIndex σ := by
  rw [weightedComaj_def, comajIndex_def]
  exact Finset.sum_congr rfl fun j _ ↦ permWeightTail_one_eq ω σ ((j : ℕ) + 1)

/-- The weighted coascent index $\sum_{j \in \mathrm{Asc}(\sigma)} W_{j + 1}(\sigma)$. -/
def weightedCoasc {P : Type*} {d : ℕ} (ω : P ≃ Fin d) (lam : P → ℕ)
    (σ : Equiv.Perm (Fin d)) : ℕ :=
  ∑ j ∈ σ.ascentSet, permWeightTail ω lam σ ((j : ℕ) + 1)

/-- Definitional unfolding of `weightedCoasc`. -/
theorem weightedCoasc_def {P : Type*} {d : ℕ} (ω : P ≃ Fin d) (lam : P → ℕ)
    (σ : Equiv.Perm (Fin d)) :
    weightedCoasc ω lam σ = ∑ j ∈ σ.ascentSet, permWeightTail ω lam σ ((j : ℕ) + 1) := by
  unfold weightedCoasc; rfl

/-- Partition identity $\mathrm{wcomaj}(\sigma) + \mathrm{wcoasc}(\sigma) =
\sum_{i = 0}^{d - 1} i \cdot \lambda(\omega^{-1}(\sigma(i)))$. -/
theorem weightedComaj_add_weightedCoasc {P : Type*} {d : ℕ} (ω : P ≃ Fin d) (lam : P → ℕ)
    (σ : Equiv.Perm (Fin d)) :
    weightedComaj ω lam σ + weightedCoasc ω lam σ =
      ∑ i : Fin d, (i : ℕ) * lam (ω.symm (σ i)) := by
  rw [weightedComaj_def, weightedCoasc_def]; rcases d with _ | m
  · simp
  · rw [← Finset.sum_union (Equiv.Perm.disjoint_descentSet_ascentSet σ),
      Equiv.Perm.descentSet_union_ascentSet_succ]
    have herase : (Finset.univ : Finset (Fin (m + 1))).erase (Fin.last m) =
        Finset.univ.map Fin.castSuccEmb := by
      ext i; exact Fin.lastCases (by simp) (fun j ↦ by simp [Fin.castSucc_ne_last]) i
    rw [herase, Finset.sum_map]
    simp only [Fin.coe_castSuccEmb, Fin.val_castSucc, permWeightTail_def, Finset.sum_filter]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; congr 1
    have himg : (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) + 1 ≤ (i : ℕ)).image Fin.val =
        Finset.range (i : ℕ) := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨fun ⟨j, hj, heq⟩ ↦ heq ▸ Nat.lt_of_succ_le hj,
        fun hk ↦ ⟨⟨k, lt_of_lt_of_le hk (Nat.le_pred_of_lt i.isLt)⟩, hk, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

private def PermCompat {d : ℕ} (T : Finset (Fin d)) (h : Fin d → ℕ) : Prop :=
  Monotone h ∧ ∀ k ∈ T, ∀ (hk : (k : ℕ) + 1 < d), h k < h ⟨(k : ℕ) + 1, hk⟩

private def pstep {d : ℕ} (T : Finset (Fin d)) (i : ℕ) : ℕ :=
  (T.filter fun k : Fin d ↦ (k : ℕ) < i).card

private lemma pstep_succ {d : ℕ} (T : Finset (Fin d)) (k : Fin d) :
    pstep T ((k : ℕ) + 1) = pstep T (k : ℕ) + if k ∈ T then 1 else 0 := by
  simp only [pstep, Finset.card_filter]
  have h1 (j : Fin d) : (if (j : ℕ) < (k : ℕ) + 1 then 1 else 0) =
      (if (j : ℕ) < (k : ℕ) then 1 else 0) + (if j = k then 1 else 0) := by
    simp only [Fin.ext_iff]; split_ifs <;> omega
  simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq']

private lemma pstep_mono {d : ℕ} (T : Finset (Fin d)) : Monotone (pstep T) :=
  fun _ _ hab ↦ Finset.card_le_card fun _ hx ↦ Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hx).1, lt_of_lt_of_le (Finset.mem_filter.mp hx).2 hab⟩

private lemma pstep_le_of_permCompat {d : ℕ} (T : Finset (Fin d)) {h : Fin d → ℕ}
    (hc : PermCompat T h) (i : Fin d) : pstep T (i : ℕ) ≤ h i := by
  rcases i with ⟨r, hr⟩; induction r with
  | zero => simp [pstep]
  | succ r ih =>
    let j : Fin d := ⟨r, Nat.lt_of_succ_lt hr⟩
    have h1 := ih j.isLt; rw [pstep_succ T j]
    by_cases hk : j ∈ T
    · simp only [hk, ↓reduceIte]; exact Nat.succ_le_of_lt (h1.trans_lt (hc.2 j hk hr))
    · simp only [hk, ↓reduceIte, add_zero]
      exact h1.trans (hc.1 (show j ≤ ⟨r + 1, hr⟩ from Nat.le_succ r))

private def psum {m : ℕ} (g : Fin (m + 2) → ℕ) (i : ℕ) : ℕ :=
  ∑ k : Fin (m + 2), if (k : ℕ) ≤ i then g k else 0

private lemma psum_zero {m : ℕ} (g : Fin (m + 2) → ℕ) : psum g 0 = g 0 := by
  rw [psum, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; rw [ite_eq_right_iff]
    intro h; exact absurd (Fin.ext (Nat.eq_zero_of_le_zero h)) hk
  · simp

private lemma psum_succ {m : ℕ} (g : Fin (m + 2) → ℕ) (r : Fin (m + 1)) :
    psum g ((r : ℕ) + 1) = psum g (r : ℕ) + g r.succ := by
  have h1 (k : Fin (m + 2)) : (if (k : ℕ) ≤ (r : ℕ) + 1 then g k else 0) =
      (if (k : ℕ) ≤ (r : ℕ) then g k else 0) + (if k = r.succ then g k else 0) := by
    simp only [Fin.ext_iff, Fin.val_succ]; split_ifs <;> omega
  simp only [psum, h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma psum_mono {m : ℕ} (g : Fin (m + 2) → ℕ) : Monotone (psum g) :=
  fun _ _ hab ↦ Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega

private lemma psum_last {m : ℕ} (g : Fin (m + 2) → ℕ) :
    psum g m + g (Fin.last (m + 1)) = ∑ k : Fin (m + 2), g k := by
  rw [psum, Fin.sum_univ_castSucc (n := m + 1), Fin.sum_univ_castSucc (n := m + 1)]
  simp [Fin.is_le]

private def compatEquivAntidiag (m M : ℕ) (T : Finset (Fin (m + 1)))
    (hT : ∀ k ∈ T, (k : ℕ) + 1 < m + 1) (hK : T.card ≤ M) :
    {h : Fin (m + 1) → Fin (M + 1) // PermCompat T (fun i ↦ (h i : ℕ))} ≃
      Finset.Nat.antidiagonalTuple (m + 2) (M - T.card) :=
  have hlast_p : pstep T m = T.card := by
    rw [pstep, Finset.filter_eq_self.mpr fun k hk ↦ Nat.lt_of_succ_lt_succ (hT k hk)]
  let toF (h : {h : Fin (m + 1) → Fin (M + 1) // PermCompat T (fun i ↦ (h i : ℕ))})
      (k : Fin (m + 2)) : ℕ :=
    if hk0 : (k : ℕ) = 0 then (h.1 0 : ℕ)
    else if hkm : (k : ℕ) ≤ m then
      (h.1 ⟨(k : ℕ), Nat.lt_succ_of_le hkm⟩ : ℕ) -
        (h.1 ⟨(k : ℕ) - 1, by omega⟩ : ℕ) -
        (if (⟨(k : ℕ) - 1, by omega⟩ : Fin (m + 1)) ∈ T then 1 else 0)
    else M - (h.1 (Fin.last m) : ℕ)
  have hpref :
      ∀ h (r : ℕ) (hr : r < m + 1), psum (toF h) r = (h.1 ⟨r, hr⟩ : ℕ) - pstep T r := by
    intro h r; induction r with
    | zero => intro _; rw [psum_zero]; simp [toF, pstep]
    | succ r ih =>
      intro hr
      let j : Fin (m + 1) := ⟨r, Nat.lt_of_succ_lt hr⟩
      have h1 := ih j.isLt
      have hp := pstep_le_of_permCompat T h.2 j
      have hps := pstep_succ T j
      have hjval : (j : ℕ) = r := rfl
      have hjsucc : (j.succ : ℕ) = r + 1 := rfl
      have hs : (h.1 j : ℕ) + (if j ∈ T then 1 else 0) ≤ (h.1 ⟨r + 1, hr⟩ : ℕ) := by
        split_ifs with ht
        · exact h.2.2 j ht hr
        · exact (h.2.1 (show j ≤ ⟨r + 1, hr⟩ from Nat.le_succ r)).trans_eq (add_zero _).symm
      rw [psum_succ (toF h) j]
      have htf : toF h j.succ = (h.1 ⟨r + 1, hr⟩ : ℕ) - (h.1 j : ℕ) -
          (if j ∈ T then 1 else 0) := by
        dsimp only [toF]
        have hk0 : (j.succ : ℕ) ≠ 0 := by omega
        have hkm : (j.succ : ℕ) ≤ m := by omega
        rw [dite_eq_right hk0, dite_eq_left hkm]
        have ha : (⟨(j.succ : ℕ), Nat.lt_succ_of_le hkm⟩ : Fin (m + 1)) = ⟨r + 1, hr⟩ :=
          Fin.ext hjsucc
        have hb : (⟨(j.succ : ℕ) - 1, by omega⟩ : Fin (m + 1)) = j :=
          Fin.ext (by simp [hjval])
        rw [ha, hb]
      rw [htf, h1]
      rw [hjval] at hp hps
      have hj_eq : (⟨r, Nat.lt_of_succ_lt hr⟩ : Fin (m + 1)) = j := rfl
      rw [hj_eq]
      omega
  { toFun := fun h ↦ ⟨toF h, Finset.Nat.mem_antidiagonalTuple.mpr (by
      have hp := pstep_le_of_permCompat T h.2 (Fin.last m)
      have hl := Nat.le_of_lt_succ (h.1 (Fin.last m)).isLt
      have h1 := hpref h m (Nat.lt_succ_self m)
      have hlt : toF h (Fin.last (m + 1)) = M - (h.1 (Fin.last m) : ℕ) := by
        simp [toF]
      rw [← psum_last (toF h), h1,
        show (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m from rfl, hlast_p, hlt]
      rw [Fin.val_last, hlast_p] at hp
      omega)⟩
    invFun := fun g ↦ ⟨fun i ↦ ⟨psum g.1 (i : ℕ) + pstep T (i : ℕ), by
      have hm := ((psum_mono g.1 (Nat.le_of_lt_succ i.isLt)).trans (Nat.le_add_right _ _)).trans_eq
        ((psum_last g.1).trans (Finset.Nat.mem_antidiagonalTuple.mp g.2))
      have hp := (pstep_mono T (Nat.le_of_lt_succ i.isLt)).trans_eq hlast_p
      omega⟩,
      ⟨fun _ _ hij ↦
        add_le_add (psum_mono g.1 (Fin.le_def.mp hij)) (pstep_mono T (Fin.le_def.mp hij)),
       fun i hiT hi ↦ by
        have hp := pstep_succ T i
        have hm := psum_mono g.1 (Nat.le_add_right (i : ℕ) 1)
        simp only [hiT, ite_true] at hp
        change psum g.1 (i : ℕ) + pstep T (i : ℕ) <
          psum g.1 ((⟨(i : ℕ) + 1, hi⟩ : Fin (m + 1)) : ℕ) +
            pstep T ((⟨(i : ℕ) + 1, hi⟩ : Fin (m + 1)) : ℕ)
        have hi1 : ((⟨(i : ℕ) + 1, hi⟩ : Fin (m + 1)) : ℕ) = (i : ℕ) + 1 := rfl
        rw [hi1, hp]
        omega⟩⟩
    left_inv := fun h ↦ Subtype.ext (funext fun i ↦ Fin.ext (by
      have hp := pstep_le_of_permCompat T h.2 i
      change psum (toF h) (i : ℕ) + pstep T (i : ℕ) = (h.1 i : ℕ)
      rw [hpref h (i : ℕ) i.isLt, Fin.eta]
      omega))
    right_inv := fun g ↦ Subtype.ext (funext fun j ↦ by
      by_cases hj0 : (j : ℕ) = 0
      · have hj : j = 0 := Fin.ext hj0; subst hj; simp [toF, psum_zero, pstep]
      · by_cases hjm : (j : ℕ) ≤ m
        · obtain ⟨r, hjr⟩ : ∃ r : ℕ, (j : ℕ) = r + 1 := ⟨(j : ℕ) - 1, by omega⟩
          have hr : r < m + 1 := by omega
          have hps := psum_succ g.1 ⟨r, hr⟩
          have hst := pstep_succ T ⟨r, hr⟩
          have hjs : j = (⟨r, hr⟩ : Fin (m + 1)).succ := Fin.ext hjr
          dsimp only [toF]
          rw [dite_eq_right hj0, dite_eq_left hjm]
          have hf1 : (⟨(j : ℕ), Nat.lt_succ_of_le hjm⟩ : Fin (m + 1)) = ⟨r + 1, by omega⟩ :=
            Fin.ext hjr
          have hf2 : (⟨(j : ℕ) - 1, by omega⟩ : Fin (m + 1)) = ⟨r, hr⟩ := by
            ext; dsimp; omega
          change ((psum g.1 ((⟨(j : ℕ), Nat.lt_succ_of_le hjm⟩ : Fin (m + 1)) : ℕ) +
              pstep T ((⟨(j : ℕ), Nat.lt_succ_of_le hjm⟩ : Fin (m + 1)) : ℕ)) -
              (psum g.1 ((⟨(j : ℕ) - 1, by omega⟩ : Fin (m + 1)) : ℕ) +
                pstep T ((⟨(j : ℕ) - 1, by omega⟩ : Fin (m + 1)) : ℕ))) -
              (if (⟨(j : ℕ) - 1, by omega⟩ : Fin (m + 1)) ∈ T then 1 else 0) = g.1 j
          rw [hf1, hf2]
          have hrval : ((⟨r, hr⟩ : Fin (m + 1)) : ℕ) = r := rfl
          have hr1val : ((⟨r + 1, by omega⟩ : Fin (m + 1)) : ℕ) = r + 1 := rfl
          rw [hrval] at hps hst
          rw [hr1val, hrval, hps, hst, hjs]
          omega
        · have hjlt : (j : ℕ) < m + 2 := j.isLt
          have hj : j = Fin.last (m + 1) := by ext; rw [Fin.val_last]; omega
          have htot := (psum_last g.1).trans (Finset.Nat.mem_antidiagonalTuple.mp g.2)
          subst hj
          have hnk : (Fin.last (m + 1) : ℕ) ≠ 0 := by simp
          have hnm : ¬ (Fin.last (m + 1) : ℕ) ≤ m := by simp
          dsimp only [toF]
          rw [dite_eq_right hnk, dite_eq_right hnm]
          change M - (psum g.1 (Fin.last m : ℕ) + pstep T (Fin.last m : ℕ)) =
            g.1 (Fin.last (m + 1))
          rw [Fin.val_last, hlast_p]
          omega) }

private lemma sum_compat_pow {P : Type*} {d : ℕ} (ω : P ≃ Fin d) (lam : P → ℕ)
    (σ : Equiv.Perm (Fin d)) (T : Finset (Fin d)) (hT : ∀ k ∈ T, (k : ℕ) + 1 < d)
    {R : Type*} [CommSemiring R] (q : R) (M : ℕ)
    [Fintype {h : Fin d → Fin (M + 1) // PermCompat T (fun i ↦ (h i : ℕ))}] :
    (∑ h : {h : Fin d → Fin (M + 1) // PermCompat T (fun i ↦ (h i : ℕ))},
      q ^ (∑ i : Fin d, (h.1 i : ℕ) * lam (ω.symm (σ i)))) =
      q ^ (∑ k ∈ T, permWeightTail ω lam σ ((k : ℕ) + 1)) *
        if T.card ≤ M then ∑ g ∈ Finset.Nat.antidiagonalTuple (d + 1) (M - T.card),
          q ^ (∑ j : Fin d, g j.castSucc * permWeightTail ω lam σ j) else 0 := by
  classical
  rcases d with _ | m
  · have hT0 : T = ∅ := Finset.eq_empty_of_isEmpty T; subst hT0
    have : Unique {h : Fin 0 → Fin (M + 1) // PermCompat ∅ (fun i ↦ (h i : ℕ))} :=
      ⟨⟨Fin.elim0, Subsingleton.monotone _, fun i ↦ Fin.elim0 i⟩,
        fun _ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩
    simp [Finset.Nat.antidiagonalTuple_one]
  · by_cases hK : T.card ≤ M
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hK h]
      let e := compatEquivAntidiag m M T hT hK
      have hp_sum : ∑ i : Fin (m + 1), pstep T (i : ℕ) * lam (ω.symm (σ i)) =
          ∑ k ∈ T, permWeightTail ω lam σ ((k : ℕ) + 1) := by
        simp only [pstep, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_mul, one_mul,
          ite_mul, zero_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [permWeightTail_def, Finset.sum_filter]
        exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> first | rfl | omega
      rw [Fintype.sum_equiv e _ (fun g ↦ q ^ (∑ k ∈ T, permWeightTail ω lam σ ((k : ℕ) + 1)) *
          q ^ (∑ j : Fin (m + 1), g.1 j.castSucc * permWeightTail ω lam σ j))]
      · rw [← Finset.mul_sum]
        convert congrArg (HMul.hMul (q ^ ∑ k ∈ T, permWeightTail ω lam σ ((k : ℕ) + 1)))
          (Finset.sum_coe_sort (Finset.Nat.antidiagonalTuple (m + 2) (M - T.card))
            (fun g ↦ q ^ ∑ j : Fin (m + 1), g j.castSucc * permWeightTail ω lam σ (j : ℕ)))
      · intro h
        have hval (i : Fin (m + 1)) : (h.1 i : ℕ) = psum (e h).1 (i : ℕ) + pstep T (i : ℕ) :=
          congrArg Fin.val (congrFun (congrArg Subtype.val (e.symm_apply_apply h).symm) i)
        rw [← pow_add]; congr 1
        simp_rw [hval, add_mul, Finset.sum_add_distrib, hp_sum]; rw [add_comm]; congr 1
        simp only [psum, Finset.sum_mul, Finset.sum_filter, permWeightTail_def, Finset.mul_sum]
        rw [Finset.sum_comm, Fin.sum_univ_castSucc]
        have hlast0 : (∑ x : Fin (m + 1), (if ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) ≤ (x : ℕ)
            then (e h).1 (Fin.last (m + 1)) else 0) * lam (ω.symm (σ x))) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by simp [show ¬ m + 1 ≤ (x : ℕ) by omega]
        rw [hlast0, add_zero]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Fin.val_castSucc]; split_ifs <;> ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hK, mul_zero]
      have : IsEmpty {h : Fin (m + 1) → Fin (M + 1) // PermCompat T (fun i ↦ (h i : ℕ))} :=
        ⟨fun h ↦ by
          have hp := pstep_le_of_permCompat T h.2 (Fin.last m)
          have hl := Nat.le_of_lt_succ (h.1 (Fin.last m)).isLt
          have hlp : pstep T (Fin.last m : ℕ) = T.card := by
            rw [pstep, show (Fin.last m : Fin (m + 1)).val = m from rfl,
              Finset.filter_eq_self.mpr fun k hk ↦ Nat.lt_of_succ_lt_succ (hT k hk)]
          omega⟩
      exact @Fintype.sum_empty _ _ _ _ this _

private lemma mono_of_eq_of_strict_lt {d : ℕ} {α : Type*} [LinearOrder α] (f : Fin d → α)
    {h : Fin d → ℕ} (hmono : Monotone h) (hlt : ∀ (i : Fin d) (hi : (i : ℕ) + 1 < d),
      f ⟨(i : ℕ) + 1, hi⟩ < f i → h i < h ⟨(i : ℕ) + 1, hi⟩)
    {a b : Fin d} (hab : a ≤ b) (heq : h a = h b) : f a ≤ f b := by
  have haux : ∀ k (j : Fin d), (j : ℕ) = (a : ℕ) + k → j ≤ b → f a ≤ f j := by
    intro k; induction k with
    | zero => intro j hj _; exact (Fin.ext (by omega) : j = a) ▸ le_rfl
    | succ k ih =>
      intro j hj hjb; let prev : Fin d := ⟨(a : ℕ) + k, by omega⟩
      have h1 := ih prev rfl (Fin.le_def.mpr (by simp [prev]; omega))
      have hval : h prev = h j := le_antisymm (hmono (Fin.le_def.mpr (by simp [prev]; omega)))
        ((hmono hjb).trans (heq.symm.le.trans (hmono (Fin.le_def.mpr (by simp [prev])))))
      have h2 : f prev ≤ f j := by
        by_contra hgt; have hp : (prev : ℕ) + 1 < d := by simp [prev]; omega
        have hj' : j = ⟨(prev : ℕ) + 1, hp⟩ := Fin.ext (by simp [prev]; omega)
        exact (hj' ▸ hlt prev hp (hj' ▸ lt_of_not_ge hgt)).ne hval
      exact h1.trans h2
  exact haux ((b : ℕ) - (a : ℕ)) b (by omega) le_rfl

private lemma sort_mem_jordanHolder {P α : Type*} [PartialOrder P] [LinearOrder α] {d : ℕ}
    {ω : P ≃ Fin d} (g : Fin d → α)
    (hg : ∀ ⦃i j : P⦄, i < j → g (ω i) < g (ω j) ∨ (g (ω i) = g (ω j) ∧ ω i < ω j)) :
    Tuple.sort g ∈ Order.jordanHolderSet P ω := by
  rw [Order.mem_jordanHolderSet]; intro i j hij; let σ := Tuple.sort g
  rcases hg hij with hlt | ⟨heq, hω⟩
  · by_contra hge
    have hm := Tuple.monotone_sort g (le_of_not_gt hge)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hm; exact not_lt_of_ge hm hlt
  · exact lt_of_le_of_ne (((Tuple.isStable_iff g σ).mp (Tuple.isStable_sort g) heq).mp hω.le)
      fun h ↦ hω.ne (σ.symm.injective h)

private lemma sigma_compat_mk {P : Type*} [PartialOrder P] {d M : ℕ} {ω : P ≃ Fin d}
    {T : Equiv.Perm (Fin d) → Finset (Fin d)} (τ σ : Equiv.Perm (Fin d))
    (hτ : τ ∈ Order.jordanHolderSet P ω) (hσ : σ ∈ Order.jordanHolderSet P ω)
    (f' : {h : Fin d → Fin (M + 1) // PermCompat (T τ) (fun i ↦ (h i : ℕ))})
    (h : {h : Fin d → Fin (M + 1) // PermCompat (T σ) (fun i ↦ (h i : ℕ))})
    (heqτ : τ = σ) (heqf : ∀ i, (f'.1 i : ℕ) = (h.1 i : ℕ)) :
    (⟨⟨τ, hτ⟩, f'⟩ : Σ s : Order.jordanHolderSet P ω,
        {h : Fin d → Fin (M + 1) // PermCompat (T s.1) (fun i ↦ (h i : ℕ))}) = ⟨⟨σ, hσ⟩, h⟩ := by
  subst heqτ; rcases f' with ⟨f1, hf1⟩; rcases h with ⟨h1, hh1⟩
  have : f1 = h1 := funext fun i ↦ Fin.ext (heqf i); subst this; rfl

/-- Closed order-polytope $q$-Ehrhart decomposition over $\mathcal{L}(P, \omega)$. -/
theorem qOrderEhrCount_eq_sum_jordanHolder {P : Type*} [PartialOrder P] [Fintype P]
    {d : ℕ} {ω : P ≃ Fin d} (hω : Order.IsNaturalLabeling ω) (lam : P → ℕ)
    {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    qOrderEhrCount P lam q n =
      ∑ σ ∈ Order.jordanHolderSet P ω, q ^ weightedComaj ω lam σ *
        if σ.descentCount ≤ n then ∑ g ∈ Finset.Nat.antidiagonalTuple (d + 1) (n - σ.descentCount),
          q ^ (∑ j : Fin d, g j.castSucc * permWeightTail ω lam σ j)
        else 0 := by
  classical
  let compat (σ : Equiv.Perm (Fin d)) :=
    {h : Fin d → Fin (n + 1) // PermCompat σ.descentSet (fun i ↦ (h i : ℕ))}
  let e0 : (Set.finite_coe_iff.mp (Order.finite_orderPolytopeLatticeSet P n)).toFinset ≃
      Order.orderPolytopeLatticeSet P n := Equiv.subtypeEquivRight fun _ ↦ Set.Finite.mem_toFinset _
  let e1 : Order.orderPolytopeLatticeSet P n ≃ Σ σ : Order.jordanHolderSet P ω, compat σ.1 :=
    (Order.orderPolytopeLatticeEquivOrderHom P n).trans
      { toFun := fun f ↦
          ⟨⟨Tuple.sort (f ∘ ω.symm), sort_mem_jordanHolder (f ∘ ω.symm) fun i j hij ↦
              (eq_or_lt_of_le (show (f ∘ ω.symm) (ω i) ≤ (f ∘ ω.symm) (ω j) by
                simpa using f.monotone hij.le)).elim (fun heq ↦ Or.inr ⟨heq, hω hij⟩) Or.inl⟩,
            ⟨(f ∘ ω.symm) ∘ Tuple.sort (f ∘ ω.symm),
              ⟨fun _ _ hij ↦ Fin.le_def.mp (Tuple.monotone_sort (f ∘ ω.symm) hij),
                fun k hk hi ↦ lt_of_le_of_ne (Fin.le_def.mp (Tuple.monotone_sort _ (by
                    change k ≤ ⟨(k : ℕ) + 1, hi⟩; exact Fin.le_def.mpr (Nat.le_succ k)))) fun heq ↦
                  not_lt_of_ge (Tuple.isStable_sort _
                    (Fin.le_def.mpr (Nat.le_succ k)) (Fin.ext heq))
                    ((Equiv.Perm.isDescentAt_iff _ k).mp
                      ((Equiv.Perm.mem_descentSet_iff _ _).mp hk)).2⟩⟩⟩
        invFun := fun p ↦ ⟨fun x ↦ p.2.1 (p.1.1.symm (ω x)), fun x y hxy ↦
          (eq_or_lt_of_le hxy).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
            Fin.le_def.mpr (p.2.2.1 (Order.mem_jordanHolderSet.mp p.1.2 hlt).le)⟩
        left_inv := fun f ↦ DFunLike.ext _ _ fun x ↦ by simp
        right_inv := fun ⟨⟨σ, hσ⟩, ⟨h, hcomp⟩⟩ ↦ by
          have hsort : Tuple.sort (h ∘ σ.symm) = σ := by
            symm; refine Tuple.eq_sort_iff.mpr
              ⟨fun i j hij ↦ by simpa using Fin.le_def.mpr (hcomp.1 hij),
              fun a b hab heq ↦ mono_of_eq_of_strict_lt σ hcomp.1 (fun i hi hd ↦ hcomp.2 i
                ((Equiv.Perm.mem_descentSet_iff σ i).mpr ⟨hi, hd⟩) hi) hab
                (by simpa [Function.comp_apply, Equiv.symm_apply_apply] using congrArg Fin.val heq)⟩
          have hcf : (fun x ↦ h (σ.symm (ω x))) ∘ ω.symm = h ∘ σ.symm := funext fun _ ↦ by simp
          refine sigma_compat_mk _ σ _ hσ _ ⟨h, hcomp⟩ (by
            change Tuple.sort ((fun x ↦ h (σ.symm (ω x))) ∘ ω.symm) = σ; rw [hcf, hsort])
            fun i ↦ by
              change (((fun x ↦ h (σ.symm (ω x))) ∘ ω.symm)
                (Tuple.sort ((fun x ↦ h (σ.symm (ω x))) ∘ ω.symm) i) : ℕ) = _
              rw [hcf, hsort]; simp }
  rw [qOrderEhrCount_def, ← Finset.sum_coe_sort, Fintype.sum_equiv (e0.trans e1) _
      (fun p ↦ q ^ (∑ i : Fin d, (p.2.1 i : ℕ) * lam (ω.symm (p.1.1 i))))]
  · rw [Fintype.sum_sigma, Finset.univ_eq_attach, ← Finset.sum_attach (Order.jordanHolderSet P ω)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hT : ∀ k ∈ σ.1.descentSet, (k : ℕ) + 1 < d := fun k hk ↦
      ((Equiv.Perm.isDescentAt_iff _ _).mp ((Equiv.Perm.mem_descentSet_iff _ _).mp hk)).1
    have hsp := sum_compat_pow ω lam σ.1 σ.1.descentSet hT q n
    rw [← weightedComaj_def, ← Equiv.Perm.descentCount_def] at hsp; convert hsp
  · intro z; congr 1
    set z' : Order.orderPolytopeLatticeSet P n := ⟨z.1, (Set.Finite.mem_toFinset _).mp z.2⟩
    set σ :=
      Tuple.sort ((Order.orderPolytopeLatticeEquivOrderHom P n z' : P →o Fin (n + 1)) ∘ ω.symm)
    exact (Fintype.sum_equiv (σ.trans ω.symm)
      (fun i : Fin d ↦ (z.1 (ω.symm (σ i))).toNat * lam (ω.symm (σ i)))
      (fun i : P ↦ lam i * (z.1 i).toNat) fun i ↦ by simp [mul_comm]).symm

/-- Open order-polytope $q$-Ehrhart decomposition over $\mathcal{L}(P, \omega)$ for nonempty $P$. -/
theorem openQOrderEhrCount_eq_sum_jordanHolder {P : Type*} [PartialOrder P] [Fintype P] [Nonempty P]
    {d : ℕ} {ω : P ≃ Fin d} (hω : Order.IsNaturalLabeling ω) (lam : P → ℕ)
    {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    openQOrderEhrCount P lam q n =
      ∑ σ ∈ Order.jordanHolderSet P ω, q ^ (∑ p : P, lam p + weightedCoasc ω lam σ) *
        if 2 + σ.ascentCount ≤ n then
          ∑ g ∈ Finset.Nat.antidiagonalTuple (d + 1) (n - (2 + σ.ascentCount)),
            q ^ (∑ j : Fin d, g j.castSucc * permWeightTail ω lam σ j)
        else 0 := by
  classical
  by_cases hn2 : n < 2
  · have hz : openQOrderEhrCount P lam q n = 0 := by rcases n with _ | _ | _ <;> [simp; simp; omega]
    rw [hz]; symm; exact Finset.sum_eq_zero fun σ _ ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let compat (σ : Equiv.Perm (Fin d)) :=
    {h : Fin d → Fin (m + 1) // PermCompat σ.ascentSet (fun i ↦ (h i : ℕ))}
  let gKey (z : P → ℤ) (a : Fin d) : ℕ ×ₗ OrderDual (Fin d) :=
    toLex ((z (ω.symm a)).toNat - 1, OrderDual.toDual a)
  let e0 : (finite_openOrderPolytopeLatticeSet P (m + 2)).toFinset ≃
      openOrderPolytopeLatticeSet P (m + 2) :=
    Equiv.subtypeEquivRight fun _ ↦ Set.Finite.mem_toFinset _
  let e1 : openOrderPolytopeLatticeSet P (m + 2) ≃ Σ σ : Order.jordanHolderSet P ω, compat σ.1 :=
    { toFun := fun z ↦
        ⟨⟨Tuple.sort (gKey z.1), sort_mem_jordanHolder (gKey z.1) fun i j hij ↦ Or.inl
            (Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by
              have h1 := Int.toNat_of_nonneg (z.2.1 i).1.le; have hp1 := (z.2.1 i).1
              have h2 := Int.toNat_of_nonneg ((z.2.1 i).1.trans (z.2.2 hij)).le
              have hp2 := z.2.2 hij
              simp only [Equiv.symm_apply_apply]; omega)))⟩,
          ⟨fun i ↦ ⟨(z.1 (ω.symm (Tuple.sort (gKey z.1) i))).toNat - 1, by
              set p := ω.symm (Tuple.sort (gKey z.1) i)
              have h1 := (z.2.1 p).1; have h2 := (z.2.1 p).2
              have hto := Int.toNat_of_nonneg h1.le; omega⟩,
            ⟨fun i j hij ↦ (Prod.Lex.toLex_le_toLex.mp
                (Tuple.monotone_sort (gKey z.1) hij)).elim (fun h ↦ h.le) (fun h ↦ h.1.le),
              fun k hk hi ↦ (Prod.Lex.toLex_le_toLex.mp (Tuple.monotone_sort (gKey z.1)
                  (Fin.le_def.mpr (Nat.le_succ k)))).elim id fun ⟨_, hd⟩ ↦ absurd
                ((Equiv.Perm.isAscentAt_iff _ k).mp ((Equiv.Perm.mem_ascentSet_iff _ _).mp hk)).2
                (not_lt_of_ge (OrderDual.toDual_le_toDual.mp hd))⟩⟩⟩
      invFun := fun ⟨⟨σ, hσ⟩, ⟨h, hcomp⟩⟩ ↦
        ⟨fun p ↦ ((h (σ.symm (ω p)) : ℕ) : ℤ) + 1,
          ⟨fun p ↦ ⟨by positivity, by
            have hlt : ((h (σ.symm (ω p)) : ℕ) : ℤ) < ((m + 1 : ℕ) : ℤ) :=
              Nat.cast_lt.mpr (h _).isLt
            change ((h (σ.symm (ω p)) : ℕ) : ℤ) + 1 < ((m + 2 : ℕ) : ℤ); omega⟩, fun i j hij ↦ by
            have hab : σ.symm (ω i) < σ.symm (ω j) := Order.mem_jordanHolderSet.mp hσ hij
            have hle_ab : (h (σ.symm (ω i)) : ℕ) ≤ (h (σ.symm (ω j)) : ℕ) := hcomp.1 hab.le
            have hne : (h (σ.symm (ω i)) : ℕ) ≠ (h (σ.symm (ω j)) : ℕ) := fun heq ↦ by
              have hrev := mono_of_eq_of_strict_lt (OrderDual.toDual ∘ σ) hcomp.1
                (fun k hk ha ↦ hcomp.2 k ((Equiv.Perm.mem_ascentSet_iff σ k).mpr
                  ⟨hk, OrderDual.toDual_lt_toDual.mp ha⟩) hk) hab.le heq
              exact not_lt_of_ge (OrderDual.toDual_le_toDual.mp hrev) (by simpa using hω hij)
            dsimp only; omega⟩⟩
      left_inv := fun z ↦ Subtype.ext (funext fun p ↦ by
        have hback := Int.toNat_of_nonneg (z.2.1 p).1.le; have hpos := (z.2.1 p).1
        dsimp only; simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]; omega)
      right_inv := fun ⟨⟨σ, hσ⟩, ⟨h, hcomp⟩⟩ ↦ by
        let kfn : Fin d → ℕ ×ₗ OrderDual (Fin d) :=
          fun a ↦ toLex ((h (σ.symm a) : ℕ), OrderDual.toDual a)
        have hsort : Tuple.sort kfn = σ := by
          symm; refine Tuple.eq_sort_iff.mpr ⟨fun i j hij ↦ ?_, fun a b hab heq ↦ ?_⟩
          · simp only [kfn, Function.comp_apply, Equiv.symm_apply_apply]
            rcases eq_or_lt_of_le (hcomp.1 hij) with hEq | hlt
            · exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨hEq,
                mono_of_eq_of_strict_lt (OrderDual.toDual ∘ σ) hcomp.1
                  (fun k hk ha ↦ hcomp.2 k ((Equiv.Perm.mem_ascentSet_iff σ k).mpr
                    ⟨hk, OrderDual.toDual_lt_toDual.mp ha⟩) hk) hij hEq⟩)
            · exact (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt)).le
          · exact (OrderDual.toDual.injective
              (by simpa [kfn] using congrArg Prod.snd (ofLex.injective heq))).le
        have hτ : Tuple.sort (gKey fun p ↦ ((h (σ.symm (ω p)) : ℕ) : ℤ) + 1) = σ := by
          rw [show gKey (fun p ↦ ((h (σ.symm (ω p)) : ℕ) : ℤ) + 1) = kfn from
            funext fun a ↦ by simp [gKey, kfn], hsort]
        refine sigma_compat_mk _ σ _ hσ _ ⟨h, hcomp⟩ hτ fun i ↦ by dsimp only; rw [hτ]; simp }
  rw [openQOrderEhrCount_def, ← Finset.sum_coe_sort, Fintype.sum_equiv (e0.trans e1) _
      (fun p ↦ q ^ (∑ p_i : P, lam p_i + ∑ i : Fin d, (p.2.1 i : ℕ) * lam (ω.symm (p.1.1 i))))]
  · simp_rw [pow_add, ← Finset.mul_sum]
    rw [Fintype.sum_sigma, Finset.univ_eq_attach, ← Finset.sum_attach (Order.jordanHolderSet P ω),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hT : ∀ k ∈ σ.1.ascentSet, (k : ℕ) + 1 < d := fun k hk ↦
      ((Equiv.Perm.isAscentAt_iff _ _).mp ((Equiv.Perm.mem_ascentSet_iff _ _).mp hk)).1
    have hsp := sum_compat_pow ω lam σ.1 σ.1.ascentSet hT q m
    rw [← Equiv.Perm.ascentCount_def, ← weightedCoasc_def] at hsp
    have hite : (if σ.1.ascentCount ≤ m then
        ∑ g ∈ Finset.Nat.antidiagonalTuple (d + 1) (m - σ.1.ascentCount),
          q ^ (∑ j : Fin d, g j.castSucc * permWeightTail ω lam σ.1 j) else 0) =
        (if 2 + σ.1.ascentCount ≤ m + 2 then
          ∑ g ∈ Finset.Nat.antidiagonalTuple (d + 1) (m + 2 - (2 + σ.1.ascentCount)),
            q ^ (∑ j : Fin d, g j.castSucc * permWeightTail ω lam σ.1 j) else 0) := by
      by_cases hle : σ.1.ascentCount ≤ m <;>
        [rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, ite_eq_left_iff.mpr fun _ ↦ by omega,
          show m + 2 - (2 + σ.1.ascentCount) = m - σ.1.ascentCount by omega];
         rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle, ite_eq_right_iff.mpr fun _ ↦ by omega]]
    rw [hsp, hite]; ring
  · intro z; congr 1; set σ := Tuple.sort (gKey z.1)
    rw [← Fintype.sum_equiv (σ.trans ω.symm) _ (fun p : P ↦ lam p) fun _ ↦ rfl,
      ← Finset.sum_add_distrib]
    refine (Fintype.sum_equiv (σ.trans ω.symm) (fun i : Fin d ↦ lam (ω.symm (σ i)) +
        ((z.1 (ω.symm (σ i))).toNat - 1) * lam (ω.symm (σ i)))
      (fun i : P ↦ lam i * (z.1 i).toNat) fun i ↦ ?_).symm
    have hzi := (((Set.Finite.mem_toFinset _).mp z.2).1 (ω.symm (σ i))).1
    have hback := Int.toNat_of_nonneg hzi.le
    have h1 : 1 + ((z.1 (ω.symm (σ i))).toNat - 1) = (z.1 (ω.symm (σ i))).toNat := by omega
    change lam (ω.symm (σ i)) + ((z.1 (ω.symm (σ i))).toNat - 1) * lam (ω.symm (σ i)) =
      lam (ω.symm (σ i)) * (z.1 (ω.symm (σ i))).toNat
    rw [← one_add_mul, h1, mul_comm]

end WeightsAndComaj

section KimStanton

private lemma sum_antidiagonalTuple_qBinom_aux {R : Type*} [CommSemiring R] (q : R) :
    ∀ s d m : ℕ, m + d = s →
      (∑ g ∈ Finset.Nat.antidiagonalTuple (d + 1) m,
        q ^ (∑ j : Fin d, g j.castSucc * (d - (j : ℕ)))) = QAnalogue.qBinom q (m + d) d := by
  intro s; induction s with
  | zero =>
    intro d m hmd
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ d = 0 := ⟨by omega, by omega⟩
    simp [Finset.Nat.antidiagonalTuple_one]
  | succ s ih =>
    intro d m hmd
    rcases d with _ | d
    · simp [Finset.Nat.antidiagonalTuple_one, QAnalogue.qBinom_zero_right]
    · rcases m with _ | m
      · rw [Finset.Nat.antidiagonalTuple_zero_right, Finset.sum_singleton]
        simp [QAnalogue.qBinom_self]
      · rw [← Finset.sum_filter_add_sum_filter_not (Finset.Nat.antidiagonalTuple (d + 2) (m + 1))
          (fun g ↦ g (Fin.last (d + 1)) = 0)]
        have hzero :
            (∑ g ∈ (Finset.Nat.antidiagonalTuple (d + 2) (m + 1)).filter
                (fun g ↦ g (Fin.last (d + 1)) = 0),
              q ^ (∑ j : Fin (d + 1), g j.castSucc * (d + 1 - (j : ℕ)))) =
              q ^ (m + 1) * QAnalogue.qBinom q (m + 1 + d) d := by
          rw [← ih d (m + 1) (by omega), Finset.mul_sum]
          refine Finset.sum_bij (fun g _ ↦ Fin.init g) ?_ ?_ ?_ ?_
          · intro g hg
            rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hg
            rw [Finset.Nat.mem_antidiagonalTuple]
            have hsum := Fin.sum_univ_castSucc g
            rw [hg.1, hg.2, add_zero] at hsum
            exact hsum.symm
          · intro g₁ hg₁ g₂ hg₂ hinit
            rw [Finset.mem_filter] at hg₁ hg₂
            ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · rw [hg₁.2, hg₂.2]
            · exact congrFun hinit j
          · intro h hh
            rw [Finset.Nat.mem_antidiagonalTuple] at hh
            refine ⟨Fin.snoc h 0, Finset.mem_filter.mpr ⟨Finset.Nat.mem_antidiagonalTuple.mpr ?_,
              by simp⟩, ?_⟩
            · rw [Fin.sum_univ_castSucc]
              simp [hh]
            · ext j; simp
          · intro g hg
            rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hg
            rw [← pow_add]; congr 1
            have hsplit : ∑ j : Fin (d + 1), g j.castSucc * (d + 1 - (j : ℕ)) =
                (∑ j : Fin (d + 1), g j.castSucc * (d - (j : ℕ))) +
                  ∑ j : Fin (d + 1), g j.castSucc := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hj : (j : ℕ) ≤ d := Nat.le_of_lt_succ j.isLt
              calc g j.castSucc * (d + 1 - (j : ℕ))
                  = g j.castSucc * ((d - (j : ℕ)) + 1) := by congr 1; omega
                _ = g j.castSucc * (d - (j : ℕ)) + g j.castSucc := by ring
            have hdrop : ∑ j : Fin (d + 1), g j.castSucc * (d - (j : ℕ)) =
                ∑ j : Fin d, (Fin.init g) j.castSucc * (d - (j : ℕ)) := by
              rw [Fin.sum_univ_castSucc]
              simp [Fin.init]
            have htail : ∑ j : Fin (d + 1), g j.castSucc = m + 1 := by
              have hs := Fin.sum_univ_castSucc g
              rw [hg.1, hg.2, add_zero] at hs
              exact hs.symm
            rw [hsplit, hdrop, htail, add_comm]
        have hpos :
            (∑ g ∈ (Finset.Nat.antidiagonalTuple (d + 2) (m + 1)).filter
                (fun g ↦ ¬ g (Fin.last (d + 1)) = 0),
              q ^ (∑ j : Fin (d + 1), g j.castSucc * (d + 1 - (j : ℕ)))) =
              QAnalogue.qBinom q (m + (d + 1)) (d + 1) := by
          rw [← ih (d + 1) m (by omega)]
          refine Finset.sum_bij (fun g _ ↦ Function.update g (Fin.last (d + 1))
              (g (Fin.last (d + 1)) - 1)) ?_ ?_ ?_ ?_
          · intro g hg
            rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hg
            rw [Finset.Nat.mem_antidiagonalTuple]
            have htot := hg.1
            rw [Fin.sum_univ_castSucc] at htot
            have heq : ∑ i : Fin (d + 1),
                Function.update g (Fin.last (d + 1)) (g (Fin.last (d + 1)) - 1) i.castSucc =
                ∑ i : Fin (d + 1), g i.castSucc :=
              Finset.sum_congr rfl fun i _ ↦ Function.update_of_ne (Fin.castSucc_ne_last i) _ _
            rw [Fin.sum_univ_castSucc, Function.update_self, heq]
            have hne := hg.2
            omega
          · intro g₁ hg₁ g₂ hg₂ hupd
            rw [Finset.mem_filter] at hg₁ hg₂
            ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · have hl := congrFun hupd (Fin.last (d + 1))
              simp only [Function.update_self] at hl
              omega
            · have hj := congrFun hupd j.castSucc
              simpa [Function.update_of_ne (Fin.castSucc_ne_last j)] using hj
          · intro h hh
            rw [Finset.Nat.mem_antidiagonalTuple] at hh
            refine ⟨Function.update h (Fin.last (d + 1)) (h (Fin.last (d + 1)) + 1),
              Finset.mem_filter.mpr ⟨Finset.Nat.mem_antidiagonalTuple.mpr ?_, by simp⟩, ?_⟩
            · have hsum := Fin.sum_univ_castSucc h
              have heq : ∑ i : Fin (d + 1),
                  Function.update h (Fin.last (d + 1)) (h (Fin.last (d + 1)) + 1) i.castSucc =
                  ∑ i : Fin (d + 1), h i.castSucc :=
                Finset.sum_congr rfl fun i _ ↦ Function.update_of_ne (Fin.castSucc_ne_last i) _ _
              rw [Fin.sum_univ_castSucc, Function.update_self, heq]
              omega
            · ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
              · simp
              · simp
          · intro g _
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Function.update_of_ne (Fin.castSucc_ne_last j)]
        rw [hzero, hpos]
        have hrec := QAnalogue.qBinom_succ_succ' q (m + d + 1) d
        rw [show m + d + 1 + 1 = m + 1 + (d + 1) by omega,
          show m + d + 1 - d = m + 1 by omega] at hrec
        rw [hrec, show m + (d + 1) = m + d + 1 by omega, show m + 1 + d = m + d + 1 by omega]
        ring

/-- Weighted antidiagonal sum over `Finset.Nat.antidiagonalTuple (d + 1) m` equals `qBinom`. -/
theorem sum_antidiagonalTuple_qBinom {R : Type*} [CommSemiring R] (q : R) (m d : ℕ) :
    (∑ g ∈ Finset.Nat.antidiagonalTuple (d + 1) m,
      q ^ (∑ j : Fin d, g j.castSucc * (d - (j : ℕ)))) = QAnalogue.qBinom q (m + d) d :=
  sum_antidiagonalTuple_qBinom_aux q (m + d) d m rfl

/-- Kim–Stanton formula for $\mathrm{ehr}_{\mathcal{O}(P)}^{\mathbf{1}}(q, n)$
(Eq. `eq:kimstanton`). -/
theorem qOrderEhrCount_one_eq_sum_qBinom {P : Type*} [PartialOrder P] [Fintype P]
    {d : ℕ} {ω : P ≃ Fin d} (hω : Order.IsNaturalLabeling ω)
    {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    qOrderEhrCount P (fun _ ↦ 1) q n =
      ∑ σ ∈ Order.jordanHolderSet P ω,
        q ^ comajIndex σ * QAnalogue.qBinom q (n + d - σ.descentCount) d := by
  rw [qOrderEhrCount_eq_sum_jordanHolder hω (fun _ ↦ 1) q n]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [weightedComaj_one_eq]
  congr 1
  simp only [permWeightTail_one_eq]
  split_ifs with hle
  · rw [sum_antidiagonalTuple_qBinom, show n - σ.descentCount + d = n + d - σ.descentCount by omega]
  · have hlt : n + d - σ.descentCount < d := by
      have hpos : 0 < d := by
        by_contra hd0
        have : d = 0 := by omega
        subst this
        have : σ.descentCount = 0 := by simp
        omega
      omega
    exact (QAnalogue.qBinom_eq_zero_of_lt q hlt).symm

end KimStanton

end Papers.arxiv_2403_19573
