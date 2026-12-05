module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. D. Sinclair, "Electrostatics on
   branching processes", arXiv:2407.06433, https://arxiv.org/abs/2407.06433, DOI:
   https://doi.org/10.1063/5.0315074. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06433.TreeUltrametric
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Electrostatics on Profinite Completions of Rooted Trees

Formalizes the pairwise potential energy $E(\mathbf{v}, \mathbf{w}) = -\log \delta(\mathbf{v},
\mathbf{w})$, total $N$-particle energy $E(\vec{\mathbf{v}})$, Boltzmann kernel and canonical
partition function $Z(N, \beta)$, canonical Boltzmann probability measure, grand canonical
partition functions $Z(t, \beta)$, $Z(c, \beta)$, and $Z(\mathbf{E}, \beta)$, a general
sector-partition / multinomial integral factorization theorem, and subtree / root-child scaling.

## Main declarations

- `Papers.arxiv_2407_06433.pairEnergy`: pairwise logarithmic energy $-\log \delta$.
- `Papers.arxiv_2407_06433.totalEnergy`: total $N$-particle interaction energy.
- `Papers.arxiv_2407_06433.boltzmannKernel`: pairwise distance product
  $\prod_{m<n} d(x_n, x_m)^\beta$.
- `Papers.arxiv_2407_06433.canonicalPartition`: canonical partition function $Z(N, \beta)$.
- `Papers.arxiv_2407_06433.boltzmannMeasure`: canonical Boltzmann probability measure.
- `Papers.arxiv_2407_06433.grandCanonicalPartition`: grand canonical partition function
  $Z(t, \beta)$.
- `Papers.arxiv_2407_06433.compositions`: finite set of compositions summing to $N$.
- `Papers.arxiv_2407_06433.sectorPartition_integral_eq`: general multinomial-Fubini sector
  partition factorization.
- `Papers.arxiv_2407_06433.canonicalPartition_sectorCylinder_eq`: cylinder-restricted integral
  scaling to the subtree canonical partition function.
- `Papers.arxiv_2407_06433.canonicalPartition_children_eq`: root-child sector factorization.

## Source correspondence

Corresponds to `randomtree.tex`, Section 3 (lines 132–164),
Section 6 (lines 414–437), and the partition-Fubini / subtree scaling infrastructure used across
Sections 3.1, 4, and 5.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph Topology
open scoped ENNReal Nat

namespace Papers.arxiv_2407_06433

/-! ### 1. Pairwise index set, energies, and Boltzmann kernel -/

section EnergiesAndKernel

/-- Ordered pairs `(m, n)` with `m < n` in `Fin N`. -/
@[expose]
def finPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2

@[simp]
theorem mem_finPairs {N : ℕ} {p : Fin N × Fin N} : p ∈ finPairs N ↔ p.1 < p.2 := by
  simp [finPairs]

@[simp]
theorem finPairs_zero : finPairs 0 = ∅ := by
  ext p; exact Fin.elim0 p.1

@[simp]
theorem finPairs_one : finPairs 1 = ∅ := by
  ext p
  simp only [mem_finPairs, Finset.notMem_empty, iff_false]
  omega

theorem card_finPairs (N : ℕ) : (finPairs N).card = N.choose 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : finPairs (N + 1) =
        (finPairs N).map
          ⟨fun p ↦ (p.1.castSucc, p.2.castSucc),
            fun p q h ↦ Prod.ext (Fin.castSucc_inj.mp (congrArg Prod.fst h))
              (Fin.castSucc_inj.mp (congrArg Prod.snd h))⟩ ∪
        (Finset.univ : Finset (Fin N)).map
          ⟨fun i ↦ (i.castSucc, Fin.last N),
            fun i j h ↦ Fin.castSucc_inj.mp (congrArg Prod.fst h)⟩ := by
      ext ⟨i, j⟩
      simp only [mem_finPairs, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and]
      constructor
      · intro hij
        rcases eq_or_ne j (Fin.last N) with rfl | hj
        · obtain ⟨i', hi'⟩ := Fin.exists_castSucc_eq.mpr hij.ne
          exact Or.inr ⟨i', Prod.ext hi' rfl⟩
        · obtain ⟨j', hj'⟩ := Fin.exists_castSucc_eq.mpr hj
          have hi' : i < Fin.last N := hij.trans_le (hj' ▸ j'.castSucc_lt_last.le)
          obtain ⟨i', hi'⟩ := Fin.exists_castSucc_eq.mpr hi'.ne
          refine Or.inl ⟨(i', j'), ?_, Prod.ext hi' hj'⟩
          rw [← Fin.castSucc_lt_castSucc_iff, hi', hj']
          exact hij
      · rintro (⟨p, hp, hp_eq⟩ | ⟨i', hi_eq⟩)
        · obtain ⟨h1, h2⟩ := Prod.mk.inj hp_eq
          rw [← h1, ← h2]
          exact Fin.castSucc_lt_castSucc_iff.mpr hp
        · obtain ⟨h1, h2⟩ := Prod.mk.inj hi_eq
          rw [← h1, ← h2]
          exact i'.castSucc_lt_last
    have hdisj : Disjoint
        ((finPairs N).map ⟨fun p ↦ (p.1.castSucc, p.2.castSucc),
          fun p q h ↦ Prod.ext (Fin.castSucc_inj.mp (congrArg Prod.fst h))
            (Fin.castSucc_inj.mp (congrArg Prod.snd h))⟩)
        ((Finset.univ : Finset (Fin N)).map ⟨fun i ↦ (i.castSucc, Fin.last N),
          fun i j h ↦ Fin.castSucc_inj.mp (congrArg Prod.fst h)⟩) := by
      rw [Finset.disjoint_left]
      rintro x hx1 hx2
      simp only [Finset.mem_map, Finset.mem_univ, true_and] at hx1 hx2
      obtain ⟨p, -, rfl⟩ := hx1
      obtain ⟨i, h⟩ := hx2
      exact (Fin.castSucc_lt_last p.2).ne (congrArg Prod.snd h).symm
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
      Finset.card_fin, ih, Nat.choose_succ_succ', Nat.choose_one_right, add_comm]

/-- Pairwise potential energy $E(\mathbf{v}, \mathbf{w}) = -\log \delta(\mathbf{v}, \mathbf{w})$
in `[0, ∞]`. -/
def pairEnergy {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V) [G.LocallyFinite]
    (hne : ∀ v : V, (hG.children o v).Nonempty) (c₁ c₂ : DescendantChain hG o) : EReal :=
  if treeDist hG o hne c₁ c₂ = 0 then ⊤ else ((-Real.log (treeDist hG o hne c₁ c₂) : ℝ) : EReal)

private lemma pairEnergy_eq {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    [G.LocallyFinite] (hne : ∀ v : V, (hG.children o v).Nonempty)
    (c₁ c₂ : DescendantChain hG o) :
    pairEnergy hG o hne c₁ c₂ =
      if treeDist hG o hne c₁ c₂ = 0 then ⊤
      else ((-Real.log (treeDist hG o hne c₁ c₂) : ℝ) : EReal) := rfl

theorem pairEnergy_nonneg {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    [G.LocallyFinite] (hne : ∀ v : V, (hG.children o v).Nonempty)
    (c₁ c₂ : DescendantChain hG o) : 0 ≤ pairEnergy hG o hne c₁ c₂ := by
  rw [pairEnergy_eq]
  split_ifs with h0
  · exact le_top
  · have hpos : 0 < treeDist hG o hne c₁ c₂ :=
      lt_of_le_of_ne (treeDist_nonneg hG o hne c₁ c₂) (Ne.symm h0)
    have hle1 : treeDist hG o hne c₁ c₂ ≤ 1 := treeDist_le_one hG o hne c₁ c₂
    exact EReal.coe_nonneg.mpr (neg_nonneg.mpr (Real.log_nonpos hpos.le hle1))

theorem pairEnergy_symm {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    [G.LocallyFinite] (hne : ∀ v : V, (hG.children o v).Nonempty)
    (c₁ c₂ : DescendantChain hG o) :
    pairEnergy hG o hne c₁ c₂ = pairEnergy hG o hne c₂ c₁ := by
  simp only [pairEnergy_eq, treeDist_symm hG o hne c₁ c₂]

theorem pairEnergy_self_of_noAtoms {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    [G.LocallyFinite] (hne : ∀ v : V, (hG.children o v).Nonempty)
    [NullSingletonClass (inheritanceMeasure hG o hne)] (c : DescendantChain hG o) :
    pairEnergy hG o hne c c = ⊤ := by
  simp [pairEnergy_eq, treeDist_self_of_noAtoms hG o hne c]

/-- Total $N$-particle potential energy $E(\vec{\mathbf{v}}) = -\sum_{m<n} \log \delta(\mathbf{v}_n,
\mathbf{v}_m)$. -/
def totalEnergy {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V) [G.LocallyFinite]
    (hne : ∀ v : V, (hG.children o v).Nonempty) {N : ℕ}
    (v : Fin N → DescendantChain hG o) : EReal :=
  ∑ p ∈ finPairs N, pairEnergy hG o hne (v p.2) (v p.1)

private lemma totalEnergy_eq {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    [G.LocallyFinite] (hne : ∀ v : V, (hG.children o v).Nonempty) {N : ℕ}
    (v : Fin N → DescendantChain hG o) :
    totalEnergy hG o hne v = ∑ p ∈ finPairs N, pairEnergy hG o hne (v p.2) (v p.1) := rfl

theorem totalEnergy_nonneg {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    [G.LocallyFinite] (hne : ∀ v : V, (hG.children o v).Nonempty) {N : ℕ}
    (v : Fin N → DescendantChain hG o) : 0 ≤ totalEnergy hG o hne v := by
  rw [totalEnergy_eq]
  exact Finset.sum_nonneg fun p _ ↦ pairEnergy_nonneg hG o hne (v p.2) (v p.1)

theorem totalEnergy_eq_top_of_not_injective {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    (o : V) [G.LocallyFinite] (hne : ∀ v : V, (hG.children o v).Nonempty)
    [NullSingletonClass (inheritanceMeasure hG o hne)] {N : ℕ}
    {v : Fin N → DescendantChain hG o} (hinj : ¬ Function.Injective v) :
    totalEnergy hG o hne v = ⊤ := by
  classical
  simp only [Function.Injective, not_forall] at hinj
  obtain ⟨i, j, hij, hne_ij⟩ := hinj
  let p : Fin N × Fin N := if i < j then (i, j) else (j, i)
  have hp_mem : p ∈ finPairs N := by
    rw [mem_finPairs]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [p, hlt]
    · exact (hne_ij rfl).elim
    · have hnot : ¬ i < j := not_lt.mpr hgt.le
      simpa [p, hnot]
  have hp_top : pairEnergy hG o hne (v p.2) (v p.1) = ⊤ := by
    have hveq : v p.2 = v p.1 := by
      dsimp only [p]
      split_ifs <;> simp [hij]
    rw [hveq, pairEnergy_self_of_noAtoms]
  rw [totalEnergy_eq, ← Finset.add_sum_erase _ _ hp_mem, hp_top]
  refine EReal.top_add_of_ne_bot ?_
  have hs_nonneg : 0 ≤ ∑ q ∈ (finPairs N).erase p, pairEnergy hG o hne (v q.2) (v q.1) :=
    Finset.sum_nonneg fun q _ ↦ pairEnergy_nonneg hG o hne (v q.2) (v q.1)
  exact ne_bot_of_le_ne_bot (by simp) hs_nonneg

/-- Boltzmann interaction product $\prod_{m < n}^N d(x_n, x_m)^\beta$ for any kernel `d`. -/
@[expose]
def boltzmannKernel {X : Type*} (d : X → X → ℝ) {N : ℕ} (β : ℝ) (x : Fin N → X) : ℝ :=
  ∏ p ∈ finPairs N, (d (x p.2) (x p.1)) ^ β

@[simp]
theorem boltzmannKernel_zero {X : Type*} (d : X → X → ℝ) (β : ℝ) (x : Fin 0 → X) :
    boltzmannKernel d β x = 1 := by
  simp [boltzmannKernel]

@[simp]
theorem boltzmannKernel_one {X : Type*} (d : X → X → ℝ) (β : ℝ) (x : Fin 1 → X) :
    boltzmannKernel d β x = 1 := by
  simp [boltzmannKernel]

@[simp]
theorem boltzmannKernel_beta_zero {X : Type*} (d : X → X → ℝ) {N : ℕ} (x : Fin N → X) :
    boltzmannKernel d 0 x = 1 := by
  simp [boltzmannKernel]

theorem boltzmannKernel_nonneg {X : Type*} {d : X → X → ℝ} (hd : ∀ x y, 0 ≤ d x y)
    {N : ℕ} (β : ℝ) (x : Fin N → X) : 0 ≤ boltzmannKernel d β x :=
  Finset.prod_nonneg fun p _ ↦ Real.rpow_nonneg (hd (x p.2) (x p.1)) β

theorem boltzmannKernel_le_one {X : Type*} {d : X → X → ℝ} (hd0 : ∀ x y, 0 ≤ d x y)
    (hd1 : ∀ x y, d x y ≤ 1) {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) (x : Fin N → X) :
    boltzmannKernel d β x ≤ 1 := by
  rw [boltzmannKernel]
  induction finPairs N using Finset.induction with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    simpa using mul_le_mul (Real.rpow_le_one (hd0 _ _) (hd1 _ _) hβ) ih
      (Finset.prod_nonneg fun q _ ↦ Real.rpow_nonneg (hd0 _ _) β) zero_le_one

theorem boltzmannKernel_perm {X : Type*} {d : X → X → ℝ} (hd0 : ∀ x y, 0 ≤ d x y)
    (hdsym : ∀ x y, d x y = d y x) {N : ℕ} (β : ℝ) (e : Fin N ≃ Fin N) (x : Fin N → X) :
    boltzmannKernel d β (x ∘ e) = boltzmannKernel d β x := by
  let swapEmb : Fin N × Fin N ↪ Fin N × Fin N := ⟨Prod.swap, Prod.swap_injective⟩
  have hsq : ∀ y : Fin N → X,
      (boltzmannKernel d β y) ^ 2 =
        ∏ p ∈ (Finset.univ : Finset (Fin N)).offDiag, (d (y p.2) (y p.1)) ^ β := by
    intro y
    have hsplit : (Finset.univ : Finset (Fin N)).offDiag =
        finPairs N ∪ (finPairs N).map swapEmb := by
      ext ⟨i, j⟩
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_union, mem_finPairs,
        Finset.mem_map, swapEmb, Function.Embedding.coeFn_mk, Prod.exists, Prod.swap_prod_mk,
        Prod.mk.injEq]
      constructor
      · intro hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl hlt
        · exact Or.inr ⟨j, i, hgt, rfl, rfl⟩
      · rintro (hlt | ⟨a, b, hlt, rfl, rfl⟩)
        · exact hlt.ne
        · exact hlt.ne'
    have hdisj : Disjoint (finPairs N) ((finPairs N).map swapEmb) := by
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      simp only [mem_finPairs, Finset.mem_map, swapEmb, Function.Embedding.coeFn_mk, Prod.exists,
        Prod.swap_prod_mk, Prod.mk.injEq] at h1 h2
      obtain ⟨a, b, hab, rfl, rfl⟩ := h2
      omega
    rw [hsplit, Finset.prod_union hdisj, Finset.prod_map]
    have hswap : (∏ p ∈ finPairs N, (d (y (swapEmb p).2) (y (swapEmb p).1)) ^ β) =
        boltzmannKernel d β y := by
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      simp [swapEmb, hdsym]
    rw [hswap]
    exact sq (boltzmannKernel d β y)
  have he : (∏ p ∈ (Finset.univ : Finset (Fin N)).offDiag, (d (x (e p.2)) (x (e p.1))) ^ β) =
      ∏ p ∈ (Finset.univ : Finset (Fin N)).offDiag, (d (x p.2) (x p.1)) ^ β := by
    refine Finset.prod_bij (fun p _ ↦ (e p.1, e p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hp ⊢
      exact e.injective.ne hp
    · intro p _ q _ h
      exact Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))
    · intro q hq
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hq
      refine ⟨(e.symm q.1, e.symm q.2), ?_, by simp⟩
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and]
      exact e.symm.injective.ne hq
    · intro _ _; rfl
  have h1 := boltzmannKernel_nonneg hd0 β (x ∘ e)
  have h2 := boltzmannKernel_nonneg hd0 β x
  have hsq_eq : (boltzmannKernel d β (x ∘ e)) ^ 2 = (boltzmannKernel d β x) ^ 2 := by
    rw [hsq, hsq]
    exact he
  nlinarith

theorem measurable_boltzmannKernel {X : Type*} [MeasurableSpace X] {d : X → X → ℝ}
    (hd : Measurable (Function.uncurry d)) {N : ℕ} (β : ℝ) :
    Measurable (boltzmannKernel d (N := N) β) := by
  refine Finset.measurable_prod _ fun p _ ↦ ?_
  have hpair : Measurable (fun x : Fin N → X ↦ d (x p.2) (x p.1)) :=
    hd.comp ((measurable_pi_apply (X := fun _ : Fin N ↦ X) p.2).prodMk
      (measurable_pi_apply (X := fun _ : Fin N ↦ X) p.1))
  exact hpair.pow_const β

theorem integrable_boltzmannKernel {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {d : X → X → ℝ} (hd_meas : Measurable (Function.uncurry d))
    (hd0 : ∀ x y, 0 ≤ d x y) (hd1 : ∀ x y, d x y ≤ 1) {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (boltzmannKernel d (N := N) β) (Measure.pi fun _ ↦ μ) := by
  refine Integrable.of_bound (measurable_boltzmannKernel hd_meas β).aestronglyMeasurable 1 ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (boltzmannKernel_nonneg hd0 β x)]
  exact boltzmannKernel_le_one hd0 hd1 hβ x

theorem boltzmannKernel_eq_exp_neg_totalEnergy {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    (o : V) [G.LocallyFinite] (hne : ∀ v : V, (hG.children o v).Nonempty) {N : ℕ}
    {β : ℝ} (hβ : 0 < β) (v : Fin N → DescendantChain hG o) :
    ((boltzmannKernel (treeDist hG o hne) β v : ℝ) : EReal) =
      if totalEnergy hG o hne v = ⊤ then 0
      else ((Real.exp (-β * (totalEnergy hG o hne v).toReal) : ℝ) : EReal) := by
  classical
  by_cases hall : ∀ p ∈ finPairs N, 0 < treeDist hG o hne (v p.2) (v p.1)
  · have hpair_coe : ∀ p ∈ finPairs N,
        pairEnergy hG o hne (v p.2) (v p.1) =
          ((-Real.log (treeDist hG o hne (v p.2) (v p.1)) : ℝ) : EReal) := by
      intro p hp
      rw [pairEnergy_eq, ite_eq_right (hall p hp).ne']
    have htot_coe : totalEnergy hG o hne v =
        ((∑ p ∈ finPairs N, -Real.log (treeDist hG o hne (v p.2) (v p.1)) : ℝ) : EReal) := by
      rw [totalEnergy_eq]
      have hsum_coe : ∀ s : Finset (Fin N × Fin N),
          ∑ p ∈ s, ((-Real.log (treeDist hG o hne (v p.2) (v p.1)) : ℝ) : EReal) =
            ((∑ p ∈ s, -Real.log (treeDist hG o hne (v p.2) (v p.1)) : ℝ) : EReal) := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]
      calc
        ∑ p ∈ finPairs N, pairEnergy hG o hne (v p.2) (v p.1)
            = ∑ p ∈ finPairs N, ((-Real.log (treeDist hG o hne (v p.2) (v p.1)) : ℝ) : EReal) :=
          Finset.sum_congr rfl hpair_coe
        _ = ((∑ p ∈ finPairs N, -Real.log (treeDist hG o hne (v p.2) (v p.1)) : ℝ) : EReal) :=
          hsum_coe (finPairs N)
    have hnot_top : totalEnergy hG o hne v ≠ ⊤ := by
      rw [htot_coe]
      exact EReal.coe_ne_top _
    rw [ite_eq_right hnot_top, htot_coe, EReal.toReal_coe]
    congr 1
    rw [Finset.mul_sum, boltzmannKernel, Real.exp_sum]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [Real.rpow_def_of_pos (hall p hp)]
    congr 1
    ring
  · push Not at hall
    obtain ⟨p, hp_mem, hp_le⟩ := hall
    have hp_zero : treeDist hG o hne (v p.2) (v p.1) = 0 :=
      le_antisymm hp_le (treeDist_nonneg hG o hne _ _)
    have hp_top : pairEnergy hG o hne (v p.2) (v p.1) = ⊤ := by
      rw [pairEnergy_eq, ite_eq_left hp_zero]
    have htot_top : totalEnergy hG o hne v = ⊤ := by
      rw [totalEnergy_eq, ← Finset.add_sum_erase _ _ hp_mem, hp_top]
      refine EReal.top_add_of_ne_bot ?_
      have hs_nonneg : 0 ≤ ∑ q ∈ (finPairs N).erase p, pairEnergy hG o hne (v q.2) (v q.1) :=
        Finset.sum_nonneg fun q _ ↦ pairEnergy_nonneg hG o hne (v q.2) (v q.1)
      exact ne_bot_of_le_ne_bot (by simp) hs_nonneg
    have hkern_zero : boltzmannKernel (treeDist hG o hne) β v = 0 := by
      rw [boltzmannKernel, ← Finset.mul_prod_erase _ _ hp_mem, hp_zero, Real.zero_rpow hβ.ne',
        zero_mul]
    rw [ite_eq_left htot_top, hkern_zero]
    rfl

end EnergiesAndKernel

/-! ### 2. Canonical partition function, Boltzmann measure, and grand canonical ensemble -/

section PartitionAndBoltzmann

variable {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V) [G.LocallyFinite]

/-- Canonical partition function
$Z(N, \beta) = \frac{1}{N!} \int_{\mathcal{T}^N}
\prod_{m<n}^N \delta(\mathbf{v}_n, \mathbf{v}_m)^\beta \, d\mu^N(\vec{\mathbf{v}})$. -/
def canonicalPartition (hne : ∀ v : V, (hG.children o v).Nonempty) (N : ℕ) (β : ℝ) : ℝ :=
  (N ! : ℝ)⁻¹ *
    ∫ v : Fin N → DescendantChain hG o, boltzmannKernel (treeDist hG o hne) β v
      ∂(Measure.pi fun _ ↦ inheritanceMeasure hG o hne)

private lemma canonicalPartition_eq (hne : ∀ v : V, (hG.children o v).Nonempty) (N : ℕ) (β : ℝ) :
    canonicalPartition hG o hne N β =
      (N ! : ℝ)⁻¹ *
        ∫ v : Fin N → DescendantChain hG o, boltzmannKernel (treeDist hG o hne) β v
          ∂(Measure.pi fun _ ↦ inheritanceMeasure hG o hne) := rfl

theorem canonicalPartition_def (hne : ∀ v : V, (hG.children o v).Nonempty) (N : ℕ) (β : ℝ) :
    canonicalPartition hG o hne N β =
      (N ! : ℝ)⁻¹ *
        ∫ v : Fin N → DescendantChain hG o, boltzmannKernel (treeDist hG o hne) β v
          ∂(Measure.pi fun _ ↦ inheritanceMeasure hG o hne) :=
  canonicalPartition_eq hG o hne N β

@[simp]
theorem canonicalPartition_zero (hne : ∀ v : V, (hG.children o v).Nonempty) (β : ℝ) :
    canonicalPartition hG o hne 0 β = 1 := by
  rw [canonicalPartition_eq]
  simp [measureReal_def]

@[simp]
theorem canonicalPartition_one (hne : ∀ v : V, (hG.children o v).Nonempty) (β : ℝ) :
    canonicalPartition hG o hne 1 β = 1 := by
  rw [canonicalPartition_eq]
  simp [measureReal_def]

@[simp]
theorem canonicalPartition_beta_zero (hne : ∀ v : V, (hG.children o v).Nonempty) (N : ℕ) :
    canonicalPartition hG o hne N 0 = (N ! : ℝ)⁻¹ := by
  rw [canonicalPartition_eq]
  simp [measureReal_def]

theorem canonicalPartition_nonneg (hne : ∀ v : V, (hG.children o v).Nonempty) (N : ℕ) (β : ℝ) :
    0 ≤ canonicalPartition hG o hne N β := by
  rw [canonicalPartition_eq]
  refine mul_nonneg (by positivity) ?_
  exact integral_nonneg fun v ↦ boltzmannKernel_nonneg (treeDist_nonneg hG o hne) β v

theorem canonicalPartition_le_inv_factorial (hne : ∀ v : V, (hG.children o v).Nonempty) (N : ℕ)
    {β : ℝ} (hβ : 0 ≤ β) :
    canonicalPartition hG o hne N β ≤ (N ! : ℝ)⁻¹ := by
  rw [canonicalPartition_eq]
  refine mul_le_of_le_one_right (by positivity) ?_
  calc
    ∫ v : Fin N → DescendantChain hG o, boltzmannKernel (treeDist hG o hne) β v
        ∂(Measure.pi fun _ ↦ inheritanceMeasure hG o hne)
        ≤ ∫ _ : Fin N → DescendantChain hG o, (1 : ℝ)
            ∂(Measure.pi fun _ ↦ inheritanceMeasure hG o hne) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun v ↦
        boltzmannKernel_nonneg (treeDist_nonneg hG o hne) β v) (integrable_const 1)
        (ae_of_all _ fun v ↦ boltzmannKernel_le_one (treeDist_nonneg hG o hne)
          (treeDist_le_one hG o hne) hβ v)
    _ = 1 := by simp [measureReal_def]

private lemma ae_treeDist_pair_pos (hne : ∀ v : V, (hG.children o v).Nonempty) {N : ℕ}
    (i j : Fin N) (hij : i ≠ j) :
    ∀ᵐ v : Fin N → DescendantChain hG o ∂(Measure.pi fun _ ↦ inheritanceMeasure hG o hne),
      0 < treeDist hG o hne (v j) (v i) := by
  let m := N - 1
  have hm : N = m + 1 := (Nat.sub_add_cancel (Fin.pos j)).symm
  let μ := inheritanceMeasure hG o hne
  let ν : Measure (Fin m → DescendantChain hG o) := Measure.pi fun _ ↦ μ
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) (j.cast hm)
  have hj_ne : i.cast hm ≠ j.cast hm :=
    fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h))
  obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hj_ne
  let e : (Fin (m + 1) → DescendantChain hG o) ≃ᵐ (Fin N → DescendantChain hG o) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ DescendantChain hG o) (finCongr hm.symm)
  have he : MeasurePreserving e (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ) :=
    measurePreserving_piCongrLeft (fun _ ↦ μ) (finCongr hm.symm)
  let Φ := e.symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ DescendantChain hG o) (j.cast hm))
  have hΦ : MeasurePreserving Φ (Measure.pi fun _ ↦ μ) (μ.prod ν) :=
    hmp.comp he.symm
  have hzero_pair : (μ.prod ν)
      {p : DescendantChain hG o × (Fin m → DescendantChain hG o) |
        treeDist hG o hne p.1 (p.2 i') = 0} = 0 := by
    have hm_set : MeasurableSet
        {p : DescendantChain hG o × (Fin m → DescendantChain hG o) |
          treeDist hG o hne p.1 (p.2 i') = 0} :=
      (measurableSet_eq_fun
        ((measurable_treeDist hG o hne).comp (measurable_fst.prodMk
          ((measurable_pi_apply i').comp measurable_snd))) measurable_const)
    rw [Measure.prod_apply_symm hm_set]
    have hslice : ∀ y : Fin m → DescendantChain hG o,
        μ {x : DescendantChain hG o | treeDist hG o hne x (y i') = 0} = 0 := by
      intro y
      by_cases hatom : μ {y i'} = 0
      · refine measure_mono_null (fun x hx ↦ ?_) hatom
        change treeDist hG o hne x (y i') = 0 at hx
        by_contra hne_xy
        exact (treeDist_pos_of_ne hG o hne hne_xy).ne' hx
      · have hsub : {x : DescendantChain hG o | treeDist hG o hne x (y i') = 0} = ∅ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hx
          by_cases hxy : x = y i'
          · subst hxy
            rw [treeDist_self] at hx
            change (μ {y i'}).toReal = 0 at hx
            rcases (ENNReal.toReal_eq_zero_iff (μ {y i'})).mp hx with h0 | htop
            · exact hatom h0
            · exact measure_ne_top μ {y i'} htop
          · exact (treeDist_pos_of_ne hG o hne hxy).ne' hx
        rw [hsub, measure_empty]
    simp [hslice]
  have hpre : Φ ⁻¹' {p : DescendantChain hG o × (Fin m → DescendantChain hG o) |
        treeDist hG o hne p.1 (p.2 i') = 0} =
      {v : Fin N → DescendantChain hG o | treeDist hG o hne (v j) (v i) = 0} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have h1 : (Φ v).1 = v j := by
      dsimp only [Φ]
      rw [MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_apply]
      change (e.symm v) (j.cast hm) = v j
      rfl
    have h2 : (Φ v).2 i' = v i := by
      dsimp only [Φ]
      rw [MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_apply]
      change (e.symm v) ((j.cast hm).succAbove i') = v i
      rw [hi']
      rfl
    rw [h1, h2]
  have hmeas_zero : (Measure.pi fun _ ↦ μ)
      {v : Fin N → DescendantChain hG o | treeDist hG o hne (v j) (v i) = 0} = 0 := by
    rw [← hpre, hΦ.measure_preimage]
    · exact hzero_pair
    · exact measurableSet_eq_fun
        ((measurable_treeDist hG o hne).comp (measurable_fst.prodMk
          ((measurable_pi_apply i').comp measurable_snd))) measurable_const |>.nullMeasurableSet
  rw [ae_iff]
  refine measure_mono_null (fun v hv ↦ ?_) hmeas_zero
  exact le_antisymm (not_lt.mp hv) (treeDist_nonneg hG o hne _ _)

theorem canonicalPartition_pos (hne : ∀ v : V, (hG.children o v).Nonempty) (N : ℕ)
    {β : ℝ} (hβ : 0 ≤ β) : 0 < canonicalPartition hG o hne N β := by
  rw [canonicalPartition_eq]
  refine mul_pos (by positivity) ?_
  rw [integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun v ↦ boltzmannKernel_nonneg (treeDist_nonneg hG o hne) β v)
    (integrable_boltzmannKernel (measurable_treeDist hG o hne)
      (treeDist_nonneg hG o hne) (treeDist_le_one hG o hne) hβ)]
  have hae : ∀ᵐ v : Fin N → DescendantChain hG o
      ∂(Measure.pi fun _ ↦ inheritanceMeasure hG o hne),
      ∀ p ∈ finPairs N, 0 < treeDist hG o hne (v p.2) (v p.1) :=
    ae_ball_iff (finPairs N).countable_toSet |>.mpr fun p hp ↦
      ae_treeDist_pair_pos hG o hne p.1 p.2 (mem_finPairs.mp hp).ne
  have hzero : (Measure.pi fun _ ↦ inheritanceMeasure hG o hne)
      (Function.support (boltzmannKernel (treeDist hG o hne) (N := N) β))ᶜ = 0 := by
    change (Measure.pi fun _ ↦ inheritanceMeasure hG o hne)
      {v | ¬ v ∈ Function.support (boltzmannKernel (treeDist hG o hne) (N := N) β)} = 0
    rw [← ae_iff]
    filter_upwards [hae] with v hv
    simp only [Function.mem_support]
    exact (Finset.prod_pos fun p hp ↦ Real.rpow_pos_of_pos (hv p hp) β).ne'
  have hmeas_supp : MeasurableSet
      (Function.support (boltzmannKernel (treeDist hG o hne) (N := N) β)) :=
    (measurableSet_eq_fun (measurable_boltzmannKernel (measurable_treeDist hG o hne) β)
      measurable_const).compl
  have h1 : (Measure.pi fun _ ↦ inheritanceMeasure hG o hne)
      (Function.support (boltzmannKernel (treeDist hG o hne) (N := N) β)) = 1 :=
    (prob_compl_eq_zero_iff hmeas_supp).mp hzero
  rw [h1]
  exact zero_lt_one

/-- Canonical Boltzmann probability measure on $\mathcal{T}^N$ (`randomtree.tex:146`). -/
def boltzmannMeasure (hne : ∀ v : V, (hG.children o v).Nonempty) (N : ℕ) (β : ℝ) :
    Measure (Fin N → DescendantChain hG o) :=
  ((N ! : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (canonicalPartition hG o hne N β))⁻¹) •
    ((Measure.pi fun _ ↦ inheritanceMeasure hG o hne).withDensity fun v ↦
      ENNReal.ofReal (boltzmannKernel (treeDist hG o hne) β v))

private lemma boltzmannMeasure_eq (hne : ∀ v : V, (hG.children o v).Nonempty) (N : ℕ) (β : ℝ) :
    boltzmannMeasure hG o hne N β =
      ((N ! : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (canonicalPartition hG o hne N β))⁻¹) •
        ((Measure.pi fun _ ↦ inheritanceMeasure hG o hne).withDensity fun v ↦
          ENNReal.ofReal (boltzmannKernel (treeDist hG o hne) β v)) := rfl

theorem boltzmannMeasure_univ {hne : ∀ v : V, (hG.children o v).Nonempty} {N : ℕ}
    {β : ℝ} (hβ : 0 ≤ β) :
    boltzmannMeasure hG o hne N β Set.univ = 1 := by
  rw [boltzmannMeasure_eq, smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hint : Integrable (boltzmannKernel (treeDist hG o hne) (N := N) β)
      (Measure.pi fun _ ↦ inheritanceMeasure hG o hne) :=
    integrable_boltzmannKernel (measurable_treeDist hG o hne)
      (treeDist_nonneg hG o hne) (treeDist_le_one hG o hne) hβ
  have hlint : (∫⁻ v, ENNReal.ofReal (boltzmannKernel (treeDist hG o hne) (N := N) β v)
      ∂(Measure.pi fun _ ↦ inheritanceMeasure hG o hne)) =
      ENNReal.ofReal (∫ v, boltzmannKernel (treeDist hG o hne) (N := N) β v
        ∂(Measure.pi fun _ ↦ inheritanceMeasure hG o hne)) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun v ↦ boltzmannKernel_nonneg (treeDist_nonneg hG o hne) β v)).symm
  rw [hlint]
  have hz : ENNReal.ofReal (canonicalPartition hG o hne N β) =
      (N ! : ℝ≥0∞)⁻¹ * ENNReal.ofReal (∫ v, boltzmannKernel (treeDist hG o hne) (N := N) β v
        ∂(Measure.pi fun _ ↦ inheritanceMeasure hG o hne)) := by
    rw [canonicalPartition_eq, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos N)),
      ENNReal.ofReal_natCast]
  rw [mul_comm (N ! : ℝ≥0∞)⁻¹ _, mul_assoc, ← hz, ENNReal.inv_mul_cancel]
  · exact ENNReal.ofReal_pos.mpr (canonicalPartition_pos hG o hne N hβ) |>.ne'
  · exact ENNReal.ofReal_ne_top

theorem isProbabilityMeasure_boltzmannMeasure (hne : ∀ v : V, (hG.children o v).Nonempty)
    (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    IsProbabilityMeasure (boltzmannMeasure hG o hne N β) :=
  ⟨boltzmannMeasure_univ hG o hβ⟩

theorem summable_canonicalPartition_mul_pow (hne : ∀ v : V, (hG.children o v).Nonempty)
    (t : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    Summable fun N : ℕ ↦ canonicalPartition hG o hne N β * t ^ N := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |t|) fun N ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg (canonicalPartition_nonneg hG o hne N β),
    norm_pow, Real.norm_eq_abs, div_eq_mul_inv, mul_comm (|t| ^ N)]
  exact mul_le_mul_of_nonneg_right (canonicalPartition_le_inv_factorial hG o hne N hβ)
    (pow_nonneg (abs_nonneg t) N)

/-- Grand canonical partition function $Z(t, \beta) = \sum_{N=0}^\infty Z(N, \beta) t^N$
(`randomtree.tex:160, 430`). -/
def grandCanonicalPartition (hne : ∀ v : V, (hG.children o v).Nonempty) (t β : ℝ) : ℝ :=
  ∑' N : ℕ, canonicalPartition hG o hne N β * t ^ N

private lemma grandCanonicalPartition_eq (hne : ∀ v : V, (hG.children o v).Nonempty) (t β : ℝ) :
    grandCanonicalPartition hG o hne t β =
      ∑' N : ℕ, canonicalPartition hG o hne N β * t ^ N := rfl

theorem grandCanonicalPartition_def (hne : ∀ v : V, (hG.children o v).Nonempty) (t β : ℝ) :
    grandCanonicalPartition hG o hne t β =
      ∑' N : ℕ, canonicalPartition hG o hne N β * t ^ N :=
  grandCanonicalPartition_eq hG o hne t β

@[simp]
theorem grandCanonicalPartition_beta_zero (hne : ∀ v : V, (hG.children o v).Nonempty) (t : ℝ) :
    grandCanonicalPartition hG o hne t 0 = Real.exp t := by
  simp only [grandCanonicalPartition_def, canonicalPartition_beta_zero]
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  refine tsum_congr fun N ↦ ?_
  rw [mul_comm, div_eq_mul_inv]

/-- Grand canonical partition function $Z(c, \beta) = \sum_{N=0}^\infty e^{\beta c N} Z(N, \beta)$
at chemical potential `c` (`randomtree.tex:426`). -/
def chemicalGrandCanonicalPartition (hne : ∀ v : V, (hG.children o v).Nonempty) (c β : ℝ) : ℝ :=
  grandCanonicalPartition hG o hne (Real.exp (β * c)) β

/-- General energy-cost grand canonical partition function
$Z(\mathbf{E}, \beta) = \sum_{N=0}^\infty e^{\beta E_N} Z(N, \beta)$ (`randomtree.tex:434`). -/
def energyGrandCanonicalPartition (hne : ∀ v : V, (hG.children o v).Nonempty)
    (E : ℕ → ℝ) (β : ℝ) : ℝ≥0∞ :=
  ∑' N : ℕ, ENNReal.ofReal (Real.exp (β * E N) * canonicalPartition hG o hne N β)

end PartitionAndBoltzmann

/-! ### 3. General sector-partition factorization and subtree scaling -/

section SectorPartition

/-- Number of maps `c : s → κ` realizing fiber sizes `ν : κ → ℕ` equals `Nat.multinomial`. -/
private lemma card_maps_fiber_eq_multinomial {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (t : Finset κ) (ν : κ → ℕ) (hsum : ∑ k ∈ t, ν k = s.card) :
    ((s.pi fun _ ↦ t).filter fun c ↦
      ∀ k ∈ t, (s.attach.filter fun i ↦ c i.1 i.2 = k).card = ν k).card =
      Nat.multinomial t ν := by
  induction t using Finset.induction generalizing s with
  | empty =>
    rw [Finset.sum_empty] at hsum
    have hs : s = ∅ := Finset.card_eq_zero.mp hsum.symm
    subst hs
    rw [Nat.multinomial_empty, Finset.pi_empty]
    simp
  | @insert a t ha ih =>
    have hsum' : ν a + ∑ k ∈ t, ν k = s.card := by
      rwa [Finset.sum_insert ha] at hsum
    have ha_le : ν a ≤ s.card := by omega
    rw [Nat.multinomial_insert ha]
    have hsum_t : ∀ A ∈ s.powersetCard (ν a), ∑ k ∈ t, ν k = (s \ A).card := by
      intro A hA
      rw [Finset.mem_powersetCard] at hA
      rw [Finset.card_sdiff_of_subset hA.1, hA.2]
      omega
    let F := (s.pi fun _ ↦ insert a t).filter fun c ↦
      ∀ k ∈ insert a t, (s.attach.filter fun i ↦ c i.1 i.2 = k).card = ν k
    let G := (s.powersetCard (ν a)).sigma fun A ↦
      ((s \ A).pi fun _ ↦ t).filter fun c ↦
        ∀ k ∈ t, ((s \ A).attach.filter fun i ↦ c i.1 i.2 = k).card = ν k
    have hbij : F.card = G.card := by
      refine Finset.card_bij
        (fun c _ ↦ ⟨s.filter fun i ↦ ∃ hi, c i hi = a, fun i hi ↦ c i (Finset.sdiff_subset hi)⟩)
        ?_ ?_ ?_
      · intro c hc
        simp only [F, Finset.mem_filter, Finset.mem_pi, Finset.mem_insert] at hc
        have hc_mem := hc.1
        have hca := hc.2 a (Or.inl rfl)
        have hct : ∀ k ∈ t, (s.attach.filter fun i ↦ c i.1 i.2 = k).card = ν k :=
          fun k hk ↦ hc.2 k (Or.inr hk)
        have hA_sub : s.filter (fun i ↦ ∃ hi, c i hi = a) ⊆ s := Finset.filter_subset _ _
        have hA_card : (s.filter fun i ↦ ∃ hi, c i hi = a).card = ν a := by
          rw [← hca]
          refine Finset.card_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
          · intro i hi
            obtain ⟨hi_s, _, hcia⟩ := Finset.mem_filter.mp hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hcia⟩
          · intro i₁ _ i₂ _ h
            exact congrArg Subtype.val h
          · intro ⟨i, hi_s⟩ hi_f
            rw [Finset.mem_filter] at hi_f
            exact ⟨i, Finset.mem_filter.mpr ⟨hi_s, hi_s, hi_f.2⟩, rfl⟩
        simp only [G, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter,
          Finset.mem_pi, Finset.mem_sdiff]
        refine ⟨⟨hA_sub, hA_card⟩, ?_, ?_⟩
        · intro i hi
          have hi_s : i ∈ s := hi.1
          rcases hc_mem i hi_s with hca_i | hct_i
          · exfalso; exact hi.2 ⟨hi_s, hi_s, hca_i⟩
          · exact hct_i
        · intro k hk
          rw [← hct k hk]
          refine Finset.card_bij (fun i _ ↦ ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) ?_ ?_ ?_
          · intro ⟨i, hi_sd⟩ hi_f
            rw [Finset.mem_filter] at hi_f
            exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hi_f.2⟩
          · intro i₁ _ i₂ _ h
            exact Subtype.ext (congrArg (Subtype.val : ↥s → ι) h)
          · intro ⟨i, hi_s⟩ hi_f
            rw [Finset.mem_filter] at hi_f
            have hnot_a : i ∉ s.filter (fun j ↦ ∃ hj, c j hj = a) := by
              rw [Finset.mem_filter]
              rintro ⟨_, hj, hcja⟩
              exact ha ((hcja.symm.trans hi_f.2) ▸ hk)
            exact ⟨⟨i, Finset.mem_sdiff.mpr ⟨hi_s, hnot_a⟩⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hi_f.2⟩, rfl⟩
      · intro c₁ _ c₂ _ h
        simp only [Sigma.mk.inj_iff] at h
        obtain ⟨hA_eq, hrest⟩ := h
        ext i hi
        by_cases hiA₁ : i ∈ s.filter (fun j ↦ ∃ hj, c₁ j hj = a)
        · have hiA₂ : i ∈ s.filter (fun j ↦ ∃ hj, c₂ j hj = a) := hA_eq ▸ hiA₁
          obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp hiA₁
          obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hiA₂
          exact h1.trans h2.symm
        · have h1 : i ∈ s \ s.filter (fun j ↦ ∃ hj, c₁ j hj = a) := Finset.mem_sdiff.mpr ⟨hi, hiA₁⟩
          have h2 : i ∈ s \ s.filter (fun j ↦ ∃ hj, c₂ j hj = a) := hA_eq ▸ h1
          let A₁ := s.filter (fun j ↦ ∃ hj, c₁ j hj = a)
          let A₂ := s.filter (fun j ↦ ∃ hj, c₂ j hj = a)
          have hA_eq' : A₁ = A₂ := hA_eq
          have hfn : ∀ {B : Finset ι} (hB : A₁ = B)
              (g : ∀ i ∈ s \ B, κ),
              (fun (i : ι) (hi : i ∈ s \ A₁) ↦ c₁ i (Finset.sdiff_subset hi)) ≍ g →
              ∀ (hi1 : i ∈ s \ A₁) (hiB : i ∈ s \ B),
              c₁ i (Finset.sdiff_subset hi1) = g i hiB := by
            intro B hB g hg hi1 hiB
            subst hB
            exact congrFun (congrFun (eq_of_heq hg) i) hi1
          exact hfn hA_eq' (fun i hi ↦ c₂ i (Finset.sdiff_subset hi)) hrest h1 h2
      · rintro ⟨A, g⟩ hAg
        simp only [G, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter,
          Finset.mem_pi] at hAg
        obtain ⟨⟨hA_sub, hA_card⟩, hg_mem, hg_card⟩ := hAg
        let c : ∀ i ∈ s, κ := fun i hi ↦
          if hia : i ∈ A then a else g i (Finset.mem_sdiff.mpr ⟨hi, hia⟩)
        refine ⟨c, ?_, ?_⟩
        · simp only [F, Finset.mem_filter, Finset.mem_pi, Finset.mem_insert]
          refine ⟨fun i hi ↦ ?_, fun k hk ↦ ?_⟩
          · dsimp only [c]
            split_ifs with hia
            · exact Or.inl rfl
            · exact Or.inr (hg_mem i (Finset.mem_sdiff.mpr ⟨hi, hia⟩))
          · rcases hk with rfl | hk
            · rw [← hA_card]
              refine Finset.card_bij (fun (i : ↥s) _ ↦ i.1) ?_ ?_ ?_
              · intro ⟨i, hi_s⟩ hi_f
                rw [Finset.mem_filter] at hi_f
                dsimp only [c] at hi_f
                split_ifs at hi_f with hia
                · exact hia
                · exfalso
                  have hk_t := hg_mem i (Finset.mem_sdiff.mpr ⟨hi_s, hia⟩)
                  exact ha (hi_f.2 ▸ hk_t)
              · intro i₁ _ i₂ _ h; exact Subtype.ext h
              · intro i hiA
                refine ⟨⟨i, hA_sub hiA⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩
                simp [c, hiA]
            · rw [← hg_card k hk]
              refine Finset.card_bij
                (fun (i : ↥s) hi_f ↦ ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, by
                  rw [Finset.mem_filter] at hi_f
                  intro hia
                  have hc_eq : c i.1 i.2 = a := by simp [c, hia]
                  exact ha ((hc_eq.symm.trans hi_f.2) ▸ hk)⟩⟩) ?_ ?_ ?_
              · intro ⟨i, hi_s⟩ hi_f
                rw [Finset.mem_filter] at hi_f
                refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
                have hia : i ∉ A := by
                  intro hia
                  have hc_eq : c i hi_s = a := by simp [c, hia]
                  exact ha ((hc_eq.symm.trans hi_f.2) ▸ hk)
                simpa [c, hia] using hi_f.2
              · intro i₁ _ i₂ _ h
                exact Subtype.ext (congrArg (Subtype.val : ↥(s \ A) → ι) h)
              · intro ⟨i, hi_sd⟩ hi_f
                rw [Finset.mem_filter] at hi_f
                have hsd := Finset.mem_sdiff.mp hi_sd
                refine ⟨⟨i, hsd.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩
                simpa [c, hsd.2] using hi_f.2
        · have hA_eq : (s.filter fun i ↦ ∃ hi, c i hi = a) = A := by
            ext i
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hi_s, _, hci⟩
              by_contra hia
              have hk_t := hg_mem i (Finset.mem_sdiff.mpr ⟨hi_s, hia⟩)
              dsimp only [c] at hci
              rw [dite_eq_right hia] at hci
              exact ha (hci ▸ hk_t)
            · intro hia
              exact ⟨hA_sub hia, hA_sub hia, by simp [c, hia]⟩
          refine Sigma.ext hA_eq ?_
          have h_rest : ∀ {B : Finset ι} (hB : B = A)
              (h_sub : ∀ i ∈ s \ B, i ∈ s),
              (fun i hi ↦ c i (h_sub i hi)) ≍ g := by
            intro B hB h_sub
            subst hB
            refine heq_of_eq (funext fun i ↦ funext fun hi ↦ ?_)
            have hia : i ∉ B := (Finset.mem_sdiff.mp hi).2
            simp [c, hia]
          exact h_rest hA_eq (fun i hi ↦ Finset.sdiff_subset hi)
    rw [hbij, Finset.card_sigma]
    have hinner : ∀ A ∈ s.powersetCard (ν a),
        (((s \ A).pi fun _ ↦ t).filter fun c ↦
          ∀ k ∈ t, ((s \ A).attach.filter fun i ↦ c i.1 i.2 = k).card = ν k).card =
        Nat.multinomial t ν :=
      fun A hA ↦ ih (s \ A) (hsum_t A hA)
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
    congr 1
    rw [← hsum']

private theorem card_fun_fiber_eq_multinomial {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ν : κ → ℕ) (hsum : ∑ k : κ, ν k = N) :
    ((Finset.univ : Finset (Fin N → κ)).filter fun c ↦
      ∀ k : κ, (Finset.univ.filter fun i : Fin N ↦ c i = k).card = ν k).card =
      Nat.multinomial (Finset.univ : Finset κ) ν := by
  have h1 := card_maps_fiber_eq_multinomial (Finset.univ : Finset (Fin N))
    (Finset.univ : Finset κ) ν (by simpa using hsum)
  rw [← h1]
  refine Finset.card_bij
    (fun c _ i _ ↦ c i)
    (fun c hc ↦ ?_)
    (fun c₁ _ c₂ _ h ↦ funext fun i ↦ congrFun (congrFun h i) (Finset.mem_univ i))
    (fun g hg ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp only [Finset.mem_filter, Finset.mem_pi, Finset.mem_univ, forall_true_left]
    refine ⟨fun _ ↦ trivial, fun k ↦ ?_⟩
    rw [← hc k]
    refine Finset.card_bij (fun (i : ↥(Finset.univ : Finset (Fin N))) _ ↦ i.1)
      (fun ⟨i, _⟩ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ ⟨⟨i, Finset.mem_univ i⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩)
  · simp only [Finset.mem_filter, Finset.mem_pi, Finset.mem_univ, forall_true_left] at hg
    refine ⟨fun i ↦ g i (Finset.mem_univ i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k ↦ ?_⟩,
      rfl⟩
    rw [← hg.2 k]
    refine Finset.card_bij
      (fun (i : Fin N) _ ↦ (⟨i, Finset.mem_univ i⟩ : ↥(Finset.univ : Finset (Fin N))))
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ⟨i, _⟩ hi ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩,
        rfl⟩)

private lemma integral_pi_finset_partition {N : ℕ} {X : Type*} [MeasurableSpace X]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (c : Fin N → κ) (ν : Fin N → Measure X)
    [∀ i, IsFiniteMeasure (ν i)]
    (g : ∀ k : κ, ({i : Fin N // c i = k} → X) → ℝ) :
    ∫ v : Fin N → X, (∏ k : κ, g k (fun i ↦ v i.1)) ∂(Measure.pi ν) =
      ∏ k : κ, ∫ y : ({i : Fin N // c i = k} → X), g k y
        ∂(Measure.pi fun i : {i : Fin N // c i = k} ↦ ν i.1) := by
  let T : Finset κ → Finset (Fin N) := fun s ↦ Finset.univ.filter fun i ↦ c i ∈ s
  have hmemT : ∀ {s : Finset κ} {k : κ} (hk : k ∈ s) (i : {i : Fin N // c i = k}),
      i.1 ∈ T s := fun hk i ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [i.2]; exact hk⟩
  have hrec : ∀ s : Finset κ,
      ∫ v : (↥(T s) → X),
        (∏ k ∈ s, if hk : k ∈ s then g k (fun i ↦ v ⟨i.1, hmemT hk i⟩) else 1)
          ∂(Measure.pi fun i : ↥(T s) ↦ ν i.1) =
        ∏ k ∈ s, ∫ y : ({i : Fin N // c i = k} → X), g k y
          ∂(Measure.pi fun i : {i : Fin N // c i = k} ↦ ν i.1) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.prod_empty, integral_const, smul_eq_mul, mul_one, measureReal_def,
        Measure.pi_univ]
      have : IsEmpty ↥(T ∅) := ⟨fun i ↦ by have hi := i.2; simp [T] at hi⟩
      rw [Fintype.prod_empty, ENNReal.toReal_one]
    | @insert a s ha ih =>
      have hdisj : Disjoint (T {a}) (T s) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at h1 h2
        exact ha (h1 ▸ h2)
      have hunion : T (insert a s) = T {a} ∪ T s := by
        ext i; simp [T]
      let e_eq : ↥(T {a} ∪ T s) ≃ ↥(T (insert a s)) :=
        ⟨fun i ↦ ⟨i.1, by rw [hunion]; exact i.2⟩,
         fun i ↦ ⟨i.1, by rw [← hunion]; exact i.2⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
      have hmp1 : MeasurePreserving
          (MeasurableEquiv.piCongrLeft (fun _ : ↥(T (insert a s)) ↦ X) e_eq)
          (Measure.pi fun i : ↥(T {a} ∪ T s) ↦ ν i.1)
          (Measure.pi fun i : ↥(T (insert a s)) ↦ ν i.1) :=
        measurePreserving_piCongrLeft (fun i : ↥(T (insert a s)) ↦ ν i.1) e_eq
      have hmp2 : MeasurePreserving
          (MeasurableEquiv.piFinsetUnion (fun _ : Fin N ↦ X) hdisj)
          ((Measure.pi fun i : ↥(T {a}) ↦ ν i.1).prod
            (Measure.pi fun i : ↥(T s) ↦ ν i.1))
          (Measure.pi fun i : ↥(T {a} ∪ T s) ↦ ν i.1) :=
        measurePreserving_piFinsetUnion (α := fun _ : Fin N ↦ X) hdisj ν
      rw [← hmp1.integral_comp', ← hmp2.integral_comp']
      have hprod : ∀ p : (↥(T {a}) → X) × (↥(T s) → X),
          (∏ k ∈ insert a s,
            if hk : k ∈ insert a s then
              g k (fun i ↦ (MeasurableEquiv.piCongrLeft (fun _ ↦ X) e_eq
                ((MeasurableEquiv.piFinsetUnion (fun _ : Fin N ↦ X) hdisj) p))
                ⟨i.1, hmemT hk i⟩)
            else 1) =
          g a (fun i ↦ p.1 ⟨i.1, hmemT (Finset.mem_singleton_self a) i⟩) *
          (∏ k ∈ s,
            if hk : k ∈ s then g k (fun i ↦ p.2 ⟨i.1, hmemT hk i⟩) else 1) := by
        intro p
        rw [Finset.prod_insert ha, dite_eq_left (Finset.mem_insert_self a s)]
        congr 1
        · congr 1
          ext i
          have hi1 : i.1 ∈ T {a} := hmemT (Finset.mem_singleton_self a) i
          have hi' : i.1 ∈ T {a} ∪ T s := Finset.mem_union_left _ hi1
          have he : (⟨i.1, hmemT (Finset.mem_insert_self a s) i⟩ : ↥(T (insert a s))) =
              e_eq ⟨i.1, hi'⟩ := rfl
          rw [he, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
          exact Equiv.piFinsetUnion_left (fun _ : Fin N ↦ X) hdisj hi1 hi'
        · refine Finset.prod_congr rfl fun k hk ↦ ?_
          rw [dite_eq_left (Finset.mem_insert_of_mem hk), dite_eq_left hk]
          congr 1
          ext i
          have hi2 : i.1 ∈ T s := hmemT hk i
          have hi' : i.1 ∈ T {a} ∪ T s := Finset.mem_union_right _ hi2
          have he : (⟨i.1, hmemT (Finset.mem_insert_of_mem hk) i⟩ : ↥(T (insert a s))) =
              e_eq ⟨i.1, hi'⟩ := rfl
          rw [he, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
          exact Equiv.piFinsetUnion_right (fun _ : Fin N ↦ X) hdisj hi2 hi'
      simp_rw [hprod]
      rw [integral_prod_mul
        (f := fun y : ↥(T {a}) → X ↦ g a fun i ↦ y ⟨i.1, hmemT (Finset.mem_singleton_self a) i⟩)
        (g := fun y : ↥(T s) → X ↦
          ∏ k ∈ s, if hk : k ∈ s then g k fun i ↦ y ⟨i.1, hmemT hk i⟩ else 1),
        ih, Finset.prod_insert ha]
      congr 1
      let ea : {i : Fin N // c i = a} ≃ ↥(T {a}) :=
        ⟨fun i ↦ ⟨i.1, hmemT (Finset.mem_singleton_self a) i⟩,
         fun i ↦ ⟨i.1, by simpa [T] using i.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      have hmpa := measurePreserving_piCongrLeft (fun i : ↥(T {a}) ↦ ν i.1) ea
      rw [← hmpa.integral_comp']
      congr 1
  let efull : ↥(T Finset.univ) ≃ Fin N :=
    ⟨fun i ↦ i.1, fun i ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hmpfull := measurePreserving_piCongrLeft ν efull
  rw [← hmpfull.integral_comp']
  have hfull_eq : ∀ v : ↥(T Finset.univ) → X,
      (∏ k : κ, g k (fun i ↦ ((MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ X) efull) v) i.1)) =
        ∏ k ∈ Finset.univ, if hk : k ∈ (Finset.univ : Finset κ) then
          g k (fun i ↦ v ⟨i.1, hmemT hk i⟩)
        else 1 := by
    intro v
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [dite_eq_left (Finset.mem_univ k)]
    congr 1
  simp_rw [hfull_eq]
  exact hrec Finset.univ

/-- Finite set of tuples `ν : κ → ℕ` summing to `N`. -/
def compositions (κ : Type*) [Fintype κ] [DecidableEq κ] (N : ℕ) : Finset (κ → ℕ) :=
  ((Finset.univ : Finset (κ → Fin (N + 1))).map
    ⟨fun ν k ↦ (ν k : ℕ), fun _ _ h ↦ funext fun k ↦ Fin.ext (congrFun h k)⟩).filter
    fun ν ↦ ∑ k : κ, ν k = N

@[simp]
theorem mem_compositions {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℕ} {ν : κ → ℕ} :
    ν ∈ compositions κ N ↔ ∑ k : κ, ν k = N := by
  simp only [compositions, Finset.mem_filter, Finset.mem_map, Finset.mem_univ,
    true_and, and_iff_right_iff_imp]
  intro hsum
  refine ⟨fun k ↦ ⟨ν k, Nat.lt_succ_of_le ?_⟩, rfl⟩
  calc
    ν k ≤ ∑ j : κ, ν j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
    _ = N := hsum

private lemma boltzmannKernel_eq_prod_fibers {N : ℕ} {X : Type*} {κ : Type*} [Fintype κ]
    [DecidableEq κ] (c : Fin N → κ) (S : κ → Set X) (d : X → X → ℝ) (β : ℝ)
    (hd_one : ∀ ⦃k₁ k₂⦄, k₁ ≠ k₂ → ∀ x ∈ S k₁, ∀ y ∈ S k₂, d x y = 1)
    {v : Fin N → X} (hv : ∀ i : Fin N, v i ∈ S (c i)) :
    boltzmannKernel d β v =
      ∏ k : κ, boltzmannKernel d β (fun i : Fin (Finset.univ.filter fun j : Fin N ↦ c j = k).card ↦
        v ((Finset.univ.filter fun j : Fin N ↦ c j = k).orderIsoOfFin rfl i).1) := by
  classical
  let e : ∀ k : κ, Fin (Finset.univ.filter fun j : Fin N ↦ c j = k).card ≃o
      {j : Fin N // j ∈ Finset.univ.filter fun j : Fin N ↦ c j = k} :=
    fun k ↦ (Finset.univ.filter fun j : Fin N ↦ c j = k).orderIsoOfFin rfl
  have h1 : boltzmannKernel d β v =
      ∏ p ∈ (finPairs N).filter fun p ↦ c p.1 = c p.2, (d (v p.2) (v p.1)) ^ β := by
    rw [boltzmannKernel,
      ← Finset.prod_filter_mul_prod_filter_not (finPairs N) (fun p ↦ c p.1 = c p.2)]
    suffices h : ∏ p ∈ (finPairs N).filter (fun p ↦ ¬ c p.1 = c p.2), (d (v p.2) (v p.1)) ^ β = 1 by
      rw [h, mul_one]
    refine Finset.prod_eq_one fun p hp ↦ ?_
    have hne : c p.2 ≠ c p.1 := Ne.symm (Finset.mem_filter.mp hp).2
    rw [hd_one hne (v p.2) (hv p.2) (v p.1) (hv p.1), Real.one_rpow]
  rw [h1]
  have hdisj_fib : (↑(Finset.univ : Finset κ) : Set κ).PairwiseDisjoint
      fun k ↦ (finPairs (Finset.univ.filter fun j : Fin N ↦ c j = k).card).map
        ⟨fun p ↦ ((e k p.1).1, (e k p.2).1), fun p q h ↦ by
          have hp1 := Subtype.ext (congrArg Prod.fst h)
          have hp2 := Subtype.ext (congrArg Prod.snd h)
          exact Prod.ext ((e k).toEquiv.injective hp1) ((e k).toEquiv.injective hp2)⟩ := by
    rintro k₁ - k₂ - hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_map] at hp1 hp2
    obtain ⟨q₁, _, rfl⟩ := hp1
    obtain ⟨q₂, _, hq⟩ := hp2
    have hm1 := (Finset.mem_filter.mp (e k₁ q₁.1).2).2
    have hm2 := (Finset.mem_filter.mp (e k₂ q₂.1).2).2
    have hq1 : ((e k₂) q₂.1).1 = ((e k₁) q₁.1).1 := congrArg Prod.fst hq
    rw [hq1] at hm2
    exact hne (hm1.symm.trans hm2)
  have hpart : (finPairs N).filter (fun p ↦ c p.1 = c p.2) =
      Finset.univ.biUnion fun k : κ ↦
        (finPairs (Finset.univ.filter fun j : Fin N ↦ c j = k).card).map
          ⟨fun p ↦ ((e k p.1).1, (e k p.2).1), fun p q h ↦ by
            have hp1 := Subtype.ext (congrArg Prod.fst h)
            have hp2 := Subtype.ext (congrArg Prod.snd h)
            exact Prod.ext ((e k).toEquiv.injective hp1) ((e k).toEquiv.injective hp2)⟩ := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, mem_finPairs, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_map]
    constructor
    · rintro ⟨hij, hcij⟩
      let k := c i
      have hi : i ∈ Finset.univ.filter fun j : Fin N ↦ c j = k :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hj : j ∈ Finset.univ.filter fun j : Fin N ↦ c j = k :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcij.symm⟩
      refine ⟨k, ((e k).symm ⟨i, hi⟩, (e k).symm ⟨j, hj⟩), ?_, Prod.ext ?_ ?_⟩
      · change (e k).symm ⟨i, hi⟩ < (e k).symm ⟨j, hj⟩
        exact (e k).symm.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr hij)
      · exact congrArg Subtype.val ((e k).apply_symm_apply ⟨i, hi⟩)
      · exact congrArg Subtype.val ((e k).apply_symm_apply ⟨j, hj⟩)
    · rintro ⟨k, p, hp, hp_eq⟩
      obtain ⟨h1_eq, h2_eq⟩ := Prod.mk.inj hp_eq
      have h1_lt : (e k p.1).1 < (e k p.2).1 :=
        Subtype.mk_lt_mk.mp ((e k).lt_iff_lt.mpr hp)
      have hc1 := (Finset.mem_filter.mp (e k p.1).2).2
      have hc2 := (Finset.mem_filter.mp (e k p.2).2).2
      rw [← h1_eq, ← h2_eq]
      exact ⟨h1_lt, hc1.trans hc2.symm⟩
  rw [hpart, Finset.prod_biUnion hdisj_fib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Finset.prod_map, boltzmannKernel]
  rfl

/-- **General sector-partition / multinomial Fubini factorization**: partitioning `X` into
measurable sectors `S k` across which the interaction kernel `d` equals `1` splits the
$N$-particle canonical integral into a sum over occupation tuples `ν ∈ compositions κ N` of
products of single-sector integrals. -/
theorem sectorPartition_integral_eq {N : ℕ} {X : Type*} [MeasurableSpace X]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (μ : Measure X) [IsFiniteMeasure μ]
    (S : κ → Set X) (hS_meas : ∀ k, MeasurableSet (S k))
    (hS_disj : Pairwise fun k₁ k₂ ↦ Disjoint (S k₁) (S k₂))
    (hS_cover : (⋃ k : κ, S k) = Set.univ)
    (d : X → X → ℝ) (β : ℝ)
    (hd_one : ∀ ⦃k₁ k₂⦄, k₁ ≠ k₂ → ∀ x ∈ S k₁, ∀ y ∈ S k₂, d x y = 1)
    (h_int : Integrable (boltzmannKernel d (N := N) β) (Measure.pi fun _ ↦ μ)) :
    (N ! : ℝ)⁻¹ * ∫ v : Fin N → X, boltzmannKernel d β v ∂(Measure.pi fun _ ↦ μ) =
      ∑ ν ∈ compositions κ N, ∏ k : κ,
        (((ν k)! : ℝ)⁻¹ *
          ∫ y : Fin (ν k) → X, boltzmannKernel d β y
            ∂(Measure.pi fun _ ↦ μ.restrict (S k))) := by
  classical
  let A : (Fin N → κ) → Set (Fin N → X) := fun c ↦ Set.univ.pi fun i ↦ S (c i)
  have hA_meas : ∀ c : Fin N → κ, MeasurableSet (A c) :=
    fun c ↦ MeasurableSet.univ_pi fun i ↦ hS_meas (c i)
  have hA_disj : (↑(Finset.univ : Finset (Fin N → κ)) : Set (Fin N → κ)).Pairwise
      (Function.onFun Disjoint A) := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro v hv1 hv2
    have hex : ∃ i : Fin N, c₁ i ≠ c₂ i := by
      by_contra h
      push Not at h
      exact hne (funext h)
    obtain ⟨i, hi⟩ := hex
    exact Set.disjoint_left.mp (hS_disj hi) (hv1 i (Set.mem_univ i)) (hv2 i (Set.mem_univ i))
  have hA_cover : (⋃ c ∈ (Finset.univ : Finset (Fin N → κ)), A c) = Set.univ := by
    ext v
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_univ, iff_true, A,
      Set.mem_pi]
    have hmem : ∀ i : Fin N, ∃ k : κ, v i ∈ S k := by
      intro i
      have hi : v i ∈ ⋃ k : κ, S k := by rw [hS_cover]; exact Set.mem_univ _
      exact Set.mem_iUnion.mp hi
    exact ⟨fun i ↦ Classical.choose (hmem i), fun i _ ↦ Classical.choose_spec (hmem i)⟩
  have hsplit : ∫ v : Fin N → X, boltzmannKernel d β v ∂(Measure.pi fun _ ↦ μ) =
      ∑ c : Fin N → κ, ∫ v : Fin N → X, boltzmannKernel d β v
        ∂((Measure.pi fun _ ↦ μ).restrict (A c)) := by
    rw [← setIntegral_univ, ← hA_cover, integral_biUnion_finset Finset.univ
      (fun c _ ↦ hA_meas c) hA_disj (fun c _ ↦ h_int.integrableOn)]
  rw [hsplit]
  have hterm : ∀ c : Fin N → κ,
      ∫ v : Fin N → X, boltzmannKernel d β v ∂((Measure.pi fun _ ↦ μ).restrict (A c)) =
        ∏ k : κ, ∫ y : Fin (Finset.univ.filter fun j : Fin N ↦ c j = k).card → X,
          boltzmannKernel d β y ∂(Measure.pi fun _ ↦ μ.restrict (S k)) := by
    intro c
    rw [show A c = Set.univ.pi (fun i ↦ S (c i)) from rfl, Measure.restrict_pi_pi]
    let e_fib : ∀ k : κ,
        Fin (Finset.univ.filter fun j : Fin N ↦ c j = k).card ≃ {i : Fin N // c i = k} :=
      fun k ↦ ((Finset.univ.filter fun j : Fin N ↦ c j = k).orderIsoOfFin rfl).toEquiv.trans
        ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
         fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
    let g : ∀ k : κ, ({i : Fin N // c i = k} → X) → ℝ :=
      fun k y ↦ boltzmannKernel d β (fun i ↦ y (e_fib k i))
    have hae : ∀ᵐ v : Fin N → X ∂(Measure.pi fun i ↦ μ.restrict (S (c i))),
        boltzmannKernel d β v = ∏ k : κ, g k (fun i ↦ v i.1) := by
      have hm_all : ∀ i : Fin N, ∀ᵐ v : Fin N → X
          ∂(Measure.pi fun j ↦ μ.restrict (S (c j))), v i ∈ S (c i) := by
        intro i
        rw [ae_iff]
        let R : Fin N → Set X := fun j ↦ if j = i then (S (c i))ᶜ else Set.univ
        have hsub : {v : Fin N → X | ¬ v i ∈ S (c i)} = Set.univ.pi R := by
          ext v
          simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, R]
          constructor
          · intro h j
            split_ifs with hj
            · subst hj; exact h
            · trivial
          · intro h
            simpa using h i
        rw [hsub, Measure.pi_pi]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [R, Measure.restrict_apply (hS_meas (c i)).compl]
      filter_upwards [ae_all_iff.mpr hm_all] with v hv
      exact boltzmannKernel_eq_prod_fibers c S d β hd_one hv
    rw [integral_congr_ae hae, integral_pi_finset_partition c (fun i ↦ μ.restrict (S (c i))) g]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hmpk := measurePreserving_piCongrLeft (fun _ : {i : Fin N // c i = k} ↦ μ.restrict (S k))
      (e_fib k)
    have hpi_eq : (Measure.pi fun i : {i : Fin N // c i = k} ↦ μ.restrict (S (c i.1))) =
        (Measure.pi fun _ : {i : Fin N // c i = k} ↦ μ.restrict (S k)) := by
      congr 1
      ext i
      rw [i.2]
    rw [hpi_eq, ← hmpk.integral_comp']
    congr 1
    ext y
    dsimp only [g]
    congr 1
    ext i
    rw [MeasurableEquiv.coe_piCongrLeft]
    exact Equiv.piCongrLeft_apply_apply (fun _ : {i : Fin N // c i = k} ↦ X) (e_fib k) y i
  simp_rw [hterm]
  let occ : (Fin N → κ) → (κ → ℕ) := fun c k ↦ (Finset.univ.filter fun j : Fin N ↦ c j = k).card
  have hmaps : ∀ c ∈ (Finset.univ : Finset (Fin N → κ)), occ c ∈ compositions κ N := by
    intro c _
    rw [mem_compositions]
    simpa [occ] using Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ c
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  have hν_sum : ∑ k : κ, ν k = N := mem_compositions.mp hν
  have hconst : ∀ c ∈ (Finset.univ : Finset (Fin N → κ)).filter (fun c ↦ occ c = ν),
      (∏ k : κ, ∫ y : Fin (occ c k) → X, boltzmannKernel d β y
        ∂(Measure.pi fun _ ↦ μ.restrict (S k))) =
      ∏ k : κ, ∫ y : Fin (ν k) → X, boltzmannKernel d β y
        ∂(Measure.pi fun _ ↦ μ.restrict (S k)) := by
    intro c hc
    rw [(Finset.mem_filter.mp hc).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ : Finset (Fin N → κ)).filter (fun c ↦ occ c = ν)).card =
      Nat.multinomial (Finset.univ : Finset κ) ν := by
    simpa [occ, funext_iff] using card_fun_fiber_eq_multinomial ν hν_sum
  rw [hcard, ← mul_assoc]
  have hspec : ((∏ k : κ, ((ν k)! : ℝ)) * (Nat.multinomial (Finset.univ : Finset κ) ν : ℝ)) =
      (N ! : ℝ) := by
    exact_mod_cast (Nat.multinomial_spec Finset.univ ν).trans (congrArg Nat.factorial hν_sum)
  have hprod_ne : (∏ k : κ, ((ν k)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (ν k))
  have hN_ne : (N ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hcoeff : (N ! : ℝ)⁻¹ * (Nat.multinomial (Finset.univ : Finset κ) ν : ℝ) =
      ∏ k : κ, (((ν k)! : ℝ)⁻¹) := by
    apply mul_left_cancel₀ hprod_ne
    calc
      (∏ k : κ, ((ν k)! : ℝ)) * ((N ! : ℝ)⁻¹ * (Nat.multinomial Finset.univ ν : ℝ))
          = (N ! : ℝ)⁻¹ * ((∏ k : κ, ((ν k)! : ℝ)) * (Nat.multinomial Finset.univ ν : ℝ)) := by
        ring
      _ = (N ! : ℝ)⁻¹ * (N ! : ℝ) := by rw [hspec]
      _ = 1 := inv_mul_cancel₀ hN_ne
      _ = (∏ k : κ, ((ν k)! : ℝ)) * ∏ k : κ, ((ν k)! : ℝ)⁻¹ := by
        rw [← Finset.prod_mul_distrib]
        exact (Finset.prod_eq_one fun k _ ↦
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (ν k)))).symm
  rw [hcoeff, ← Finset.prod_mul_distrib]

theorem canonicalPartition_sectorCylinder_eq {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    (o : V) [G.LocallyFinite] (hne : ∀ u : V, (hG.children o u).Nonempty) (v : V) (n : ℕ)
    (β : ℝ) :
    (n ! : ℝ)⁻¹ *
        ∫ y : Fin n → DescendantChain hG o, boltzmannKernel (treeDist hG o hne) β y
          ∂(Measure.pi fun _ ↦ (inheritanceMeasure hG o hne).restrict (sectorCylinder hG o v)) =
      (inheritanceMeasure hG o hne).real (sectorCylinder hG o v) ^
          ((n : ℝ) + β * (n.choose 2 : ℝ)) *
        canonicalPartition (isTree_subtreeGraph hG o v) (subtreeRoot hG o v)
          (subtreeChildren_nonempty hG o v hne) n β := by
  let μ := inheritanceMeasure hG o hne
  let μsub := inheritanceMeasure (isTree_subtreeGraph hG o v) (subtreeRoot hG o v)
    (subtreeChildren_nonempty hG o v hne)
  have hpos_real : 0 < μ.real (sectorCylinder hG o v) :=
    inheritanceMeasure_real_sectorCylinder_pos hG o hne v
  have hpos_enn : μ (sectorCylinder hG o v) ≠ 0 := by
    intro h0
    change 0 < (μ (sectorCylinder hG o v)).toReal at hpos_real
    simp [h0] at hpos_real
  have htop_enn : μ (sectorCylinder hG o v) ≠ ⊤ := measure_ne_top _ _
  have hrestr : μ.restrict (sectorCylinder hG o v) =
      μ (sectorCylinder hG o v) • μsub.map (subtreeChainEmb hG o v) := by
    rw [inheritanceMeasure_map_subtreeChainEmb hG o hne v, smul_smul,
      ENNReal.mul_inv_cancel hpos_enn htop_enn, one_smul]
  have hpi_restr : (Measure.pi fun _ : Fin n ↦ μ.restrict (sectorCylinder hG o v)) =
      (μ (sectorCylinder hG o v) ^ n) •
        (Measure.pi fun _ : Fin n ↦ μsub.map (subtreeChainEmb hG o v)) := by
    have hpi_inv : (Measure.pi fun _ : Fin n ↦ μsub.map (subtreeChainEmb hG o v)) =
        ((μ (sectorCylinder hG o v) ^ n)⁻¹ •
          (Measure.pi fun _ : Fin n ↦ μ.restrict (sectorCylinder hG o v))) := by
      refine Measure.pi_eq fun s _ ↦ ?_
      rw [smul_apply, smul_eq_mul, Measure.pi_pi]
      have hmul : ∀ i : Fin n, (μsub.map (subtreeChainEmb hG o v)) (s i) =
          (μ (sectorCylinder hG o v))⁻¹ * (μ.restrict (sectorCylinder hG o v)) (s i) := by
        intro i
        rw [hrestr, smul_apply, smul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel hpos_enn htop_enn, one_mul]
      simp_rw [hmul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
        ENNReal.inv_pow]
    rw [hpi_inv, smul_smul, ENNReal.mul_inv_cancel (pow_ne_zero n hpos_enn)
      (ENNReal.pow_ne_top htop_enn), one_smul]
  have hmap_pi : (Measure.pi fun _ : Fin n ↦ μsub).map (fun y i ↦ subtreeChainEmb hG o v (y i)) =
      Measure.pi fun _ : Fin n ↦ μsub.map (subtreeChainEmb hG o v) :=
    Measure.pi_map_pi fun _ ↦ (measurable_subtreeChainEmb hG o v).aemeasurable
  have hmap_meas : Measurable (fun y : Fin n → DescendantChain (isTree_subtreeGraph hG o v)
      (subtreeRoot hG o v) ↦ fun i ↦ subtreeChainEmb hG o v (y i)) :=
    Measurable.of_eval fun i ↦ (measurable_subtreeChainEmb hG o v).comp (measurable_pi_apply i)
  have hkern_meas : Measurable (boltzmannKernel (treeDist hG o hne) (N := n) β) :=
    measurable_boltzmannKernel (measurable_treeDist hG o hne) β
  rw [hpi_restr, integral_smul_measure, ← hmap_pi,
    integral_map hmap_meas.aemeasurable hkern_meas.aestronglyMeasurable]
  have hkern : ∀ y : Fin n → DescendantChain (isTree_subtreeGraph hG o v) (subtreeRoot hG o v),
      boltzmannKernel (treeDist hG o hne) β (fun i ↦ subtreeChainEmb hG o v (y i)) =
        (μ.real (sectorCylinder hG o v) ^ β) ^ (n.choose 2) *
          boltzmannKernel (treeDist (isTree_subtreeGraph hG o v) (subtreeRoot hG o v)
            (subtreeChildren_nonempty hG o v hne)) β y := by
    intro y
    rw [boltzmannKernel, boltzmannKernel]
    have hterm : ∀ p ∈ finPairs n,
        (treeDist hG o hne (subtreeChainEmb hG o v (y p.2))
          (subtreeChainEmb hG o v (y p.1))) ^ β =
        (μ.real (sectorCylinder hG o v)) ^ β *
          (treeDist (isTree_subtreeGraph hG o v) (subtreeRoot hG o v)
            (subtreeChildren_nonempty hG o v hne) (y p.2) (y p.1)) ^ β := by
      intro p _
      rw [treeDist_subtreeChainEmb hG o hne v (y p.2) (y p.1)]
      exact Real.mul_rpow hpos_real.le (treeDist_nonneg _ _ _ _ _)
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, card_finPairs]
  simp_rw [hkern, integral_const_mul, smul_eq_mul, ENNReal.toReal_pow]
  have hpow : μ.real (sectorCylinder hG o v) ^ n *
      (μ.real (sectorCylinder hG o v) ^ β) ^ (n.choose 2) =
      μ.real (sectorCylinder hG o v) ^ ((n : ℝ) + β * (n.choose 2 : ℝ)) := by
    rw [← Real.rpow_natCast (μ.real (sectorCylinder hG o v)) n,
      ← Real.rpow_natCast (μ.real (sectorCylinder hG o v) ^ β) (n.choose 2),
      ← Real.rpow_mul hpos_real.le, ← Real.rpow_add hpos_real]
  calc
    (n ! : ℝ)⁻¹ * (μ.real (sectorCylinder hG o v) ^ n *
        ((μ.real (sectorCylinder hG o v) ^ β) ^ (n.choose 2) *
          ∫ y, boltzmannKernel (treeDist (isTree_subtreeGraph hG o v) (subtreeRoot hG o v)
            (subtreeChildren_nonempty hG o v hne)) β y ∂(Measure.pi fun _ ↦ μsub)))
        = (μ.real (sectorCylinder hG o v) ^ n *
            (μ.real (sectorCylinder hG o v) ^ β) ^ (n.choose 2)) *
            ((n ! : ℝ)⁻¹ *
              ∫ y, boltzmannKernel (treeDist (isTree_subtreeGraph hG o v) (subtreeRoot hG o v)
                (subtreeChildren_nonempty hG o v hne)) β y ∂(Measure.pi fun _ ↦ μsub)) := by
      ring
    _ = (inheritanceMeasure hG o hne).real (sectorCylinder hG o v) ^
          ((n : ℝ) + β * (n.choose 2 : ℝ)) *
        canonicalPartition (isTree_subtreeGraph hG o v) (subtreeRoot hG o v)
          (subtreeChildren_nonempty hG o v hne) n β := by
      rw [hpow, canonicalPartition_def]

/-- Root-child sector factorization for `canonicalPartition` (`randomtree.tex:204–235`). -/
theorem canonicalPartition_children_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) [G.LocallyFinite] (hne : ∀ v : V, (hG.children o v).Nonempty)
    (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    canonicalPartition hG o hne N β =
      ∑ ν ∈ compositions (↥(hG.childrenFinset o o)) N,
        ∏ w : ↥(hG.childrenFinset o o),
          ((hG.childrenFinset o o).card : ℝ) ^ (-(ν w : ℝ) - β * ((ν w).choose 2 : ℝ)) *
            canonicalPartition (isTree_subtreeGraph hG o w.1) (subtreeRoot hG o w.1)
              (subtreeChildren_nonempty hG o w.1 hne) (ν w) β := by
  rw [canonicalPartition_def]
  have hdisj : Pairwise fun w₁ w₂ : ↥(hG.childrenFinset o o) ↦
      Disjoint (sectorCylinder hG o w₁.1) (sectorCylinder hG o w₂.1) := by
    intro w₁ w₂ hne_w
    exact disjoint_sectorCylinder_of_isChild_ne hG o
      ((hG.mem_childrenFinset_iff).mp w₁.2) ((hG.mem_childrenFinset_iff).mp w₂.2)
      (fun h ↦ hne_w (Subtype.ext h))
  have hcover : (⋃ w : ↥(hG.childrenFinset o o), sectorCylinder hG o w.1) = Set.univ := by
    rw [← sectorCylinder_root hG o, sectorCylinder_eq_biUnion_children hG o o]
    ext c
    simp [hG.mem_childrenFinset_iff]
  have hd_one : ∀ ⦃w₁ w₂ : ↥(hG.childrenFinset o o)⦄, w₁ ≠ w₂ →
      ∀ x ∈ sectorCylinder hG o w₁.1, ∀ y ∈ sectorCylinder hG o w₂.1,
      treeDist hG o hne x y = 1 := by
    intro w₁ w₂ hne_w x hx y hy
    exact treeDist_eq_one_of_child_ne hG o hne
      ((hG.mem_childrenFinset_iff).mp w₁.2) ((hG.mem_childrenFinset_iff).mp w₂.2)
      (fun h ↦ hne_w (Subtype.ext h)) hx hy
  have h_int : Integrable (boltzmannKernel (treeDist hG o hne) (N := N) β)
      (Measure.pi fun _ ↦ inheritanceMeasure hG o hne) :=
    integrable_boltzmannKernel (measurable_treeDist hG o hne)
      (treeDist_nonneg hG o hne) (treeDist_le_one hG o hne) hβ
  rw [sectorPartition_integral_eq (inheritanceMeasure hG o hne)
    (fun w : ↥(hG.childrenFinset o o) ↦ sectorCylinder hG o w.1)
    (fun w ↦ measurableSet_sectorCylinder hG o w.1) hdisj hcover
    (treeDist hG o hne) β hd_one h_int]
  refine Finset.sum_congr rfl fun ν _ ↦ Finset.prod_congr rfl fun w _ ↦ ?_
  rw [canonicalPartition_sectorCylinder_eq hG o hne w.1 (ν w) β]
  congr 1
  have hanc : strictAncestorFinset hG o w.1 = {o} := by
    rw [strictAncestorFinset_of_isChild hG o ((hG.mem_childrenFinset_iff).mp w.2),
      strictAncestorFinset_root]
    simp
  have hmeas_w : (inheritanceMeasure hG o hne).real (sectorCylinder hG o w.1) =
      ((hG.childrenFinset o o).card : ℝ)⁻¹ := by
    rw [inheritanceMeasure_real_sectorCylinder, hanc, Finset.prod_singleton]
  rw [hmeas_w, Real.inv_rpow (Nat.cast_nonneg _), ← Real.rpow_neg (Nat.cast_nonneg _), neg_add]
  ring_nf

end SectorPartition

end Papers.arxiv_2407_06433
