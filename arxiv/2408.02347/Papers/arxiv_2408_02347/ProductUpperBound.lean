module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Adar, Eldar Fischer, Amit Levi,
   "Improved Bounds for High-Dimensional Equivalence and Product Testing using Subcube Queries",
   arXiv:2408.02347, https://arxiv.org/abs/2408.02347. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02347.Defs
public import Papers.arxiv_2408_02347.Equivalence
public import Papers.arxiv_2408_02347.GeneralEquiv

import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Product Testing Upper Bounds (Section 7, Theorem 3.5, and Algorithm 4)

This file formalizes Section 7 and Appendix Algorithm 4 of `arXiv:2408.02347`:
* Observations 7.1, 7.2, and 7.3: reduction from product testing to equivalence testing against the
  product of marginals `∏_i μ|_i`, and single-query simulation of marginal prefix queries to
  `∏_i μ|_i` using unconditional (binary case) or subcube (general case) queries to `μ`.
* Theorem 3.5 (`th:ubnd-product`): `Õ((∑_i log₂ |Ω_i|) / ε²)` product tester over general finite
  alphabets using subcube queries (and exclusively prefix queries when `|Ω_i| = 2` for all `i`).
* Appendix Algorithm 4 (`alg:binary-productness-linearithmic`): explicit binary product tester
  using `O((n / ε²) log₂(2n / ε)³)` binary prefix queries.

## Main definitions

* `Papers.arxiv_2408_02347.singleCoordSubcube`: single-coordinate subcube query.
* `Papers.arxiv_2408_02347.generalProductTest`, `Papers.arxiv_2408_02347.generalProductBudget`:
  general-alphabet product tester (Theorem 3.5).
* `Papers.arxiv_2408_02347.binProductAlg4`, `Papers.arxiv_2408_02347.binProductAlg4Budget`:
  explicit Appendix Algorithm 4 (`alg:binary-productness-linearithmic`).

## Main results

* `Papers.arxiv_2408_02347.obs_far_from_product_implies_far_from_marginals`: Observation 7.1.
* `Papers.arxiv_2408_02347.obs_simulation_of_marginal_of_binary_product`: Observation 7.2.
* `Papers.arxiv_2408_02347.obs_simulation_of_marginal_of_product`: Observation 7.3.
* `Papers.arxiv_2408_02347.ubnd_product`: Theorem 3.5 (`th:ubnd-product`).
* `Papers.arxiv_2408_02347.binProductAlg4_correct`: correctness and complexity of Algorithm 4.
-/

public section

namespace Papers.arxiv_2408_02347

open Cslib

/-! ### Observations 7.1, 7.2, and 7.3 -/

/-- A product distribution equals the product of its own coordinate marginals (`main.tex:879`). -/
theorem marginalsProduct_eq_self_of_isProduct {n : ℕ} {Ω : Fin n → Type} [∀ i, Finite (Ω i)]
    {μ : PMF (∀ i : Fin n, Ω i)} (h : μ ∈ ProductProperty n Ω) :
    marginalsProduct μ = μ := by
  obtain ⟨μs, rfl⟩ := mem_productProperty_iff.mp h
  rw [marginalsProduct_eq_productDist, productDist_eq_pi, productDist_eq_pi]
  congr 1
  funext i
  rw [coordMarginal_eq_map, Cslib.Probability.PMF.pi_map_eval]

/-- **Observation 7.1** (`main.tex:861-863`): if `μ` is `ε`-far from every product distribution,
then in particular `μ` is `ε`-far from the product of its marginals `∏_i μ|_i`. -/
theorem obs_far_from_product_implies_far_from_marginals {n : ℕ} {Ω : Fin n → Type}
    [∀ i, Fintype (Ω i)] {μ : PMF (∀ i : Fin n, Ω i)} {ε : ℝ}
    (hfar : ∀ ν ∈ ProductProperty n Ω, ε < tvDist μ ν) :
    ε < tvDist μ (marginalsProduct μ) :=
  hfar (marginalsProduct μ) (mem_productProperty_iff.mpr ⟨fun i => coordMarginal μ i,
    marginalsProduct_eq_productDist μ⟩)

/-- Conditioning a product distribution `∏_i μ_i` on a product event `∏_i A_i` with positive
probability yields coordinate `k`-marginal equal to `μ_k |^{A_k}`. -/
private theorem coordMarginal_condDist_productDist {n : ℕ} {Ω : Fin n → Type} [∀ i, Finite (Ω i)]
    (μs : ∀ i : Fin n, PMF (Ω i)) (A : ∀ i : Fin n, Set (Ω i)) (k : Fin n)
    (hA : ∀ i, ∃ a ∈ A i, a ∈ (μs i).support)
    (hE : ∃ x ∈ {x : ∀ i, Ω i | ∀ i, x i ∈ A i}, x ∈ (productDist μs).support) :
    (condDist (productDist μs) {x : ∀ i, Ω i | ∀ i, x i ∈ A i} hE).map (· k) =
      condDist (μs k) (A k) (hA k) := by
  classical
  let _ : ∀ i, Fintype (Ω i) := fun i => Fintype.ofFinite (Ω i)
  let E : Set (∀ i, Ω i) := {x | ∀ i, x i ∈ A i}
  let Z : Fin n → ENNReal := fun i => ∑ b : Ω i, if b ∈ A i then μs i b else 0
  have hZ_ne0 : ∀ i, Z i ≠ 0 := by
    intro i h0
    obtain ⟨a, haA, has⟩ := hA i
    have hle : μs i a ≤ Z i := by
      have := Finset.single_le_sum (f := fun b : Ω i => if b ∈ A i then μs i b else 0)
        (fun _ _ => zero_le) (Finset.mem_univ a)
      simpa [haA] using this
    rw [h0, le_zero_iff] at hle
    exact (PMF.mem_support_iff _ _).mp has hle
  have hZ_neTop : ∀ i, Z i ≠ ⊤ := by
    intro i
    have hle : Z i ≤ ∑ b : Ω i, μs i b :=
      Finset.sum_le_sum fun b _ => by split_ifs <;> simp
    have h1 : ∑ b : Ω i, μs i b = 1 := by
      have hts := PMF.tsum_coe (μs i); rwa [tsum_fintype] at hts
    rw [h1] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hden : (∑' x : ∀ i, Ω i, if x ∈ E then (productDist μs) x else 0) = ∏ i : Fin n, Z i := by
    rw [tsum_fintype]
    calc ∑ x : ∀ i, Ω i, (if x ∈ E then (productDist μs) x else 0)
        = ∑ x : ∀ i, Ω i, ∏ i : Fin n, (if x i ∈ A i then μs i (x i) else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : ∀ i, x i ∈ A i
          · have hxE : x ∈ E := hx
            rw [ite_eq_left hxE, productDist_eq_pi, Cslib.Probability.PMF.pi_apply]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [ite_eq_left (hx i)]
          · have hxE : x ∉ E := hx
            rw [ite_eq_right hxE]
            push Not at hx
            obtain ⟨i₀, hi₀⟩ := hx
            symm
            exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)
      _ = ∏ i : Fin n, Z i := (Fintype.prod_sum (fun i b => if b ∈ A i then μs i b else 0)).symm
  let R : ENNReal := ∏ i ∈ Finset.univ.erase k, Z i
  have hR_ne0 : R ≠ 0 := by
    simp only [R, Finset.prod_ne_zero_iff]
    exact fun i _ => hZ_ne0 i
  have hR_neTop : R ≠ ⊤ := ENNReal.prod_ne_top fun i _ => hZ_neTop i
  have hden_split : (∏ i : Fin n, Z i) = Z k * R :=
    (Finset.mul_prod_erase Finset.univ Z (Finset.mem_univ k)).symm
  ext a
  rw [PMF.map_apply, condDist_eq_filter, condDist_eq_filter, PMF.filter_apply]
  have hnum : (∑' x : ∀ i, Ω i, if a = x k then (productDist μs).filter E hE x else 0) =
      (if a ∈ A k then μs k a else 0) * R * (Z k * R)⁻¹ := by
    simp_rw [PMF.filter_apply, Set.indicator_apply, hden, hden_split]
    have hpull : (∑' x : ∀ i, Ω i,
        if a = x k then (if x ∈ E then (productDist μs) x else 0) * (Z k * R)⁻¹ else 0) =
        (∑' x : ∀ i, Ω i, if a = x k ∧ x ∈ E then (productDist μs) x else 0) * (Z k * R)⁻¹ := by
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun x => ?_
      by_cases h1 : a = x k <;> by_cases h2 : x ∈ E <;> simp [h1, h2]
    rw [hpull]
    congr 1
    rw [tsum_fintype]
    let g : (i : Fin n) → Ω i → ENNReal := fun i b =>
      if h : i = k then (if b = h ▸ a ∧ b ∈ A i then μs i b else 0)
      else (if b ∈ A i then μs i b else 0)
    have hprod_g : ∀ x : ∀ i, Ω i,
        (if a = x k ∧ x ∈ E then (productDist μs) x else 0) = ∏ i : Fin n, g i (x i) := by
      intro x
      by_cases hx : a = x k ∧ ∀ i, x i ∈ A i
      · have hx' : a = x k ∧ x ∈ E := hx
        rw [ite_eq_left hx', productDist_eq_pi, Cslib.Probability.PMF.pi_apply]
        refine Finset.prod_congr rfl fun i _ => ?_
        dsimp only [g]
        have hxi : x i ∈ A i := hx.2 i
        by_cases hik : i = k
        · subst hik
          rw [dite_eq_left rfl, ite_eq_left ⟨hx.1.symm, hxi⟩]
        · rw [dite_eq_right hik, ite_eq_left hxi]
      · have hx' : ¬(a = x k ∧ x ∈ E) := hx
        rw [ite_eq_right hx']
        symm
        by_cases hak : a = x k
        · have hnotE : ¬∀ i, x i ∈ A i := fun hc => hx ⟨hak, hc⟩
          push Not at hnotE
          obtain ⟨i₀, hi₀⟩ := hnotE
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          dsimp only [g]
          by_cases hik : i₀ = k
          · subst hik; simp [hi₀]
          · rw [dite_eq_right hik, ite_eq_right hi₀]
        · refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
          dsimp only [g]
          have hne : x k ≠ a := Ne.symm hak
          simp [hne]
    calc ∑ x : ∀ i, Ω i, (if a = x k ∧ x ∈ E then (productDist μs) x else 0)
        = ∑ x : ∀ i, Ω i, ∏ i : Fin n, g i (x i) := Finset.sum_congr rfl fun x _ => hprod_g x
      _ = ∏ i : Fin n, ∑ b : Ω i, g i b := (Fintype.prod_sum g).symm
      _ = (∑ b : Ω k, g k b) * ∏ i ∈ Finset.univ.erase k, ∑ b : Ω i, g i b :=
          (Finset.mul_prod_erase Finset.univ (fun i => ∑ b : Ω i, g i b) (Finset.mem_univ k)).symm
      _ = (if a ∈ A k then μs k a else 0) * R := by
          congr 1
          · rw [Finset.sum_eq_single a]
            · simp [g]
            · intro b _ hba; simp [g, hba]
            · intro ha; exact absurd (Finset.mem_univ a) ha
          · refine Finset.prod_congr rfl fun i hi => ?_
            have hne : i ≠ k := (Finset.mem_erase.mp hi).1
            refine Finset.sum_congr rfl fun b _ => ?_
            simp [g, hne]
  rw [hnum, ENNReal.mul_inv (Or.inl (hZ_ne0 k)) (Or.inl (hZ_neTop k)),
    show (if a ∈ A k then μs k a else 0) * R * ((Z k)⁻¹ * R⁻¹) =
      (if a ∈ A k then μs k a else 0) * (Z k)⁻¹ * (R * R⁻¹) by ring,
    ENNReal.mul_inv_cancel hR_ne0 hR_neTop, mul_one]
  simp only [Set.indicator_apply, tsum_fintype, Z]

/-- Single-coordinate subcube query `(Ω_1, ..., Ω_{k-1}, A, Ω_{k+1}, ..., Ω_n)`. -/
def singleCoordSubcube {n : ℕ} {Ω : Fin n → Type} [∀ i, Fintype (Ω i)]
    (k : Fin n) (A : Finset (Ω k)) : SubcubeQuery Ω where
  sets i := if h : i = k then h ▸ A else Finset.univ

private theorem singleCoordSubcube_univ {n : ℕ} {Ω : Fin n → Type} [∀ i, Fintype (Ω i)]
    (k : Fin n) :
    singleCoordSubcube k (Finset.univ : Finset (Ω k)) = SubcubeQuery.unconditional Ω := by
  ext i a
  simp only [singleCoordSubcube, subcubeQuery_unconditional_sets]
  split_ifs with h
  · subst h; simp
  · rfl

private theorem singleCoordSubcube_mem_iff {n : ℕ} {Ω : Fin n → Type} [∀ i, Fintype (Ω i)]
    (k : Fin n) (A : Finset (Ω k)) (x : ∀ i, Ω i) :
    x ∈ subcubeEvent (singleCoordSubcube k A) ↔ x k ∈ (A : Set (Ω k)) := by
  simp only [mem_subcubeEvent_iff, singleCoordSubcube, Finset.mem_coe]
  constructor
  · intro h; simpa using h k
  · intro h i; split_ifs with hi
    · subst hi; exact h
    · exact Finset.mem_univ _

private theorem singleCoordSubcube_exists_iff {n : ℕ} {Ω : Fin n → Type} [∀ i, Fintype (Ω i)]
    (μ : PMF (∀ i : Fin n, Ω i)) (k : Fin n) (A : Finset (Ω k)) :
    (∃ x ∈ subcubeEvent (singleCoordSubcube k A), x ∈ μ.support) ↔
      (∃ a ∈ (A : Set (Ω k)), a ∈ (coordMarginal μ k).support) := by
  constructor
  · rintro ⟨x, hx, hxs⟩
    refine ⟨x k, (singleCoordSubcube_mem_iff k A x).mp hx, ?_⟩
    rw [coordMarginal_eq_map]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hxs, rfl⟩
  · rintro ⟨a, ha, has⟩
    rw [coordMarginal_eq_map] at has
    obtain ⟨x, hxs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp has
    exact ⟨x, (singleCoordSubcube_mem_iff k A x).mpr ha, hxs⟩

private theorem subcubeOracle_singleCoordSubcube_map_of_exists {n : ℕ} {Ω : Fin n → Type}
    [∀ i, Fintype (Ω i)] (μ : PMF (∀ i : Fin n, Ω i)) (k : Fin n) (A : Finset (Ω k))
    (hA : ∃ a ∈ (A : Set (Ω k)), a ∈ (coordMarginal μ k).support) :
    (subcubeOracle μ (singleCoordSubcube k A)).map (Option.map (· k)) =
      (condDist (coordMarginal μ k) (A : Set (Ω k)) hA).map some := by
  classical
  have hE : ∃ x ∈ subcubeEvent (singleCoordSubcube k A), x ∈ μ.support :=
    (singleCoordSubcube_exists_iff μ k A).mpr hA
  rw [subcubeOracle_of_exists μ _ hE, PMF.map_comp]
  have hcomp : Option.map (· k) ∘ (some : (∀ i, Ω i) → Option (∀ i, Ω i)) =
      some ∘ (· k) := rfl
  rw [hcomp, ← PMF.map_comp]
  congr 1
  ext a
  rw [PMF.map_apply, condDist_eq_filter, condDist_eq_filter, PMF.filter_apply]
  simp_rw [PMF.filter_apply, Set.indicator_apply, singleCoordSubcube_mem_iff]
  have hden : (∑' x : ∀ i, Ω i, if x k ∈ (A : Set (Ω k)) then μ x else 0) =
      ∑' b : Ω k, if b ∈ (A : Set (Ω k)) then (coordMarginal μ k) b else 0 := by
    have hm : μ.toOuterMeasure {x | x k ∈ (A : Set (Ω k))} =
        (coordMarginal μ k).toOuterMeasure (A : Set (Ω k)) := by
      rw [coordMarginal_eq_map, PMF.toOuterMeasure_map_apply]
      rfl
    simpa only [PMF.toOuterMeasure_apply, Set.indicator_apply, Set.mem_ofPred_eq] using hm
  rw [hden]
  have hpull : (∑' x : ∀ i, Ω i,
      if a = x k then (if x k ∈ (A : Set (Ω k)) then μ x else 0) *
        (∑' b : Ω k, if b ∈ (A : Set (Ω k)) then (coordMarginal μ k) b else 0)⁻¹ else 0) =
      (∑' x : ∀ i, Ω i, if a = x k ∧ x k ∈ (A : Set (Ω k)) then μ x else 0) *
        (∑' b : Ω k, if b ∈ (A : Set (Ω k)) then (coordMarginal μ k) b else 0)⁻¹ := by
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun x => ?_
    by_cases h1 : a = x k <;> by_cases h2 : x k ∈ (A : Set (Ω k)) <;> simp [h1, h2]
  rw [hpull]
  congr 1
  by_cases ha : a ∈ (A : Set (Ω k))
  · simp only [ha, ↓reduceIte, coordMarginal_eq_map, PMF.map_apply]
    refine tsum_congr fun x => ?_
    by_cases hax : a = x k
    · subst hax; simp [ha]
    · simp [hax]
  · simp only [ha, ↓reduceIte]
    rw [tsum_eq_zero_iff]
    intro x
    exact ite_eq_right fun ⟨hax, hxA⟩ => ha (hax ▸ hxA)

private theorem subcubeOracle_singleCoordSubcube_map_of_not_exists {n : ℕ} {Ω : Fin n → Type}
    [∀ i, Fintype (Ω i)] (μ : PMF (∀ i : Fin n, Ω i)) (k : Fin n) (A : Finset (Ω k))
    (hA : ¬∃ a ∈ (A : Set (Ω k)), a ∈ (coordMarginal μ k).support) :
    (subcubeOracle μ (singleCoordSubcube k A)).map (Option.map (· k)) = PMF.pure none := by
  have hE : ¬∃ x ∈ subcubeEvent (singleCoordSubcube k A), x ∈ μ.support :=
    fun hc => hA ((singleCoordSubcube_exists_iff μ k A).mp hc)
  rw [subcubeOracle_of_not_exists μ _ hE]
  simp [PMF.map]

/-- **Observation 7.2** (`obs:simulation-of-marginal-of-binary-product`, `main.tex:866-868`):
for any distribution `μ` over `{0, 1}^n` and any binary marginal prefix query `q` whose fixed
prefix bits occur with positive marginal probability in `μ`,
`binMargPrefixOracle (marginalsProduct μ) q` is simulated identically by 1 unconditional sample
from `μ` (projected to coordinate `q.idx`). -/
theorem obs_simulation_of_marginal_of_binary_product {n : ℕ} (μ : PMF (Fin n → Bool))
    (q : BinMargPrefixQuery n)
    (hpref : ∀ j : Fin q.idx.val,
      q.vals j ∈ (coordMarginal μ ⟨j.val, lt_trans j.isLt q.idx.isLt⟩).support) :
    binMargPrefixOracle (marginalsProduct μ) q =
      (binPrefixOracle μ (uncondBinPrefixQuery n)).map (Option.map (· q.idx)) := by
  classical
  let A : Fin n → Set Bool := fun j =>
    if h : j.val < q.idx.val then {q.vals ⟨j.val, h⟩} else Set.univ
  have hA : ∀ j : Fin n, ∃ b ∈ A j, b ∈ (coordMarginal μ j).support := by
    intro j
    dsimp only [A]
    split_ifs with hlt
    · exact ⟨q.vals ⟨j.val, hlt⟩, Set.mem_singleton _, hpref ⟨j.val, hlt⟩⟩
    · obtain ⟨b, hb⟩ := (coordMarginal μ j).support_nonempty
      exact ⟨b, Set.mem_univ _, hb⟩
  have hEv : binSubcubeEvent q.toMargSubcube.cond = {x : Fin n → Bool | ∀ j, x j ∈ A j} := by
    ext x
    simp only [mem_binSubcubeEvent_iff, binMargPrefixQuery_toMargSubcube_cond, Set.mem_ofPred_eq, A]
    constructor
    · intro h j
      split_ifs with hlt
      · exact Set.mem_singleton_iff.mpr (h j _ (by simp [hlt]))
      · exact Set.mem_univ _
    · intro h j b hj
      split_ifs at hj with hlt
      · injection hj with hval; rw [← hval]
        have hj' := h j
        simp only [hlt, ↓reduceDIte, Set.mem_singleton_iff] at hj'
        exact hj'
  have hE : ∃ x ∈ binSubcubeEvent q.toMargSubcube.cond, x ∈ (marginalsProduct μ).support := by
    rw [hEv]
    refine ⟨fun j => (hA j).choose, fun j => (hA j).choose_spec.1, ?_⟩
    rw [marginalsProduct_eq_productDist, productDist_eq_pi,
      Cslib.Probability.PMF.mem_support_pi_iff]
    exact fun j => (hA j).choose_spec.2
  have hE' : ∃ x ∈ {x : Fin n → Bool | ∀ j, x j ∈ A j},
      x ∈ (productDist (fun j => coordMarginal μ j)).support := by
    rw [← marginalsProduct_eq_productDist, ← hEv]
    exact hE
  rw [binMargPrefixOracle_eq_margSubcube, binMargSubcubeOracle_eq_map,
    binSubcubeOracle_of_exists (marginalsProduct μ) _ hE, PMF.map_comp,
    binMargPrefixQuery_toMargSubcube_idx]
  have hcond_eq : condDist (marginalsProduct μ) (binSubcubeEvent q.toMargSubcube.cond) hE =
      condDist (productDist (fun j => coordMarginal μ j)) {x | ∀ j, x j ∈ A j} hE' := by
    simp only [condDist_eq_filter, marginalsProduct_eq_productDist]
    congr 1
  have hcomp : Option.map (· q.idx) ∘ (some : (Fin n → Bool) → Option (Fin n → Bool)) =
      some ∘ (· q.idx) := rfl
  rw [hcond_eq, hcomp, ← PMF.map_comp,
    coordMarginal_condDist_productDist (fun j => coordMarginal μ j) A q.idx hA hE']
  have hAk : A q.idx = Set.univ := by simp [A]
  have hfilt_univ : condDist (coordMarginal μ q.idx) (A q.idx) (hA q.idx) =
      coordMarginal μ q.idx := by
    rw [condDist_eq_filter]
    exact Cslib.Probability.PMF.filter_eq_self_of_support_subset _ _ _
      (by rw [hAk]; exact Set.subset_univ _)
  rw [hfilt_univ, coordMarginal_eq_map, binPrefixOracle_uncond, PMF.map_comp, PMF.map_comp]
  rfl

/-- **Observation 7.3** (`obs:simulation-of-marginal-of-product`, `main.tex:872-874`):
for any distribution `μ` over `∏_i Ω_i` and any general-alphabet marginal prefix query `q` whose
fixed prefix elements occur with positive marginal probability in `μ`,
`margPrefixOracle (marginalsProduct μ) q` is simulated identically by 1 subcube query
`singleCoordSubcube q.idx q.condSet` to `μ` (projected to coordinate `q.idx`). -/
theorem obs_simulation_of_marginal_of_product {n : ℕ} {Ω : Fin n → Type} [∀ i, Fintype (Ω i)]
    (μ : PMF (∀ i : Fin n, Ω i)) (q : MargPrefixQuery Ω)
    (hpref : ∀ j : Fin q.idx.val,
      q.prefixVals j ∈ (coordMarginal μ ⟨j.val, lt_trans j.isLt q.idx.isLt⟩).support) :
    margPrefixOracle (marginalsProduct μ) q =
      (subcubeOracle μ (singleCoordSubcube q.idx q.condSet)).map (Option.map (· q.idx)) := by
  classical
  let A : ∀ j : Fin n, Set (Ω j) := fun j =>
    if hlt : j.val < q.idx.val then {q.prefixVals ⟨j.val, hlt⟩}
    else if heq : j = q.idx then heq ▸ (q.condSet : Set (Ω q.idx))
    else Set.univ
  have hEv : subcubeEvent q.toSubcube = {x : ∀ j, Ω j | ∀ j, x j ∈ A j} := by
    ext x
    simp only [mem_subcubeEvent_iff, Set.mem_ofPred_eq, A]
    refine forall_congr' fun j => ?_
    rcases lt_trichotomy j.val q.idx.val with hlt | heq | hgt
    · rw [prefixQuery_toSubcube_sets_lt q hlt]
      simp [hlt]
    · have hj : j = q.idx := Fin.ext heq
      subst hj
      rw [prefixQuery_toSubcube_sets_eq]
      simp
    · rw [prefixQuery_toSubcube_sets_gt q hgt]
      have h1 : ¬j.val < q.idx.val := by omega
      have h2 : j ≠ q.idx := fun hc => by subst hc; omega
      simp [h1, h2]
  by_cases hAk : ∃ a ∈ (q.condSet : Set (Ω q.idx)), a ∈ (coordMarginal μ q.idx).support
  · rw [subcubeOracle_singleCoordSubcube_map_of_exists μ q.idx q.condSet hAk]
    have hA : ∀ j : Fin n, ∃ a ∈ A j, a ∈ (coordMarginal μ j).support := by
      intro j
      dsimp only [A]
      split_ifs with hlt heq
      · exact ⟨q.prefixVals ⟨j.val, hlt⟩, Set.mem_singleton _, hpref ⟨j.val, hlt⟩⟩
      · subst heq; exact hAk
      · obtain ⟨a, ha⟩ := (coordMarginal μ j).support_nonempty
        exact ⟨a, Set.mem_univ _, ha⟩
    have hE : ∃ x ∈ subcubeEvent q.toSubcube, x ∈ (marginalsProduct μ).support := by
      rw [hEv]
      refine ⟨fun j => (hA j).choose, fun j => (hA j).choose_spec.1, ?_⟩
      rw [marginalsProduct_eq_productDist, productDist_eq_pi,
        Cslib.Probability.PMF.mem_support_pi_iff]
      exact fun j => (hA j).choose_spec.2
    have hE' : ∃ x ∈ {x : ∀ j, Ω j | ∀ j, x j ∈ A j},
        x ∈ (productDist (fun j => coordMarginal μ j)).support := by
      rw [← marginalsProduct_eq_productDist, ← hEv]
      exact hE
    rw [margPrefixOracle_eq_map, prefixOracle_eq_subcube,
      subcubeOracle_of_exists (marginalsProduct μ) _ hE, PMF.map_comp]
    have hcond_eq : condDist (marginalsProduct μ) (subcubeEvent q.toSubcube) hE =
        condDist (productDist (fun j => coordMarginal μ j)) {x | ∀ j, x j ∈ A j} hE' := by
      simp only [condDist_eq_filter, marginalsProduct_eq_productDist]
      congr 1
    have hcomp : Option.map (· q.idx) ∘ (some : (∀ i, Ω i) → Option (∀ i, Ω i)) =
        some ∘ (· q.idx) := rfl
    rw [hcond_eq, hcomp, ← PMF.map_comp,
      coordMarginal_condDist_productDist (fun j => coordMarginal μ j) A q.idx hA hE']
    congr 1
    simp only [condDist_eq_filter]
    congr 1
    simp [A]
  · rw [subcubeOracle_singleCoordSubcube_map_of_not_exists μ q.idx q.condSet hAk]
    have hE : ¬∃ x ∈ subcubeEvent q.toSubcube, x ∈ (marginalsProduct μ).support := by
      rintro ⟨x, hx, hxs⟩
      rw [marginalsProduct_eq_productDist, productDist_eq_pi,
        Cslib.Probability.PMF.mem_support_pi_iff] at hxs
      have hxk : x q.idx ∈ q.condSet := by
        have := (mem_subcubeEvent_iff _ _).mp hx q.idx
        rwa [prefixQuery_toSubcube_sets_eq] at this
      exact hAk ⟨x q.idx, hxk, hxs q.idx⟩
    rw [margPrefixOracle_eq_map, prefixOracle_eq_subcube,
      subcubeOracle_of_not_exists (marginalsProduct μ) _ hE]
    simp [PMF.map]

/-! ### Theorem 3.5 (`th:ubnd-product`): General-Alphabet Product Testing -/

/-- Handler simulating `binPrefixSpec M ⊕ₒ binMargPrefixSpec M` on
`(binaryForm Ω μ, binaryForm Ω (marginalsProduct μ))` using `subcubeSpec Ω` access to `μ`.
Every left query uses `pq.toSubcube` (`IsPrefixSubcubeQuery`), and every right query uses
`singleCoordSubcube p.1 (binPrefixCondSet Ω q.idx q.vals)` (which equals
`SubcubeQuery.unconditional Ω`, hence also satisfies `IsPrefixSubcubeQuery`, whenever
`∀ i, Fintype.card (Ω i) = 2`). -/
noncomputable def productTestHandler {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)] :
    (q : BinPrefixQuery (totalBitLen Ω) ⊕ BinMargPrefixQuery (totalBitLen Ω)) →
      ProbOracleComp (subcubeSpec Ω)
        ((binPrefixSpec (totalBitLen Ω) ⊕ₒ binMargPrefixSpec (totalBitLen Ω)) q)
  | .inl q =>
    simProg (fun pq => ProbOracleComp.query (spec := subcubeSpec Ω) pq.toSubcube)
      (simBinPrefixByGeneral Ω q)
  | .inr q =>
    let p := (coordBitEquiv Ω).symm q.idx
    do
      let res ← ProbOracleComp.query (spec := subcubeSpec Ω)
        (singleCoordSubcube p.1 (binPrefixCondSet Ω q.idx q.vals))
      pure (res.map fun x => encodeCoord Ω p.1 (x p.1) p.2)

/-- General-alphabet product tester (`th:ubnd-product`, `main.tex:266-268, 876-884`). -/
noncomputable def generalProductTest {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)] (ε : ℝ) :
    ProbOracleComp (subcubeSpec Ω) Bool :=
  simProg (productTestHandler Ω) (binEquivTest (totalBitLen Ω) ε)

/-- Worst-case query budget of `generalProductTest Ω ε`. -/
noncomputable def generalProductBudget {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)]
    (ε : ℝ) : ℕ :=
  binEquivBudget (totalBitLen Ω) ε

private theorem evalOracle_productTestHandler_inl {n : ℕ} (Ω : Fin n → Type)
    [∀ i, Fintype (Ω i)] (μ : PMF (∀ i : Fin n, Ω i)) (q : BinPrefixQuery (totalBitLen Ω)) :
    evalOracle (subcubeOracle μ) (productTestHandler Ω (.inl q)) =
      binPrefixOracle (binaryForm Ω μ) q := by
  simp only [productTestHandler, evalOracle_simProg, evalOracle_query]
  rw [evalOracle_congr (fun pq => (prefixOracle_eq_subcube μ pq).symm)]
  exact evalOracle_simBinPrefixByGeneral Ω μ q

private theorem evalOracle_productTestHandler_inr_of_support {n : ℕ} (Ω : Fin n → Type)
    [∀ i, Fintype (Ω i)] (μ : PMF (∀ i : Fin n, Ω i))
    (m : Fin (totalBitLen Ω)) (w : Fin (totalBitLen Ω) → Bool)
    (hw : w ∈ (binaryForm Ω μ).support) :
    evalOracle (subcubeOracle μ) (productTestHandler Ω (.inr (binMargPrefixQueryOf _ m w))) =
      binMargPrefixOracle (binaryForm Ω (marginalsProduct μ)) (binMargPrefixQueryOf _ m w) := by
  rw [binaryForm_eq_map] at hw
  obtain ⟨x, hxs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
  set q := binMargPrefixQueryOf (totalBitLen Ω) m (binaryEncode Ω x)
  set p := (coordBitEquiv Ω).symm m
  have hq_idx : q.idx = m := binMargPrefixQueryOf_idx _ m _
  have hpv : binPrefixPrefVals Ω q.idx q.vals =
      some (fun j : Fin ((coordBitEquiv Ω).symm q.idx).1.val =>
        x ⟨j.val, lt_trans j.isLt ((coordBitEquiv Ω).symm q.idx).1.isLt⟩) := by
    refine binPrefixPrefVals_of_match Ω q.idx q.vals x fun j r => ?_
    have hltm := coordBitEquiv_lt_val Ω q.idx
      ⟨j.val, lt_trans j.isLt ((coordBitEquiv Ω).symm q.idx).1.isLt⟩ r (Or.inl j.isLt)
    have hval : q.vals ⟨(coordBitEquiv Ω
        ⟨⟨j.val, lt_trans j.isLt ((coordBitEquiv Ω).symm q.idx).1.isLt⟩, r⟩).val, hltm⟩ =
        binaryEncode Ω x (coordBitEquiv Ω
          ⟨⟨j.val, lt_trans j.isLt ((coordBitEquiv Ω).symm q.idx).1.isLt⟩, r⟩) := by
      dsimp only [q]
      rw [binMargPrefixQueryOf_vals]
    rw [hval, binaryEncode_apply_block]
  let pq : PrefixQuery Ω :=
    { idx := ((coordBitEquiv Ω).symm q.idx).1
      prefixVals := fun j => x ⟨j.val, lt_trans j.isLt ((coordBitEquiv Ω).symm q.idx).1.isLt⟩
      condSet := binPrefixCondSet Ω q.idx q.vals }
  have hpref_supp : ∀ j : Fin pq.idx.val,
      pq.prefixVals j ∈ (coordMarginal μ ⟨j.val, lt_trans j.isLt pq.idx.isLt⟩).support := by
    intro j
    dsimp only [pq]
    rw [coordMarginal_eq_map]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hxs, rfl⟩
  rw [evalOracle_simBinMargPrefixByGeneral_of_some Ω (marginalsProduct μ) q _ hpv]
  simp only [productTestHandler, evalOracle_bind, evalOracle_query, evalOracle_pure]
  change (subcubeOracle μ (singleCoordSubcube pq.idx pq.condSet)).map
      (Option.map fun y => encodeCoord Ω ((coordBitEquiv Ω).symm q.idx).1
        (y ((coordBitEquiv Ω).symm q.idx).1) ((coordBitEquiv Ω).symm q.idx).2) =
    (margPrefixOracle (marginalsProduct μ) pq).map
      (Option.map fun a => encodeCoord Ω ((coordBitEquiv Ω).symm q.idx).1 a
        ((coordBitEquiv Ω).symm q.idx).2)
  rw [obs_simulation_of_marginal_of_product μ pq hpref_supp, PMF.map_comp]
  congr 1
  funext o
  cases o <;> rfl

/-- **Theorem 3.5** (`th:ubnd-product`, `main.tex:266-268, 876-884`):
for every finite product domain `∏_i Ω_i` and `ε > 0`, `generalProductTest Ω ε` is an `ε`-tester
for `ProductProperty n Ω` using `subcubeOracle`, with worst-case query complexity
`Õ((∑_i log₂ |Ω_i|) / ε²)`. Moreover, if `Fintype.card (Ω i) = 2` for every `i`, then every query
issued by `generalProductTest Ω ε` satisfies `IsPrefixSubcubeQuery`. -/
theorem ubnd_product {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)]
    {ε : ℝ} (hε : 0 < ε) :
    IsEpsTester (subcubeOracle (Ω := Ω)) (ProductProperty n Ω) ε (generalProductTest Ω ε) ∧
      (generalProductTest Ω ε).IsQueryBounded (generalProductBudget Ω ε) ∧
      (0 < n → (∀ i, 2 ≤ Fintype.card (Ω i)) → ε ≤ 1 →
        (generalProductBudget Ω ε : ℝ) ≤
          (40781958240 : ℝ) *
            (((∑ i : Fin n, Real.logb 2 (Fintype.card (Ω i) : ℝ)) / ε ^ 2) *
              Real.logb 2 (4 * (∑ i : Fin n, Real.logb 2 (Fintype.card (Ω i) : ℝ)) / ε) ^ 2)) ∧
      ((∀ i, Fintype.card (Ω i) = 2) →
        (generalProductTest Ω ε).QueriesSatisfy IsPrefixSubcubeQuery) := by
  have hbin := closeness_linearithmic (totalBitLen Ω) hε
  have hsim := simulation_of_binary_form Ω
  refine ⟨⟨?_, ?_⟩, ?_, fun hn hcard hε1 => binEquivBudget_le_sum_logb Ω hε hε1 hn hcard, ?_⟩
  · intro μ hprod
    unfold generalProductTest
    rw [acceptProb_eq_toReal, evalOracle_simProg]
    let Oμ : BinMargPrefixQuery (totalBitLen Ω) → PMF (Option Bool) :=
      fun q => evalOracle (subcubeOracle μ) (productTestHandler Ω (.inr q))
    have hfun : (fun q => evalOracle (subcubeOracle μ) (productTestHandler Ω q)) =
        OracleComp.sumHandler (binPrefixOracle (binaryForm Ω μ)) Oμ := by
      funext q
      cases q with
      | inl q => exact evalOracle_productTestHandler_inl Ω μ q
      | inr q => rfl
    rw [hfun, ← acceptProb_eq_toReal]
    have hagree : ∀ (m : Fin (totalBitLen Ω)) (w : Fin (totalBitLen Ω) → Bool),
        w ∈ (binaryForm Ω μ).support →
        Oμ (binMargPrefixQueryOf _ m w) =
          binMargPrefixOracle (binaryForm Ω (marginalsProduct μ)) (binMargPrefixQueryOf _ m w) :=
      fun m w hw => evalOracle_productTestHandler_inr_of_support Ω μ m w hw
    exact (binEquivTest_correct_of_supported_right (totalBitLen Ω) hε
      (binaryForm Ω μ) (binaryForm Ω (marginalsProduct μ)) Oμ hagree).1
      (congrArg (binaryForm Ω) (marginalsProduct_eq_self_of_isProduct hprod).symm)
  · intro μ hfar
    unfold generalProductTest
    rw [acceptProb_eq_toReal, evalOracle_simProg]
    let Oμ : BinMargPrefixQuery (totalBitLen Ω) → PMF (Option Bool) :=
      fun q => evalOracle (subcubeOracle μ) (productTestHandler Ω (.inr q))
    have hfun : (fun q => evalOracle (subcubeOracle μ) (productTestHandler Ω q)) =
        OracleComp.sumHandler (binPrefixOracle (binaryForm Ω μ)) Oμ := by
      funext q
      cases q with
      | inl q => exact evalOracle_productTestHandler_inl Ω μ q
      | inr q => rfl
    rw [hfun, ← acceptProb_eq_toReal]
    have hagree : ∀ (m : Fin (totalBitLen Ω)) (w : Fin (totalBitLen Ω) → Bool),
        w ∈ (binaryForm Ω μ).support →
        Oμ (binMargPrefixQueryOf _ m w) =
          binMargPrefixOracle (binaryForm Ω (marginalsProduct μ)) (binMargPrefixQueryOf _ m w) :=
      fun m w hw => evalOracle_productTestHandler_inr_of_support Ω μ m w hw
    have hfar_mp : ε < tvDist (binaryForm Ω μ) (binaryForm Ω (marginalsProduct μ)) := by
      rw [hsim.2.1 μ (marginalsProduct μ)]
      exact obs_far_from_product_implies_far_from_marginals hfar
    exact (binEquivTest_correct_of_supported_right (totalBitLen Ω) hε
      (binaryForm Ω μ) (binaryForm Ω (marginalsProduct μ)) Oμ hagree).2 hfar_mp
  · refine isQueryBounded_simProg hbin.2.1 fun q => ?_
    cases q with
    | inl q =>
      exact isQueryBounded_simProg (hsim.2.2.2.1 q).1
        fun pq => ProbOracleComp.IsQueryBounded.query (spec := subcubeSpec Ω) pq.toSubcube
    | inr q =>
      exact (ProbOracleComp.IsQueryBounded.query (spec := subcubeSpec Ω) _).bind fun _ => .pure _ 0
  · intro hbin2
    refine queriesSatisfy_simProg (fun q => ?_) _
    cases q with
    | inl q =>
      exact queriesSatisfy_simProg
        (fun pq => ProbOracleComp.QueriesSatisfy.query (isPrefixSubcubeQuery_of_prefixQuery pq)) _
    | inr q =>
      dsimp only [productTestHandler]
      set p := (coordBitEquiv Ω).symm q.idx
      have hw1 : coordWidth Ω p.1 = 1 := by
        rw [coordWidth_eq, hbin2 p.1]
        decide
      have hp2_0 : ((coordBitEquiv Ω).symm q.idx).2.val = 0 := by
        have hlt := ((coordBitEquiv Ω).symm q.idx).2.isLt
        have hw1' : coordWidth Ω ((coordBitEquiv Ω).symm q.idx).1 = 1 := hw1
        omega
      have hAuniv : binPrefixCondSet Ω q.idx q.vals = Finset.univ := by
        ext a
        simp only [mem_binPrefixCondSet_iff, Finset.mem_univ, iff_true]
        intro r hr
        omega
      have hqpref : IsPrefixSubcubeQuery
          (singleCoordSubcube p.1 (binPrefixCondSet Ω q.idx q.vals)) := by
        rw [hAuniv, singleCoordSubcube_univ]
        exact isPrefixSubcubeQuery_unconditional Ω
      exact (ProbOracleComp.QueriesSatisfy.query hqpref).bind fun _ =>
        OracleComp.QueriesSatisfy.pure _

/-! ### Explicit Appendix Algorithm 4 (`alg:binary-productness-linearithmic`) -/

/-- Handler simulating `binPrefixSpec n ⊕ₒ binMargPrefixSpec n` on `(μ, marginalsProduct μ)`
directly using binary prefix queries to `μ` (`main.tex:995, 1010`). -/
def binProductAlg4Handler (n : ℕ) :
    (q : BinPrefixQuery n ⊕ BinMargPrefixQuery n) →
      ProbOracleComp (binPrefixSpec n) ((binPrefixSpec n ⊕ₒ binMargPrefixSpec n) q)
  | .inl q => ProbOracleComp.query (spec := binPrefixSpec n) q
  | .inr q => do
    let res ← ProbOracleComp.query (spec := binPrefixSpec n) (uncondBinPrefixQuery n)
    pure (res.map (· q.idx))

/-- Explicit Appendix **Algorithm 4** (`alg:binary-productness-linearithmic`, `main.tex:997-1017`):
binary-alphabet product tester substituting the marginal oracle of `μ` into Algorithm 3
(`binEquivAlg3`), using the repaired threshold `ρ = ε² / (24 log₂(2n / ε))` (`main.tex:1009` prints
`log(ε / 2n)` instead of `log(2n / ε)`). -/
noncomputable def binProductAlg4 (n : ℕ) (ε : ℝ) : ProbOracleComp (binPrefixSpec n) Bool :=
  simProg (binProductAlg4Handler n) (binEquivAlg3 n ε)

/-- Worst-case query budget of `binProductAlg4 n ε`. -/
noncomputable def binProductAlg4Budget (n : ℕ) (ε : ℝ) : ℕ :=
  binEquivAlg3Budget n ε

/-- Correctness and `O((n / ε²) * log₂(2n / ε)³)` binary-prefix query complexity of Appendix
**Algorithm 4** (`alg:binary-productness-linearithmic`, `main.tex:997-1017`). -/
theorem binProductAlg4_correct (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    IsEpsTester (binPrefixOracle (n := n)) (ProductProperty n (fun _ => Bool))
        ε (binProductAlg4 n ε) ∧
      (binProductAlg4 n ε).IsQueryBounded (binProductAlg4Budget n ε) ∧
      (0 < n → ε ≤ 1 →
        (binProductAlg4Budget n ε : ℝ) ≤
          (7670229600 : ℝ) * (((n : ℝ) / ε ^ 2) * Real.logb 2 (2 * (n : ℝ) / ε) ^ 3)) := by
  have halg3 := binEquivAlg3_correct n hε
  have hagree_gen : ∀ (μ : PMF (Fin n → Bool)) (i : Fin n) (w : Fin n → Bool), w ∈ μ.support →
      evalOracle (binPrefixOracle μ) (binProductAlg4Handler n (.inr (binMargPrefixQueryOf n i w))) =
        binMargPrefixOracle (marginalsProduct μ) (binMargPrefixQueryOf n i w) := by
    intro μ i w hw
    have hpref : ∀ j : Fin (binMargPrefixQueryOf n i w).idx.val,
        (binMargPrefixQueryOf n i w).vals j ∈
          (coordMarginal μ
            ⟨j.val, lt_trans j.isLt (binMargPrefixQueryOf n i w).idx.isLt⟩).support := by
      intro j
      have hj : (binMargPrefixQueryOf n i w).vals j =
          w ⟨j.val, lt_trans j.isLt (binMargPrefixQueryOf n i w).idx.isLt⟩ := by
        rw [binMargPrefixQueryOf_vals]
      rw [hj, coordMarginal_eq_map]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨w, hw, rfl⟩
    rw [obs_simulation_of_marginal_of_binary_product μ _ hpref]
    simp only [binProductAlg4Handler, evalOracle_bind, evalOracle_query, evalOracle_pure]
    rfl
  refine ⟨⟨?_, ?_⟩, ?_, halg3.2.2⟩
  · intro μ hprod
    unfold binProductAlg4
    rw [acceptProb_eq_toReal, evalOracle_simProg]
    let Oμ : BinMargPrefixQuery n → PMF (Option Bool) :=
      fun q => evalOracle (binPrefixOracle μ) (binProductAlg4Handler n (.inr q))
    have hfun : (fun q => evalOracle (binPrefixOracle μ) (binProductAlg4Handler n q)) =
        OracleComp.sumHandler (binPrefixOracle μ) Oμ := by
      funext q
      cases q with
      | inl q => simp [binProductAlg4Handler]
      | inr q => rfl
    rw [hfun, ← acceptProb_eq_toReal]
    exact (binEquivAlg3_correct_of_supported_right n hε μ (marginalsProduct μ) Oμ
      (hagree_gen μ)).1 (marginalsProduct_eq_self_of_isProduct hprod).symm
  · intro μ hfar
    unfold binProductAlg4
    rw [acceptProb_eq_toReal, evalOracle_simProg]
    let Oμ : BinMargPrefixQuery n → PMF (Option Bool) :=
      fun q => evalOracle (binPrefixOracle μ) (binProductAlg4Handler n (.inr q))
    have hfun : (fun q => evalOracle (binPrefixOracle μ) (binProductAlg4Handler n q)) =
        OracleComp.sumHandler (binPrefixOracle μ) Oμ := by
      funext q
      cases q with
      | inl q => simp [binProductAlg4Handler]
      | inr q => rfl
    rw [hfun, ← acceptProb_eq_toReal]
    exact (binEquivAlg3_correct_of_supported_right n hε μ (marginalsProduct μ) Oμ
      (hagree_gen μ)).2 (obs_far_from_product_implies_far_from_marginals hfar)
  · refine isQueryBounded_simProg halg3.2.1 fun q => ?_
    cases q with
    | inl q => exact ProbOracleComp.IsQueryBounded.query _
    | inr q => exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

end Papers.arxiv_2408_02347
