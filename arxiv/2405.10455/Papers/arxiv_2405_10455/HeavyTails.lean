module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Calvillo, Luc Devroye, Gábor
   Lugosi, "Subtractive random forests with two choices", arXiv:2405.10455,
   https://arxiv.org/abs/2405.10455. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10455.ProbDefs

import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.DisjointBlocks
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Heavy-tail regime for two-choice subtractive random forests

Weak consistency of the leaf count `Λ_n` in configuration (iii) in the heavy-tailed regime
under the square-summability condition `∑_{n ≥ 0} r_n^2 < ∞` (which implies `E[min(Z, W)] = ∞`).

## Main declarations

* `r_bound`: upper bound `P(k ∈ T_n^Z) ≤ r_{n - k}` for all `k ≤ n`.
* `not_integrable_min_of_summable_rProb_sq`: `∑_{n ≥ 0} r_n^2 < ∞` implies `E[min(Z, W)] = ∞`.
* `weak_thm_Emin_eq_infty`: weak consistency `Λ_n → ∞` in probability when `∑_{n ≥ 0} r_n^2 < ∞`.

## Source correspondence

* Section 1.3 (`Surf2arXiv.tex:542-544`): statement of Theorem `weak thm Emin=infty`.
* Section 4.2 (`Surf2arXiv.tex:961-1022`): proof of Lemma `r-bound` (`\label{r-bound}`) and
  Theorem `weak thm Emin=infty` (`\label{weak thm Emin=infty}`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2405_10455

/-! ### Prefix-measurability and infinite-product independence helpers -/

private lemma measurableSet_of_prefix_one {N : ℕ} (p : (ℕ → ℕ) → Prop)
    (hp : ∀ x y : ℕ → ℕ, (∀ j ≤ N, x j = y j) → (p x ↔ p y)) :
    MeasurableSet {x : ℕ → ℕ | p x} := by
  classical
  have hm : Measurable (fun x : ℕ → ℕ => decide (p x)) :=
    measurable_of_prefix_k (c := 1) (N := N) (Z := fun _ => fun k (x : ℕ → ℕ) => x k)
      (f := fun f => decide (p (f 0)))
      (fun x y hxy => by simp [hp (x 0) (y 0) (fun j hj => hxy 0 j hj)])
      (fun _ k => measurable_pi_apply k)
  convert hm (measurableSet_singleton true) using 1
  ext x
  simp

private lemma infinitePi_indep_of_coord_sets {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {T₁ T₂ : Set ℕ} (hdisj : Disjoint T₁ T₂) {E F : Set (ℕ → ℕ)}
    (hE_meas : MeasurableSet E) (hF_meas : MeasurableSet F)
    (hE_dep : ∀ x y : ℕ → ℕ, (∀ j ∈ T₁, x j = y j) → (x ∈ E ↔ y ∈ E))
    (hF_dep : ∀ x y : ℕ → ℕ, (∀ j ∈ T₂, x j = y j) → (x ∈ F ↔ y ∈ F)) :
    (Measure.infinitePi fun _ : ℕ => μ) (E ∩ F) =
      (Measure.infinitePi fun _ : ℕ => μ) E * (Measure.infinitePi fun _ : ℕ => μ) F := by
  classical
  have hind := TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ => μ) hdisj
  let ext₁ : (T₁ → ℕ) → (ℕ → ℕ) := fun y j => if hj : j ∈ T₁ then y ⟨j, hj⟩ else 0
  let ext₂ : (T₂ → ℕ) → (ℕ → ℕ) := fun y j => if hj : j ∈ T₂ then y ⟨j, hj⟩ else 0
  have hext₁ : Measurable ext₁ := Measurable.of_eval fun j => by
    by_cases hj : j ∈ T₁
    · simp only [ext₁, hj, ↓reduceDIte]
      exact measurable_pi_apply (X := fun _ : T₁ => ℕ) ⟨j, hj⟩
    · simp only [ext₁, hj, ↓reduceDIte]
      exact measurable_const
  have hext₂ : Measurable ext₂ := Measurable.of_eval fun j => by
    by_cases hj : j ∈ T₂
    · simp only [ext₂, hj, ↓reduceDIte]
      exact measurable_pi_apply (X := fun _ : T₂ => ℕ) ⟨j, hj⟩
    · simp only [ext₂, hj, ↓reduceDIte]
      exact measurable_const
  have hpre₁ : (fun x : ℕ → ℕ => T₁.domRestrict x) ⁻¹' (ext₁ ⁻¹' E) = E := by
    ext x
    refine hE_dep (ext₁ (T₁.domRestrict x)) x fun j hj => ?_
    simp [ext₁, hj]
  have hpre₂ : (fun x : ℕ → ℕ => T₂.domRestrict x) ⁻¹' (ext₂ ⁻¹' F) = F := by
    ext x
    refine hF_dep (ext₂ (T₂.domRestrict x)) x fun j hj => ?_
    simp [ext₂, hj]
  have hmul := hind.measure_inter_preimage_eq_mul (ext₁ ⁻¹' E) (ext₂ ⁻¹' F)
    (hext₁ hE_meas) (hext₂ hF_meas)
  simpa only [hpre₁, hpre₂] using hmul

private lemma infinitePi_real_eval_eq {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (idx : ℕ) (S : Set ℕ) (hS : MeasurableSet S) :
    (Measure.infinitePi fun _ : ℕ => μ).real {x : ℕ → ℕ | x idx ∈ S} = μ.real S := by
  let P₀ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => μ
  have hmap : P₀.map (fun x : ℕ → ℕ => x idx) = μ :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ => μ) idx
  have hset : {x : ℕ → ℕ | x idx ∈ S} = (fun x : ℕ → ℕ => x idx) ⁻¹' S := rfl
  rw [measureReal_def, hset, ← Measure.map_apply (measurable_pi_apply idx) hS, hmap,
    measureReal_def]

private lemma infinitePi_real_eval_set_inter_eq {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {idx : ℕ} {S T : Set ℕ} (hdisj : Disjoint ({idx} : Set ℕ) T) (hS : MeasurableSet S)
    {Q : Set (ℕ → ℕ)} (hQ_meas : MeasurableSet Q)
    (hQ_dep : ∀ x y : ℕ → ℕ, (∀ j ∈ T, x j = y j) → (x ∈ Q ↔ y ∈ Q)) :
    (Measure.infinitePi fun _ : ℕ => μ).real ({x : ℕ → ℕ | x idx ∈ S} ∩ Q) =
      μ.real S * (Measure.infinitePi fun _ : ℕ => μ).real Q := by
  let P₀ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => μ
  have hE_meas : MeasurableSet {x : ℕ → ℕ | x idx ∈ S} :=
    (measurable_pi_apply (X := fun _ : ℕ => ℕ) idx) hS
  have hmul := infinitePi_indep_of_coord_sets (μ := μ) hdisj hE_meas hQ_meas
    (fun x y hxy => by simp [hxy idx (Set.mem_singleton idx)]) hQ_dep
  change P₀.real ({x : ℕ → ℕ | x idx ∈ S} ∩ Q) = μ.real S * P₀.real Q
  rw [measureReal_def, hmul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    infinitePi_real_eval_eq idx S hS]

private lemma infinitePi_ae_pos {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (idx : ℕ) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => μ), 1 ≤ x idx := by
  let P₀ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => μ
  change ∀ᵐ x ∂P₀, 1 ≤ x idx
  rw [ae_iff]
  have hset : {x : ℕ → ℕ | ¬1 ≤ x idx} = (fun x : ℕ → ℕ => x idx) ⁻¹' {0} := by
    ext x
    simp [Nat.one_le_iff_ne_zero]
  have hmap : P₀.map (fun x : ℕ → ℕ => x idx) = μ :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ => μ) idx
  rw [hset, ← Measure.map_apply (measurable_pi_apply idx) (measurableSet_singleton 0), hmap, h0]

private lemma infinitePi_real_partition_eval {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (idx n : ℕ) (T : ℕ → Set ℕ) (Q : ℕ → Set (ℕ → ℕ)) {E : Set (ℕ → ℕ)}
    (hE_ae : E =ᵐ[Measure.infinitePi fun _ : ℕ => μ]
      (⋃ i ∈ Finset.Icc 1 n, {x : ℕ → ℕ | x idx = i} ∩ Q i) ∪
      {x : ℕ → ℕ | n + 1 ≤ x idx})
    (hdisj_T : ∀ i ∈ Finset.Icc 1 n, Disjoint ({idx} : Set ℕ) (T i))
    (hQ_meas : ∀ i ∈ Finset.Icc 1 n, MeasurableSet (Q i))
    (hQ_dep : ∀ i ∈ Finset.Icc 1 n,
      ∀ x y : ℕ → ℕ, (∀ j ∈ T i, x j = y j) → (x ∈ Q i ↔ y ∈ Q i)) :
    (Measure.infinitePi fun _ : ℕ => μ).real E =
      (∑ i ∈ Finset.Icc 1 n,
        qProb μ i * (Measure.infinitePi fun _ : ℕ => μ).real (Q i)) + pProb μ (n + 1) := by
  let P₀ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => μ
  have hP₀_prob : IsProbabilityMeasure P₀ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => μ))
  let A : ℕ → Set (ℕ → ℕ) := fun i => {x : ℕ → ℕ | x idx = i} ∩ Q i
  let A_tail : Set (ℕ → ℕ) := {x : ℕ → ℕ | n + 1 ≤ x idx}
  have hmeasA : ∀ i ∈ Finset.Icc 1 n, MeasurableSet (A i) := fun i hi =>
    ((measurable_pi_apply (X := fun _ : ℕ => ℕ) idx) (measurableSet_singleton i)).inter
      (hQ_meas i hi)
  have hmeas_tail : MeasurableSet A_tail :=
    (measurable_pi_apply (X := fun _ : ℕ => ℕ) idx) measurableSet_Ici
  have hdisjA : (Finset.Icc 1 n : Set ℕ).PairwiseDisjoint A := fun i _ j _ hij =>
    Set.disjoint_left.2 fun x hxi hxj => hij (hxi.1.symm.trans hxj.1)
  have hdisj_tail : Disjoint (⋃ i ∈ Finset.Icc 1 n, A i) A_tail := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop, A] at hx1
    rcases hx1 with ⟨i, hi, hxi, -⟩
    rw [Finset.mem_Icc] at hi
    simp only [Set.mem_ofPred_eq, A_tail] at hx2
    omega
  rw [measureReal_congr hE_ae,
    measureReal_union hdisj_tail hmeas_tail (h₁ := measure_ne_top _ _) (h₂ := measure_ne_top _ _),
    measureReal_def, measure_biUnion_finset hdisjA hmeasA,
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [← measureReal_def]
    have hset_i : A i = {x : ℕ → ℕ | x idx ∈ ({i} : Set ℕ)} ∩ Q i := by ext x; simp [A]
    rw [hset_i, infinitePi_real_eval_set_inter_eq (hdisj_T i hi) (measurableSet_singleton i)
      (hQ_meas i hi) (hQ_dep i hi), ← qProb_def]
  · have hset_tail : A_tail = {x : ℕ → ℕ | x idx ∈ Set.Ici (n + 1)} := rfl
    rw [hset_tail, pProb_def]
    exact infinitePi_real_eval_eq idx (Set.Ici (n + 1)) measurableSet_Ici

/-! ### Lemma `r-bound` -/

private lemma infinitePi_nat_mem_zChain_eq {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {k n : ℕ} (hkn : k ≤ n) :
    (Measure.infinitePi fun _ : ℕ => μ).real {x : ℕ → ℕ | (k : ℤ) ∈ zChain x n} =
      rProb μ (n - k) := by
  let P₀ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => μ
  have heq : {x : ℕ → ℕ | (k : ℤ) ∈ zChain x n} =
      {x : ℕ → ℕ | (0 : ℤ) ∈ zChain (fun j => x (k + j)) ((n - k : ℕ) : ℤ)} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    exact nat_mem_zChain_iff_zero_mem_shift hkn
  change P₀.real {x : ℕ → ℕ | (k : ℤ) ∈ zChain x n} = rProb μ (n - k)
  rw [heq]
  have hZ : ∀ j : ℕ, Measurable fun x : ℕ → ℕ => x (k + j) := fun j =>
    measurable_pi_apply (k + j)
  have hind : iIndepFun (fun j (x : ℕ → ℕ) => x (k + j)) P₀ :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ => μ)).precomp
      (g := fun j => k + j) (fun a b hab => Nat.add_left_cancel hab)
  have hid : ∀ j : ℕ,
      IdentDistrib (fun x : ℕ → ℕ => x (k + j)) (fun x : ℕ → ℕ => x (k + 0)) P₀ P₀ :=
    fun j => Measure.identDistrib_eval_infinitePi μ (k + j) (k + 0)
  have hmap : P₀.map (fun x : ℕ → ℕ => x k) = μ :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ => μ) k
  have hr := rProb_eq_measureReal hZ hind hid (n - k)
  simp only [Nat.add_zero, hmap] at hr
  exact hr

private lemma mem_zChain_neg_of_mem_step {z : ℕ → ℕ} {i c n : ℕ}
    (hi : i ∈ Finset.Icc 1 n) (hmem : (i : ℤ) ∈ zChain z n) (hstep : z i = i + c) :
    (-(c : ℤ)) ∈ zChain z n := by
  refine zChain_subset_of_mem hmem ?_
  have hi1 : (1 : ℤ) ≤ i := by
    have := (Finset.mem_Icc.1 hi).1
    omega
  rw [zChain_pos z hi1, Finset.mem_insert]
  right
  have hzn : (i : ℤ).toNat = i := Int.toNat_natCast i
  rw [hzn, hstep]
  have hmax : max (1 : ℤ) ((i + c : ℕ) : ℤ) = ((i + c : ℕ) : ℤ) := by omega
  rw [hmax]
  have hle : (i : ℤ) - ((i + c : ℕ) : ℤ) ≤ 0 := by omega
  rw [zChain_le_zero z hle, Finset.mem_singleton]
  omega

private lemma mem_zChain_congr_Ioi {i n : ℕ} (hin : i ≤ n) {x y : ℕ → ℕ}
    (hxy : ∀ j ∈ Set.Ioi i, x j = y j) :
    (i : ℤ) ∈ zChain x n ↔ (i : ℤ) ∈ zChain y n := by
  rw [nat_mem_zChain_iff_zero_mem_shift hin, nat_mem_zChain_iff_zero_mem_shift hin]
  refine Iff.of_eq (congrArg ((0 : ℤ) ∈ ·) ?_)
  exact zChain_congr fun j hj1 _ => hxy (i + j) (Set.mem_Ioi.2 (by omega))

private lemma r_bound_infinitePi {μ : Measure ℕ} [IsProbabilityMeasure μ] (h0 : μ {0} = 0)
    {k : ℤ} {n : ℕ} (hkn : k ≤ n) :
    (Measure.infinitePi fun _ : ℕ => μ).real {x : ℕ → ℕ | k ∈ zChain x n} ≤
      rProb μ (n - k).toNat := by
  let P₀ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => μ
  change P₀.real {x : ℕ → ℕ | k ∈ zChain x n} ≤ rProb μ (n - k).toNat
  by_cases hk0 : 0 ≤ k
  · have hcast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
    have hle : k.toNat ≤ n := by omega
    have hdiff : (n - k).toNat = n - k.toNat := by omega
    rw [hdiff]
    conv_lhs => rw [← hcast, infinitePi_nat_mem_zChain_eq hle]
  · by_cases hn0 : n = 0
    · subst hn0
      have hset : {x : ℕ → ℕ | k ∈ zChain x (0 : ℕ)} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rw [Nat.cast_zero, zChain_le_zero x le_rfl, Finset.mem_singleton]
        omega
      rw [hset, measureReal_empty]
      exact rProb_nonneg μ _
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      let c : ℕ := (-k).toNat
      have hc1 : 1 ≤ c := by omega
      have hkc : k = -(c : ℤ) := by omega
      have hdiff : (n - k).toNat = n + c := by omega
      rw [hdiff, hkc]
      let B : ℕ → Set (ℕ → ℕ) := fun i => {x : ℕ → ℕ | (i : ℤ) ∈ zChain x n ∧ x i = i + c}
      have hunion : {x : ℕ → ℕ | -(c : ℤ) ∈ zChain x n} = ⋃ i ∈ Finset.Icc 1 n, B i := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, B]
        constructor
        · intro hx
          rw [neg_mem_zChain_iff hc1 hn1] at hx
          rcases hx with ⟨i, ⟨hi_mem, hi_chain, hi_step⟩, -⟩
          have hi1 : 1 ≤ i := (Finset.mem_Icc.1 hi_mem).1
          exact ⟨i, hi_mem, hi_chain, by omega⟩
        · rintro ⟨i, hi_mem, hi_chain, hi_eq⟩
          exact mem_zChain_neg_of_mem_step hi_mem hi_chain hi_eq
      have hdisj : (Finset.Icc 1 n : Set ℕ).PairwiseDisjoint B := by
        intro i hi j hj hij
        refine Set.disjoint_left.2 fun x hxi hxj => hij ?_
        have hneg : -(c : ℤ) ∈ zChain x n := mem_zChain_neg_of_mem_step hi hxi.1 hxi.2
        rw [neg_mem_zChain_iff hc1 hn1] at hneg
        rcases hneg with ⟨i₀, -, huniq⟩
        exact (huniq i ⟨hi, hxi.1, by rw [hxi.2]; omega⟩).trans
          (huniq j ⟨hj, hxj.1, by rw [hxj.2]; omega⟩).symm
      have hmeasB : ∀ i, MeasurableSet (B i) := fun i =>
        (measurableSet_zChain_mem i n).inter
          ((measurable_pi_apply (X := fun _ : ℕ => ℕ) i) (measurableSet_singleton (i + c)))
      have hprobB : ∀ i ∈ Finset.Icc 1 n,
          P₀.real (B i) = qProb μ (i + c) * rProb μ (n - i) := by
        intro i hi
        have hin : i ≤ n := (Finset.mem_Icc.1 hi).2
        have hdisj_idx : Disjoint ({i} : Set ℕ) (Set.Ioi i) := by
          simp only [Set.disjoint_left, Set.mem_singleton_iff, Set.mem_Ioi]; omega
        have hB_eq : B i =
            {x : ℕ → ℕ | x i ∈ ({i + c} : Set ℕ)} ∩ {x : ℕ → ℕ | (i : ℤ) ∈ zChain x n} := by
          ext x; simp [B, and_comm]
        rw [hB_eq, infinitePi_real_eval_set_inter_eq hdisj_idx (measurableSet_singleton (i + c))
          (measurableSet_zChain_mem i n) (fun x y hxy => mem_zChain_congr_Ioi hin hxy),
          infinitePi_nat_mem_zChain_eq hin, ← qProb_def]
      have hsum_eq : P₀.real {x : ℕ → ℕ | -(c : ℤ) ∈ zChain x n} =
          ∑ i ∈ Finset.Icc 1 n, qProb μ (i + c) * rProb μ (n - i) := by
        rw [hunion, measureReal_def, measure_biUnion_finset hdisj (fun i _ => hmeasB i),
          ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← measureReal_def]
        exact hprobB i hi
      rw [hsum_eq]
      have hshift : ∑ i ∈ Finset.Icc 1 n, qProb μ (i + c) * rProb μ (n - i) =
          ∑ j ∈ Finset.Icc (c + 1) (n + c), qProb μ j * rProb μ (n + c - j) := by
        refine Finset.sum_bij (fun i _ => i + c) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
        · intro i₁ _ i₂ _ h; omega
        · intro j hj; rw [Finset.mem_Icc] at hj
          exact ⟨j - c, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
        · intro i _
          have hsub : n + c - (i + c) = n - i := by omega
          rw [hsub]
      rw [hshift]
      calc
        ∑ j ∈ Finset.Icc (c + 1) (n + c), qProb μ j * rProb μ (n + c - j)
            ≤ ∑ j ∈ Finset.Icc 1 (n + c), qProb μ j * rProb μ (n + c - j) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ =>
                mul_nonneg (qProb_nonneg μ j) (rProb_nonneg μ _))
              intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
        _ = rProb μ (n + c) := by
              have hsucc : n + c = (n + c - 1) + 1 := by omega
              rw [hsucc, ← rProb_succ μ h0 (n + c - 1)]

/-- Bound on the probability that vertex `k : ℤ` belongs to the one-choice chain `T_n^Z`
(`Surf2arXiv.tex:967-969`, Lemma `r-bound`): `P(k ∈ T_n^Z) ≤ r_{n - k}` for `k ≤ n`. -/
theorem r_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℕ} (hZ : ∀ k, Measurable (Z k)) (hindep : iIndepFun Z P)
    (hid : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hpos : P.map (Z 0) {0} = 0)
    {k : ℤ} {n : ℕ} (hkn : k ≤ n) :
    P.real {ω | k ∈ zChain (fun j => Z j ω) n} ≤ rProb (P.map (Z 0)) (n - k).toNat := by
  let Φ : Ω → (ℕ → ℕ) := fun ω j => Z j ω
  have hΦ : Measurable Φ := measurable_pi_iff.2 hZ
  have hfun : (fun j => P.map (Z j)) = fun _ => P.map (Z 0) := funext fun j => (hid j).map_eq
  have hmap : P.map Φ = Measure.infinitePi (fun _ : ℕ => P.map (Z 0)) := by
    rw [hindep.map_fun_eq_infinitePi_map hZ, hfun]
  have hset : {ω | k ∈ zChain (fun j => Z j ω) n} = Φ ⁻¹' {x : ℕ → ℕ | k ∈ zChain x n} := rfl
  have hpre : P.real {ω | k ∈ zChain (fun j => Z j ω) n} =
      (Measure.infinitePi fun _ : ℕ => P.map (Z 0)).real {x : ℕ → ℕ | k ∈ zChain x n} := by
    rw [hset, measureReal_def, ← Measure.map_apply hΦ (measurableSet_zChain_mem k n), hmap,
      measureReal_def]
  rw [hpre]
  exact r_bound_infinitePi hpos hkn

/-! ### Deterministic stopped chains, block intervals, and separated subsets -/

private def zChainStop (S : Finset ℤ) (z : ℕ → ℕ) (n : ℤ) : Finset ℤ :=
  if h : n ≤ 0 ∨ n ∈ S then {n}
  else
    have hlt : (n - (stepPos z n : ℤ)).toNat < n.toNat := by
      have := stepPos_pos z n
      omega
    insert n (zChainStop S z (n - (stepPos z n : ℤ)))
termination_by n.toNat

private lemma zChainStop_def (S : Finset ℤ) (z : ℕ → ℕ) (n : ℤ) :
    zChainStop S z n =
      if n ≤ 0 ∨ n ∈ S then {n}
      else insert n (zChainStop S z (n - (stepPos z n : ℤ))) := by
  rw [zChainStop]
  split_ifs <;> rfl

private lemma zChainStop_inter_nonempty_iff (S : Finset ℤ) (z : ℕ → ℕ) (m : ℤ) :
    (zChainStop S z m ∩ S).Nonempty ↔ (zChain z m ∩ S).Nonempty := by
  induction hm : m.toNat using Nat.strong_induction_on generalizing m with
  | ind d ih =>
    by_cases hstop : m ≤ 0 ∨ m ∈ S
    · rw [zChainStop_def, ite_eq_left_iff.mpr (fun hn => False.elim (hn hstop))]
      rcases hstop with hle | hmem
      · rw [zChain_le_zero z hle]
      · constructor
        · intro _; exact ⟨m, Finset.mem_inter.2 ⟨self_mem_zChain z m, hmem⟩⟩
        · intro _; exact ⟨m, Finset.mem_inter.2 ⟨Finset.mem_singleton_self m, hmem⟩⟩
    · have hm1 : 1 ≤ m := by omega
      have hmS : m ∉ S := fun h => hstop (Or.inr h)
      rw [zChainStop_def, ite_eq_right_iff.mpr (fun hy => False.elim (hstop hy)),
        zChain_pos z hm1]
      have hstep : (stepPos z m : ℤ) = max (1 : ℤ) (z m.toNat : ℤ) := by
        rw [stepPos_def]; omega
      rw [hstep]
      have hlt : (m - max (1 : ℤ) (z m.toNat : ℤ)).toNat < d := by
        have := le_max_left 1 (z m.toNat); omega
      have ih_m := ih _ hlt (m - max (1 : ℤ) (z m.toNat : ℤ)) rfl
      constructor
      · rintro ⟨x, hx⟩
        rw [Finset.mem_inter, Finset.mem_insert] at hx
        rcases hx.1 with rfl | hx'
        · exact False.elim (hmS hx.2)
        · obtain ⟨y, hy⟩ := ih_m.mp ⟨x, Finset.mem_inter.2 ⟨hx', hx.2⟩⟩
          rw [Finset.mem_inter] at hy
          exact ⟨y, Finset.mem_inter.2 ⟨Finset.mem_insert_of_mem hy.1, hy.2⟩⟩
      · rintro ⟨x, hx⟩
        rw [Finset.mem_inter, Finset.mem_insert] at hx
        rcases hx.1 with rfl | hx'
        · exact False.elim (hmS hx.2)
        · obtain ⟨y, hy⟩ := ih_m.mpr ⟨x, Finset.mem_inter.2 ⟨hx', hx.2⟩⟩
          rw [Finset.mem_inter] at hy
          exact ⟨y, Finset.mem_inter.2 ⟨Finset.mem_insert_of_mem hy.1, hy.2⟩⟩

private lemma zChainStop_congr_outside {S : Finset ℤ} {z₁ z₂ : ℕ → ℕ} {m : ℤ}
    (h : ∀ j : ℕ, 1 ≤ j → (j : ℤ) ∉ S → z₁ j = z₂ j) :
    zChainStop S z₁ m = zChainStop S z₂ m := by
  induction hm : m.toNat using Nat.strong_induction_on generalizing m with
  | ind d ih =>
    conv_lhs => rw [zChainStop_def]
    conv_rhs => rw [zChainStop_def]
    split_ifs with hstop
    · rfl
    · have hm1 : 1 ≤ m := by omega
      have hmS : (m.toNat : ℤ) ∉ S := by
        have hcast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
        rw [hcast]
        exact fun hmem => hstop (Or.inr hmem)
      have hzm : z₁ m.toNat = z₂ m.toNat := h m.toNat (by omega) hmS
      have hstep : stepPos z₁ m = stepPos z₂ m := by simp [stepPos_def, hzm]
      rw [hstep]
      congr 1
      have h1 : 1 ≤ stepPos z₂ m := stepPos_pos z₂ m
      have hlt : (m - (stepPos z₂ m : ℤ)).toNat < d := by omega
      exact ih _ hlt rfl

private lemma zChainStop_congr_prefix {S : Finset ℤ} {z₁ z₂ : ℕ → ℕ} {m : ℤ}
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ m.toNat → z₁ j = z₂ j) :
    zChainStop S z₁ m = zChainStop S z₂ m := by
  induction hm : m.toNat using Nat.strong_induction_on generalizing m with
  | ind d ih =>
    conv_lhs => rw [zChainStop_def]
    conv_rhs => rw [zChainStop_def]
    split_ifs with hstop
    · rfl
    · have hm1 : 1 ≤ m := by omega
      have hzm : z₁ m.toNat = z₂ m.toNat := h m.toNat (by omega) (by omega)
      have hstep : stepPos z₁ m = stepPos z₂ m := by simp [stepPos_def, hzm]
      rw [hstep]
      congr 1
      have h1 : 1 ≤ stepPos z₂ m := stepPos_pos z₂ m
      have hlt : (m - (stepPos z₂ m : ℤ)).toNat < d := by omega
      exact ih _ hlt (fun j hj1 hj2 => h j hj1 (by omega)) rfl

private lemma zChain_congr_on_set {S : Finset ℤ} {z₁ z₂ : ℕ → ℕ} {r : ℤ}
    (hsub : zChain z₁ r ⊆ S) (h : ∀ j : ℕ, 1 ≤ j → (j : ℤ) ∈ S → z₁ j = z₂ j) :
    zChain z₁ r = zChain z₂ r := by
  induction hr : r.toNat using Nat.strong_induction_on generalizing r with
  | ind d ih =>
    by_cases hle : r ≤ 0
    · simp [hle]
    · have hrS : (r.toNat : ℤ) ∈ S := by
        have hcast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg (by omega)
        rw [hcast]
        exact hsub (self_mem_zChain z₁ r)
      have hzr : z₁ r.toNat = z₂ r.toNat := h r.toNat (by omega) hrS
      have hpos1 : zChain z₁ r = insert r (zChain z₁ (r - max (1 : ℤ) (z₂ r.toNat : ℤ))) := by
        rw [zChain_pos z₁ (by omega), hzr]
      rw [hpos1, zChain_pos z₂ (by omega)]
      congr 1
      have h1 : (1 : ℤ) ≤ max 1 (z₂ r.toNat : ℤ) := le_max_left 1 _
      have hlt : (r - max 1 (z₂ r.toNat : ℤ)).toNat < d := by omega
      have hsub' : zChain z₁ (r - max 1 (z₂ r.toNat : ℤ)) ⊆ S :=
        (hpos1 ▸ Finset.subset_insert r _).trans hsub
      exact ih _ hlt hsub' rfl

private def posChainCard (z : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((zChain z n).filter (fun k : ℤ => 1 ≤ k)).card

private lemma posChainCard_zero (z : ℕ → ℕ) : posChainCard z 0 = 0 := by
  simp [posChainCard]

private lemma one_le_posChainCard (z : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ posChainCard z n := by
  rw [posChainCard]
  exact Finset.card_pos.2 ⟨(n : ℤ), Finset.mem_filter.2 ⟨self_mem_zChain z n, by omega⟩⟩

private lemma posChainCard_succ_of_pos (z : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) (hz : 1 ≤ z n) :
    posChainCard z n = 1 + posChainCard z (n - z n) := by
  rw [posChainCard, posChainCard, zChain_pos_of_pos (by omega : (1 : ℤ) ≤ n) (by simp; omega)]
  have hcast : (n : ℤ).toNat = n := Int.toNat_natCast n
  rw [hcast]
  by_cases hle : n ≤ z n
  · have hneg : (n : ℤ) - (z n : ℤ) ≤ 0 := by omega
    have hsub0 : n - z n = 0 := by omega
    simp only [hsub0, Nat.cast_zero, zChain_le_zero z hneg, zChain_le_zero z le_rfl]
    have hf1 : ({((n : ℤ) - (z n : ℤ))} : Finset ℤ).filter (fun k => 1 ≤ k) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      omega
    have hf2 : ({(0 : ℤ)} : Finset ℤ).filter (fun k => 1 ≤ k) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      omega
    rw [Finset.filter_insert, ite_eq_left_iff.mpr (fun h => False.elim (h (by omega))), hf1, hf2]
    simp
  · have hpos' : ((n : ℤ) - (z n : ℤ)) = ((n - z n : ℕ) : ℤ) := by omega
    rw [hpos', Finset.filter_insert, ite_eq_left_iff.mpr (fun h => False.elim (h (by omega)))]
    have hnot : (n : ℤ) ∉ (zChain z ((n - z n : ℕ) : ℤ)).filter (fun k => 1 ≤ k) := by
      intro hmem
      have hle' := le_of_mem_zChain (Finset.mem_filter.1 hmem).1
      omega
    rw [Finset.card_insert_of_notMem hnot]
    omega

private lemma posChainCard_congr {z₁ z₂ : ℕ → ℕ} {n : ℕ}
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ n → z₁ j = z₂ j) :
    posChainCard z₁ n = posChainCard z₂ n := by
  simp only [posChainCard,
    zChain_congr (fun k hk1 hk2 => h k hk1 (hk2.trans_eq (Int.toNat_natCast n)))]

private def blockIntervals (w : ℕ) (z : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun k =>
    ∃ m ∈ zChain z n, ((k * w : ℕ) : ℤ) < m ∧ m ≤ (((k + 1) * w : ℕ) : ℤ)

private def intervalCount (w : ℕ) (z : ℕ → ℕ) (n : ℕ) : ℕ :=
  (blockIntervals w z n).card

private lemma blockIntervals_congr {w : ℕ} {z₁ z₂ : ℕ → ℕ} {n : ℕ}
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ n → z₁ j = z₂ j) :
    blockIntervals w z₁ n = blockIntervals w z₂ n := by
  simp only [blockIntervals,
    zChain_congr (fun k hk1 hk2 => h k hk1 (hk2.trans_eq (Int.toNat_natCast n)))]

private lemma posChainCard_le_intervalCount_mul {w : ℕ} (hw : 1 ≤ w) (z : ℕ → ℕ) (n : ℕ) :
    posChainCard z n ≤ intervalCount w z n * w := by
  have hsub : (zChain z n).filter (fun m : ℤ => 1 ≤ m) ⊆
      (blockIntervals w z n).biUnion
        (fun k => Finset.Ioc ((k * w : ℕ) : ℤ) (((k + 1) * w : ℕ) : ℤ)) := by
    intro m hm
    rw [Finset.mem_filter] at hm
    have hmn : m ≤ n := le_of_mem_zChain hm.1
    let k : ℕ := (m.toNat - 1) / w
    have hk_bounds : k * w < m.toNat ∧ m.toNat ≤ (k + 1) * w := by
      have hdiv : k * w + (m.toNat - 1) % w = m.toNat - 1 := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod (m.toNat - 1) w
      have hmod := Nat.mod_lt (m.toNat - 1) (by omega : 0 < w)
      have hsucc : (k + 1) * w = k * w + w := by ring
      omega
    have hk_lt : k < n := by
      have h1 : k ≤ k * w := Nat.le_mul_of_pos_right k hw
      omega
    refine Finset.mem_biUnion.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 hk_lt,
      ⟨m, hm.1, by omega, by omega⟩⟩, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩
  calc
    posChainCard z n ≤ ((blockIntervals w z n).biUnion
        (fun k => Finset.Ioc ((k * w : ℕ) : ℤ) (((k + 1) * w : ℕ) : ℤ))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ _k ∈ blockIntervals w z n, w := by
      refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun k _ => ?_)
      have hsucc : (k + 1) * w = k * w + w := by ring
      rw [Int.card_Ioc, hsucc]
      omega
    _ = intervalCount w z n * w := by
      rw [Finset.sum_const, smul_eq_mul, intervalCount]

private lemma posChainCard_lt_of_intervalCount_lt {w l : ℕ} (hw : 1 ≤ w)
    {z : ℕ → ℕ} {n : ℕ} (h : intervalCount w z n < 2 * l) :
    posChainCard z n < 2 * l * w :=
  (posChainCard_le_intervalCount_mul hw z n).trans_lt (Nat.mul_lt_mul_of_pos_right h hw)

private def pickInInterval (w : ℕ) (z : ℕ → ℕ) (n k : ℕ) : ℤ :=
  let F := (zChain z n).filter (fun m : ℤ => ((k * w : ℕ) : ℤ) < m ∧ m ≤ (((k + 1) * w : ℕ) : ℤ))
  if h : F.Nonempty then F.min' h else 0

private lemma pickInInterval_spec {w : ℕ} {z : ℕ → ℕ} {n k : ℕ}
    (hk : k ∈ blockIntervals w z n) :
    pickInInterval w z n k ∈ zChain z n ∧
      ((k * w : ℕ) : ℤ) < pickInInterval w z n k ∧
      pickInInterval w z n k ≤ (((k + 1) * w : ℕ) : ℤ) := by
  let F := (zChain z n).filter (fun m : ℤ => ((k * w : ℕ) : ℤ) < m ∧ m ≤ (((k + 1) * w : ℕ) : ℤ))
  have hne : F.Nonempty := by
    rw [blockIntervals, Finset.mem_filter] at hk
    rcases hk.2 with ⟨m, hm1, hm2, hm3⟩
    exact ⟨m, Finset.mem_filter.2 ⟨hm1, hm2, hm3⟩⟩
  have hmem : pickInInterval w z n k ∈ F := by
    change (if h : F.Nonempty then F.min' h else 0) ∈ F
    split_ifs
    exact Finset.min'_mem F hne
  rw [Finset.mem_filter] at hmem
  exact ⟨hmem.1, hmem.2.1, hmem.2.2⟩

private def chosenSet (w l : ℕ) (z : ℕ → ℕ) (n : ℕ) : Finset ℤ :=
  let F := blockIntervals w z n
  if h : 2 * l ≤ F.card then
    Finset.univ.image fun j : Fin l =>
      pickInInterval w z n (F.orderEmbOfFin rfl ⟨2 * j.1, by omega⟩)
  else ∅

private lemma chosenSet_properties {w l : ℕ} {z : ℕ → ℕ} {n : ℕ}
    (hcnt : 2 * l ≤ intervalCount w z n) :
    chosenSet w l z n ⊆ zChain z n ∧
    (chosenSet w l z n).card = l ∧
    (∀ a ∈ chosenSet w l z n, (1 : ℤ) ≤ a ∧ a ≤ n) ∧
    (∀ a ∈ chosenSet w l z n, ∀ b ∈ chosenSet w l z n, a ≠ b → (w : ℤ) ≤ |a - b|) := by
  let F := blockIntervals w z n
  have hF : 2 * l ≤ F.card := hcnt
  let e := F.orderEmbOfFin rfl
  let g : Fin l → ℤ := fun j => pickInInterval w z n (e ⟨2 * j.1, by omega⟩)
  have hch_eq : chosenSet w l z n = Finset.univ.image g := by
    change (if h : 2 * l ≤ F.card then Finset.univ.image _ else ∅) = Finset.univ.image g
    split_ifs
    rfl
  have hpick_mem : ∀ j : Fin l, e ⟨2 * j.1, by omega⟩ ∈ F := fun j =>
    Finset.orderEmbOfFin_mem F rfl ⟨2 * j.1, by omega⟩
  have hpick_lt : ∀ {j₁ j₂ : Fin l}, j₁ < j₂ → g j₁ + (w : ℤ) < g j₂ := by
    intro j₁ j₂ h12
    have h1 := (pickInInterval_spec (hpick_mem j₁)).2.2
    have h2 := (pickInInterval_spec (hpick_mem j₂)).2.1
    have hlt1 : e ⟨2 * j₁.1, by omega⟩ < e ⟨2 * j₁.1 + 1, by omega⟩ :=
      e.strictMono (Fin.mk_lt_mk.2 (by omega))
    have hlt2 : e ⟨2 * j₁.1 + 1, by omega⟩ < e ⟨2 * j₂.1, by omega⟩ :=
      e.strictMono (Fin.mk_lt_mk.2 (by omega))
    have hk2 : e ⟨2 * j₁.1, by omega⟩ + 2 ≤ e ⟨2 * j₂.1, by omega⟩ := by omega
    have hmul : (e ⟨2 * j₁.1, by omega⟩ + 1) * w + w ≤ e ⟨2 * j₂.1, by omega⟩ * w := by
      calc
        (e ⟨2 * j₁.1, by omega⟩ + 1) * w + w = (e ⟨2 * j₁.1, by omega⟩ + 2) * w := by ring
        _ ≤ e ⟨2 * j₂.1, by omega⟩ * w := Nat.mul_le_mul_right w hk2
    have hmulZ : (((e ⟨2 * j₁.1, by omega⟩ + 1) * w : ℕ) : ℤ) + (w : ℤ) ≤
        ((e ⟨2 * j₂.1, by omega⟩ * w : ℕ) : ℤ) := by
      exact_mod_cast hmul
    change pickInInterval w z n (e ⟨2 * j₁.1, by omega⟩) + (w : ℤ) <
      pickInInterval w z n (e ⟨2 * j₂.1, by omega⟩)
    omega
  have hinj : Function.Injective g := by
    intro j₁ j₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have := hpick_lt h12; omega
    · have := hpick_lt h21; omega
  have hsub : chosenSet w l z n ⊆ zChain z n := by
    rw [hch_eq]
    intro a ha
    rw [Finset.mem_image] at ha
    rcases ha with ⟨j, -, rfl⟩
    exact (pickInInterval_spec (hpick_mem j)).1
  have hcard : (chosenSet w l z n).card = l := by
    rw [hch_eq, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hpos_le : ∀ a ∈ chosenSet w l z n, (1 : ℤ) ≤ a ∧ a ≤ n := by
    rw [hch_eq]
    intro a ha
    rw [Finset.mem_image] at ha
    rcases ha with ⟨j, -, rfl⟩
    have hsp := pickInInterval_spec (hpick_mem j)
    dsimp only [g]
    exact ⟨by omega, le_of_mem_zChain hsp.1⟩
  have hsep : ∀ a ∈ chosenSet w l z n, ∀ b ∈ chosenSet w l z n, a ≠ b → (w : ℤ) ≤ |a - b| := by
    rw [hch_eq]
    intro a ha b hb hab
    rw [Finset.mem_image] at ha hb
    rcases ha with ⟨j₁, -, rfl⟩
    rcases hb with ⟨j₂, -, rfl⟩
    have hne : j₁ ≠ j₂ := fun h => hab (by rw [h])
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have := hpick_lt h12
      rw [abs_of_neg (by omega)]
      omega
    · have := hpick_lt h21
      rw [abs_of_pos (by omega)]
      omega
  exact ⟨hsub, hcard, hpos_le, hsep⟩

private lemma min'_zChain_le_zero (z : ℕ → ℕ) (a : ℤ) :
    (zChain z a).min' (zChain_nonempty z a) ≤ 0 := by
  by_contra hlt
  have hge1 : 1 ≤ (zChain z a).min' (zChain_nonempty z a) := by omega
  set v := (zChain z a).min' (zChain_nonempty z a)
  have hv_mem : v ∈ zChain z a := Finset.min'_mem _ _
  have hnext : v - max (1 : ℤ) (z v.toNat : ℤ) ∈ zChain z a := by
    refine zChain_subset_of_mem hv_mem ?_
    rw [zChain_pos z hge1, Finset.mem_insert]
    exact Or.inr (self_mem_zChain z _)
  have hle := Finset.min'_le _ _ hnext
  have h1 : (1 : ℤ) ≤ max 1 (z v.toNat : ℤ) := le_max_left 1 _
  omega

private lemma pigeonhole_collision_of_numLeaves_lt {w l n : ℕ} {z wSeq : ℕ → ℕ}
    (hcnt : 2 * l ≤ intervalCount w z n) (hleaves : numLeaves z wSeq n < l) :
    ∃ a ∈ chosenSet w l z n, ∃ b ∈ chosenSet w l z n,
      a < b ∧ (zChain wSeq a ∩ zChain wSeq b).Nonempty := by
  obtain ⟨hsub, hcard, -, -⟩ := chosenSet_properties hcnt
  let f : ℤ → ℤ := fun a => (zChain wSeq a).min' (zChain_nonempty wSeq a)
  have hmaps : Set.MapsTo f (chosenSet w l z n) (leafSet z wSeq n) := by
    intro a ha
    have ha_reach : a ∈ reachSet z wSeq n :=
      zChain_subset_reachSet_left z wSeq n (hsub ha)
    have hfa_mem : f a ∈ zChain wSeq a := Finset.min'_mem _ _
    have hfa_reach : f a ∈ reachSet z wSeq n :=
      reachSet_subset_of_mem ha_reach (zChain_subset_reachSet_right z wSeq a hfa_mem)
    exact mem_leafSet_iff.2 ⟨hfa_reach, min'_zChain_le_zero wSeq a⟩
  have hlt : (leafSet z wSeq n).card < (chosenSet w l z n).card := by
    rw [hcard, ← numLeaves_def]
    exact hleaves
  obtain ⟨a, ha, b, hb, hab, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have hinter : (zChain wSeq a ∩ zChain wSeq b).Nonempty := by
    refine ⟨f a, Finset.mem_inter.2 ⟨Finset.min'_mem _ _, ?_⟩⟩
    rw [heq]
    exact Finset.min'_mem _ _
  rcases lt_or_gt_of_ne hab with hlt_ab | hlt_ba
  · exact ⟨a, ha, b, hb, hlt_ab, hinter⟩
  · rw [Finset.inter_comm] at hinter
    exact ⟨b, hb, a, ha, hlt_ba, hinter⟩

/-! ### Probabilistic bounds for `I_n^w` and chain intersections -/

private lemma measurableSet_posChainCard_le (n m : ℕ) :
    MeasurableSet {x : ℕ → ℕ | posChainCard x n ≤ m} :=
  measurableSet_of_prefix_one (N := n) (fun x => posChainCard x n ≤ m) fun x y hxy => by
    rw [posChainCard_congr fun j _ hj2 => hxy j hj2]

private lemma measurableSet_intervalCount_lt (w l n : ℕ) :
    MeasurableSet {z : ℕ → ℕ | intervalCount w z n < 2 * l} :=
  measurableSet_of_prefix_one (N := n) (fun z => intervalCount w z n < 2 * l) fun x y hxy => by
    rw [intervalCount, intervalCount, blockIntervals_congr fun j _ hj2 => hxy j hj2]

private lemma measurableSet_sum_range_ge (n m : ℕ) :
    MeasurableSet {y : ℕ → ℕ | n ≤ ∑ j ∈ Finset.range m, y j} :=
  (Finset.measurable_sum _ fun j _ => measurable_pi_apply j) measurableSet_Ici

private lemma prob_posChainCard_le {μ : Measure ℕ} [IsProbabilityMeasure μ] (h0 : μ {0} = 0) :
    ∀ n m : ℕ,
      (Measure.infinitePi fun _ : ℕ => μ).real {x : ℕ → ℕ | posChainCard x n ≤ m} ≤
        (Measure.infinitePi fun _ : ℕ => μ).real {y : ℕ → ℕ | n ≤ ∑ j ∈ Finset.range m, y j} := by
  intro n m
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    let P₀ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => μ
    change P₀.real {x : ℕ → ℕ | posChainCard x n ≤ m} ≤
      P₀.real {y : ℕ → ℕ | n ≤ ∑ j ∈ Finset.range m, y j}
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · have huniv : {y : ℕ → ℕ | 0 ≤ ∑ j ∈ Finset.range m, y j} = Set.univ := by
        ext y; simp
      rw [huniv]
      simpa [measureReal_def] using
        (measureReal_le_one (μ := P₀) (s := {x | posChainCard x 0 ≤ m}))
    · cases m with
      | zero =>
        have hempty : {x : ℕ → ℕ | posChainCard x n ≤ 0} = ∅ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          exact one_le_posChainCard x hn1
        rw [hempty, measureReal_empty]
        exact measureReal_nonneg
      | succ m' =>
        have hL_ae : {x : ℕ → ℕ | posChainCard x n ≤ m' + 1} =ᵐ[P₀]
            (⋃ i ∈ Finset.Icc 1 n,
              {x : ℕ → ℕ | x n = i} ∩ {x : ℕ → ℕ | posChainCard x (n - i) ≤ m'}) ∪
            {x : ℕ → ℕ | n + 1 ≤ x n} := by
          filter_upwards [infinitePi_ae_pos h0 n] with x hx
          simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
            exists_prop]
          rw [posChainCard_succ_of_pos x hn1 hx]
          by_cases hxn : x n ≤ n
          · have hor : ¬n + 1 ≤ x n := by omega
            simp only [hor, or_false]
            exact ⟨fun hle => ⟨x n, Finset.mem_Icc.2 ⟨hx, hxn⟩, rfl, by omega⟩,
              fun ⟨i, _, hxi, hi⟩ => by rw [hxi]; omega⟩
          · have hxn' : n + 1 ≤ x n := by omega
            simp [hxn', show n - x n = 0 by omega, posChainCard_zero]
        have hL_eq := infinitePi_real_partition_eval (μ := μ) n n (fun _ => Set.Iio n)
          (fun i => {x : ℕ → ℕ | posChainCard x (n - i) ≤ m'}) hL_ae
          (fun _ _ => by simp only [Set.disjoint_left, Set.mem_singleton_iff, Set.mem_Iio]; omega)
          (fun i _ => measurableSet_posChainCard_le (n - i) m')
          fun i hi x y hxy => by
            have hi1 : 1 ≤ i := (Finset.mem_Icc.1 hi).1
            simp only [Set.mem_ofPred_eq]
            exact Iff.of_eq (congrArg (· ≤ m')
              (posChainCard_congr fun j _ hj => hxy j (Set.mem_Iio.2 (by omega))))
        have hR_ae : {y : ℕ → ℕ | n ≤ ∑ j ∈ Finset.range (m' + 1), y j} =ᵐ[P₀]
            (⋃ i ∈ Finset.Icc 1 n,
              {y : ℕ → ℕ | y 0 = i} ∩ {y : ℕ → ℕ | n - i ≤ ∑ j ∈ Finset.range m', y (j + 1)}) ∪
            {y : ℕ → ℕ | n + 1 ≤ y 0} := by
          filter_upwards [infinitePi_ae_pos h0 0] with y hy
          simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
            exists_prop]
          rw [Finset.sum_range_succ']
          by_cases hy0 : y 0 ≤ n
          · have hor : ¬n + 1 ≤ y 0 := by omega
            simp only [hor, or_false]
            exact ⟨fun hle => ⟨y 0, Finset.mem_Icc.2 ⟨hy, hy0⟩, rfl, by omega⟩,
              fun ⟨i, _, hyi, hi⟩ => by rw [hyi]; omega⟩
          · have hy0' : n + 1 ≤ y 0 := by omega
            simp only [hy0', or_true, iff_true]
            omega
        have hR_eq := infinitePi_real_partition_eval (μ := μ) 0 n (fun _ => Set.Ioi 0)
          (fun i => {y : ℕ → ℕ | n - i ≤ ∑ j ∈ Finset.range m', y (j + 1)}) hR_ae
          (fun _ _ => by simp only [Set.disjoint_left, Set.mem_singleton_iff, Set.mem_Ioi]; omega)
          (fun _ _ => measurableSet_le measurable_const
            (Finset.measurable_sum _ fun j _ => measurable_pi_apply (j + 1)))
          fun _ _ x y hxy => by
            simp only [Set.mem_ofPred_eq]
            have hsum : ∑ j ∈ Finset.range m', x (j + 1) =
                ∑ j ∈ Finset.range m', y (j + 1) :=
              Finset.sum_congr rfl fun j _ => hxy (j + 1) (Set.mem_Ioi.2 (Nat.succ_pos j))
            rw [hsum]
        have hshift_eq : ∀ i : ℕ,
            P₀.real {y : ℕ → ℕ | n - i ≤ ∑ j ∈ Finset.range m', y (j + 1)} =
              P₀.real {y : ℕ → ℕ | n - i ≤ ∑ j ∈ Finset.range m', y j} := fun i => by
          have hmap : P₀.map (fun y : ℕ → ℕ => fun j => y (j + 1)) = P₀ :=
            Measure.map_infinitePi_infinitePi_of_inj (f := Nat.succ) Nat.succ_injective
          have hset : {y : ℕ → ℕ | n - i ≤ ∑ j ∈ Finset.range m', y (j + 1)} =
              (fun y : ℕ → ℕ => fun j => y (j + 1)) ⁻¹'
                {y : ℕ → ℕ | n - i ≤ ∑ j ∈ Finset.range m', y j} := rfl
          rw [hset, measureReal_def, ← Measure.map_apply
            (Measurable.of_eval fun j => measurable_pi_apply (j + 1))
            (measurableSet_sum_range_ge (n - i) m'), hmap, measureReal_def]
        rw [hL_eq, hR_eq]
        refine add_le_add (Finset.sum_le_sum fun i hi => ?_) le_rfl
        have hi1 : 1 ≤ i := (Finset.mem_Icc.1 hi).1
        rw [hshift_eq i]
        exact mul_le_mul_of_nonneg_left (ih (n - i) (by omega) m') (qProb_nonneg μ i)

private lemma tendsto_prob_intervalCount_lt {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) {w l : ℕ} (hw : 1 ≤ w) :
    Tendsto (fun n : ℕ =>
      (Measure.infinitePi fun _ : ℕ => μ).real {z : ℕ → ℕ | intervalCount w z n < 2 * l})
      atTop (𝓝 0) := by
  let P₀ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => μ
  let M : ℕ := 2 * l * w
  have hinter : (⋂ n : ℕ, {y : ℕ → ℕ | n ≤ ∑ j ∈ Finset.range M, y j}) = ∅ := by
    ext y
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
      not_le]
    exact ⟨∑ j ∈ Finset.range M, y j + 1, Nat.lt_succ_self _⟩
  have hlim : Tendsto (fun n : ℕ => P₀ {y : ℕ → ℕ | n ≤ ∑ j ∈ Finset.range M, y j})
      atTop (𝓝 (P₀ (⋂ n : ℕ, {y : ℕ → ℕ | n ≤ ∑ j ∈ Finset.range M, y j}))) := by
    refine tendsto_measure_iInter_atTop
      (fun n => (measurableSet_sum_range_ge n M).nullMeasurableSet)
      (fun n₁ n₂ hn y hy => hn.trans hy) ⟨0, measure_ne_top _ _⟩
  rw [hinter, measure_empty] at hlim
  have hlim_real :
      Tendsto (fun n : ℕ => P₀.real {y : ℕ → ℕ | n ≤ ∑ j ∈ Finset.range M, y j}) atTop (𝓝 0) := by
    have hcomp := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    rw [ENNReal.toReal_zero] at hcomp
    exact hcomp
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hlim_real
  have hsub : P₀.real {z : ℕ → ℕ | intervalCount w z n < 2 * l} ≤
      P₀.real {x : ℕ → ℕ | posChainCard x n ≤ M} :=
    measureReal_mono fun z hz => (posChainCard_lt_of_intervalCount_lt hw hz).le
  exact hsub.trans (prob_posChainCard_le h0 n M)

private lemma prob_zChain_inter_nonempty_eq {μ : Measure ℕ} [IsProbabilityMeasure μ] (k m : ℤ) :
    (Measure.infinitePi fun _ : ℕ => μ).real
        {w : ℕ → ℕ | (zChain w k ∩ zChain w m).Nonempty} =
      ((Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => μ)).real
        {p : (ℕ → ℕ) × (ℕ → ℕ) | (zChain p.1 k ∩ zChain p.2 m).Nonempty} := by
  let P₀ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => μ
  let E : Finset ℤ → Set (ℕ → ℕ) := fun S => {w : ℕ → ℕ | zChain w k = S}
  let F : Finset ℤ → Set (ℕ → ℕ) := fun S => {z : ℕ → ℕ | (zChainStop S z m ∩ S).Nonempty}
  have hmeas_E : ∀ S : Finset ℤ, MeasurableSet (E S) := fun S =>
    measurableSet_of_prefix_one (N := k.toNat) (fun w => zChain w k = S) fun x y hxy => by
      rw [zChain_congr fun j _ hj2 => hxy j hj2]
  have hmeas_F : ∀ S : Finset ℤ, MeasurableSet (F S) := fun S =>
    measurableSet_of_prefix_one (N := m.toNat) (fun z => (zChainStop S z m ∩ S).Nonempty)
      fun x y hxy => by rw [zChainStop_congr_prefix fun j _ hj2 => hxy j hj2]
  have hfactor : ∀ S : Finset ℤ, P₀ (E S ∩ F S) = P₀ (E S) * P₀ (F S) := fun S => by
    let T₁ : Set ℕ := {j : ℕ | (j : ℤ) ∈ S}
    have hdisj : Disjoint T₁ T₁ᶜ := Set.disjoint_left.2 fun _ ha hb => hb ha
    refine infinitePi_indep_of_coord_sets (μ := μ) hdisj (hmeas_E S) (hmeas_F S) ?_ ?_
    · intro x y hxy
      simp only [Set.mem_ofPred_eq, E]
      constructor <;> intro hw
      · exact (zChain_congr_on_set (le_of_eq hw) fun j _ hj => hxy j hj).symm.trans hw
      · exact (zChain_congr_on_set (le_of_eq hw) fun j _ hj => (hxy j hj).symm).symm.trans hw
    · intro x y hxy
      simp only [Set.mem_ofPred_eq, F]
      rw [zChainStop_congr_outside (S := S) (m := m) fun j _ hj => hxy j hj]
  have hLHS_union : {w : ℕ → ℕ | (zChain w k ∩ zChain w m).Nonempty} =
      ⋃ S : Finset ℤ, E S ∩ F S := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, E, F]
    constructor
    · intro hw
      refine ⟨zChain w k, rfl, ?_⟩
      rwa [zChainStop_inter_nonempty_iff, Finset.inter_comm]
    · rintro ⟨S, rfl, hS⟩
      rwa [zChainStop_inter_nonempty_iff, Finset.inter_comm] at hS
  have hRHS_union : {p : (ℕ → ℕ) × (ℕ → ℕ) | (zChain p.1 k ∩ zChain p.2 m).Nonempty} =
      ⋃ S : Finset ℤ, E S ×ˢ F S := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, E, F]
    constructor
    · intro hp
      refine ⟨zChain p.1 k, rfl, ?_⟩
      rwa [zChainStop_inter_nonempty_iff, Finset.inter_comm]
    · rintro ⟨S, hS1, hS2⟩
      rwa [← hS1, zChainStop_inter_nonempty_iff, Finset.inter_comm] at hS2
  have hdisjL : Pairwise (fun S₁ S₂ : Finset ℤ => Disjoint (E S₁ ∩ F S₁) (E S₂ ∩ F S₂)) :=
    fun _ _ hne => Set.disjoint_left.2 fun _ h1 h2 => hne (h1.1.symm.trans h2.1)
  have hdisjR : Pairwise (fun S₁ S₂ : Finset ℤ => Disjoint (E S₁ ×ˢ F S₁) (E S₂ ×ˢ F S₂)) :=
    fun _ _ hne => Set.disjoint_left.2 fun _ h1 h2 => hne (h1.1.symm.trans h2.1)
  change P₀.real {w | (zChain w k ∩ zChain w m).Nonempty} =
    (P₀.prod P₀).real {p | (zChain p.1 k ∩ zChain p.2 m).Nonempty}
  rw [measureReal_def, measureReal_def, hLHS_union, hRHS_union,
    measure_iUnion hdisjL (fun S => (hmeas_E S).inter (hmeas_F S)),
    measure_iUnion hdisjR (fun S => (hmeas_E S).prod (hmeas_F S))]
  congr 1
  refine tsum_congr fun S => ?_
  rw [hfactor S, Measure.prod_prod]

private lemma prob_zChain_prod_inter_nonempty_le {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hsum : Summable (fun n : ℕ => (rProb μ n) ^ 2))
    {k m w : ℕ} (hkm : k < m) (hw : w ≤ m - k) :
    ((Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => μ)).real
        {p : (ℕ → ℕ) × (ℕ → ℕ) | (zChain p.1 (k : ℤ) ∩ zChain p.2 (m : ℤ)).Nonempty} ≤
      Real.sqrt (∑' t : ℕ, (rProb μ t) ^ 2) *
        Real.sqrt (∑' t : ℕ, (rProb μ (t + w)) ^ 2) := by
  let P₀ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => μ
  change (P₀.prod P₀).real {p | (zChain p.1 (k : ℤ) ∩ zChain p.2 (m : ℤ)).Nonempty} ≤ _
  have hcover : {p : (ℕ → ℕ) × (ℕ → ℕ) | (zChain p.1 (k : ℤ) ∩ zChain p.2 (m : ℤ)).Nonempty} ⊆
      ⋃ t : ℕ,
        ({x : ℕ → ℕ | (k : ℤ) - (t : ℤ) ∈ zChain x (k : ℤ)} ×ˢ
          {y : ℕ → ℕ | (k : ℤ) - (t : ℤ) ∈ zChain y (m : ℤ)}) := by
    intro p hp
    rcases hp with ⟨i, hi⟩
    rw [Finset.mem_inter] at hi
    have hik : i ≤ (k : ℤ) := le_of_mem_zChain hi.1
    let t : ℕ := ((k : ℤ) - i).toNat
    have hkt : (k : ℤ) - (t : ℤ) = i := by omega
    exact Set.mem_iUnion.2 ⟨t, by simpa [hkt] using hi⟩
  have hterm_le : ∀ t : ℕ,
      (P₀.prod P₀) ({x : ℕ → ℕ | (k : ℤ) - (t : ℤ) ∈ zChain x (k : ℤ)} ×ˢ
        {y : ℕ → ℕ | (k : ℤ) - (t : ℤ) ∈ zChain y (m : ℤ)}) ≤
      ENNReal.ofReal (rProb μ t * rProb μ (t + (m - k))) := by
    intro t
    rw [Measure.prod_prod]
    have h1 := r_bound_infinitePi h0 (by omega : (k : ℤ) - (t : ℤ) ≤ (k : ℤ))
    have h2 := r_bound_infinitePi h0 (by omega : (k : ℤ) - (t : ℤ) ≤ (m : ℤ))
    rw [show ((k : ℤ) - ((k : ℤ) - (t : ℤ))).toNat = t by omega] at h1
    rw [show ((m : ℤ) - ((k : ℤ) - (t : ℤ))).toNat = t + (m - k) by omega] at h2
    have h1_enn : P₀ {x : ℕ → ℕ | (k : ℤ) - (t : ℤ) ∈ zChain x (k : ℤ)} ≤
        ENNReal.ofReal (rProb μ t) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P₀ _)]
      exact ENNReal.ofReal_le_ofReal h1
    have h2_enn : P₀ {y : ℕ → ℕ | (k : ℤ) - (t : ℤ) ∈ zChain y (m : ℤ)} ≤
        ENNReal.ofReal (rProb μ (t + (m - k))) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P₀ _)]
      exact ENNReal.ofReal_le_ofReal h2
    calc
      P₀ {x | (k : ℤ) - (t : ℤ) ∈ zChain x (k : ℤ)} *
          P₀ {y | (k : ℤ) - (t : ℤ) ∈ zChain y (m : ℤ)}
          ≤ ENNReal.ofReal (rProb μ t) * ENNReal.ofReal (rProb μ (t + (m - k))) :=
        mul_le_mul' h1_enn h2_enn
      _ = ENNReal.ofReal (rProb μ t * rProb μ (t + (m - k))) :=
        (ENNReal.ofReal_mul (rProb_nonneg μ t)).symm
  have hsum_shift : ∀ d : ℕ, Summable (fun t : ℕ => (rProb μ (t + d)) ^ 2) := fun d =>
    (summable_nat_add_iff d).2 hsum
  have hsum_prod : Summable (fun t : ℕ => rProb μ t * rProb μ (t + (m - k))) := by
    refine Summable.of_nonneg_of_le
      (fun t => mul_nonneg (rProb_nonneg μ t) (rProb_nonneg μ _)) (fun t => ?_)
      ((hsum.add (hsum_shift (m - k))).div_const 2)
    have hsq : 0 ≤ (rProb μ t - rProb μ (t + (m - k))) ^ 2 := sq_nonneg _
    linarith
  have hcs_sq : (∑' t : ℕ, rProb μ t * rProb μ (t + (m - k))) ^ 2 ≤
      (∑' t : ℕ, (rProb μ t) ^ 2) * (∑' t : ℕ, (rProb μ (t + w)) ^ 2) := by
    have hlim_lhs : Tendsto
        (fun N : ℕ => (∑ t ∈ Finset.range N, rProb μ t * rProb μ (t + (m - k))) ^ 2)
        atTop (𝓝 ((∑' t : ℕ, rProb μ t * rProb μ (t + (m - k))) ^ 2)) :=
      (hsum_prod.hasSum.tendsto_sum_nat).pow 2
    have hshift_le : ∑' t : ℕ, (rProb μ (t + (m - k))) ^ 2 ≤
        ∑' t : ℕ, (rProb μ (t + w)) ^ 2 := by
      refine Summable.tsum_le_tsum_of_inj (fun t => t + ((m - k) - w))
        (fun a b hab => by dsimp only at hab; omega) (fun _ _ => sq_nonneg _)
        (fun t => le_of_eq (by congr 2; omega)) (hsum_shift (m - k)) (hsum_shift w)
    refine le_of_tendsto hlim_lhs (Eventually.of_forall fun N => ?_)
    have hfin := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun t => rProb μ t) (fun t => rProb μ (t + (m - k)))
    have h1 := hsum.sum_le_tsum (Finset.range N) (fun _ _ => sq_nonneg _)
    have h2 := (hsum_shift (m - k)).sum_le_tsum (Finset.range N) (fun _ _ => sq_nonneg _)
    exact hfin.trans (mul_le_mul h1 (h2.trans hshift_le)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _))
  have hcs : ∑' t : ℕ, rProb μ t * rProb μ (t + (m - k)) ≤
      Real.sqrt (∑' t : ℕ, (rProb μ t) ^ 2) * Real.sqrt (∑' t : ℕ, (rProb μ (t + w)) ^ 2) := by
    rw [← Real.sqrt_mul (tsum_nonneg fun _ => sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hcs_sq
  have henn : (P₀.prod P₀) {p | (zChain p.1 (k : ℤ) ∩ zChain p.2 (m : ℤ)).Nonempty} ≤
      ENNReal.ofReal (∑' t : ℕ, rProb μ t * rProb μ (t + (m - k))) := by
    calc
      (P₀.prod P₀) {p | (zChain p.1 (k : ℤ) ∩ zChain p.2 (m : ℤ)).Nonempty}
          ≤ (P₀.prod P₀) (⋃ t : ℕ,
              ({x : ℕ → ℕ | (k : ℤ) - (t : ℤ) ∈ zChain x (k : ℤ)} ×ˢ
                {y : ℕ → ℕ | (k : ℤ) - (t : ℤ) ∈ zChain y (m : ℤ)})) :=
        measure_mono hcover
      _ ≤ ∑' t : ℕ, (P₀.prod P₀)
            ({x : ℕ → ℕ | (k : ℤ) - (t : ℤ) ∈ zChain x (k : ℤ)} ×ˢ
              {y : ℕ → ℕ | (k : ℤ) - (t : ℤ) ∈ zChain y (m : ℤ)}) :=
        measure_iUnion_le _
      _ ≤ ∑' t : ℕ, ENNReal.ofReal (rProb μ t * rProb μ (t + (m - k))) :=
        tsum_le_tsum hterm_le
      _ = ENNReal.ofReal (∑' t : ℕ, rProb μ t * rProb μ (t + (m - k))) :=
        (ENNReal.ofReal_tsum_of_nonneg
          (fun t => mul_nonneg (rProb_nonneg μ t) (rProb_nonneg μ _)) hsum_prod).symm
  have hreal : (P₀.prod P₀).real {p | (zChain p.1 (k : ℤ) ∩ zChain p.2 (m : ℤ)).Nonempty} ≤
      ∑' t : ℕ, rProb μ t * rProb μ (t + (m - k)) := by
    rw [measureReal_def]
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn
    rwa [ENNReal.toReal_ofReal (tsum_nonneg fun t =>
      mul_nonneg (rProb_nonneg μ t) (rProb_nonneg μ _))] at hle
  exact hreal.trans hcs

/-! ### Renewal-tail dichotomy and Theorem `weak thm Emin=infty` -/

private lemma tendsto_tsum_add_zero {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun w : ℕ => ∑' t : ℕ, f (t + w)) atTop (𝓝 0) := by
  have heq : (fun w : ℕ => ∑' t : ℕ, f (t + w)) =
      fun w : ℕ => (∑' t : ℕ, f t) - ∑ t ∈ Finset.range w, f t := by
    ext w
    linarith [hf.sum_add_tsum_nat_add w]
  rw [heq]
  simpa only [sub_self] using (tendsto_const_nhds (x := ∑' t : ℕ, f t)).sub
    hf.hasSum.tendsto_sum_nat

private lemma sum_rProb_mul_pProb_eq_one {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), rProb μ (n - k) * pProb μ (k + 1) = 1 := by
  let P₀ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => μ
  have hP₀_prob : IsProbabilityMeasure P₀ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => μ))
  have hp1 : pProb μ 1 = 1 := by
    rw [pProb_def, measureReal_def]
    have huniv : Set.Ici 1 = ({0} : Set ℕ)ᶜ := by ext m; simp [Nat.one_le_iff_ne_zero]
    rw [huniv, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), h0, measure_univ]
    simp
  let A : ℕ → Set (ℕ → ℕ) := fun k =>
    if k = 0 then {x : ℕ → ℕ | (0 : ℤ) ∈ zChain x n}
    else {x : ℕ → ℕ | k + 1 ≤ x k} ∩ {x : ℕ → ℕ | (k : ℤ) ∈ zChain x n}
  have hmeasA : ∀ k, MeasurableSet (A k) := fun k => by
    dsimp only [A]
    split_ifs
    · exact measurableSet_zChain_mem 0 n
    · exact ((measurable_pi_apply (X := fun _ : ℕ => ℕ) k) measurableSet_Ici).inter
        (measurableSet_zChain_mem k n)
  have hdisj_lt : ∀ a b : ℕ, a < b → Disjoint (A a) (A b) := by
    intro a b hab
    refine Set.disjoint_left.2 fun x hx1 hx2 => ?_
    have hb_ne : b ≠ 0 := by omega
    have hb_parts : b + 1 ≤ x b ∧ (b : ℤ) ∈ zChain x n := by
      simpa only [A, hb_ne, ↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred_eq] using hx2
    have ha_mem : (a : ℤ) ∈ zChain x n := by
      dsimp only [A] at hx1
      split_ifs at hx1 with ha0
      · simpa [ha0] using hx1
      · exact hx1.2
    have ha_in_b : (a : ℤ) ∈ zChain x (b : ℤ) :=
      (mem_zChain_iff_of_mem_of_le hb_parts.2 (by omega : (a : ℤ) ≤ b)).mp ha_mem
    have hb1 : (1 : ℤ) ≤ b := by omega
    have hmax : max (1 : ℤ) (x (b : ℤ).toNat : ℤ) = (x b : ℤ) := by
      rw [Int.toNat_natCast]; omega
    have hb_step : b + 1 ≤ x b := hb_parts.1
    rw [zChain_pos x hb1, hmax, zChain_le_zero x (by omega : (b : ℤ) - (x b : ℤ) ≤ 0),
      Finset.mem_insert, Finset.mem_singleton] at ha_in_b
    omega
  have hdisjA : (Finset.range (n + 1) : Set ℕ).PairwiseDisjoint A := fun a _ b _ hne =>
    (lt_or_gt_of_ne hne).elim (hdisj_lt a b) fun h => (hdisj_lt b a h).symm
  have hunivA : (⋃ k ∈ Finset.range (n + 1), A k) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_univ, iff_true]
    by_cases h0_mem : (0 : ℤ) ∈ zChain x n
    · exact ⟨0, Nat.succ_pos n, by simpa only [A, ↓reduceIte, Set.mem_ofPred_eq] using h0_mem⟩
    · set m := (zChain x n).min' (zChain_nonempty x n)
      have hm_mem : m ∈ zChain x n := Finset.min'_mem _ _
      have hm_le : m ≤ 0 := min'_zChain_le_zero x n
      have hm_lt : m ≤ -1 := by
        by_contra h
        have hm0 : m = 0 := by omega
        exact h0_mem (hm0 ▸ hm_mem)
      have hn1 : 1 ≤ n := by
        by_contra hn0
        have hn' : n = 0 := by omega
        subst hn'
        exact h0_mem (self_mem_zChain x 0)
      let c : ℕ := (-m).toNat
      have hc1 : 1 ≤ c := by omega
      have hmc : m = -(c : ℤ) := by omega
      rw [hmc, neg_mem_zChain_iff hc1 hn1] at hm_mem
      rcases hm_mem with ⟨k, ⟨hk_mem, hk_chain, hk_step⟩, -⟩
      rw [Finset.mem_Icc] at hk_mem
      have hk0 : k ≠ 0 := by omega
      have hk_ge : k + 1 ≤ x k := by omega
      refine ⟨k, by omega, ?_⟩
      simpa only [A, hk0, ↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred_eq] using
        And.intro hk_ge hk_chain
  have hprobA : ∀ k ∈ Finset.range (n + 1),
      P₀.real (A k) = rProb μ (n - k) * pProb μ (k + 1) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    by_cases hk0 : k = 0
    · subst hk0
      simp only [A, ↓reduceIte, Nat.sub_zero, Nat.zero_add, hp1, mul_one]
      exact infinitePi_nat_mem_zChain_eq (Nat.zero_le n)
    · have hdisj_idx : Disjoint ({k} : Set ℕ) (Set.Ioi k) := by
        simp only [Set.disjoint_left, Set.mem_singleton_iff, Set.mem_Ioi]; omega
      have hAk : A k =
          {x : ℕ → ℕ | x k ∈ Set.Ici (k + 1)} ∩ {x : ℕ → ℕ | (k : ℤ) ∈ zChain x n} := by
        ext x; simp [A, hk0]
      rw [hAk, infinitePi_real_eval_set_inter_eq hdisj_idx measurableSet_Ici
        (measurableSet_zChain_mem k n) (fun x y hxy => mem_zChain_congr_Ioi hkn hxy),
        infinitePi_nat_mem_zChain_eq hkn, ← pProb_def, mul_comm]
  have h1 : P₀.real (⋃ k ∈ Finset.range (n + 1), A k) = 1 := by
    rw [hunivA, measureReal_def, measure_univ, ENNReal.toReal_one]
  rw [measureReal_def, measure_biUnion_finset hdisjA (fun k _ => hmeasA k),
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← measureReal_def]
  exact (hprobA k hk).symm

/-- Square-summability `∑_{n ≥ 0} r_n^2 < ∞` for a positive delay law already implies
`E[min(Z, W)] = ∞` (`Surf2arXiv.tex:542-544`), via the renewal identity
`∑_{k=0}^n r_{n-k} p_{k+1} = 1` and Cauchy-Schwarz. -/
theorem not_integrable_min_of_summable_rProb_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z W : Ω → ℕ}
    (hZ : Measurable Z) (hW : Measurable W) (hindep : IndepFun Z W P)
    (hid : IdentDistrib W Z P P) (hpos : P.map Z {0} = 0)
    (hsum : Summable (fun n : ℕ => (rProb (P.map Z) n) ^ 2)) :
    ¬Integrable (fun ω => ((min (Z ω) (W ω) : ℕ) : ℝ)) P := by
  let μ : Measure ℕ := P.map Z
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 ‹_›
  change Summable (fun n : ℕ => (rProb μ n) ^ 2) at hsum
  by_contra hint
  have hsum_p : Summable (fun k : ℕ => (pProb μ (k + 1)) ^ 2) := by
    have h := (integrable_min_two_iff hZ hW hindep hid).1 hint
    have heq : ∀ k : ℕ, P.real {ω | k + 1 ≤ Z ω} = pProb μ (k + 1) := fun k => by
      rw [pProb_def, measureReal_def, measureReal_def, Measure.map_apply hZ measurableSet_Ici]
      rfl
    simp_rw [heq] at h
    exact h
  let Sr : ℝ := ∑' j : ℕ, (rProb μ j) ^ 2
  have hSr_nonneg : 0 ≤ Sr := tsum_nonneg fun _ => sq_nonneg _
  have htail_p : Tendsto (fun K : ℕ => ∑' t : ℕ, (pProb μ (t + K + 1)) ^ 2) atTop (𝓝 0) :=
    tendsto_tsum_add_zero hsum_p
  obtain ⟨K, hK⟩ := eventually_atTop.1
    ((tendsto_order.1 htail_p).2 (1 / (4 * (Sr + 1))) (by positivity))
  have hr_lim : Tendsto (fun n : ℕ => rProb μ n) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n : ℕ => Real.sqrt ((rProb μ n) ^ 2)) atTop (𝓝 0) :=
      (Real.continuous_sqrt.continuousAt.tendsto.comp hsum.tendsto_atTop_zero).trans (by simp)
    refine hsqrt.congr fun n => Real.sqrt_sq (rProb_nonneg μ n)
  have hhead_lim_aux : ∀ m : ℕ,
      Tendsto (fun n : ℕ => ∑ k ∈ Finset.range m, rProb μ (n - k) * pProb μ (k + 1))
        atTop (𝓝 0) := by
    intro m
    induction m with
    | zero => simp
    | succ k ihk =>
      simp_rw [Finset.sum_range_succ]
      have hsub : Tendsto (fun n : ℕ => n - k) atTop atTop :=
        tendsto_atTop_atTop.2 fun b => ⟨b + k, fun n hn => by omega⟩
      have hk_lim : Tendsto (fun n : ℕ => rProb μ (n - k) * pProb μ (k + 1)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, zero_mul] using
          (hr_lim.comp hsub).mul_const (pProb μ (k + 1))
      simpa only [add_zero] using ihk.add hk_lim
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((tendsto_order.1 (hhead_lim_aux K)).2 (1 / 2) (by norm_num))
  let N : ℕ := max K N₀
  have hhead_lt : ∑ k ∈ Finset.range K, rProb μ (N - k) * pProb μ (k + 1) < 1 / 2 :=
    hN₀ N (le_max_right K N₀)
  have hKN : K ≤ N := le_max_left K N₀
  have hcs_tail : (∑ k ∈ Finset.Ico K (N + 1), rProb μ (N - k) * pProb μ (k + 1)) ^ 2 ≤
      Sr * (∑' t : ℕ, (pProb μ (t + K + 1)) ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico K (N + 1))
      (fun k => rProb μ (N - k)) (fun k => pProb μ (k + 1))
    have h1 : ∑ k ∈ Finset.Ico K (N + 1), (rProb μ (N - k)) ^ 2 ≤ Sr := by
      have heq : ∑ k ∈ Finset.Ico K (N + 1), (rProb μ (N - k)) ^ 2 =
          ∑ j ∈ (Finset.Ico K (N + 1)).image (fun k => N - k), (rProb μ j) ^ 2 := by
        refine Finset.sum_bij (fun k _ => N - k) ?_ ?_ ?_ ?_
        · intro k hk; exact Finset.mem_image_of_mem _ hk
        · intro a ha b hb hab
          rw [Finset.mem_Ico] at ha hb
          omega
        · intro j hj
          rw [Finset.mem_image] at hj
          rcases hj with ⟨k, hk, rfl⟩
          exact ⟨k, hk, rfl⟩
        · intro _ _; rfl
      rw [heq]
      exact hsum.sum_le_tsum _ (fun _ _ => sq_nonneg _)
    have h2 : ∑ k ∈ Finset.Ico K (N + 1), (pProb μ (k + 1)) ^ 2 ≤
        ∑' t : ℕ, (pProb μ (t + K + 1)) ^ 2 := by
      have heq : ∑ k ∈ Finset.Ico K (N + 1), (pProb μ (k + 1)) ^ 2 =
          ∑ t ∈ (Finset.Ico K (N + 1)).image (fun k => k - K), (pProb μ (t + K + 1)) ^ 2 := by
        refine Finset.sum_bij (fun k _ => k - K) ?_ ?_ ?_ ?_
        · intro k hk; exact Finset.mem_image_of_mem _ hk
        · intro a ha b hb hab
          rw [Finset.mem_Ico] at ha hb; omega
        · intro t ht
          rw [Finset.mem_image] at ht
          rcases ht with ⟨k, hk, rfl⟩
          exact ⟨k, hk, rfl⟩
        · intro k hk
          rw [Finset.mem_Ico] at hk
          congr 2; omega
      rw [heq]
      exact ((summable_nat_add_iff K).2 hsum_p).sum_le_tsum _ (fun _ _ => sq_nonneg _)
    exact hcs.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) hSr_nonneg)
  have htail_sq_lt : (∑ k ∈ Finset.Ico K (N + 1), rProb μ (N - k) * pProb μ (k + 1)) ^ 2 <
      (1 / 2 : ℝ) ^ 2 := by
    have hbound : Sr * (∑' t : ℕ, (pProb μ (t + K + 1)) ^ 2) ≤ Sr * (1 / (4 * (Sr + 1))) :=
      mul_le_mul_of_nonneg_left (hK K le_rfl).le hSr_nonneg
    have hfrac : Sr * (1 / (4 * (Sr + 1))) < (1 / 2 : ℝ) ^ 2 := by
      rw [mul_one_div, div_lt_iff₀ (by positivity : 0 < 4 * (Sr + 1))]
      linarith
    exact hcs_tail.trans_lt (hbound.trans_lt hfrac)
  have htail_lt : ∑ k ∈ Finset.Ico K (N + 1), rProb μ (N - k) * pProb μ (k + 1) < 1 / 2 := by
    have hnonneg : 0 ≤ ∑ k ∈ Finset.Ico K (N + 1), rProb μ (N - k) * pProb μ (k + 1) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (rProb_nonneg μ _) (pProb_nonneg μ _)
    nlinarith
  have hsplit : ∑ k ∈ Finset.range (N + 1), rProb μ (N - k) * pProb μ (k + 1) =
      (∑ k ∈ Finset.range K, rProb μ (N - k) * pProb μ (k + 1)) +
        ∑ k ∈ Finset.Ico K (N + 1), rProb μ (N - k) * pProb μ (k + 1) :=
    (Finset.sum_range_add_sum_Ico _ (by omega : K ≤ N + 1)).symm
  have h1 := sum_rProb_mul_pProb_eq_one hpos N
  linarith

private lemma card_lt_pairs (A : Finset ℤ) :
    ((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 < p.2)).card = Nat.choose A.card 2 := by
  let P_lt := (A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 < p.2)
  let P_gt := (A ×ˢ A).filter (fun p : ℤ × ℤ => p.2 < p.1)
  have hdisj : Disjoint P_lt P_gt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [P_lt, P_gt, Finset.mem_filter] at hp1 hp2
    omega
  have hunion : P_lt ∪ P_gt = A.offDiag := by
    ext ⟨a, b⟩
    simp only [P_lt, P_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_offDiag]
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp [ha, hb]
  have hcard_eq : P_gt.card = P_lt.card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      simp only [P_gt, P_lt, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro _ _ _ _ h
      exact Prod.swap_inj.1 h
    · intro p hp
      simp only [P_lt, Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨p.swap, Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp.1.2, hp.1.1⟩, hp.2⟩,
        Prod.swap_swap p⟩
  have h2 : 2 * P_lt.card = A.card * (A.card - 1) := by
    have hu := Finset.card_union_of_disjoint hdisj
    have hmul : A.card * (A.card - 1) = A.card * A.card - A.card := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    rw [hunion, Finset.offDiag_card, hcard_eq, ← hmul] at hu
    omega
  have hch : 2 * Nat.choose A.card 2 = A.card * (A.card - 1) := by
    obtain ⟨r, hr⟩ := Nat.even_mul_pred_self A.card
    rw [Nat.choose_two_right, hr]
    omega
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) (h2.trans hch.symm)

/-- Weak consistency in configuration (iii) in the heavy-tailed regime
(`Surf2arXiv.tex:542-544, 981-1022`, Theorem `weak thm Emin=infty`):
if `Z, W, (Z_n)_{n ≥ 1}, (W_n)_{n ≥ 1}` are i.i.d. on `{1, 2, ...}` with `∑_{n ≥ 0} r_n^2 < ∞`
(which implies `E[min(Z, W)] = ∞` by `not_integrable_min_of_summable_rProb_sq`), then
`Λ_n → ∞` in probability. -/
theorem weak_thm_Emin_eq_infty {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : ℕ → Ω → ℕ}
    (hZ : ∀ k, Measurable (Z k)) (hW : ∀ k, Measurable (W k))
    (hindep : iIndepFun (fun p : Bool × ℕ => if p.1 then Z p.2 else W p.2) P)
    (hidZ : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hidW : ∀ k, IdentDistrib (W k) (Z 0) P P)
    (hpos : P.map (Z 0) {0} = 0)
    (hsum : Summable (fun n : ℕ => (rProb (P.map (Z 0)) n) ^ 2)) :
    IsWeaklyConsistentConfigThree P
      (fun n ω => numLeaves (fun k => Z k ω) (fun k => W k ω) n) := by
  let μ : Measure ℕ := P.map (Z 0)
  let P₀ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => μ
  have hP₀_prob : IsProbabilityMeasure P₀ :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => μ))
  have hsum_μ : Summable (fun n : ℕ => (rProb μ n) ^ 2) := hsum
  have hindZ : iIndepFun Z P :=
    hindep.precomp (g := fun k : ℕ => (true, k)) (fun a b h => by simpa using h)
  have hindW : iIndepFun W P :=
    hindep.precomp (g := fun k : ℕ => (false, k)) (fun a b h => by simpa using h)
  have hpair_ind : IndepFun (fun ω k => Z k ω) (fun ω k => W k ω) P := by
    have hsum_ind : iIndepFun (Sum.elim Z W) P := by
      have heq : Sum.elim Z W =
          (fun p : Bool × ℕ => if p.1 then Z p.2 else W p.2) ∘
            (Sum.elim (fun k => (true, k)) (fun k => (false, k))) := by
        ext x ω; cases x <;> rfl
      rw [heq]
      refine hindep.precomp (g := Sum.elim (fun k => (true, k)) (fun k => (false, k)))
        fun a b hab => ?_
      cases a <;> cases b <;> simp_all
    exact hsum_ind.indepFun_fun_sumElim hZ hW
  have hmapZ : P.map (fun ω k => Z k ω) = P₀ := by
    have hfun : (fun k => P.map (Z k)) = fun _ => μ := funext fun k => (hidZ k).map_eq
    rw [hindZ.map_fun_eq_infinitePi_map hZ, hfun]
  have hmapW : P.map (fun ω k => W k ω) = P₀ := by
    have hfun : (fun k => P.map (W k)) = fun _ => μ := funext fun k => (hidW k).map_eq
    rw [hindW.map_fun_eq_infinitePi_map hW, hfun]
  have hmap_pair : P.map (fun ω => (fun k => Z k ω, fun k => W k ω)) = P₀.prod P₀ := by
    rw [hpair_ind.map_prod_eq_prod_map_map (measurable_pi_iff.2 hZ).aemeasurable
      (measurable_pi_iff.2 hW).aemeasurable, hmapZ, hmapW]
  have hmeas_leaves : ∀ n : ℕ,
      Measurable (fun p : (ℕ → ℕ) × (ℕ → ℕ) => numLeaves p.1 p.2 n) := fun n =>
    measurable_numLeaves (fun k => (measurable_pi_apply k).comp measurable_fst)
      (fun k => (measurable_pi_apply k).comp measurable_snd) n
  rw [isWeaklyConsistentConfigThree_def]
  intro M
  let l : ℕ := M + 1
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_lim : Tendsto (fun w : ℕ => ∑' t : ℕ, (rProb μ (t + w)) ^ 2) atTop (𝓝 0) :=
    tendsto_tsum_add_zero hsum_μ
  have hC_lim : Tendsto (fun w : ℕ => (Nat.choose l 2 : ℝ) *
      Real.sqrt (∑' t : ℕ, (rProb μ t) ^ 2) * Real.sqrt (∑' t : ℕ, (rProb μ (t + w)) ^ 2))
      atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun w : ℕ => Real.sqrt (∑' t : ℕ, (rProb μ (t + w)) ^ 2))
        atTop (𝓝 0) :=
      (Real.continuous_sqrt.continuousAt.tendsto.comp htail_lim).trans (by simp)
    have hmul := (tendsto_const_nhds (x := (Nat.choose l 2 : ℝ) *
      Real.sqrt (∑' t : ℕ, (rProb μ t) ^ 2))).mul hsqrt
    simpa [mul_assoc] using hmul
  rw [Metric.tendsto_atTop] at hC_lim
  obtain ⟨w₀, hw₀⟩ := hC_lim (ε / 3) (by positivity)
  let w : ℕ := max 1 w₀
  have hw1 : 1 ≤ w := le_max_left 1 w₀
  have hCw : (Nat.choose l 2 : ℝ) * Real.sqrt (∑' t : ℕ, (rProb μ t) ^ 2) *
      Real.sqrt (∑' t : ℕ, (rProb μ (t + w)) ^ 2) ≤ ε / 3 := by
    have hdist := hw₀ w (le_max_right 1 w₀)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact hdist.le
  have hI_lim := tendsto_prob_intervalCount_lt hpos (l := l) hw1
  rw [Metric.tendsto_atTop] at hI_lim
  obtain ⟨N, hN⟩ := hI_lim (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hpair_meas : P.real {ω | numLeaves (fun k => Z k ω) (fun k => W k ω) n ≤ M} =
      (P₀.prod P₀).real {p : (ℕ → ℕ) × (ℕ → ℕ) | numLeaves p.1 p.2 n ≤ M} := by
    have hset : {ω | numLeaves (fun k => Z k ω) (fun k => W k ω) n ≤ M} =
        (fun ω => (fun k => Z k ω, fun k => W k ω)) ⁻¹'
          ((fun p : (ℕ → ℕ) × (ℕ → ℕ) => numLeaves p.1 p.2 n) ⁻¹' Set.Iic M) := rfl
    rw [hset, measureReal_def, ← Measure.map_apply
      ((measurable_pi_iff.2 hZ).prodMk (measurable_pi_iff.2 hW))
      ((hmeas_leaves n) measurableSet_Iic), hmap_pair, measureReal_def]
    rfl
  rw [hpair_meas, Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let B : Set ((ℕ → ℕ) × (ℕ → ℕ)) :=
    {p | 2 * l ≤ intervalCount w p.1 n ∧ numLeaves p.1 p.2 n < l}
  have hmeas_B : MeasurableSet B := by
    have hB_eq : B = (Prod.fst ⁻¹' {z : ℕ → ℕ | intervalCount w z n < 2 * l}ᶜ) ∩
        ((fun p : (ℕ → ℕ) × (ℕ → ℕ) => numLeaves p.1 p.2 n) ⁻¹' Set.Iio l) := by
      ext p
      simp [B, not_lt]
    rw [hB_eq]
    exact (((measurableSet_intervalCount_lt w l n).compl).preimage measurable_fst).inter
      ((hmeas_leaves n) measurableSet_Iio)
  have hsub_ev : {p : (ℕ → ℕ) × (ℕ → ℕ) | numLeaves p.1 p.2 n ≤ M} ⊆
      ({p : (ℕ → ℕ) × (ℕ → ℕ) | intervalCount w p.1 n < 2 * l}) ∪ B := by
    intro p hp
    simp only [Set.mem_ofPred_eq, Set.mem_union, B] at hp ⊢
    by_cases hI : intervalCount w p.1 n < 2 * l
    · exact Or.inl hI
    · exact Or.inr ⟨not_lt.1 hI, by omega⟩
  have hunion_le : (P₀.prod P₀).real {p : (ℕ → ℕ) × (ℕ → ℕ) | numLeaves p.1 p.2 n ≤ M} ≤
      P₀.real {z : ℕ → ℕ | intervalCount w z n < 2 * l} + (P₀.prod P₀).real B := by
    have h1 := measureReal_mono (μ := P₀.prod P₀) hsub_ev
    have h2 := measureReal_union_le (μ := P₀.prod P₀)
      {p : (ℕ → ℕ) × (ℕ → ℕ) | intervalCount w p.1 n < 2 * l} B
    have h3 : (P₀.prod P₀).real {p : (ℕ → ℕ) × (ℕ → ℕ) | intervalCount w p.1 n < 2 * l} =
        P₀.real {z : ℕ → ℕ | intervalCount w z n < 2 * l} := by
      have hset : {p : (ℕ → ℕ) × (ℕ → ℕ) | intervalCount w p.1 n < 2 * l} =
          {z : ℕ → ℕ | intervalCount w z n < 2 * l} ×ˢ Set.univ := by
        ext p; simp
      rw [hset, measureReal_def, Measure.prod_prod, measure_univ, mul_one, measureReal_def]
    linarith
  have hB_slice : ∀ z : ℕ → ℕ, P₀ (Prod.mk z ⁻¹' B) ≤ ENNReal.ofReal (ε / 3) := by
    intro z
    by_cases hz : 2 * l ≤ intervalCount w z n
    · let A := chosenSet w l z n
      obtain ⟨-, hA_card, hA_pos, hA_sep⟩ := chosenSet_properties hz
      let P_A := (A ×ˢ A).filter (fun q : ℤ × ℤ => q.1 < q.2)
      have hP_A_card : P_A.card = Nat.choose l 2 := by
        rw [card_lt_pairs A, hA_card]
      have hslice_sub : Prod.mk z ⁻¹' B ⊆
          ⋃ q ∈ P_A, {wSeq : ℕ → ℕ | (zChain wSeq q.1 ∩ zChain wSeq q.2).Nonempty} := by
        intro wSeq hwSeq
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, B] at hwSeq
        obtain ⟨a, ha, b, hb, hab, hinter⟩ :=
          pigeonhole_collision_of_numLeaves_lt hz hwSeq.2
        exact Set.mem_iUnion.2 ⟨(a, b), Set.mem_iUnion.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, hab⟩, hinter⟩⟩
      have hreal_slice : P₀.real (Prod.mk z ⁻¹' B) ≤ ε / 3 := by
        calc
          P₀.real (Prod.mk z ⁻¹' B)
              ≤ P₀.real (⋃ q ∈ P_A,
                  {wSeq : ℕ → ℕ | (zChain wSeq q.1 ∩ zChain wSeq q.2).Nonempty}) :=
            measureReal_mono (μ := P₀) hslice_sub (h₂ := measure_ne_top P₀ _)
          _ ≤ ∑ q ∈ P_A, P₀.real {wSeq : ℕ → ℕ | (zChain wSeq q.1 ∩ zChain wSeq q.2).Nonempty} :=
            measureReal_biUnion_finset_le P_A _
          _ ≤ ∑ _q ∈ P_A,
                Real.sqrt (∑' t : ℕ, (rProb μ t) ^ 2) *
                  Real.sqrt (∑' t : ℕ, (rProb μ (t + w)) ^ 2) := by
            refine Finset.sum_le_sum fun q hq => ?_
            rw [Finset.mem_filter, Finset.mem_product] at hq
            have hq1 := hA_pos q.1 hq.1.1
            have hq2 := hA_pos q.2 hq.1.2
            have hsep_q := hA_sep q.1 hq.1.1 q.2 hq.1.2 (ne_of_lt hq.2)
            have hk_cast : (q.1.toNat : ℤ) = q.1 := Int.toNat_of_nonneg (by omega)
            have hm_cast : (q.2.toNat : ℤ) = q.2 := Int.toNat_of_nonneg (by omega)
            have hw_diff : w ≤ q.2.toNat - q.1.toNat := by
              have : (w : ℤ) ≤ |q.1 - q.2| := hsep_q
              rw [abs_of_neg (by omega)] at this
              omega
            rw [prob_zChain_inter_nonempty_eq, ← hk_cast, ← hm_cast]
            exact prob_zChain_prod_inter_nonempty_le hpos hsum_μ
              (by omega : q.1.toNat < q.2.toNat) hw_diff
          _ = (Nat.choose l 2 : ℝ) * Real.sqrt (∑' t : ℕ, (rProb μ t) ^ 2) *
                Real.sqrt (∑' t : ℕ, (rProb μ (t + w)) ^ 2) := by
            rw [Finset.sum_const, hP_A_card, nsmul_eq_mul, mul_assoc]
          _ ≤ ε / 3 := hCw
      rw [← ENNReal.ofReal_toReal (measure_ne_top P₀ _)]
      exact ENNReal.ofReal_le_ofReal hreal_slice
    · have hempty : Prod.mk z ⁻¹' B = ∅ := by
        ext wSeq
        simp [B, hz]
      rw [hempty, measure_empty]
      exact bot_le
  have hB_le : (P₀.prod P₀).real B ≤ ε / 3 := by
    have henn : (P₀.prod P₀) B ≤ ENNReal.ofReal (ε / 3) := by
      rw [Measure.prod_apply hmeas_B]
      calc
        ∫⁻ z, P₀ (Prod.mk z ⁻¹' B) ∂P₀ ≤ ∫⁻ _, ENNReal.ofReal (ε / 3) ∂P₀ :=
          lintegral_mono hB_slice
        _ = ENNReal.ofReal (ε / 3) := by simp
    rw [measureReal_def]
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn
    rwa [ENNReal.toReal_ofReal (by positivity)] at hle
  have hI_le : P₀.real {z : ℕ → ℕ | intervalCount w z n < 2 * l} < ε / 3 := by
    have hdist := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hdist
  linarith

end Papers.arxiv_2405_10455

end

end
