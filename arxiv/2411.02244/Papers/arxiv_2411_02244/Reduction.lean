module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoyang Chen, Lvzhou Li, Jingquan Luo,
   "Tolerant Quantum Junta Testing", arXiv:2411.02244, https://arxiv.org/abs/2411.02244.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02244.Defs
public import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2411_02244.IntersectingFamilies
import Papers.arxiv_2411_02244.PauliInfluence

/-!
# Reduction to Quantum `k`-Part Junta Testing (`arXiv:2411.02244`, Section 3)

This module formalizes Section 3 of `arXiv:2411.02244`, reducing tolerant quantum `k`-junta
testing to tolerant quantum `k`-part junta testing with respect to a uniform random partition
into `l = 24 k²` parts:

## Main definitions

* `uniformPartitionPMF`: uniform distribution over `l`-partitions `Fin n → Fin l` (`l > 0`).
* `reduceToPartJuntaTester`: non-adaptive quantum oracle tester combinator lifting a family
  of `l`-partition testers to a quantum `k`-junta tester with the same query complexity.

## Main results

* `lemma_approximate_be_k_part` (`main.tex` Lemma `lemma:approximate be k-part`):
  `ε`-closeness to a quantum `k`-junta implies `2 ε²`-closeness to a quantum `k`-part junta
  with respect to every `l`-partition (`k ≤ l`).
* `lemma_violate_be_k_part` (`main.tex` Lemma `lemma:violate be k-part`):
  if `U` is `ε`-far from every quantum `k`-junta (`k ≥ 1`, `ε ≥ 0`), then under a uniform
  random partition into `l = 24 k²` parts, `U` is `(ε² / 8)`-far from every quantum `k`-part
  junta with probability at least `5 / 6`.
* `proposition_reduction_to_part_juntas` & `proposition_reduction_to_part_juntas_tester`
  (`main.tex` Proposition `proposition:reduction to part juntas`): full reduction both for
  general randomized partition testers and for `NonAdaptiveUnitaryTester`s preserving query
  complexity.
-/

public section

namespace Papers.arxiv_2411_02244

open Finset Cslib.Probability.PMF
open scoped ENNReal Kronecker

/-! ### 1. Uniform Random Partitions and Basic `partUnion` Properties -/

/-- The uniform distribution over `l`-partitions `Fin n → Fin l` for `0 < l` (`main.tex`
Lemma `lemma:violate be k-part`). -/
noncomputable def uniformPartitionPMF (n l : ℕ) (hl : 0 < l) : PMF (Fin n → Fin l) :=
  @Cslib.Probability.PMF.uniformOfFintype (Fin n → Fin l) _ ⟨fun _ => ⟨0, hl⟩⟩

/-- Equivalence of `uniformPartitionPMF` with `Cslib.Probability.PMF.uniformOfFintype`. -/
theorem uniformPartitionPMF_eq {n l : ℕ} (hl : 0 < l) [Nonempty (Fin n → Fin l)] :
    uniformPartitionPMF n l hl = Cslib.Probability.PMF.uniformOfFintype (Fin n → Fin l) := by rfl

/-- Complement law for `partUnion`: `φ_ℐ(Sᶜ) = (φ_ℐ(S))ᶜ`. -/
theorem partUnion_compl {n l : ℕ} (part : Fin n → Fin l) (S : Finset (Fin l)) :
    partUnion part Sᶜ = (partUnion part S)ᶜ := by
  ext i
  simp [mem_partUnion_iff]

/-! ### 2. `lemma:approximate be k-part` (`main.tex:403-410`) -/

/-- **Lemma `lemma:approximate be k-part`** (`main.tex:403-410`): for any partition
`part : Fin n → Fin l` with `k ≤ l`, if a unitary `U` is `ε`-close to some quantum `k`-junta,
then `U` is `2 ε²`-close to some quantum `k`-part junta with respect to `part`. -/
theorem lemma_approximate_be_k_part {n k l : ℕ} (hkl : k ≤ l) (part : Fin n → Fin l)
    {ε : ℝ} {U : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hclose : IsCloseToQuantumKJunta k ε U) :
    IsCloseToKPartJunta part k (2 * ε ^ 2) U := by
  obtain ⟨V, hVk, hdist⟩ := isCloseToQuantumKJunta_iff.mp hclose
  obtain ⟨T, hTk, hVT⟩ := isQuantumKJunta_iff.mp hVk
  let R : Finset (Fin l) := T.image part
  have hRk : R.card ≤ k := Finset.card_image_le.trans hTk
  obtain ⟨K, hRK, hKcard⟩ := Finset.exists_superset_card_eq hRk
    (by simpa [Fintype.card_fin] using hkl)
  rw [isCloseToKPartJunta_iff]
  refine ⟨Kᶜ, ?_, ?_⟩
  · rw [Finset.card_compl, Fintype.card_fin, hKcard]
  · have hsub : partUnion part Kᶜ ⊆ Tᶜ := by
      intro i hi
      rw [Finset.mem_compl]
      intro hiT
      have hpartK : part i ∈ K := hRK (Finset.mem_image_of_mem part hiT)
      have hpartKc : part i ∈ Kᶜ := mem_partUnion_iff.mp hi
      exact (Finset.mem_compl.mp hpartKc) hpartK
    exact (influence_mono U.1 hsub).trans
      (lemma_close_to_k_juntas (isCloseToQuantumJuntaOn_iff.mpr ⟨V, hVT, hdist⟩))

/-! ### 3. Counting Lemmas for Uniform Partitions -/

/-- Under a uniform random `l`-partition (`l ≥ 1`), the probability that `part` is injective
on a subset `S ⊆ [n]` equals `l.descFactorial |S| / l ^ |S|`. -/
private lemma uniform_injOn_prob {n l : ℕ} (hl : 0 < l) (S : Finset (Fin n)) :
    ((uniformPartitionPMF n l hl).toOuterMeasure
        {part : Fin n → Fin l | Set.InjOn part (S : Set (Fin n))}).toReal =
      (l.descFactorial S.card : ℝ) / (l : ℝ) ^ S.card := by
  classical
  have : Nonempty (Fin n → Fin l) := ⟨fun _ => ⟨0, hl⟩⟩
  rw [uniformPartitionPMF_eq, toOuterMeasure_uniformOfFintype_toReal]
  let eSub : {part : Fin n → Fin l // part ∈ Finset.univ.filter
      (fun part : Fin n → Fin l => part ∈ {part | Set.InjOn part (S : Set (Fin n))})} ≃
      (S ↪ Fin l) × ({i : Fin n // i ∉ S} → Fin l) :=
    { toFun := fun ⟨part, hpart⟩ =>
        have hinj : Function.Injective (fun i : S => part i.1) := by
          intro a b hab
          have hmem : Set.InjOn part (S : Set (Fin n)) := by
            simpa using (Finset.mem_filter.mp hpart).2
          exact Subtype.ext (hmem a.2 b.2 hab)
        (⟨fun i : S => part i.1, hinj⟩, fun i => part i.1)
      invFun := fun ⟨f, g⟩ =>
        ⟨fun i => if h : i ∈ S then f ⟨i, h⟩ else g ⟨i, h⟩, by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          change Set.InjOn (fun i => if h : i ∈ S then f ⟨i, h⟩ else g ⟨i, h⟩) (S : Set (Fin n))
          intro a ha b hb hab
          have ha' : a ∈ S := Finset.mem_coe.mp ha
          have hb' : b ∈ S := Finset.mem_coe.mp hb
          simp only [ha', hb', ↓reduceDIte] at hab
          exact congrArg Subtype.val (f.injective hab)⟩
      left_inv := fun ⟨part, _⟩ => by
        apply Subtype.ext
        funext i
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceDIte]; rfl
        · simp only [hi, ↓reduceDIte]
      right_inv := fun ⟨f, g⟩ => by
        ext i
        · simp
        · simp [i.2] }
  have hcard_filt : (Finset.univ.filter (fun part : Fin n → Fin l =>
      part ∈ {part | Set.InjOn part (S : Set (Fin n))})).card =
      l.descFactorial S.card * l ^ (n - S.card) := by
    rw [← Fintype.card_coe, Fintype.card_congr eSub, Fintype.card_prod,
      Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  have hcard_tot : Fintype.card (Fin n → Fin l) = l ^ S.card * l ^ (n - S.card) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_add,
      Nat.add_sub_of_le (by simpa [Fintype.card_fin] using Finset.card_le_univ S)]
  rw [hcard_filt, hcard_tot]
  push_cast
  have hpow_ne : (l : ℝ) ^ (n - S.card) ≠ 0 := by positivity
  exact mul_div_mul_right _ _ hpow_ne

/-- Under a uniform random `l`-partition (`l ≥ 1`), for any fixed `K ⊆ [l]` and family
`F ⊆ 2^{[n]}`, `Pr[φ_ℐ(K) ∈ F] = μ_{|K|/l}(F)`. -/
private lemma uniform_partUnion_prob {n l : ℕ} (hl : 0 < l) (K : Finset (Fin l))
    (F : Finset (Finset (Fin n))) :
    ((uniformPartitionPMF n l hl).toOuterMeasure
        {part : Fin n → Fin l | partUnion part K ∈ F}).toReal =
      pBiasedMeasure ((K.card : ℝ) / (l : ℝ)) F := by
  classical
  have : Nonempty (Fin n → Fin l) := ⟨fun _ => ⟨0, hl⟩⟩
  rw [uniformPartitionPMF_eq, toOuterMeasure_uniformOfFintype_toReal, pBiasedMeasure_eq_sum]
  have hfiber_card : ∀ T : Finset (Fin n),
      (Finset.univ.filter (fun part : Fin n → Fin l => partUnion part K = T)).card =
        K.card ^ T.card * (l - K.card) ^ (n - T.card) := by
    intro T
    let eFib : {part : Fin n → Fin l //
        part ∈ Finset.univ.filter (fun part : Fin n → Fin l => partUnion part K = T)} ≃
        (T → K) × ({i : Fin n // i ∉ T} → {j : Fin l // j ∉ K}) :=
      { toFun := fun ⟨part, hpart⟩ =>
          have hEq : partUnion part K = T := (Finset.mem_filter.mp hpart).2
          (fun ⟨x, hx⟩ => ⟨part x, mem_partUnion_iff.mp (by rw [hEq]; exact hx)⟩,
           fun ⟨x, hx⟩ => ⟨part x, fun hm => hx (by rw [← hEq]; exact mem_partUnion_iff.mpr hm)⟩)
        invFun := fun ⟨f, g⟩ =>
          ⟨fun i => if h : i ∈ T then (f ⟨i, h⟩).1 else (g ⟨i, h⟩).1, by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            ext i
            rw [mem_partUnion_iff]
            by_cases h : i ∈ T
            · simp [h, (f ⟨i, h⟩).2]
            · simp [h, (g ⟨i, h⟩).2]⟩
        left_inv := fun ⟨part, _⟩ => by
          apply Subtype.ext
          funext i
          by_cases h : i ∈ T <;> simp [h]
        right_inv := fun ⟨f, g⟩ => by
          ext i
          · simp [i.2]
          · simp [i.2] }
    rw [← Fintype.card_coe, Fintype.card_congr eFib, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
      Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin,
      Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  have hpart_eq : Finset.univ.filter
      (fun part : Fin n → Fin l => part ∈ {part | partUnion part K ∈ F}) =
      F.biUnion (fun T =>
        Finset.univ.filter (fun part : Fin n → Fin l => partUnion part K = T)) := by
    ext part
    simp
  have hdisj : Set.PairwiseDisjoint (F : Set (Finset (Fin n)))
      (fun T => Finset.univ.filter (fun part : Fin n → Fin l => partUnion part K = T)) := by
    intro T₁ _ T₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro part h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart_eq, Finset.card_biUnion hdisj]
  simp_rw [hfiber_card]
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [pBiasedWeight_eq, Fintype.card_fin]
  have hcard_tot : (Fintype.card (Fin n → Fin l) : ℝ) =
      (l : ℝ) ^ T.card * (l : ℝ) ^ (n - T.card) := by
    have hnat : Fintype.card (Fin n → Fin l) = l ^ T.card * l ^ (n - T.card) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_add,
        Nat.add_sub_of_le (by simpa [Fintype.card_fin] using Finset.card_le_univ T)]
    exact_mod_cast hnat
  have hKl : K.card ≤ l := by simpa [Fintype.card_fin] using Finset.card_le_univ K
  have h1sub : (1 : ℝ) - (K.card : ℝ) / (l : ℝ) = ((l - K.card : ℕ) : ℝ) / (l : ℝ) := by
    have hlne : (l : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub hKl]
    field_simp [hlne]
  rw [hcard_tot, h1sub, div_pow, div_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  have h1 : (l : ℝ) ^ T.card ≠ 0 := by positivity
  have h2 : (l : ℝ) ^ (n - T.card) ≠ 0 := by positivity
  field_simp [h1, h2]

/-- Lower bound on falling-factorial ratio `l.descFactorial r / l^r ≥ 1 - r² / l` for
`r ≤ l` and `l > 0`. -/
private lemma descFactorial_div_pow_ge {l r : ℕ} (hl : 0 < l) (hrl : r ≤ l) :
    1 - (r : ℝ) ^ 2 / (l : ℝ) ≤ (l.descFactorial r : ℝ) / (l : ℝ) ^ r := by
  have hlpos : (0 : ℝ) < (l : ℝ) := by positivity
  have hprod_eq : (l.descFactorial r : ℝ) / (l : ℝ) ^ r =
      ∏ j ∈ Finset.range r, ((l : ℝ) - (j : ℝ)) / (l : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, Finset.prod_div_distrib,
      Finset.prod_const, Finset.card_range]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjle : j ≤ l := (Finset.mem_range.mp hj).le.trans hrl
    exact Nat.cast_sub hjle
  have hfactor : ∀ j ∈ Finset.range r,
      1 - (r : ℝ) / (l : ℝ) ≤ ((l : ℝ) - (j : ℝ)) / (l : ℝ) := by
    intro j hj
    have hjr : (j : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
    rw [show (1 : ℝ) - (r : ℝ) / (l : ℝ) = ((l : ℝ) - (r : ℝ)) / (l : ℝ) by field_simp [hlpos.ne']]
    exact div_le_div_of_nonneg_right (by linarith) hlpos.le
  have hbase_nn : 0 ≤ 1 - (r : ℝ) / (l : ℝ) := by
    have hrl' : (r : ℝ) ≤ (l : ℝ) := by exact_mod_cast hrl
    rw [sub_nonneg, div_le_one hlpos]
    exact hrl'
  have hpow_le : (1 - (r : ℝ) / (l : ℝ)) ^ r ≤ (l.descFactorial r : ℝ) / (l : ℝ) ^ r := by
    have hconst : (1 - (r : ℝ) / (l : ℝ)) ^ r =
        ∏ _j ∈ Finset.range r, (1 - (r : ℝ) / (l : ℝ)) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hprod_eq, hconst]
    exact Finset.prod_le_prod₀ (fun _ _ => hbase_nn) hfactor
  have hbern : 1 - (r : ℝ) ^ 2 / (l : ℝ) ≤ (1 - (r : ℝ) / (l : ℝ)) ^ r := by
    have h := one_add_mul_le_pow (a := -((r : ℝ) / (l : ℝ))) (by linarith) r
    have hlhs : 1 + (r : ℝ) * -((r : ℝ) / (l : ℝ)) = 1 - (r : ℝ) ^ 2 / (l : ℝ) := by ring
    have hrhs : 1 + -((r : ℝ) / (l : ℝ)) = 1 - (r : ℝ) / (l : ℝ) := by ring
    rwa [hlhs, hrhs] at h
  exact hbern.trans hpow_le

/-! ### 4. `lemma:violate be k-part` (`main.tex:414-436`) -/

/-- **Lemma `lemma:violate be k-part`** (`main.tex:414-436`): for `k ≥ 1`, `l = 24 k²`, and
`ε ≥ 0`, if `U` is `ε`-far from every quantum `k`-junta, then under a uniform random partition
into `l = 24 k²` parts, `U` is `(ε² / 8)`-far from every quantum `k`-part junta with
probability at least `5 / 6`. -/
theorem lemma_violate_be_k_part {n k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 ≤ ε)
    {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hfar : IsFarFromQuantumKJunta k ε U) :
    (5 / 6 : ℝ) ≤
      ((uniformPartitionPMF n (24 * k ^ 2) (by positivity)).toOuterMeasure
        {part : Fin n → Fin (24 * k ^ 2) | IsFarFromKPartJunta part k (ε ^ 2 / 8) U}).toReal := by
  classical
  set l : ℕ := 24 * k ^ 2 with hl_def
  have hl_pos : 0 < l := by positivity
  have hkl : k ≤ l := by nlinarith
  let Fq : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun T : Finset (Fin n) => influence U.1 Tᶜ ≤ ε ^ 2 / 4
  let Fe : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun T : Finset (Fin n) => influence U.1 Tᶜ ≤ ε ^ 2 / 8
  -- `Fq` is `(k + 1)`-intersecting
  have hFq_int : IsTIntersecting Fq (k + 1) := by
    rw [isTIntersecting_iff]
    intro S hS T hT
    have hS' : influence U.1 Sᶜ ≤ ε ^ 2 / 4 := (Finset.mem_filter.mp hS).2
    have hT' : influence U.1 Tᶜ ≤ ε ^ 2 / 4 := (Finset.mem_filter.mp hT).2
    have hle : influence U.1 (S ∩ T)ᶜ ≤ ε ^ 2 / 2 := by
      rw [Finset.compl_inter]
      exact (influence_union_le U.1 Sᶜ Tᶜ).trans (by linarith)
    by_contra hlt
    push Not at hlt
    have hcard : (S ∩ T).card ≤ k := Nat.lt_succ_iff.mp hlt
    have hgt : ε ^ 2 / 2 < influence U.1 (S ∩ T)ᶜ := lemma_far_from_k_juntas hε hfar hcard
    linarith
  -- Split into Case 1 (`∃ S ∈ Fq, |S| < 2k`) and Case 2 (`∀ S ∈ Fq, 2k ≤ |S|`)
  by_cases hcase : ∃ S ∈ Fq, S.card < 2 * k
  · -- Case 1: some `S ∈ Fq` has `|S| < 2k`. Whenever `part` is injective on `S`,
    -- `U` is `(ε² / 8)`-far from every `k`-part junta w.r.t. `part`.
    obtain ⟨S, hSFq, hScard⟩ := hcase
    have hsub : {part : Fin n → Fin l | Set.InjOn part (S : Set (Fin n))} ⊆
        {part : Fin n → Fin l | IsFarFromKPartJunta part k (ε ^ 2 / 8) U} := by
      intro part hpart
      have hinj : Set.InjOn part (S : Set (Fin n)) := Set.mem_ofPred.mp hpart
      rw [Set.mem_ofPred, isFarFromKPartJunta_iff]
      intro R hRcard
      by_contra hle
      push Not at hle
      let K : Finset (Fin l) := Rᶜ
      have hKcard : K.card = k := by
        rw [Finset.card_compl, Fintype.card_fin, hRcard]
        omega
      have hPU_mem : partUnion part K ∈ Fq := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hcompl : (partUnion part K)ᶜ = partUnion part R := by
          rw [← partUnion_compl, compl_compl]
        rw [hcompl]
        have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
        linarith
      have hinter_ge : k + 1 ≤ (S ∩ partUnion part K).card :=
        isTIntersecting_iff.mp hFq_int S hSFq (partUnion part K) hPU_mem
      have hinter_le : (S ∩ partUnion part K).card ≤ k := by
        have hinj' : Set.InjOn part ((S ∩ partUnion part K : Finset (Fin n)) : Set (Fin n)) :=
          hinj.mono (by
            intro x hx
            exact Finset.mem_coe.mpr (Finset.mem_inter.mp (Finset.mem_coe.mp hx)).1)
        have himg_sub : (S ∩ partUnion part K).image part ⊆ K := by
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
          exact mem_partUnion_iff.mp (Finset.mem_inter.mp hi).2
        calc (S ∩ partUnion part K).card
            = ((S ∩ partUnion part K).image part).card :=
                (Finset.card_image_of_injOn hinj').symm
          _ ≤ K.card := Finset.card_le_card himg_sub
          _ = k := hKcard
      omega
    have hSl : S.card ≤ l := by nlinarith
    have hmono : ((uniformPartitionPMF n l hl_pos).toOuterMeasure
        {part : Fin n → Fin l | Set.InjOn part (S : Set (Fin n))}).toReal ≤
        ((uniformPartitionPMF n l hl_pos).toOuterMeasure
        {part : Fin n → Fin l | IsFarFromKPartJunta part k (ε ^ 2 / 8) U}).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        ((uniformPartitionPMF n l hl_pos).toOuterMeasure.mono hsub)
    have hbound : (5 / 6 : ℝ) ≤ 1 - (S.card : ℝ) ^ 2 / (l : ℝ) := by
      have hS_le : (S.card : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hScard.le
      have hsq : (S.card : ℝ) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by nlinarith
      have hl_real : (l : ℝ) = 24 * (k : ℝ) ^ 2 := by exact_mod_cast (rfl : l = 24 * k ^ 2)
      have hl_pos_r : (0 : ℝ) < (l : ℝ) := by positivity
      have hdiv : (S.card : ℝ) ^ 2 / (l : ℝ) ≤ 1 / 6 := by
        rw [div_le_iff₀ hl_pos_r, hl_real]
        linarith
      linarith
    exact hbound.trans ((descFactorial_div_pow_ge hl_pos hSl).trans
      ((uniform_injOn_prob hl_pos S).symm.le.trans hmono))
  · -- Case 2: every `S ∈ Fq` has `|S| ≥ 2k`, so `Fe` is `2k`-intersecting
    push Not at hcase
    have hFe_int : IsTIntersecting Fe (2 * k) := by
      rw [isTIntersecting_iff]
      intro S hS T hT
      have hS' : influence U.1 Sᶜ ≤ ε ^ 2 / 8 := (Finset.mem_filter.mp hS).2
      have hT' : influence U.1 Tᶜ ≤ ε ^ 2 / 8 := (Finset.mem_filter.mp hT).2
      have hinter_mem : S ∩ T ∈ Fq := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [Finset.compl_inter]
        exact (influence_union_le U.1 Sᶜ Tᶜ).trans (by linarith)
      exact hcase (S ∩ T) hinter_mem
    -- Bound the failure event by union bound over all `K ⊆ [l]` of size `k`
    let good : Set (Fin n → Fin l) :=
      {part : Fin n → Fin l | IsFarFromKPartJunta part k (ε ^ 2 / 8) U}
    have hcompl_sub : goodᶜ ⊆
        ⋃ K ∈ (Finset.univ : Finset (Fin l)).powersetCard k,
          {part : Fin n → Fin l | partUnion part K ∈ Fe} := by
      intro part hbad
      rw [Set.mem_compl_iff, Set.mem_ofPred, isFarFromKPartJunta_iff] at hbad
      push Not at hbad
      obtain ⟨R, hRcard, hRle⟩ := hbad
      refine Set.mem_iUnion₂.mpr ⟨Rᶜ, ?_, ?_⟩
      · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [Finset.card_compl, Fintype.card_fin, hRcard]; omega⟩
      · rw [Set.mem_ofPred]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hcompl : (partUnion part Rᶜ)ᶜ = partUnion part R := by
          rw [← partUnion_compl, compl_compl]
        rwa [hcompl]
    have hfail_le : ((uniformPartitionPMF n l hl_pos).toOuterMeasure goodᶜ).toReal ≤ 1 / 6 := by
      have h1 : ((uniformPartitionPMF n l hl_pos).toOuterMeasure goodᶜ).toReal ≤
          ∑ K ∈ (Finset.univ : Finset (Fin l)).powersetCard k,
            ((uniformPartitionPMF n l hl_pos).toOuterMeasure
              {part : Fin n → Fin l | partUnion part K ∈ Fe}).toReal :=
        (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
          ((uniformPartitionPMF n l hl_pos).toOuterMeasure.mono hcompl_sub)).trans
          (fact_union_bound (uniformPartitionPMF n l hl_pos)
            ((Finset.univ : Finset (Fin l)).powersetCard k)
            (fun K => {part : Fin n → Fin l | partUnion part K ∈ Fe}))
      have hp_le : (k : ℝ) / (l : ℝ) ≤ 1 / ((2 * k : ℕ) + 1 : ℝ) := by
        have hl_r : (l : ℝ) = 24 * (k : ℝ) ^ 2 := by exact_mod_cast (rfl : l = 24 * k ^ 2)
        have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hl_pos_r : (0 : ℝ) < (l : ℝ) := by positivity
        have hd_pos : (0 : ℝ) < ((2 * k : ℕ) + 1 : ℝ) := by positivity
        rw [div_le_div_iff₀ hl_pos_r hd_pos, one_mul, hl_r]
        push_cast
        nlinarith
      have hterm : ∀ K ∈ (Finset.univ : Finset (Fin l)).powersetCard k,
          ((uniformPartitionPMF n l hl_pos).toOuterMeasure
            {part : Fin n → Fin l | partUnion part K ∈ Fe}).toReal ≤
            ((k : ℝ) / (l : ℝ)) ^ (2 * k) := by
        intro K hK
        have hKcard : K.card = k := (Finset.mem_powersetCard.mp hK).2
        rw [uniform_partUnion_prob hl_pos K Fe, hKcard]
        exact pBiasedMeasure_le_pow_of_isTIntersecting (by omega) (by positivity) hp_le hFe_int
      have h2 : (∑ K ∈ (Finset.univ : Finset (Fin l)).powersetCard k,
            ((uniformPartitionPMF n l hl_pos).toOuterMeasure
              {part : Fin n → Fin l | partUnion part K ∈ Fe}).toReal) ≤
          (Nat.choose l k : ℝ) * ((k : ℝ) / (l : ℝ)) ^ (2 * k) := by
        calc (∑ K ∈ (Finset.univ : Finset (Fin l)).powersetCard k,
                ((uniformPartitionPMF n l hl_pos).toOuterMeasure
                  {part : Fin n → Fin l | partUnion part K ∈ Fe}).toReal)
            ≤ ∑ _K ∈ (Finset.univ : Finset (Fin l)).powersetCard k,
                ((k : ℝ) / (l : ℝ)) ^ (2 * k) := Finset.sum_le_sum hterm
          _ = (((Finset.univ : Finset (Fin l)).powersetCard k).card : ℝ) *
                ((k : ℝ) / (l : ℝ)) ^ (2 * k) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ = (Nat.choose l k : ℝ) * ((k : ℝ) / (l : ℝ)) ^ (2 * k) := by
                rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hchoose_le : (Nat.choose l k : ℝ) ≤ (l : ℝ) ^ k := by
        have hnat : Nat.choose l k ≤ l ^ k := by
          have h1 : Nat.choose l k ≤ l.descFactorial k := by
            have := Nat.descFactorial_eq_factorial_mul_choose l k
            have hfac : 1 ≤ k.factorial := Nat.factorial_pos k
            nlinarith
          exact h1.trans (Nat.descFactorial_le_pow l k)
        exact_mod_cast hnat
      have h3 : (Nat.choose l k : ℝ) * ((k : ℝ) / (l : ℝ)) ^ (2 * k) ≤ 1 / 6 := by
        have hstep1 : (Nat.choose l k : ℝ) * ((k : ℝ) / (l : ℝ)) ^ (2 * k) ≤
            (l : ℝ) ^ k * ((k : ℝ) / (l : ℝ)) ^ (2 * k) :=
          mul_le_mul_of_nonneg_right hchoose_le (by positivity)
        have hstep2 : (l : ℝ) ^ k * ((k : ℝ) / (l : ℝ)) ^ (2 * k) = (1 / 24 : ℝ) ^ k := by
          have hl_r : (l : ℝ) = 24 * (k : ℝ) ^ 2 := by exact_mod_cast (rfl : l = 24 * k ^ 2)
          have hk_ne : (k : ℝ) ≠ 0 := by positivity
          have hl_ne : (l : ℝ) ≠ 0 := by positivity
          rw [pow_mul, ← mul_pow]
          congr 1
          rw [hl_r]
          field_simp [hk_ne]
        have hstep3 : (1 / 24 : ℝ) ^ k ≤ 1 / 24 := by
          have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 24)
            (by norm_num : (1 / 24 : ℝ) ≤ 1) hk
          simpa using this
        linarith
      exact h1.trans (h2.trans h3)
    have htot := toOuterMeasure_toReal_add_compl (uniformPartitionPMF n l hl_pos) good
    linarith

/-! ### 5. `proposition:reduction to part juntas` (`main.tex:442-464`) -/

/-- **Proposition `proposition:reduction to part juntas`** (`main.tex:442-464`, general randomized
tester form): given an `l = 24 k²`-partition tester `A` that accepts `ε'`-close `k`-part
juntas w.p. `≥ 5/6` and rejects `ε`-far `k`-part juntas w.p. `≥ 5/6`, sampling a uniform
random partition into `24 k²` parts and invoking `A` yields a quantum `k`-junta tester
distinguishing `√(ε'/2)`-close unitaries from `2 √(2 ε)`-far unitaries with success
probability at least `2 / 3`. -/
theorem proposition_reduction_to_part_juntas {n k : ℕ} (hk : 1 ≤ k)
    {ε ε' : ℝ} (hε0 : 0 ≤ ε) (hε'0 : 0 ≤ ε')
    (A : (Fin n → Fin (24 * k ^ 2)) → Matrix.unitaryGroup (Fin n → Bool) ℂ → PMF Bool)
    (hA_close : ∀ part U, IsCloseToKPartJunta part k ε' U →
      (5 / 6 : ℝ) ≤ (A part U true).toReal)
    (hA_far : ∀ part U, IsFarFromKPartJunta part k ε U →
      (5 / 6 : ℝ) ≤ (A part U false).toReal) :
    let A' : Matrix.unitaryGroup (Fin n → Bool) ℂ → PMF Bool :=
      fun U => (uniformPartitionPMF n (24 * k ^ 2) (by positivity)).bind fun part => A part U
    IsTolerantTester (fun U V : Matrix.unitaryGroup (Fin n → Bool) ℂ => operatorDist U.1 V.1)
      {V | IsQuantumKJunta k V} (Real.sqrt (ε' / 2)) (2 * Real.sqrt (2 * ε)) A' := by
  intro A'
  rw [isTolerantTester_iff]
  have hkl : k ≤ 24 * k ^ 2 := by nlinarith
  have hl_pos : 0 < 24 * k ^ 2 := by positivity
  constructor
  · intro U hclose
    have hclose' : IsCloseToQuantumKJunta k (Real.sqrt (ε' / 2)) U :=
      isCloseToQuantumKJunta_iff.mpr (isEpsClose_iff.mp hclose)
    have hsq : 2 * Real.sqrt (ε' / 2) ^ 2 = ε' := by
      rw [Real.sq_sqrt (by positivity)]; ring
    have hpart_close : ∀ part : Fin n → Fin (24 * k ^ 2), IsCloseToKPartJunta part k ε' U := by
      intro part
      have h := lemma_approximate_be_k_part hkl part hclose'
      rwa [hsq] at h
    have h1 := toOuterMeasure_bind_ge_mul (uniformPartitionPMF n (24 * k ^ 2) hl_pos)
      (fun part => A part U) Set.univ {true} (s₁ := 1) (s₂ := 5 / 6) (by norm_num)
      (by rw [PMF.toOuterMeasure_apply]; simp only [Set.indicator_univ, PMF.tsum_coe,
        ENNReal.toReal_one, le_refl])
      (fun part _ _ => by
        rw [PMF.toOuterMeasure_apply_singleton]
        exact hA_close part U (hpart_close part))
    rw [PMF.toOuterMeasure_apply_singleton] at h1
    linarith
  · intro U hfar
    have hfar' : IsFarFromQuantumKJunta k (2 * Real.sqrt (2 * ε)) U :=
      isFarFromQuantumKJunta_iff.mpr (isEpsFar_iff.mp hfar)
    have hsq : (2 * Real.sqrt (2 * ε)) ^ 2 / 8 = ε := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hviol := lemma_violate_be_k_part hk (by positivity) hfar'
    rw [hsq] at hviol
    have h1 := toOuterMeasure_bind_ge_mul (uniformPartitionPMF n (24 * k ^ 2) hl_pos)
      (fun part => A part U)
      {part | IsFarFromKPartJunta part k ε U} {false}
      (s₁ := 5 / 6) (s₂ := 5 / 6) (by norm_num) hviol
      (fun part _ hmem => by
        rw [PMF.toOuterMeasure_apply_singleton]
        exact hA_far part U (Set.mem_ofPred.mp hmem))
    rw [PMF.toOuterMeasure_apply_singleton] at h1
    linarith

/-- Non-adaptive quantum oracle tester combinator lifting a family of `l`-partition testers
with common seed space `Seed₀` and common query count `q` into a single
`NonAdaptiveUnitaryTester n` with the exact same query count `q` (`main.tex` Proposition
`proposition:reduction to part juntas`). -/
noncomputable def reduceToPartJuntaTester {n l q : ℕ} (hl : 0 < l)
    {Seed₀ : Type} [Fintype Seed₀] [DecidableEq Seed₀]
    (partTester : (Fin n → Fin l) → NonAdaptiveUnitaryTester n)
    (hSeed : ∀ part, (partTester part).Seed = Seed₀)
    (hq : ∀ part, (partTester part).queries = q) :
    NonAdaptiveUnitaryTester n where
  Seed := (Fin n → Fin l) × Seed₀
  fintypeSeed := inferInstance
  decEqSeed := inferInstance
  queries := q
  seedDist := (uniformPartitionPMF n l hl).bind fun part =>
    (partTester part).seedDist.map fun s => (part, cast (hSeed part) s)
  prepState s i := (partTester s.1).prepState (cast (hSeed s.1).symm s.2) (Fin.cast (hq s.1).symm i)
  prepState_norm s _ := (partTester s.1).prepState_norm _ _
  measUnitary s i :=
    (partTester s.1).measUnitary (cast (hSeed s.1).symm s.2) (Fin.cast (hq s.1).symm i)
  postprocess s out :=
    (partTester s.1).postprocess (cast (hSeed s.1).symm s.2)
      (fun j => out (Fin.cast (hq s.1) j))

/-- The query count of `reduceToPartJuntaTester` equals `q`. -/
theorem reduceToPartJuntaTester_queries {n l q : ℕ} (hl : 0 < l)
    {Seed₀ : Type} [Fintype Seed₀] [DecidableEq Seed₀]
    (partTester : (Fin n → Fin l) → NonAdaptiveUnitaryTester n)
    (hSeed : ∀ part, (partTester part).Seed = Seed₀)
    (hq : ∀ part, (partTester part).queries = q) :
    (reduceToPartJuntaTester hl partTester hSeed hq).queries = q := by rfl

/-- The output distribution of `reduceToPartJuntaTester` is the uniform mixture of the
individual partition testers' output distributions. -/
theorem reduceToPartJuntaTester_run {n l q : ℕ} (hl : 0 < l)
    {Seed₀ : Type} [Fintype Seed₀] [DecidableEq Seed₀]
    (partTester : (Fin n → Fin l) → NonAdaptiveUnitaryTester n)
    (hSeed : ∀ part, (partTester part).Seed = Seed₀)
    (hq : ∀ part, (partTester part).queries = q)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    (reduceToPartJuntaTester hl partTester hSeed hq).run U =
      (uniformPartitionPMF n l hl).bind fun part => (partTester part).run U := by
  rw [NonAdaptiveUnitaryTester.run_eq]
  dsimp only [reduceToPartJuntaTester]
  rw [PMF.bind_bind]
  congr 1
  funext part
  rw [PMF.bind_map, NonAdaptiveUnitaryTester.run_eq]
  congr 1
  funext s
  simp only [Function.comp_def]
  have hcast_s : cast (hSeed part).symm (cast (hSeed part) s) = s := by
    cases hSeed part; rfl
  generalize hq_eq : hq part = hq'
  cases hq'
  apply congrArg₂ PMF.map
  · funext out
    simp [hcast_s]
  · ext out
    change (∏ i : Fin (partTester part).queries,
        ENNReal.ofReal (‖((reduceToPartJuntaTester hl partTester hSeed hq).queryState U
          (part, cast (hSeed part) s) i).ofLp (out i)‖ ^ 2)) =
      ∏ i : Fin (partTester part).queries,
        ENNReal.ofReal (‖((partTester part).queryState U s i).ofLp (out i)‖ ^ 2)
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 3
    have hq1 := NonAdaptiveUnitaryTester.queryState_eq
      (reduceToPartJuntaTester hl partTester hSeed hq) U (part, cast (hSeed part) s) i
    have hq2 := NonAdaptiveUnitaryTester.queryState_eq (partTester part) U s i
    have hqEq : (reduceToPartJuntaTester hl partTester hSeed hq).queryState U
        (part, cast (hSeed part) s) i = (partTester part).queryState U s i := by
      rw [hq1, hq2]
      dsimp only [reduceToPartJuntaTester]
      simp [hcast_s]
    exact congrArg (fun v => v.ofLp (out i)) hqEq

/-- **Proposition `proposition:reduction to part juntas` (oracle-tester form)**:
`reduceToPartJuntaTester` preserves exact query complexity `q` and is a `(√(ε'/2), 2 √(2 ε))`
tolerant quantum `k`-junta tester. -/
theorem proposition_reduction_to_part_juntas_tester {n k q : ℕ} (hk : 1 ≤ k)
    {ε ε' : ℝ} (hε0 : 0 ≤ ε) (hε'0 : 0 ≤ ε')
    {Seed₀ : Type} [Fintype Seed₀] [DecidableEq Seed₀]
    (partTester : (Fin n → Fin (24 * k ^ 2)) → NonAdaptiveUnitaryTester n)
    (hSeed : ∀ part, (partTester part).Seed = Seed₀)
    (hq : ∀ part, (partTester part).queries = q)
    (hA_close : ∀ part U, IsCloseToKPartJunta part k ε' U →
      (5 / 6 : ℝ) ≤ ((partTester part).run U true).toReal)
    (hA_far : ∀ part U, IsFarFromKPartJunta part k ε U →
      (5 / 6 : ℝ) ≤ ((partTester part).run U false).toReal) :
    let T := reduceToPartJuntaTester (by positivity) partTester hSeed hq
    T.queries = q ∧
      IsTolerantQuantumJuntaTester k (Real.sqrt (ε' / 2)) (2 * Real.sqrt (2 * ε)) T := by
  intro T
  refine ⟨rfl, ?_⟩
  have h := proposition_reduction_to_part_juntas hk hε0 hε'0
    (fun part U => (partTester part).run U) hA_close hA_far
  rw [isTolerantQuantumJuntaTester_iff]
  rw [isTolerantTester_iff] at h
  rcases h with ⟨hc, hf⟩
  constructor
  · intro U hU
    rw [reduceToPartJuntaTester_run]
    exact hc U (isEpsClose_iff.mpr (isCloseToQuantumKJunta_iff.mp hU))
  · intro U hU
    rw [reduceToPartJuntaTester_run]
    exact hf U (isEpsFar_iff.mpr (isFarFromQuantumKJunta_iff.mp hU))

end Papers.arxiv_2411_02244
