module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrzej Dudek, Jarosław Grytczuk, Andrzej Ruciński, "Largest bipartite sub-matchings of a random
ordered matching or a problem with socks", arXiv:2402.02223v1, https://arxiv.org/abs/2402.02223.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2402_02223.PrefixBounds
public import PaperLib.Probability.Concentration.UniformPermutation

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Concentration of Average Sockuence, Average Edge Length, and Sock Number

Azuma–Hoeffding concentration bounds on `OrderedMatching r n` via the permutation-chopping
pushforward `chopPerm` (`Defs.lean`) and `ProbabilityTheory.perm_azuma_hoeffding`
(`UniformPermutation.lean`), proving the asymptotic almost sure concentration theorems of
Section 1 and Section 2 of Andrzej Dudek, Jarosław Grytczuk, and Andrzej Ruciński,
*Largest bipartite sub-matchings of a random ordered matching or a problem with socks*
(`arXiv:2402.02223v1`, `main.tex`).

## Main declarations

- `Papers.arxiv_2402_02223.OrderedMatching.isPermSwapLipschitz_sockuence`,
  `Papers.arxiv_2402_02223.OrderedMatching.isPermSwapLipschitz_avgSockuence`,
  `Papers.arxiv_2402_02223.OrderedMatching.perm_azuma_hoeffding_matching`: swap-Lipschitz
  bounds (`c = 2 * (r - 1)`) for `sockuence` and `avgSockuence` and Azuma–Hoeffding concentration
  on `uniformMeasure r n`.
- `Papers.arxiv_2402_02223.OrderedMatching.prob_abs_avgSockuence_sub_mean_ge`,
  `Papers.arxiv_2402_02223.OrderedMatching.avgSockuence_tendsto_aas`,
  `Papers.arxiv_2402_02223.OrderedMatching.avgSockuence_two_tendsto_aas`,
  `Papers.arxiv_2402_02223.OrderedMatching.avgSockuence_three_tendsto_aas`: concentration and
  asymptotic almost sure behavior of `avgSockuence` for general `r ≥ 2`, `r = 2`, and `r = 3`.
- `Papers.arxiv_2402_02223.OrderedMatching.avgLength_tendsto_aas`,
  `Papers.arxiv_2402_02223.OrderedMatching.avgLength_two_tendsto_aas`: corresponding
  asymptotic almost sure concentration of `avgLength`.
- `Papers.arxiv_2402_02223.OrderedMatching.sockNumberAsympCoeff`,
  `Papers.arxiv_2402_02223.OrderedMatching.sockNumberAsympCoeff_def`,
  `Papers.arxiv_2402_02223.OrderedMatching.sockNumberAsympCoeff_two`,
  `Papers.arxiv_2402_02223.OrderedMatching.sockNumberAsympCoeff_three`: asymptotic leading
  coefficient `(r - 1) / r^(1/(r-1))` and its exact values at `r = 2` and `r = 3`.
- `Papers.arxiv_2402_02223.OrderedMatching.prob_abs_sockuence_sub_mean_ge`,
  `Papers.arxiv_2402_02223.OrderedMatching.prob_abs_sockNumber_sub_asymp_ge`,
  `Papers.arxiv_2402_02223.OrderedMatching.sockNumber_tendsto_aas`,
  `Papers.arxiv_2402_02223.OrderedMatching.sockNumber_two_tendsto_aas`,
  `Papers.arxiv_2402_02223.OrderedMatching.sockNumber_three_tendsto_aas`: finite-sample union
  bound and asymptotic almost sure concentration of `sockNumber` (general `r ≥ 2`, `r = 2`, and
  `r = 3`).

## Source correspondence

- `main.tex`:
  - Section 1 (`lines 330–403`): `thm1:r=2`, `thm2:r=2`, `thm1:general`, `thm2:general`, `r = 3`
    asymptotics (`line 376`), `thm1:r=2,L`, and `thm1:general,L`.
  - Section 2 (`lines 407–419`, `lines 438–529`): `azuma`, swap-Lipschitz observation
    (`line 418`), and proofs of `thm1:general` and `thm2:general`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_02223

open Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace OrderedMatching

/-! ### 1. Swap-Lipschitz Bounds and Permutation Azuma–Hoeffding on Random Matchings -/

section SwapLipschitzAndAzuma

private lemma card_filter_subset_le_min {r n : ℕ} (M : OrderedMatching r n) (k : ℕ) :
    r * #(M.parts.filter (· ⊆ prefixFinset (r * n) k)) ≤ min k (r * n) := by
  have hdisj : (M.parts.filter (· ⊆ prefixFinset (r * n) k) :
      Set (Finset (Fin (r * n)))).PairwiseDisjoint id := fun e₁ he₁ e₂ he₂ hne ↦
    M.toFinpartition.disjoint (Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).1
      (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).1 hne
  have hbi : (M.parts.filter (· ⊆ prefixFinset (r * n) k)).biUnion id ⊆
      prefixFinset (r * n) k := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨e, he, hxe⟩
    exact (Finset.mem_filter.mp he).2 hxe
  have hcard_bi : #((M.parts.filter (· ⊆ prefixFinset (r * n) k)).biUnion id) =
      r * #(M.parts.filter (· ⊆ prefixFinset (r * n) k)) := by
    have hsum_r : ∑ u ∈ M.parts.filter (· ⊆ prefixFinset (r * n) k), #(id u) =
        ∑ _u ∈ M.parts.filter (· ⊆ prefixFinset (r * n) k), r :=
      Finset.sum_congr rfl fun e he ↦ M.card_mem_parts (Finset.mem_filter.mp he).1
    rw [Finset.card_biUnion hdisj, hsum_r, Finset.sum_const, smul_eq_mul, mul_comm]
  calc r * #(M.parts.filter (· ⊆ prefixFinset (r * n) k))
      = #((M.parts.filter (· ⊆ prefixFinset (r * n) k)).biUnion id) := hcard_bi.symm
    _ ≤ #(prefixFinset (r * n) k) := Finset.card_le_card hbi
    _ = min k (r * n) := card_prefixFinset (r * n) k

private lemma sockuence_cast_eq_sub {r n : ℕ} (M : OrderedMatching r n) (k : ℕ) :
    (M.sockuence k : ℝ) =
      (min k (r * n) : ℝ) -
        (r : ℝ) * (#(M.parts.filter (· ⊆ prefixFinset (r * n) k)) : ℝ) := by
  rw [M.sockuence_eq_sub_mul_card_subset k, Nat.cast_sub (card_filter_subset_le_min M k),
    Nat.cast_mul]
  push_cast
  rfl

private lemma card_filter_chopPerm_eq (r n k : ℕ) (π : Equiv.Perm (Fin (r * n))) :
    #((chopPerm r n π).parts.filter (· ⊆ prefixFinset (r * n) k)) =
      #((baseMatching r n).parts.filter
        (fun f ↦ f.map π.toEmbedding ⊆ prefixFinset (r * n) k)) := by
  classical
  symm
  refine Finset.card_bij (fun f _ ↦ f.map π.toEmbedding) (fun f hf ↦ ?_)
    (fun f₁ _ f₂ _ h ↦ Finset.map_inj.mp h) (fun e he ↦ ?_)
  · rcases Finset.mem_filter.mp hf with ⟨hfM, hfSub⟩
    refine Finset.mem_filter.mpr ⟨?_, hfSub⟩
    rw [chopPerm_def, mem_parts_smul_iff]
    exact ⟨f, hfM, rfl⟩
  · rcases Finset.mem_filter.mp he with ⟨heM, heSub⟩
    rw [chopPerm_def, mem_parts_smul_iff] at heM
    rcases heM with ⟨f, hfM, rfl⟩
    exact ⟨f, Finset.mem_filter.mpr ⟨hfM, heSub⟩, rfl⟩

private lemma mem_prefix_swap_iff {N : ℕ} {P : Finset (Fin N)} {π : Equiv.Perm (Fin N)}
    {i j : Fin N} (hiff : π i ∈ P ↔ π j ∈ P) (x : Fin N) :
    π (Equiv.swap i j x) ∈ P ↔ π x ∈ P := by
  by_cases hxi : x = i
  · rw [hxi, Equiv.swap_apply_left]; exact hiff.symm
  · by_cases hxj : x = j
    · rw [hxj, Equiv.swap_apply_right]; exact hiff
    · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]

private lemma card_filter_baseMatching_le_swap_add_one {r n : ℕ}
    (π : Equiv.Perm (Fin (r * n))) (i j : Fin (r * n)) (k : ℕ) :
    #((baseMatching r n).parts.filter
        (fun f ↦ f.map π.toEmbedding ⊆ prefixFinset (r * n) k)) ≤
      #((baseMatching r n).parts.filter
        (fun f ↦ f.map (π * Equiv.swap i j).toEmbedding ⊆ prefixFinset (r * n) k)) + 1 := by
  classical
  let M₀ := baseMatching r n
  let P := prefixFinset (r * n) k
  let A : Finset (Fin (r * n)) → Prop := fun f ↦ f.map π.toEmbedding ⊆ P
  let A' : Finset (Fin (r * n)) → Prop := fun f ↦ f.map (π * Equiv.swap i j).toEmbedding ⊆ P
  have hsub_of : ∀ u : Fin (r * n),
      (∀ f ∈ M₀.parts, A f → ¬ A' f → u ∈ f) →
      #(M₀.parts.filter A) ≤ #(M₀.parts.filter A') + 1 := by
    intro u hu
    have hflt : M₀.parts.filter A ⊆ insert (M₀.toFinpartition.part u) (M₀.parts.filter A') := by
      intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hfM, hAf⟩
      by_cases hA'f : A' f
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hfM, hA'f⟩)
      · rw [M₀.toFinpartition.part_eq_of_mem (parts_def M₀ ▸ hfM) (hu f hfM hAf hA'f)]
        exact Finset.mem_insert_self _ _
    exact (Finset.card_le_card hflt).trans (Finset.card_insert_le _ _)
  have hmem_of : ∀ u v : Fin (r * n), π u ∈ P → π v ∉ P →
      Equiv.swap u v = Equiv.swap i j →
      ∀ f ∈ M₀.parts, A f → ¬ A' f → u ∈ f := by
    intro u v huP hvP hsw f _ hAf hA'f
    rw [Finset.not_subset] at hA'f
    rcases hA'f with ⟨y, hy, hyP⟩
    rcases Finset.mem_map.mp hy with ⟨x, hxf, rfl⟩
    have hxP : π x ∈ P := hAf (Finset.mem_map.mpr ⟨x, hxf, rfl⟩)
    change π (Equiv.swap i j x) ∉ P at hyP
    rw [← hsw] at hyP
    have hswap_ne : Equiv.swap u v x ≠ x := by
      intro heq
      rw [heq] at hyP
      exact hyP hxP
    by_cases hxu : x = u
    · exact hxu ▸ hxf
    · have hxv : x = v := by
        by_contra hxv
        exact hswap_ne (Equiv.swap_apply_of_ne_of_ne hxu hxv)
      exact absurd (hxv ▸ hxP) hvP
  by_cases hi : π i ∈ P
  · by_cases hj : π j ∈ P
    · have hiff : ∀ x, π (Equiv.swap i j x) ∈ P ↔ π x ∈ P :=
        mem_prefix_swap_iff ⟨fun _ ↦ hj, fun _ ↦ hi⟩
      have heq : M₀.parts.filter A = M₀.parts.filter A' := by
        ext f
        simp only [Finset.mem_filter, A, A', Finset.subset_iff, Finset.mem_map,
          Equiv.coe_toEmbedding, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
          Equiv.Perm.mul_apply, hiff]
      rw [heq]
      exact Nat.le_add_right _ 1
    · exact hsub_of i (hmem_of i j hi hj rfl)
  · by_cases hj : π j ∈ P
    · exact hsub_of j (hmem_of j i hj hi (Equiv.swap_comm j i))
    · have hiff : ∀ x, π (Equiv.swap i j x) ∈ P ↔ π x ∈ P :=
        mem_prefix_swap_iff ⟨fun h ↦ absurd h hi, fun h ↦ absurd h hj⟩
      have heq : M₀.parts.filter A = M₀.parts.filter A' := by
        ext f
        simp only [Finset.mem_filter, A, A', Finset.subset_iff, Finset.mem_map,
          Equiv.coe_toEmbedding, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
          Equiv.Perm.mul_apply, hiff]
      rw [heq]
      exact Nat.le_add_right _ 1

/-- For `2 ≤ r` and any prefix `k`, the map `π ↦ x_k(chopPerm r n π)` is
`2 * (r - 1)`-swap-Lipschitz on `Equiv.Perm (Fin (r * n))`. -/
theorem isPermSwapLipschitz_sockuence {r n : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    IsPermSwapLipschitz (2 * ((r : ℝ) - 1))
      (fun π : Equiv.Perm (Fin (r * n)) ↦ ((chopPerm r n π).sockuence k : ℝ)) := by
  rw [isPermSwapLipschitz_iff]
  intro π i j
  let s : Equiv.Perm (Fin (r * n)) := Equiv.swap i j
  let c1 : ℕ := #((baseMatching r n).parts.filter
    (fun f ↦ f.map π.toEmbedding ⊆ prefixFinset (r * n) k))
  let c2 : ℕ := #((baseMatching r n).parts.filter
    (fun f ↦ f.map (π * s).toEmbedding ⊆ prefixFinset (r * n) k))
  have hle1 : c1 ≤ c2 + 1 := card_filter_baseMatching_le_swap_add_one π i j k
  have hle2 : c2 ≤ c1 + 1 := by
    have h := card_filter_baseMatching_le_swap_add_one (π * s) i j k
    simpa [s, mul_assoc, Equiv.swap_mul_self] using h
  have hdiff_c : |(c1 : ℝ) - (c2 : ℝ)| ≤ 1 := by
    have h1R : (c1 : ℝ) ≤ (c2 : ℝ) + 1 := by exact_mod_cast hle1
    have h2R : (c2 : ℝ) ≤ (c1 : ℝ) + 1 := by exact_mod_cast hle2
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hsock : ((chopPerm r n (π * s)).sockuence k : ℝ) - ((chopPerm r n π).sockuence k : ℝ) =
      (r : ℝ) * ((c1 : ℝ) - (c2 : ℝ)) := by
    rw [sockuence_cast_eq_sub, sockuence_cast_eq_sub, card_filter_chopPerm_eq,
      card_filter_chopPerm_eq]
    change (min k (r * n) : ℝ) - (r : ℝ) * (c2 : ℝ) -
        ((min k (r * n) : ℝ) - (r : ℝ) * (c1 : ℝ)) = (r : ℝ) * ((c1 : ℝ) - (c2 : ℝ))
    ring
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  calc |((chopPerm r n (π * s)).sockuence k : ℝ) - ((chopPerm r n π).sockuence k : ℝ)|
      = |(r : ℝ) * ((c1 : ℝ) - (c2 : ℝ))| := by rw [hsock]
    _ = (r : ℝ) * |(c1 : ℝ) - (c2 : ℝ)| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
    _ ≤ (r : ℝ) * 1 := mul_le_mul_of_nonneg_left hdiff_c (Nat.cast_nonneg r)
    _ ≤ 2 * ((r : ℝ) - 1) := by linarith

/-- For `2 ≤ r` and `1 ≤ n`, the average sockuence `π ↦ (chopPerm r n π).avgSockuence` is
`2 * (r - 1)`-swap-Lipschitz on `Equiv.Perm (Fin (r * n))`. -/
theorem isPermSwapLipschitz_avgSockuence {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) :
    IsPermSwapLipschitz (2 * ((r : ℝ) - 1))
      (fun π : Equiv.Perm (Fin (r * n)) ↦ (chopPerm r n π).avgSockuence) := by
  rw [isPermSwapLipschitz_iff]
  intro π i j
  have hrn_pos : 0 < r * n := Nat.mul_pos (by omega) hn
  have hrnR_pos : (0 : ℝ) < ((r * n : ℕ) : ℝ) := Nat.cast_pos.mpr hrn_pos
  simp_rw [avgSockuence_def]
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hrnR_pos, div_le_iff₀ hrnR_pos]
  calc |∑ k ∈ Finset.Icc 1 (r * n),
          (((chopPerm r n (π * Equiv.swap i j)).sockuence k : ℝ) -
            ((chopPerm r n π).sockuence k : ℝ))|
      ≤ ∑ k ∈ Finset.Icc 1 (r * n),
          |((chopPerm r n (π * Equiv.swap i j)).sockuence k : ℝ) -
            ((chopPerm r n π).sockuence k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 (r * n), (2 * ((r : ℝ) - 1)) := Finset.sum_le_sum fun k _ ↦
          isPermSwapLipschitz_sockuence hr k π i j
    _ = (2 * ((r : ℝ) - 1)) * ((r * n : ℕ) : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]

/-- Permutation Azuma–Hoeffding inequality transferred to `uniformMeasure r n` via `chopPerm`:
for `1 ≤ r`, `1 ≤ n`, `0 < c`, `0 ≤ η`, and any observable `f : OrderedMatching r n → ℝ` whose
pullback along `chopPerm r n` is `c`-swap-Lipschitz,
`(uniformMeasure r n).real {M | η ≤ |f M - E[f]|} ≤ 2 * exp (-2 * η^2 / (c^2 * (r * n)))`. -/
theorem perm_azuma_hoeffding_matching {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    {c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η) {f : OrderedMatching r n → ℝ}
    (hf : IsPermSwapLipschitz c (fun π ↦ f (chopPerm r n π))) :
    (uniformMeasure r n).real
        {M : OrderedMatching r n | η ≤ |f M - ∫ N, f N ∂uniformMeasure r n|} ≤
      2 * Real.exp (-2 * η ^ 2 / (c ^ 2 * ((r * n : ℕ) : ℝ))) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin (r * n))) := ⊤
  let _ : MeasurableSingletonClass (Equiv.Perm (Fin (r * n))) := ⟨fun _ ↦ trivial⟩
  have hmap : (Equiv.Perm.uniformMeasure (Fin (r * n))).map (chopPerm r n) = uniformMeasure r n :=
    map_chopPerm_uniformMeasure r n
  have hmeas : Measurable (chopPerm r n) := measurable_of_countable _
  have hAEm : AEStronglyMeasurable f (uniformMeasure r n) :=
    (measurable_of_countable f).stronglyMeasurable.aestronglyMeasurable
  have hint : ∫ N, f N ∂uniformMeasure r n =
      ∫ π, f (chopPerm r n π) ∂Equiv.Perm.uniformMeasure (Fin (r * n)) := by
    rw [← hmap, MeasureTheory.integral_map hmeas.aemeasurable (hmap ▸ hAEm)]
  let S : Set (OrderedMatching r n) :=
    {M : OrderedMatching r n | η ≤ |f M - ∫ N, f N ∂uniformMeasure r n|}
  have hS_meas : MeasurableSet S := (Set.toFinite S).measurableSet
  have hprob_eq : (uniformMeasure r n).real S =
      (Equiv.Perm.uniformMeasure (Fin (r * n))).real
        {π : Equiv.Perm (Fin (r * n)) |
          η ≤ |f (chopPerm r n π) -
            ∫ σ, f (chopPerm r n σ) ∂Equiv.Perm.uniformMeasure (Fin (r * n))|} := by
    rw [← hmap, measureReal_def, Measure.map_apply hmeas hS_meas, ← measureReal_def]
    congr 1
    ext π
    simp [S, hint]
  rw [hprob_eq]
  have hcard : 0 < Fintype.card (Fin (r * n)) := by
    rw [Fintype.card_fin]
    exact Nat.mul_pos hr hn
  have hbound := ProbabilityTheory.perm_azuma_hoeffding hcard hc hf hη
  simpa [Fintype.card_fin] using hbound

end SwapLipschitzAndAzuma

/-! ### 2. Concentration of Average Sockuence and Average Edge Length -/

section AverageConcentration

private lemma tendsto_measureReal_one_of_compl_le {r : ℕ}
    (S : ∀ n, Set (OrderedMatching r n)) (g : ℕ → ℝ)
    (hle : ∀ᶠ n in Filter.atTop, (uniformMeasure r n).real (S n)ᶜ ≤ g n)
    (hg : Filter.Tendsto g Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ (uniformMeasure r n).real (S n)) Filter.atTop (nhds 1) := by
  have hcompl_tendsto :
      Filter.Tendsto (fun n ↦ (uniformMeasure r n).real (S n)ᶜ) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
      (Eventually.of_forall fun n ↦ measureReal_nonneg) hle
  have hsub : (fun n ↦ (uniformMeasure r n).real (S n)) =
      fun n ↦ 1 - (uniformMeasure r n).real (S n)ᶜ := by
    funext n
    have hm : MeasurableSet (S n) := (Set.toFinite (S n)).measurableSet
    have hprob := MeasureTheory.measureReal_compl (μ := uniformMeasure r n) hm
    simp_rw [measureReal_def] at hprob ⊢
    rw [measure_univ, ENNReal.toReal_one] at hprob
    linarith
  rw [hsub]
  simpa using tendsto_const_nhds.sub hcompl_tendsto

/-- Finite-sample tail bound for `avgSockuence` (`2 ≤ r`, `1 ≤ n`, `0 ≤ η`):
`P(|X̄^{(r)} - E[X̄^{(r)}]| ≥ η) ≤ 2 * exp (-2 * η^2 / ((2 * (r - 1))^2 * (r * n)))`. -/
theorem prob_abs_avgSockuence_sub_mean_ge {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n)
    {η : ℝ} (hη : 0 ≤ η) :
    (uniformMeasure r n).real
        {M : OrderedMatching r n |
          η ≤ |M.avgSockuence - ∫ N, N.avgSockuence ∂uniformMeasure r n|} ≤
      2 * Real.exp (-2 * η ^ 2 / ((2 * ((r : ℝ) - 1)) ^ 2 * ((r * n : ℕ) : ℝ))) := by
  have hc : 0 < 2 * ((r : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  exact perm_azuma_hoeffding_matching (by omega) hn hc hη (isPermSwapLipschitz_avgSockuence hr hn)

/-- Asymptotic almost sure concentration of `avgSockuence` for `2 ≤ r`: for every
`ω : ℕ → ℝ` with `ω n → ∞`, `P(|X̄^{(r)} - (r - 1) * r * n / (2 * (r + 1))| ≤ ω n * √n) → 1`. -/
theorem avgSockuence_tendsto_aas {r : ℕ} (hr : 2 ≤ r) {ω : ℕ → ℝ}
    (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ (uniformMeasure r n).real
        {M : OrderedMatching r n |
          |M.avgSockuence - ((r - 1 : ℝ) * (r * n : ℝ)) / (2 * ((r : ℝ) + 1))| ≤
            ω n * Real.sqrt (n : ℝ)})
      Filter.atTop (nhds 1) := by
  have hrR_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_sub_pos : 0 < (r : ℝ) - 1 := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by linarith
  have hden_pos : 0 < 8 * ((r : ℝ) - 1) ^ 2 * (r : ℝ) := by positivity
  let S (n : ℕ) : Set (OrderedMatching r n) :=
    {M : OrderedMatching r n |
      |M.avgSockuence - ((r - 1 : ℝ) * (r * n : ℝ)) / (2 * ((r : ℝ) + 1))| ≤
        ω n * Real.sqrt (n : ℝ)}
  let g (n : ℕ) : ℝ := 2 * Real.exp (-(ω n) ^ 2 / (8 * ((r : ℝ) - 1) ^ 2 * (r : ℝ)))
  have hle : ∀ᶠ n in Filter.atTop, (uniformMeasure r n).real (S n)ᶜ ≤ g n := by
    have hω2 : ∀ᶠ n in Filter.atTop, 2 ≤ ω n := hω.eventually_ge_atTop 2
    have hn1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
    filter_upwards [hω2, hn1] with n hωn hn
    have hsqrt_ge1 : 1 ≤ Real.sqrt (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      simpa using Real.sqrt_le_sqrt this
    have hω_nonneg : 0 ≤ ω n := by linarith
    let η : ℝ := (1 / 2) * ω n * Real.sqrt (n : ℝ)
    have hη_nonneg : 0 ≤ η := by positivity
    have hmean_diff :
        |∫ N, N.avgSockuence ∂uniformMeasure r n -
            ((r - 1 : ℝ) * (r * n : ℝ)) / (2 * ((r : ℝ) + 1))| ≤ η := by
      rw [integral_avgSockuence (by omega) hn]
      have hdiff_eq :
          ((r - 1 : ℝ) * (r * n + 1 : ℝ)) / (2 * (r + 1 : ℝ)) -
              ((r - 1 : ℝ) * (r * n : ℝ)) / (2 * ((r : ℝ) + 1)) =
            ((r : ℝ) - 1) / (2 * ((r : ℝ) + 1)) := by
        field_simp [hr1_pos.ne']
        ring
      rw [hdiff_eq, abs_of_nonneg (div_nonneg hr_sub_pos.le (by linarith))]
      have hconst_le : ((r : ℝ) - 1) / (2 * ((r : ℝ) + 1)) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      have hη_ge1 : 1 ≤ η := by
        dsimp [η]
        nlinarith
      linarith
    have hsub : (S n)ᶜ ⊆ {M : OrderedMatching r n |
        η ≤ |M.avgSockuence - ∫ N, N.avgSockuence ∂uniformMeasure r n|} := by
      intro M hM
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, S] at hM
      simp only [Set.mem_ofPred_eq]
      have htri : |M.avgSockuence - ((r - 1 : ℝ) * (r * n : ℝ)) / (2 * ((r : ℝ) + 1))| ≤
          |M.avgSockuence - ∫ N, N.avgSockuence ∂uniformMeasure r n| +
            |∫ N, N.avgSockuence ∂uniformMeasure r n -
              ((r - 1 : ℝ) * (r * n : ℝ)) / (2 * ((r : ℝ) + 1))| :=
        abs_sub_le _ _ _
      have h2η : ω n * Real.sqrt (n : ℝ) = 2 * η := by dsimp [η]; ring
      linarith
    have hprob := (measureReal_mono hsub (measure_ne_top _ _)).trans
      (prob_abs_avgSockuence_sub_mean_ge hr hn hη_nonneg)
    have hexp_eq :
        -2 * η ^ 2 / ((2 * ((r : ℝ) - 1)) ^ 2 * ((r * n : ℕ) : ℝ)) =
          -(ω n) ^ 2 / (8 * ((r : ℝ) - 1) ^ 2 * (r : ℝ)) := by
      have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hnR_pos.le
      have hcast : ((r * n : ℕ) : ℝ) = (r : ℝ) * (n : ℝ) := by push_cast; rfl
      dsimp [η]
      rw [hcast, mul_pow, mul_pow, hsq]
      field_simp [hr_sub_pos.ne', hr_pos.ne', hnR_pos.ne']
      ring
    rwa [hexp_eq] at hprob
  have hg_tendsto : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have hsq : Filter.Tendsto (fun n ↦ (ω n) ^ 2) Filter.atTop Filter.atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hω
    have hdiv : Filter.Tendsto (fun n ↦ (ω n) ^ 2 / (8 * ((r : ℝ) - 1) ^ 2 * (r : ℝ)))
        Filter.atTop Filter.atTop :=
      hsq.atTop_div_const hden_pos
    have hneg : Filter.Tendsto (fun n ↦ -(ω n) ^ 2 / (8 * ((r : ℝ) - 1) ^ 2 * (r : ℝ)))
        Filter.atTop Filter.atBot := by
      simp_rw [neg_div]
      exact tendsto_neg_atTop_atBot.comp hdiv
    have hexp : Filter.Tendsto (fun n ↦ Real.exp (-(ω n) ^ 2 / (8 * ((r : ℝ) - 1) ^ 2 * (r : ℝ))))
        Filter.atTop (nhds 0) := Real.tendsto_exp_atBot.comp hneg
    simpa [g] using tendsto_const_nhds.mul hexp
  exact tendsto_measureReal_one_of_compl_le S g hle hg_tendsto

/-- Asymptotic almost sure concentration of `avgSockuence` for `r = 2`: for every `ω : ℕ → ℝ`
with `ω n → ∞`, `P(|X̄ - n / 3| ≤ ω n * √n) → 1`. -/
theorem avgSockuence_two_tendsto_aas {ω : ℕ → ℝ}
    (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ (uniformMeasure 2 n).real
        {M : OrderedMatching 2 n | |M.avgSockuence - (n : ℝ) / 3| ≤ ω n * Real.sqrt (n : ℝ)})
      Filter.atTop (nhds 1) := by
  have h := avgSockuence_tendsto_aas (r := 2) (by omega) hω
  simpa [show ∀ n : ℕ, ((2 - 1 : ℝ) * (2 * (n : ℝ))) / (2 * ((2 : ℝ) + 1)) = (n : ℝ) / 3 from
    fun n ↦ by ring] using h

/-- Asymptotic almost sure concentration of `avgSockuence` for `r = 3`: for every `ω : ℕ → ℝ`
with `ω n → ∞`, `P(|X̄^{(3)} - (3 / 4) * n| ≤ ω n * √n) → 1`. -/
theorem avgSockuence_three_tendsto_aas {ω : ℕ → ℝ}
    (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ (uniformMeasure 3 n).real
        {M : OrderedMatching 3 n |
          |M.avgSockuence - (3 / 4 : ℝ) * (n : ℝ)| ≤ ω n * Real.sqrt (n : ℝ)})
      Filter.atTop (nhds 1) := by
  have h := avgSockuence_tendsto_aas (r := 3) (by omega) hω
  simpa [show ∀ n : ℕ, ((3 - 1 : ℝ) * (3 * (n : ℝ))) / (2 * ((3 : ℝ) + 1)) =
      (3 / 4 : ℝ) * (n : ℝ) from fun n ↦ by ring] using h

/-- Asymptotic almost sure concentration of `avgLength` for `2 ≤ r`: for every `ω : ℕ → ℝ`
with `ω n → ∞`, `P(|L̄^{(r)} - (r - 1) * r^2 * n / (2 * (r + 1))| ≤ ω n * √n) → 1`. -/
theorem avgLength_tendsto_aas {r : ℕ} (hr : 2 ≤ r) {ω : ℕ → ℝ}
    (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ (uniformMeasure r n).real
        {M : OrderedMatching r n |
          |M.avgLength - ((r - 1 : ℝ) * (r : ℝ) ^ 2 * (n : ℝ)) / (2 * ((r : ℝ) + 1))| ≤
            ω n * Real.sqrt (n : ℝ)})
      Filter.atTop (nhds 1) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hω_div : Filter.Tendsto (fun n ↦ ω n / (r : ℝ)) Filter.atTop Filter.atTop :=
    hω.atTop_div_const hr_pos
  have hbase := avgSockuence_tendsto_aas hr hω_div
  refine hbase.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  congr 1
  ext M
  simp only [Set.mem_ofPred_eq]
  rw [M.avgLength_eq_mul_avgSockuence (by omega) (by omega)]
  have hmul : ((r - 1 : ℝ) * (r : ℝ) ^ 2 * (n : ℝ)) / (2 * ((r : ℝ) + 1)) =
      (r : ℝ) * (((r - 1 : ℝ) * (r * n : ℝ)) / (2 * ((r : ℝ) + 1))) := by ring
  rw [hmul, ← mul_sub, abs_mul, abs_of_pos hr_pos,
    show (ω n / (r : ℝ)) * Real.sqrt (n : ℝ) = (ω n * Real.sqrt (n : ℝ)) / (r : ℝ) by ring,
    le_div_iff₀' hr_pos]

/-- Asymptotic almost sure concentration of `avgLength` for `r = 2`: for every `ω : ℕ → ℝ`
with `ω n → ∞`, `P(|L̄ - 2 * n / 3| ≤ ω n * √n) → 1`. -/
theorem avgLength_two_tendsto_aas {ω : ℕ → ℝ}
    (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ (uniformMeasure 2 n).real
        {M : OrderedMatching 2 n | |M.avgLength - 2 * (n : ℝ) / 3| ≤ ω n * Real.sqrt (n : ℝ)})
      Filter.atTop (nhds 1) := by
  have h := avgLength_tendsto_aas (r := 2) (by omega) hω
  simpa [show ∀ n : ℕ, ((2 - 1 : ℝ) * (2 : ℝ) ^ 2 * (n : ℝ)) / (2 * ((2 : ℝ) + 1)) =
    2 * (n : ℝ) / 3 from fun n ↦ by ring] using h

end AverageConcentration

/-! ### 3. Concentration of Sock Number and `r = 3` Specializations -/

section SockNumberConcentration

/-- Asymptotic leading coefficient `(r - 1) / r ^ (1 / (r - 1))` for `sockNumber` of a random
ordered `r`-matching. -/
@[expose] noncomputable def sockNumberAsympCoeff (r : ℕ) : ℝ :=
  ((r : ℝ) - 1) / (r : ℝ) ^ ((1 : ℝ) / ((r : ℝ) - 1))

/-- Definitional unfolding of `sockNumberAsympCoeff`. -/
lemma sockNumberAsympCoeff_def (r : ℕ) :
    sockNumberAsympCoeff r = ((r : ℝ) - 1) / (r : ℝ) ^ ((1 : ℝ) / ((r : ℝ) - 1)) :=
  rfl

/-- Exact asymptotic coefficient of `sockNumber` for `r = 2`: `sockNumberAsympCoeff 2 = 1 / 2`. -/
theorem sockNumberAsympCoeff_two : sockNumberAsympCoeff 2 = 1 / 2 := by
  rw [sockNumberAsympCoeff_def]
  norm_num

/-- Exact asymptotic coefficient of `sockNumber` for `r = 3`:
`sockNumberAsympCoeff 3 = 2 * √3 / 3`. -/
theorem sockNumberAsympCoeff_three : sockNumberAsympCoeff 3 = 2 * Real.sqrt 3 / 3 := by
  rw [sockNumberAsympCoeff_def]
  have hexp : (1 : ℝ) / (((3 : ℕ) : ℝ) - 1) = 1 / 2 := by norm_num
  rw [hexp, ← Real.sqrt_eq_rpow]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  push_cast
  field_simp [hne]
  nlinarith

/-- Finite-sample tail bound for the `k`-th sockuence entry (`2 ≤ r`, `1 ≤ n`, `0 ≤ η`):
`P(|X_k^{(r)} - E[X_k^{(r)}]| ≥ η) ≤ 2 * exp (-2 * η^2 / ((2 * (r - 1))^2 * (r * n)))`. -/
theorem prob_abs_sockuence_sub_mean_ge {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n)
    {η : ℝ} (hη : 0 ≤ η) (k : ℕ) :
    (uniformMeasure r n).real
        {M : OrderedMatching r n |
          η ≤ |(M.sockuence k : ℝ) - ∫ N, (N.sockuence k : ℝ) ∂uniformMeasure r n|} ≤
      2 * Real.exp (-2 * η ^ 2 / ((2 * ((r : ℝ) - 1)) ^ 2 * ((r * n : ℕ) : ℝ))) := by
  have hc : 0 < 2 * ((r : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  exact perm_azuma_hoeffding_matching (by omega) hn hc hη (isPermSwapLipschitz_sockuence hr k)

/-- Finite-sample union-bound tail estimate for `sockNumber` (`2 ≤ r`, `2 ≤ n`, and
`r ≤ (1/2) * (4 * r * √r) * √(n * log n)`):
`P(|y - sockNumberAsympCoeff r * n| ≥ 4 * r * √r * √(n * log n)) ≤ (r * n + 1) * 2 / n^2`. -/
theorem prob_abs_sockNumber_sub_asymp_ge {r n : ℕ} (hr : 2 ≤ r) (hn : 2 ≤ n)
    (hle : (r : ℝ) ≤ (1 / 2) * (4 * (r : ℝ) * Real.sqrt (r : ℝ)) *
      Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :
    (uniformMeasure r n).real
        {M : OrderedMatching r n |
          4 * (r : ℝ) * Real.sqrt (r : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
            |(M.sockNumber : ℝ) - sockNumberAsympCoeff r * (n : ℝ)|} ≤
      ((r : ℝ) * (n : ℝ) + 1) * 2 / (n : ℝ) ^ 2 := by
  let C : ℝ := 4 * (r : ℝ) * Real.sqrt (r : ℝ)
  let η : ℝ := (1 / 2) * C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  let R : ℝ := sockNumberAsympCoeff r
  have hrR_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hη_nonneg : 0 ≤ η := le_trans hr_pos.le hle
  let B (k : ℕ) : Set (OrderedMatching r n) :=
    {M : OrderedMatching r n |
      η ≤ |(M.sockuence k : ℝ) - ∫ N, (N.sockuence k : ℝ) ∂uniformMeasure r n|}
  have hsub :
      {M : OrderedMatching r n | C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
        |(M.sockNumber : ℝ) - R * (n : ℝ)|} ⊆
      ⋃ k ∈ Finset.Icc 1 (r * n), B k := by
    intro M hM
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc] at hM ⊢
    have h2η : C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) = 2 * η := by dsimp [η]; ring
    rw [h2η] at hM
    rcases le_total 0 ((M.sockNumber : ℝ) - R * (n : ℝ)) with hpos | hneg
    · rw [abs_of_nonneg hpos] at hM
      obtain ⟨k, hk, hkeq⟩ := M.exists_sockuence_eq_sockNumber (by nlinarith : 1 ≤ r * n)
      rw [Finset.mem_Icc] at hk
      refine ⟨k, hk, ?_⟩
      have hmax := integral_sockuence_le_max_add hr hn hk.2
      rw [mul_div_right_comm, ← sockNumberAsympCoeff_def r] at hmax
      have hdiff : η ≤ (M.sockuence k : ℝ) - ∫ N, (N.sockuence k : ℝ) ∂uniformMeasure r n := by
        have hkR : (M.sockuence k : ℝ) = (M.sockNumber : ℝ) := by exact_mod_cast hkeq
        change η ≤ (M.sockuence k : ℝ) - ∫ N, (N.sockuence k : ℝ) ∂uniformMeasure r n
        linarith
      exact hdiff.trans (le_abs_self _)
    · rw [abs_of_nonpos hneg] at hM
      let k₀ : ℕ := optimalPrefix r n
      have hk₀1 : 1 ≤ k₀ := one_le_optimalPrefix hr (by omega)
      have hk₀2 : k₀ ≤ r * n := optimalPrefix_le_mul hr (by omega)
      refine ⟨k₀, ⟨hk₀1, hk₀2⟩, ?_⟩
      have hge := integral_sockuence_optimalPrefix_ge hr (by omega : 1 ≤ n)
      rw [mul_div_right_comm, ← sockNumberAsympCoeff_def r] at hge
      have hsock_le : (M.sockuence k₀ : ℝ) ≤ (M.sockNumber : ℝ) := by
        exact_mod_cast M.sockuence_le_sockNumber k₀
      have hdiff :
          η ≤ (∫ N, (N.sockuence k₀ : ℝ) ∂uniformMeasure r n) - (M.sockuence k₀ : ℝ) := by
        linarith
      exact hdiff.trans (by rw [abs_sub_comm]; exact le_abs_self _)
  have hterm : ∀ k ∈ Finset.Icc 1 (r * n),
      (uniformMeasure r n).real (B k) ≤ 2 / (n : ℝ) ^ 2 := by
    intro k _
    have hprob := prob_abs_sockuence_sub_mean_ge hr (by omega : 1 ≤ n) hη_nonneg k
    have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := by
      apply Real.log_nonneg
      exact_mod_cast (by omega : 1 ≤ n)
    have hη_sq : η ^ 2 = 4 * (r : ℝ) ^ 3 * (n : ℝ) * Real.log (n : ℝ) := by
      have hsr : (Real.sqrt (r : ℝ)) ^ 2 = (r : ℝ) := Real.sq_sqrt hr_pos.le
      have hsnl : (Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ^ 2 = (n : ℝ) * Real.log (n : ℝ) :=
        Real.sq_sqrt (mul_nonneg hn_pos.le hlog_nonneg)
      dsimp [η, C]
      rw [mul_pow, mul_pow, mul_pow, hsr, hsnl]
      ring
    have hr1_pos : 0 < (r : ℝ) - 1 := by linarith
    have hexp_eq :
        -2 * η ^ 2 / ((2 * ((r : ℝ) - 1)) ^ 2 * ((r * n : ℕ) : ℝ)) =
          -((2 * (r : ℝ) ^ 2 / ((r : ℝ) - 1) ^ 2) * Real.log (n : ℝ)) := by
      have hcast : ((r * n : ℕ) : ℝ) = (r : ℝ) * (n : ℝ) := by push_cast; rfl
      rw [hη_sq, hcast]
      field_simp [hr1_pos.ne', hr_pos.ne', hn_pos.ne']
      ring
    have hcoeff_ge : 2 ≤ 2 * (r : ℝ) ^ 2 / ((r : ℝ) - 1) ^ 2 := by
      have hsq_pos : 0 < ((r : ℝ) - 1) ^ 2 := pow_pos hr1_pos 2
      rw [le_div_iff₀ hsq_pos]
      nlinarith
    have hexp_le : -((2 * (r : ℝ) ^ 2 / ((r : ℝ) - 1) ^ 2) * Real.log (n : ℝ)) ≤
        -(2 * Real.log (n : ℝ)) := by
      nlinarith
    have hreal_exp :
        Real.exp (-2 * η ^ 2 / ((2 * ((r : ℝ) - 1)) ^ 2 * ((r * n : ℕ) : ℝ))) ≤
          1 / (n : ℝ) ^ 2 := by
      rw [hexp_eq]
      calc Real.exp (-((2 * (r : ℝ) ^ 2 / ((r : ℝ) - 1) ^ 2) * Real.log (n : ℝ)))
          ≤ Real.exp (-(2 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr hexp_le
        _ = (Real.exp (Real.log (n : ℝ) * 2))⁻¹ := by rw [Real.exp_neg, mul_comm]
        _ = ((Real.exp (Real.log (n : ℝ))) ^ 2)⁻¹ := by rw [Real.exp_mul, Real.rpow_two]
        _ = 1 / (n : ℝ) ^ 2 := by rw [Real.exp_log hn_pos, one_div]
    calc (uniformMeasure r n).real (B k)
        ≤ 2 * Real.exp (-2 * η ^ 2 / ((2 * ((r : ℝ) - 1)) ^ 2 * ((r * n : ℕ) : ℝ))) := hprob
      _ ≤ 2 * (1 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hreal_exp (by norm_num)
      _ = 2 / (n : ℝ) ^ 2 := by ring
  have hfin : (uniformMeasure r n).real (⋃ k ∈ Finset.Icc 1 (r * n), B k) ≤
      ∑ k ∈ Finset.Icc 1 (r * n), (uniformMeasure r n).real (B k) := by
    have hm : ∀ k ∈ Finset.Icc 1 (r * n), uniformMeasure r n (B k) ≠ ⊤ := fun _ _ ↦
      measure_ne_top _ _
    have hmeas_union := MeasureTheory.measure_biUnion_finset_le (μ := uniformMeasure r n)
      (Finset.Icc 1 (r * n)) B
    simp_rw [measureReal_def]
    rw [← ENNReal.toReal_sum hm]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hm) hmeas_union
  calc (uniformMeasure r n).real
        {M : OrderedMatching r n | C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
          |(M.sockNumber : ℝ) - R * (n : ℝ)|}
      ≤ (uniformMeasure r n).real (⋃ k ∈ Finset.Icc 1 (r * n), B k) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ k ∈ Finset.Icc 1 (r * n), (uniformMeasure r n).real (B k) := hfin
    _ ≤ ∑ _k ∈ Finset.Icc 1 (r * n), (2 / (n : ℝ) ^ 2) := Finset.sum_le_sum hterm
    _ = ((r : ℝ) * (n : ℝ)) * (2 / (n : ℝ) ^ 2) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        push_cast
        rfl
    _ ≤ ((r : ℝ) * (n : ℝ) + 1) * 2 / (n : ℝ) ^ 2 := by
        have h1 : ((r : ℝ) * (n : ℝ)) * (2 / (n : ℝ) ^ 2) =
            ((r : ℝ) * (n : ℝ)) * 2 / (n : ℝ) ^ 2 := by ring
        rw [h1]
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Asymptotic almost sure concentration of `sockNumber` for `2 ≤ r`: there exists `C > 0` such
that `P(|y - sockNumberAsympCoeff r * n| ≤ C * √(n * log n)) → 1`. -/
theorem sockNumber_tendsto_aas {r : ℕ} (hr : 2 ≤ r) :
    ∃ C > 0, Filter.Tendsto (fun n ↦ (uniformMeasure r n).real
        {M : OrderedMatching r n |
          |(M.sockNumber : ℝ) - sockNumberAsympCoeff r * (n : ℝ)| ≤
            C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))})
      Filter.atTop (nhds 1) := by
  let C : ℝ := 4 * (r : ℝ) * Real.sqrt (r : ℝ)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, ?_⟩
  let S (n : ℕ) : Set (OrderedMatching r n) :=
    {M : OrderedMatching r n |
      |(M.sockNumber : ℝ) - sockNumberAsympCoeff r * (n : ℝ)| ≤
        C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))}
  let g (n : ℕ) : ℝ := ((r : ℝ) * (n : ℝ) + 1) * 2 / (n : ℝ) ^ 2
  have hle : ∀ᶠ n in Filter.atTop, (uniformMeasure r n).real (S n)ᶜ ≤ g n := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hexp_lt : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog4 : 1 < Real.log 4 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hexp_lt
    have hlogn : 1 < (n : ℝ) * Real.log (n : ℝ) := by
      have h4_le : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hlog_sq : Real.log 4 ≤ Real.log ((n : ℝ) ^ 2) :=
        Real.log_le_log (by norm_num) h4_le
      rw [Real.log_pow, Nat.cast_ofNat] at hlog_sq
      nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ (n : ℝ))]
    have hsqrt_nlog : 1 ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      simpa using Real.sqrt_le_sqrt hlogn.le
    have hsqrt_r : 1 ≤ Real.sqrt (r : ℝ) := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
      simpa using Real.sqrt_le_sqrt this
    have hr_le : (r : ℝ) ≤ (1 / 2) * C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      dsimp [C]
      nlinarith
    have hsub : (S n)ᶜ ⊆ {M : OrderedMatching r n |
        C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
          |(M.sockNumber : ℝ) - sockNumberAsympCoeff r * (n : ℝ)|} := by
      intro M hM
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, S] at hM
      exact hM.le
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      (prob_abs_sockNumber_sub_asymp_ge hr hn hr_le)
  have hg_tendsto : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hrew : ∀ᶠ n : ℕ in Filter.atTop,
        g n = 2 * (r : ℝ) * (n : ℝ)⁻¹ + 2 * ((n : ℝ)⁻¹) ^ 2 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      dsimp [g]
      field_simp [hn_ne]
    refine Filter.Tendsto.congr' (hrew.mono fun _ h ↦ h.symm) ?_
    simpa using (tendsto_const_nhds.mul hinv).add (tendsto_const_nhds.mul (hinv.pow 2))
  exact tendsto_measureReal_one_of_compl_le S g hle hg_tendsto

/-- Asymptotic almost sure concentration of `sockNumber` for `r = 2`: there exists `C > 0` such
that `P(|y - n / 2| ≤ C * √(n * log n)) → 1`. -/
theorem sockNumber_two_tendsto_aas :
    ∃ C > 0, Filter.Tendsto (fun n ↦ (uniformMeasure 2 n).real
        {M : OrderedMatching 2 n |
          |(M.sockNumber : ℝ) - (n : ℝ) / 2| ≤ C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))})
      Filter.atTop (nhds 1) := by
  obtain ⟨C, hC, h⟩ := sockNumber_tendsto_aas (r := 2) (by omega)
  refine ⟨C, hC, ?_⟩
  refine h.congr' (Eventually.of_forall fun n ↦ ?_)
  congr 1
  ext M
  simp only [Set.mem_ofPred_eq, sockNumberAsympCoeff_two]
  rw [show (1 / 2 : ℝ) * (n : ℝ) = (n : ℝ) / 2 by ring]

/-- Asymptotic almost sure concentration of `sockNumber` for `r = 3`: there exists `C > 0` such
that `P(|Y^{(3)} - (2 * √3 / 3) * n| ≤ C * √(n * log n)) → 1`. -/
theorem sockNumber_three_tendsto_aas :
    ∃ C > 0, Filter.Tendsto (fun n ↦ (uniformMeasure 3 n).real
        {M : OrderedMatching 3 n |
          |(M.sockNumber : ℝ) - (2 * Real.sqrt 3 / 3) * (n : ℝ)| ≤
            C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))})
      Filter.atTop (nhds 1) := by
  obtain ⟨C, hC, h⟩ := sockNumber_tendsto_aas (r := 3) (by omega)
  refine ⟨C, hC, ?_⟩
  refine h.congr' (Eventually.of_forall fun n ↦ ?_)
  congr 1
  ext M
  simp only [Set.mem_ofPred_eq, sockNumberAsympCoeff_three]

end SockNumberConcentration

end OrderedMatching

end Papers.arxiv_2402_02223
