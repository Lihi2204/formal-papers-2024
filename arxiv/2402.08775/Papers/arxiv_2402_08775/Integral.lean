module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thorben Tröbst, Rajan Udwani, "Almost Tight
   Bounds for Online Hypergraph Matching", arXiv:2402.08775, https://arxiv.org/abs/2402.08775.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2402_08775.Defs
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Embedding.Set
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Integral Online Hypergraph Matching: Folklore Bound, Yao's Principle, and Phase Families

This module formalizes the first part of Section 3 (`main.tex:146-223`) of Thorben Tröbst and
Rajan Udwani, *Almost Tight Bounds for Online Hypergraph Matching* (`arXiv:2402.08775`), under
standard Lean axioms.

## Main definitions

* `Papers.arxiv_2402_08775.greedyAlg`: the greedy online hypergraph matching algorithm.
* `Papers.arxiv_2402_08775.bestRandCompetitiveRatio`,
  `Papers.arxiv_2402_08775.bestDetDistCompetitiveRatio`: worst-case randomized and
  distributional deterministic competitive ratios for Yao's principle.
* `Papers.arxiv_2402_08775.PhaseFamily`: phase-structured red/blue adversarial distribution
  capturing both `G_k` and `H_k`.

## Main results

* `Papers.arxiv_2402_08775.folklore_integral_matching` (`main.tex:151-154`): greedy achieves
  competitive ratio `1 / k`, and no deterministic online algorithm achieves ratio `> 1 / k`.
* `Papers.arxiv_2402_08775.yao_principle` (`lem:yao`, `main.tex:167-172`): Yao's principle
  `α ≤ β` between randomized worst-case and deterministic distributional competitive ratios.
* `Papers.arxiv_2402_08775.PhaseFamily.expectedDetSize_le` and
  `Papers.arxiv_2402_08775.PhaseFamily.not_isRandCompetitive_of_ge`: master upper bound
  `2 - 2 ^ (1 - m) < 2` on expected matching size for any phase-structured adversarial family.
-/

open scoped ENNReal

public section

namespace Papers.arxiv_2402_08775

/-! ### Theorem (Folklore): `1 / k`-competitiveness of greedy and deterministic optimality -/

section Folklore

variable {V : Type*}

/-- The greedy deterministic online hypergraph matching algorithm (`main.tex:157`): include every
arriving hyperedge that is disjoint from all previously included hyperedges. -/
def greedyAlg (V : Type*) [DecidableEq V] : DetAlg V where
  choose _ matched e := decide (Disjoint matched e)

/-- Greedy is `1 / k`-competitive on every rank-`k` arrival sequence for `k ≥ 1`
(`main.tex:151-162`). -/
theorem greedyAlg_isDetRankCompetitive [DecidableEq V] {k : ℕ} (hk : 1 ≤ k) :
    IsDetRankCompetitive k (greedyAlg V) (1 / (k : ℝ)) := by
  rw [isDetRankCompetitive_iff]
  intro arrivals hrank
  rw [isRankK_iff] at hrank
  obtain ⟨Mstar, hMstar, hMcard⟩ := exists_isEdgeMatching_card_eq_optMatchingSize arrivals
  rw [isEdgeMatching_iff] at hMstar
  rw [← hMcard]
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [one_div, inv_mul_le_iff₀ hkpos]
  suffices hnat : Mstar.card ≤ k * ((greedyAlg V).runMatching arrivals).card by
    exact_mod_cast hnat
  set G := (greedyAlg V).runMatching arrivals
  set M_emp := Mstar.filter fun j ↦ arrivals[j.1] = ∅
  set M_ne := Mstar.filter fun j ↦ (arrivals[j.1]).Nonempty
  set G_emp := G.filter fun j ↦ arrivals[j.1] = ∅
  set G_ne := G.filter fun j ↦ (arrivals[j.1]).Nonempty
  have hM_split : Mstar.card = M_emp.card + M_ne.card := by
    have hdisj : Disjoint M_emp M_ne := by
      refine Finset.disjoint_left.mpr fun j hj1 hj2 ↦ ?_
      rw [Finset.mem_filter] at hj1 hj2
      exact hj2.2.ne_empty hj1.2
    have hunion : M_emp ∪ M_ne = Mstar := by
      ext j
      simp only [Finset.mem_union, M_emp, M_ne, Finset.mem_filter, Finset.nonempty_iff_ne_empty]
      tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hG_split : G.card = G_emp.card + G_ne.card := by
    have hdisj : Disjoint G_emp G_ne := by
      refine Finset.disjoint_left.mpr fun j hj1 hj2 ↦ ?_
      rw [Finset.mem_filter] at hj1 hj2
      exact hj2.2.ne_empty hj1.2
    have hunion : G_emp ∪ G_ne = G := by
      ext j
      simp only [Finset.mem_union, G_emp, G_ne, Finset.mem_filter, Finset.nonempty_iff_ne_empty]
      tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hEmp : M_emp.card ≤ G_emp.card := by
    refine Finset.card_le_card fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨?_, hj.2⟩
    rw [DetAlg.mem_runMatching_iff, DetAlg.runChoices_getElem _ _ j.2, onlineStep_eq_true_iff]
    have hdisj : Disjoint ((greedyAlg V).matchedVerts (arrivals.take j.1)) arrivals[j.1] := by
      rw [hj.2]
      exact Finset.disjoint_empty_right _
    exact ⟨decide_eq_true hdisj, hdisj⟩
  have hInter : ∀ j ∈ M_ne, ∃ v ∈ arrivals[j.1], v ∈ (greedyAlg V).matchedVerts arrivals := by
    intro j hj
    rw [Finset.mem_filter] at hj
    by_cases hmem : j ∈ G
    · obtain ⟨v, hv⟩ := hj.2
      refine ⟨v, hv, ?_⟩
      rw [DetAlg.matchedVerts_eq_biUnion_runMatching]
      exact Finset.mem_biUnion.mpr ⟨j, hmem, hv⟩
    · have hnot : ¬ Disjoint ((greedyAlg V).matchedVerts (arrivals.take j.1)) arrivals[j.1] := by
        intro hdisj
        apply hmem
        rw [DetAlg.mem_runMatching_iff, DetAlg.runChoices_getElem _ _ j.2, onlineStep_eq_true_iff]
        exact ⟨decide_eq_true hdisj, hdisj⟩
      obtain ⟨v, hvm, hve⟩ := Finset.not_disjoint_iff.mp hnot
      exact ⟨v, hve, (greedyAlg V).matchedVerts_take_subset arrivals j.1 hvm⟩
  have hNe : M_ne.card ≤ ((greedyAlg V).matchedVerts arrivals).card := by
    classical
    let f : M_ne → (greedyAlg V).matchedVerts arrivals := fun j ↦
      ⟨(hInter j.1 j.2).choose, (hInter j.1 j.2).choose_spec.2⟩
    have hinj : Function.Injective f := by
      intro a b hab
      by_contra hne
      have hne' : a.1 ≠ b.1 := fun h ↦ hne (Subtype.ext h)
      have haM : a.1 ∈ Mstar := (Finset.mem_filter.mp a.2).1
      have hbM : b.1 ∈ Mstar := (Finset.mem_filter.mp b.2).1
      have hdisj : Disjoint arrivals[a.1.1] arrivals[b.1.1] := hMstar haM hbM hne'
      have hva : (f a).1 ∈ arrivals[a.1.1] := (hInter a.1 a.2).choose_spec.1
      have hvb : (f a).1 ∈ arrivals[b.1.1] := hab ▸ (hInter b.1 b.2).choose_spec.1
      exact Finset.disjoint_left.mp hdisj hva hvb
    calc M_ne.card = Fintype.card M_ne := (Fintype.card_coe M_ne).symm
      _ ≤ Fintype.card ((greedyAlg V).matchedVerts arrivals) := Fintype.card_le_of_injective f hinj
      _ = ((greedyAlg V).matchedVerts arrivals).card := Fintype.card_coe _
  have hMatched : ((greedyAlg V).matchedVerts arrivals).card ≤ k * G_ne.card := by
    rw [DetAlg.matchedVerts_eq_biUnion_runMatching]
    have hbi : G.biUnion (fun j ↦ arrivals[j.1]) = G_ne.biUnion (fun j ↦ arrivals[j.1]) := by
      ext v
      simp only [Finset.mem_biUnion, G_ne, Finset.mem_filter]
      constructor
      · rintro ⟨j, hjG, hv⟩
        exact ⟨j, ⟨hjG, ⟨v, hv⟩⟩, hv⟩
      · rintro ⟨j, ⟨hjG, _⟩, hv⟩
        exact ⟨j, hjG, hv⟩
    rw [hbi]
    calc (G_ne.biUnion (fun j ↦ arrivals[j.1])).card
        ≤ ∑ j ∈ G_ne, (arrivals[j.1]).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ G_ne, k := Finset.sum_le_sum fun j _ ↦ hrank _ (List.getElem_mem j.2)
      _ = k * G_ne.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hEmpK : M_emp.card ≤ k * G_emp.card :=
    hEmp.trans (Nat.le_mul_of_pos_left G_emp.card hk)
  calc Mstar.card = M_emp.card + M_ne.card := hM_split
    _ ≤ k * G_emp.card + k * G_ne.card := Nat.add_le_add hEmpK (hNe.trans hMatched)
    _ = k * (G_emp.card + G_ne.card) := (Nat.mul_add k _ _).symm
    _ = k * G.card := by rw [hG_split]

/-- Greedy is `1 / k`-competitive on `k`-uniform instances for `k ≥ 1` (`main.tex:151-154`). -/
theorem greedyAlg_isDetCompetitive [DecidableEq V] {k : ℕ} (hk : 1 ≤ k) :
    IsDetCompetitive k (greedyAlg V) (1 / (k : ℝ)) :=
  (greedyAlg_isDetRankCompetitive hk).isDetCompetitive

/-- No deterministic online algorithm achieves competitive ratio strictly greater than `1 / k` on
`k`-uniform instances whenever the offline vertex set has at least `k * k` vertices
(`main.tex:153, 164`). -/
theorem not_detCompetitive_of_gt_inv_of_emb [DecidableEq V] {k : ℕ} (hk : 1 ≤ k)
    (emb : Fin k × Fin k ↪ V) {c : ℝ} (hc : 1 / (k : ℝ) < c) (A : DetAlg V) :
    ¬ IsDetCompetitive k A c := by
  intro hcomp
  rw [isDetCompetitive_iff] at hcomp
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hcpos : 0 < c := lt_trans (by positivity) hc
  let e0 : Finset V := Finset.univ.image fun i : Fin k ↦ emb (i, ⟨0, hk⟩)
  have he0_card : e0.card = k := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b h
      exact (Prod.mk.inj (emb.injective h)).1
  have hu0 : IsKUniform k [e0] := by
    rw [isKUniform_iff]
    intro e he
    simp only [List.mem_singleton] at he
    exact he ▸ he0_card
  have hopt0 : 1 ≤ optMatchingSize [e0] := by
    have hM := isEdgeMatching_singleton [e0] ⟨0, by simp⟩
    simpa using hM.card_le_optMatchingSize
  have hpick0 : (A.runChoices [e0])[0]'(by simp) = true := by
    by_contra hfalse
    have hf : (A.runChoices [e0])[0]'(by simp) = false := Bool.eq_false_iff.mpr hfalse
    have hempty : A.runMatching [e0] = ∅ := by
      ext j
      simp only [DetAlg.mem_runMatching_iff, Finset.notMem_empty, iff_false]
      have hj0 : j.1 = 0 := by
        have hjlt := j.2
        simp only [List.length_cons, List.length_nil] at hjlt
        omega
      simp only [hj0, hf, Bool.false_eq_true, not_false_eq_true]
    have h0 := hcomp [e0] hu0
    rw [hempty, Finset.card_empty, Nat.cast_zero] at h0
    have hopt0' : (1 : ℝ) ≤ (optMatchingSize [e0] : ℝ) := by exact_mod_cast hopt0
    nlinarith
  let cols : List (Finset V) :=
    List.ofFn fun i : Fin k ↦ Finset.univ.image fun j : Fin k ↦ emb (i, j)
  let seq : List (Finset V) := e0 :: cols
  have hseq_len : seq.length = k + 1 := by simp [seq, cols]
  have hseq_unif : IsKUniform k seq := by
    rw [isKUniform_iff]
    intro e he
    simp only [seq, cols, List.mem_cons, List.mem_ofFn] at he
    rcases he with rfl | ⟨i, rfl⟩
    · exact he0_card
    · rw [Finset.card_image_of_injective]
      · simp
      · intro a b h
        exact (Prod.mk.inj (emb.injective h)).2
  have hopt_seq : k ≤ optMatchingSize seq := by
    let M : Finset (Fin seq.length) :=
      Finset.univ.image fun i : Fin k ↦ ⟨i.1 + 1, by omega⟩
    have hM_card : M.card = k := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b h
        exact Fin.ext (by simpa using congrArg Fin.val h)
    have hM_match : IsEdgeMatching seq M := by
      rw [isEdgeMatching_iff]
      intro a ha b hb hne
      simp only [Finset.mem_coe, M, Finset.mem_image, Finset.mem_univ, true_and] at ha hb
      rcases ha with ⟨ia, rfl⟩
      rcases hb with ⟨ib, rfl⟩
      have hiab : ia ≠ ib := fun h ↦ hne (by subst h; rfl)
      simp only [seq, cols, List.getElem_cons_succ, List.getElem_ofFn]
      refine Finset.disjoint_left.mpr fun v hva hvb ↦ ?_
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hva hvb
      rcases hva with ⟨ja, rfl⟩
      rcases hvb with ⟨jb, hEq⟩
      exact hiab (Prod.mk.inj (emb.injective hEq)).1.symm
    exact hM_card ▸ hM_match.card_le_optMatchingSize
  have hA_card : (A.runMatching seq).card ≤ 1 := by
    have h0mem : ⟨0, by omega⟩ ∈ A.runMatching seq := by
      rw [DetAlg.mem_runMatching_iff]
      have htk := A.runChoices_take seq 1
      have hseq1 : seq.take 1 = [e0] := rfl
      rw [hseq1] at htk
      have hget : (A.runChoices seq)[0]'(by rw [A.length_runChoices, hseq_len]; omega) =
          ((A.runChoices seq).take 1)[0]'(by rw [htk]; simp) := by
        simp [List.getElem_take]
      rw [hget]
      simpa [htk] using hpick0
    have hsub : A.runMatching seq ⊆ {⟨0, by omega⟩} := by
      intro j hj
      rw [Finset.mem_singleton]
      by_contra hjne
      have hjpos : 0 < j.1 := Nat.pos_of_ne_zero fun h ↦ hjne (Fin.ext h)
      have hdisj :=
        isEdgeMatching_iff.mp (A.isEdgeMatching_runMatching seq) h0mem hj (Ne.symm hjne)
      have hjlt : j.1 - 1 < k := by omega
      have hv0 : emb (⟨j.1 - 1, hjlt⟩, ⟨0, hk⟩) ∈ seq[0]'(by omega) := by
        simp only [seq, List.getElem_cons_zero, e0, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨⟨j.1 - 1, hjlt⟩, rfl⟩
      have hvj : emb (⟨j.1 - 1, hjlt⟩, ⟨0, hk⟩) ∈ seq[j.1] := by
        have hidx : seq[j.1] = cols[j.1 - 1]'(by simp [cols, hjlt]) := by
          rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hjpos) with ⟨m, hm⟩
          simp [seq, hm]
        rw [hidx]
        simp only [cols, List.getElem_ofFn, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨⟨0, hk⟩, rfl⟩
      exact Finset.disjoint_left.mp hdisj hv0 hvj
    exact (Finset.card_le_card hsub).trans (by simp)
  have hbound := hcomp seq hseq_unif
  have hopt_r : (k : ℝ) ≤ (optMatchingSize seq : ℝ) := by exact_mod_cast hopt_seq
  have hA_r : ((A.runMatching seq).card : ℝ) ≤ 1 := by exact_mod_cast hA_card
  have hck : 1 < c * (k : ℝ) := (div_lt_iff₀ hkpos).mp hc |>.trans_eq' (by ring)
  nlinarith

/-- No deterministic online algorithm beats competitive ratio `1 / k` on any infinite vertex set
(`main.tex:153, 164`). -/
theorem not_detCompetitive_of_gt_inv [DecidableEq V] [Infinite V] {k : ℕ} (hk : 1 ≤ k)
    {c : ℝ} (hc : 1 / (k : ℝ) < c) (A : DetAlg V) :
    ¬ IsDetCompetitive k A c := by
  let emb : Fin k × Fin k ↪ V :=
    (finProdFinEquiv.toEmbedding.trans (Fin.valEmbedding (n := k * k))).trans
      (Infinite.natEmbedding V)
  exact not_detCompetitive_of_gt_inv_of_emb hk emb hc A

/-- **Theorem (Folklore, `main.tex:151-154`)**: for every `k ≥ 2` and every infinite vertex set
`V`, there exists a `1 / k`-competitive deterministic online algorithm (`greedyAlg V`) for the
`k`-uniform online hypergraph matching problem, and no deterministic online algorithm achieves a
competitive ratio strictly greater than `1 / k`. -/
theorem folklore_integral_matching (V : Type*) [DecidableEq V] [Infinite V] {k : ℕ} (hk : 2 ≤ k) :
    (∃ A : DetAlg V, IsDetCompetitive k A (1 / (k : ℝ))) ∧
      ∀ (A : DetAlg V) (c : ℝ), 1 / (k : ℝ) < c → ¬ IsDetCompetitive k A c :=
  ⟨⟨greedyAlg V, greedyAlg_isDetCompetitive (by omega)⟩,
    fun A _ hc ↦ not_detCompetitive_of_gt_inv (by omega) hc A⟩

end Folklore

/-! ### Lemma (Yao's Principle, `lem:yao`, `main.tex:167-172`) -/

section Yao

variable {V : Type*}

/-- Expected integral matching size of a deterministic algorithm `A` against a finite distribution
`ν` over instances `inst : ι → List (Finset V)`. -/
noncomputable def expectedDetSize [DecidableEq V] {ι : Type*} [Fintype ι] (ν : PMF ι)
    (inst : ι → List (Finset V)) (A : DetAlg V) : ℝ :=
  ∑ i : ι, (ν i).toReal * ((A.runMatching (inst i)).card : ℝ)

/-- Expected offline optimum matching size under a finite distribution `ν` over instances. -/
noncomputable def expectedOpt {ι : Type*} [Fintype ι] (ν : PMF ι)
    (inst : ι → List (Finset V)) : ℝ :=
  ∑ i : ι, (ν i).toReal * (optMatchingSize (inst i) : ℝ)

/-- The best competitive ratio `α` achievable by any randomized online algorithm for `k`-uniform
online hypergraph matching on `V` (`main.tex:168`). -/
noncomputable def bestRandCompetitiveRatio (V : Type*) [DecidableEq V] (k : ℕ) : ℝ :=
  sSup {c : ℝ | ∃ μ : RandAlg V, IsRandCompetitive k μ c}

/-- The best competitive ratio `β` achievable by any deterministic online algorithm against a
fixed distribution `ν` over instances `inst` (`main.tex:169-170`). -/
noncomputable def bestDetDistCompetitiveRatio [DecidableEq V] {ι : Type*} [Fintype ι]
    (ν : PMF ι) (inst : ι → List (Finset V)) : ℝ :=
  sSup {c : ℝ | ∃ A : DetAlg V, c * expectedOpt ν inst ≤ expectedDetSize ν inst A}

/-- Equation lemma for `expectedDetSize`. -/
theorem expectedDetSize_eq [DecidableEq V] {ι : Type*} [Fintype ι] (ν : PMF ι)
    (inst : ι → List (Finset V)) (A : DetAlg V) :
    expectedDetSize ν inst A =
      ∑ i : ι, (ν i).toReal * ((A.runMatching (inst i)).card : ℝ) := by rfl

/-- Equation lemma for `expectedOpt`. -/
theorem expectedOpt_eq {ι : Type*} [Fintype ι] (ν : PMF ι)
    (inst : ι → List (Finset V)) :
    expectedOpt ν inst = ∑ i : ι, (ν i).toReal * (optMatchingSize (inst i) : ℝ) := by rfl

/-- `expectedOpt ν inst` is strictly positive whenever some instance in `ν.support` has
positive offline optimum matching size. -/
theorem expectedOpt_pos {ι : Type*} [Fintype ι] (ν : PMF ι)
    (inst : ι → List (Finset V)) {i₀ : ι} (hi₀ : i₀ ∈ ν.support)
    (hpos : 0 < optMatchingSize (inst i₀)) :
    0 < expectedOpt ν inst := by
  rw [expectedOpt_eq]
  have hterm_nn : ∀ i ∈ (Finset.univ : Finset ι),
      0 ≤ (ν i).toReal * (optMatchingSize (inst i) : ℝ) := fun i _ ↦
    mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have hterm_pos : 0 < (ν i₀).toReal * (optMatchingSize (inst i₀) : ℝ) := by
    have hν_pos : 0 < (ν i₀).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff ν i₀).mp hi₀) (PMF.apply_ne_top ν i₀)
    exact mul_pos hν_pos (Nat.cast_pos.mpr hpos)
  exact lt_of_lt_of_le hterm_pos
    (Finset.single_le_sum hterm_nn (Finset.mem_univ i₀))

/-- Equation lemma for `bestRandCompetitiveRatio`. -/
theorem bestRandCompetitiveRatio_eq (V : Type*) [DecidableEq V] (k : ℕ) :
    bestRandCompetitiveRatio V k =
      sSup {c : ℝ | ∃ μ : RandAlg V, IsRandCompetitive k μ c} := by rfl

/-- Equation lemma for `bestDetDistCompetitiveRatio`. -/
theorem bestDetDistCompetitiveRatio_eq [DecidableEq V] {ι : Type*} [Fintype ι]
    (ν : PMF ι) (inst : ι → List (Finset V)) :
    bestDetDistCompetitiveRatio ν inst =
      sSup {c : ℝ | ∃ A : DetAlg V, c * expectedOpt ν inst ≤ expectedDetSize ν inst A} := by
  rfl

private lemma sum_toReal_pmf {ι : Type*} [Fintype ι] (ν : PMF ι) :
    (∑ i : ι, (ν i).toReal) = 1 := by
  have htsum : (∑ i : ι, ν i) = 1 := by simpa only [tsum_fintype] using ν.tsum_coe
  rw [← ENNReal.toReal_sum fun i _ ↦ PMF.apply_ne_top ν i, htsum, ENNReal.toReal_one]

private lemma integrable_expectedDetSize [DecidableEq V] {ι : Type*} [Fintype ι] (ν : PMF ι)
    (inst : ι → List (Finset V)) (μ : RandAlg V) :
    let _ : MeasurableSpace μ.Ω := μ.instMeas
    MeasureTheory.Integrable (fun ω ↦ expectedDetSize ν inst (μ.alg ω)) μ.prob := by
  let _ : MeasurableSpace μ.Ω := μ.instMeas
  have hint : ∀ i : ι, MeasureTheory.Integrable
      (fun ω ↦ (ν i).toReal * (((μ.alg ω).runMatching (inst i)).card : ℝ)) μ.prob :=
    fun i ↦ (μ.integrable_card (inst i)).const_mul _
  have hs : ∀ s : Finset ι, MeasureTheory.Integrable
      (fun ω ↦ ∑ i ∈ s, (ν i).toReal * (((μ.alg ω).runMatching (inst i)).card : ℝ)) μ.prob := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hint a).add ih
  simpa only [expectedDetSize] using hs Finset.univ

private lemma sum_mul_expectedMatchingSize_eq_integral [DecidableEq V] {ι : Type*} [Fintype ι]
    (ν : PMF ι) (inst : ι → List (Finset V)) (μ : RandAlg V) :
    let _ : MeasurableSpace μ.Ω := μ.instMeas
    (∑ i : ι, (ν i).toReal * μ.expectedMatchingSize (inst i)) =
      ∫ ω, expectedDetSize ν inst (μ.alg ω) ∂μ.prob := by
  let _ : MeasurableSpace μ.Ω := μ.instMeas
  have hint : ∀ i : ι, MeasureTheory.Integrable
      (fun ω ↦ (ν i).toReal * (((μ.alg ω).runMatching (inst i)).card : ℝ)) μ.prob :=
    fun i ↦ (μ.integrable_card (inst i)).const_mul _
  have hs_int : ∀ t : Finset ι, MeasureTheory.Integrable
      (fun ω ↦ ∑ i ∈ t, (ν i).toReal * (((μ.alg ω).runMatching (inst i)).card : ℝ)) μ.prob := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert b t hb iht =>
      simp_rw [Finset.sum_insert hb]
      exact (hint b).add iht
  have hsum_int : ∀ s : Finset ι,
      (∑ i ∈ s, ∫ ω, (ν i).toReal * (((μ.alg ω).runMatching (inst i)).card : ℝ) ∂μ.prob) =
        ∫ ω, (∑ i ∈ s, (ν i).toReal * (((μ.alg ω).runMatching (inst i)).card : ℝ)) ∂μ.prob := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [MeasureTheory.integral_add (hint a) (hs_int s), ih]
  calc ∑ i : ι, (ν i).toReal * μ.expectedMatchingSize (inst i)
      = ∑ i : ι, ∫ ω, (ν i).toReal * (((μ.alg ω).runMatching (inst i)).card : ℝ) ∂μ.prob := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [RandAlg.expectedMatchingSize_eq_integral, ← MeasureTheory.integral_const_mul]
    _ = ∫ ω, expectedDetSize ν inst (μ.alg ω) ∂μ.prob := by
        simpa only [expectedDetSize] using hsum_int Finset.univ

/-- Averaging form of Yao's principle: if every deterministic online algorithm has expected matching
size at most `B` under `ν`, then every randomized online algorithm has expected matching size at
most `B` on some instance in the support of `ν`. -/
theorem exists_expectedMatchingSize_le [DecidableEq V] {ι : Type*} [Fintype ι] (ν : PMF ι)
    (inst : ι → List (Finset V)) {B : ℝ} (_hB : 0 ≤ B)
    (h : ∀ A : DetAlg V, expectedDetSize ν inst A ≤ B) (μ : RandAlg V) :
    ∃ i ∈ ν.support, μ.expectedMatchingSize (inst i) ≤ B := by
  let _ : MeasurableSpace μ.Ω := μ.instMeas
  have _ : MeasureTheory.IsProbabilityMeasure μ.prob := μ.isProb
  have hmean_le : ∑ i : ι, (ν i).toReal * μ.expectedMatchingSize (inst i) ≤ B := by
    rw [sum_mul_expectedMatchingSize_eq_integral]
    calc ∫ ω, expectedDetSize ν inst (μ.alg ω) ∂μ.prob
        ≤ ∫ _ : μ.Ω, B ∂μ.prob :=
          MeasureTheory.integral_mono (integrable_expectedDetSize ν inst μ)
            (MeasureTheory.integrable_const B) fun ω ↦ h (μ.alg ω)
      _ = B := by simp
  by_contra hnone
  push Not at hnone
  obtain ⟨i₀, hi₀⟩ := ν.support_nonempty
  have hsum_gt : B < ∑ i : ι, (ν i).toReal * μ.expectedMatchingSize (inst i) := by
    have hlt₀ : (ν i₀).toReal * B < (ν i₀).toReal * μ.expectedMatchingSize (inst i₀) :=
      mul_lt_mul_of_pos_left (hnone i₀ hi₀)
        (ENNReal.toReal_pos ((PMF.mem_support_iff ν i₀).mp hi₀) (PMF.apply_ne_top ν i₀))
    have hle_all : ∀ i ∈ (Finset.univ : Finset ι),
        (ν i).toReal * B ≤ (ν i).toReal * μ.expectedMatchingSize (inst i) := by
      intro i _
      by_cases hi : i ∈ ν.support
      · exact mul_le_mul_of_nonneg_left (hnone i hi).le ENNReal.toReal_nonneg
      · have h0 : ν i = 0 := (PMF.apply_eq_zero_iff ν i).mpr hi
        simp [h0]
    have hlt_sum : ∑ i : ι, (ν i).toReal * B <
        ∑ i : ι, (ν i).toReal * μ.expectedMatchingSize (inst i) :=
      Finset.sum_lt_sum hle_all ⟨i₀, Finset.mem_univ i₀, hlt₀⟩
    rwa [← Finset.sum_mul, sum_toReal_pmf, one_mul] at hlt_sum
  linarith

/-- **Lemma (Yao's Principle, `lem:yao`, `main.tex:167-172`)**: if `ν` is a finite distribution
supported on `k`-uniform instances with strictly positive expected offline optimum, then the best
randomized competitive ratio `α` is at most the best deterministic competitive ratio `β` against
`ν`. -/
theorem yao_principle [DecidableEq V] {k : ℕ} {ι : Type*} [Fintype ι] (ν : PMF ι)
    (inst : ι → List (Finset V)) (hunif : ∀ i ∈ ν.support, IsKUniform k (inst i))
    (hopt_pos : 0 < expectedOpt ν inst) :
    bestRandCompetitiveRatio V k ≤ bestDetDistCompetitiveRatio ν inst := by
  have hnonempty_rand : {c : ℝ | ∃ μ : RandAlg V, IsRandCompetitive k μ c}.Nonempty := by
    refine ⟨0, RandAlg.pure (greedyAlg V), isRandCompetitive_iff.mpr fun arrivals _ ↦ ?_⟩
    simp
  have hbdd_det :
      BddAbove {c : ℝ | ∃ A : DetAlg V, c * expectedOpt ν inst ≤ expectedDetSize ν inst A} := by
    refine ⟨1, ?_⟩
    rintro c ⟨A, hA⟩
    have hle : expectedDetSize ν inst A ≤ expectedOpt ν inst :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (A.card_runMatching_le_optMatchingSize _))
          ENNReal.toReal_nonneg
    nlinarith
  refine csSup_le hnonempty_rand ?_
  rintro c ⟨μ, hμ⟩
  rw [isRandCompetitive_iff] at hμ
  refine le_csSup hbdd_det ?_
  by_cases hc : c ≤ 0
  · refine ⟨greedyAlg V, ?_⟩
    have hnn : 0 ≤ expectedDetSize ν inst (greedyAlg V) :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
    nlinarith
  · push Not at hc
    have hmean_ge :
        c * expectedOpt ν inst ≤ ∑ i : ι, (ν i).toReal * μ.expectedMatchingSize (inst i) := by
      rw [expectedOpt, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : i ∈ ν.support
      · calc c * ((ν i).toReal * (optMatchingSize (inst i) : ℝ))
            = (ν i).toReal * (c * (optMatchingSize (inst i) : ℝ)) := by ring
          _ ≤ (ν i).toReal * μ.expectedMatchingSize (inst i) :=
            mul_le_mul_of_nonneg_left (hμ (inst i) (hunif i hi)) ENNReal.toReal_nonneg
      · have h0 : ν i = 0 := (PMF.apply_eq_zero_iff ν i).mpr hi
        simp [h0]
    change ∃ A : DetAlg V, c * expectedOpt ν inst ≤ expectedDetSize ν inst A
    by_contra hnone
    push Not at hnone
    let _ : MeasurableSpace μ.Ω := μ.instMeas
    have _ : MeasureTheory.IsProbabilityMeasure μ.prob := μ.isProb
    let g : μ.Ω → ℝ := fun ω ↦ c * expectedOpt ν inst - expectedDetSize ν inst (μ.alg ω)
    have hg_pos : ∀ ω : μ.Ω, 0 < g ω := fun ω ↦ sub_pos.mpr (hnone (μ.alg ω))
    have hg_int : MeasureTheory.Integrable g μ.prob :=
      (MeasureTheory.integrable_const _).sub (integrable_expectedDetSize ν inst μ)
    have hsupp : Function.support g = Set.univ := by
      ext ω
      simp [(hg_pos ω).ne']
    have hpos_int : 0 < ∫ ω, g ω ∂μ.prob := by
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
        (MeasureTheory.ae_of_all _ fun ω ↦ (hg_pos ω).le) hg_int, hsupp]
      simp
    have hg_eval :
        (∫ ω, g ω ∂μ.prob) =
          c * expectedOpt ν inst - ∫ ω, expectedDetSize ν inst (μ.alg ω) ∂μ.prob := by
      rw [MeasureTheory.integral_sub (MeasureTheory.integrable_const _)
        (integrable_expectedDetSize ν inst μ), MeasureTheory.integral_const]
      simp
    rw [hg_eval, ← sum_mul_expectedMatchingSize_eq_integral ν inst μ] at hpos_int
    linarith

end Yao

/-! ### Phase-structured adversarial families and master bound -/

section PhaseFamily

/-- A phase-structured red/blue adversarial family (`G_k` and `H_k` in `main.tex:186-322`) with
`m` phases of `k`-uniform hyperedge pairs. Given coins `c : Fin m → Bool`, in phase `p` edges
`e0 c p` and `e1 c p` arrive depending only on `c 0, ..., c (p - 1)`; if `c p = true` then
`e0 c p` is red and `e1 c p` is blue, and otherwise `e1 c p` is red and `e0 c p` is blue. -/
structure PhaseFamily (k m : ℕ) (V : Type*) where
  /-- First edge arriving in phase `p`. -/
  e0 : (Fin m → Bool) → Fin m → Finset V
  /-- Second edge arriving in phase `p`. -/
  e1 : (Fin m → Bool) → Fin m → Finset V
  /-- Every first phase edge has size `k`. -/
  card_e0 : ∀ c p, (e0 c p).card = k
  /-- Every second phase edge has size `k`. -/
  card_e1 : ∀ c p, (e1 c p).card = k
  /-- Online causality: `e0 c p` depends only on coins strictly before phase `p`. -/
  causal_e0 : ∀ c c' p, (∀ q : Fin m, q.1 < p.1 → c q = c' q) → e0 c p = e0 c' p
  /-- Online causality: `e1 c p` depends only on coins strictly before phase `p`. -/
  causal_e1 : ∀ c c' p, (∀ q : Fin m, q.1 < p.1 → c q = c' q) → e1 c p = e1 c' p
  /-- The two edges of every phase intersect. -/
  not_disjoint_pair : ∀ c p, ¬ Disjoint (e0 c p) (e1 c p)
  /-- Every blue edge intersects all edges arriving in strictly later phases. -/
  blue_inter_future : ∀ c (p q : Fin m), p.1 < q.1 →
    ¬ Disjoint (if c p then e1 c p else e0 c p) (e0 c q) ∧
    ¬ Disjoint (if c p then e1 c p else e0 c p) (e1 c q)
  /-- Every red edge is disjoint from all edges arriving in strictly later phases. -/
  red_disjoint_future : ∀ c (p q : Fin m), p.1 < q.1 →
    Disjoint (if c p then e0 c p else e1 c p) (e0 c q) ∧
    Disjoint (if c p then e0 c p else e1 c p) (e1 c q)

namespace PhaseFamily

variable {k m : ℕ} {V W : Type*}

/-- The red edge in phase `p` under coin realization `c`. -/
def red (F : PhaseFamily k m V) (c : Fin m → Bool) (p : Fin m) : Finset V :=
  if c p then F.e0 c p else F.e1 c p

/-- The blue edge in phase `p` under coin realization `c`. -/
def blue (F : PhaseFamily k m V) (c : Fin m → Bool) (p : Fin m) : Finset V :=
  if c p then F.e1 c p else F.e0 c p

/-- Equation lemma for `PhaseFamily.red`. -/
theorem red_eq (F : PhaseFamily k m V) (c : Fin m → Bool) (p : Fin m) :
    F.red c p = if c p then F.e0 c p else F.e1 c p := by rfl

/-- Equation lemma for `PhaseFamily.blue`. -/
theorem blue_eq (F : PhaseFamily k m V) (c : Fin m → Bool) (p : Fin m) :
    F.blue c p = if c p then F.e1 c p else F.e0 c p := by rfl

/-- Push a `PhaseFamily` forward along an injective vertex embedding `emb : V ↪ W`. -/
def map (F : PhaseFamily k m V) (emb : V ↪ W) : PhaseFamily k m W where
  e0 c p := (F.e0 c p).map emb
  e1 c p := (F.e1 c p).map emb
  card_e0 c p := by rw [Finset.card_map, F.card_e0]
  card_e1 c p := by rw [Finset.card_map, F.card_e1]
  causal_e0 c c' p h := by rw [F.causal_e0 c c' p h]
  causal_e1 c c' p h := by rw [F.causal_e1 c c' p h]
  not_disjoint_pair c p := by
    rw [Finset.disjoint_map]
    exact F.not_disjoint_pair c p
  blue_inter_future c p q hpq := by
    have h := F.blue_inter_future c p q hpq
    split_ifs at h ⊢ <;> simpa only [Finset.disjoint_map] using h
  red_disjoint_future c p q hpq := by
    have h := F.red_disjoint_future c p q hpq
    split_ifs at h ⊢ <;> simpa only [Finset.disjoint_map] using h

@[simp]
theorem map_e0 (F : PhaseFamily k m V) (emb : V ↪ W) (c : Fin m → Bool) (p : Fin m) :
    (F.map emb).e0 c p = (F.e0 c p).map emb := by rfl

@[simp]
theorem map_e1 (F : PhaseFamily k m V) (emb : V ↪ W) (c : Fin m → Bool) (p : Fin m) :
    (F.map emb).e1 c p = (F.e1 c p).map emb := by rfl

/-- The arrival sequence of length `2 * m` generated by `F` on coin realization `c`. -/
def arrivals (F : PhaseFamily k m V) (c : Fin m → Bool) : List (Finset V) :=
  List.ofFn fun idx : Fin (2 * m) ↦
    if idx.1 % 2 = 0 then F.e0 c ⟨idx.1 / 2, by omega⟩ else F.e1 c ⟨idx.1 / 2, by omega⟩

@[simp]
theorem length_arrivals (F : PhaseFamily k m V) (c : Fin m → Bool) :
    (F.arrivals c).length = 2 * m := by
  exact (by simp [arrivals] : (F.arrivals c).length = 2 * m)

/-- Every instance generated by `F` is `k`-uniform. -/
theorem isKUniform_arrivals (F : PhaseFamily k m V) (c : Fin m → Bool) :
    IsKUniform k (F.arrivals c) := by
  rw [isKUniform_iff]
  intro e he
  simp only [arrivals, List.mem_ofFn] at he
  rcases he with ⟨idx, rfl⟩
  split_ifs
  · exact F.card_e0 _ _
  · exact F.card_e1 _ _

/-- Index in `F.arrivals c` of the red edge of phase `p`. -/
def redIdx (F : PhaseFamily k m V) (c : Fin m → Bool) (p : Fin m) : Fin (F.arrivals c).length :=
  ⟨2 * p.1 + if c p then 0 else 1, by rw [F.length_arrivals]; split_ifs <;> omega⟩

/-- Index in `F.arrivals c` of the blue edge of phase `p`. -/
def blueIdx (F : PhaseFamily k m V) (c : Fin m → Bool) (p : Fin m) : Fin (F.arrivals c).length :=
  ⟨2 * p.1 + if c p then 1 else 0, by rw [F.length_arrivals]; split_ifs <;> omega⟩

/-- The `redIdx` entry of `F.arrivals c` is `F.red c p`. -/
theorem getElem_redIdx (F : PhaseFamily k m V) (c : Fin m → Bool) (p : Fin m) :
    (F.arrivals c)[(F.redIdx c p).1] = F.red c p := by
  rw [F.red_eq]
  by_cases hc : c p
  · simp [arrivals, redIdx, hc]
  · simp only [arrivals, redIdx, hc, Bool.false_eq_true, ↓reduceIte, List.getElem_ofFn]
    have hmod : (2 * p.1 + 1) % 2 = 1 := by omega
    simp only [hmod, one_ne_zero, ↓reduceIte]
    congr 1
    exact Fin.ext (by dsimp only; omega)

/-- The `blueIdx` entry of `F.arrivals c` is `F.blue c p`. -/
theorem getElem_blueIdx (F : PhaseFamily k m V) (c : Fin m → Bool) (p : Fin m) :
    (F.arrivals c)[(F.blueIdx c p).1] = F.blue c p := by
  rw [F.blue_eq]
  by_cases hc : c p
  · simp only [arrivals, blueIdx, hc, ↓reduceIte, List.getElem_ofFn]
    have hmod : (2 * p.1 + 1) % 2 = 1 := by omega
    simp only [hmod, one_ne_zero, ↓reduceIte]
    congr 1
    exact Fin.ext (by dsimp only; omega)
  · simp [arrivals, blueIdx, hc]

/-- Every realization of `F` has exact offline optimum matching size `m`. -/
theorem optMatchingSize_arrivals (F : PhaseFamily k m V) (c : Fin m → Bool) :
    optMatchingSize (F.arrivals c) = m := by
  apply le_antisymm
  · obtain ⟨M, hM, hMcard⟩ := exists_isEdgeMatching_card_eq_optMatchingSize (F.arrivals c)
    rw [isEdgeMatching_iff] at hM
    rw [← hMcard]
    let phaseOf : M → Fin m := fun j ↦
      ⟨j.1.1 / 2, by have hlen := F.length_arrivals c; have hj := j.1.2; omega⟩
    have hinj : Function.Injective phaseOf := by
      intro a b hab
      by_contra hne
      have hne' : a.1 ≠ b.1 := fun h ↦ hne (Subtype.ext h)
      have hdisj := hM a.2 b.2 hne'
      have hdiv : a.1.1 / 2 = b.1.1 / 2 := congrArg Fin.val hab
      have hval_ne : a.1.1 ≠ b.1.1 := Fin.val_ne_of_ne hne'
      have hmod : (a.1.1 % 2 = 0 ∧ b.1.1 % 2 = 1) ∨ (a.1.1 % 2 = 1 ∧ b.1.1 % 2 = 0) := by omega
      simp only [arrivals, List.getElem_ofFn] at hdisj
      have hlen := F.length_arrivals c
      have hfin : (⟨a.1.1 / 2, by have := a.1.2; omega⟩ : Fin m) =
          ⟨b.1.1 / 2, by have := b.1.2; omega⟩ := Fin.ext hdiv
      rcases hmod with ⟨ha0, hb1⟩ | ⟨ha1, hb0⟩
      · simp only [ha0, ↓reduceIte, hb1, one_ne_zero, hfin] at hdisj
        exact F.not_disjoint_pair c _ hdisj
      · simp only [ha1, one_ne_zero, ↓reduceIte, hb0, hfin] at hdisj
        exact F.not_disjoint_pair c _ hdisj.symm
    calc M.card = Fintype.card M := (Fintype.card_coe M).symm
      _ ≤ Fintype.card (Fin m) := Fintype.card_le_of_injective phaseOf hinj
      _ = m := Fintype.card_fin m
  · let M : Finset (Fin (F.arrivals c).length) := Finset.univ.image (F.redIdx c)
    have hinj : Function.Injective (F.redIdx c) := by
      intro p q h
      have hv := congrArg Fin.val h
      simp only [redIdx] at hv
      have : p.1 = q.1 := by split_ifs at hv <;> omega
      exact Fin.ext this
    have hM_card : M.card = m := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hM_match : IsEdgeMatching (F.arrivals c) M := by
      rw [isEdgeMatching_iff]
      intro a ha b hb hne
      simp only [Finset.mem_coe, M, Finset.mem_image, Finset.mem_univ, true_and] at ha hb
      rcases ha with ⟨p, rfl⟩
      rcases hb with ⟨q, rfl⟩
      have hpq : p ≠ q := fun h ↦ hne (by subst h; rfl)
      rw [F.getElem_redIdx, F.getElem_redIdx]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hpq) with hlt | hlt
      · have h := F.red_disjoint_future c p q hlt
        cases hcq : c q
        · simpa [red, hcq] using h.2
        · simpa [red, hcq] using h.1
      · have h := F.red_disjoint_future c q p hlt
        cases hcp : c p
        · exact (by simpa [red, hcp] using h.2 : Disjoint _ _).symm
        · exact (by simpa [red, hcp] using h.1 : Disjoint _ _).symm
    have hle := hM_match.card_le_optMatchingSize
    omega

/-- Prefix causality of `F.arrivals`: if `c` and `c'` agree on phases `< r`, then `F.arrivals c`
and `F.arrivals c'` agree on their first `2 * (r + 1)` entries (phases `0, ..., r`). -/
theorem take_arrivals_eq_of_eq_lt (F : PhaseFamily k m V) {c c' : Fin m → Bool} {r : ℕ}
    (h : ∀ q : Fin m, q.1 < r → c q = c' q) :
    (F.arrivals c).take (2 * (r + 1)) = (F.arrivals c').take (2 * (r + 1)) := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  rw [List.getElem_take, List.getElem_take]
  simp only [arrivals, List.getElem_ofFn]
  have hlen : ((F.arrivals c).take (2 * (r + 1))).length = min (2 * (r + 1)) (2 * m) := by simp
  have hi_lt : i < 2 * (r + 1) := by omega
  have hp_le : i / 2 ≤ r := by omega
  have hlt : ∀ q : Fin m, q.1 < i / 2 → c q = c' q := fun q hq ↦ h q (lt_of_lt_of_le hq hp_le)
  split_ifs
  · exact F.causal_e0 c c' ⟨i / 2, by omega⟩ hlt
  · exact F.causal_e1 c c' ⟨i / 2, by omega⟩ hlt

/-- **Master deterministic bound on a `PhaseFamily`**: under uniform random coin flips
`c : Fin m → Bool`, every deterministic online algorithm achieves expected matching size at most
`2 - 2 ^ (1 - m) < 2` (`main.tex:212-222, 319-321`). -/
theorem expectedDetSize_le [DecidableEq V] (F : PhaseFamily k m V) (A : DetAlg V) :
    expectedDetSize (Cslib.Probability.PMF.uniformOfFintype (Fin m → Bool)) F.arrivals A ≤
      2 - (2 : ℝ) ^ (1 - (m : ℤ)) := by
  classical
  let ν := Cslib.Probability.PMF.uniformOfFintype (Fin m → Bool)
  have hcard : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
  have hcard_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  let pickRed (c : Fin m → Bool) (p : Fin m) : Bool :=
    (A.runChoices (F.arrivals c))[(F.redIdx c p).1]'(by
      rw [A.length_runChoices]; exact (F.redIdx c p).2)
  let pickBlue (c : Fin m → Bool) (p : Fin m) : Bool :=
    (A.runChoices (F.arrivals c))[(F.blueIdx c p).1]'(by
      rw [A.length_runChoices]; exact (F.blueIdx c p).2)
  -- Step 1: for each realization `c`, `|A(F.arrivals c)| = ∑ p, (pickRed + pickBlue)`.
  have hcard_eq : ∀ c : Fin m → Bool,
      ((A.runMatching (F.arrivals c)).card : ℝ) =
        ∑ p : Fin m, ((if pickRed c p then (1 : ℝ) else 0) +
          (if pickBlue c p then (1 : ℝ) else 0)) := by
    intro c
    have hsplit : (A.runMatching (F.arrivals c)).card =
        ∑ p : Fin m, ((if pickRed c p then 1 else 0) + (if pickBlue c p then 1 else 0)) := by
      let e : Fin m × Bool ≃ Fin (F.arrivals c).length :=
        { toFun := fun ⟨p, b⟩ ↦ if b then F.redIdx c p else F.blueIdx c p
          invFun := fun idx ↦
            let p : Fin m := ⟨idx.1 / 2, by have hlen := F.length_arrivals c; have := idx.2; omega⟩
            (p, if idx.1 % 2 = 0 then c p else !c p)
          left_inv := by
            rintro ⟨p, b⟩
            cases b <;> cases hc : c p <;>
              simp [redIdx, blueIdx, hc, Nat.mul_add_div]
          right_inv := by
            intro idx
            apply Fin.ext
            simp only [redIdx, blueIdx]
            have hmod : idx.1 % 2 = 0 ∨ idx.1 % 2 = 1 := Nat.mod_two_eq_zero_or_one idx.1
            rcases hmod with h0 | h1
            · by_cases hc : c ⟨idx.1 / 2, by have hlen := F.length_arrivals c; have := idx.2; omega⟩
              · simp [h0, hc]; omega
              · simp [h0, hc]; omega
            · by_cases hc : c ⟨idx.1 / 2, by have hlen := F.length_arrivals c; have := idx.2; omega⟩
              · simp [h1, hc]; omega
              · simp [h1, hc]; omega }
      rw [Finset.card_eq_sum_ones, DetAlg.runMatching_eq_filter, Finset.sum_filter]
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk, ↓reduceIte, Bool.false_eq_true, pickRed,
        pickBlue]
    exact_mod_cast hsplit
  -- Step 2: symmetry `∑ c, pickRed c p = ∑ c, pickBlue c p` via flipping bit `p`.
  have hsymm : ∀ p : Fin m,
      (∑ c : Fin m → Bool, if pickRed c p then (1 : ℝ) else 0) =
        ∑ c : Fin m → Bool, if pickBlue c p then (1 : ℝ) else 0 := by
    intro p
    let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
      { toFun := fun c ↦ Function.update c p (!c p)
        invFun := fun c ↦ Function.update c p (!c p)
        left_inv := fun c ↦ by ext q; by_cases hq : q = p <;> simp [hq]
        right_inv := fun c ↦ by ext q; by_cases hq : q = p <;> simp [hq] }
    refine Finset.sum_equiv flip (by simp) fun c _ ↦ ?_
    have hagree : ∀ q : Fin m, q.1 < p.1 → c q = flip c q := fun q hq ↦ by
      have hne : q ≠ p := fun h ↦ by subst h; omega
      simp [flip, hne]
    have htake_arr := F.take_arrivals_eq_of_eq_lt hagree
    have htake_ch :
        (A.runChoices (F.arrivals c)).take (2 * (p.1 + 1)) =
          (A.runChoices (F.arrivals (flip c))).take (2 * (p.1 + 1)) := by
      rw [A.runChoices_take, A.runChoices_take, htake_arr]
    have hidx_eq : (F.redIdx c p).1 = (F.blueIdx (flip c) p).1 := by
      by_cases hc : c p <;> simp [redIdx, blueIdx, flip, hc]
    have hlt : (F.redIdx c p).1 < 2 * (p.1 + 1) := by
      simp only [redIdx]
      split_ifs <;> omega
    have hch_eq : pickRed c p = pickBlue (flip c) p := by
      dsimp only [pickRed, pickBlue]
      have h1 : (A.runChoices (F.arrivals c))[(F.redIdx c p).1]'(by
            rw [A.length_runChoices]; exact (F.redIdx c p).2) =
          ((A.runChoices (F.arrivals c)).take (2 * (p.1 + 1)))[(F.redIdx c p).1]'(by
            rw [List.length_take, A.length_runChoices]
            exact lt_min hlt (F.redIdx c p).2) := by
        rw [List.getElem_take]
      have h2 : (A.runChoices (F.arrivals (flip c)))[(F.blueIdx (flip c) p).1]'(by
            rw [A.length_runChoices]; exact (F.blueIdx (flip c) p).2) =
          ((A.runChoices (F.arrivals (flip c))).take (2 * (p.1 + 1)))[(F.redIdx c p).1]'(by
            rw [List.length_take, A.length_runChoices, hidx_eq]
            exact lt_min (hidx_eq ▸ hlt) (F.blueIdx (flip c) p).2) := by
        rw [List.getElem_take]
        congr 1
        exact hidx_eq.symm
      rw [h1, h2]
      congr 1
    rw [hch_eq]
  -- Step 3: on every `c`, at most one blue edge is picked.
  have hblue_at_most_one : ∀ c : Fin m → Bool,
      (∑ p : Fin m, (if pickBlue c p then 1 else 0 : ℕ)) ≤ 1 := by
    intro c
    have hle1 : (Finset.univ.filter fun p : Fin m ↦ pickBlue c p = true).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun p hp q hq ↦ ?_
      rw [Finset.mem_filter] at hp hq
      by_contra hne
      have hp_mem : F.blueIdx c p ∈ A.runMatching (F.arrivals c) :=
        (A.mem_runMatching_iff _ _).mpr hp.2
      have hq_mem : F.blueIdx c q ∈ A.runMatching (F.arrivals c) :=
        (A.mem_runMatching_iff _ _).mpr hq.2
      have hidx_ne : F.blueIdx c p ≠ F.blueIdx c q := by
        intro heq
        have hv := congrArg Fin.val heq
        simp only [blueIdx] at hv
        apply hne
        apply Fin.ext
        split_ifs at hv <;> omega
      have hdisj :=
        isEdgeMatching_iff.mp (A.isEdgeMatching_runMatching (F.arrivals c)) hp_mem hq_mem hidx_ne
      dsimp only at hdisj
      rw [F.getElem_blueIdx, F.getElem_blueIdx] at hdisj
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have hb := F.blue_inter_future c p q hlt
        cases hcq : c q
        · exact hb.1 (by simpa [blue, hcq] using hdisj)
        · exact hb.2 (by simpa [blue, hcq] using hdisj)
      · have hb := F.blue_inter_future c q p hlt
        cases hcp : c p
        · exact hb.1 (by simpa [blue, hcp] using hdisj.symm)
        · exact hb.2 (by simpa [blue, hcp] using hdisj.symm)
    simpa [Finset.sum_boole] using hle1
  -- Step 4: inductively construct a coin vector `c0` on which `A` picks NO blue edge at all.
  have hexists_no_blue : ∃ c : Fin m → Bool, ∀ p : Fin m, pickBlue c p = false := by
    suffices hrec : ∀ r : ℕ, r ≤ m →
        ∃ c : Fin m → Bool, ∀ p : Fin m, p.1 < r → pickBlue c p = false by
      obtain ⟨c, hc⟩ := hrec m le_rfl
      exact ⟨c, fun p ↦ hc p p.2⟩
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨fun _ ↦ false, fun _ hp ↦ (Nat.not_lt_zero _ hp).elim⟩
    | succ r ih =>
      intro hr
      obtain ⟨c, hc⟩ := ih (Nat.le_of_succ_le hr)
      let p : Fin m := ⟨r, hr⟩
      let c' : Fin m → Bool := Function.update c p (!c p)
      have hagree : ∀ q : Fin m, q.1 < p.1 → c q = c' q := fun q hq ↦ by
        have hne : q ≠ p := fun h ↦ by subst h; omega
        simp [c', hne]
      have htake_arr := F.take_arrivals_eq_of_eq_lt hagree
      have htake_ch :
          (A.runChoices (F.arrivals c)).take (2 * (p.1 + 1)) =
            (A.runChoices (F.arrivals c')).take (2 * (p.1 + 1)) := by
        rw [A.runChoices_take, A.runChoices_take, htake_arr]
      have hpreserve : ∀ q : Fin m, q.1 < r → pickBlue c' q = false := by
        intro q hq
        have hq_ne : q ≠ p := fun h ↦ by subst h; dsimp only [p] at hq; omega
        have hcq : c' q = c q := by simp [c', hq_ne]
        have hidx_eq : (F.blueIdx c' q).1 = (F.blueIdx c q).1 := by
          simp [blueIdx, hcq]
        have hlt : (F.blueIdx c q).1 < 2 * (p.1 + 1) := by
          simp only [blueIdx, p]
          split_ifs <;> omega
        have heq : pickBlue c' q = pickBlue c q := by
          dsimp only [pickBlue]
          have h1 : (A.runChoices (F.arrivals c'))[(F.blueIdx c' q).1]'(by
                rw [A.length_runChoices]; exact (F.blueIdx c' q).2) =
              ((A.runChoices (F.arrivals c')).take (2 * (p.1 + 1)))[(F.blueIdx c q).1]'(by
                rw [List.length_take, A.length_runChoices, ← hidx_eq]
                exact lt_min (hidx_eq.symm ▸ hlt) (F.blueIdx c' q).2) := by
            rw [List.getElem_take]
            congr 1
          have h2 : (A.runChoices (F.arrivals c))[(F.blueIdx c q).1]'(by
                rw [A.length_runChoices]; exact (F.blueIdx c q).2) =
              ((A.runChoices (F.arrivals c)).take (2 * (p.1 + 1)))[(F.blueIdx c q).1]'(by
                rw [List.length_take, A.length_runChoices]
                exact lt_min hlt (F.blueIdx c q).2) := by
            rw [List.getElem_take]
          rw [h1, h2]
          congr 1
          exact htake_ch.symm
        rw [heq, hc q hq]
      by_cases hp : pickBlue c p = false
      · refine ⟨c, fun q hq ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hlt | heq
        · exact hc q hlt
        · have : q = p := Fin.ext heq
          simpa [this] using hp
      · refine ⟨c', fun q hq ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hlt | heq
        · exact hpreserve q hlt
        · have hqp : q = p := Fin.ext heq
          subst hqp
          have hp_true : pickBlue c p = true := Bool.eq_true_of_not_eq_false hp
          have hred_false : pickRed c p = false := by
            by_contra hr_ne
            have hr_true : pickRed c p = true := Bool.eq_true_of_not_eq_false hr_ne
            have hrm : F.redIdx c p ∈ A.runMatching (F.arrivals c) :=
              (A.mem_runMatching_iff _ _).mpr hr_true
            have hbm : F.blueIdx c p ∈ A.runMatching (F.arrivals c) :=
              (A.mem_runMatching_iff _ _).mpr hp_true
            have hne_rb : F.redIdx c p ≠ F.blueIdx c p := by
              intro h
              have hv := congrArg Fin.val h
              simp only [redIdx, blueIdx] at hv
              cases hcp : c p <;> simp [hcp] at hv
            have hdisj :=
              isEdgeMatching_iff.mp (A.isEdgeMatching_runMatching (F.arrivals c)) hrm hbm hne_rb
            dsimp only at hdisj
            rw [F.getElem_redIdx, F.getElem_blueIdx] at hdisj
            cases hcp : c p
            · exact F.not_disjoint_pair c p (by simpa [red, blue, hcp] using hdisj.symm)
            · exact F.not_disjoint_pair c p (by simpa [red, blue, hcp] using hdisj)
          have hidx_eq : (F.blueIdx c' p).1 = (F.redIdx c p).1 := by
            by_cases hcp : c p <;> simp [blueIdx, redIdx, c', hcp]
          have hlt : (F.redIdx c p).1 < 2 * (p.1 + 1) := by
            simp only [redIdx]
            split_ifs <;> omega
          have heq : pickBlue c' p = pickRed c p := by
            dsimp only [pickBlue, pickRed]
            have h1 : (A.runChoices (F.arrivals c'))[(F.blueIdx c' p).1]'(by
                  rw [A.length_runChoices]; exact (F.blueIdx c' p).2) =
                ((A.runChoices (F.arrivals c')).take (2 * (p.1 + 1)))[(F.redIdx c p).1]'(by
                  rw [List.length_take, A.length_runChoices, ← hidx_eq]
                  exact lt_min (hidx_eq.symm ▸ hlt) (F.blueIdx c' p).2) := by
              rw [List.getElem_take]
              congr 1
            have h2 : (A.runChoices (F.arrivals c))[(F.redIdx c p).1]'(by
                  rw [A.length_runChoices]; exact (F.redIdx c p).2) =
                ((A.runChoices (F.arrivals c)).take (2 * (p.1 + 1)))[(F.redIdx c p).1]'(by
                  rw [List.length_take, A.length_runChoices]
                  exact lt_min hlt (F.redIdx c p).2) := by
              rw [List.getElem_take]
            rw [h1, h2]
            congr 1
            exact htake_ch.symm
          rw [heq, hred_false]
  -- Step 5: combine the blue bound with symmetry to bound `expectedDetSize`.
  obtain ⟨c0, hc0⟩ := hexists_no_blue
  have hsum_blue_nat :
      (∑ c : Fin m → Bool, ∑ p : Fin m, (if pickBlue c p then 1 else 0 : ℕ)) ≤ 2 ^ m - 1 := by
    have h0 : (∑ p : Fin m, (if pickBlue c0 p then 1 else 0 : ℕ)) = 0 := by
      simp [hc0]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun c : Fin m → Bool ↦ ∑ p : Fin m, (if pickBlue c p then 1 else 0 : ℕ))
      (Finset.mem_univ c0)
    rw [← hsplit, h0, zero_add]
    calc ∑ c ∈ Finset.univ.erase c0, ∑ p : Fin m, (if pickBlue c p then 1 else 0 : ℕ)
        ≤ ∑ _c ∈ Finset.univ.erase c0, 1 := Finset.sum_le_sum fun c _ ↦ hblue_at_most_one c
      _ = (Finset.univ.erase c0).card := by simp
      _ = 2 ^ m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ c0), Finset.card_univ, hcard]
  have hsum_blue :
      (∑ c : Fin m → Bool, ∑ p : Fin m, if pickBlue c p then (1 : ℝ) else 0) ≤
        (2 : ℝ) ^ m - 1 := by
    have h1 : (1 : ℕ) ≤ 2 ^ m := Nat.one_le_two_pow
    have hcast :
        (((∑ c : Fin m → Bool, ∑ p : Fin m, (if pickBlue c p then 1 else 0 : ℕ)) : ℕ) : ℝ)
        ≤ ((2 ^ m - 1 : ℕ) : ℝ) := by exact_mod_cast hsum_blue_nat
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
    simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hcast
  have htotal :
      (∑ c : Fin m → Bool, ((A.runMatching (F.arrivals c)).card : ℝ)) ≤
        2 * ((2 : ℝ) ^ m - 1) := by
    calc ∑ c : Fin m → Bool, ((A.runMatching (F.arrivals c)).card : ℝ)
        = ∑ c : Fin m → Bool, ∑ p : Fin m,
            ((if pickRed c p then (1 : ℝ) else 0) + (if pickBlue c p then (1 : ℝ) else 0)) :=
          Finset.sum_congr rfl fun c _ ↦ hcard_eq c
      _ = (∑ p : Fin m, ∑ c : Fin m → Bool, if pickRed c p then (1 : ℝ) else 0) +
            (∑ p : Fin m, ∑ c : Fin m → Bool, if pickBlue c p then (1 : ℝ) else 0) := by
          simp_rw [Finset.sum_add_distrib]
          rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun c p ↦ if pickBlue c p then (1 : ℝ) else 0)]
      _ = 2 * ∑ c : Fin m → Bool, ∑ p : Fin m, if pickBlue c p then (1 : ℝ) else 0 := by
          rw [Finset.sum_congr rfl (fun p _ ↦ hsymm p), ← two_mul, Finset.sum_comm]
      _ ≤ 2 * ((2 : ℝ) ^ m - 1) := by linarith
  have hν_apply : ∀ c : Fin m → Bool, (ν c).toReal = ((2 : ℝ) ^ m)⁻¹ := by
    intro c
    simp [ν, Cslib.Probability.PMF.uniformOfFintype_apply, hcard, ENNReal.toReal_inv]
  have hexp :
      expectedDetSize ν F.arrivals A =
        ((2 : ℝ) ^ m)⁻¹ * ∑ c : Fin m → Bool, ((A.runMatching (F.arrivals c)).card : ℝ) := by
    unfold expectedDetSize
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hν_apply c]
  rw [hexp]
  have hzpow : (2 : ℝ) ^ (1 - (m : ℤ)) = 2 * ((2 : ℝ) ^ m)⁻¹ := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast, div_eq_mul_inv]
  rw [hzpow]
  have hdiv : ((2 : ℝ) ^ m)⁻¹ * (2 * ((2 : ℝ) ^ m - 1)) = 2 - 2 * ((2 : ℝ) ^ m)⁻¹ := by
    field_simp [ne_of_gt hcard_pos]
  calc ((2 : ℝ) ^ m)⁻¹ * ∑ c : Fin m → Bool, ((A.runMatching (F.arrivals c)).card : ℝ)
      ≤ ((2 : ℝ) ^ m)⁻¹ * (2 * ((2 : ℝ) ^ m - 1)) :=
        mul_le_mul_of_nonneg_left htotal (by positivity)
    _ = 2 - 2 * ((2 : ℝ) ^ m)⁻¹ := hdiv

/-- No randomized online algorithm is `c`-competitive whenever a `PhaseFamily k m V` exists with
`1 ≤ m` and `2 / m ≤ c`. -/
theorem not_isRandCompetitive_of_ge [DecidableEq V] (F : PhaseFamily k m V) (hm : 1 ≤ m)
    {c : ℝ} (hc : 2 / (m : ℝ) ≤ c) (μ : RandAlg V) :
    ¬ IsRandCompetitive k μ c := by
  intro hcomp
  rw [isRandCompetitive_iff] at hcomp
  let ν := Cslib.Probability.PMF.uniformOfFintype (Fin m → Bool)
  have hB : 0 ≤ 2 - (2 : ℝ) ^ (1 - (m : ℤ)) := by
    have hpow : (2 : ℝ) ^ (1 - (m : ℤ)) ≤ 1 := by
      have hexp : (1 - (m : ℤ)) ≤ 0 := by omega
      exact zpow_le_one_of_nonpos₀ (by norm_num) hexp
    linarith
  obtain ⟨i, _, hi⟩ := exists_expectedMatchingSize_le ν F.arrivals hB
    (fun A ↦ F.expectedDetSize_le A) μ
  have hcomp_i := hcomp (F.arrivals i) (F.isKUniform_arrivals i)
  rw [F.optMatchingSize_arrivals i] at hcomp_i
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have h2le : (2 : ℝ) ≤ c * (m : ℝ) := (div_le_iff₀ hm_pos).mp hc
  have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ (1 - (m : ℤ)) := zpow_pos (by norm_num) _
  linarith

end PhaseFamily

end PhaseFamily

end Papers.arxiv_2402_08775
