module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Dirac-type Theorems for
Inhomogenous Random Graphs", arXiv:2404.02267, https://arxiv.org/abs/2404.02267. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_02267.PosaRotation

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.InhomogeneousConcentration
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.Integration
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Single-Vertex Exclusion, Theorem 1 (Hamiltonian Paths), and Homogeneous Coupling

This module formalizes Step 3 of the proof of Theorem 1 and the main Hamiltonian path theorems in
Ghurumuruhan Ganesan, *Dirac-type Theorems for Inhomogenous Random Graphs* (`arXiv:2404.02267`,
Section 2, lines 428–441 and 575–590):

1. **Theorem 1 (`thm_hamiltonian_path`)**: for any integer `k ≥ 1` and constants
   `C, c₁, c₂, α > 0` with `C ≤ 1 / (10 c₂)` and `α ≤ min (7 / 8) ((C c₁ / 8)^{k+1})`, there
   exists `θ > 0` such that eventually for all large `n`, every `(α, c₁, c₂, p_n)`-good probability
   assignment on `Fin n` with `p_n = C n^{-k/(k+1)}` yields a Hamiltonian path with probability at
   least `1 - exp(-θ n p_n)` (Equations (2.3)–(2.4)).
2. **Asymptotic high-probability limit (`tendsto_hamiltonian_path_one`)**: convergence of
   `ℙ(HasHamiltonianPath G)` to `1` as `n → ∞`.
3. **Stochastic monotonicity and homogeneous random graph corollary
   (`inhomogeneousRandomMeasure_real_mono_of_le`, `homogeneous_hamiltonian_path_whp`)**: upward
   monotonicity of `inhomogeneousRandomMeasure` in the edge probabilities for monotone graph
   properties, and the coupling deduction that `G(Fin n, p_hom n)` contains a Hamiltonian path with
   high probability whenever `p_hom(n) ≥ n^{-β}` for `0 < β < 1` (line 440).

## Main declarations

- `Papers.arxiv_2404_02267.thm_hamiltonian_path`.
- `Papers.arxiv_2404_02267.tendsto_hamiltonian_path_one`.
- `Papers.arxiv_2404_02267.inhomogeneousRandomMeasure_real_mono_of_le`.
- `Papers.arxiv_2404_02267.homogeneous_hamiltonian_path_whp`.

## Source correspondence

- `long_path_inhom_sub.tex` (lines 428–437 and 578–590):
  `thm_hamiltonian_path`.
- `long_path_inhom_sub.tex` (lines 438–441):
  `tendsto_hamiltonian_path_one`, `inhomogeneousRandomMeasure_real_mono_of_le`, and
  `homogeneous_hamiltonian_path_whp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_02267

open Filter MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset Topology

section MainTheorem

private lemma mul_le_mul_sq_of_one_le' {a q : ℝ} (ha : 0 ≤ a) (hq : 1 ≤ q) :
    a * q ≤ a * (q * q) := by
  calc
    a * q = (a * q) * 1 := (mul_one _).symm
    _ ≤ (a * q) * q := mul_le_mul_of_nonneg_left hq (mul_nonneg ha (zero_le_one.trans hq))
    _ = a * (q * q) := mul_assoc a q q

private lemma measureReal_add_compl_eq_one_ham {V : Type*} [Finite V]
    (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ] (A : Set (SimpleGraph V)) :
    μ.real A + μ.real Aᶜ = 1 := by
  have hu : μ (A ∪ Aᶜ) = μ A + μ Aᶜ :=
    measure_union disjoint_compl_right (Set.toFinite Aᶜ).measurableSet
  rw [Set.union_compl_self, measure_univ] at hu
  have hadd := ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ Aᶜ)
  simp only [measureReal_def]
  rw [← hadd, ← hu, ENNReal.toReal_one]

private lemma measureReal_le_one_ham {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Set Ω) : μ.real A ≤ 1 := by
  have hle : μ A ≤ 1 := (measure_mono (Set.subset_univ A)).trans_eq measure_univ
  simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top hle

private lemma measureReal_union_le_ham {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsFiniteMeasure μ] (s₁ s₂ : Set Ω) :
    μ.real (s₁ ∪ s₂) ≤ μ.real s₁ + μ.real s₂ := by
  simp only [measureReal_def]
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ s₁, measure_ne_top μ s₂⟩)
    (measure_union_le s₁ s₂)).trans
    (ENNReal.toReal_add (measure_ne_top μ s₁) (measure_ne_top μ s₂)).le

private lemma measureReal_biUnion_le_ham {Ω ι : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsFiniteMeasure μ] (J : Finset ι) (f : ι → Set Ω) :
    μ.real (⋃ x ∈ J, f x) ≤ ∑ x ∈ J, μ.real (f x) := by
  classical
  induction J using Finset.induction with
  | empty => simp
  | insert a K ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le_ham μ (f a) (⋃ x ∈ K, f x)).trans (add_le_add le_rfl ih)

private lemma prod_le_prod_ham {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a K ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a K)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a K)
    have hK0 : 0 ≤ ∏ x ∈ K, f x :=
      Finset.prod_nonneg fun x hx ↦ hf0 x (Finset.mem_insert_of_mem hx)
    exact mul_le_mul hag
      (ih (fun x hx ↦ hf0 x (Finset.mem_insert_of_mem hx))
        (fun x hx ↦ hfg x (Finset.mem_insert_of_mem hx)))
      hK0 (ha0.trans hag)

private def graphFromEdges {n : ℕ} (j : Fin n) (E : Set (Sym2 (Fin n))) :
    SimpleGraph {x : Fin n // x ≠ j} where
  Adj x y := x ≠ y ∧ s(x.1, y.1) ∈ E
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Sym2.eq_swap ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma graphFromEdges_eq_deletedSubgraph {n : ℕ} (G : SimpleGraph (Fin n)) (j : Fin n)
    (B_non_j : Finset (Sym2 (Fin n)))
    (hB : ∀ x y : {x : Fin n // x ≠ j}, x ≠ y → s(x.1, y.1) ∈ B_non_j) :
    graphFromEdges j (G.edgeSet ∩ (B_non_j : Set (Sym2 (Fin n)))) = deletedSubgraph G j := by
  ext x y
  simp only [graphFromEdges, deletedSubgraph_adj, Set.mem_inter_iff, Finset.mem_coe]
  refine ⟨fun h ↦ h.2.1, fun hadj ↦ ?_⟩
  have hne : x ≠ y := fun h ↦ G.ne_of_adj (h ▸ hadj) rfl
  exact ⟨hne, hadj, hB x y hne⟩

/-- **Theorem 1** (`\label{lem_path}`, Equations (2.3)–(2.4) of `arXiv:2404.02267`): let `k ≥ 1` be
an integer constant and `C, c₁, c₂, α > 0` be constants satisfying `C ≤ 1 / (10 c₂)` and
`α ≤ min (7 / 8) ((C c₁ / 8)^{k+1})`. Then there exists a constant `θ > 0` such that eventually for
all large `n`, for every `(α, c₁, c₂, p_n)`-good edge-probability assignment `prob` on `Fin n` with
`p_n = C n^{-k/(k+1)}`, the inhomogeneous random graph contains a Hamiltonian path with probability
at least `1 - exp(-θ n p_n)`. -/
theorem thm_hamiltonian_path {k : ℕ} (hk : 1 ≤ k) {α c₁ c₂ C : ℝ}
    (hα0 : 0 < α) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hC0 : 0 < C)
    (hC : C ≤ 1 / (10 * c₂))
    (hα : α ≤ min (7 / 8) ((C * c₁ / 8) ^ (k + 1))) :
    ∃ θ > 0, ∀ᶠ n : ℕ in atTop,
      let p := C * (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) + 1))
      ∀ prob : Sym2 (Fin n) → unitInterval,
        IsGoodProbAssignment α c₁ c₂ p prob →
          1 - Real.exp (-θ * (n : ℝ) * p) ≤
            (inhomogeneousRandomMeasure (Fin n) prob).real {G | HasHamiltonianPath G} := by
  have hα_78 : α ≤ 7 / 8 := hα.trans (min_le_left _ _)
  have hα_D : α ≤ (C * c₁ / 8) ^ (k + 1) := hα.trans (min_le_right _ _)
  set D : ℝ := (C * c₁ / 8) ^ (k + 1)
  have hD_pos : 0 < D := hα0.trans_le hα_D
  obtain ⟨C₁, hC₁_pos, hGood_ev⟩ := measureReal_isGoodExpansion_ge (k := k) hc₁ hc₂ hC0 hα_78
  let θ : ℝ := min (C₁ / 2) (c₁ * D / 2)
  have hθ_pos : 0 < θ := lt_min (by positivity) (by positivity)
  refine ⟨θ, hθ_pos, ?_⟩
  have h_rpow_tendsto : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (2 * ((k : ℝ) + 1)))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  let M : ℝ := max
    (max ((32 * ((k : ℝ) + 1) + 16) / (c₁ * C) + 1) ((4 * (k : ℝ) + 4) / (4 * c₂ * C) + 1))
    (max (2 * ((k : ℝ) + 1) / (θ * C) + 1) (Real.log 4 / (θ * C) + 1))
  filter_upwards [eventually_ge_atTop 4, hGood_ev,
    h_rpow_tendsto.eventually (eventually_ge_atTop M)] with n hn4 hGood_n hnM
  intro p prob hgood
  set μ := inhomogeneousRandomMeasure (Fin n) prob
  have hn1 : 1 ≤ n := by omega
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn1
  have hp_pos : 0 < p := mul_pos hC0 (Real.rpow_pos_of_pos hn_pos _)
  set q : ℝ := (n : ℝ) ^ (1 / (2 * ((k : ℝ) + 1)))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos hn_pos _
  have hq_ge1 : 1 ≤ q := Real.one_le_rpow (by exact_mod_cast hn1) (by positivity)
  have hnp_eq : (n : ℝ) * p = C * (q * q) := by
    have h1 : (n : ℝ) * p = C * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) + 1))) := by
      dsimp only [p]; rw [Real.rpow_one]; ring
    rw [h1, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    congr 2; field_simp; ring
  have hc1_large : 32 * ((k : ℝ) + 1) + 16 ≤ c₁ * (n : ℝ) * p := by
    have hM1 : (32 * ((k : ℝ) + 1) + 16) / (c₁ * C) < q :=
      lt_of_lt_of_le ((lt_add_one _).trans_le ((le_max_left _ _).trans (le_max_left _ _))) hnM
    have h1 := (div_lt_iff₀ (mul_pos hc₁ hC0)).mp hM1
    have h2 : (c₁ * C) * q ≤ (c₁ * C) * (q * q) :=
      mul_le_mul_sq_of_one_le' (by positivity) hq_ge1
    rw [mul_assoc c₁, hnp_eq]; linarith
  have hc2_large : 4 * (k : ℝ) + 4 ≤ 4 * c₂ * (n : ℝ) * p := by
    have hM2 : (4 * (k : ℝ) + 4) / (4 * c₂ * C) < q :=
      lt_of_lt_of_le ((lt_add_one _).trans_le ((le_max_right _ _).trans (le_max_left _ _))) hnM
    have h1 := (div_lt_iff₀ (by positivity : 0 < 4 * c₂ * C)).mp hM2
    have h2 : (4 * c₂ * C) * q ≤ (4 * c₂ * C) * (q * q) :=
      mul_le_mul_sq_of_one_le' (by positivity) hq_ge1
    rw [mul_assoc (4 * c₂), hnp_eq]; linarith
  have hθnp_ge_log_2n : Real.log (2 * (n : ℝ)) ≤ θ * (n : ℝ) * p := by
    have hM3 : 2 * ((k : ℝ) + 1) / (θ * C) < q :=
      lt_of_lt_of_le ((lt_add_one _).trans_le ((le_max_left _ _).trans (le_max_right _ _))) hnM
    have h1 := (div_lt_iff₀ (mul_pos hθ_pos hC0)).mp hM3
    have hlog_n_strict : Real.log (n : ℝ) ≤ 2 * ((k : ℝ) + 1) * q - 4 := by
      set e : ℝ := 1 / (2 * ((k : ℝ) + 1))
      have hlog : Real.log ((n : ℝ) ^ e) = e * Real.log (n : ℝ) := Real.log_rpow hn_pos e
      have hle : Real.log ((n : ℝ) ^ e) ≤ (n : ℝ) ^ e - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos e)
      have hmul : 2 * ((k : ℝ) + 1) * (e * Real.log (n : ℝ)) = Real.log (n : ℝ) := by
        dsimp only [e]; field_simp
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    have hlog2_lt : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hmul_q : (2 * ((k : ℝ) + 1)) * q ≤ (θ * C * q) * q :=
      mul_le_mul_of_nonneg_right (by linarith) hq_pos.le
    have hid : θ * (n : ℝ) * p = (θ * C * q) * q := by
      rw [mul_assoc θ, hnp_eq]; ring
    rw [Real.log_mul (by norm_num) hn_pos.ne']
    linarith
  have hθnp_ge_log4 : Real.log 4 ≤ θ * (n : ℝ) * p := by
    have hM4 : Real.log 4 / (θ * C) < q :=
      lt_of_lt_of_le ((lt_add_one _).trans_le ((le_max_right _ _).trans (le_max_right _ _))) hnM
    have h1 := (div_lt_iff₀ (mul_pos hθ_pos hC0)).mp hM4
    have h2 : (θ * C) * q ≤ (θ * C) * (q * q) :=
      mul_le_mul_sq_of_one_le' (by positivity) hq_ge1
    rw [mul_assoc θ, hnp_eq]; linarith
  have hVj_nonempty : ∀ j : Fin n, Nonempty {x : Fin n // x ≠ j} := fun j ↦ by
    by_cases hj : j = ⟨0, by omega⟩
    · exact ⟨⟨⟨1, by omega⟩, fun h ↦ by
        have h10 : (1 : ℕ) = 0 := congrArg Fin.val (h.trans hj)
        omega⟩⟩
    · exact ⟨⟨⟨0, by omega⟩, fun h ↦ hj h.symm⟩⟩
  classical
  let B_non_j : Fin n → Finset (Sym2 (Fin n)) := fun j ↦
    (SimpleGraph.nonDiagSym2Finset (Fin n)).filter fun e ↦ j ∉ e
  let B_inc_j : Fin n → Finset (Sym2 (Fin n)) := fun j ↦
    (Finset.univ.erase j).image fun v ↦ s(j, v)
  let Piv_of : ∀ (j : Fin n), Set (Sym2 (Fin n)) → Finset (Fin n) := fun j E ↦
    let _ : Nonempty {x : Fin n // x ≠ j} := hVj_nonempty j
    let H_j := graphFromEdges j E
    (pivotGen H_j (chooseMaxPathVec H_j) (isMaxPathVec_chooseMaxPathVec H_j) (k + 1)).map
      ⟨Subtype.val, Subtype.val_injective⟩
  let BadJ : Fin n → Set (SimpleGraph (Fin n)) := fun j ↦
    {G | D * (n : ℝ) ≤ ((Piv_of j (G.edgeSet ∩ (B_non_j j : Set (Sym2 (Fin n))))).card : ℝ) ∧
      ∀ v ∈ Piv_of j (G.edgeSet ∩ (B_non_j j : Set (Sym2 (Fin n)))), ¬ G.Adj j v}
  have hsub_bad :
      {G : SimpleGraph (Fin n) | ¬ HasHamiltonianPath G ∧ IsGoodExpansion c₁ c₂ p G} ⊆
        ⋃ j : Fin n, BadJ j := by
    rintro G ⟨hnotHam, hGoodG⟩
    have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    let π := chooseMaxPathVec G
    have hπ_max := isMaxPathVec_chooseMaxPathVec G
    have ht_lt_n : maxPathCard G < n := by
      have hle : maxPathCard G ≤ n := by
        simpa using Fintype.card_le_of_injective π hπ_max.isPathVec.injective
      refine lt_of_le_of_ne hle fun hEq ↦ hnotHam ?_
      rw [hasHamiltonianPath_iff_exists_isPathVec, Fintype.card_fin]
      exact ⟨π ∘ Fin.cast hEq.symm, hπ_max.isPathVec.comp_cast hEq.symm⟩
    have hex_j : ∃ j : Fin n, j ∉ Set.range π := by
      by_contra hall
      push Not at hall
      have hle := Fintype.card_le_of_surjective π hall
      simp only [Fintype.card_fin] at hle
      omega
    obtain ⟨j, hj_not⟩ := hex_j
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    let _ : Nonempty {x : Fin n // x ≠ j} := hVj_nonempty j
    have hH_eq : graphFromEdges j (G.edgeSet ∩ (B_non_j j : Set (Sym2 (Fin n)))) =
        deletedSubgraph G j := by
      refine graphFromEdges_eq_deletedSubgraph G j (B_non_j j) fun x y hxy ↦ ?_
      simp only [B_non_j, Finset.mem_filter, SimpleGraph.mem_nonDiagSym2Finset_iff,
        Sym2.mk_isDiag_iff, Sym2.mem_iff, not_or]
      exact ⟨fun h ↦ hxy (Subtype.ext h), x.2.symm, y.2.symm⟩
    have hPiv_eq : Piv_of j (G.edgeSet ∩ (B_non_j j : Set (Sym2 (Fin n)))) =
        (pivotGen (deletedSubgraph G j) (chooseMaxPathVec (deletedSubgraph G j))
          (isMaxPathVec_chooseMaxPathVec (deletedSubgraph G j)) (k + 1)).map
          ⟨Subtype.val, Subtype.val_injective⟩ := by
      dsimp only [Piv_of]
      rw [hH_eq]
    have hlen_eq : maxPathCard (deletedSubgraph G j) = maxPathCard G := by
      apply le_antisymm
      · let π_j := chooseMaxPathVec (deletedSubgraph G j)
        have hmj := isMaxPathVec_chooseMaxPathVec (deletedSubgraph G j)
        let δ : Fin (maxPathCard (deletedSubgraph G j)) → Fin n := Subtype.val ∘ π_j
        have hδ : IsPathVec G δ := (isPathVec_def G δ).mpr
          ⟨hmj.one_le, Subtype.val_injective.comp hmj.isPathVec.injective,
            fun i hi ↦ deletedSubgraph_adj.mp (hmj.isPathVec.adj_succ i hi)⟩
        exact hπ_max.card_le δ hδ
      · let π_res : Fin (maxPathCard G) → {x : Fin n // x ≠ j} := fun i ↦
          ⟨π i, fun h ↦ hj_not ⟨i, h⟩⟩
        have hres : IsPathVec (deletedSubgraph G j) π_res := (isPathVec_def _ _).mpr
          ⟨hπ_max.one_le, fun a b hab ↦ hπ_max.isPathVec.injective (congrArg Subtype.val hab),
            fun i hi ↦ deletedSubgraph_adj.mpr (hπ_max.isPathVec.adj_succ i hi)⟩
        exact (isMaxPathVec_chooseMaxPathVec (deletedSubgraph G j)).card_le π_res hres
    refine ⟨?_, ?_⟩
    · rw [hPiv_eq, Finset.card_map]
      exact pivotGen_linear_lower_bound hk hc₁ hc₂ hC0 hC hn1 hc1_large hc2_large hGoodG j
        (isMaxPathVec_chooseMaxPathVec (deletedSubgraph G j))
    · rw [hPiv_eq]
      intro v hv hadj_jv
      obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨⟨γ, hγ_max, hγ0, _⟩, _⟩ :=
        pivotGen_neighbors_mem_range (isMaxPathVec_chooseMaxPathVec (deletedSubgraph G j)) hv₀
      let γ_ext : Fin (maxPathCard (deletedSubgraph G j) + 1) → Fin n :=
        Fin.cons j (Subtype.val ∘ γ)
      have hγ_ext : IsPathVec G γ_ext := by
        rw [isPathVec_def]
        refine ⟨by omega, ?_, ?_⟩
        · intro a b
          refine Fin.cases ?_ (fun a' ↦ ?_) a
          · refine Fin.cases (fun _ ↦ rfl) (fun b' hab ↦ ?_) b
            exfalso; exact (γ b').2 (by simpa [γ_ext] using hab.symm)
          · refine Fin.cases (fun hab ↦ ?_) (fun b' hab ↦ ?_) b
            · exfalso; exact (γ a').2 (by simpa [γ_ext] using hab)
            · have hab' : (γ a').1 = (γ b').1 := by simpa [γ_ext] using hab
              exact congrArg Fin.succ (hγ_max.isPathVec.injective (Subtype.ext hab'))
        · intro i hi
          rcases i with _ | i'
          · have h0 : γ_ext ⟨0, by omega⟩ = j := rfl
            have h1 : γ_ext ⟨1, hi⟩ = (γ ⟨0, hγ_max.one_le⟩).1 := rfl
            rw [h0, h1, hγ0]
            exact hadj_jv
          · exact deletedSubgraph_adj.mp (hγ_max.isPathVec.adj_succ i' (by omega))
      have hle := hπ_max.card_le γ_ext hγ_ext
      omega
  have hBadJ_le : ∀ j : Fin n, μ.real (BadJ j) ≤ Real.exp (-c₁ * D * (n : ℝ) * p) := by
    intro j
    have hdisj_j : Disjoint (B_non_j j) (B_inc_j j) := by
      refine Finset.disjoint_left.mpr fun e he1 he2 ↦ ?_
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he2
      exact (Finset.mem_filter.mp he1).2 (Sym2.mem_mk_left j v)
    have hnd_non : ∀ e ∈ B_non_j j, ¬ e.IsDiag :=
      fun e he ↦ SimpleGraph.mem_nonDiagSym2Finset_iff.mp (Finset.mem_filter.mp he).1
    have hnd_inc : ∀ e ∈ B_inc_j j, ¬ e.IsDiag := by
      intro e he
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
      rw [Sym2.mk_isDiag_iff]
      exact (Finset.ne_of_mem_erase hv).symm
    let validT : Finset (Finset (Fin n)) :=
      Finset.univ.filter fun T : Finset (Fin n) ↦ j ∉ T ∧ D * (n : ℝ) ≤ (T.card : ℝ)
    have hBadJ_union : BadJ j ⊆
        ⋃ T ∈ validT,
          {G | Piv_of j (G.edgeSet ∩ (B_non_j j : Set (Sym2 (Fin n)))) = T ∧
            ∀ v ∈ T, ¬ G.Adj j v} := by
      rintro G ⟨hD_card, hno_adj⟩
      let T := Piv_of j (G.edgeSet ∩ (B_non_j j : Set (Sym2 (Fin n))))
      have hj_not_T : j ∉ T := by
        intro hjT
        obtain ⟨x, _, hxj⟩ := Finset.mem_map.mp hjT
        exact x.2 hxj
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hj_not_T, hD_card⟩)
        ⟨rfl, hno_adj⟩
    have hterm_le : ∀ T ∈ validT,
        μ.real {G | Piv_of j (G.edgeSet ∩ (B_non_j j : Set (Sym2 (Fin n)))) = T ∧
            ∀ v ∈ T, ¬ G.Adj j v} ≤
          μ.real {G | Piv_of j (G.edgeSet ∩ (B_non_j j : Set (Sym2 (Fin n)))) = T} *
            Real.exp (-c₁ * D * (n : ℝ) * p) := by
      intro T hT
      obtain ⟨_, hj_not_T, hTD⟩ := Finset.mem_filter.mp hT
      let S_pair : Bool → Finset (Sym2 (Fin n)) := fun b ↦ if b then B_non_j j else B_inc_j j
      have hp_disj : Pairwise fun b₁ b₂ : Bool ↦ Disjoint (S_pair b₁) (S_pair b₂) := by
        intro b₁ b₂ hne
        cases b₁ <;> cases b₂
        · exact (hne rfl).elim
        · exact hdisj_j.symm
        · exact hdisj_j
        · exact (hne rfl).elim
      have hp_nd : ∀ b : Bool, ∀ e ∈ S_pair b, ¬ e.IsDiag := by
        intro b; cases b
        · exact hnd_inc
        · exact hnd_non
      let g_pair : Bool → Set (Sym2 (Fin n)) → ℝ := fun b U ↦
        if b then @ite _ (Piv_of j U = T) (Classical.propDecidable _) 1 0
        else @ite _ (∀ v ∈ T, s(j, v) ∉ U) (Classical.propDecidable _) 1 0
      have hind2 := SimpleGraph.iIndepFun_edgeSet_inter_inhomogeneousRandomMeasure
        (V := Fin n) (ι := Bool) prob hp_disj hp_nd g_pair
      have hindep := hind2.indepFun (show true ≠ false by decide)
      let E₁ : Set (SimpleGraph (Fin n)) :=
        {G | Piv_of j (G.edgeSet ∩ (B_non_j j : Set (Sym2 (Fin n)))) = T}
      let E₂ : Set (SimpleGraph (Fin n)) := {G | ∀ v ∈ T, ¬ G.Adj j v}
      have hf1 : (fun G : SimpleGraph (Fin n) ↦
          g_pair true (G.edgeSet ∩ (S_pair true : Set (Sym2 (Fin n))))) = E₁.indicator 1 := by
        ext G
        by_cases h : Piv_of j (G.edgeSet ∩ (B_non_j j : Set (Sym2 (Fin n)))) = T
        · have hE₁ : G ∈ E₁ := h
          rw [Set.indicator_of_mem hE₁, Pi.one_apply]
          simp only [g_pair, S_pair, h, ↓reduceIte]
        · have hE₁ : G ∉ E₁ := h
          rw [Set.indicator_of_notMem hE₁]
          simp only [g_pair, S_pair, h, ↓reduceIte]
      have hf2 : (fun G : SimpleGraph (Fin n) ↦
          g_pair false (G.edgeSet ∩ (S_pair false : Set (Sym2 (Fin n))))) = E₂.indicator 1 := by
        ext G
        have hiff : (∀ v ∈ T, s(j, v) ∉ G.edgeSet ∩ (B_inc_j j : Set (Sym2 (Fin n)))) ↔
            ∀ v ∈ T, ¬ G.Adj j v := by
          refine forall₂_congr fun v hvT ↦ not_congr ⟨fun h ↦ G.mem_edgeSet.mp h.1, fun h ↦ ?_⟩
          refine ⟨G.mem_edgeSet.mpr h, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ?_)⟩
          exact Finset.mem_erase.mpr ⟨fun hvj ↦ hj_not_T (hvj ▸ hvT), Finset.mem_univ v⟩
        simp only [g_pair, S_pair, Bool.false_eq_true, ↓reduceIte]
        split_ifs with hcond
        · have hE₂ : G ∈ E₂ := hiff.mp hcond
          rw [Set.indicator_of_mem hE₂, Pi.one_apply]
        · have hE₂ : G ∉ E₂ := fun hc ↦ hcond (hiff.mpr hc)
          rw [Set.indicator_of_notMem hE₂]
      rw [hf1, hf2] at hindep
      have hmul := IndepFun.integral_fun_mul_eq_mul_integral hindep
        Integrable.of_finite.aestronglyMeasurable Integrable.of_finite.aestronglyMeasurable
      have hf12 : (fun G : SimpleGraph (Fin n) ↦ E₁.indicator (1 : SimpleGraph (Fin n) → ℝ) G *
          E₂.indicator (1 : SimpleGraph (Fin n) → ℝ) G) = (E₁ ∩ E₂).indicator 1 := by
        ext G; by_cases h1 : G ∈ E₁ <;> by_cases h2 : G ∈ E₂ <;> simp [h1, h2]
      rw [hf12, integral_indicator_one (Set.toFinite _).measurableSet,
        integral_indicator_one (Set.toFinite _).measurableSet,
        integral_indicator_one (Set.toFinite _).measurableSet] at hmul
      let B_T : Finset (Sym2 (Fin n)) := T.image fun v ↦ s(j, v)
      have hBT_nd : ∀ e ∈ B_T, ¬ e.IsDiag := by
        intro e he
        obtain ⟨v, hvT, rfl⟩ := Finset.mem_image.mp he
        rw [Sym2.mk_isDiag_iff]; intro hEq; exact hj_not_T (hEq ▸ hvT)
      have hE₂_cyl : E₂ = {G : SimpleGraph (Fin n) |
          (∀ e ∈ (∅ : Finset (Sym2 (Fin n))), e ∈ G.edgeSet) ∧
          (∀ e ∈ B_T, e ∉ G.edgeSet)} := by
        ext G
        simp only [E₂, B_T, Set.mem_ofPred_eq, Finset.notMem_empty, IsEmpty.forall_iff,
          implies_true, true_and, Finset.mem_image, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂, mem_edgeSet]
      have hcyl := SimpleGraph.inhomogeneousRandomMeasure_cylinder (V := Fin n) prob
        (A := ∅) (B := B_T) (fun _ h ↦ (Finset.notMem_empty _ h).elim) hBT_nd
        (Finset.disjoint_empty_left _)
      have hprod_eq : ∏ e ∈ B_T, (1 - (prob e : ℝ)) = ∏ v ∈ T, (1 - (prob s(j, v) : ℝ)) := by
        refine Finset.prod_image fun v₁ _ v₂ hv₂ hEq ↦ ?_
        rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · rfl
        · exact False.elim (hj_not_T hv₂)
      have hnn : 0 ≤ ∏ v ∈ T, (1 - (prob s(j, v) : ℝ)) :=
        Finset.prod_nonneg fun v _ ↦ sub_nonneg.mpr (prob s(j, v)).2.2
      have hE₂_real : μ.real E₂ = ∏ v ∈ T, (1 - (prob s(j, v) : ℝ)) := by
        rw [measureReal_def, hE₂_cyl, hcyl, Finset.prod_empty, one_mul, hprod_eq,
          ENNReal.toReal_ofReal hnn]
      have hprod_le_exp : ∏ v ∈ T, (1 - (prob s(j, v) : ℝ)) ≤
          Real.exp (-∑ v ∈ T, (prob s(j, v) : ℝ)) := by
        rw [← Finset.sum_neg_distrib, Real.exp_sum]
        exact prod_le_prod_ham T _ _ (fun v _ ↦ sub_nonneg.mpr (prob s(j, v)).2.2)
          fun v _ ↦ by linarith [Real.add_one_le_exp (-(prob s(j, v) : ℝ))]
      have hα_T : α * (Fintype.card (Fin n) : ℝ) ≤ (T.card : ℝ) := by
        rw [Fintype.card_fin]
        exact (mul_le_mul_of_nonneg_right hα_D hn_pos.le).trans hTD
      have hsum_ge := hgood.sum_ge hj_not_T hα_T
      have hexp_le : Real.exp (-∑ v ∈ T, (prob s(j, v) : ℝ)) ≤
          Real.exp (-c₁ * D * (n : ℝ) * p) := by
        refine Real.exp_le_exp.mpr ?_
        have hmulD : c₁ * (D * (n : ℝ)) * p ≤ c₁ * (T.card : ℝ) * p :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTD hc₁.le) hp_pos.le
        linarith
      have hinter_eq : E₁ ∩ E₂ =
          {G | Piv_of j (G.edgeSet ∩ (B_non_j j : Set (Sym2 (Fin n)))) = T ∧
            ∀ v ∈ T, ¬ G.Adj j v} := rfl
      rw [← hinter_eq, hmul, hE₂_real]
      exact mul_le_mul_of_nonneg_left (hprod_le_exp.trans hexp_le) measureReal_nonneg
    have hsum_E₁_le1 :
        ∑ T ∈ validT,
          μ.real {G | Piv_of j (G.edgeSet ∩ (B_non_j j : Set (Sym2 (Fin n)))) = T} ≤ 1 := by
      have hpw : (validT : Set (Finset (Fin n))).PairwiseDisjoint fun T ↦
          {G : SimpleGraph (Fin n) |
            Piv_of j (G.edgeSet ∩ (B_non_j j : Set (Sym2 (Fin n)))) = T} := by
        intro T₁ _ T₂ _ hne
        refine Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne ?_
        exact h₁.symm.trans h₂
      have hunion_eq :
          μ (⋃ T ∈ validT,
              {G : SimpleGraph (Fin n) |
                Piv_of j (G.edgeSet ∩ (B_non_j j : Set (Sym2 (Fin n)))) = T}) =
            ∑ T ∈ validT,
              μ {G : SimpleGraph (Fin n) |
                Piv_of j (G.edgeSet ∩ (B_non_j j : Set (Sym2 (Fin n)))) = T} :=
        measure_biUnion_finset hpw fun _ _ ↦ (Set.toFinite _).measurableSet
      have hle_univ :
          μ (⋃ T ∈ validT,
              {G : SimpleGraph (Fin n) |
                Piv_of j (G.edgeSet ∩ (B_non_j j : Set (Sym2 (Fin n)))) = T}) ≤ 1 :=
        (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      rw [hunion_eq] at hle_univ
      have htoReal :
          ENNReal.toReal (∑ T ∈ validT,
            μ {G | Piv_of j (G.edgeSet ∩ (B_non_j j : Set (Sym2 (Fin n)))) = T}) =
          ∑ T ∈ validT,
            μ.real {G | Piv_of j (G.edgeSet ∩ (B_non_j j : Set (Sym2 (Fin n)))) = T} :=
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _
      have hmono := ENNReal.toReal_mono ENNReal.one_ne_top hle_univ
      rwa [htoReal, ENNReal.toReal_one] at hmono
    calc
      μ.real (BadJ j)
        ≤ μ.real (⋃ T ∈ validT,
            {G | Piv_of j (G.edgeSet ∩ (B_non_j j : Set (Sym2 (Fin n)))) = T ∧
              ∀ v ∈ T, ¬ G.Adj j v}) :=
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hBadJ_union)
      _ ≤ ∑ T ∈ validT,
            μ.real {G | Piv_of j (G.edgeSet ∩ (B_non_j j : Set (Sym2 (Fin n)))) = T ∧
              ∀ v ∈ T, ¬ G.Adj j v} :=
          measureReal_biUnion_le_ham μ validT _
      _ ≤ ∑ T ∈ validT,
            μ.real {G | Piv_of j (G.edgeSet ∩ (B_non_j j : Set (Sym2 (Fin n)))) = T} *
              Real.exp (-c₁ * D * (n : ℝ) * p) :=
          Finset.sum_le_sum hterm_le
      _ = (∑ T ∈ validT,
            μ.real {G | Piv_of j (G.edgeSet ∩ (B_non_j j : Set (Sym2 (Fin n)))) = T}) *
            Real.exp (-c₁ * D * (n : ℝ) * p) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * Real.exp (-c₁ * D * (n : ℝ) * p) :=
          mul_le_mul_of_nonneg_right hsum_E₁_le1 (Real.exp_pos _).le
      _ = Real.exp (-c₁ * D * (n : ℝ) * p) := one_mul _
  have hcompl_cov : {G : SimpleGraph (Fin n) | HasHamiltonianPath G}ᶜ ⊆
      (⋃ j ∈ (Finset.univ : Finset (Fin n)), BadJ j) ∪
        {G : SimpleGraph (Fin n) | IsGoodExpansion c₁ c₂ p G}ᶜ := by
    intro G hG
    by_cases hGoodG : IsGoodExpansion c₁ c₂ p G
    · left
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hsub_bad ⟨hG, hGoodG⟩)
      exact Set.mem_biUnion (Finset.mem_univ j) hj
    · exact Or.inr hGoodG
  have hunion_badJ :
      μ.real (⋃ j ∈ (Finset.univ : Finset (Fin n)), BadJ j) ≤
        (n : ℝ) * Real.exp (-c₁ * D * (n : ℝ) * p) := by
    calc
      μ.real (⋃ j ∈ (Finset.univ : Finset (Fin n)), BadJ j)
        ≤ ∑ j ∈ (Finset.univ : Finset (Fin n)), μ.real (BadJ j) :=
          measureReal_biUnion_le_ham μ Finset.univ BadJ
      _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin n)), Real.exp (-c₁ * D * (n : ℝ) * p) :=
          Finset.sum_le_sum fun j _ ↦ hBadJ_le j
      _ = (n : ℝ) * Real.exp (-c₁ * D * (n : ℝ) * p) := by simp
  have hGood_compl :
      μ.real {G : SimpleGraph (Fin n) | IsGoodExpansion c₁ c₂ p G}ᶜ ≤
        2 * Real.exp (-C₁ * (n : ℝ) * p) := by
    have hgood_prob := hGood_n prob hgood
    have hsum1 := measureReal_add_compl_eq_one_ham μ {G | IsGoodExpansion c₁ c₂ p G}
    linarith
  have hterm1 : (n : ℝ) * Real.exp (-c₁ * D * (n : ℝ) * p) ≤
      (1 / 2) * Real.exp (-θ * (n : ℝ) * p) := by
    have hθ_le : θ ≤ c₁ * D / 2 := min_le_right _ _
    have hexp_eq : (n : ℝ) * Real.exp (-c₁ * D * (n : ℝ) * p) =
        (1 / 2) * ((2 * (n : ℝ)) * Real.exp (-c₁ * D * (n : ℝ) * p)) := by ring
    have h2n_exp : 2 * (n : ℝ) = Real.exp (Real.log (2 * (n : ℝ))) :=
      (Real.exp_log (by positivity)).symm
    rw [hexp_eq, h2n_exp, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hmul_np : 2 * θ * ((n : ℝ) * p) ≤ (c₁ * D) * ((n : ℝ) * p) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_pos hn_pos hp_pos).le
    linarith
  have hterm2 : 2 * Real.exp (-C₁ * (n : ℝ) * p) ≤
      (1 / 2) * Real.exp (-θ * (n : ℝ) * p) := by
    have hθ_le : θ ≤ C₁ / 2 := min_le_left _ _
    have hexp_eq : 2 * Real.exp (-C₁ * (n : ℝ) * p) =
        (1 / 2) * (4 * Real.exp (-C₁ * (n : ℝ) * p)) := by ring
    have h4_exp : (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
    rw [hexp_eq, h4_exp, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hmul_np : 2 * θ * ((n : ℝ) * p) ≤ C₁ * ((n : ℝ) * p) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_pos hn_pos hp_pos).le
    linarith
  have hham_compl : μ.real {G : SimpleGraph (Fin n) | HasHamiltonianPath G}ᶜ ≤
      Real.exp (-θ * (n : ℝ) * p) := by
    have h1 := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hcompl_cov)
    have h2 := measureReal_union_le_ham μ (⋃ j ∈ (Finset.univ : Finset (Fin n)), BadJ j)
      {G : SimpleGraph (Fin n) | IsGoodExpansion c₁ c₂ p G}ᶜ
    have h3 : μ.real {G : SimpleGraph (Fin n) | HasHamiltonianPath G}ᶜ ≤
        (n : ℝ) * Real.exp (-c₁ * D * (n : ℝ) * p) + 2 * Real.exp (-C₁ * (n : ℝ) * p) :=
      h1.trans (h2.trans (add_le_add hunion_badJ hGood_compl))
    linarith
  have hsum_ham := measureReal_add_compl_eq_one_ham μ {G | HasHamiltonianPath G}
  linarith

/-- High-probability asymptotic corollary (`arXiv:2404.02267`, line 438): for any sequence of
`(α, c₁, c₂, C n^{-k/(k+1)})`-good probability assignments satisfying the conditions of Theorem 1,
`ℙ(E_HAM) → 1` as `n → ∞`. -/
theorem tendsto_hamiltonian_path_one {k : ℕ} (hk : 1 ≤ k) {α c₁ c₂ C : ℝ}
    (hα0 : 0 < α) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hC0 : 0 < C)
    (hC : C ≤ 1 / (10 * c₂))
    (hα : α ≤ min (7 / 8) ((C * c₁ / 8) ^ (k + 1)))
    (prob : ∀ n : ℕ, Sym2 (Fin n) → unitInterval)
    (hgood : ∀ᶠ n : ℕ in atTop,
      IsGoodProbAssignment α c₁ c₂ (C * (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) + 1))) (prob n)) :
    Tendsto
      (fun n : ℕ ↦ (inhomogeneousRandomMeasure (Fin n) (prob n)).real {G | HasHamiltonianPath G})
      atTop (nhds 1) := by
  obtain ⟨θ, hθ_pos, hthm⟩ := thm_hamiltonian_path hk hα0 hc₁ hc₂ hC0 hC hα
  have htend_exp : Tendsto
      (fun n : ℕ ↦ 1 - Real.exp (-θ * (n : ℝ) * (C * (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) + 1)))))
      atTop (nhds 1) := by
    have h_rpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / ((k : ℝ) + 1))) atTop atTop :=
      (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
    have h_lin : Tendsto (fun n : ℕ ↦ (θ * C) * (n : ℝ) ^ (1 / ((k : ℝ) + 1))) atTop atTop :=
      Tendsto.const_mul_atTop (mul_pos hθ_pos hC0) h_rpow
    have h_neg : Tendsto (fun n : ℕ ↦ -((θ * C) * (n : ℝ) ^ (1 / ((k : ℝ) + 1)))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp h_lin
    have h_exp0 : Tendsto
        (fun n : ℕ ↦ Real.exp (-((θ * C) * (n : ℝ) ^ (1 / ((k : ℝ) + 1))))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp h_neg
    have h_sub1 : Tendsto
        (fun n : ℕ ↦ 1 - Real.exp (-((θ * C) * (n : ℝ) ^ (1 / ((k : ℝ) + 1)))))
        atTop (nhds (1 - 0)) := tendsto_const_nhds.sub h_exp0
    rw [sub_zero] at h_sub1
    refine h_sub1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn1
    congr 2
    have h1 : (n : ℝ) * (C * (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) + 1))) =
        C * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) + 1))) := by
      rw [Real.rpow_one]; ring
    rw [show -θ * (n : ℝ) * (C * (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) + 1))) =
      -θ * ((n : ℝ) * (C * (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) + 1)))) by ring, h1,
      ← Real.rpow_add hn_pos]
    have hexp_eq : (1 : ℝ) + -(k : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) := by
      field_simp; ring
    rw [hexp_eq]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_exp tendsto_const_nhds ?_ ?_
  · filter_upwards [hthm, hgood] with n hn hg
    exact hn (prob n) hg
  · exact Eventually.of_forall fun _ ↦ measureReal_le_one_ham _ _

/-- Stochastic monotonicity of `inhomogeneousRandomMeasure` for upward-closed graph properties: if
`A : Set (SimpleGraph V)` is closed under adding edges (`G ≤ H → G ∈ A → H ∈ A`) and
`prob₁ e ≤ prob₂ e` for every non-diagonal pair `e`, then
`(inhomogeneousRandomMeasure V prob₁).real A ≤ (inhomogeneousRandomMeasure V prob₂).real A`. -/
theorem inhomogeneousRandomMeasure_real_mono_of_le {V : Type*} [Fintype V]
    {prob₁ prob₂ : Sym2 V → unitInterval}
    (hle : ∀ e : Sym2 V, ¬ e.IsDiag → (prob₁ e : ℝ) ≤ (prob₂ e : ℝ))
    {A : Set (SimpleGraph V)} (hmono : ∀ ⦃G H : SimpleGraph V⦄, G ≤ H → G ∈ A → H ∈ A) :
    (inhomogeneousRandomMeasure V prob₁).real A ≤
      (inhomogeneousRandomMeasure V prob₂).real A := by
  classical
  have hsingle : ∀ (e₀ : Sym2 V) (he₀ : ¬ e₀.IsDiag) (p_a p_b : Sym2 V → unitInterval),
      (p_a e₀ : ℝ) ≤ (p_b e₀ : ℝ) → (∀ e ≠ e₀, p_a e = p_b e) →
      (inhomogeneousRandomMeasure V p_a).real A ≤ (inhomogeneousRandomMeasure V p_b).real A := by
    intro e₀ he₀ p_a p_b hab hrest
    have hreal_eq : ∀ q : Sym2 V → unitInterval,
        (inhomogeneousRandomMeasure V q).real A =
          ∑ G ∈ Finset.univ.filter (· ∈ A), SimpleGraph.inhomogeneousWeight q G := by
      intro q
      have hset : A = ((Finset.univ.filter (· ∈ A) : Finset (SimpleGraph V)) :
          Set (SimpleGraph V)) := by ext G; simp
      rw [measureReal_def, hset, SimpleGraph.inhomogeneousRandomMeasure_apply_finset,
        ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
      exact Finset.sum_congr (by ext G; simp) fun G _ ↦
        ENNReal.toReal_ofReal (SimpleGraph.inhomogeneousWeight_nonneg q G)
    rw [hreal_eq p_a, hreal_eq p_b]
    let Base : Finset (SimpleGraph V) := Finset.univ.filter fun G₀ ↦ e₀ ∉ G₀.edgeSet
    let addEdge : SimpleGraph V → SimpleGraph V := fun G₀ ↦ fromEdgeSet (insert e₀ G₀.edgeSet)
    have hG₀_le : ∀ G₀ : SimpleGraph V, G₀ ≤ addEdge G₀ := fun G₀ _ _ hadj ↦ by
      rw [fromEdgeSet_adj]
      exact ⟨Set.mem_insert_of_mem _ (G₀.mem_edgeSet.mpr hadj), G₀.ne_of_adj hadj⟩
    have hadd_adj : ∀ (H : SimpleGraph V) (u v : V),
        (addEdge H).Adj u v ↔ (s(u, v) = e₀ ∨ H.Adj u v) ∧ u ≠ v := fun H u v ↦ by
      simp only [addEdge, fromEdgeSet_adj, Set.mem_insert_iff, mem_edgeSet]
    have hadd_mem : ∀ G₀ : SimpleGraph V, e₀ ∈ (addEdge G₀).edgeSet := fun G₀ ↦ by
      induction e₀ using Sym2.ind with | _ u v =>
      have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he₀
      simp [addEdge, mem_edgeSet, huv]
    have hadd_inj : Set.InjOn addEdge (Base : Set (SimpleGraph V)) := by
      intro G₁ h₁ G₂ h₂ hEq
      have h₁not : e₀ ∉ G₁.edgeSet := (Finset.mem_filter.mp h₁).2
      have h₂not : e₀ ∉ G₂.edgeSet := (Finset.mem_filter.mp h₂).2
      ext u v
      by_cases hdiag : u = v
      · subst hdiag; simp
      · by_cases he : s(u, v) = e₀
        · have h1 : ¬ G₁.Adj u v := fun ha ↦ h₁not (he ▸ G₁.mem_edgeSet.mpr ha)
          have h2 : ¬ G₂.Adj u v := fun ha ↦ h₂not (he ▸ G₂.mem_edgeSet.mpr ha)
          simp [h1, h2]
        · have hm : (addEdge G₁).Adj u v ↔ (addEdge G₂).Adj u v := by rw [hEq]
          rw [hadd_adj, hadd_adj] at hm
          exact ⟨fun h ↦ ((hm.mp ⟨Or.inr h, hdiag⟩).1).resolve_left he,
            fun h ↦ ((hm.mpr ⟨Or.inr h, hdiag⟩).1).resolve_left he⟩
    have huniv_part : (Finset.univ : Finset (SimpleGraph V)) = Base ∪ Base.image addEdge := by
      ext G
      simp only [Finset.mem_univ, true_iff, Finset.mem_union, Finset.mem_image, Base,
        Finset.mem_filter, true_and]
      by_cases he : e₀ ∈ G.edgeSet
      · right
        let G₀ := fromEdgeSet (G.edgeSet \ {e₀})
        have hG₀_not : e₀ ∉ G₀.edgeSet := by simp [G₀]
        refine ⟨G₀, hG₀_not, ?_⟩
        ext u v
        rw [hadd_adj]
        simp only [G₀, fromEdgeSet_adj, Set.mem_sdiff, mem_edgeSet, Set.mem_singleton_iff]
        constructor
        · rintro ⟨huv | ⟨⟨hadj, _⟩, _⟩, _⟩
          · exact G.mem_edgeSet.mp (huv ▸ he)
          · exact hadj
        · intro hadj
          have hne : u ≠ v := G.ne_of_adj hadj
          by_cases huv : s(u, v) = e₀
          · exact ⟨Or.inl huv, hne⟩
          · exact ⟨Or.inr ⟨⟨hadj, huv⟩, hne⟩, hne⟩
      · exact Or.inl he
    have hdisj_part : Disjoint Base (Base.image addEdge) := by
      refine Finset.disjoint_left.mpr fun G hB hI ↦ ?_
      obtain ⟨G₀, _, rfl⟩ := Finset.mem_image.mp hI
      exact (Finset.mem_filter.mp hB).2 (hadd_mem G₀)
    have hsum_pair : ∀ q : Sym2 V → unitInterval,
        ∑ G ∈ Finset.univ.filter (· ∈ A), SimpleGraph.inhomogeneousWeight q G =
          ∑ G₀ ∈ Base,
            ((if G₀ ∈ A then SimpleGraph.inhomogeneousWeight q G₀ else 0) +
              (if addEdge G₀ ∈ A then SimpleGraph.inhomogeneousWeight q (addEdge G₀) else 0)) := by
      intro q
      calc
        ∑ G ∈ Finset.univ.filter (· ∈ A), SimpleGraph.inhomogeneousWeight q G
          = ∑ G ∈ Finset.univ, if G ∈ A then SimpleGraph.inhomogeneousWeight q G else 0 := by
              rw [Finset.sum_ite]; simp
        _ = (∑ G₀ ∈ Base, if G₀ ∈ A then SimpleGraph.inhomogeneousWeight q G₀ else 0) +
              ∑ G ∈ Base.image addEdge,
                if G ∈ A then SimpleGraph.inhomogeneousWeight q G else 0 := by
              conv_lhs => rw [huniv_part]
              exact Finset.sum_union hdisj_part
        _ = _ := by
              rw [Finset.sum_image (fun x hx y hy h ↦ hadd_inj hx hy h), ← Finset.sum_add_distrib]
    rw [hsum_pair p_a, hsum_pair p_b]
    refine Finset.sum_le_sum fun G₀ hG₀ ↦ ?_
    have hG₀_not : e₀ ∉ G₀.edgeSet := (Finset.mem_filter.mp hG₀).2
    let W_rest : ℝ := ∏ e ∈ (SimpleGraph.nonDiagSym2Finset V).erase e₀,
      if e ∈ G₀.edgeSet then (p_a e : ℝ) else 1 - (p_a e : ℝ)
    have hW_nonneg : 0 ≤ W_rest := Finset.prod_nonneg fun e _ ↦ by
      split_ifs
      · exact (p_a e).2.1
      · exact sub_nonneg.mpr (p_a e).2.2
    have hW_eq_b : W_rest = ∏ e ∈ (SimpleGraph.nonDiagSym2Finset V).erase e₀,
        if e ∈ G₀.edgeSet then (p_b e : ℝ) else 1 - (p_b e : ℝ) := by
      refine Finset.prod_congr rfl fun e he ↦ ?_
      rw [hrest e (Finset.ne_of_mem_erase he)]
    have he₀_mem : e₀ ∈ SimpleGraph.nonDiagSym2Finset V :=
      SimpleGraph.mem_nonDiagSym2Finset_iff.mpr he₀
    have hadd_edge_iff : ∀ e ∈ (SimpleGraph.nonDiagSym2Finset V).erase e₀,
        (e ∈ (addEdge G₀).edgeSet ↔ e ∈ G₀.edgeSet) := by
      intro e he
      have hne : e ≠ e₀ := Finset.ne_of_mem_erase he
      have hnd : ¬ e.IsDiag := SimpleGraph.mem_nonDiagSym2Finset_iff.mp
        (Finset.mem_of_mem_erase he)
      induction e using Sym2.ind with | _ u v =>
      have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd
      simp [addEdge, mem_edgeSet, huv, hne]
    have hw0_a : SimpleGraph.inhomogeneousWeight p_a G₀ = (1 - (p_a e₀ : ℝ)) * W_rest := by
      rw [SimpleGraph.inhomogeneousWeight_def, ← Finset.mul_prod_erase _ _ he₀_mem]
      simp [hG₀_not, W_rest]
    have hw1_a : SimpleGraph.inhomogeneousWeight p_a (addEdge G₀) = (p_a e₀ : ℝ) * W_rest := by
      rw [SimpleGraph.inhomogeneousWeight_def, ← Finset.mul_prod_erase _ _ he₀_mem]
      simp only [hadd_mem G₀, ↓reduceIte]
      congr 1
      exact Finset.prod_congr rfl fun e he ↦ by simp [hadd_edge_iff e he]
    have hw0_b : SimpleGraph.inhomogeneousWeight p_b G₀ = (1 - (p_b e₀ : ℝ)) * W_rest := by
      rw [SimpleGraph.inhomogeneousWeight_def, ← Finset.mul_prod_erase _ _ he₀_mem, hW_eq_b]
      simp [hG₀_not]
    have hw1_b : SimpleGraph.inhomogeneousWeight p_b (addEdge G₀) = (p_b e₀ : ℝ) * W_rest := by
      rw [SimpleGraph.inhomogeneousWeight_def, ← Finset.mul_prod_erase _ _ he₀_mem, hW_eq_b]
      simp only [hadd_mem G₀, ↓reduceIte]
      congr 1
      exact Finset.prod_congr rfl fun e he ↦ by simp [hadd_edge_iff e he]
    by_cases h0A : G₀ ∈ A
    · have h1A : addEdge G₀ ∈ A := hmono (hG₀_le G₀) h0A
      simp only [h0A, h1A, ↓reduceIte, hw0_a, hw1_a, hw0_b, hw1_b]
      linarith
    · by_cases h1A : addEdge G₀ ∈ A
      · simp only [h0A, h1A, ↓reduceIte, zero_add, hw1_a, hw1_b]
        exact mul_le_mul_of_nonneg_right hab hW_nonneg
      · simp [h0A, h1A]
  have hfin : ∀ S : Finset (Sym2 V), (∀ e ∈ S, ¬ e.IsDiag) →
      ∀ p_cur : Sym2 V → unitInterval,
        (∀ e ∈ S, (p_cur e : ℝ) ≤ (prob₂ e : ℝ)) →
        (∀ e, ¬ e.IsDiag → e ∉ S → p_cur e = prob₂ e) →
        (inhomogeneousRandomMeasure V p_cur).real A ≤
          (inhomogeneousRandomMeasure V prob₂).real A := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _ p_cur _ heq
      have hsame : inhomogeneousRandomMeasure V p_cur = inhomogeneousRandomMeasure V prob₂ := by
        rw [SimpleGraph.inhomogeneousRandomMeasure_def, SimpleGraph.inhomogeneousRandomMeasure_def]
        refine Finset.sum_congr rfl fun G _ ↦ ?_
        congr 2
        rw [SimpleGraph.inhomogeneousWeight_def, SimpleGraph.inhomogeneousWeight_def]
        refine Finset.prod_congr rfl fun e he ↦ ?_
        rw [heq e (SimpleGraph.mem_nonDiagSym2Finset_iff.mp he) (Finset.notMem_empty e)]
      rw [hsame]
    | insert e₀ K he₀K ih =>
      intro hnd p_cur hle_cur heq_cur
      let p_mid : Sym2 V → unitInterval := fun e ↦ if e = e₀ then prob₂ e₀ else p_cur e
      have hstep1 : (inhomogeneousRandomMeasure V p_cur).real A ≤
          (inhomogeneousRandomMeasure V p_mid).real A := by
        refine hsingle e₀ (hnd e₀ (Finset.mem_insert_self e₀ K)) p_cur p_mid ?_ ?_
        · simp only [p_mid, ↓reduceIte]
          exact hle_cur e₀ (Finset.mem_insert_self e₀ K)
        · intro e hne; simp [p_mid, hne]
      have hstep2 : (inhomogeneousRandomMeasure V p_mid).real A ≤
          (inhomogeneousRandomMeasure V prob₂).real A := by
        refine ih (fun e he ↦ hnd e (Finset.mem_insert_of_mem he)) p_mid ?_ ?_
        · intro e heK
          have hne : e ≠ e₀ := fun h ↦ he₀K (h ▸ heK)
          simp only [p_mid, hne, ↓reduceIte]
          exact hle_cur e (Finset.mem_insert_of_mem heK)
        · intro e he_nd he_notK
          by_cases hee₀ : e = e₀
          · subst hee₀; simp [p_mid]
          · simp only [p_mid, hee₀, ↓reduceIte]
            exact heq_cur e he_nd fun hm ↦ (Finset.mem_insert.mp hm).elim hee₀ he_notK
      exact hstep1.trans hstep2
  exact hfin (SimpleGraph.nonDiagSym2Finset V)
    (fun _ he ↦ SimpleGraph.mem_nonDiagSym2Finset_iff.mp he) prob₁
    (fun e he ↦ hle e (SimpleGraph.mem_nonDiagSym2Finset_iff.mp he))
    (fun _ hnd hnot ↦ False.elim (hnot (SimpleGraph.mem_nonDiagSym2Finset_iff.mpr hnd)))

/-- Homogeneous coupling example (`arXiv:2404.02267`, line 440): if `0 < β < 1` and
`p_hom : ℕ → unitInterval` satisfies `p_hom(n) ≥ n^{-β}` for all sufficiently large `n`, then the
homogeneous random graph `G(Fin n, p_hom n)` contains a Hamiltonian path with high probability
(`→ 1` as `n → ∞`). -/
theorem homogeneous_hamiltonian_path_whp {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (p_hom : ℕ → unitInterval)
    (hp_hom : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-β) ≤ (p_hom n : ℝ)) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p_hom n)).real {G | HasHamiltonianPath G})
      atTop (nhds 1) := by
  have h1b : 0 < 1 - β := sub_pos.mpr hβ1
  obtain ⟨k, hk⟩ := exists_nat_gt (β / (1 - β))
  have hk_pos : (0 : ℝ) < (k : ℝ) := (div_pos hβ0 h1b).trans hk
  have hk1 : 1 ≤ k := Nat.cast_pos.mp hk_pos
  have hβ_lt : β < (k : ℝ) / ((k : ℝ) + 1) := by
    have h1 := (div_lt_iff₀ h1b).mp hk
    rw [lt_div_iff₀ (by positivity)]
    linarith
  let C : ℝ := 1 / 10
  let α : ℝ := (C / 8) ^ (k + 1)
  have hα_le78 : α ≤ 7 / 8 := by
    have hpow_le : (C / 8) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num [C])
    have hmul : α ≤ C / 8 := by
      dsimp only [α]
      rw [pow_succ']
      exact mul_le_of_le_one_right (by positivity) hpow_le
    norm_num [C] at hmul
    linarith
  obtain ⟨θ, hθ_pos, hthm⟩ := thm_hamiltonian_path (k := k) hk1 (α := α) (c₁ := 1) (c₂ := 1)
    (C := C) (by positivity) zero_lt_one zero_lt_one (by norm_num) (by norm_num)
    (le_min hα_le78 (by simp [α]))
  have hlow_le : ∀ᶠ n : ℕ in atTop,
      C * (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) + 1)) ≤ (n : ℝ) ^ (-β) := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hrpow : (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) + 1)) ≤ (n : ℝ) ^ (-β) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by rw [neg_div]; linarith)
    exact (mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _) (by norm_num [C])).trans
      hrpow
  have htend_low : Tendsto
      (fun n : ℕ ↦ 1 - Real.exp (-θ * (n : ℝ) * (C * (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) + 1)))))
      atTop (nhds 1) := by
    have h_rpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / ((k : ℝ) + 1))) atTop atTop :=
      (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
    have h_lin : Tendsto (fun n : ℕ ↦ (θ * C) * (n : ℝ) ^ (1 / ((k : ℝ) + 1))) atTop atTop :=
      Tendsto.const_mul_atTop (mul_pos hθ_pos (by norm_num [C])) h_rpow
    have h_exp0 : Tendsto
        (fun n : ℕ ↦ Real.exp (-((θ * C) * (n : ℝ) ^ (1 / ((k : ℝ) + 1))))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h_lin)
    have h_sub1 : Tendsto
        (fun n : ℕ ↦ 1 - Real.exp (-((θ * C) * (n : ℝ) ^ (1 / ((k : ℝ) + 1)))))
        atTop (nhds (1 - 0)) := tendsto_const_nhds.sub h_exp0
    rw [sub_zero] at h_sub1
    refine h_sub1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn1
    congr 2
    have h1 : (n : ℝ) * (C * (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) + 1))) =
        C * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) + 1))) := by
      rw [Real.rpow_one]; ring
    rw [show -θ * (n : ℝ) * (C * (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) + 1))) =
      -θ * ((n : ℝ) * (C * (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) + 1)))) by ring, h1,
      ← Real.rpow_add hn_pos]
    have hexp_eq : (1 : ℝ) + -(k : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) := by
      field_simp; ring
    rw [hexp_eq]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_low tendsto_const_nhds ?_ ?_
  · filter_upwards [hthm, hlow_le, hp_hom] with n hthm_n hlow_n hphom_n
    set p_n : ℝ := C * (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) + 1))
    have hp_nn : 0 ≤ p_n := by positivity
    have hp_le_hom : p_n ≤ (p_hom n : ℝ) := hlow_n.trans hphom_n
    have hp_le1 : p_n ≤ 1 := hp_le_hom.trans (p_hom n).2.2
    let q_low : unitInterval := ⟨p_n, hp_nn, hp_le1⟩
    have hbound := hthm_n (fun _ ↦ q_low) (isGoodProbAssignment_const (Fin n) α q_low)
    have hmono := inhomogeneousRandomMeasure_real_mono_of_le (V := Fin n)
      (prob₁ := fun _ ↦ q_low) (prob₂ := fun _ ↦ p_hom n)
      (A := {G | HasHamiltonianPath G})
      (fun _ _ ↦ hp_le_hom) (fun _ _ hGH hG ↦ HasHamiltonianPath.mono hGH hG)
    rw [← SimpleGraph.inhomogeneousRandomMeasure_const_eq_binomialRandom]
    exact hbound.trans hmono
  · exact Eventually.of_forall fun _ ↦ measureReal_le_one_ham _ _

end MainTheorem

end Papers.arxiv_2404_02267
