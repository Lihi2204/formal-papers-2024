module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suman Chakraborty, Remco van der Hofstad,
   Frank den Hollander, "Tame sparse exponential random graphs", arXiv:2406.17390,
   https://arxiv.org/abs/2406.17390, DOI: https://doi.org/10.3150/25-bej1926. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17390.Defs
public import Papers.arxiv_2406_17390.QBasicCounting
public import Papers.arxiv_2406_17390.VariationalStirling
public import Papers.arxiv_2406_17390.TriangleLowerBound
public import Papers.arxiv_2406_17390.TriangleLowerBoundResidues

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Second-Order Large Deviations for Vertices in Triangles and Disjointness

Formalizes Section 2 (Theorems `thm:ldp_vertices_in_triangle` and `structure:disjoint triangles`)
of Chakraborty–van der Hofstad–den Hollander using only standard Lean axioms:

1. **Exact subgraph probabilities and impossible counts** (`triangleVertexCount_ne_one_two`,
   `erdosRenyiMeasure_contains_subgraph_eq`, `erdosRenyiMeasure_contains_subgraph_le`).
2. **Uniform two-sided exponential bounds** for `(erdosRenyiMeasure (Fin n) p).real` on
   `{G | triangleVertexCount G = q}` and `{G | q ≤ triangleVertexCount G}` valid uniformly for
   arbitrary `p : unitInterval` with `n * p ∈ [lam_min, lam_max]`
   (`erdosRenyiMeasure_triangleVertexCount_eq_le_exp_uniform`,
   `erdosRenyiMeasure_triangleVertexCount_eq_ge_exp_uniform`,
   `erdosRenyiMeasure_triangleVertexCount_ge_le_exp_uniform`).
3. **Second-order LDP for `V_T(G_n)`** (`theorem_ldp_vertices_in_triangle_general`,
   `theorem_ldp_vertices_in_triangle_general_eq`, `theorem_ldp_vertices_in_triangle_linear`,
   `theorem_ldp_vertices_in_triangle_eq_of_abs_sub_le`,
   `theorem_ldp_vertices_in_triangle_eq_floor`).
4. **Almost all triangles are vertex-disjoint** (`theorem_most_triangles_disjoint`).
-/

public section

namespace Papers.arxiv_2406_17390

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Basic Graph & Subgraph Containment Probabilities -/

section BasicGraphAndSubgraph

/-- A graph cannot have exactly `1` or `2` vertices belonging to triangles. -/
theorem triangleVertexCount_ne_one_two {V : Type*} [Fintype V] (G : SimpleGraph V) :
    triangleVertexCount G ≠ 1 ∧ triangleVertexCount G ≠ 2 := by
  classical
  by_cases h0 : triangleVertexCount G = 0
  · exact ⟨by omega, by omega⟩
  · rw [triangleVertexCount_def] at h0
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
    rcases (mem_triangleVertices_iff G v).mp hv with ⟨a, b, hva, hvb, hab⟩
    have hsub : ({v, a, b} : Finset V) ⊆ triangleVertices G := by
      intro x hx
      rw [mem_triangleVertices_iff, inTriangle_def]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨a, b, hva, hvb, hab⟩
      · exact ⟨v, b, hva.symm, hab, hvb⟩
      · exact ⟨v, a, hvb.symm, hab.symm, hva⟩
    have hcard3 : ({v, a, b} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [G.ne_of_adj hab]
      · simp [G.ne_of_adj hva, G.ne_of_adj hvb]
    have hge3 : 3 ≤ triangleVertexCount G := by
      rw [triangleVertexCount_def, ← hcard3]
      exact Finset.card_le_card hsub
    exact ⟨by omega, by omega⟩

private lemma bernoulliProdMeasure_real_all_true {ι : Type*} [Finite ι] (p : unitInterval)
    (F : Finset ι) :
    (bernoulliProdMeasure (fun _ : ι ↦ p)).real {ω : ι → Bool | ∀ i ∈ F, ω i = true} =
      (p : ℝ) ^ F.card := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hset : {ω : ι → Bool | ∀ i ∈ F, ω i = true} =
      Set.univ.pi fun i : ι ↦ if i ∈ F then ({true} : Set Bool) else Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine ⟨fun h i ↦ by split_ifs with hi; exacts [Set.mem_singleton_iff.mpr (h i hi), trivial],
      fun h i hi ↦ ?_⟩
    have hi' := h i
    split_ifs at hi'
    exact Set.mem_singleton_iff.mp hi'
  have htrue : (bernoulliMeasure true false p {true}).toReal = (p : ℝ) := by
    have h2 : (bernoulliProdMeasure (fun _ : Unit ↦ p)).map (fun ω ↦ ω ()) =
        bernoulliMeasure true false p := map_eval_bernoulliProdMeasure (fun _ : Unit ↦ p) ()
    rw [← h2, Measure.map_apply (measurable_pi_apply ()) (measurableSet_singleton true),
      ← measureReal_def]
    exact bernoulliProdMeasure_real_eval_true (fun _ : Unit ↦ p) ()
  rw [hset, measureReal_def, bernoulliProdMeasure_eq_pi, Measure.pi_pi, ENNReal.toReal_prod]
  have hterm : ∀ i : ι,
      (bernoulliMeasure true false p (if i ∈ F then ({true} : Set Bool) else Set.univ)).toReal =
        if i ∈ F then (p : ℝ) else 1 := fun i ↦ by
    split_ifs with hi
    · exact htrue
    · simp
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Exact probability that an Erdős–Rényi random graph `G(n, p)` contains a fixed subgraph `H`. -/
theorem erdosRenyiMeasure_contains_subgraph_eq (n : ℕ) (p : unitInterval)
    (H : SimpleGraph (Fin n)) :
    (erdosRenyiMeasure (Fin n) p).real {G : SimpleGraph (Fin n) | H ≤ G} =
      (p : ℝ) ^ edgeCount H := by
  classical
  let ι := {e : Sym2 (Fin n) // ¬e.IsDiag}
  let F : Finset ι := Finset.univ.filter fun e : ι ↦ e.1 ∈ H.edgeSet
  have hcardF : F.card = edgeCount H := by
    rw [edgeCount_eq_card_edgeFinset H]
    refine Finset.card_bij (fun (e : ι) _ ↦ e.1)
      (fun _ he ↦ SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp he).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ ?_)
    have he' : e ∈ H.edgeSet := SimpleGraph.mem_edgeFinset.mp he
    exact ⟨⟨e, SimpleGraph.not_isDiag_of_mem_edgeSet _ he'⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'⟩, rfl⟩
  have hpre : (edgeBoolEquiv (Fin n)) ⁻¹' {G : SimpleGraph (Fin n) | H ≤ G} =
      {ω : ι → Bool | ∀ e ∈ F, ω e = true} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, F, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨fun hle e he ↦ (edgeBoolEquiv_mem_edgeSet (Fin n) ω e).mp
        (SimpleGraph.edgeSet_mono hle he), fun hω u v huv ↦ ?_⟩
    have hnd : ¬(s(u, v) : Sym2 (Fin n)).IsDiag := Sym2.mk_isDiag_iff.not.mpr (H.ne_of_adj huv)
    have hmem := (edgeBoolEquiv_mem_edgeSet (Fin n) ω ⟨s(u, v), hnd⟩).mpr
      (hω ⟨s(u, v), hnd⟩ ((SimpleGraph.mem_edgeSet H).mpr huv))
    rwa [SimpleGraph.mem_edgeSet] at hmem
  rw [erdosRenyiMeasure_real_apply, bernoulliHomMeasure_def, hpre,
    bernoulliProdMeasure_real_all_true, hcardF]

/-- Upper bound version of `erdosRenyiMeasure_contains_subgraph_eq`. -/
theorem erdosRenyiMeasure_contains_subgraph_le (n : ℕ) (p : unitInterval)
    (H : SimpleGraph (Fin n)) :
    (erdosRenyiMeasure (Fin n) p).real {G : SimpleGraph (Fin n) | H ≤ G} ≤
      (p : ℝ) ^ edgeCount H :=
  (erdosRenyiMeasure_contains_subgraph_eq n p H).le

private lemma measurableSet_simpleGraph (n : ℕ) (s : Set (SimpleGraph (Fin n))) :
    MeasurableSet s := by
  change MeasurableSpace.MeasurableSet' inferInstance s
  rw [SimpleGraph.measurableSpace_simpleGraph_eq_top]
  trivial

private lemma cond_toReal_eq_div (n : ℕ) (μ : Measure (SimpleGraph (Fin n)))
    (A B : Set (SimpleGraph (Fin n))) :
    (μ[A | B]).toReal = μ.real (B ∩ A) / μ.real B := by
  rw [ProbabilityTheory.cond_apply (measurableSet_simpleGraph n B), ENNReal.toReal_mul,
    ENNReal.toReal_inv, measureReal_def, measureReal_def, div_eq_inv_mul]

private lemma log_add_le_log_add_one {n k : ℕ} (hk : k ≤ n) (hn : 1 ≤ n) :
    Real.log ((n : ℝ) + (k : ℝ)) ≤ Real.log n + 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1 : Real.log ((n : ℝ) + (k : ℝ)) ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_le_log (by positivity) (by have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk; linarith)
  rw [Real.log_mul (by norm_num) hn_pos.ne'] at h1
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

end BasicGraphAndSubgraph

/-! ### 2. Uniform Exponential Upper and Lower Bounds -/

section UniformBounds

private noncomputable def qBasicC₁ : ℝ :=
  (1 / 3 : ℝ) * Real.log 6 - (1 / 3 : ℝ) * Real.log 3 - 1 / 3

private noncomputable def qBasicC₂ (lam_max : ℝ) : ℝ :=
  -(1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.log (max 1 lam_max)

private noncomputable def qBasicC₃ (lam_max : ℝ) : ℝ :=
  -1 - Real.log 2 - 2 * Real.log (max 1 lam_max)

private def validConfigs (q : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((Finset.range (q + 1) ×ˢ Finset.range (q + 1)) ×ˢ
    (Finset.range (q + 1) ×ˢ Finset.range (q + 1))).filter
    fun c ↦ c.1.1 + c.1.2 + c.2.1 + c.2.2 = q ∧ 3 ∣ c.1.1 ∧ 2 ∣ c.1.2

private lemma card_validConfigs_le (q : ℕ) : (validConfigs q).card ≤ (q + 1) ^ 4 := by
  refine (Finset.card_filter_le _ _).trans_eq ?_
  simp only [Finset.card_product, Finset.card_range]
  ring

private lemma HasQBasicConfig.edgeCount_eq_add {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ} (h : HasQBasicConfig G q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂) :
    edgeCount G = q + (ℓ₂ / 2 + 2 * ℓ₃₁ + ℓ₃₂) := by
  have h2e := h.two_mul_edgeCount
  have hsum := h.sum_eq
  have h2div : 2 * (ℓ₂ / 2) = ℓ₂ := Nat.mul_div_cancel' h.two_dvd
  omega

private lemma mul_log_div_const_eq {k : ℕ} {d : ℝ} (hd : 0 < d) :
    ((k : ℝ) / d) * Real.log ((k : ℝ) / d) =
      (1 / d) * (k : ℝ) * Real.log (k : ℝ) - (1 / d) * Real.log d * (k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [Real.log_div (Nat.cast_pos.mpr hk).ne' hd.ne']
    ring

/-- Single-configuration probability bound separating `(n)_q / n^q * (n*p)^q` from the
variational factor `exp(-qBasicVarObj ...)`. -/
private lemma qBasicConfig_prob_le {n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ} {lam_max : ℝ} {p : unitInterval}
    (hn : 1 ≤ n) (hq : q ≤ n) (hp0 : 0 < (p : ℝ)) (hnp : (n : ℝ) * (p : ℝ) ≤ lam_max)
    (hsum : ℓ₁ + ℓ₂ + ℓ₃₁ + ℓ₃₂ = q) (h3 : 3 ∣ ℓ₁) (h2 : 2 ∣ ℓ₂) :
    (erdosRenyiMeasure (Fin n) p).real
        (⋃ H ∈ qBasicConfigGraphs n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂, {G : SimpleGraph (Fin n) | H ≤ G}) ≤
      (n.descFactorial q : ℝ) / (n : ℝ) ^ q * ((n : ℝ) * (p : ℝ)) ^ q *
        Real.exp (-qBasicVarObj qBasicC₁ (qBasicC₂ lam_max) (qBasicC₃ lam_max)
          (ℓ₁ : ℝ) (ℓ₂ : ℝ) ((ℓ₃₁ + ℓ₃₂ : ℕ) : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set r : ℕ := ℓ₂ / 2 + 2 * ℓ₃₁ + ℓ₃₂
  set L : ℝ := max 1 lam_max
  have hL1 : 1 ≤ L := le_max_left 1 lam_max
  have hL_pos : 0 < L := by linarith
  have hlam_pos : 0 < (n : ℝ) * (p : ℝ) := mul_pos hn_pos hp0
  have hlam_le_L : (n : ℝ) * (p : ℝ) ≤ L := hnp.trans (le_max_right 1 lam_max)
  have hunion : (erdosRenyiMeasure (Fin n) p).real
        (⋃ H ∈ qBasicConfigGraphs n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂, {G : SimpleGraph (Fin n) | H ≤ G}) ≤
      ((qBasicConfigGraphs n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂).card : ℝ) * (p : ℝ) ^ (q + r) := by
    refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
    calc
      ∑ H ∈ qBasicConfigGraphs n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂,
          (erdosRenyiMeasure (Fin n) p).real {G : SimpleGraph (Fin n) | H ≤ G}
        = ∑ _H ∈ qBasicConfigGraphs n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂, (p : ℝ) ^ (q + r) :=
          Finset.sum_congr rfl fun H hH ↦ by
            rw [erdosRenyiMeasure_contains_subgraph_eq,
              (mem_qBasicConfigGraphs_iff.mp hH).edgeCount_eq_add]
      _ = ((qBasicConfigGraphs n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂).card : ℝ) * (p : ℝ) ^ (q + r) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  let D : ℝ :=
    (6 : ℝ) ^ (ℓ₁ / 3) * ((ℓ₁ / 3).factorial : ℝ) *
    (2 : ℝ) ^ (ℓ₂ / 2) * ((ℓ₂ / 2).factorial : ℝ) *
    ((ℓ₃₁ + ℓ₃₂).factorial : ℝ)
  have hD_pos : 0 < D := by positivity
  have hcard := card_qBasicConfigGraphs_le_simplified n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ hsum hq h3 h2
  have hstep2 :
      ((qBasicConfigGraphs n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂).card : ℝ) * (p : ℝ) ^ (q + r) ≤
        (n.descFactorial q : ℝ) / (n : ℝ) ^ q * ((n : ℝ) * (p : ℝ)) ^ q *
          ((2 : ℝ) ^ (ℓ₃₁ + ℓ₃₂) * L ^ r / D) := by
    have hmul := mul_le_mul_of_nonneg_right hcard (pow_nonneg hp0.le (q + r))
    have hrw :
        (n.descFactorial q : ℝ) / D * (2 : ℝ) ^ (ℓ₃₁ + ℓ₃₂) * (n : ℝ) ^ r * (p : ℝ) ^ (q + r) =
          (n.descFactorial q : ℝ) / (n : ℝ) ^ q * ((n : ℝ) * (p : ℝ)) ^ q *
            ((2 : ℝ) ^ (ℓ₃₁ + ℓ₃₂) * ((n : ℝ) * (p : ℝ)) ^ r / D) := by
      rw [pow_add (p : ℝ) q r, mul_pow, mul_pow]
      field_simp [hn_pos.ne', hD_pos.ne']
    calc
      ((qBasicConfigGraphs n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂).card : ℝ) * (p : ℝ) ^ (q + r)
        ≤ (n.descFactorial q : ℝ) / D * (2 : ℝ) ^ (ℓ₃₁ + ℓ₃₂) * (n : ℝ) ^ r *
            (p : ℝ) ^ (q + r) := by simpa only [D, r] using hmul
      _ = (n.descFactorial q : ℝ) / (n : ℝ) ^ q * ((n : ℝ) * (p : ℝ)) ^ q *
            ((2 : ℝ) ^ (ℓ₃₁ + ℓ₃₂) * ((n : ℝ) * (p : ℝ)) ^ r / D) := hrw
      _ ≤ (n.descFactorial q : ℝ) / (n : ℝ) ^ q * ((n : ℝ) * (p : ℝ)) ^ q *
            ((2 : ℝ) ^ (ℓ₃₁ + ℓ₃₂) * L ^ r / D) := by gcongr
  have hstep3 :
      (2 : ℝ) ^ (ℓ₃₁ + ℓ₃₂) * L ^ r / D ≤
        Real.exp (-qBasicVarObj qBasicC₁ (qBasicC₂ lam_max) (qBasicC₃ lam_max)
          (ℓ₁ : ℝ) (ℓ₂ : ℝ) ((ℓ₃₁ + ℓ₃₂ : ℕ) : ℝ)) := by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_div (by positivity) hD_pos.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hlogD : Real.log D =
        ((ℓ₁ / 3 : ℕ) : ℝ) * Real.log 6 + Real.log ((ℓ₁ / 3).factorial : ℝ) +
        ((ℓ₂ / 2 : ℕ) : ℝ) * Real.log 2 + Real.log ((ℓ₂ / 2).factorial : ℝ) +
        Real.log ((ℓ₃₁ + ℓ₃₂).factorial : ℝ) := by
      dsimp only [D]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1_div : ((ℓ₁ / 3 : ℕ) : ℝ) = (ℓ₁ : ℝ) / 3 := by
      have h' : (3 : ℝ) * ((ℓ₁ / 3 : ℕ) : ℝ) = (ℓ₁ : ℝ) := by exact_mod_cast Nat.mul_div_cancel' h3
      linarith
    have h2_div : ((ℓ₂ / 2 : ℕ) : ℝ) = (ℓ₂ : ℝ) / 2 := by
      have h' : (2 : ℝ) * ((ℓ₂ / 2 : ℕ) : ℝ) = (ℓ₂ : ℝ) := by exact_mod_cast Nat.mul_div_cancel' h2
      linarith
    have hfac1 := log_factorial_lower (ℓ₁ / 3)
    have hfac2 := log_factorial_lower (ℓ₂ / 2)
    have hfac3 := log_factorial_lower (ℓ₃₁ + ℓ₃₂)
    rw [h1_div, mul_log_div_const_eq (by norm_num : (0 : ℝ) < 3)] at hfac1
    rw [h2_div, mul_log_div_const_eq (by norm_num : (0 : ℝ) < 2)] at hfac2
    have hr_le : (r : ℝ) ≤ (ℓ₂ : ℝ) / 2 + 2 * ((ℓ₃₁ + ℓ₃₂ : ℕ) : ℝ) := by
      have hcast : (r : ℝ) ≤ ((ℓ₂ / 2 : ℕ) : ℝ) + 2 * ((ℓ₃₁ + ℓ₃₂ : ℕ) : ℝ) := by
        exact_mod_cast (show r ≤ ℓ₂ / 2 + 2 * (ℓ₃₁ + ℓ₃₂) by dsimp [r]; omega)
      linarith
    have hr_logL := mul_le_mul_of_nonneg_right hr_le (Real.log_nonneg hL1)
    rw [hlogD, h1_div, h2_div, qBasicVarObj_def]
    dsimp only [qBasicC₁, qBasicC₂, qBasicC₃, L] at *
    linarith
  exact (hunion.trans hstep2).trans (by gcongr)

/-- Uniform upper bound on `(erdosRenyiMeasure (Fin n) p).real {G | triangleVertexCount G = q}`
for all `q ≤ n` and `0 < n * p ≤ lam_max`. -/
theorem erdosRenyiMeasure_triangleVertexCount_eq_le_exp_uniform {lam_max : ℝ}
    (_hlam_max : 0 < lam_max) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : unitInterval,
      0 < (p : ℝ) → (n : ℝ) * (p : ℝ) ≤ lam_max → ∀ q ≤ n,
      (erdosRenyiMeasure (Fin n) p).real {G : SimpleGraph (Fin n) | triangleVertexCount G = q} ≤
        Real.exp (triangleMainLog n q ((n : ℝ) * (p : ℝ)) +
          C * ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1)) := by
  obtain ⟨C_var, hC_var_pos, hvar⟩ :=
    qBasicVarObj_lower_bound qBasicC₁ (qBasicC₂ lam_max) (qBasicC₃ lam_max)
  refine ⟨C_var + 10, by positivity, 2, ?_⟩
  intro n hn p hp0 hnp q hq
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  by_cases hq0 : q = 0
  · subst hq0
    rw [triangleMainLog_def]
    simp only [Nat.cast_zero, sub_zero, zero_div, Real.log_zero, mul_zero, zero_mul, Real.log_one,
      zero_add]
    have hle1 : (erdosRenyiMeasure (Fin n) p).real
        {G : SimpleGraph (Fin n) | triangleVertexCount G = 0} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
    exact hle1.trans (Real.exp_zero.symm.trans_le (Real.exp_le_exp.mpr (by positivity)))
  by_cases hq12 : q = 1 ∨ q = 2
  · have hempty : {G : SimpleGraph (Fin n) | triangleVertexCount G = q} = ∅ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rcases hq12 with rfl | rfl
      · exact (triangleVertexCount_ne_one_two G).1
      · exact (triangleVertexCount_ne_one_two G).2
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  have hq3 : 3 ≤ q := by omega
  set lam : ℝ := (n : ℝ) * (p : ℝ)
  have hlam_pos : 0 < lam := mul_pos hn_pos hp0
  have hcover : {G : SimpleGraph (Fin n) | triangleVertexCount G = q} ⊆
      ⋃ c ∈ validConfigs q,
        ⋃ H ∈ qBasicConfigGraphs n q c.1.1 c.1.2 c.2.1 c.2.2,
          {G : SimpleGraph (Fin n) | H ≤ G} := by
    intro G hG
    obtain ⟨H, hHG, hHbas⟩ := exists_isQBasic_le hG
    obtain ⟨ℓ₁, ℓ₂, ℓ₃₁, ℓ₃₂, hcfg⟩ := exists_hasQBasicConfig_of_isQBasic hHbas
    have hsum := hcfg.sum_eq
    have hc_mem : ((ℓ₁, ℓ₂), (ℓ₃₁, ℓ₃₂)) ∈ validConfigs q := by
      simp only [validConfigs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hsum, hcfg.three_dvd, hcfg.two_dvd⟩
    exact Set.mem_iUnion₂.mpr ⟨((ℓ₁, ℓ₂), (ℓ₃₁, ℓ₃₂)), hc_mem,
      Set.mem_iUnion₂.mpr ⟨H, mem_qBasicConfigGraphs_iff.mpr hcfg, hHG⟩⟩
  have hterm_le : ∀ c ∈ validConfigs q,
      (erdosRenyiMeasure (Fin n) p).real
          (⋃ H ∈ qBasicConfigGraphs n q c.1.1 c.1.2 c.2.1 c.2.2,
            {G : SimpleGraph (Fin n) | H ≤ G}) ≤
        Real.exp (triangleMainLog n q lam + 2 * Real.log ((n : ℝ) + 1) + 2 +
          C_var * (n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n) := by
    intro c hc
    have hc' := (Finset.mem_filter.mp hc).2
    have hprob := qBasicConfig_prob_le (lam_max := lam_max) hn1 hq hp0 hnp hc'.1 hc'.2.1 hc'.2.2
    have hdesc_pos : (0 : ℝ) < (n.descFactorial q : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hq)
    have hpref_le : (n.descFactorial q : ℝ) / (n : ℝ) ^ q * lam ^ q ≤
        Real.exp (-((n : ℝ) - q) * Real.log (1 - (q : ℝ) / n) - q +
          (q : ℝ) * Real.log lam + 2 * Real.log ((n : ℝ) + 1) + 2) := by
      rw [← Real.log_le_iff_le_exp (by positivity),
        Real.log_mul (div_pos hdesc_pos (pow_pos hn_pos q)).ne' (pow_pos hlam_pos q).ne',
        Real.log_div hdesc_pos.ne' (pow_pos hn_pos q).ne', Real.log_pow, Real.log_pow]
      have happrox := (abs_le.mp (log_descFactorial_sub_pow_approx hn1 hq)).2
      rw [show -(n : ℝ) * (1 - (q : ℝ) / n) = -((n : ℝ) - q) by field_simp [hn_pos.ne']] at happrox
      linarith
    have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 ≤ q)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have hvar_c := hvar (q : ℝ) hq_ge2 (c.1.1 : ℝ) (c.1.2 : ℝ) ((c.2.1 + c.2.2 : ℕ) : ℝ)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by exact_mod_cast (show c.1.1 + c.1.2 + (c.2.1 + c.2.2) = q by omega))
    have hqpow_le : (q : ℝ) ^ ((9 : ℝ) / 10) * Real.log q ≤
        (n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n :=
      mul_le_mul (Real.rpow_le_rpow hq_pos.le (Nat.cast_le.mpr hq) (by norm_num))
        (Real.log_le_log hq_pos (Nat.cast_le.mpr hq))
        (Real.log_nonneg (by linarith)) (Real.rpow_nonneg hn_pos.le _)
    have hqlog : (1 / 3 : ℝ) * (q : ℝ) * Real.log q + qBasicC₁ * q =
        (1 / 3 : ℝ) * q * Real.log ((1 / 3 : ℝ) * q) +
          (1 / 3 : ℝ) * q * Real.log 6 - (1 / 3 : ℝ) * q := by
      rw [show (1 / 3 : ℝ) * (q : ℝ) = (q : ℝ) / 3 by ring,
        Real.log_div hq_pos.ne' (by norm_num : (3 : ℝ) ≠ 0)]
      dsimp only [qBasicC₁]; ring
    have hexp_var :
        Real.exp (-qBasicVarObj qBasicC₁ (qBasicC₂ lam_max) (qBasicC₃ lam_max)
          (c.1.1 : ℝ) (c.1.2 : ℝ) ((c.2.1 + c.2.2 : ℕ) : ℝ)) ≤
        Real.exp (-((1 / 3 : ℝ) * q * Real.log ((1 / 3 : ℝ) * q) +
          (1 / 3 : ℝ) * q * Real.log 6 - (1 / 3 : ℝ) * q) +
          C_var * (n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hqpow_le hC_var_pos.le
      linarith
    refine hprob.trans ((mul_le_mul hpref_le hexp_var (Real.exp_pos _).le
      (Real.exp_pos _).le).trans_eq ?_)
    rw [← Real.exp_add, triangleMainLog_def]; congr 1; ring
  have hlog_n1 : Real.log ((n : ℝ) + 1) ≤ Real.log n + 1 := by
    simpa using log_add_le_log_add_one (k := 1) hn1 hn1
  have hcard_le : ((validConfigs q).card : ℝ) ≤ Real.exp (4 * Real.log ((n : ℝ) + 1)) := by
    have h1 : ((validConfigs q).card : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := by
      calc
        ((validConfigs q).card : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ 4 := by
          exact_mod_cast card_validConfigs_le q
        _ ≤ ((n : ℝ) + 1) ^ 4 := by push_cast; exact pow_le_pow_left₀ (by positivity) (by gcongr) 4
    have h2 : ((n : ℝ) + 1) ^ 4 = Real.exp (4 * Real.log ((n : ℝ) + 1)) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 4), Real.log_pow]
      push_cast; rfl
    linarith
  set E : ℝ := Real.exp (triangleMainLog n q lam + 2 * Real.log ((n : ℝ) + 1) + 2 +
    C_var * (n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n)
  calc
    (erdosRenyiMeasure (Fin n) p).real {G : SimpleGraph (Fin n) | triangleVertexCount G = q}
      ≤ ∑ c ∈ validConfigs q,
          (erdosRenyiMeasure (Fin n) p).real
            (⋃ H ∈ qBasicConfigGraphs n q c.1.1 c.1.2 c.2.1 c.2.2,
              {G : SimpleGraph (Fin n) | H ≤ G}) :=
        (measureReal_mono hcover (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ _c ∈ validConfigs q, E := Finset.sum_le_sum hterm_le
    _ = ((validConfigs q).card : ℝ) * E := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (4 * Real.log ((n : ℝ) + 1)) * E :=
        mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le
    _ ≤ Real.exp (triangleMainLog n q lam +
          (C_var + 10) * ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1)) := by
        dsimp only [E]; rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hpow_nn : 0 ≤ (n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n := by positivity
        nlinarith

private lemma exp_neg_two_mul_pow_le_one_sub_pow {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (m : ℕ) :
    Real.exp (-2 * (m : ℝ) * x) ≤ (1 - x) ^ m := by
  have h1x : 0 < 1 - x := by linarith
  have h1 : Real.exp (-2 * x) ≤ 1 - x := by
    rw [← Real.le_log_iff_exp_le h1x]
    have hlog := Real.one_sub_inv_le_log_of_pos h1x
    have hbound : -2 * x ≤ 1 - (1 - x)⁻¹ := by
      rw [show 1 - (1 - x)⁻¹ = -(x / (1 - x)) by field_simp [h1x.ne']; ring,
        show -2 * x = -(2 * x) by ring, neg_le_neg_iff, div_le_iff₀ h1x]
      nlinarith
    linarith
  calc
    Real.exp (-2 * (m : ℝ) * x) = Real.exp ((m : ℝ) * (-2 * x)) := by congr 1; ring
    _ = (Real.exp (-2 * x)) ^ m := Real.exp_nat_mul (-2 * x) m
    _ ≤ (1 - x) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le h1 m

/-- Uniform lower bound on `(erdosRenyiMeasure (Fin n) p).real {G | triangleVertexCount G = q}`
for all `q ≤ n` with `q = 0 ∨ 3 ≤ q` and `lam_min ≤ n * p ≤ lam_max`. -/
theorem erdosRenyiMeasure_triangleVertexCount_eq_ge_exp_uniform {lam_min lam_max : ℝ}
    (hlam_min : 0 < lam_min) (hlam : lam_min ≤ lam_max) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : unitInterval,
      lam_min ≤ (n : ℝ) * (p : ℝ) → (n : ℝ) * (p : ℝ) ≤ lam_max →
      ∀ q ≤ n, q = 0 ∨ 3 ≤ q →
      Real.exp (triangleMainLog n q ((n : ℝ) * (p : ℝ)) - C * (Real.log n + 1)) ≤
        (erdosRenyiMeasure (Fin n) p).real
          {G : SimpleGraph (Fin n) | triangleVertexCount G = q} := by
  let C : ℝ :=
    25 + Real.log 2 + Real.log 16 + |Real.log lam_min| + 4 * lam_max ^ 2 + 2 * lam_max ^ 3
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog16_nn : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  have hlm_pos : 0 < lam_max := lt_of_lt_of_le hlam_min hlam
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, max 4 (Nat.ceil (2 * lam_max) + 1), ?_⟩
  intro n hn p hnp_lo hnp_hi q hq hq_case
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have h2lam : 2 * lam_max ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn))
  have hp_le_half : (p : ℝ) ≤ 1 / 2 := by
    have : (p : ℝ) ≤ lam_max / (n : ℝ) := (le_div_iff₀' hn_pos).mpr hnp_hi
    have : lam_max / (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
    linarith
  have hp0 : 0 < (p : ℝ) := pos_of_mul_pos_right (lt_of_lt_of_le hlam_min hnp_lo) hn_pos.le
  have hchoose3 : ((n.choose 3 : ℕ) : ℝ) ≤ (n : ℝ) ^ 3 := by
    have hnat : n.choose 3 ≤ n ^ 3 := by
      rw [Nat.choose_eq_descFactorial_div_factorial]
      exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow n 3)
    exact_mod_cast hnat
  have hfac3 : Real.exp (-2 * lam_max ^ 3) ≤ (1 - (p : ℝ) ^ 3) ^ (n.choose 3) := by
    refine le_trans ?_ (exp_neg_two_mul_pow_le_one_sub_pow (pow_nonneg hp0.le 3)
      (by nlinarith [pow_nonneg hp0.le 2]) (n.choose 3))
    apply Real.exp_le_exp.mpr
    have hprod : ((n.choose 3 : ℕ) : ℝ) * (p : ℝ) ^ 3 ≤ lam_max ^ 3 := by
      calc
        ((n.choose 3 : ℕ) : ℝ) * (p : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 * (p : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right hchoose3 (pow_nonneg hp0.le 3)
        _ = ((n : ℝ) * (p : ℝ)) ^ 3 := (mul_pow _ _ _).symm
        _ ≤ lam_max ^ 3 := pow_le_pow_left₀ (mul_nonneg hn_pos.le hp0.le) hnp_hi 3
    linarith
  rcases hq_case with rfl | hq3
  · rw [triangleMainLog_def]
    simp only [Nat.cast_zero, sub_zero, zero_div, Real.log_zero, mul_zero, zero_mul, Real.log_one,
      zero_add, zero_sub]
    refine le_trans (Real.exp_le_exp.mpr ?_)
      (hfac3.trans (erdosRenyiMeasure_triangleVertexCount_eq_zero_ge n p))
    dsimp only [C]
    nlinarith [sq_nonneg lam_max, abs_nonneg (Real.log lam_min)]
  · set lam : ℝ := (n : ℝ) * (p : ℝ)
    have hlam_pos : 0 < lam := lt_of_lt_of_le hlam_min hnp_lo
    have hp_eq : (p : ℝ) = lam / n := by dsimp only [lam]; field_simp [hn_pos.ne']
    have hfac1 : Real.exp (-Real.log 16) ≤ (1 - (p : ℝ)) ^ 4 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 16)]
      exact (show (16 : ℝ)⁻¹ = (1 / 2 : ℝ) ^ 4 by norm_num).trans_le
        (pow_le_pow_left₀ (by norm_num) (by linarith) 4)
    have hfac2 : Real.exp (-4 * lam_max ^ 2) ≤ (1 - (p : ℝ) ^ 2) ^ (n * (q + 1)) := by
      refine le_trans ?_ (exp_neg_two_mul_pow_le_one_sub_pow (pow_nonneg hp0.le 2)
        (by nlinarith) (n * (q + 1)))
      apply Real.exp_le_exp.mpr
      have hq1_le : ((n * (q + 1) : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
        exact_mod_cast (show n * (q + 1) ≤ 2 * n ^ 2 by nlinarith)
      have hprod : ((n * (q + 1) : ℕ) : ℝ) * (p : ℝ) ^ 2 ≤ 2 * lam_max ^ 2 := by
        calc
          ((n * (q + 1) : ℕ) : ℝ) * (p : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 2 * (p : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hq1_le (pow_nonneg hp0.le 2)
          _ = 2 * ((n : ℝ) * (p : ℝ)) ^ 2 := by ring
          _ ≤ 2 * lam_max ^ 2 := by gcongr
      linarith
    have h6_le : (6 : ℝ) ^ (q / 3) ≤ (6 : ℝ) ^ ((q : ℝ) / 3) := by
      rw [← Real.rpow_natCast (6 : ℝ) (q / 3)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hmul' : (3 : ℝ) * ((q / 3 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.mul_div_le q 3
      linarith
    have hdesc_pos : (0 : ℝ) < (n.descFactorial q : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hq)
    have hM_comb :
        Real.exp (triangleMainLog n q lam - (10 * Real.log ((n : ℝ) + 2) + 10)) ≤
          (n.descFactorial q : ℝ) / ((6 : ℝ) ^ (q / 3) * ((q / 3).factorial : ℝ)) *
            (p : ℝ) ^ q := by
      have hM_ge :
          Real.exp (triangleMainLog n q lam - (10 * Real.log ((n : ℝ) + 2) + 10)) ≤
            (n.descFactorial q : ℝ) / ((6 : ℝ) ^ ((q : ℝ) / 3) * ((q / 3).factorial : ℝ)) *
              (lam / n) ^ q := by
        rw [← Real.le_log_iff_exp_le (by positivity)]
        linarith [(abs_le.mp (abs_log_falling_div_sub_triangleMainLog_le hn1 hq hlam_pos)).1]
      refine hM_ge.trans ?_
      rw [← hp_eq]
      gcongr
    have hp_ge : Real.exp (Real.log lam_min - Real.log n) ≤ (p : ℝ) := by
      rw [Real.exp_sub, Real.exp_log hlam_min, Real.exp_log hn_pos]
      exact (div_le_iff₀' hn_pos).mpr hnp_lo
    have hlog_n2 : Real.log ((n : ℝ) + 2) ≤ Real.log n + 1 := by
      simpa using log_add_le_log_add_one (k := 2) (by omega) hn1
    have h1p0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    have h1p20 : 0 ≤ 1 - (p : ℝ) ^ 2 := sub_nonneg.mpr (pow_le_one₀ hp0.le p.2.2)
    have hprod_ge :
        Real.exp (triangleMainLog n q lam - C * (Real.log n + 1)) ≤
          (1 / 2 : ℝ) * ((n.descFactorial q : ℝ) / ((6 : ℝ) ^ (q / 3) * ((q / 3).factorial : ℝ))) *
            (p : ℝ) ^ (q + 1) * (1 - (p : ℝ)) ^ 4 *
            (1 - (p : ℝ) ^ 2) ^ (n * (q + 1)) * (1 - (p : ℝ) ^ 3) ^ (n.choose 3) := by
      have hrearr :
          (1 / 2 : ℝ) * ((n.descFactorial q : ℝ) / ((6 : ℝ) ^ (q / 3) * ((q / 3).factorial : ℝ))) *
              (p : ℝ) ^ (q + 1) * (1 - (p : ℝ)) ^ 4 *
              (1 - (p : ℝ) ^ 2) ^ (n * (q + 1)) * (1 - (p : ℝ) ^ 3) ^ (n.choose 3) =
            (1 / 2 : ℝ) *
              ((n.descFactorial q : ℝ) / ((6 : ℝ) ^ (q / 3) * ((q / 3).factorial : ℝ)) *
                (p : ℝ) ^ q) *
              (p : ℝ) * (1 - (p : ℝ)) ^ 4 *
              (1 - (p : ℝ) ^ 2) ^ (n * (q + 1)) * (1 - (p : ℝ) ^ 3) ^ (n.choose 3) := by
        rw [pow_succ]; ring
      rw [hrearr]
      calc
        Real.exp (triangleMainLog n q lam - C * (Real.log n + 1))
          ≤ Real.exp (-Real.log 2 +
              (triangleMainLog n q lam - (10 * Real.log ((n : ℝ) + 2) + 10)) +
              (Real.log lam_min - Real.log n) +
              (-Real.log 16) + (-4 * lam_max ^ 2) + (-2 * lam_max ^ 3)) := by
            apply Real.exp_le_exp.mpr
            have hneg_abs : -|Real.log lam_min| ≤ Real.log lam_min := neg_abs_le _
            dsimp only [C]
            nlinarith [sq_nonneg lam_max, pow_nonneg hlm_pos.le 3, abs_nonneg (Real.log lam_min)]
        _ = (1 / 2 : ℝ) *
              Real.exp (triangleMainLog n q lam - (10 * Real.log ((n : ℝ) + 2) + 10)) *
              Real.exp (Real.log lam_min - Real.log n) *
              Real.exp (-Real.log 16) * Real.exp (-4 * lam_max ^ 2) *
              Real.exp (-2 * lam_max ^ 3) := by
            simp only [Real.exp_add]
            rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
        _ ≤ _ := by gcongr
    exact hprod_ge.trans (erdosRenyiMeasure_triangleVertexCount_eq_ge_unified n q hq3 hq p)

private noncomputable def triangleMainLogCont (n : ℕ) (lam x : ℝ) : ℝ :=
  -((n : ℝ) - x) * Real.log (1 - x / n) -
    (1 / 3 : ℝ) * x * Real.log ((1 / 3 : ℝ) * x) -
    (2 / 3 : ℝ) * x - (1 / 3 : ℝ) * x * Real.log 6 + x * Real.log lam

private lemma triangleMainLogCont_nat (n q : ℕ) (lam : ℝ) :
    triangleMainLogCont n lam (q : ℝ) = triangleMainLog n q lam := by
  rw [triangleMainLogCont, triangleMainLog_def]

private lemma continuous_triangleMainLogCont (n : ℕ) (lam : ℝ) (hn : 1 ≤ n) :
    Continuous (triangleMainLogCont n lam) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hEq : triangleMainLogCont n lam = fun x ↦
      -(n : ℝ) * ((1 - x / n) * Real.log (1 - x / n)) -
        ((1 / 3 : ℝ) * x * Real.log ((1 / 3 : ℝ) * x)) -
        (2 / 3 : ℝ) * x - (1 / 3 : ℝ) * x * Real.log 6 + x * Real.log lam := by
    ext x
    dsimp only [triangleMainLogCont]
    rw [show (n : ℝ) - x = (n : ℝ) * (1 - x / n) by field_simp [hn_pos.ne']]
    ring
  rw [hEq]
  have h1 : Continuous (fun x : ℝ ↦ -(n : ℝ) * ((1 - x / n) * Real.log (1 - x / n))) :=
    continuous_const.mul
      (Real.continuous_mul_log.comp (continuous_const.sub (continuous_id.div_const _)))
  have h2 : Continuous (fun x : ℝ ↦ ((1 / 3 : ℝ) * x) * Real.log ((1 / 3 : ℝ) * x)) :=
    Real.continuous_mul_log.comp (continuous_const.mul continuous_id)
  exact (((h1.sub h2).sub (continuous_const.mul continuous_id)).sub
    ((continuous_const.mul continuous_id).mul continuous_const)).add
    (continuous_id.mul continuous_const)

private lemma hasDerivAt_triangleMainLogCont {n : ℕ} {lam x : ℝ} (hn : 1 ≤ n)
    (hx0 : 0 < x) (hxn : x < (n : ℝ)) :
    HasDerivAt (triangleMainLogCont n lam)
      (Real.log (1 - x / n) - (1 / 3 : ℝ) * Real.log ((1 / 3 : ℝ) * x) -
        (1 / 3 : ℝ) * Real.log 6 + Real.log lam) x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1x_pos : 0 < 1 - x / n := by rw [sub_pos, div_lt_one hn_pos]; exact hxn
  have hx3_pos : 0 < (1 / 3 : ℝ) * x := by positivity
  have hd_u : HasDerivAt (fun t : ℝ ↦ 1 - t / n) (-(1 / (n : ℝ))) x := by
    have := (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id x).div_const (n : ℝ))
    simpa using this
  have hd_a : HasDerivAt (fun t : ℝ ↦ -((n : ℝ) - t)) 1 x := by
    have := ((hasDerivAt_const x (n : ℝ)).fun_sub (hasDerivAt_id x)).fun_neg
    simpa using this
  have hd_t1 := hd_a.fun_mul (hd_u.log h1x_pos.ne')
  have hd_x3 : HasDerivAt (fun t : ℝ ↦ (1 / 3 : ℝ) * t) (1 / 3 : ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul (1 / 3 : ℝ)
  have hd_t2 := hd_x3.fun_mul (hd_x3.log hx3_pos.ne')
  have hd_t3 : HasDerivAt (fun t : ℝ ↦ (2 / 3 : ℝ) * t) (2 / 3 : ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul (2 / 3 : ℝ)
  have hd_t4 : HasDerivAt (fun t : ℝ ↦ (1 / 3 : ℝ) * t * Real.log 6)
      ((1 / 3 : ℝ) * Real.log 6) x := by
    simpa [mul_assoc] using hd_x3.mul_const (Real.log 6)
  have hd_t5 : HasDerivAt (fun t : ℝ ↦ t * Real.log lam) (Real.log lam) x := by
    simpa using (hasDerivAt_id x).mul_const (Real.log lam)
  have hd_all := (((hd_t1.fun_sub hd_t2).fun_sub hd_t3).fun_sub hd_t4).fun_add hd_t5
  have hcancel1 : -((n : ℝ) - x) * (-(1 / (n : ℝ)) / (1 - x / n)) = 1 := by
    rw [show 1 - x / n = ((n : ℝ) - x) / n by field_simp [hn_pos.ne']]
    have hnx_ne : (n : ℝ) - x ≠ 0 := (sub_pos.mpr hxn).ne'
    field_simp [hn_pos.ne', hnx_ne]
  have hcancel2 : (1 / 3 : ℝ) * x * ((1 / 3 : ℝ) / ((1 / 3 : ℝ) * x)) = 1 / 3 := by
    field_simp [hx3_pos.ne']
  have hsimp :
      1 * Real.log (1 - x / n) + -((n : ℝ) - x) * (-(1 / (n : ℝ)) / (1 - x / n)) -
          ((1 / 3 : ℝ) * Real.log ((1 / 3 : ℝ) * x) +
            (1 / 3 : ℝ) * x * ((1 / 3 : ℝ) / ((1 / 3 : ℝ) * x))) -
          2 / 3 - 1 / 3 * Real.log 6 + Real.log lam =
        Real.log (1 - x / n) - (1 / 3 : ℝ) * Real.log ((1 / 3 : ℝ) * x) -
          (1 / 3 : ℝ) * Real.log 6 + Real.log lam := by
    rw [hcancel1, hcancel2]; ring
  rw [hsimp] at hd_all
  exact hd_all

/-- Monotonicity of `triangleMainLog n q lam` for `q ≥ 3 * lam ^ 3`. -/
theorem triangleMainLog_le_of_le {n q q' : ℕ} {lam : ℝ} (hn : 1 ≤ n) (hlam : 0 < lam)
    (h3 : 3 * lam ^ 3 ≤ (q : ℝ)) (hqq' : q ≤ q') (hq'n : q' ≤ n) :
    triangleMainLog n q' lam ≤ triangleMainLog n q lam := by
  rw [← triangleMainLogCont_nat, ← triangleMainLogCont_nat]
  rcases eq_or_lt_of_le hqq' with rfl | hlt
  · exact le_rfl
  · have hlt' : (q : ℝ) < (q' : ℝ) := Nat.cast_lt.mpr hlt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (triangleMainLogCont n lam)
      (fun x ↦ Real.log (1 - x / n) - (1 / 3 : ℝ) * Real.log ((1 / 3 : ℝ) * x) -
        (1 / 3 : ℝ) * Real.log 6 + Real.log lam) hlt'
      (continuous_triangleMainLogCont n lam hn).continuousOn
      (fun x hx ↦ hasDerivAt_triangleMainLogCont hn
        (lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ 3 * lam ^ 3) (h3.trans_lt hx.1))
        (lt_of_lt_of_le hx.2 (Nat.cast_le.mpr hq'n)))
    have hc_pos : 0 < c := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ 3 * lam ^ 3) (h3.trans_lt hc.1)
    have hcn : c < (n : ℝ) := lt_of_lt_of_le hc.2 (Nat.cast_le.mpr hq'n)
    have h1 : Real.log (1 - c / n) ≤ 0 :=
      Real.log_nonpos (by rw [sub_nonneg, div_le_one hn_pos]; exact hcn.le)
        (by linarith [div_pos hc_pos hn_pos])
    have h2 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
    have hlog_c : 3 * Real.log lam ≤ Real.log ((1 / 3 : ℝ) * c) := by
      have h := Real.log_le_log (pow_pos hlam 3) (show lam ^ 3 ≤ (1 / 3 : ℝ) * c by linarith [hc.1])
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have hslope_le : (triangleMainLogCont n lam q' - triangleMainLogCont n lam q) /
        ((q' : ℝ) - (q : ℝ)) ≤ 0 := by rw [← hslope]; linarith
    have hpos : 0 < (q' : ℝ) - (q : ℝ) := sub_pos.mpr hlt'
    have hdiff_le := mul_nonpos_of_nonpos_of_nonneg hslope_le hpos.le
    rw [div_mul_cancel₀ _ hpos.ne'] at hdiff_le
    linarith

/-- Uniform upper bound on `(erdosRenyiMeasure (Fin n) p).real {G | q ≤ triangleVertexCount G}`
when `q ≥ c * n^(19/20)` and `lam_min ≤ n * p ≤ lam_max`. -/
theorem erdosRenyiMeasure_triangleVertexCount_ge_le_exp_uniform {lam_min lam_max c : ℝ}
    (hlam_min : 0 < lam_min) (hlam : lam_min ≤ lam_max) (hc : 0 < c) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : unitInterval,
      lam_min ≤ (n : ℝ) * (p : ℝ) → (n : ℝ) * (p : ℝ) ≤ lam_max →
      ∀ q ≤ n, c * (n : ℝ) ^ ((19 : ℝ) / 20) ≤ (q : ℝ) →
      (erdosRenyiMeasure (Fin n) p).real {G : SimpleGraph (Fin n) | q ≤ triangleVertexCount G} ≤
        Real.exp (triangleMainLog n q ((n : ℝ) * (p : ℝ)) +
          C * ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1)) := by
  have hlam_max : 0 < lam_max := lt_of_lt_of_le hlam_min hlam
  obtain ⟨C_eq, hC_eq_pos, N_eq, heq⟩ :=
    erdosRenyiMeasure_triangleVertexCount_eq_le_exp_uniform hlam_max
  have htend : Tendsto (fun n : ℕ ↦ c * (n : ℝ) ^ ((19 : ℝ) / 20)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 19 / 20)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨N_big, hN_big⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop (3 * lam_max ^ 3))
  refine ⟨C_eq + 2, by positivity, max (max N_eq N_big) 2, ?_⟩
  intro n hn p hnp_lo hnp_hi q hq hqc
  have hn_eq : N_eq ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_big : N_big ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 < (p : ℝ) := pos_of_mul_pos_right (lt_of_lt_of_le hlam_min hnp_lo) hn_pos.le
  set lam : ℝ := (n : ℝ) * (p : ℝ)
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlam_min hnp_lo
  have h3lam : 3 * lam ^ 3 ≤ (q : ℝ) :=
    (show 3 * lam ^ 3 ≤ 3 * lam_max ^ 3 by gcongr).trans ((hN_big n hn_big).trans hqc)
  have hcover : {G : SimpleGraph (Fin n) | q ≤ triangleVertexCount G} ⊆
      ⋃ q' ∈ Finset.Icc q n, {G : SimpleGraph (Fin n) | triangleVertexCount G = q'} := fun G hG ↦
    Set.mem_iUnion₂.mpr ⟨triangleVertexCount G,
      Finset.mem_Icc.mpr ⟨hG, by simpa using triangleVertexCount_le_card G⟩, rfl⟩
  have hterm : ∀ q' ∈ Finset.Icc q n,
      (erdosRenyiMeasure (Fin n) p).real {G : SimpleGraph (Fin n) | triangleVertexCount G = q'} ≤
        Real.exp (triangleMainLog n q lam +
          C_eq * ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1)) := by
    intro q' hq'
    rcases Finset.mem_Icc.mp hq' with ⟨hqq', hq'n⟩
    refine (heq n hn_eq p hp0 hnp_hi q' hq'n).trans (Real.exp_le_exp.mpr ?_)
    linarith [triangleMainLog_le_of_le hn1 hlam_pos h3lam hqq' hq'n]
  have hcard_le : ((Finset.Icc q n).card : ℝ) ≤ Real.exp (Real.log n + 1) := by
    have h1 : ((Finset.Icc q n).card : ℝ) ≤ (n : ℝ) + 1 := by
      exact_mod_cast (show (Finset.Icc q n).card ≤ n + 1 by rw [Nat.card_Icc]; omega)
    have hlog : Real.log ((n : ℝ) + 1) ≤ Real.log n + 1 := by
      simpa using log_add_le_log_add_one (k := 1) hn1 hn1
    exact h1.trans ((Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.mpr hlog))
  set E : ℝ := Real.exp (triangleMainLog n q lam +
    C_eq * ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1))
  calc
    (erdosRenyiMeasure (Fin n) p).real {G : SimpleGraph (Fin n) | q ≤ triangleVertexCount G}
      ≤ ∑ q' ∈ Finset.Icc q n,
          (erdosRenyiMeasure (Fin n) p).real
            {G : SimpleGraph (Fin n) | triangleVertexCount G = q'} :=
        (measureReal_mono hcover (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ _q' ∈ Finset.Icc q n, E := Finset.sum_le_sum hterm
    _ = ((Finset.Icc q n).card : ℝ) * E := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (Real.log n + 1) * E := mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le
    _ ≤ Real.exp (triangleMainLog n q lam +
          (C_eq + 2) * ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1)) := by
        dsimp only [E]; rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
        have hpow_nn : 0 ≤ (n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n := by positivity
        nlinarith

end UniformBounds

/-! ### 3. Theorem `thm:ldp_vertices_in_triangle` -/

section SecondOrderLDP

private lemma tendsto_err_div_rpow_zero :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1) /
      (n : ℝ) ^ ((19 : ℝ) / 20)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 20)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ ((19 : ℝ) / 20)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 19 / 20)).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ ((19 : ℝ) / 20)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((19 : ℝ) / 20)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 19 / 20)).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp ht
  have hsum : Tendsto (fun n : ℕ ↦
      Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 20) +
      Real.log (n : ℝ) / (n : ℝ) ^ ((19 : ℝ) / 20) +
      (1 : ℝ) / (n : ℝ) ^ ((19 : ℝ) / 20)) atTop (𝓝 0) := by
    simpa using (h1.add h2).add h3
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hrpow : (n : ℝ) ^ ((19 : ℝ) / 20) =
      (n : ℝ) ^ ((9 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 20) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hp1_ne : (n : ℝ) ^ ((9 : ℝ) / 10) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hp2_ne : (n : ℝ) ^ ((1 : ℝ) / 20) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  rw [add_div, add_div, hrpow,
    show (n : ℝ) ^ ((9 : ℝ) / 10) * Real.log (n : ℝ) /
      ((n : ℝ) ^ ((9 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 20)) =
      Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 20) by field_simp [hp1_ne, hp2_ne]]

private lemma tendsto_div_rpow_of_abs_le_err {f : ℕ → ℝ} {C : ℝ}
    (h : ∀ᶠ n : ℕ in atTop,
      |f n| ≤ C * ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1)) :
    Tendsto (fun n : ℕ ↦ f n / (n : ℝ) ^ ((19 : ℝ) / 20)) atTop (𝓝 0) := by
  have hbound : ∀ᶠ n : ℕ in atTop,
      |f n / (n : ℝ) ^ ((19 : ℝ) / 20)| ≤
        C * (((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1) /
          (n : ℝ) ^ ((19 : ℝ) / 20)) := by
    filter_upwards [h, Filter.eventually_ge_atTop (1 : ℕ)] with n hn h1
    have hden_pos : 0 < (n : ℝ) ^ ((19 : ℝ) / 20) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
    rw [abs_div, abs_of_pos hden_pos, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hn hden_pos.le
  exact squeeze_zero_norm' hbound (by simpa using tendsto_err_div_rpow_zero.const_mul C)

private lemma tendsto_div_rpow_of_abs_le_log {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ n : ℕ in atTop, |f n| ≤ C * (Real.log n + 1)) :
    Tendsto (fun n : ℕ ↦ f n / (n : ℝ) ^ ((19 : ℝ) / 20)) atTop (𝓝 0) := by
  refine tendsto_div_rpow_of_abs_le_err (C := C) ?_
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℕ)] with n hn h1
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast h1)
  have hpow_nn : 0 ≤ (n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n := by positivity
  nlinarith

private lemma ldp_vertices_in_triangle_core {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    {q : ℕ → ℕ} (hq_lo : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ ((19 : ℝ) / 20) ≤ (q n : ℝ))
    (hq_hi : ∀ᶠ n : ℕ in atTop, q n ≤ n) :
    Tendsto (fun n : ℕ ↦
      (Real.log ((sparseERMeasure lam n).real {G | q n ≤ triangleVertexCount G}) -
        triangleMainLog n (q n) lam) / (n : ℝ) ^ ((19 : ℝ) / 20)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦
      (Real.log ((sparseERMeasure lam n).real {G | triangleVertexCount G = q n}) -
        triangleMainLog n (q n) lam) / (n : ℝ) ^ ((19 : ℝ) / 20)) atTop (𝓝 0) := by
  obtain ⟨C_up, hC_up_pos, N_up, hup⟩ :=
    erdosRenyiMeasure_triangleVertexCount_ge_le_exp_uniform hlam le_rfl hc
  obtain ⟨C_lo, hC_lo_pos, N_lo, hlo⟩ :=
    erdosRenyiMeasure_triangleVertexCount_eq_ge_exp_uniform hlam le_rfl
  let C : ℝ := max C_up C_lo
  have hq3 : ∀ᶠ n : ℕ in atTop, 3 ≤ q n := by
    have ht : Tendsto (fun n : ℕ ↦ c * (n : ℝ) ^ ((19 : ℝ) / 20)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hc
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 19 / 20)).comp tendsto_natCast_atTop_atTop)
    filter_upwards [hq_lo, ht.eventually_ge_atTop (3 : ℝ)] with n h1 h2
    exact_mod_cast (h2.trans h1)
  have hbound : ∀ᶠ n : ℕ in atTop,
      |Real.log ((sparseERMeasure lam n).real {G | q n ≤ triangleVertexCount G}) -
          triangleMainLog n (q n) lam| ≤
        C * ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1) ∧
      |Real.log ((sparseERMeasure lam n).real {G | triangleVertexCount G = q n}) -
          triangleMainLog n (q n) lam| ≤
        C * ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1) := by
    filter_upwards [hq_lo, hq_hi, hq3,
      Filter.eventually_ge_atTop (max (max N_up N_lo) (Nat.ceil lam + 2))] with n hql hqh hq3n hn
    have hn_up : N_up ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn_lo : N_lo ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn_lam : lam ≤ (n : ℝ) :=
      (Nat.le_ceil lam).trans (by
        exact_mod_cast le_trans (Nat.le_add_right _ 2) (le_trans (le_max_right _ _) hn))
    have hn2 : 2 ≤ n := le_trans (Nat.le_add_left 2 _) (le_trans (le_max_right _ _) hn)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hnp : (n : ℝ) * (sparseERProb lam n : ℝ) = lam := by
      rw [coe_sparseERProb_of_le hlam.le hn_lam]; field_simp [hn_pos.ne']
    have hprob_lo := hlo n hn_lo (sparseERProb lam n) hnp.ge hnp.le (q n) hqh (Or.inr hq3n)
    have hprob_up := hup n hn_up (sparseERProb lam n) hnp.ge hnp.le (q n) hqh hql
    rw [hnp, ← sparseERMeasure_def] at hprob_lo hprob_up
    have hmono : (sparseERMeasure lam n).real {G | triangleVertexCount G = q n} ≤
        (sparseERMeasure lam n).real {G | q n ≤ triangleVertexCount G} :=
      measureReal_mono (fun _ hG ↦ le_of_eq hG.symm) (measure_ne_top _ _)
    have hpos_eq : 0 < (sparseERMeasure lam n).real {G | triangleVertexCount G = q n} :=
      lt_of_lt_of_le (Real.exp_pos _) hprob_lo
    have hpos_ge : 0 < (sparseERMeasure lam n).real {G | q n ≤ triangleVertexCount G} :=
      lt_of_lt_of_le hpos_eq hmono
    have hlog_lo_eq : triangleMainLog n (q n) lam - C_lo * (Real.log n + 1) ≤
        Real.log ((sparseERMeasure lam n).real {G | triangleVertexCount G = q n}) :=
      (Real.le_log_iff_exp_le hpos_eq).mpr hprob_lo
    have hlog_lo_ge := hlog_lo_eq.trans (Real.log_le_log hpos_eq hmono)
    have hlog_up_ge : Real.log ((sparseERMeasure lam n).real {G | q n ≤ triangleVertexCount G}) ≤
        triangleMainLog n (q n) lam +
          C_up * ((n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n + Real.log n + 1) :=
      (Real.log_le_iff_le_exp hpos_ge).mpr hprob_up
    have hlog_up_eq := (Real.log_le_log hpos_eq hmono).trans hlog_up_ge
    have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hpow_nn : 0 ≤ (n : ℝ) ^ ((9 : ℝ) / 10) * Real.log n := by positivity
    have hC_ge_up : C_up ≤ C := le_max_left _ _
    have hC_ge_lo : C_lo ≤ C := le_max_right _ _
    exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩
  exact ⟨tendsto_div_rpow_of_abs_le_err (hbound.mono fun _ h ↦ h.1),
    tendsto_div_rpow_of_abs_le_err (hbound.mono fun _ h ↦ h.2)⟩

private lemma tendsto_log_falling_sub_triangleMainLog_div_zero {lam : ℝ} (hlam : 0 < lam)
    {q : ℕ → ℕ} (hq_hi : ∀ᶠ n : ℕ in atTop, q n ≤ n) :
    Tendsto (fun n : ℕ ↦
      (Real.log ((n.descFactorial (q n) : ℝ) /
          ((6 : ℝ) ^ ((q n : ℝ) / 3) * (((q n) / 3).factorial : ℝ)) *
          (sparseERProb lam n : ℝ) ^ (q n)) -
        triangleMainLog n (q n) lam) / (n : ℝ) ^ ((19 : ℝ) / 20)) atTop (𝓝 0) := by
  refine tendsto_div_rpow_of_abs_le_log (by norm_num : (0 : ℝ) ≤ 20) ?_
  filter_upwards [hq_hi, Filter.eventually_ge_atTop (Nat.ceil lam + 4)] with n hqh hn
  have hn4 : 4 ≤ n := le_trans (Nat.le_add_left 4 _) hn
  have hn1 : 1 ≤ n := by omega
  have hn_lam : lam ≤ (n : ℝ) :=
    (Nat.le_ceil lam).trans (by exact_mod_cast le_trans (Nat.le_add_right _ 4) hn)
  rw [coe_sparseERProb_of_le hlam.le hn_lam]
  have happrox := abs_log_falling_div_sub_triangleMainLog_le hn1 hqh hlam
  have hlog_n2 : Real.log ((n : ℝ) + 2) ≤ Real.log n + 1 := by
    simpa using log_add_le_log_add_one (k := 2) (by omega) hn1
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  linarith

/-- Theorem `thm:ldp_vertices_in_triangle`, Eq. `(2.1)`: second-order large deviations for
`{G | q n ≤ triangleVertexCount G}` whenever `c * n^(19/20) ≤ q n ≤ n`. -/
theorem theorem_ldp_vertices_in_triangle_general {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    {q : ℕ → ℕ} (hq_lo : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ ((19 : ℝ) / 20) ≤ (q n : ℝ))
    (hq_hi : ∀ᶠ n : ℕ in atTop, q n ≤ n) :
    Tendsto (fun n : ℕ ↦
      (Real.log ((sparseERMeasure lam n).real {G | q n ≤ triangleVertexCount G}) -
        Real.log ((n.descFactorial (q n) : ℝ) /
          ((6 : ℝ) ^ ((q n : ℝ) / 3) * (((q n) / 3).factorial : ℝ)) *
          (sparseERProb lam n : ℝ) ^ (q n))) / (n : ℝ) ^ ((19 : ℝ) / 20)) atTop (𝓝 0) := by
  have hsub := (ldp_vertices_in_triangle_core hlam hc hq_lo hq_hi).1.sub
    (tendsto_log_falling_sub_triangleMainLog_div_zero hlam hq_hi)
  rw [sub_self] at hsub
  exact hsub.congr fun n ↦ by ring

/-- Remark after Theorem `thm:ldp_vertices_in_triangle`: the exact-equality version of Eq. `(2.1)`
for `{G | triangleVertexCount G = q n}`. -/
theorem theorem_ldp_vertices_in_triangle_general_eq {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    {q : ℕ → ℕ} (hq_lo : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ ((19 : ℝ) / 20) ≤ (q n : ℝ))
    (hq_hi : ∀ᶠ n : ℕ in atTop, q n ≤ n) :
    Tendsto (fun n : ℕ ↦
      (Real.log ((sparseERMeasure lam n).real {G | triangleVertexCount G = q n}) -
        Real.log ((n.descFactorial (q n) : ℝ) /
          ((6 : ℝ) ^ ((q n : ℝ) / 3) * (((q n) / 3).factorial : ℝ)) *
          (sparseERProb lam n : ℝ) ^ (q n))) / (n : ℝ) ^ ((19 : ℝ) / 20)) atTop (𝓝 0) := by
  have hsub := (ldp_vertices_in_triangle_core hlam hc hq_lo hq_hi).2.sub
    (tendsto_log_falling_sub_triangleMainLog_div_zero hlam hq_hi)
  rw [sub_self] at hsub
  exact hsub.congr fun n ↦ by ring

private lemma abs_sub_le_of_hasDerivAt_bound {f f' : ℝ → ℝ} {x y M : ℝ}
    (hcont : ContinuousOn f (Set.Icc (min x y) (max x y)))
    (hderiv : ∀ t ∈ Set.Ioo (min x y) (max x y), HasDerivAt f (f' t) t ∧ |f' t| ≤ M) :
    |f x - f y| ≤ M * |x - y| := by
  rcases eq_or_ne x y with rfl | hne
  · simp
  · have hlt : min x y < max x y := by
      rcases lt_or_gt_of_ne hne with h | h <;> simp [le_of_lt h, h]
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont
      (fun t ht ↦ (hderiv t ht).1)
    have hmul : f (max x y) - f (min x y) = f' c * (max x y - min x y) := by
      have h := congrArg (· * (max x y - min x y)) hslope
      rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at h
      exact h.symm
    have hmax_min : |f x - f y| = |f (max x y) - f (min x y)| := by
      rcases lt_or_gt_of_ne hne with h | h
      · rw [max_eq_right h.le, min_eq_left h.le, abs_sub_comm]
      · rw [max_eq_left h.le, min_eq_right h.le]
    have hdist : max x y - min x y = |x - y| := by
      rcases lt_or_gt_of_ne hne with h | h
      · rw [max_eq_right h.le, min_eq_left h.le, abs_sub_comm, abs_of_pos (sub_pos.mpr h)]
      · rw [max_eq_left h.le, min_eq_right h.le, abs_of_pos (sub_pos.mpr h)]
    rw [hmax_min, hmul, abs_mul, abs_of_pos (sub_pos.mpr hlt), hdist]
    exact mul_le_mul_of_nonneg_right (hderiv c hc).2 (abs_nonneg _)

private lemma abs_triangleMainLog_sub_linear_le {lam a : ℝ} (_hlam : 0 < lam)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ q : ℕ, |(q : ℝ) - a * n| ≤ 1 →
      |triangleMainLog n q lam -
        (-(n : ℝ) * (1 - a) * Real.log (1 - a) -
          ((1 / 3 : ℝ) * a * n) * Real.log ((1 / 3 : ℝ) * a * n) -
          a * n * ((2 / 3 : ℝ) + (1 / 3 : ℝ) * Real.log 6) + a * n * Real.log lam)| ≤
        C * (Real.log n + 1) := by
  have ha0 : 0 < a := ha.1
  have ha1 : 0 < 1 - a := sub_pos.mpr ha.2
  let C : ℝ := |Real.log ((1 - a) / 2)| + (1 / 3 : ℝ) * |Real.log (a / 6)| +
    (1 / 3 : ℝ) * Real.log 6 + |Real.log lam| + 1
  have hlog6_nn : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, max (Nat.ceil (2 / a) + 2) (Nat.ceil (2 / (1 - a)) + 2), ?_⟩
  intro n hn q hqa
  have hn1 : 1 ≤ n := by
    have := le_trans (Nat.le_add_left 2 _) (le_trans (le_max_left _ _) hn); omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hna : 2 / a ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast le_trans (Nat.le_add_right _ 2) (le_trans (le_max_left _ _) hn))
  have hn1a : 2 / (1 - a) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast le_trans (Nat.le_add_right _ 2) (le_trans (le_max_right _ _) hn))
  have han2 : 2 ≤ a * (n : ℝ) := (div_le_iff₀ ha0).mp hna |>.trans_eq (mul_comm _ _)
  have h1an2 : 2 ≤ (1 - a) * (n : ℝ) := (div_le_iff₀ ha1).mp hn1a |>.trans_eq (mul_comm _ _)
  have htarget :
      triangleMainLogCont n lam (a * (n : ℝ)) =
        -(n : ℝ) * (1 - a) * Real.log (1 - a) -
          ((1 / 3 : ℝ) * a * n) * Real.log ((1 / 3 : ℝ) * a * n) -
          a * n * ((2 / 3 : ℝ) + (1 / 3 : ℝ) * Real.log 6) + a * n * Real.log lam := by
    dsimp only [triangleMainLogCont]
    rw [mul_div_cancel_right₀ a hn_pos.ne', ← mul_assoc (1 / 3 : ℝ) a (n : ℝ)]
    ring
  rw [← triangleMainLogCont_nat, ← htarget]
  have hstep := abs_sub_le_of_hasDerivAt_bound
    (f := triangleMainLogCont n lam)
    (f' := fun x ↦ Real.log (1 - x / n) - (1 / 3 : ℝ) * Real.log ((1 / 3 : ℝ) * x) -
      (1 / 3 : ℝ) * Real.log 6 + Real.log lam)
    (x := (q : ℝ)) (y := a * (n : ℝ)) (M := C * (Real.log n + 1))
    (continuous_triangleMainLogCont n lam hn1).continuousOn
    (fun x hx ↦ by
      have hxa : |x - a * n| ≤ 1 := by
        rw [abs_le]
        constructor
        · rcases min_le_iff.mp hx.1.le with h | h <;> linarith [(abs_le.mp hqa).1]
        · rcases le_max_iff.mp hx.2.le with h | h <;> linarith [(abs_le.mp hqa).2]
      have hx_lo : (a / 2) * (n : ℝ) ≤ x := by linarith [(abs_le.mp hxa).1]
      have hx_hi : x ≤ (1 - (1 - a) / 2) * (n : ℝ) := by linarith [(abs_le.mp hxa).2]
      have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx_lo
      have hxn : x < (n : ℝ) := lt_of_le_of_lt hx_hi (by nlinarith)
      refine ⟨hasDerivAt_triangleMainLogCont hn1 hx0 hxn, ?_⟩
      have h1x_lo : (1 - a) / 2 ≤ 1 - x / n := by
        have : x / (n : ℝ) ≤ 1 - (1 - a) / 2 := (div_le_iff₀ hn_pos).mpr hx_hi
        linarith
      have hlog1 : |Real.log (1 - x / n)| ≤ |Real.log ((1 - a) / 2)| := by
        rw [abs_of_nonpos (Real.log_nonpos (by linarith) (by linarith [div_pos hx0 hn_pos])),
          abs_of_nonpos (Real.log_nonpos (by positivity) (by linarith))]
        linarith [Real.log_le_log (by positivity) h1x_lo]
      have hlog2 : |Real.log ((1 / 3 : ℝ) * x)| ≤ Real.log n + |Real.log (a / 6)| := by
        have hlo : Real.log (a / 6) + Real.log n ≤ Real.log ((1 / 3 : ℝ) * x) := by
          rw [← Real.log_mul (by positivity) hn_pos.ne']
          exact Real.log_le_log (by positivity) (by linarith)
        have hhi : Real.log ((1 / 3 : ℝ) * x) ≤ Real.log n :=
          Real.log_le_log (by positivity) (by linarith)
        exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log (a / 6))],
          by linarith [abs_nonneg (Real.log (a / 6))]⟩
      have htri1 := abs_add_le
        (Real.log (1 - x / n) - (1 / 3 : ℝ) * Real.log ((1 / 3 : ℝ) * x) -
          (1 / 3 : ℝ) * Real.log 6) (Real.log lam)
      have htri2 := abs_sub
        (Real.log (1 - x / n) - (1 / 3 : ℝ) * Real.log ((1 / 3 : ℝ) * x))
        ((1 / 3 : ℝ) * Real.log 6)
      have htri3 := abs_sub (Real.log (1 - x / n)) ((1 / 3 : ℝ) * Real.log ((1 / 3 : ℝ) * x))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at htri3
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 3 : ℝ) * Real.log 6)] at htri2
      dsimp only [C]
      nlinarith [abs_nonneg (Real.log ((1 - a) / 2)), abs_nonneg (Real.log (a / 6)),
        abs_nonneg (Real.log lam)])
  calc
    _ ≤ C * (Real.log n + 1) * |(q : ℝ) - a * n| := hstep
    _ ≤ C * (Real.log n + 1) * 1 := mul_le_mul_of_nonneg_left hqa (by positivity)
    _ = C * (Real.log n + 1) := mul_one _

/-- Theorem `thm:ldp_vertices_in_triangle`, Eq. `(2.2)`: second-order large deviations for the
linear tail `{G | a * n ≤ triangleVertexCount G}` for `a ∈ (0, 1)`. -/
theorem theorem_ldp_vertices_in_triangle_linear {lam a : ℝ} (hlam : 0 < lam)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦
      (Real.log ((sparseERMeasure lam n).real
          {G : SimpleGraph (Fin n) | a * (n : ℝ) ≤ (triangleVertexCount G : ℝ)}) -
        (-(n : ℝ) * (1 - a) * Real.log (1 - a) -
          ((1 / 3 : ℝ) * a * n) * Real.log ((1 / 3 : ℝ) * a * n) -
          a * n * ((2 / 3 : ℝ) + (1 / 3 : ℝ) * Real.log 6) + a * n * Real.log lam)) /
        (n : ℝ) ^ ((19 : ℝ) / 20)) atTop (𝓝 0) := by
  let q : ℕ → ℕ := fun n ↦ Nat.ceil (a * (n : ℝ))
  have ha0 : 0 < a := ha.1
  have ha1 : 0 < 1 - a := sub_pos.mpr ha.2
  have hq_lo : ∀ᶠ n : ℕ in atTop, a * (n : ℝ) ^ ((19 : ℝ) / 20) ≤ (q n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have h1 : (n : ℝ) ^ ((19 : ℝ) / 20) ≤ (n : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)).trans_eq
        (Real.rpow_one _)
    exact (mul_le_mul_of_nonneg_left h1 ha0.le).trans (Nat.le_ceil _)
  have hq_hi : ∀ᶠ n : ℕ in atTop, q n ≤ n := by
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (1 / (1 - a)) + 1)] with n hn
    have h1 : 1 / (1 - a) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_add_right _ 1) hn)
    have : 1 ≤ (1 - a) * (n : ℝ) := (div_le_iff₀ ha1).mp h1 |>.trans_eq (mul_comm _ _)
    exact Nat.ceil_le.mpr (by linarith)
  have hmain := (ldp_vertices_in_triangle_core hlam ha0 hq_lo hq_hi).1
  obtain ⟨C, hC_pos, N₀, hdiff⟩ := abs_triangleMainLog_sub_linear_le hlam ha
  have hshift := tendsto_div_rpow_of_abs_le_log hC_pos.le (by
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    have hqa : |(q n : ℝ) - a * n| ≤ 1 := abs_le.mpr
      ⟨by linarith [Nat.le_ceil (a * (n : ℝ))],
        by linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ a * (n : ℝ))]⟩
    exact hdiff n hn (q n) hqa)
  have hadd := hmain.add hshift
  rw [add_zero] at hadd
  refine hadd.congr fun n ↦ ?_
  have hset : {G : SimpleGraph (Fin n) | q n ≤ triangleVertexCount G} =
      {G : SimpleGraph (Fin n) | a * (n : ℝ) ≤ (triangleVertexCount G : ℝ)} := by
    ext G; simp only [Set.mem_ofPred_eq, q, Nat.ceil_le]
  rw [hset]; ring

/-- Exact-equality linear second-order LDP for any sequence `q n` within distance `1` of `a * n`. -/
theorem theorem_ldp_vertices_in_triangle_eq_of_abs_sub_le {lam a : ℝ} (hlam : 0 < lam)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) {q : ℕ → ℕ}
    (hqa : ∀ᶠ n : ℕ in atTop, |(q n : ℝ) - a * (n : ℝ)| ≤ 1)
    (hq_hi : ∀ᶠ n : ℕ in atTop, q n ≤ n) :
    Tendsto (fun n : ℕ ↦
      (Real.log ((sparseERMeasure lam n).real
          {G : SimpleGraph (Fin n) | triangleVertexCount G = q n}) -
        (-(n : ℝ) * (1 - a) * Real.log (1 - a) -
          ((1 / 3 : ℝ) * a * n) * Real.log ((1 / 3 : ℝ) * a * n) -
          a * n * ((2 / 3 : ℝ) + (1 / 3 : ℝ) * Real.log 6) + a * n * Real.log lam)) /
        (n : ℝ) ^ ((19 : ℝ) / 20)) atTop (𝓝 0) := by
  have ha0 : 0 < a := ha.1
  have hq_lo : ∀ᶠ n : ℕ in atTop, (a / 2) * (n : ℝ) ^ ((19 : ℝ) / 20) ≤ (q n : ℝ) := by
    filter_upwards [hqa, Filter.eventually_ge_atTop (Nat.ceil (2 / a) + 1)] with n h1 hn
    have hna : 2 / a ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_add_right _ 1) hn)
    have h2 : 2 ≤ a * (n : ℝ) := (div_le_iff₀ ha0).mp hna |>.trans_eq (mul_comm _ _)
    have hrpow : (n : ℝ) ^ ((19 : ℝ) / 20) ≤ (n : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast le_trans (Nat.le_add_left 1 _) hn) (by norm_num)).trans_eq
        (Real.rpow_one _)
    exact (mul_le_mul_of_nonneg_left hrpow (by positivity)).trans (by linarith [(abs_le.mp h1).1])
  have hmain := (ldp_vertices_in_triangle_core hlam (half_pos ha0) hq_lo hq_hi).2
  obtain ⟨C, hC_pos, N₀, hdiff⟩ := abs_triangleMainLog_sub_linear_le hlam ha
  have hshift := tendsto_div_rpow_of_abs_le_log hC_pos.le (by
    filter_upwards [hqa, Filter.eventually_ge_atTop N₀] with n hqa_n hn
    exact hdiff n hn (q n) hqa_n)
  have hadd := hmain.add hshift
  rw [add_zero] at hadd
  exact hadd.congr fun n ↦ by ring

/-- Exact-equality linear second-order LDP at `q n = Nat.floor (a * n)`. -/
theorem theorem_ldp_vertices_in_triangle_eq_floor {lam a : ℝ} (hlam : 0 < lam)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦
      (Real.log ((sparseERMeasure lam n).real
          {G : SimpleGraph (Fin n) | triangleVertexCount G = Nat.floor (a * (n : ℝ))}) -
        (-(n : ℝ) * (1 - a) * Real.log (1 - a) -
          ((1 / 3 : ℝ) * a * n) * Real.log ((1 / 3 : ℝ) * a * n) -
          a * n * ((2 / 3 : ℝ) + (1 / 3 : ℝ) * Real.log 6) + a * n * Real.log lam)) /
        (n : ℝ) ^ ((19 : ℝ) / 20)) atTop (𝓝 0) := by
  have ha0 : 0 < a := ha.1
  have hqa : ∀ᶠ n : ℕ in atTop, |(Nat.floor (a * (n : ℝ)) : ℝ) - a * (n : ℝ)| ≤ 1 := by
    filter_upwards with n
    have hnn : 0 ≤ a * (n : ℝ) := by positivity
    exact abs_le.mpr
      ⟨by linarith [Nat.lt_floor_add_one (a * (n : ℝ))], by linarith [Nat.floor_le hnn]⟩
  have hq_hi : ∀ᶠ n : ℕ in atTop, Nat.floor (a * (n : ℝ)) ≤ n := by
    filter_upwards with n
    exact Nat.floor_le_of_le (by nlinarith [ha.2, Nat.cast_nonneg (α := ℝ) n])
  exact theorem_ldp_vertices_in_triangle_eq_of_abs_sub_le hlam ha hqa hq_hi

end SecondOrderLDP

/-! ### 4. Theorem `structure:disjoint triangles`: Almost All Triangles Are Disjoint -/

section DisjointTriangles

private lemma triangleVertexCount_eq_zero_of_disjointTriangleCount_eq_zero {V : Type*} [Fintype V]
    {G : SimpleGraph V} (h : disjointTriangleCount G = 0) :
    triangleVertexCount G = 0 := by
  classical
  by_contra hne
  rw [triangleVertexCount_def] at hne
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  rcases (inTriangle_iff_exists_isNClique G v).mp ((mem_triangleVertices_iff G v).mp hv) with
    ⟨t, ht, _⟩
  have hfam : IsVertexDisjointTriangleFamily G {t} :=
    (isVertexDisjointTriangleFamily_iff G {t}).mpr
      ⟨fun s hs ↦ (Finset.mem_singleton.mp hs) ▸ ht, by simp⟩
  have hle : 1 ≤ disjointTriangleCount G := by simpa using hfam.card_le_disjointTriangleCount
  omega

/-- Theorem `structure:disjoint triangles` (Eq. `(2.3)`): conditionally on `V_T(G_n) ≥ a n`,
almost all triangles are vertex-disjoint, with a constant `C` independent of `ε`. -/
theorem theorem_most_triangles_disjoint {lam a : ℝ} (hlam : 0 < lam)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      ((sparseERMeasure lam n)[
        {G : SimpleGraph (Fin n) | (disjointTriangleCount G : ℝ) ≤ (1 / 3 : ℝ) * (a - ε) * n} |
        {G : SimpleGraph (Fin n) | a * (n : ℝ) ≤ (triangleVertexCount G : ℝ)}]).toReal ≤
        Real.exp (-(1 / 6 : ℝ) * ε * (n : ℝ) * Real.log n + C * (n : ℝ)) := by
  have ha0 : 0 < a := ha.1
  have ha1 : 0 < 1 - a := sub_pos.mpr ha.2
  obtain ⟨C_con, hC_con_pos, hcon⟩ :=
    qBasicVarObj_constrained_lower_bound qBasicC₁ (qBasicC₂ lam) (qBasicC₃ lam)
  obtain ⟨C_lo, hC_lo_pos, N_lo, hlo⟩ :=
    erdosRenyiMeasure_triangleVertexCount_eq_ge_exp_uniform hlam le_rfl
  let C₁ : ℝ := C_con + max 0 (Real.log lam) + 5
  let C₂ : ℝ := (2 / 3 : ℝ) + (1 / 3 : ℝ) * Real.log 6 + |Real.log lam| + 1 / 3 + 2 * C_lo
  refine ⟨C₁ + C₂, ?_⟩
  intro ε hε
  filter_upwards [Filter.eventually_ge_atTop
      (max (max N_lo (Nat.ceil lam + 2))
        (max (Nat.ceil (3 / a) + 2) (Nat.ceil (1 / (1 - a)) + 2)))] with n hn
  have hn_lo : N_lo ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_lam : lam ≤ (n : ℝ) :=
    (Nat.le_ceil lam).trans (by
      exact_mod_cast le_trans (Nat.le_add_right _ 2)
        (le_trans (le_max_right _ _) (le_max_left _ _)) |>.trans hn)
  have hn2 : 2 ≤ n := le_trans (Nat.le_add_left 2 _)
    (le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hn)
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hlogn_le_n : Real.log n ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn_pos]
  let A : Set (SimpleGraph (Fin n)) :=
    {G | (disjointTriangleCount G : ℝ) ≤ (1 / 3 : ℝ) * (a - ε) * n}
  let B : Set (SimpleGraph (Fin n)) :=
    {G | a * (n : ℝ) ≤ (triangleVertexCount G : ℝ)}
  rw [cond_toReal_eq_div]
  by_cases hεa : a ≤ ε
  · have hempty : B ∩ A = ∅ := by
      ext G
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
        A, B]
      intro hB hA
      rcases eq_or_lt_of_le hεa with rfl | hlt
      · have hdt0 : disjointTriangleCount G = 0 :=
          Nat.eq_zero_of_le_zero
            (by exact_mod_cast (show (disjointTriangleCount G : ℝ) ≤ 0 by linarith))
        have hvt0 := triangleVertexCount_eq_zero_of_disjointTriangleCount_eq_zero hdt0
        rw [hvt0, Nat.cast_zero] at hB
        linarith [mul_pos ha0 hn_pos]
      · nlinarith [Nat.cast_nonneg (α := ℝ) (disjointTriangleCount G)]
    rw [hempty, measureReal_empty, zero_div]
    exact (Real.exp_pos _).le
  push Not at hεa
  let q₀ : ℕ := Nat.ceil (a * (n : ℝ))
  have hq₀_ge3 : 3 ≤ q₀ := by
    have h3a : 3 / a ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by
        exact_mod_cast le_trans (Nat.le_add_right _ 2)
          (le_trans (le_max_left _ _) (le_max_right _ _)) |>.trans hn)
    have h3 : (3 : ℝ) ≤ a * (n : ℝ) := (div_le_iff₀ ha0).mp h3a |>.trans_eq (mul_comm _ _)
    exact_mod_cast h3.trans (Nat.le_ceil _)
  have hq₀_le_n : q₀ ≤ n := by
    have h1a : 1 / (1 - a) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by
        exact_mod_cast le_trans (Nat.le_add_right _ 2)
          (le_trans (le_max_right _ _) (le_max_right _ _)) |>.trans hn)
    have : 1 ≤ (1 - a) * (n : ℝ) := (div_le_iff₀ ha1).mp h1a |>.trans_eq (mul_comm _ _)
    exact Nat.ceil_le.mpr (by linarith)
  have hnp : (n : ℝ) * (sparseERProb lam n : ℝ) = lam := by
    rw [coe_sparseERProb_of_le hlam.le hn_lam]; field_simp [hn_pos.ne']
  have hden_ge : Real.exp (-(1 / 3 : ℝ) * a * (n : ℝ) * Real.log n - C₂ * (n : ℝ)) ≤
      (sparseERMeasure lam n).real B := by
    have hsub : {G : SimpleGraph (Fin n) | triangleVertexCount G = q₀} ⊆ B := fun G hG ↦ by
      change a * (n : ℝ) ≤ (triangleVertexCount G : ℝ)
      rw [hG]; exact Nat.le_ceil _
    have hlow := hlo n hn_lo (sparseERProb lam n) hnp.ge hnp.le q₀ hq₀_le_n (Or.inr hq₀_ge3)
    rw [hnp, ← sparseERMeasure_def] at hlow
    refine (Real.exp_le_exp.mpr ?_).trans
      (hlow.trans (measureReal_mono hsub (measure_ne_top _ _)))
    rw [triangleMainLog_eq_linearLambda hn1, linearLambda_def]
    set x : ℝ := (q₀ : ℝ) / n
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hq₀_le_n)
    have hlog_1x : 0 ≤ -(1 - x) * Real.log (1 - x) := by
      have : Real.log (1 - x) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      nlinarith
    have hlog_x3 : 0 ≤ -(1 / 3 : ℝ) * x * Real.log ((1 / 3 : ℝ) * x) := by
      have : Real.log ((1 / 3 : ℝ) * x) ≤ 0 := Real.log_nonpos (by positivity) (by linarith)
      nlinarith
    have hlin_lo :
        -((2 / 3 : ℝ) + (1 / 3 : ℝ) * Real.log 6 + |Real.log lam|) ≤
          0 * x - (1 - x) * Real.log (1 - x) - (1 / 3 : ℝ) * x * Real.log ((1 / 3 : ℝ) * x) -
            (2 / 3 : ℝ) * x - (1 / 3 : ℝ) * x * Real.log 6 + x * Real.log lam := by
      have hlog6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
      have hneg_abs : -|Real.log lam| ≤ Real.log lam := neg_abs_le _
      have habs_nn : 0 ≤ |Real.log lam| := abs_nonneg _
      nlinarith
    have hq₀_hi : (q₀ : ℝ) ≤ a * (n : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    dsimp only [C₂]
    nlinarith
  set m : ℝ := (a - ε) * (n : ℝ)
  have hm0 : 0 ≤ m := by nlinarith
  let constrainedConfigs (q : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    (validConfigs q).filter fun c ↦ (c.1.1 : ℝ) ≤ m
  have hcover_num : B ∩ A ⊆
      ⋃ q ∈ Finset.Icc q₀ n,
        ⋃ c ∈ constrainedConfigs q,
          ⋃ H ∈ qBasicConfigGraphs n q c.1.1 c.1.2 c.2.1 c.2.2,
            {G : SimpleGraph (Fin n) | H ≤ G} := by
    intro G ⟨hGB, hGA⟩
    set q : ℕ := triangleVertexCount G
    have hq_lo : q₀ ≤ q := Nat.ceil_le.mpr hGB
    have hq_hi : q ≤ n := by simpa using triangleVertexCount_le_card G
    obtain ⟨H, hHG, hHbas⟩ := exists_isQBasic_le (q := q) rfl
    obtain ⟨ℓ₁, ℓ₂, ℓ₃₁, ℓ₃₂, hcfg⟩ := exists_hasQBasicConfig_of_isQBasic hHbas
    have hsum := hcfg.sum_eq
    have hℓ₁_le : (ℓ₁ : ℝ) ≤ m := by
      have h3 : (ℓ₁ : ℝ) ≤ 3 * (disjointTriangleCount G : ℝ) := by
        exact_mod_cast hcfg.le_three_mul_disjointTriangleCount.trans
          (Nat.mul_le_mul_left 3 (disjointTriangleCount_mono hHG))
      have h4 : (disjointTriangleCount G : ℝ) ≤ (1 / 3 : ℝ) * (a - ε) * n := hGA
      dsimp only [m]; linarith
    have hc_mem : ((ℓ₁, ℓ₂), (ℓ₃₁, ℓ₃₂)) ∈ constrainedConfigs q := by
      simp only [constrainedConfigs, validConfigs, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range]
      exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hsum, hcfg.three_dvd, hcfg.two_dvd⟩,
        hℓ₁_le⟩
    exact Set.mem_iUnion₂.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq_lo, hq_hi⟩,
      Set.mem_iUnion₂.mpr ⟨((ℓ₁, ℓ₂), (ℓ₃₁, ℓ₃₂)), hc_mem,
        Set.mem_iUnion₂.mpr ⟨H, mem_qBasicConfigGraphs_iff.mpr hcfg, hHG⟩⟩⟩
  have hp0 : 0 < (sparseERProb lam n : ℝ) := by
    rw [coe_sparseERProb_of_le hlam.le hn_lam]; exact div_pos hlam hn_pos
  have hterm_num : ∀ q ∈ Finset.Icc q₀ n, ∀ c ∈ constrainedConfigs q,
      (sparseERMeasure lam n).real
          (⋃ H ∈ qBasicConfigGraphs n q c.1.1 c.1.2 c.2.1 c.2.2,
            {G : SimpleGraph (Fin n) | H ≤ G}) ≤
        Real.exp (-((1 / 3 : ℝ) * a + (1 / 6 : ℝ) * ε) * (n : ℝ) * Real.log n +
          (C_con + max 0 (Real.log lam)) * (n : ℝ)) := by
    intro q hq c hc
    rcases Finset.mem_Icc.mp hq with ⟨hq_lo, hq_hi⟩
    rcases Finset.mem_filter.mp hc with ⟨hc_val, hℓ₁_le⟩
    have hc' := (Finset.mem_filter.mp hc_val).2
    rw [sparseERMeasure_def]
    have hprob := qBasicConfig_prob_le (lam_max := lam) hn1 hq_hi hp0 hnp.le hc'.1 hc'.2.1 hc'.2.2
    rw [hnp] at hprob
    have hdesc_div : (n.descFactorial q : ℝ) / (n : ℝ) ^ q ≤ 1 :=
      (div_le_one (pow_pos hn_pos q)).mpr (by exact_mod_cast Nat.descFactorial_le_pow n q)
    have hlam_pow : lam ^ q ≤ Real.exp (max 0 (Real.log lam) * (n : ℝ)) := by
      rw [← Real.exp_log (pow_pos hlam q), Real.log_pow]
      apply Real.exp_le_exp.mpr
      have h1 := mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (Real.log lam)) (Nat.cast_nonneg q)
      have h2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq_hi) (le_max_left 0 (Real.log lam))
      linarith
    have han_le_q : a * (n : ℝ) ≤ (q : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hq_lo)
    have hvar := hcon (n : ℝ) (q : ℝ) m (c.1.1 : ℝ) (c.1.2 : ℝ) ((c.2.1 + c.2.2 : ℕ) : ℝ)
      (by exact_mod_cast hn1) (Nat.cast_nonneg q) (Nat.cast_le.mpr hq_hi) hm0
      (by dsimp only [m]; nlinarith) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by exact_mod_cast (show c.1.1 + c.1.2 + (c.2.1 + c.2.2) = q by omega)) hℓ₁_le
    have hexp_var :
        Real.exp (-qBasicVarObj qBasicC₁ (qBasicC₂ lam) (qBasicC₃ lam)
          (c.1.1 : ℝ) (c.1.2 : ℝ) ((c.2.1 + c.2.2 : ℕ) : ℝ)) ≤
        Real.exp (-((1 / 3 : ℝ) * a + (1 / 6 : ℝ) * ε) * (n : ℝ) * Real.log n + C_con * n) := by
      apply Real.exp_le_exp.mpr
      have hcoeff : ((1 / 3 : ℝ) * a + (1 / 6 : ℝ) * ε) * (n : ℝ) ≤
          (1 / 3 : ℝ) * (q : ℝ) + (1 / 6 : ℝ) * ((q : ℝ) - m) := by dsimp only [m]; linarith
      have := mul_le_mul_of_nonneg_right hcoeff hlogn_nn
      linarith
    calc
      _ ≤ (n.descFactorial q : ℝ) / (n : ℝ) ^ q * lam ^ q *
            Real.exp (-qBasicVarObj qBasicC₁ (qBasicC₂ lam) (qBasicC₃ lam)
              (c.1.1 : ℝ) (c.1.2 : ℝ) ((c.2.1 + c.2.2 : ℕ) : ℝ)) := hprob
      _ ≤ 1 * Real.exp (max 0 (Real.log lam) * (n : ℝ)) *
            Real.exp (-((1 / 3 : ℝ) * a + (1 / 6 : ℝ) * ε) * (n : ℝ) * Real.log n +
              C_con * n) := by gcongr
      _ = Real.exp (-((1 / 3 : ℝ) * a + (1 / 6 : ℝ) * ε) * (n : ℝ) * Real.log n +
            (C_con + max 0 (Real.log lam)) * (n : ℝ)) := by
          rw [one_mul, ← Real.exp_add]; congr 1; ring
  have hnum_le : (sparseERMeasure lam n).real (B ∩ A) ≤
      Real.exp (-((1 / 3 : ℝ) * a + (1 / 6 : ℝ) * ε) * (n : ℝ) * Real.log n + C₁ * (n : ℝ)) := by
    have hcard_c : ∀ q ∈ Finset.Icc q₀ n,
        ((constrainedConfigs q).card : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := by
      intro q hq
      have hqn : q ≤ n := (Finset.mem_Icc.mp hq).2
      have h1 : (constrainedConfigs q).card ≤ (q + 1) ^ 4 :=
        (Finset.card_filter_le _ _).trans (card_validConfigs_le q)
      calc
        ((constrainedConfigs q).card : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ 4 := by exact_mod_cast h1
        _ ≤ ((n : ℝ) + 1) ^ 4 := by push_cast; exact pow_le_pow_left₀ (by positivity) (by gcongr) 4
    have hcard_q : ((Finset.Icc q₀ n).card : ℝ) ≤ (n : ℝ) + 1 := by
      exact_mod_cast (show (Finset.Icc q₀ n).card ≤ n + 1 by rw [Nat.card_Icc]; omega)
    have hn1_exp : ((n : ℝ) + 1) ^ 5 ≤ Real.exp (5 * (n : ℝ)) :=
      (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (n : ℝ)) 5).trans_eq
        (by rw [← Real.exp_nat_mul]; push_cast; rfl)
    set E : ℝ := Real.exp (-((1 / 3 : ℝ) * a + (1 / 6 : ℝ) * ε) * (n : ℝ) * Real.log n +
      (C_con + max 0 (Real.log lam)) * (n : ℝ))
    calc
      (sparseERMeasure lam n).real (B ∩ A)
        ≤ (sparseERMeasure lam n).real
            (⋃ q ∈ Finset.Icc q₀ n,
              ⋃ c ∈ constrainedConfigs q,
                ⋃ H ∈ qBasicConfigGraphs n q c.1.1 c.1.2 c.2.1 c.2.2,
                  {G : SimpleGraph (Fin n) | H ≤ G}) :=
          measureReal_mono hcover_num (measure_ne_top _ _)
      _ ≤ ∑ q ∈ Finset.Icc q₀ n, ∑ c ∈ constrainedConfigs q,
            (sparseERMeasure lam n).real
              (⋃ H ∈ qBasicConfigGraphs n q c.1.1 c.1.2 c.2.1 c.2.2,
                {G : SimpleGraph (Fin n) | H ≤ G}) :=
          (measureReal_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _)
      _ ≤ ∑ q ∈ Finset.Icc q₀ n, ∑ _c ∈ constrainedConfigs q, E :=
          Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun c hc ↦ hterm_num q hq c hc
      _ = ∑ q ∈ Finset.Icc q₀ n, ((constrainedConfigs q).card : ℝ) * E :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ _q ∈ Finset.Icc q₀ n, ((n : ℝ) + 1) ^ 4 * E :=
          Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_right (hcard_c q hq) (Real.exp_pos _).le
      _ = ((Finset.Icc q₀ n).card : ℝ) * (((n : ℝ) + 1) ^ 4 * E) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) + 1) ^ 5 * E := by
          have := mul_le_mul_of_nonneg_right hcard_q (by positivity : 0 ≤ ((n : ℝ) + 1) ^ 4 * E)
          linarith [show ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ 4 * E) = ((n : ℝ) + 1) ^ 5 * E by ring]
      _ ≤ Real.exp (5 * (n : ℝ)) * E := mul_le_mul_of_nonneg_right hn1_exp (Real.exp_pos _).le
      _ = Real.exp (-((1 / 3 : ℝ) * a + (1 / 6 : ℝ) * ε) * (n : ℝ) * Real.log n +
            C₁ * (n : ℝ)) := by
          dsimp only [E, C₁]; rw [← Real.exp_add]; congr 1; ring
  calc
    (sparseERMeasure lam n).real (B ∩ A) / (sparseERMeasure lam n).real B
      ≤ Real.exp (-((1 / 3 : ℝ) * a + (1 / 6 : ℝ) * ε) * (n : ℝ) * Real.log n + C₁ * (n : ℝ)) /
          Real.exp (-(1 / 3 : ℝ) * a * (n : ℝ) * Real.log n - C₂ * (n : ℝ)) :=
        div_le_div₀ (Real.exp_pos _).le hnum_le (Real.exp_pos _) hden_ge
    _ = Real.exp (-(1 / 6 : ℝ) * ε * (n : ℝ) * Real.log n + (C₁ + C₂) * (n : ℝ)) := by
        rw [← Real.exp_sub]; congr 1; ring

end DisjointTriangles

end Papers.arxiv_2406_17390
