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

public import PaperLib.Probability.LargeDeviations.GartnerEllis
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2406_17390.Defs
public import Papers.arxiv_2406_17390.QBasicCounting

import Mathlib.NumberTheory.Real.Irrational

/-!
# Counterexamples for Repairable Source Discrepancies

Constructs concrete, self-contained counterexamples under standard Lean axioms for four repairable
discrepancies in the source preprint:

1. **Combinatorial configuration upper bound (`counterexample_eq_2_3_qBasicConfig_bound`)**:
   an explicit $7$-vertex $7$-basic graph with configuration `(3, 0, 0, 4)` shows that the
   literal binomial upper bound `paperEq23RHS` evaluates to `0` while at least one such graph
   exists (because distinct vertices in $V_{32}$ may share the same base edge).
2. **Edge-count LDP rate function (`counterexample_cor_LDP_edges_rate_formula` and
   `counterexample_cor_LDP_edges_rate_formula_negative`)**: the literal formula
   `(x - a) * log ((x - a) / (λ / 2)) - (x - a) + 1` evaluates to `1 - λ / 2 ≠ 0` at the mean
   `x = a + λ / 2` for every `λ > 0` with `λ ≠ 2` (and is negative at `λ = 4`), whereas the true
   Gärtner–Ellis Legendre–Fenchel transform vanishes at `a + λ / 2`.
3. **Functional tilting without uniqueness or continuity
   (`counterexample_lemma_functional_nonunique_max` and
   `counterexample_lemma_functional_discontinuous`)**: a continuous twin-peak function shows that
   convergence in probability to *every* interior maximizer is impossible without uniqueness, and
   an irrational-spike function shows that the partition-function limit fails without continuity.
4. **Power-law functional tilting parameter condition and maximizer formula
   (`counterexample_remark_4_2_condition_and_formula`)**: for `g(a) = β * a ^ α` with `α = 1 / 2`,
   `3 * α * β > 1` (at `β = 1`) admits no interior maximizer, while `3 * α * β < 1` (at
   `β = 1 / 3`) has unique maximizer `(3 * α * β) ^ (1 / (1 - α)) = 1 / 4`, not its reciprocal
   `4`.
-/

public section

namespace Papers.arxiv_2406_17390

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Counterexample to the Literal Configuration Counting Upper Bound -/

section ConfigBoundCounterexample

/-- Literal combinatorial upper-bound formula written in the source for the number of $q$-basic
subgraphs of $K_n$ with configuration `(ℓ₁, ℓ₂, ℓ₃₁, ℓ₃₂)`. -/
noncomputable def paperEq23RHS (n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ) : ℝ :=
  (n.descFactorial q : ℝ) /
    ((6 : ℝ) ^ (ℓ₁ / 3) * ((ℓ₁ / 3).factorial : ℝ) *
      (2 : ℝ) ^ (ℓ₂ / 2) * ((ℓ₂ / 2).factorial : ℝ) *
      ((ℓ₃₁ + ℓ₃₂).factorial : ℝ)) *
    (ℓ₁ : ℝ) ^ (ℓ₂ / 2) *
    (((ℓ₁ ^ 2 / 2 + ℓ₁ * ℓ₂).choose ℓ₃₁ : ℕ) : ℝ) *
    (((ℓ₁ + ℓ₂ + ℓ₃₁).choose ℓ₃₂ : ℕ) : ℝ)

/-- Definitional expansion of `paperEq23RHS`. -/
theorem paperEq23RHS_def (n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ : ℕ) :
    paperEq23RHS n q ℓ₁ ℓ₂ ℓ₃₁ ℓ₃₂ =
      (n.descFactorial q : ℝ) /
        ((6 : ℝ) ^ (ℓ₁ / 3) * ((ℓ₁ / 3).factorial : ℝ) *
          (2 : ℝ) ^ (ℓ₂ / 2) * ((ℓ₂ / 2).factorial : ℝ) *
          ((ℓ₃₁ + ℓ₃₂).factorial : ℝ)) *
        (ℓ₁ : ℝ) ^ (ℓ₂ / 2) *
        (((ℓ₁ ^ 2 / 2 + ℓ₁ * ℓ₂).choose ℓ₃₁ : ℕ) : ℝ) *
        (((ℓ₁ + ℓ₂ + ℓ₃₁).choose ℓ₃₂ : ℕ) : ℝ) := by
  rw [paperEq23RHS]

/-- The book graph $B_5$ on `Fin 7`: triangle `{0, 1, 2}` plus four vertices `{3, 4, 5, 6}` each
adjacent to both `0` and `1`. -/
private def bookGraph7 : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ (u.val < 2 ∨ v.val < 2)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma bookGraph7_adj_iff (u v : Fin 7) :
    bookGraph7.Adj u v ↔ u ≠ v ∧ (u.val < 2 ∨ v.val < 2) := Iff.rfl

private lemma bookGraph7_inTriangle (v : Fin 7) : inTriangle bookGraph7 v := by
  fin_cases v
  · exact ⟨1, 2, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨0, 2, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨0, 1, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨0, 1, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨0, 1, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨0, 1, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · exact ⟨0, 1, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

private lemma bookGraph7_triangleVertices : triangleVertices bookGraph7 = Finset.univ := by
  ext v
  simp [bookGraph7_inTriangle v]

private lemma bookGraph7_triangleVertexCount : triangleVertexCount bookGraph7 = 7 := by
  rw [triangleVertexCount_def, bookGraph7_triangleVertices]
  decide

private lemma bookGraph7_not_inTriangle_deleteEdge_zero_one (v : Fin 7) :
    ¬ inTriangle (bookGraph7.deleteEdges {s(0, 1)}) v := by
  rintro ⟨a, b, hva, hvb, hab⟩
  rw [SimpleGraph.deleteEdges_adj] at hva hvb hab
  rcases hva with ⟨hva_adj, hva_ne⟩
  rcases hvb with ⟨hvb_adj, hvb_ne⟩
  rcases hab with ⟨hab_adj, hab_ne⟩
  rw [bookGraph7_adj_iff] at hva_adj hvb_adj hab_adj
  simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hva_ne hvb_ne hab_ne
  omega

private lemma bookGraph7_not_inTriangle_deleteEdge_spoke {u v : Fin 7} (hu : u.val < 2)
    (hv : 2 ≤ v.val) :
    ¬ inTriangle (bookGraph7.deleteEdges {s(u, v)}) v := by
  rintro ⟨a, b, hva, hvb, hab⟩
  rw [SimpleGraph.deleteEdges_adj] at hva hvb hab
  rcases hva with ⟨hva_adj, hva_ne⟩
  rcases hvb with ⟨hvb_adj, hvb_ne⟩
  rcases hab with ⟨hab_adj, _⟩
  rw [bookGraph7_adj_iff] at hva_adj hvb_adj hab_adj
  simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hva_ne hvb_ne
  have ha_lt : a.val < 2 := by omega
  have hb_lt : b.val < 2 := by omega
  have ha_ne : a ≠ u := by intro h; simp [h] at hva_ne
  have hb_ne : b ≠ u := by intro h; simp [h] at hvb_ne
  have hab_ne : a ≠ b := hab_adj.1
  omega

private lemma bookGraph7_isQBasic : IsQBasic bookGraph7 7 := by
  rw [isQBasic_iff]
  refine ⟨bookGraph7_triangleVertexCount, fun e he ↦ ?_⟩
  have hlt_of_not : ∀ (e' : Sym2 (Fin 7)) (w : Fin 7),
      ¬ inTriangle (bookGraph7.deleteEdges {e'}) w →
      triangleVertexCount (bookGraph7.deleteEdges {e'}) < 7 := by
    intro e' w hw
    have hsub : triangleVertices (bookGraph7.deleteEdges {e'}) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
      exact ⟨w, Finset.mem_univ w, by simpa [mem_triangleVertices_iff] using hw⟩
    calc
      triangleVertexCount (bookGraph7.deleteEdges {e'})
        = (triangleVertices (bookGraph7.deleteEdges {e'})).card := rfl
      _ < (Finset.univ : Finset (Fin 7)).card := Finset.card_lt_card hsub
      _ = 7 := by decide
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet, bookGraph7_adj_iff] at he
    by_cases hu : u.val < 2
    · by_cases hv : v.val < 2
      · have hs : s(u, v) = s((0 : Fin 7), (1 : Fin 7)) := by
          rw [Sym2.eq_iff]
          have : u ≠ v := he.1
          omega
        rw [hs]
        exact hlt_of_not _ 0 (bookGraph7_not_inTriangle_deleteEdge_zero_one 0)
      · exact hlt_of_not _ v (bookGraph7_not_inTriangle_deleteEdge_spoke hu (by omega))
    · have hv : v.val < 2 := by omega
      rw [Sym2.eq_swap]
      exact hlt_of_not _ u (bookGraph7_not_inTriangle_deleteEdge_spoke hv (by omega))

private def bookGraph7Decomp : QBasicDecomp bookGraph7 where
  V₁ := {0, 1, 2}
  V₂ := ∅
  V₃₁ := ∅
  V₃₂ := {3, 4, 5, 6}
  disj₁₂ := by decide
  disj₁₃₁ := by decide
  disj₁₃₂ := by decide
  disj₂₃₁ := by decide
  disj₂₃₂ := by decide
  disj₃₁₃₂ := by decide
  union_eq := by
    rw [bookGraph7_triangleVertices]
    decide
  T₁ := {{0, 1, 2}}
  hT₁_fam := by
    rw [isVertexDisjointTriangleFamily_iff]
    refine ⟨?_, by simp⟩
    intro s hs
    simp only [Finset.mem_singleton] at hs
    subst hs
    exact SimpleGraph.is3Clique_triple_iff.mpr
      ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  hT₁_cover := by decide
  hV₁_compl_tf := by
    intro a b c ha hb hc h
    rw [bookGraph7_adj_iff] at h
    have : a.val ≥ 3 := by fin_cases a <;> simp_all
    have : b.val ≥ 3 := by fin_cases b <;> simp_all
    omega
  M₂ := ∅
  hM₂_edges := by simp
  hM₂_disj := by simp
  hM₂_cover := by simp
  hV₂_no_extra := by simp
  hV₃_indep := by
    intro u hu v hv huv
    rw [bookGraph7_adj_iff] at huv
    have : u.val ≥ 3 := by fin_cases u <;> simp_all
    have : v.val ≥ 3 := by fin_cases v <;> simp_all
    omega
  cn₂ := fun _ ↦ 0
  hcn₂_mem := by simp
  hcn₂_adj := by simp
  W := ∅
  hW_edges := by simp
  hW_verts := by simp
  hW_disj_T₁ := by simp
  hW_disj_M₂ := by simp
  hW_disj_cn₂ := by simp
  wOf := fun _ ↦ s(0, 1)
  hwOf_bij := by
    simp only [Finset.coe_empty]
    exact Set.bijOn_empty _
  hwOf_adj := by simp
  hwOf_only := by simp
  base₃₂ := fun _ ↦ s(0, 1)
  hbase₃₂_mem := by
    intro v _
    simp only [Finset.mem_union, mem_triangleFamilyEdges_iff, Finset.mem_singleton]
    left; left
    refine ⟨{0, 1, 2}, rfl, by decide, fun x hx ↦ ?_⟩
    simp only [Sym2.mem_iff] at hx
    rcases hx with rfl | rfl <;> decide
  hbase₃₂_adj := by
    intro v hv x hx
    simp only [Sym2.mem_iff] at hx
    rw [bookGraph7_adj_iff]
    have hv3 : v.val ≥ 3 := by fin_cases v <;> simp_all
    rcases hx with rfl | rfl <;> exact ⟨by omega, Or.inr (by decide)⟩
  hbase₃₂_only := by
    intro v hv x hvx
    rw [bookGraph7_adj_iff] at hvx
    have hv3 : v.val ≥ 3 := by fin_cases v <;> simp_all
    have hx2 : x.val < 2 := by omega
    simp only [Sym2.mem_iff]
    fin_cases x <;> omega
  hedge_cover := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet, bookGraph7_adj_iff] at he
      simp only [Finset.mem_union, mem_triangleFamilyEdges_iff, Finset.mem_singleton,
        mem_vertexEdgeStars_iff]
      by_cases hu : u.val ≤ 2
      · by_cases hv : v.val ≤ 2
        · left; left; left; left; left
          refine ⟨{0, 1, 2}, rfl, ?_, fun x hx ↦ ?_⟩
          · simp [he.1]
          · simp only [Sym2.mem_iff] at hx
            rcases hx with rfl | rfl <;> (fin_cases x <;> simp_all)
        · right
          have hu2 : u.val < 2 := by omega
          refine ⟨v, ?_, u, ?_, Sym2.eq_swap⟩
          · fin_cases v <;> simp_all
          · simp only [Sym2.mem_iff]
            fin_cases u <;> omega
      · right
        have hv2 : v.val < 2 := by omega
        refine ⟨u, ?_, v, ?_, rfl⟩
        · fin_cases u <;> simp_all
        · simp only [Sym2.mem_iff]
          fin_cases v <;> omega

private lemma bookGraph7_hasQBasicConfig : HasQBasicConfig bookGraph7 7 3 0 0 4 := by
  rw [hasQBasicConfig_iff]
  exact ⟨bookGraph7_isQBasic, bookGraph7Decomp, by decide, by decide, by decide, by decide⟩

/-- Counterexample to the literal combinatorial upper bound for $q$-basic configurations: at
`n = 7, q = 7, ℓ₁ = 3, ℓ₂ = 0, ℓ₃₁ = 0, ℓ₃₂ = 4`, the book graph $B_5$ belongs to
`qBasicConfigGraphs 7 7 3 0 0 4` (so its cardinality is at least `1`), whereas `paperEq23RHS`
evaluates to `0` because `(3 + 0 + 0).choose 4 = 0`. -/
theorem counterexample_eq_2_3_qBasicConfig_bound :
    (1 : ℝ) ≤ ((qBasicConfigGraphs 7 7 3 0 0 4).card : ℝ) ∧
      paperEq23RHS 7 7 3 0 0 4 = 0 ∧
      ¬ (((qBasicConfigGraphs 7 7 3 0 0 4).card : ℝ) ≤ paperEq23RHS 7 7 3 0 0 4) := by
  have hmem : bookGraph7 ∈ qBasicConfigGraphs 7 7 3 0 0 4 :=
    mem_qBasicConfigGraphs_iff.mpr bookGraph7_hasQBasicConfig
  have hcard_pos : 1 ≤ (qBasicConfigGraphs 7 7 3 0 0 4).card :=
    Finset.card_pos.mpr ⟨bookGraph7, hmem⟩
  have hcard_real : (1 : ℝ) ≤ ((qBasicConfigGraphs 7 7 3 0 0 4).card : ℝ) := by
    exact_mod_cast hcard_pos
  have hrhs : paperEq23RHS 7 7 3 0 0 4 = 0 := by
    rw [paperEq23RHS_def]
    have hch : (3 + 0 + 0).choose 4 = 0 := by decide
    rw [hch]
    norm_num
  refine ⟨hcard_real, hrhs, ?_⟩
  rw [hrhs]
  linarith

end ConfigBoundCounterexample

/-! ### 2. Counterexample to the Literal Edge-Count LDP Rate Function -/

section EdgeLDPRateCounterexample

/-- Literal rate function formula written in the edge-count LDP corollary of the source:
`(x - a) * log ((x - a) / (lam / 2)) - (x - a) + 1`, missing the factor `lam / 2` on the
constant term. -/
noncomputable def paperEdgeLDPRate (lam a x : ℝ) : ℝ :=
  (x - a) * Real.log ((x - a) / (lam / 2)) - (x - a) + 1

/-- Definitional expansion of `paperEdgeLDPRate`. -/
theorem paperEdgeLDPRate_def (lam a x : ℝ) :
    paperEdgeLDPRate lam a x = (x - a) * Real.log ((x - a) / (lam / 2)) - (x - a) + 1 := by
  rw [paperEdgeLDPRate]

private lemma gartnerEllisRate_poissonShift_at_mean {lam : ℝ} (hlam : 0 < lam) (a : ℝ) :
    gartnerEllisRate (fun t : ℝ ↦ (1 / 2 : ℝ) * lam * (Real.exp t - 1) + a * t)
      (a + lam / 2) = 0 := by
  refine le_antisymm ?_ zero_le
  rw [gartnerEllisRate_le_iff]
  intro t
  rw [ENNReal.ofReal_eq_zero.mpr]
  have hexp : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
  have hdiff : t * (a + lam / 2) - ((1 / 2 : ℝ) * lam * (Real.exp t - 1) + a * t) =
      -((1 / 2 : ℝ) * lam * (Real.exp t - (t + 1))) := by ring
  rw [hdiff]
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * lam * (Real.exp t - (t + 1)) := by
    have : 0 ≤ Real.exp t - (t + 1) := sub_nonneg.mpr hexp
    positivity
  linarith

/-- Counterexample to the literal edge-count LDP rate formula: for every `lam > 0` with `lam ≠ 2`
and every `a : ℝ`, at the mean `x = a + lam / 2` the literal formula evaluates to `1 - lam / 2`
(nonzero), whereas the true Gärtner–Ellis Legendre–Fenchel transform vanishes. -/
theorem counterexample_cor_LDP_edges_rate_formula {lam : ℝ} (hlam : 0 < lam) (hne : lam ≠ 2)
    (a : ℝ) :
    paperEdgeLDPRate lam a (a + lam / 2) = 1 - lam / 2 ∧
      paperEdgeLDPRate lam a (a + lam / 2) ≠ 0 ∧
      gartnerEllisRate (fun t : ℝ ↦ (1 / 2 : ℝ) * lam * (Real.exp t - 1) + a * t)
        (a + lam / 2) = 0 := by
  have hhalf_ne : lam / 2 ≠ 0 := div_ne_zero hlam.ne' two_ne_zero
  have heval : paperEdgeLDPRate lam a (a + lam / 2) = 1 - lam / 2 := by
    rw [paperEdgeLDPRate_def]
    have hsub : a + lam / 2 - a = lam / 2 := by ring
    rw [hsub, div_self hhalf_ne, Real.log_one, mul_zero]
    ring
  refine ⟨heval, ?_, gartnerEllisRate_poissonShift_at_mean hlam a⟩
  rw [heval]
  intro h0
  apply hne
  linarith

/-- Concrete negative evaluation of the literal edge-count LDP rate formula at `lam = 4`,
`a = 1 / 2`, `x = 5 / 2`: it yields `-1 < 0`, while the true Gärtner–Ellis rate vanishes. -/
theorem counterexample_cor_LDP_edges_rate_formula_negative :
    paperEdgeLDPRate 4 (1 / 2) (5 / 2) = -1 ∧
      paperEdgeLDPRate 4 (1 / 2) (5 / 2) < 0 ∧
      gartnerEllisRate (fun t : ℝ ↦ (1 / 2 : ℝ) * 4 * (Real.exp t - 1) + (1 / 2 : ℝ) * t)
        (5 / 2) = 0 := by
  have h := counterexample_cor_LDP_edges_rate_formula (lam := 4) (by norm_num) (by norm_num) (1 / 2)
  have hfive : (1 / 2 : ℝ) + 4 / 2 = 5 / 2 := by norm_num
  rw [hfive] at h
  refine ⟨by linarith [h.1], by linarith [h.1], h.2.2⟩

end EdgeLDPRateCounterexample

/-! ### 3. Counterexamples to Functional Tilting Without Uniqueness or Continuity -/

section FunctionalTiltingCounterexamples

/-- Limits in probability along sequences of probability measures are unique. -/
theorem TendstoInProb.unique {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Ω n → ℝ} {c₁ c₂ : ℝ}
    (h₁ : TendstoInProb μ X c₁) (h₂ : TendstoInProb μ X c₂) :
    c₁ = c₂ := by
  by_contra hne
  set ε : ℝ := |c₁ - c₂| / 2 with hε_def
  have hε : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  have hcov : ∀ n, (1 : ℝ) ≤
      (μ n).real {ω | ε ≤ |X n ω - c₁|} + (μ n).real {ω | ε ≤ |X n ω - c₂|} := by
    intro n
    have huniv : (Set.univ : Set (Ω n)) ⊆
        {ω | ε ≤ |X n ω - c₁|} ∪ {ω | ε ≤ |X n ω - c₂|} := by
      intro ω _
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      have htri : |c₁ - c₂| ≤ |X n ω - c₁| + |X n ω - c₂| := by
        have hsplit : c₁ - c₂ = -(X n ω - c₁) + (X n ω - c₂) := by ring
        calc
          |c₁ - c₂| = |-(X n ω - c₁) + (X n ω - c₂)| := by rw [hsplit]
          _ ≤ |-(X n ω - c₁)| + |X n ω - c₂| := abs_add_le _ _
          _ = |X n ω - c₁| + |X n ω - c₂| := by rw [abs_neg]
      linarith [hnot.1, hnot.2, hε_def]
    calc
      (1 : ℝ) = (μ n).real Set.univ := probReal_univ.symm
      _ ≤ (μ n).real ({ω | ε ≤ |X n ω - c₁|} ∪ {ω | ε ≤ |X n ω - c₂|}) :=
        measureReal_mono huniv
      _ ≤ (μ n).real {ω | ε ≤ |X n ω - c₁|} + (μ n).real {ω | ε ≤ |X n ω - c₂|} :=
        measureReal_union_le _ _
  have hsum : Tendsto
      (fun n ↦ (μ n).real {ω | ε ≤ |X n ω - c₁|} + (μ n).real {ω | ε ≤ |X n ω - c₂|})
      atTop (𝓝 0) := by
    simpa using (h₁ ε hε).add (h₂ ε hε)
  have hle : (1 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hsum hcov
  linarith

/-- Continuous twin-peak tilting function whose shifted objective `a ↦ g a - (1 / 3) * a` attains
its global maximum on `[0, 1]` at the two interior points `1 / 3` and `2 / 3`. -/
noncomputable def twinPeakTiltingFn (a : ℝ) : ℝ :=
  (1 / 3 : ℝ) * a +
    max (0 : ℝ) (max ((1 / 10 : ℝ) - |a - 1 / 3|) ((1 / 10 : ℝ) - |a - 2 / 3|))

/-- Definitional expansion of `twinPeakTiltingFn`. -/
theorem twinPeakTiltingFn_def (a : ℝ) :
    twinPeakTiltingFn a =
      (1 / 3 : ℝ) * a +
        max (0 : ℝ) (max ((1 / 10 : ℝ) - |a - 1 / 3|) ((1 / 10 : ℝ) - |a - 2 / 3|)) := by
  rw [twinPeakTiltingFn]

private lemma twinPeakTiltingFn_shifted (a : ℝ) :
    twinPeakTiltingFn a - (1 / 3 : ℝ) * a =
      max (0 : ℝ) (max ((1 / 10 : ℝ) - |a - 1 / 3|) ((1 / 10 : ℝ) - |a - 2 / 3|)) := by
  rw [twinPeakTiltingFn_def]
  ring

private lemma twinPeakTiltingFn_shifted_le (a : ℝ) :
    twinPeakTiltingFn a - (1 / 3 : ℝ) * a ≤ 1 / 10 := by
  rw [twinPeakTiltingFn_shifted]
  refine max_le (by norm_num) (max_le ?_ ?_)
  · linarith [abs_nonneg (a - 1 / 3)]
  · linarith [abs_nonneg (a - 2 / 3)]

private lemma twinPeakTiltingFn_shifted_one_third :
    twinPeakTiltingFn (1 / 3) - (1 / 3 : ℝ) * (1 / 3) = 1 / 10 := by
  rw [twinPeakTiltingFn_shifted]
  norm_num

private lemma twinPeakTiltingFn_shifted_two_thirds :
    twinPeakTiltingFn (2 / 3) - (1 / 3 : ℝ) * (2 / 3) = 1 / 10 := by
  rw [twinPeakTiltingFn_shifted]
  norm_num

/-- Counterexample showing that uniqueness of the interior maximizer cannot be omitted in the
functional-tilting convergence-in-probability claim: `twinPeakTiltingFn` is continuous, every
maximizer of `a ↦ twinPeakTiltingFn a - (1 / 3) * a` on `[0, 1]` lies in `(0, 1)`, both `1 / 3`
and `2 / 3` are maximizers, yet no sequence of probability measures (and in particular not
`functionalTiltingMeasure lam twinPeakTiltingFn` for any `lam > 0`) can satisfy convergence in
probability to every interior maximizer. -/
theorem counterexample_lemma_functional_nonunique_max :
    Continuous twinPeakTiltingFn ∧
      (∀ a ∈ Set.Icc (0 : ℝ) 1,
        (∀ x ∈ Set.Icc (0 : ℝ) 1,
          twinPeakTiltingFn x - (1 / 3 : ℝ) * x ≤ twinPeakTiltingFn a - (1 / 3 : ℝ) * a) →
        a ∈ Set.Ioo (0 : ℝ) 1) ∧
      ((1 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1,
          twinPeakTiltingFn x - (1 / 3 : ℝ) * x ≤
            twinPeakTiltingFn (1 / 3) - (1 / 3 : ℝ) * (1 / 3)) ∧
      ((2 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1,
          twinPeakTiltingFn x - (1 / 3 : ℝ) * x ≤
            twinPeakTiltingFn (2 / 3) - (1 / 3 : ℝ) * (2 / 3)) ∧
      (∀ (μ : ∀ n, Measure (SimpleGraph (Fin n))) [∀ n, IsProbabilityMeasure (μ n)],
        ¬ ∀ aStar ∈ Set.Ioo (0 : ℝ) 1,
          (∀ a ∈ Set.Icc (0 : ℝ) 1,
            twinPeakTiltingFn a - (1 / 3 : ℝ) * a ≤
              twinPeakTiltingFn aStar - (1 / 3 : ℝ) * aStar) →
          TendstoInProb μ (fun n G ↦ (triangleVertexCount G : ℝ) / n) aStar) ∧
      (∀ lam : ℝ, 0 < lam →
        ¬ ∀ aStar ∈ Set.Ioo (0 : ℝ) 1,
          (∀ a ∈ Set.Icc (0 : ℝ) 1,
            twinPeakTiltingFn a - (1 / 3 : ℝ) * a ≤
              twinPeakTiltingFn aStar - (1 / 3 : ℝ) * aStar) →
          TendstoInProb (functionalTiltingMeasure lam twinPeakTiltingFn)
            (fun n G ↦ (triangleVertexCount G : ℝ) / n) aStar) := by
  have hcont : Continuous twinPeakTiltingFn := by
    have hfun : twinPeakTiltingFn = fun a : ℝ ↦
        (1 / 3 : ℝ) * a +
          max (0 : ℝ) (max ((1 / 10 : ℝ) - |a - 1 / 3|) ((1 / 10 : ℝ) - |a - 2 / 3|)) := by
      ext a; exact twinPeakTiltingFn_def a
    rw [hfun]
    fun_prop
  have hmax1 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      twinPeakTiltingFn x - (1 / 3 : ℝ) * x ≤
        twinPeakTiltingFn (1 / 3) - (1 / 3 : ℝ) * (1 / 3) := by
    intro x _
    rw [twinPeakTiltingFn_shifted_one_third]
    exact twinPeakTiltingFn_shifted_le x
  have hmax2 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      twinPeakTiltingFn x - (1 / 3 : ℝ) * x ≤
        twinPeakTiltingFn (2 / 3) - (1 / 3 : ℝ) * (2 / 3) := by
    intro x _
    rw [twinPeakTiltingFn_shifted_two_thirds]
    exact twinPeakTiltingFn_shifted_le x
  have hall_interior : ∀ a ∈ Set.Icc (0 : ℝ) 1,
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        twinPeakTiltingFn x - (1 / 3 : ℝ) * x ≤ twinPeakTiltingFn a - (1 / 3 : ℝ) * a) →
      a ∈ Set.Ioo (0 : ℝ) 1 := by
    intro a _ hmax
    have hge : (1 / 10 : ℝ) ≤ twinPeakTiltingFn a - (1 / 3 : ℝ) * a := by
      rw [← twinPeakTiltingFn_shifted_one_third]
      exact hmax (1 / 3) (by constructor <;> norm_num)
    rw [twinPeakTiltingFn_shifted] at hge
    have hcases : (1 / 10 : ℝ) ≤ (1 / 10 : ℝ) - |a - 1 / 3| ∨
        (1 / 10 : ℝ) ≤ (1 / 10 : ℝ) - |a - 2 / 3| := by
      rcases le_max_iff.mp hge with h0 | h12
      · exfalso; linarith
      · exact le_max_iff.mp h12
    rcases hcases with h1 | h2
    · have habs : |a - 1 / 3| = 0 := le_antisymm (by linarith) (abs_nonneg _)
      have ha : a = 1 / 3 := sub_eq_zero.mp (abs_eq_zero.mp habs)
      subst ha
      constructor <;> norm_num
    · have habs : |a - 2 / 3| = 0 := le_antisymm (by linarith) (abs_nonneg _)
      have ha : a = 2 / 3 := sub_eq_zero.mp (abs_eq_zero.mp habs)
      subst ha
      constructor <;> norm_num
  have hno_any : ∀ (μ : ∀ n, Measure (SimpleGraph (Fin n))) [∀ n, IsProbabilityMeasure (μ n)],
      ¬ ∀ aStar ∈ Set.Ioo (0 : ℝ) 1,
        (∀ a ∈ Set.Icc (0 : ℝ) 1,
          twinPeakTiltingFn a - (1 / 3 : ℝ) * a ≤
            twinPeakTiltingFn aStar - (1 / 3 : ℝ) * aStar) →
        TendstoInProb μ (fun n G ↦ (triangleVertexCount G : ℝ) / n) aStar := by
    intro μ _ hall
    have h1 := hall (1 / 3) (by constructor <;> norm_num) hmax1
    have h2 := hall (2 / 3) (by constructor <;> norm_num) hmax2
    have heq : (1 / 3 : ℝ) = 2 / 3 := h1.unique h2
    norm_num at heq
  refine ⟨hcont, hall_interior, ⟨by constructor <;> norm_num, hmax1⟩,
    ⟨by constructor <;> norm_num, hmax2⟩, hno_any, fun lam _ ↦ hno_any _⟩

/-- Discontinuous tilting function equal to `2` at the irrational point `√2 / 2` and `0`
elsewhere. -/
noncomputable def irrationalSpikeTiltingFn (a : ℝ) : ℝ :=
  if a = Real.sqrt 2 / 2 then 2 else 0

/-- Definitional expansion of `irrationalSpikeTiltingFn`. -/
theorem irrationalSpikeTiltingFn_def (a : ℝ) :
    irrationalSpikeTiltingFn a = if a = Real.sqrt 2 / 2 then 2 else 0 := by
  rw [irrationalSpikeTiltingFn]

private lemma nat_div_ne_sqrt_two_div_two (q n : ℕ) :
    (q : ℝ) / (n : ℝ) ≠ Real.sqrt 2 / 2 := by
  intro heq
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero, div_zero] at heq
    have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
    linarith
  · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hsqrt : Real.sqrt 2 = ((2 * (q : ℚ) / (n : ℚ) : ℚ) : ℝ) := by
      push_cast
      field_simp [hnR] at heq ⊢
      linarith
    exact irrational_sqrt_two.ne_rat (2 * (q : ℚ) / (n : ℚ)) hsqrt

private lemma functionalTiltingPartition_irrationalSpike (lam : ℝ) (n : ℕ) :
    functionalTiltingPartition lam irrationalSpikeTiltingFn n = 1 := by
  rw [functionalTiltingPartition_def]
  have hwt : ∀ G : SimpleGraph (Fin n),
      functionalTiltingWeight irrationalSpikeTiltingFn n G = 1 := by
    intro G
    rw [functionalTiltingWeight_def, irrationalSpikeTiltingFn_def,
      ite_eq_right_iff.mpr fun h ↦
        absurd h (nat_div_ne_sqrt_two_div_two (triangleVertexCount G) n),
      mul_zero, Real.exp_zero]
  simp_rw [hwt]
  rw [integral_const, smul_eq_mul, mul_one, probReal_univ]

/-- Counterexample showing that regularity (e.g. continuity) of `g` cannot be omitted in the
functional-tilting partition-function limit: for `irrationalSpikeTiltingFn`, `a ↦ g a - (1 / 3) * a`
has a unique global maximizer on `[0, 1]` at the interior point `aStar = √2 / 2 ∈ (0, 1)` with
maximum value `2 - √2 / 6 > 1`, yet for every `lam : ℝ` and every `n : ℕ` the partition function
is identically `1`, so `log (Z_n(g)) / (n * log n)` tends to `0` rather than the maximum value. -/
theorem counterexample_lemma_functional_discontinuous (lam : ℝ) :
    (Real.sqrt 2 / 2 ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ a ∈ Set.Icc (0 : ℝ) 1, a ≠ Real.sqrt 2 / 2 →
        irrationalSpikeTiltingFn a - (1 / 3 : ℝ) * a <
          irrationalSpikeTiltingFn (Real.sqrt 2 / 2) - (1 / 3 : ℝ) * (Real.sqrt 2 / 2)) ∧
      (1 < irrationalSpikeTiltingFn (Real.sqrt 2 / 2) - (1 / 3 : ℝ) * (Real.sqrt 2 / 2)) ∧
      (∀ n : ℕ, functionalTiltingPartition lam irrationalSpikeTiltingFn n = 1) ∧
      Tendsto
        (fun n : ℕ ↦
          Real.log (functionalTiltingPartition lam irrationalSpikeTiltingFn n) /
            ((n : ℝ) * Real.log n))
        atTop (𝓝 0) ∧
      ¬ Tendsto
        (fun n : ℕ ↦
          Real.log (functionalTiltingPartition lam irrationalSpikeTiltingFn n) /
            ((n : ℝ) * Real.log n))
        atTop (𝓝 (irrationalSpikeTiltingFn (Real.sqrt 2 / 2) -
          (1 / 3 : ℝ) * (Real.sqrt 2 / 2))) := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 2 < 2 := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hmem : Real.sqrt 2 / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hval : irrationalSpikeTiltingFn (Real.sqrt 2 / 2) - (1 / 3 : ℝ) * (Real.sqrt 2 / 2) =
      2 - Real.sqrt 2 / 6 := by
    rw [irrationalSpikeTiltingFn_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    ring
  have hgt_one : 1 < irrationalSpikeTiltingFn (Real.sqrt 2 / 2) -
      (1 / 3 : ℝ) * (Real.sqrt 2 / 2) := by
    rw [hval]
    linarith
  have huniq : ∀ a ∈ Set.Icc (0 : ℝ) 1, a ≠ Real.sqrt 2 / 2 →
      irrationalSpikeTiltingFn a - (1 / 3 : ℝ) * a <
        irrationalSpikeTiltingFn (Real.sqrt 2 / 2) - (1 / 3 : ℝ) * (Real.sqrt 2 / 2) := by
    intro a ha hne
    rw [irrationalSpikeTiltingFn_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne, hval]
    have ha0 : 0 ≤ a := ha.1
    linarith
  have hpart : ∀ n : ℕ, functionalTiltingPartition lam irrationalSpikeTiltingFn n = 1 :=
    functionalTiltingPartition_irrationalSpike lam
  have htend0 : Tendsto
      (fun n : ℕ ↦
        Real.log (functionalTiltingPartition lam irrationalSpikeTiltingFn n) /
          ((n : ℝ) * Real.log n))
      atTop (𝓝 0) := by
    have hzero : (fun n : ℕ ↦
        Real.log (functionalTiltingPartition lam irrationalSpikeTiltingFn n) /
          ((n : ℝ) * Real.log n)) = fun _ ↦ (0 : ℝ) := by
      ext n
      rw [hpart n, Real.log_one, zero_div]
    rw [hzero]
    exact tendsto_const_nhds
  refine ⟨hmem, huniq, hgt_one, hpart, htend0, fun htend_max ↦ ?_⟩
  have heq : (0 : ℝ) =
      irrationalSpikeTiltingFn (Real.sqrt 2 / 2) - (1 / 3 : ℝ) * (Real.sqrt 2 / 2) :=
    tendsto_nhds_unique htend0 htend_max
  linarith

end FunctionalTiltingCounterexamples

/-! ### 4. Counterexample to the Power-Law Tilting Condition and Maximizer Formula -/

section PowerLawCounterexample

/-- Counterexample to the reversed parameter condition and inverted maximizer formula for the
power-law functional tilting `g(a) = β * a ^ α`:
1. At `α = 1 / 2` and `β = 1`, we have `α ∈ (0, 1)`, `0 < β`, and `3 * α * β = 3 / 2 > 1`, yet
   `a ↦ β * a ^ α - (1 / 3) * a` has no maximizer in `(0, 1)`: its unique global maximum on
   `[0, 1]` is attained at the boundary `a = 1`, strictly exceeding the value at
   `(1 / (3 * α * β)) ^ (1 / (1 - α)) = 4 / 9`.
2. At `α = 1 / 2` and `β = 1 / 3`, we have `α ∈ (0, 1)`, `0 < β`, and `3 * α * β = 1 / 2 < 1`,
   and the unique global maximizer on `[0, 1]` is `(3 * α * β) ^ (1 / (1 - α)) = 1 / 4 ∈ (0, 1)`,
   whereas the inverted formula `(1 / (3 * α * β)) ^ (1 / (1 - α))` equals `4 ∉ [0, 1]`. -/
theorem counterexample_remark_4_2_condition_and_formula :
    let α : ℝ := 1 / 2
    let β₁ : ℝ := 1
    let β₂ : ℝ := 1 / 3
    -- Part 1: 3 * α * β₁ > 1 yields no interior maximizer on (0, 1).
    (α ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < β₁ ∧ 1 < 3 * α * β₁ ∧
      (∀ a ∈ Set.Icc (0 : ℝ) 1, a < 1 →
        β₁ * a ^ α - (1 / 3 : ℝ) * a < β₁ * (1 : ℝ) ^ α - (1 / 3 : ℝ) * 1) ∧
      (∀ a ∈ Set.Ioo (0 : ℝ) 1,
        ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1,
          β₁ * x ^ α - (1 / 3 : ℝ) * x ≤ β₁ * a ^ α - (1 / 3 : ℝ) * a) ∧
      (1 / (3 * α * β₁)) ^ (1 / (1 - α)) = 4 / 9 ∧
      β₁ * ((1 / (3 * α * β₁)) ^ (1 / (1 - α))) ^ α -
          (1 / 3 : ℝ) * ((1 / (3 * α * β₁)) ^ (1 / (1 - α))) <
        β₁ * (1 : ℝ) ^ α - (1 / 3 : ℝ) * 1) ∧
    -- Part 2: 3 * α * β₂ < 1 has unique maximizer (3 * α * β₂)^(1/(1-α)) = 1/4, not 4.
    (0 < β₂ ∧ 3 * α * β₂ < 1 ∧
      (3 * α * β₂) ^ (1 / (1 - α)) = 1 / 4 ∧
      (1 / (3 * α * β₂)) ^ (1 / (1 - α)) = 4 ∧
      ((3 * α * β₂) ^ (1 / (1 - α)) ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ a ∈ Set.Icc (0 : ℝ) 1, a ≠ (3 * α * β₂) ^ (1 / (1 - α)) →
        β₂ * a ^ α - (1 / 3 : ℝ) * a <
          β₂ * ((3 * α * β₂) ^ (1 / (1 - α))) ^ α -
            (1 / 3 : ℝ) * ((3 * α * β₂) ^ (1 / (1 - α))))) := by
  dsimp only
  have hexp2 : (1 : ℝ) / (1 - (1 / 2 : ℝ)) = 2 := by norm_num
  have hrpow_sqrt : ∀ x : ℝ, 0 ≤ x → x ^ (1 / 2 : ℝ) = Real.sqrt x := fun x _ ↦
    (Real.sqrt_eq_rpow x).symm
  have hpaper1 : (1 / (3 * (1 / 2 : ℝ) * 1)) ^ (1 / (1 - (1 / 2 : ℝ))) = 4 / 9 := by
    rw [hexp2, Real.rpow_two]
    norm_num
  have htrue2 : (3 * (1 / 2 : ℝ) * (1 / 3 : ℝ)) ^ (1 / (1 - (1 / 2 : ℝ))) = 1 / 4 := by
    rw [hexp2, Real.rpow_two]
    norm_num
  have hpaper2 : (1 / (3 * (1 / 2 : ℝ) * (1 / 3 : ℝ))) ^ (1 / (1 - (1 / 2 : ℝ))) = 4 := by
    rw [hexp2, Real.rpow_two]
    norm_num
  have hstrict1 : ∀ a ∈ Set.Icc (0 : ℝ) 1, a < 1 →
      (1 : ℝ) * a ^ (1 / 2 : ℝ) - (1 / 3 : ℝ) * a <
        (1 : ℝ) * (1 : ℝ) ^ (1 / 2 : ℝ) - (1 / 3 : ℝ) * 1 := by
    intro a ha ha1
    rw [hrpow_sqrt a ha.1, Real.one_rpow, one_mul, one_mul]
    set u : ℝ := Real.sqrt a
    have hu_sq : u ^ 2 = a := Real.sq_sqrt ha.1
    have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg a
    have hu_lt : u < 1 := by
      have : Real.sqrt a < Real.sqrt 1 := Real.sqrt_lt_sqrt ha.1 ha1
      simpa [u] using this
    have hdiff : (1 - (1 / 3 : ℝ) * 1) - (u - (1 / 3 : ℝ) * a) =
        (1 / 3 : ℝ) * (1 - u) * (2 - u) := by
      rw [← hu_sq]; ring
    have hpos : 0 < (1 / 3 : ℝ) * (1 - u) * (2 - u) := by
      have h1 : 0 < 1 - u := by linarith
      have h2 : 0 < 2 - u := by linarith
      positivity
    linarith
  have hstrict2 : ∀ a ∈ Set.Icc (0 : ℝ) 1, a ≠ (1 / 4 : ℝ) →
      (1 / 3 : ℝ) * a ^ (1 / 2 : ℝ) - (1 / 3 : ℝ) * a <
        (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (1 / 2 : ℝ) - (1 / 3 : ℝ) * (1 / 4 : ℝ) := by
    intro a ha hne
    rw [hrpow_sqrt a ha.1, hrpow_sqrt (1 / 4) (by norm_num)]
    have hsqrt_quarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt_quarter]
    set u : ℝ := Real.sqrt a
    have hu_sq : u ^ 2 = a := Real.sq_sqrt ha.1
    have hu_ne : u ≠ 1 / 2 := by
      intro hu
      apply hne
      rw [← hu_sq, hu]
      norm_num
    have hdiff : ((1 / 3 : ℝ) * (1 / 2 : ℝ) - (1 / 3 : ℝ) * (1 / 4 : ℝ)) -
        ((1 / 3 : ℝ) * u - (1 / 3 : ℝ) * a) = (1 / 3 : ℝ) * (u - 1 / 2) ^ 2 := by
      rw [← hu_sq]; ring
    have hpos : 0 < (1 / 3 : ℝ) * (u - 1 / 2) ^ 2 := by
      have hsq : 0 < (u - 1 / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hu_ne)
      positivity
    linarith
  refine ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, hstrict1, ?_, hpaper1, ?_⟩,
    ⟨by norm_num, by norm_num, htrue2, hpaper2, ?_, ?_⟩⟩
  · intro a ha hmax
    have h1 := hmax 1 ⟨by norm_num, le_rfl⟩
    have hlt := hstrict1 a ⟨ha.1.le, ha.2.le⟩ ha.2
    linarith
  · rw [hpaper1]
    exact hstrict1 (4 / 9) ⟨by norm_num, by norm_num⟩ (by norm_num)
  · rw [htrue2]
    constructor <;> norm_num
  · rw [htrue2]
    exact hstrict2

end PowerLawCounterexample

end Papers.arxiv_2406_17390
