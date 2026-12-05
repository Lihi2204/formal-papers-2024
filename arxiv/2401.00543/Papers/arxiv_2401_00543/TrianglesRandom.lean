module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Pelekis, "A binomial random
   multigraph", arXiv:2401.00543 (v1), https://arxiv.org/abs/2401.00543. Original paper copyright
   (c) 2023 Christos Pelekis, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00543.Degree

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Probability.Distributions.Hypergeometric.Sampling

/-!
# Expected Number of Triangles in Random `3`-Uniform Hypergraph Multigraphs

Formalizes Sections 7.1 and 7.2 of Christos Pelekis, *A binomial random multigraph*
(`arXiv:2401.00543v1`), under standard Lean axioms:

- **Section 7.1**: `pqDivThreeProb`, conditional triangle
  probabilities `\eqref{ddq}` (`T ∈ H.edges`) and `\eqref{dd1-q}` (`T ∉ H.edges`),
  `HypergraphM.binomialRandomHypergraphMultigraph_real_hasTriangleAt_three`,
  `expected_triangleCount_binomialRandomHypergraph_three`, the `q = 1` corollary
  `expected_triangleCount_completeUniform_three`, and first-moment zero-limit corollaries
  (`main.tex:357`).
- **Section 7.2 (`\label{thm:triangle_rand2}`, repaired)**: deterministic single-triplet formula
  `HypergraphM.binomialMultigraph_real_hasTriangleAt_uniformHypergraph_three`, exact univariate
  hypergeometric formula `expected_triangleCount_uniformRandomHypergraph_three`
  (`m ≤ n.choose 3`), and `triangle_rand2_counterexample` at `n = 4, m = 1, p = 1`.

## Main declarations

- `pqDivThreeProb`, `threeHyperedgesAtPair`, `card_threeHyperedgesAtPair`.
- `HypergraphM.binomialMultigraph_real_hasTriangleAt_uniformHypergraph_three`,
  `HypergraphM.binomialRandomHypergraphMultigraph_real_hasTriangleAt_three`,
  `cond_mem_binomialRandomHypergraphMultigraph_real_hasTriangleAt_three`,
  `cond_notMem_binomialRandomHypergraphMultigraph_real_hasTriangleAt_three`,
  `expected_triangleCount_binomialRandomHypergraph_three`,
  `expected_triangleCount_completeUniform_three`,
  `tendsto_expected_triangleCount_binomialRandomHypergraph_three_zero`,
  `tendsto_binomialRandomHypergraph_three_hasTriangle_zero`.
- `HypergraphM.uniformRandomHypergraphMultigraph_real_hasTriangleAt_three`,
  `expected_triangleCount_uniformRandomHypergraph_three`, `triangle_rand2_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2401.00543v1`):
  - Section 7.1 (`\label{thm:triangle_rand}`, `\eqref{ddq}`, `\eqref{dd1-q}`,
    `main.tex:357-369, 974-1023`):
    `HypergraphM.binomialRandomHypergraphMultigraph_real_hasTriangleAt_three`,
    `cond_mem_binomialRandomHypergraphMultigraph_real_hasTriangleAt_three`,
    `cond_notMem_binomialRandomHypergraphMultigraph_real_hasTriangleAt_three`,
    `expected_triangleCount_binomialRandomHypergraph_three`,
    `expected_triangleCount_completeUniform_three`,
    `tendsto_expected_triangleCount_binomialRandomHypergraph_three_zero`,
    `tendsto_binomialRandomHypergraph_three_hasTriangle_zero`.
  - Section 7.2 (`\label{thm:triangle_rand2}`, repaired, `main.tex:371-377, 1028-1054`):
    `HypergraphM.binomialMultigraph_real_hasTriangleAt_uniformHypergraph_three`,
    `HypergraphM.uniformRandomHypergraphMultigraph_real_hasTriangleAt_three`,
    `expected_triangleCount_uniformRandomHypergraph_three`, `triangle_rand2_counterexample`.

## Formalization notes

See `Papers/arxiv_2401_00543/README.md` (`## Formalization Notes`) for the four discrepancies in
`\label{thm:triangle_rand2}` (`main.tex:371-377, 1028-1054`): omitted `1 / 3` edge-selection
probability, unaveraged random trial count `Bin(W, p)`, invalid population parameter
`binom(n - 3, 3)`, and false pair-extension independence under `ℍ_{n,m;3}`, all refuted by
`triangle_rand2_counterexample`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal unitInterval ProbabilityTheory

namespace Papers.arxiv_2401_00543

/-! ### 1. Rescaled probability `p * q / 3` and pair-incidence partition of `binom([n], 3)` -/

/-- Rescaled edge probability `(p : ℝ) * (q : ℝ) / 3` for a pair inside a `3`-uniform random
hypergraph. -/
noncomputable def pqDivThreeProb (p q : I) : I := probDivChooseTwo (p * q) 3

/-- Definitional unfolding of `pqDivThreeProb`. -/
lemma pqDivThreeProb_def (p q : I) : pqDivThreeProb p q = probDivChooseTwo (p * q) 3 := by
  unfold pqDivThreeProb; rfl

/-- The real value of `pqDivThreeProb p q` is `(p : ℝ) * (q : ℝ) / 3`. -/
@[simp] lemma coe_pqDivThreeProb (p q : I) :
    (pqDivThreeProb p q : ℝ) = (p : ℝ) * (q : ℝ) / 3 := by
  rw [pqDivThreeProb_def, coe_probDivChooseTwo_of_ge (p * q) (by norm_num)]; norm_num

private lemma coe_probDivChooseTwo_three (p : I) : (probDivChooseTwo p 3 : ℝ) = (p : ℝ) / 3 := by
  rw [coe_probDivChooseTwo_of_ge p (by norm_num)]; norm_num

private local instance instMeasurableSpaceFinsetFinsetTR (n : ℕ) :
    MeasurableSpace (Finset (Finset (Fin n))) := ⊤

private local instance instDiscreteMeasurableSpaceFinsetFinsetTR (n : ℕ) :
    DiscreteMeasurableSpace (Finset (Finset (Fin n))) := ⟨fun _ ↦ trivial⟩

private noncomputable local instance instFintypeUniformHypergraphTR (k n : ℕ) :
    Fintype (TauCeti.UniformHypergraph k (Fin n)) :=
  Fintype.ofInjective TauCeti.UniformHypergraph.edges
    (fun _ _ h ↦ TauCeti.UniformHypergraph.ext h)

private local instance instDiscreteMeasurableSpaceUniformHypergraphTR (k n : ℕ) :
    DiscreteMeasurableSpace (TauCeti.UniformHypergraph k (Fin n)) :=
  MeasurableSingletonClass.toDiscreteMeasurableSpace

private lemma exists_edgePairs_of_card_three {n : ℕ} {T : Finset (Fin n)} (hT : T.card = 3) :
    ∃ e : Fin 3 → EdgePair n, Function.Injective e ∧ ∀ j : Fin 3, (e j).toFinset ⊆ T := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT
  let e : Fin 3 → EdgePair n := ![EdgePair.mk' hab, EdgePair.mk' hac, EdgePair.mk' hbc]
  refine ⟨e, fun j₁ j₂ h ↦ ?_, fun j ↦ by fin_cases j <;> simp [e, Finset.insert_subset_iff]⟩
  have hset := Finset.ext_iff.mp (congrArg EdgePair.toFinset h)
  have ha := hset a; have hb := hset b; have hc := hset c
  have := hab.symm; have := hac.symm; have := hbc.symm
  fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | (dsimp only [e] at ha hb hc; simp_all)

private lemma eq_of_two_edgePairs_subset {n : ℕ} {T F : Finset (Fin n)} (hT : T.card = 3)
    (hF : F.card = 3) {e₁ e₂ : EdgePair n} (hne : e₁ ≠ e₂) (h1T : e₁.toFinset ⊆ T)
    (h2T : e₂.toFinset ⊆ T) (h1F : e₁.toFinset ⊆ F) (h2F : e₂.toFinset ⊆ F) : F = T := by
  have hlt : e₁.toFinset.card < (e₁.toFinset ∪ e₂.toFinset).card := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq ↦ hne
      (EdgePair.toFinset_injective (Finset.eq_of_subset_of_card_le
        (heq ▸ Finset.subset_union_right) (by rw [e₁.card_toFinset, e₂.card_toFinset])).symm)⟩)
  have hu := Finset.eq_of_subset_of_card_le (Finset.union_subset h1T h2T)
    (by have := e₁.card_toFinset; omega)
  exact (Finset.eq_of_subset_of_card_le (hu ▸ Finset.union_subset h1F h2F) (by rw [hT, hF])).symm

/-- The family of `3`-element subsets `F ≠ T` containing a fixed doubleton `e₀`. -/
def threeHyperedgesAtPair (n : ℕ) (T : Finset (Fin n)) (e₀ : EdgePair n) :
    Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard 3).filter fun F ↦ F ≠ T ∧ e₀.toFinset ⊆ F

/-- Definitional unfolding of `threeHyperedgesAtPair`. -/
lemma threeHyperedgesAtPair_def (n : ℕ) (T : Finset (Fin n)) (e₀ : EdgePair n) :
    threeHyperedgesAtPair n T e₀ = ((Finset.univ : Finset (Fin n)).powersetCard 3).filter
      fun F ↦ F ≠ T ∧ e₀.toFinset ⊆ F := by unfold threeHyperedgesAtPair; rfl

/-- Membership characterization for `threeHyperedgesAtPair`. -/
@[simp] lemma mem_threeHyperedgesAtPair (n : ℕ) (T : Finset (Fin n)) (e₀ : EdgePair n)
    (F : Finset (Fin n)) :
    F ∈ threeHyperedgesAtPair n T e₀ ↔ F.card = 3 ∧ F ≠ T ∧ e₀.toFinset ⊆ F := by
  simp [threeHyperedgesAtPair_def, Finset.mem_powersetCard]

/-- Each pair `e₀` of `T` extends to exactly `n - 3` hyperedges in `binom([n], 3) \ {T}`. -/
lemma card_threeHyperedgesAtPair {n : ℕ} {T : Finset (Fin n)} (hT : T.card = 3)
    {e₀ : EdgePair n} (he₀ : e₀.toFinset ⊆ T) : (threeHyperedgesAtPair n T e₀).card = n - 3 := by
  rw [show n - 3 = (Finset.univ \ T).card by simp [Finset.card_sdiff, hT]]
  refine (Finset.card_bij (fun (v : Fin n) _ ↦ insert v e₀.toFinset) ?_ ?_ ?_).symm
  · intro v hv; have hvT := (Finset.mem_sdiff.mp hv).2
    exact (mem_threeHyperedgesAtPair n T e₀ _).mpr ⟨by rw [Finset.card_insert_of_notMem
      (fun h ↦ hvT (he₀ h)), e₀.card_toFinset],
      fun heq ↦ hvT (heq ▸ Finset.mem_insert_self v _), Finset.subset_insert v _⟩
  · intro v₁ hv₁ v₂ hv₂ heq
    simpa [Finset.insert_sdiff_cancel fun h ↦ (Finset.mem_sdiff.mp hv₁).2 (he₀ h),
      Finset.insert_sdiff_cancel fun h ↦ (Finset.mem_sdiff.mp hv₂).2 (he₀ h)] using
      congrArg (· \ e₀.toFinset) heq
  · intro F hF; rw [mem_threeHyperedgesAtPair] at hF
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (by rw [Finset.card_sdiff,
      Finset.inter_eq_left.mpr hF.2.2, hF.1, e₀.card_toFinset] : (F \ e₀.toFinset).card = 1)
    have hFe : insert v e₀.toFinset = F := by rw [← Finset.singleton_union, ← hv,
      Finset.sdiff_union_self_eq_union, Finset.union_eq_left.mpr hF.2.2]
    exact ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvT ↦ hF.2.1
      (Finset.eq_of_subset_of_card_le (hFe ▸ Finset.insert_subset_iff.mpr ⟨hvT, he₀⟩)
        (by rw [hF.1, hT]))⟩, hFe⟩

private lemma disjoint_threeHyperedgesAtPair {n : ℕ} {T : Finset (Fin n)} (hT : T.card = 3)
    {e : Fin 3 → EdgePair n} (he_inj : Function.Injective e)
    (he_sub : ∀ j : Fin 3, (e j).toFinset ⊆ T) : Pairwise fun i j ↦
    Disjoint (threeHyperedgesAtPair n T (e i)) (threeHyperedgesAtPair n T (e j)) :=
  fun _ _ hij ↦ Finset.disjoint_left.mpr fun _ hFi hFj ↦ by
    rw [mem_threeHyperedgesAtPair] at hFi hFj
    exact hFi.2.1 (eq_of_two_edgePairs_subset hT hFi.1 (fun hc ↦ hij (he_inj hc))
      (he_sub _) (he_sub _) hFi.2.2 hFj.2.2)

private lemma biUnion_threeHyperedges_subset {n : ℕ} {T : Finset (Fin n)}
    (e : Fin 3 → EdgePair n) (S : Finset (Fin 3)) :
    S.biUnion (fun j ↦ threeHyperedgesAtPair n T (e j)) ⊆
      ((Finset.univ : Finset (Fin n)).powersetCard 3).erase T :=
  Finset.biUnion_subset.mpr fun _ _ _ hF ↦ by
    rw [mem_threeHyperedgesAtPair] at hF
    exact Finset.mem_erase.mpr ⟨hF.2.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hF.1⟩⟩

private lemma card_biUnion_threeHyperedges {n : ℕ} {T : Finset (Fin n)} (hT : T.card = 3)
    {e : Fin 3 → EdgePair n} (he_inj : Function.Injective e)
    (he_sub : ∀ j : Fin 3, (e j).toFinset ⊆ T) (S : Finset (Fin 3)) :
    (S.biUnion (fun j ↦ threeHyperedgesAtPair n T (e j))).card = S.card * (n - 3) := by
  rw [Finset.card_biUnion fun _ _ _ _ hij ↦ disjoint_threeHyperedgesAtPair hT he_inj he_sub hij]
  simp [fun j ↦ card_threeHyperedgesAtPair hT (he_sub j)]

private lemma sum_hypergraph_notMem {n : ℕ} (T : Finset (Fin n))
    (f : Finset (Finset (Fin n)) → ℝ) :
    ∑ H ∈ Finset.univ.filter (fun H : TauCeti.UniformHypergraph 3 (Fin n) ↦ T ∉ H.edges),
        f H.edges =
      ∑ E ∈ (((Finset.univ : Finset (Fin n)).powersetCard 3).erase T).powerset, f E := by
  classical
  exact Finset.sum_bij (fun H _ ↦ H.edges) (fun H hH ↦ Finset.mem_powerset.mpr fun F hF ↦
      Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.mem_filter.mp hH).2 (heq ▸ hF),
        H.edges_subset_powersetCard hF⟩) (fun _ _ _ _ h ↦ TauCeti.UniformHypergraph.ext h)
    (fun E hE ↦ ⟨uniformHypergraphOfSubset E ((Finset.mem_powerset.mp hE).trans
      (Finset.erase_subset _ _)), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun hc ↦ Finset.notMem_erase T _ (Finset.mem_powerset.mp hE hc)⟩, rfl⟩) (fun _ _ ↦ rfl)

private lemma sum_hypergraph_mem_card_inter {n : ℕ} {T : Finset (Fin n)} (hT : T.card = 3)
    {B : Finset (Finset (Fin n))} (hTB : T ∉ B) (g : ℕ → ℕ → ℝ) :
    ∑ H ∈ Finset.univ.filter (fun H : TauCeti.UniformHypergraph 3 (Fin n) ↦ T ∈ H.edges),
        g H.edges.card (H.edges ∩ B).card =
      ∑ E ∈ (((Finset.univ : Finset (Fin n)).powersetCard 3).erase T).powerset,
        g (E.card + 1) (E ∩ B).card := by
  classical
  refine Finset.sum_bij (fun H _ ↦ H.edges.erase T) (fun H _ ↦ Finset.mem_powerset.mpr
      (Finset.erase_subset_erase T H.edges_subset_powersetCard))
    (fun _ h₁ _ h₂ heq ↦ TauCeti.UniformHypergraph.ext (by rw [← Finset.insert_erase
      (Finset.mem_filter.mp h₁).2, ← Finset.insert_erase (Finset.mem_filter.mp h₂).2, heq]))
    (fun E hE ↦ ⟨uniformHypergraphOfSubset (insert T E) (Finset.insert_subset_iff.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩,
          (Finset.mem_powerset.mp hE).trans (Finset.erase_subset _ _)⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self T E⟩,
      Finset.erase_insert fun hc ↦ Finset.notMem_erase T _ (Finset.mem_powerset.mp hE hc)⟩)
    (fun H hH ↦ ?_)
  have hTH := (Finset.mem_filter.mp hH).2
  have h2 : H.edges ∩ B = H.edges.erase T ∩ B := by
    conv_lhs => rw [← Finset.insert_erase hTH, Finset.insert_inter_of_notMem hTB]
  rw [← Finset.card_erase_add_one hTH, h2]

/-! ### 2. Inclusion-exclusion on `misses e S` and deterministic `3`-uniform formula -/

private lemma sum_finset_fin_three {M : Type*} [AddCommMonoid M] (f : Finset (Fin 3) → M) :
    ∑ S : Finset (Fin 3), f S =
      f ∅ + f {0} + f {1} + f {2} + f {0, 1} + f {0, 2} + f {1, 2} + f {0, 1, 2} := by
  rw [show (Finset.univ : Finset (Finset (Fin 3))) =
    {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} by decide]
  (repeat rw [Finset.sum_insert (by decide)]); rw [Finset.sum_singleton]; abel

private lemma sum_finset_fin_three_card (f : ℕ → ℝ) :
    ∑ S : Finset (Fin 3), (-1 : ℝ) ^ S.card * f S.card =
      ∑ r ∈ Finset.range 4, (-1 : ℝ) ^ r * ((3 : ℕ).choose r : ℝ) * f r := by
  rw [sum_finset_fin_three]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num; ring

private lemma throughT_expansion_fin_three_gen (p' : ℝ) (f : Fin 3 → ℝ) :
    (1 - p') * (∏ j : Fin 3, (1 - f j)) +
        (p' / 3) * ∑ j : Fin 3, ∏ k ∈ Finset.univ.erase j, (1 - f k) =
      ∑ S : Finset (Fin 3), (-1 : ℝ) ^ S.card * (1 - (S.card : ℝ) * (p' / 3)) * ∏ j ∈ S, f j := by
  have her : (Finset.univ.erase (0 : Fin 3) = {1, 2}) ∧ (Finset.univ.erase (1 : Fin 3) = {0, 2}) ∧
      (Finset.univ.erase (2 : Fin 3) = {0, 1}) ∧ ({0} : Finset (Fin 3)).card = 1 ∧
      ({1} : Finset (Fin 3)).card = 1 ∧ ({2} : Finset (Fin 3)).card = 1 ∧
      ({0, 1} : Finset (Fin 3)).card = 2 ∧ ({0, 2} : Finset (Fin 3)).card = 2 ∧
      ({1, 2} : Finset (Fin 3)).card = 2 ∧ ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
  rw [Fin.prod_univ_three, Fin.sum_univ_three, her.1, her.2.1, her.2.2.1, sum_finset_fin_three]
  simp only [Finset.card_empty, Finset.prod_empty, Finset.prod_singleton, her,
    Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))),
    Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)))]
  norm_num; ring

private lemma throughT_expansion_const (p' x : ℝ) :
    (1 - p') * (1 - x) ^ 3 + p' * (1 - x) ^ 2 =
      ∑ S : Finset (Fin 3), (-1 : ℝ) ^ S.card * (1 - (S.card : ℝ) * (p' / 3)) * x ^ S.card := by
  have h := throughT_expansion_fin_three_gen p' (fun _ ↦ x)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem,
    Finset.mem_univ, Finset.sum_const, nsmul_eq_mul] at h
  rw [← h]; ring

private lemma multigraphConv_real_misses {n : ℕ} (μ ν : Measure (Multigraph n))
    (e : Fin 3 → EdgePair n) (S : Finset (Fin 3)) :
    (HypergraphM.multigraphConv μ ν).real {G | ∀ j ∈ S, G (e j) = 0} =
      μ.real {G | ∀ j ∈ S, G (e j) = 0} * ν.real {G | ∀ j ∈ S, G (e j) = 0} := by
  have hpre : (fun x : Multigraph n × Multigraph n ↦ x.1 + x.2) ⁻¹'
      {G : Multigraph n | ∀ j ∈ S, G (e j) = 0} =
      {G | ∀ j ∈ S, G (e j) = 0} ×ˢ {G | ∀ j ∈ S, G (e j) = 0} := by
    ext ⟨G₁, G₂⟩; simp [Nat.add_eq_zero_iff, forall_and]
  rw [HypergraphM.multigraphConv_def, measureReal_def,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hpre,
    Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]

private lemma hyperedgeTrialLaw_real_misses {n : ℕ} (p : I) {F : Finset (Fin n)} (hF : F.card = 3)
    {e : Fin 3 → EdgePair n} (he_inj : Function.Injective e) (S : Finset (Fin 3)) :
    (HypergraphM.hyperedgeTrialLaw p F).real {G | ∀ j ∈ S, G (e j) = 0} =
      1 - ((S.filter (fun j ↦ (e j).toFinset ⊆ F)).card : ℝ) * ((p : ℝ) / 3) := by
  classical
  have hpair (e' : EdgePair n) : (HypergraphM.pairTrialLaw p e').real
      {G | ∀ j ∈ S, G (e j) = 0} = 1 - (if e' ∈ S.image e then (p : ℝ) else 0) := by
    have h1 : Multigraph.singleEdge e' ∈ {G : Multigraph n | ∀ j ∈ S, G (e j) = 0} ↔
        e' ∉ S.image e := by simp [Multigraph.singleEdge_apply, eq_comm]
    rw [HypergraphM.pairTrialLaw_def, measureReal_def, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (measure_ne_top _ _)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2),
      ENNReal.toReal_ofReal p.2.1, Measure.dirac_apply_of_mem (fun _ _ ↦ rfl),
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    by_cases hm : e' ∈ S.image e <;> simp [h1, hm]
  rw [HypergraphM.hyperedgeTrialLaw_eq_avg_pairTrialLaw p (by omega : 2 ≤ F.card),
    measureReal_def, smul_apply, _root_.sum_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), HypergraphM.card_doubletons, hF]
  simp_rw [← measureReal_def, hpair, Finset.sum_sub_distrib, Finset.sum_const,
    HypergraphM.card_doubletons, hF, nsmul_eq_mul, mul_one, Finset.sum_ite_mem,
    Finset.sum_const, nsmul_eq_mul]
  rw [show (HypergraphM.doubletons F ∩ S.image e).card =
      (S.filter (fun j ↦ (e j).toFinset ⊆ F)).card by
    rw [← Finset.card_image_of_injective _ he_inj]; congr 1; ext e'
    simp only [Finset.mem_inter, HypergraphM.mem_doubletons, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨hF', j, hj, heq⟩ ↦ ⟨j, ⟨hj, heq ▸ hF'⟩, heq⟩,
      fun ⟨j, ⟨hj, hF'⟩, heq⟩ ↦ ⟨heq ▸ hF', j, hj, heq⟩⟩]; norm_num; ring

private lemma binomialMultigraph_real_misses_ofFinset_three {n : ℕ} (p : I)
    (E : Finset (Finset (Fin n))) (hE : ∀ F ∈ E, F.card = 3) (hE2 : ∀ F ∈ E, 2 ≤ F.card)
    {T : Finset (Fin n)} (hT : T.card = 3) {e : Fin 3 → EdgePair n}
    (he_inj : Function.Injective e) (he_sub : ∀ j : Fin 3, (e j).toFinset ⊆ T)
    (S : Finset (Fin 3)) :
    (HypergraphM.binomialMultigraph p (HypergraphM.ofFinset E hE2)).real
        {G | ∀ j ∈ S, G (e j) = 0} =
      (if T ∈ E then 1 - (S.card : ℝ) * ((p : ℝ) / 3) else 1) * (1 - (p : ℝ) / 3) ^
        (E ∩ S.biUnion (fun j ↦ threeHyperedgesAtPair n T (e j))).card := by
  classical
  have hTB : T ∉ S.biUnion (fun j ↦ threeHyperedgesAtPair n T (e j)) := by
    simp only [Finset.mem_biUnion, mem_threeHyperedgesAtPair]; rintro ⟨_, _, _, h, _⟩; exact h rfl
  induction E using Finset.induction with
  | empty =>
    rw [show HypergraphM.ofFinset (∅ : Finset (Finset (Fin n))) hE2 = HypergraphM.empty n by
        ext; simp, HypergraphM.binomialMultigraph_empty, measureReal_def,
      Measure.dirac_apply_of_mem (fun _ _ ↦ rfl : Multigraph.empty n ∈ _)]; simp
  | @insert F E hFE ih =>
    have hF3 := hE F (Finset.mem_insert_self _ _)
    have hE'2 : ∀ F' ∈ E, 2 ≤ F'.card := fun F' hF' ↦ hE2 F' (Finset.mem_insert_of_mem hF')
    have := HypergraphM.isProbabilityMeasure_hyperedgeTrialLaw p (by rw [hF3]; norm_num)
    rw [show HypergraphM.ofFinset (insert F E) hE2 =
        (HypergraphM.ofFinset E hE'2).cons F (by rw [hF3]; norm_num) by
        ext F'; simp [HypergraphM.ofFinset_edges, Finset.insert_val_of_notMem hFE],
      HypergraphM.binomialMultigraph_cons, multigraphConv_real_misses,
      hyperedgeTrialLaw_real_misses p hF3 he_inj S,
      ih (fun F' hF' ↦ hE F' (Finset.mem_insert_of_mem hF')) hE'2]
    by_cases hFT : F = T
    · subst hFT; simp [hFE, Finset.filter_true_of_mem fun j _ ↦ he_sub j,
        Finset.insert_inter_of_notMem hTB]
    · have hTmem : (T ∈ insert F E) ↔ T ∈ E := by simp [Ne.symm hFT]
      by_cases hFB : F ∈ S.biUnion (fun j ↦ threeHyperedgesAtPair n T (e j))
      · obtain ⟨j₀, hj₀, hF₀⟩ := Finset.mem_biUnion.mp hFB
        have hsub₀ := ((mem_threeHyperedgesAtPair n T (e j₀) F).mp hF₀).2.2
        have hfil : S.filter (fun j ↦ (e j).toFinset ⊆ F) = {j₀} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨_, hs⟩ ↦ by_contra fun hn ↦ hFT (eq_of_two_edgePairs_subset hT hF3
            (fun hc ↦ hn (he_inj hc)) (he_sub j) (he_sub j₀) hs hsub₀),
            fun h ↦ h ▸ ⟨hj₀, hsub₀⟩⟩
        simp only [hTmem]; rw [hfil, Finset.card_singleton, Nat.cast_one, one_mul,
          Finset.insert_inter_of_mem hFB,
          Finset.card_insert_of_notMem (fun h ↦ hFE (Finset.mem_inter.mp h).1), pow_succ']; ring
      · simp [hTmem, Finset.filter_eq_empty_iff.mpr fun j hj hs ↦ hFB (Finset.mem_biUnion.mpr
          ⟨j, hj, (mem_threeHyperedgesAtPair n T (e j) F).mpr ⟨hF3, hFT, hs⟩⟩),
          Finset.insert_inter_of_notMem hFB]

private lemma binomialMultigraph_real_hasTriangleAt_ie {n : ℕ} (p : I)
    (H : TauCeti.UniformHypergraph 3 (Fin n)) {T : Finset (Fin n)} (hT : T.card = 3)
    {e : Fin 3 → EdgePair n} (he_inj : Function.Injective e)
    (he_sub : ∀ j : Fin 3, (e j).toFinset ⊆ T) :
    (HypergraphM.binomialMultigraph p (UniformHypergraph.toHypergraphM (by norm_num) H)).real
        {G | G.HasTriangleAt T} =
      if T ∈ H.edges then
        ∑ S : Finset (Fin 3), (-1 : ℝ) ^ S.card * (1 - (S.card : ℝ) * ((p : ℝ) / 3)) *
          (1 - (p : ℝ) / 3) ^
            (H.edges ∩ S.biUnion (fun j ↦ threeHyperedgesAtPair n T (e j))).card
      else
        ∑ S : Finset (Fin 3), (-1 : ℝ) ^ S.card * (1 - (p : ℝ) / 3) ^
          (H.edges ∩ S.biUnion (fun j ↦ threeHyperedgesAtPair n T (e j))).card := by
  classical
  have he_surj : ∀ e' : EdgePair n, e'.toFinset ⊆ T → ∃ j : Fin 3, e j = e' := fun e' he' ↦ by
    have hdbl : HypergraphM.doubletons T = Finset.univ.image e := (Finset.eq_of_subset_of_card_le
      (fun _ h ↦ by rcases Finset.mem_image.mp h with ⟨j, _, rfl⟩; exact
        (HypergraphM.mem_doubletons T (e j)).mpr (he_sub j))
      (by rw [Finset.card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_fin,
        HypergraphM.card_doubletons, hT]; decide)).symm
    exact let ⟨j, _, hj⟩ := Finset.mem_image.mp (hdbl ▸ (HypergraphM.mem_doubletons T e').mpr he')
      ⟨j, hj⟩
  have htri_iff (G : Multigraph n) : G.HasTriangleAt T ↔ ∀ j : Fin 3, G (e j) ≠ 0 := by
    rw [Multigraph.hasTriangleAt_def]
    refine ⟨fun ⟨_, hG⟩ j h0 ↦ ?_, fun hG ↦ ⟨hT, fun u hu v hv huv ↦ ?_⟩⟩
    · obtain ⟨u, v, huv, hto⟩ := Finset.card_eq_two.mp (e j).card_toFinset
      have h1 := hG u (he_sub j (by simp [hto])) v (he_sub j (by simp [hto])) huv
      rw [← EdgePair.toFinset_injective (by simp [hto] :
        (e j).toFinset = (EdgePair.mk' huv).toFinset)] at h1; omega
    · obtain ⟨j, hj⟩ := he_surj (EdgePair.mk' huv) (by simp [Finset.insert_subset_iff, hu, hv])
      have := hG j; rw [hj] at this; omega
  have hpt (G : Multigraph n) :
      ({G' : Multigraph n | G'.HasTriangleAt T}).indicator (1 : Multigraph n → ℝ) G =
        ∑ S : Finset (Fin 3), (-1 : ℝ) ^ S.card *
          ({G' : Multigraph n | ∀ j ∈ S, G' (e j) = 0}).indicator (1 : Multigraph n → ℝ) G := by
    have h0 := throughT_expansion_fin_three_gen 0 (fun j ↦ if G (e j) = 0 then (1 : ℝ) else 0)
    simp only [mul_zero, sub_zero, one_mul, mul_one, zero_div, zero_mul, add_zero] at h0
    rw [show ({G' : Multigraph n | G'.HasTriangleAt T}).indicator (1 : Multigraph n → ℝ) G =
        ∏ j : Fin 3, (1 - if G (e j) = 0 then (1 : ℝ) else 0) from by
      simp_rw [show ∀ j : Fin 3, (1 - if G (e j) = 0 then (1 : ℝ) else 0) =
          if G (e j) ≠ 0 then 1 else 0 from fun j ↦ by by_cases h : G (e j) = 0 <;> simp [h],
        Finset.prod_boole, Finset.mem_univ, true_implies, ← htri_iff G]
      simp [Set.indicator_apply], h0]; refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [Finset.prod_boole, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    by_cases hS : ∀ j ∈ S, G (e j) = 0 <;> simp [hS]
  let μ := HypergraphM.binomialMultigraph p (UniformHypergraph.toHypergraphM (by norm_num) H)
  have hE2 : ∀ F ∈ H.edges, 2 ≤ F.card := fun F hF ↦ by rw [H.edge_card F hF]; norm_num
  have hmiss (S : Finset (Fin 3)) : μ.real {G | ∀ j ∈ S, G (e j) = 0} =
      (if T ∈ H.edges then 1 - (S.card : ℝ) * ((p : ℝ) / 3) else 1) * (1 - (p : ℝ) / 3) ^
        (H.edges ∩ S.biUnion (fun j ↦ threeHyperedgesAtPair n T (e j))).card := by
    dsimp [μ]; rw [show UniformHypergraph.toHypergraphM (by norm_num) H =
      HypergraphM.ofFinset H.edges hE2 by ext; simp [UniformHypergraph.toHypergraphM_def]]
    exact binomialMultigraph_real_misses_ofFinset_three p _ H.edge_card hE2 hT he_inj he_sub S
  have hsum : ∫ G, ∑ S : Finset (Fin 3), (-1 : ℝ) ^ S.card *
      ({G' : Multigraph n | ∀ j ∈ S, G' (e j) = 0}).indicator (1 : Multigraph n → ℝ) G ∂μ =
      ∑ S : Finset (Fin 3), ∫ G, (-1 : ℝ) ^ S.card * ({G' : Multigraph n |
        ∀ j ∈ S, G' (e j) = 0}).indicator (1 : Multigraph n → ℝ) G ∂μ :=
    integral_finsetSum _ fun _ _ ↦
      ((integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete).const_mul _
  rw [← integral_indicator_one MeasurableSet.of_discrete,
    integral_congr_ae (ae_of_all _ hpt), hsum]
  simp_rw [integral_const_mul, integral_indicator_one MeasurableSet.of_discrete, hmiss]
  split_ifs <;> exact Finset.sum_congr rfl fun S _ ↦ by ring

/-- **Deterministic single-triplet probability (`3`-uniform hypergraph)**: for any
`H : TauCeti.UniformHypergraph 3 (Fin n)`, fixed `T : Finset (Fin n)` with `T.card = 3`, and
enumeration `e : Fin 3 → EdgePair n` of the doubletons of `T`, the triangle probability
`(binomialMultigraph p (UniformHypergraph.toHypergraphM _ H)).real {G | G.HasTriangleAt T}` is
determined explicitly by `1_{T ∈ H.edges}` and the three pair-extension counts
`w j = (H.edges.filter (fun F ↦ F ≠ T ∧ (e j).toFinset ⊆ F)).card`. -/
theorem HypergraphM.binomialMultigraph_real_hasTriangleAt_uniformHypergraph_three {n : ℕ}
    (p : I) (H : TauCeti.UniformHypergraph 3 (Fin n)) {T : Finset (Fin n)} (hT : T.card = 3)
    {e : Fin 3 → EdgePair n} (he_inj : Function.Injective e)
    (he_sub : ∀ j : Fin 3, (e j).toFinset ⊆ T) :
    let w : Fin 3 → ℕ := fun j ↦ (H.edges.filter (fun F ↦ F ≠ T ∧ (e j).toFinset ⊆ F)).card
    let b : Fin 3 → ℝ := fun j ↦
      (ProbabilityTheory.binomial (w j) (probDivChooseTwo p 3)).real (Set.Ici 1)
    (HypergraphM.binomialMultigraph p (UniformHypergraph.toHypergraphM (by norm_num) H)).real
        {G | G.HasTriangleAt T} =
      if T ∈ H.edges then (1 - (p : ℝ)) * (∏ j : Fin 3, b j) +
          ((p : ℝ) / 3) * ∑ j : Fin 3, ∏ k ∈ Finset.univ.erase j, b k
      else ∏ j : Fin 3, b j := by
  classical
  have hw_sum (S : Finset (Fin 3)) :
      (H.edges ∩ S.biUnion (fun j ↦ threeHyperedgesAtPair n T (e j))).card =
        ∑ j ∈ S, (H.edges.filter (fun F ↦ F ≠ T ∧ (e j).toFinset ⊆ F)).card := by
    rw [Finset.inter_biUnion, Finset.card_biUnion fun i _ j _ hij ↦
      (disjoint_threeHyperedgesAtPair hT he_inj he_sub hij).mono
        Finset.inter_subset_right Finset.inter_subset_right]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg Finset.card ?_
    ext F; simp only [Finset.mem_inter, mem_threeHyperedgesAtPair, Finset.mem_filter]
    exact ⟨fun ⟨hF, _, h⟩ ↦ ⟨hF, h⟩, fun ⟨hF, h⟩ ↦ ⟨hF, H.edge_card F hF, h⟩⟩
  have hbin (j : Fin 3) : (ProbabilityTheory.binomial (H.edges.filter
      (fun F ↦ F ≠ T ∧ (e j).toFinset ⊆ F)).card (probDivChooseTwo p 3)).real (Set.Ici 1) =
        1 - (1 - (p : ℝ) / 3) ^
          (H.edges.filter (fun F ↦ F ≠ T ∧ (e j).toFinset ⊆ F)).card := by
    rw [show Set.Ici (1 : ℕ) = ({0} : Set ℕ)ᶜ by ext k; simp; omega,
      probReal_compl_eq_one_sub (measurableSet_singleton 0),
      ProbabilityTheory.binomial_real_singleton, coe_probDivChooseTwo_three]; simp
  rw [binomialMultigraph_real_hasTriangleAt_ie p H hT he_inj he_sub]; simp_rw [hw_sum, hbin]
  split_ifs
  · exact ((throughT_expansion_fin_three_gen (p : ℝ) fun j ↦ (1 - (p : ℝ) / 3) ^ _).trans
      (Finset.sum_congr rfl fun S _ ↦ by rw [Finset.prod_pow_eq_pow_sum])).symm
  · have h := throughT_expansion_fin_three_gen 0
      (fun j ↦ (1 - (p : ℝ) / 3) ^ (H.edges.filter (fun F ↦ F ≠ T ∧ (e j).toFinset ⊆ F)).card)
    simp only [mul_zero, sub_zero, one_mul, mul_one, zero_div, zero_mul, add_zero] at h
    exact (h.trans (Finset.sum_congr rfl fun S _ ↦ by rw [Finset.prod_pow_eq_pow_sum])).symm

/-! ### 3. Section 7.1: Expected triangles -/

/-- Single-triplet triangle probability in `G(n, p; ℍ_{n,q;3})`. -/
theorem HypergraphM.binomialRandomHypergraphMultigraph_real_hasTriangleAt_three (n : ℕ)
    (p q : I) {T : Finset (Fin n)} (hT : T.card = 3) :
    (HypergraphM.binomialRandomHypergraphMultigraph n 3 (by norm_num) p q).real
        {G | G.HasTriangleAt T} =
      (1 - (p : ℝ) * (q : ℝ)) *
          ((ProbabilityTheory.binomial (n - 3) (pqDivThreeProb p q)).real (Set.Ici 1)) ^ 3 +
        (p : ℝ) * (q : ℝ) *
          ((ProbabilityTheory.binomial (n - 3) (pqDivThreeProb p q)).real (Set.Ici 1)) ^ 2 := by
  obtain ⟨e, he_inj, he_sub⟩ := exists_edgePairs_of_card_three hT
  let H : TauCeti.UniformHypergraph 3 (Fin n) :=
    uniformHypergraphOfSubset ((Finset.univ : Finset (Fin n)).powersetCard 3) Finset.Subset.rfl
  have hTH : T ∈ H.edges := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩
  rw [HypergraphM.binomialRandomHypergraphMultigraph_eq_binomialMultigraph_mul,
    show HypergraphM.completeUniform n 3 (by norm_num) =
      UniformHypergraph.toHypergraphM (by norm_num) H from rfl,
    HypergraphM.binomialMultigraph_real_hasTriangleAt_uniformHypergraph_three (p * q) H hT
      he_inj he_sub, ite_eq_left_iff.mpr fun h ↦ (h hTH).elim]
  have hw (j : Fin 3) : (H.edges.filter (fun F ↦ F ≠ T ∧ (e j).toFinset ⊆ F)).card = n - 3 :=
    card_threeHyperedgesAtPair hT (he_sub j)
  simp_rw [hw, ← pqDivThreeProb_def]
  simp [Finset.prod_const, Finset.card_erase_of_mem]; ring

private lemma sum_weighted_hasTriangleAt_three_split {n : ℕ} (p : I)
    (wH : TauCeti.UniformHypergraph 3 (Fin n) → ℝ) {T : Finset (Fin n)} (hT : T.card = 3)
    {e : Fin 3 → EdgePair n} (he_inj : Function.Injective e)
    (he_sub : ∀ j : Fin 3, (e j).toFinset ⊆ T) :
    (∑ H ∈ Finset.univ.filter (fun H : TauCeti.UniformHypergraph 3 (Fin n) ↦ T ∈ H.edges),
        wH H * (HypergraphM.binomialMultigraph p (UniformHypergraph.toHypergraphM
          (by norm_num) H)).real {G | G.HasTriangleAt T} =
      ∑ S : Finset (Fin 3), (-1 : ℝ) ^ S.card * (1 - (S.card : ℝ) * ((p : ℝ) / 3)) *
        ∑ H ∈ Finset.univ.filter (fun H : TauCeti.UniformHypergraph 3 (Fin n) ↦ T ∈ H.edges),
          wH H * (1 - (p : ℝ) / 3) ^
            (H.edges ∩ S.biUnion (fun j ↦ threeHyperedgesAtPair n T (e j))).card) ∧
    (∑ H ∈ Finset.univ.filter (fun H : TauCeti.UniformHypergraph 3 (Fin n) ↦ T ∉ H.edges),
        wH H * (HypergraphM.binomialMultigraph p (UniformHypergraph.toHypergraphM
          (by norm_num) H)).real {G | G.HasTriangleAt T} =
      ∑ S : Finset (Fin 3), (-1 : ℝ) ^ S.card *
        ∑ H ∈ Finset.univ.filter (fun H : TauCeti.UniformHypergraph 3 (Fin n) ↦ T ∉ H.edges),
          wH H * (1 - (p : ℝ) / 3) ^
            (H.edges ∩ S.biUnion (fun j ↦ threeHyperedgesAtPair n T (e j))).card) := by
  classical
  refine ⟨?_, ?_⟩ <;> [rw [Finset.sum_congr rfl fun H hH ↦ by
      rw [binomialMultigraph_real_hasTriangleAt_ie p H hT he_inj he_sub,
        ite_eq_left_iff.mpr fun hc ↦ (hc (Finset.mem_filter.mp hH).2).elim, Finset.mul_sum]];
    rw [Finset.sum_congr rfl fun H hH ↦ by
      rw [binomialMultigraph_real_hasTriangleAt_ie p H hT he_inj he_sub,
        ite_eq_right_iff.mpr fun hc ↦ ((Finset.mem_filter.mp hH).2 hc).elim, Finset.mul_sum]]] <;>
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun S _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma sum_powerset_mul_pow_card_inter {α : Type*} [DecidableEq α]
    (U₀ B : Finset α) (hB : B ⊆ U₀) (q r : ℝ) :
    ∑ E ∈ U₀.powerset, q ^ E.card * (1 - q) ^ (U₀.card - E.card) * r ^ (E ∩ B).card =
      (1 - q + q * r) ^ B.card := by
  have hlhs : ∏ x ∈ U₀, (q * (if x ∈ B then r else 1) + (1 - q)) = (1 - q + q * r) ^ B.card := by
    rw [← Finset.prod_sdiff hB,
      Finset.prod_eq_one (fun x hx ↦ by simp [(Finset.mem_sdiff.mp hx).2]), one_mul]
    exact (Finset.prod_congr rfl fun x hx ↦ by simp only [hx, ↓reduceIte]; ring).trans
      (Finset.prod_const _)
  have hrhs : ∑ E ∈ U₀.powerset, (∏ x ∈ E, q * (if x ∈ B then r else 1)) *
      (∏ _ ∈ U₀ \ E, (1 - q)) =
      ∑ E ∈ U₀.powerset, q ^ E.card * (1 - q) ^ (U₀.card - E.card) * r ^ (E ∩ B).card :=
    Finset.sum_congr rfl fun E hE ↦ by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite_mem, Finset.prod_const,
        Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hE)]; ring
  exact hrhs.symm.trans ((Finset.prod_add _ _ U₀).symm.trans hlhs)

private lemma cond_bind_real_apply {n : ℕ} (p q : I)
    (P : TauCeti.UniformHypergraph 3 (Fin n) → Prop) [DecidablePred P]
    (hP : (TauCeti.UniformHypergraph.binomialRandomMeasure 3 (Fin n) q).real {H | P H} ≠ 0)
    (Q : Set (Multigraph n)) :
    ((ProbabilityTheory.cond (TauCeti.UniformHypergraph.binomialRandomMeasure 3 (Fin n) q)
        {H | P H}).bind (fun H ↦ HypergraphM.binomialMultigraph p (UniformHypergraph.toHypergraphM
          (by norm_num) H))).real Q =
      ((TauCeti.UniformHypergraph.binomialRandomMeasure 3 (Fin n) q).real {H | P H})⁻¹ *
        ∑ H ∈ Finset.univ.filter P,
          (TauCeti.UniformHypergraph.binomialRandomMeasure 3 (Fin n) q).real {H} *
            (HypergraphM.binomialMultigraph p (UniformHypergraph.toHypergraphM
              (by norm_num) H)).real Q := by
  classical
  have := ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (fun h0 ↦ hP (by rw [measureReal_def, h0, ENNReal.toReal_zero])) (measure_ne_top _ _)
  rw [measureReal_def, Measure.bind_apply MeasurableSet.of_discrete
      Measurable.of_discrete.aemeasurable, lintegral_fintype,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ P,
    Finset.sum_eq_zero (s := Finset.univ.filter fun H ↦ ¬ P H) fun H hH ↦ by
      rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
        Set.inter_singleton_eq_empty.mpr (Finset.mem_filter.mp hH).2]; simp,
    add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun H hH ↦ ?_
  rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
    Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr (Finset.mem_filter.mp hH).2),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp_rw [← measureReal_def]; ring

private lemma sum_binomialRandomMeasure_hasTriangleAt_three_split {n : ℕ} (p q : I)
    {T : Finset (Fin n)} (hT : T.card = 3) :
    (∑ H ∈ Finset.univ.filter (fun H : TauCeti.UniformHypergraph 3 (Fin n) ↦ T ∈ H.edges),
        (TauCeti.UniformHypergraph.binomialRandomMeasure 3 (Fin n) q).real {H} *
          (HypergraphM.binomialMultigraph p
            (UniformHypergraph.toHypergraphM (by norm_num) H)).real {G | G.HasTriangleAt T} =
      (q : ℝ) * ((1 - (p : ℝ)) *
          ((ProbabilityTheory.binomial (n - 3) (pqDivThreeProb p q)).real (Set.Ici 1)) ^ 3 +
        (p : ℝ) *
          ((ProbabilityTheory.binomial (n - 3) (pqDivThreeProb p q)).real (Set.Ici 1)) ^ 2)) ∧
    (∑ H ∈ Finset.univ.filter (fun H : TauCeti.UniformHypergraph 3 (Fin n) ↦ T ∉ H.edges),
        (TauCeti.UniformHypergraph.binomialRandomMeasure 3 (Fin n) q).real {H} *
          (HypergraphM.binomialMultigraph p
            (UniformHypergraph.toHypergraphM (by norm_num) H)).real {G | G.HasTriangleAt T} =
      (1 - (q : ℝ)) *
        ((ProbabilityTheory.binomial (n - 3) (pqDivThreeProb p q)).real (Set.Ici 1)) ^ 3) := by
  classical
  obtain ⟨e, he_inj, he_sub⟩ := exists_edgePairs_of_card_three hT
  let U := (Finset.univ : Finset (Fin n)).powersetCard 3; let U' := U.erase T
  have hTU : T ∈ U := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩
  have hU'card : U'.card + 1 = n.choose 3 := by
    have hU : U.card = n.choose 3 := by simp [U]
    rw [Finset.card_erase_of_mem hTU, hU]; have := hU ▸ Finset.card_pos.mpr ⟨T, hTU⟩; omega
  have hsum_U' (c : ℕ) (hc : c ≤ 1) (B : Finset (Finset (Fin n))) (hB : B ⊆ U') :
      ∑ E ∈ U'.powerset, (q : ℝ) ^ (E.card + c) * (1 - (q : ℝ)) ^ (n.choose 3 - (E.card + c)) *
          (1 - (p : ℝ) / 3) ^ (E ∩ B).card =
        (q : ℝ) ^ c * (1 - (q : ℝ)) ^ (1 - c) * (1 - (p : ℝ) * (q : ℝ) / 3) ^ B.card := by
    rw [show 1 - (p : ℝ) * (q : ℝ) / 3 = 1 - (q : ℝ) + (q : ℝ) * (1 - (p : ℝ) / 3) by ring,
      ← sum_powerset_mul_pow_card_inter U' B hB, Finset.mul_sum]
    refine Finset.sum_congr rfl fun E hE ↦ ?_
    have := Finset.card_le_card (Finset.mem_powerset.mp hE)
    rw [show n.choose 3 - (E.card + c) = (U'.card - E.card) + (1 - c) by omega,
      pow_add, pow_add]; ring
  have h_not (S : Finset (Fin 3)) :
      ∑ H ∈ Finset.univ.filter (fun H : TauCeti.UniformHypergraph 3 (Fin n) ↦ T ∉ H.edges),
          (TauCeti.UniformHypergraph.binomialRandomMeasure 3 (Fin n) q).real {H} *
            (1 - (p : ℝ) / 3) ^
              (H.edges ∩ S.biUnion (fun j ↦ threeHyperedgesAtPair n T (e j))).card =
        (1 - (q : ℝ)) * (1 - (p : ℝ) * (q : ℝ) / 3) ^ (S.card * (n - 3)) := by
    simp_rw [TauCeti.UniformHypergraph.binomialRandomMeasure_real_singleton, Fintype.card_fin]
    rw [sum_hypergraph_notMem T fun E ↦ (q : ℝ) ^ E.card * (1 - (q : ℝ)) ^ (n.choose 3 - E.card) *
        (1 - (p : ℝ) / 3) ^ (E ∩ S.biUnion (fun j ↦ threeHyperedgesAtPair n T (e j))).card]
    simpa [card_biUnion_threeHyperedges hT he_inj he_sub S] using
      hsum_U' 0 (by omega) _ (biUnion_threeHyperedges_subset e S)
  have h_mem (S : Finset (Fin 3)) :
      ∑ H ∈ Finset.univ.filter (fun H : TauCeti.UniformHypergraph 3 (Fin n) ↦ T ∈ H.edges),
          (TauCeti.UniformHypergraph.binomialRandomMeasure 3 (Fin n) q).real {H} *
            (1 - (p : ℝ) / 3) ^
              (H.edges ∩ S.biUnion (fun j ↦ threeHyperedgesAtPair n T (e j))).card =
        (q : ℝ) * (1 - (p : ℝ) * (q : ℝ) / 3) ^ (S.card * (n - 3)) := by
    simp_rw [TauCeti.UniformHypergraph.binomialRandomMeasure_real_singleton, Fintype.card_fin]
    rw [sum_hypergraph_mem_card_inter hT
        (fun h ↦ Finset.notMem_erase T U (biUnion_threeHyperedges_subset e S h))
        fun c k ↦ (q : ℝ) ^ c * (1 - (q : ℝ)) ^ (n.choose 3 - c) * (1 - (p : ℝ) / 3) ^ k]
    simpa [card_biUnion_threeHyperedges hT he_inj he_sub S] using
      hsum_U' 1 (by omega) _ (biUnion_threeHyperedges_subset e S)
  have hb_eq : (ProbabilityTheory.binomial (n - 3) (pqDivThreeProb p q)).real (Set.Ici 1) =
      1 - (1 - (p : ℝ) * (q : ℝ) / 3) ^ (n - 3) := by
    rw [show Set.Ici (1 : ℕ) = ({0} : Set ℕ)ᶜ by ext k; simp; omega,
      probReal_compl_eq_one_sub (measurableSet_singleton 0),
      ProbabilityTheory.binomial_real_singleton, coe_pqDivThreeProb]; simp
  have hsplit := sum_weighted_hasTriangleAt_three_split p
    (fun H ↦ (TauCeti.UniformHypergraph.binomialRandomMeasure 3 (Fin n) q).real {H})
    hT he_inj he_sub
  refine ⟨?_, ?_⟩
  · rw [hsplit.1]; simp_rw [h_mem, mul_comm _ (n - 3), pow_mul, mul_left_comm _ (q : ℝ),
      ← Finset.mul_sum, hb_eq, ← throughT_expansion_const (p : ℝ) _]
  · rw [hsplit.2]; simp_rw [h_not, mul_comm _ (n - 3), pow_mul, mul_left_comm _ (1 - (q : ℝ)),
      ← Finset.mul_sum, hb_eq]
    have h0 := throughT_expansion_const 0 ((1 - (p : ℝ) * (q : ℝ) / 3) ^ (n - 3))
    simp only [mul_zero, sub_zero, one_mul, mul_one, zero_mul, add_zero, zero_div] at h0
    rw [← h0]

/-- Conditional triangle probability given `T ∈ H.edges` under
`TauCeti.UniformHypergraph.binomialRandomMeasure 3 (Fin n) q` (`0 < q`): equals
`(1 - p) * Pr(Bin(n - 3, pq/3) ≥ 1) ^ 3 + p * Pr(Bin(n - 3, pq/3) ≥ 1) ^ 2`. -/
theorem cond_mem_binomialRandomHypergraphMultigraph_real_hasTriangleAt_three
    {n : ℕ} (p q : I) (hq : 0 < (q : ℝ)) {T : Finset (Fin n)} (hT : T.card = 3) :
    ((ProbabilityTheory.cond (TauCeti.UniformHypergraph.binomialRandomMeasure 3 (Fin n) q)
        {H | T ∈ H.edges}).bind (fun H ↦ HypergraphM.binomialMultigraph p
          (UniformHypergraph.toHypergraphM (by norm_num) H))).real {G | G.HasTriangleAt T} =
      (1 - (p : ℝ)) *
          ((ProbabilityTheory.binomial (n - 3) (pqDivThreeProb p q)).real (Set.Ici 1)) ^ 3 +
        (p : ℝ) *
          ((ProbabilityTheory.binomial (n - 3) (pqDivThreeProb p q)).real (Set.Ici 1)) ^ 2 := by
  classical
  have hmem := TauCeti.UniformHypergraph.binomialRandomMeasure_real_mem_edge (V := Fin n) q hT
  rw [cond_bind_real_apply p q _ (by rw [hmem]; exact hq.ne'), hmem,
    (sum_binomialRandomMeasure_hasTriangleAt_three_split p q hT).1, inv_mul_cancel_left₀ hq.ne']

/-- Conditional triangle probability given `T ∉ H.edges` under
`TauCeti.UniformHypergraph.binomialRandomMeasure 3 (Fin n) q` (`q < 1`): equals
`Pr(Bin(n - 3, pq/3) ≥ 1) ^ 3`. -/
theorem cond_notMem_binomialRandomHypergraphMultigraph_real_hasTriangleAt_three
    {n : ℕ} (p q : I) (hq : (q : ℝ) < 1) {T : Finset (Fin n)} (hT : T.card = 3) :
    ((ProbabilityTheory.cond (TauCeti.UniformHypergraph.binomialRandomMeasure 3 (Fin n) q)
        {H | T ∉ H.edges}).bind (fun H ↦ HypergraphM.binomialMultigraph p
          (UniformHypergraph.toHypergraphM (by norm_num) H))).real {G | G.HasTriangleAt T} =
      ((ProbabilityTheory.binomial (n - 3) (pqDivThreeProb p q)).real (Set.Ici 1)) ^ 3 := by
  classical
  have hmem : (TauCeti.UniformHypergraph.binomialRandomMeasure 3 (Fin n) q).real
      {H | T ∉ H.edges} = 1 - (q : ℝ) := by
    change (TauCeti.UniformHypergraph.binomialRandomMeasure 3 (Fin n) q).real
      {H | T ∈ H.edges}ᶜ = 1 - (q : ℝ)
    rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete,
      TauCeti.UniformHypergraph.binomialRandomMeasure_real_mem_edge (V := Fin n) q hT]
  have hne : (1 - (q : ℝ)) ≠ 0 := sub_ne_zero.mpr hq.ne'
  rw [cond_bind_real_apply p q _ (by rw [hmem]; exact hne), hmem,
    (sum_binomialRandomMeasure_hasTriangleAt_three_split p q hT).2, inv_mul_cancel_left₀ hne]

private lemma integral_triangleCount_eq_choose_mul {n : ℕ} (μ : Measure (Multigraph n))
    [IsFiniteMeasure μ] (c : ℝ)
    (hc : ∀ T : Finset (Fin n), T.card = 3 → μ.real {G | G.HasTriangleAt T} = c) :
    ∫ G, (G.triangleCount : ℝ) ∂μ = (n.choose 3 : ℝ) * c := by
  classical
  have hsum : ∫ G, ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard 3,
      ({G' : Multigraph n | G'.HasTriangleAt T}).indicator (1 : Multigraph n → ℝ) G ∂μ =
      ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard 3,
        ∫ G, ({G' : Multigraph n | G'.HasTriangleAt T}).indicator (1 : Multigraph n → ℝ) G ∂μ :=
    integral_finsetSum _ fun _ _ ↦ (integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete
  rw [show (fun G : Multigraph n ↦ (G.triangleCount : ℝ)) = fun G ↦
      ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard 3,
        ({G' : Multigraph n | G'.HasTriangleAt T}).indicator (1 : Multigraph n → ℝ) G by
      funext G; rw [Multigraph.triangleCount_def, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun T _ ↦ by by_cases hG : G.HasTriangleAt T <;> simp [hG],
    hsum, Finset.sum_congr rfl fun T hT ↦ by rw [integral_indicator_one
      MeasurableSet.of_discrete, hc T (Finset.mem_powersetCard.mp hT).2], Finset.sum_const,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Expected number of triangles in `G(n, p; ℍ_{n,q;3})`:
$$\binom{n}{3}\left\{(1 - pq)\Pr\left(\mathrm{Bin}\left(n - 3, \frac{pq}{3}\right) \ge 1\right)^3
  + pq \Pr\left(\mathrm{Bin}\left(n - 3, \frac{pq}{3}\right) \ge 1\right)^2\right\}.$$ -/
theorem expected_triangleCount_binomialRandomHypergraph_three (n : ℕ) (p q : I) :
    ∫ G, (G.triangleCount : ℝ) ∂(HypergraphM.binomialRandomHypergraphMultigraph n 3
        (by norm_num) p q) =
      (n.choose 3 : ℝ) *
        ((1 - (p : ℝ) * (q : ℝ)) *
            ((ProbabilityTheory.binomial (n - 3) (pqDivThreeProb p q)).real (Set.Ici 1)) ^ 3 +
          (p : ℝ) * (q : ℝ) *
            ((ProbabilityTheory.binomial (n - 3) (pqDivThreeProb p q)).real (Set.Ici 1)) ^ 2) :=
  integral_triangleCount_eq_choose_mul _ _ fun _ hT ↦
    HypergraphM.binomialRandomHypergraphMultigraph_real_hasTriangleAt_three n p q hT

/-- Expected number of triangles in `G(n, p; binom([n], 3))` (the `q = 1` specialization of
`expected_triangleCount_binomialRandomHypergraph_three`). -/
theorem expected_triangleCount_completeUniform_three (n : ℕ) (p : I) :
    ∫ G, (G.triangleCount : ℝ) ∂(HypergraphM.binomialMultigraph p
        (HypergraphM.completeUniform n 3 (by norm_num))) =
      (n.choose 3 : ℝ) * ((1 - (p : ℝ)) *
          ((ProbabilityTheory.binomial (n - 3) (probDivChooseTwo p 3)).real (Set.Ici 1)) ^ 3 +
        (p : ℝ) * ((ProbabilityTheory.binomial (n - 3)
          (probDivChooseTwo p 3)).real (Set.Ici 1)) ^ 2) := by
  simpa [HypergraphM.binomialRandomHypergraphMultigraph_eq_binomialMultigraph_mul,
    pqDivThreeProb_def] using expected_triangleCount_binomialRandomHypergraph_three n p 1

/-- First-moment zero-limit corollary (`p n * q n ≪ 1 / n ^ 2`): `E[triangleCount] → 0`. -/
theorem tendsto_expected_triangleCount_binomialRandomHypergraph_three_zero (p q : ℕ → I)
    (hsmall : AsymptoticallyMuchSmaller (fun n ↦ (p n : ℝ) * (q n : ℝ))
      (fun n ↦ 1 / (n : ℝ) ^ 2)) :
    Tendsto (fun n ↦ ∫ G, (G.triangleCount : ℝ) ∂(HypergraphM.binomialRandomHypergraphMultigraph n 3
      (by norm_num) (p n) (q n))) atTop (𝓝 0) := by
  let pq : ℕ → ℝ := fun n ↦ (p n : ℝ) * (q n : ℝ)
  have hpq0 : ∀ n, 0 ≤ pq n := fun n ↦ mul_nonneg (p n).2.1 (q n).2.1
  have hpq1 : ∀ n, pq n ≤ 1 := fun n ↦ (mul_le_of_le_one_left (q n).2.1 (p n).2.2).trans (q n).2.2
  have hn2_pq : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * pq n) atTop (𝓝 0) :=
    (ProbabilityTheory.asymptoticallyMuchSmaller_iff.mp hsmall).2.congr
      fun n ↦ by dsimp only [pq]; rw [one_div, div_inv_eq_mul, mul_comm]
  have hn_pq : Tendsto (fun n : ℕ ↦ (n : ℝ) * pq n) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg n) (hpq0 n))
      ((eventually_ge_atTop (1 : ℕ)).mono fun n hn1 ↦ mul_le_mul_of_nonneg_right
        (le_self_pow₀ (by exact_mod_cast hn1) (by norm_num)) (hpq0 n)) hn2_pq
  refine squeeze_zero (fun n ↦ integral_nonneg fun G ↦ Nat.cast_nonneg G.triangleCount)
    (fun n ↦ ?_) (by simpa using (hn2_pq.pow 3).add ((hn2_pq.pow 2).mul hn_pq))
  rw [expected_triangleCount_binomialRandomHypergraph_three]
  let b : ℝ := (ProbabilityTheory.binomial (n - 3) (pqDivThreeProb (p n) (q n))).real (Set.Ici 1)
  have hb0 : 0 ≤ b := measureReal_nonneg
  have hb_le : b ≤ (n : ℝ) * pq n := by
    dsimp only [b]; rw [show Set.Ici (1 : ℕ) = ({0} : Set ℕ)ᶜ by ext k; simp; omega,
      probReal_compl_eq_one_sub (measurableSet_singleton 0),
      ProbabilityTheory.binomial_real_singleton, coe_pqDivThreeProb]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, tsub_zero, one_mul]
    change 1 - (1 - pq n / 3) ^ (n - 3) ≤ (n : ℝ) * pq n
    linarith [show 1 - ((n - 3 : ℕ) : ℝ) * (pq n / 3) ≤ (1 - pq n / 3) ^ (n - 3) from by
        simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -(pq n / 3))
          (by linarith [hpq1 n]) (n - 3),
      mul_le_mul (Nat.cast_le.mpr (Nat.sub_le n 3) : ((n - 3 : ℕ) : ℝ) ≤ n)
        (by linarith [hpq0 n] : pq n / 3 ≤ pq n) (by linarith [hpq0 n]) (Nat.cast_nonneg n)]
  have hch_le : (n.choose 3 : ℝ) ≤ (n : ℝ) ^ 3 := by
    rw [← Nat.cast_pow]
    exact Nat.cast_le.mpr <| (Nat.le_mul_of_pos_left _ (Nat.factorial_pos 3)).trans <|
      (Nat.descFactorial_eq_factorial_mul_choose n 3).symm.le.trans <| by
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero]
        exact (Nat.mul_le_mul (Nat.sub_le n 2) (Nat.mul_le_mul (Nat.sub_le n 1) le_rfl)).trans_eq
          (show n * (n * n) = n ^ 3 by ring)
  exact (mul_le_mul hch_le (add_le_add (mul_le_mul (sub_le_self 1 (hpq0 n))
      (pow_le_pow_left₀ hb0 hb_le 3) (pow_nonneg hb0 3) zero_le_one)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hb_le 2) (hpq0 n)))
    (add_nonneg (mul_nonneg (sub_nonneg.mpr (hpq1 n)) (pow_nonneg hb0 3))
      (mul_nonneg (hpq0 n) (pow_nonneg hb0 2))) (by positivity)).trans_eq (by ring)

/-- First-moment zero-limit corollary for triangle containment (`p n * q n ≪ 1 / n ^ 2`). -/
theorem tendsto_binomialRandomHypergraph_three_hasTriangle_zero (p q : ℕ → I)
    (hsmall : AsymptoticallyMuchSmaller (fun n ↦ (p n : ℝ) * (q n : ℝ))
      (fun n ↦ 1 / (n : ℝ) ^ 2)) :
    Tendsto (fun n ↦ (HypergraphM.binomialRandomHypergraphMultigraph n 3 (by norm_num)
      (p n) (q n)).real {G | 1 ≤ G.triangleCount}) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (tendsto_expected_triangleCount_binomialRandomHypergraph_three_zero p q hsmall)
  rw [← integral_indicator_one MeasurableSet.of_discrete]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete)
    (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (n.choose 3 : ℝ)
      (ae_of_all _ fun (G : Multigraph n) ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Multigraph.triangleCount_def]
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp))) fun G ↦ by
    by_cases hG : 1 ≤ G.triangleCount
    · rw [Set.indicator_of_mem hG, Pi.one_apply]; exact Nat.one_le_cast.mpr hG
    · rw [Set.indicator_of_notMem hG]; exact Nat.cast_nonneg _

/-! ### 4. Section 7.2: Repaired `\label{thm:triangle_rand2}` and counterexample -/

private lemma uniformLaw_real_singleton {n k m : ℕ} (H : TauCeti.UniformHypergraph k (Fin n)) :
    (UniformHypergraph.uniformLaw n k m).real {H} =
      if H.edges.card = m then ((n.choose k).choose m : ℝ)⁻¹ else 0 := by
  classical
  let s : Finset (TauCeti.UniformHypergraph k (Fin n)) := Finset.univ.filter (·.edges.card = m)
  have hscard : s.card = (n.choose k).choose m := by
    rw [← show ((Finset.univ : Finset (Fin n)).powersetCard k).card = n.choose k by simp,
      ← Finset.card_powersetCard m ((Finset.univ : Finset (Fin n)).powersetCard k)]
    exact Finset.card_bij (fun H' _ ↦ H'.edges) (fun H' hH' ↦ Finset.mem_powersetCard.mpr
        ⟨H'.edges_subset_powersetCard, (Finset.mem_filter.mp hH').2⟩)
      (fun _ _ _ _ h ↦ TauCeti.UniformHypergraph.ext h)
      (fun E hE ↦ ⟨uniformHypergraphOfSubset E (Finset.mem_powersetCard.mp hE).1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_powersetCard.mp hE).2⟩, rfl⟩)
  rw [UniformHypergraph.uniformLaw_def, show {H' : TauCeti.UniformHypergraph k (Fin n) |
        H'.edges.card = m} = (s : Set _) by ext H'; simp [s], measureReal_def,
    Finset.uniformOn_coe_finset_apply_singleton, hscard]
  by_cases hH : H.edges.card = m <;> simp [s, hH]

private lemma inv_choose_eq_sub_ratio {N m : ℕ} (hm : m < N) :
    ((N.choose m : ℝ))⁻¹ = (1 - (m : ℝ) / (N : ℝ)) * (((N - 1).choose m : ℝ))⁻¹ := by
  have hnat := Nat.choose_mul_succ_eq (N - 1) m; rw [Nat.sub_add_cancel (by omega)] at hnat
  have hreal : ((N - 1).choose m : ℝ) * (N : ℝ) = (N.choose m : ℝ) * ((N : ℝ) - m) := by
    rw [← Nat.cast_sub hm.le]; exact_mod_cast hnat
  field_simp [(by exact_mod_cast (by omega : N ≠ 0) : (N : ℝ) ≠ 0),
    (by exact_mod_cast (Nat.choose_pos hm.le).ne' : (N.choose m : ℝ) ≠ 0),
    (by exact_mod_cast (Nat.choose_pos (by omega : m ≤ N - 1)).ne' :
      ((N - 1).choose m : ℝ) ≠ 0)]; linarith

private lemma inv_choose_eq_mul_ratio {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ((N.choose m : ℝ))⁻¹ = ((m : ℝ) / (N : ℝ)) * (((N - 1).choose (m - 1) : ℝ))⁻¹ := by
  have h := Nat.add_one_mul_choose_eq (N - 1) (m - 1)
  rw [Nat.sub_add_cancel (hm1.trans hmN), Nat.sub_add_cancel hm1] at h
  have hreal : (N : ℝ) * ((N - 1).choose (m - 1) : ℝ) = N.choose m * m := by exact_mod_cast h
  field_simp [(by exact_mod_cast (by omega : N ≠ 0) : (N : ℝ) ≠ 0),
    (by exact_mod_cast (Nat.choose_pos hmN).ne' : (N.choose m : ℝ) ≠ 0),
    (by exact_mod_cast (Nat.choose_pos (by omega : m - 1 ≤ N - 1)).ne' :
      ((N - 1).choose (m - 1) : ℝ) ≠ 0)]; linarith

private lemma sum_powerset_filter_card_inter {n : ℕ} (p : I)
    (U' B : Finset (Finset (Fin n))) (hB : B ⊆ U') {k : ℕ} (hk : k ≤ U'.card) (c : ℝ) :
    ∑ E ∈ U'.powerset, (if E.card = k then c else 0) * (1 - (p : ℝ) / 3) ^ (E ∩ B).card =
      (c * (U'.card.choose k : ℝ)) * ∫ w, (1 - (p : ℝ) / 3) ^ w ∂
        (TauCeti.Probability.hypergeometricMeasure U'.card B.card k) := by
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter, show U'.powerset.filter (·.card = k) = U'.powersetCard k by
      ext E; simp [Finset.mem_powersetCard, Finset.mem_powerset], ← Finset.mul_sum, mul_assoc]
  congr 1; have hmap := Finset.map_card_inter_uniformOn_powersetCard U' B k
  rw [Finset.inter_eq_right.mpr hB] at hmap
  rw [← hmap, integral_map (Finset.aemeasurable_uniformOn_finset _ _)
      (Measurable.of_discrete (α := ℕ)).aestronglyMeasurable,
    Finset.integral_uniformOn_finset (U'.powersetCard k), Finset.card_powersetCard, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (Nat.choose_pos hk).ne'), one_mul]

/-- Exact single-triplet probability for `G(n, p; ℍ_{n,m;3})` (`3 ≤ n`, `m ≤ binom(n, 3)`). -/
theorem HypergraphM.uniformRandomHypergraphMultigraph_real_hasTriangleAt_three {n m : ℕ}
    (hm : m ≤ n.choose 3) (p : I) {T : Finset (Fin n)} (hT : T.card = 3) :
    (HypergraphM.uniformRandomHypergraphMultigraph n 3 (by norm_num) p m).real
        {G | G.HasTriangleAt T} =
      (1 - (m : ℝ) / (n.choose 3 : ℝ)) *
          ∑ r ∈ Finset.range 4, (-1 : ℝ) ^ r * ((3 : ℕ).choose r : ℝ) *
            (∫ w, (1 - (p : ℝ) / 3) ^ w ∂(TauCeti.Probability.hypergeometricMeasure
              (n.choose 3 - 1) (r * (n - 3)) m)) +
        ((m : ℝ) / (n.choose 3 : ℝ)) *
          ∑ r ∈ Finset.range 4, (-1 : ℝ) ^ r * ((3 : ℕ).choose r : ℝ) *
            (1 - (r : ℝ) * ((p : ℝ) / 3)) *
            (∫ w, (1 - (p : ℝ) / 3) ^ w ∂(TauCeti.Probability.hypergeometricMeasure
              (n.choose 3 - 1) (r * (n - 3)) (m - 1))) := by
  classical
  have hn : 3 ≤ n := by simpa [hT] using T.card_le_univ
  obtain ⟨e, he_inj, he_sub⟩ := exists_edgePairs_of_card_three hT
  let U := (Finset.univ : Finset (Fin n)).powersetCard 3; let U' := U.erase T
  have hTU : T ∈ U := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩
  have hUcard : U.card = n.choose 3 := by simp [U]
  have hU'card : U'.card = n.choose 3 - 1 := by rw [Finset.card_erase_of_mem hTU, hUcard]
  have h_not_S (S : Finset (Fin 3)) :
      ∑ H ∈ Finset.univ.filter (fun H : TauCeti.UniformHypergraph 3 (Fin n) ↦ T ∉ H.edges),
          (UniformHypergraph.uniformLaw n 3 m).real {H} * (1 - (p : ℝ) / 3) ^
            (H.edges ∩ S.biUnion (fun j ↦ threeHyperedgesAtPair n T (e j))).card =
        (1 - (m : ℝ) / (n.choose 3 : ℝ)) * ∫ w, (1 - (p : ℝ) / 3) ^ w ∂
          (TauCeti.Probability.hypergeometricMeasure (n.choose 3 - 1) (S.card * (n - 3)) m) := by
    rcases lt_or_eq_of_le hm with hm_lt | rfl
    · simp_rw [uniformLaw_real_singleton]
      rw [sum_hypergraph_notMem T fun E ↦ (if E.card = m then ((n.choose 3).choose m : ℝ)⁻¹
            else 0) * (1 - (p : ℝ) / 3) ^
            (E ∩ S.biUnion (fun j ↦ threeHyperedgesAtPair n T (e j))).card,
        sum_powerset_filter_card_inter p U' _ (biUnion_threeHyperedges_subset e S)
          (by omega : m ≤ U'.card), hU'card, card_biUnion_threeHyperedges hT he_inj he_sub S,
        inv_choose_eq_sub_ratio hm_lt, mul_assoc (1 - (m : ℝ) / (n.choose 3 : ℝ)),
        inv_mul_cancel₀ (by exact_mod_cast (Nat.choose_pos (by omega : m ≤ n.choose 3 - 1)).ne'),
        mul_one]
    · rw [Finset.sum_eq_zero fun H hH ↦ by rw [uniformLaw_real_singleton]; simp [show
          H.edges.card ≠ n.choose 3 from fun hc ↦ (Finset.mem_filter.mp hH).2
            ((Finset.eq_of_subset_of_card_le H.edges_subset_powersetCard
              (by rw [hUcard, hc])).symm ▸ hTU)]]
      simp [div_self (by exact_mod_cast (Nat.choose_pos hn).ne' : (n.choose 3 : ℝ) ≠ 0)]
  have h_mem_S (S : Finset (Fin 3)) :
      ∑ H ∈ Finset.univ.filter (fun H : TauCeti.UniformHypergraph 3 (Fin n) ↦ T ∈ H.edges),
          (UniformHypergraph.uniformLaw n 3 m).real {H} * (1 - (p : ℝ) / 3) ^
            (H.edges ∩ S.biUnion (fun j ↦ threeHyperedgesAtPair n T (e j))).card =
        ((m : ℝ) / (n.choose 3 : ℝ)) * ∫ w, (1 - (p : ℝ) / 3) ^ w ∂
          (TauCeti.Probability.hypergeometricMeasure
            (n.choose 3 - 1) (S.card * (n - 3)) (m - 1)) := by
    by_cases hm0 : m = 0
    · subst hm0; rw [Finset.sum_eq_zero fun H hH ↦ by
        simp [uniformLaw_real_singleton, Finset.ne_empty_of_mem (Finset.mem_filter.mp hH).2]]
      simp
    · simp_rw [uniformLaw_real_singleton]
      rw [sum_hypergraph_mem_card_inter hT
          (fun h ↦ Finset.notMem_erase T U (biUnion_threeHyperedges_subset e S h))
          fun c k ↦ (if c = m then ((n.choose 3).choose m : ℝ)⁻¹ else 0) * (1 - (p : ℝ) / 3) ^ k]
      simp_rw [show ∀ c : ℕ, (c + 1 = m) ↔ (c = m - 1) from fun c ↦ by omega]
      rw [sum_powerset_filter_card_inter p U' _ (biUnion_threeHyperedges_subset e S)
          (by omega : m - 1 ≤ U'.card), hU'card, card_biUnion_threeHyperedges hT he_inj he_sub S,
        inv_choose_eq_mul_ratio (Nat.pos_of_ne_zero hm0) hm,
        mul_assoc ((m : ℝ) / (n.choose 3 : ℝ)), inv_mul_cancel₀ (by exact_mod_cast
          (Nat.choose_pos (by omega : m - 1 ≤ n.choose 3 - 1)).ne'), mul_one]
  have hsplit := sum_weighted_hasTriangleAt_three_split p
    (fun H ↦ (UniformHypergraph.uniformLaw n 3 m).real {H}) hT he_inj he_sub
  rw [HypergraphM.uniformRandomHypergraphMultigraph_real_apply,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun H : TauCeti.UniformHypergraph 3 (Fin n) ↦ T ∈ H.edges), add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [hsplit.2]; simp_rw [h_not_S, mul_left_comm _ (1 - (m : ℝ) / (n.choose 3 : ℝ)),
      ← Finset.mul_sum]; exact congrArg _ (sum_finset_fin_three_card fun r ↦ ∫ w,
        (1 - (p : ℝ) / 3) ^ w ∂TauCeti.Probability.hypergeometricMeasure
          (n.choose 3 - 1) (r * (n - 3)) m)
  · rw [hsplit.1]; simp_rw [h_mem_S, mul_left_comm _ ((m : ℝ) / (n.choose 3 : ℝ)),
      ← Finset.mul_sum]; congr 1; simp_rw [mul_assoc]
    rw [sum_finset_fin_three_card fun r ↦ (1 - (r : ℝ) * ((p : ℝ) / 3)) * ∫ w,
      (1 - (p : ℝ) / 3) ^ w ∂TauCeti.Probability.hypergeometricMeasure
        (n.choose 3 - 1) (r * (n - 3)) (m - 1)]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact expected number of triangles in `G(n, p; ℍ_{n,m;3})` for all `n`, `m ≤ n.choose 3`,
and `p : I`, expressed as a finite inclusion-exclusion combination of univariate hypergeometric
expectations over `r ∈ {0, 1, 2, 3}` (vanishing automatically when `n < 3`, and repairing the
unscaled `Bin(W, p)` and independence formulas). -/
theorem expected_triangleCount_uniformRandomHypergraph_three {n m : ℕ}
    (hm : m ≤ n.choose 3) (p : I) :
    ∫ G, (G.triangleCount : ℝ) ∂(HypergraphM.uniformRandomHypergraphMultigraph n 3
        (by norm_num) p m) =
      (n.choose 3 : ℝ) *
        ((1 - (m : ℝ) / (n.choose 3 : ℝ)) *
            ∑ r ∈ Finset.range 4, (-1 : ℝ) ^ r * ((3 : ℕ).choose r : ℝ) *
              (∫ w, (1 - (p : ℝ) / 3) ^ w ∂(TauCeti.Probability.hypergeometricMeasure
                (n.choose 3 - 1) (r * (n - 3)) m)) +
          ((m : ℝ) / (n.choose 3 : ℝ)) *
            ∑ r ∈ Finset.range 4, (-1 : ℝ) ^ r * ((3 : ℕ).choose r : ℝ) *
              (1 - (r : ℝ) * ((p : ℝ) / 3)) *
              (∫ w, (1 - (p : ℝ) / 3) ^ w ∂(TauCeti.Probability.hypergeometricMeasure
                (n.choose 3 - 1) (r * (n - 3)) (m - 1)))) := by
  have := HypergraphM.isProbabilityMeasure_uniformRandomHypergraphMultigraph (by norm_num) p hm
  exact integral_triangleCount_eq_choose_mul _ _ fun _ hT ↦
    HypergraphM.uniformRandomHypergraphMultigraph_real_hasTriangleAt_three hm p hT

private lemma uniformLaw_four_three_one_pair_count (x : Fin 4) (hx : x ≠ 3) (hx0 : x ≠ 0) :
    (UniformHypergraph.uniformLaw 4 3 1).real
      {H | (H.edges.filter (fun F ↦ F ≠ ({0, 1, 2} : Finset (Fin 4)) ∧
        ({0, x} : Finset (Fin 4)) ⊆ F)).card = 1} = 1 / 4 := by
  have hc3 : ({0, x, 3} : Finset (Fin 4)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hx0.symm]), Finset.card_pair hx]
  have hunique : ∀ F : Finset (Fin 4), F.card = 3 → F ≠ ({0, 1, 2} : Finset (Fin 4)) →
      ({0, x} : Finset (Fin 4)) ⊆ F → F = ({0, x, 3} : Finset (Fin 4)) := fun F hF3 hFT h0x ↦
    (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨h0x (by simp),
      Finset.insert_subset_iff.mpr ⟨h0x (by simp), Finset.singleton_subset_iff.mpr <|
        by_contra fun h3n ↦ hFT (Finset.eq_of_subset_of_card_le
          (fun y hy ↦ by fin_cases y <;> simp_all) (by rw [hF3]; decide))⟩⟩)
      (by rw [hF3, hc3])).symm
  have hset : {H : TauCeti.UniformHypergraph 3 (Fin 4) | (H.edges.filter (fun F ↦
        F ≠ ({0, 1, 2} : Finset (Fin 4)) ∧ ({0, x} : Finset (Fin 4)) ⊆ F)).card = 1} =
      {H | ({0, x, 3} : Finset (Fin 4)) ∈ H.edges} := by
    ext H; simp only [Set.mem_ofPred_eq]; refine ⟨fun hw ↦ ?_, fun hm ↦ ?_⟩
    · rcases Finset.card_pos.mp (hw ▸ Nat.zero_lt_one) with ⟨F, hF⟩
      rw [Finset.mem_filter] at hF; exact (hunique F (H.edge_card F hF.1) hF.2.1 hF.2.2) ▸ hF.1
    · rw [show H.edges.filter (fun F ↦ F ≠ ({0, 1, 2} : Finset (Fin 4)) ∧
          ({0, x} : Finset (Fin 4)) ⊆ F) = {({0, x, 3} : Finset (Fin 4))} from by
        ext F; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hF, hne, h0x⟩ ↦ hunique F (H.edge_card F hF) hne h0x, fun h ↦ h ▸ ⟨hm,
          fun heq ↦ by have h3 : (3 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) := heq ▸ by simp
                       simp at h3, Finset.insert_subset_iff.mpr ⟨by simp, by simp⟩⟩⟩,
        Finset.card_singleton]
  rw [hset, UniformHypergraph.uniformLaw_real_mem (by decide) hc3]; norm_num

/-- Counterexample at `n = 4, m = 1, p = 1` refuting the unscaled `Bin(W, p)` and `p / 3`-scaled
independence formulas, the invalid `Hyp((4 - 3).choose 3, 4 - 3, 1)` parameter choice, and
independence of pair-extension counts `w₀, w₁` around `{0, 1, 2}` under `ℍ_{4,1;3}`: true
expectation `= 0`, `litVal = 7 / 64`, `scaledVal = 5 / 576`, `Hyp(0, 1, 1) = 0`, and
`Pr(w₀ = 1 ∧ w₁ = 1) = 0 ≠ 1 / 16 = Pr(w₀ = 1) Pr(w₁ = 1)`. -/
theorem triangle_rand2_counterexample :
    let μ := HypergraphM.uniformRandomHypergraphMultigraph 4 3 (by norm_num) 1 1
    let W := TauCeti.Probability.hypergeometricMeasure ((4 : ℕ).choose 3) (4 - 3) 1
    let qLit := (W.bind (fun w ↦ ProbabilityTheory.binomial w (1 : I))).real (Set.Ici 1)
    let litVal := ((4 : ℕ).choose 3 : ℝ) *
      ((1 - (1 : ℝ) * ((1 : ℝ) / ((4 : ℕ).choose 3 : ℝ))) * qLit ^ 3 +
        (1 : ℝ) * ((1 : ℝ) / ((4 : ℕ).choose 3 : ℝ)) * qLit ^ 2)
    let qScaled :=
      (W.bind (fun w ↦ ProbabilityTheory.binomial w (probDivChooseTwo 1 3))).real (Set.Ici 1)
    let scaledVal := ((4 : ℕ).choose 3 : ℝ) *
      ((1 - (1 : ℝ) * ((1 : ℝ) / ((4 : ℕ).choose 3 : ℝ))) * qScaled ^ 3 +
        (1 : ℝ) * ((1 : ℝ) / ((4 : ℕ).choose 3 : ℝ)) * qScaled ^ 2)
    let T : Finset (Fin 4) := {0, 1, 2}
    let w₀ : TauCeti.UniformHypergraph 3 (Fin 4) → ℕ :=
      fun H ↦ (H.edges.filter (fun F ↦ F ≠ T ∧ ({0, 1} : Finset (Fin 4)) ⊆ F)).card
    let w₁ : TauCeti.UniformHypergraph 3 (Fin 4) → ℕ :=
      fun H ↦ (H.edges.filter (fun F ↦ F ≠ T ∧ ({0, 2} : Finset (Fin 4)) ⊆ F)).card
    ∫ G, (G.triangleCount : ℝ) ∂μ = 0 ∧ litVal = 7 / 64 ∧
      (∫ G, (G.triangleCount : ℝ) ∂μ) ≠ litVal ∧ scaledVal = 5 / 576 ∧
      (∫ G, (G.triangleCount : ℝ) ∂μ) ≠ scaledVal ∧ ((4 - 3 : ℕ).choose 3 < 4 - 3 ∧
        TauCeti.Probability.hypergeometricMeasure ((4 - 3 : ℕ).choose 3) (4 - 3) 1 = 0) ∧
      (UniformHypergraph.uniformLaw 4 3 1).real {H | w₀ H = 1 ∧ w₁ H = 1} = 0 ∧
      (UniformHypergraph.uniformLaw 4 3 1).real {H | w₀ H = 1} *
        (UniformHypergraph.uniformLaw 4 3 1).real {H | w₁ H = 1} = 1 / 16 ∧
      (UniformHypergraph.uniformLaw 4 3 1).real {H | w₀ H = 1 ∧ w₁ H = 1} ≠
        (UniformHypergraph.uniformLaw 4 3 1).real {H | w₀ H = 1} *
          (UniformHypergraph.uniformLaw 4 3 1).real {H | w₁ H = 1} := by
  intro μ W qLit litVal qScaled scaledVal T w₀ w₁
  have htrue : ∫ G, (G.triangleCount : ℝ) ∂μ = 0 := by
    rw [show μ = HypergraphM.uniformRandomHypergraphMultigraph 4 3 (by norm_num) 1 1 from rfl,
      expected_triangleCount_uniformRandomHypergraph_three (by decide) 1]
    have h0 (r : ℕ) (hr : r ≤ 3) : ∫ w, (1 - ((1 : I) : ℝ) / 3) ^ w ∂
        TauCeti.Probability.hypergeometricMeasure 3 r 0 = 1 := by
      rw [TauCeti.Probability.hypergeometricMeasure_zero_sample (by omega), integral_dirac]; simp
    have h1 (r : ℕ) (hr : r ≤ 3) : ∫ w, (1 - ((1 : I) : ℝ) / 3) ^ w ∂
        TauCeti.Probability.hypergeometricMeasure 3 r 1 =
          (((3 - r).choose 1 : ℝ) + (r : ℝ) * (2 / 3)) / 3 := by
      rw [TauCeti.Probability.integral_hypergeometricMeasure _ (by omega)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, smul_eq_mul]
      simp_rw [← TauCeti.Probability.hypergeometricMeasure_singleton (by omega : r ≤ 3),
        ← measureReal_def, TauCeti.Probability.hypergeometricMeasure_real_singleton (by omega)]
      simp [show (3 : ℕ).choose 1 = 3 by decide]; ring
    simp only [show (4 : ℕ).choose 3 = 4 by decide, show (4 - 3 : ℕ) = 1 by decide,
      show (1 - 1 : ℕ) = 0 by decide, mul_one, show (4 - 1 : ℕ) = 3 by decide,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0 0 (by omega), h0 1 (by omega),
      h0 2 (by omega), h0 3 (by omega), h1 0 (by omega), h1 1 (by omega), h1 2 (by omega),
      h1 3 (by omega)]; norm_num
  have hbind (r : I) : (W.bind (fun w ↦ ProbabilityTheory.binomial w r)).real (Set.Ici 1) =
      (r : ℝ) / 4 := by
    have hK : 4 - 3 ≤ (4 : ℕ).choose 3 := by norm_num
    rw [measureReal_def, Measure.bind_apply MeasurableSet.of_discrete
        Measurable.of_discrete.aemeasurable]
    have hW := TauCeti.Probability.hypergeometricMeasure_eq_sum_dirac (n := 1) hK
    conv_lhs => dsimp [W]; rw [hW]
    rw [lintegral_finsetSum_measure]
    simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    rw [ENNReal.toReal_sum fun w _ ↦ ENNReal.mul_ne_top
        (TauCeti.Probability.hypergeometricWeight_ne_top _ _ _ w (by norm_num))
        (measure_ne_top _ _)]
    simp_rw [ENNReal.toReal_mul, ← TauCeti.Probability.hypergeometricMeasure_singleton hK,
      ← measureReal_def, TauCeti.Probability.hypergeometricMeasure_real_singleton hK,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      show Set.Ici (1 : ℕ) = ({0} : Set ℕ)ᶜ by ext k; simp; omega,
      probReal_compl_eq_one_sub (measurableSet_singleton 0), ProbabilityTheory.binomial_real_zero]
    simp only [show (4 : ℕ).choose 3 = 4 by decide, show (4 - 3 : ℕ) = 1 by decide]
    norm_num; ring
  have hlit : litVal = 7 / 64 := by dsimp [litVal, qLit]; rw [hbind 1]; norm_num
  have hscaled : scaledVal = 5 / 576 := by
    dsimp [scaledVal, qScaled]; rw [hbind (probDivChooseTwo 1 3), coe_probDivChooseTwo_three]
    norm_num
  have hjoint : (UniformHypergraph.uniformLaw 4 3 1).real {H | w₀ H = 1 ∧ w₁ H = 1} = 0 := by
    rw [measureReal_def, UniformHypergraph.uniformLaw_def,
      ← ProbabilityTheory.uniformOn_inter_self (Set.toFinite _),
      show {H : TauCeti.UniformHypergraph 3 (Fin 4) | H.edges.card = 1} ∩
          {H | w₀ H = 1 ∧ w₁ H = 1} = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun H hH ↦ by
        obtain ⟨F, hF⟩ := Finset.card_eq_one.mp hH.1
        obtain ⟨F₀, hF₀⟩ := Finset.card_pos.mp (hH.2.1 ▸ Nat.zero_lt_one)
        obtain ⟨F₁, hF₁⟩ := Finset.card_pos.mp (hH.2.2 ▸ Nat.zero_lt_one)
        simp only [Finset.mem_filter, hF, Finset.mem_singleton] at hF₀ hF₁
        rcases hF₀ with ⟨rfl, hne, h01⟩; rcases hF₁ with ⟨rfl, _, h02⟩
        exact hne (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr
          ⟨h01 (by simp), Finset.insert_subset_iff.mpr ⟨h01 (by simp),
            Finset.singleton_subset_iff.mpr (h02 (by simp))⟩⟩)
          (by rw [H.edge_card F₁ (hF ▸ Finset.mem_singleton_self F₁)]; decide)).symm,
      measure_empty, ENNReal.toReal_zero]
  have hprod : (UniformHypergraph.uniformLaw 4 3 1).real {H | w₀ H = 1} *
      (UniformHypergraph.uniformLaw 4 3 1).real {H | w₁ H = 1} = 1 / 16 := by
    rw [uniformLaw_four_three_one_pair_count 1 (by decide) (by decide),
      uniformLaw_four_three_one_pair_count 2 (by decide) (by decide)]; norm_num
  refine ⟨htrue, hlit, by rw [htrue, hlit]; norm_num, hscaled, by rw [htrue, hscaled]; norm_num,
    ⟨by decide, TauCeti.Probability.hypergeometricMeasure_eq_zero_of_invalid (by decide)⟩,
    hjoint, hprod, by rw [hjoint, hprod]; norm_num⟩

end Papers.arxiv_2401_00543
