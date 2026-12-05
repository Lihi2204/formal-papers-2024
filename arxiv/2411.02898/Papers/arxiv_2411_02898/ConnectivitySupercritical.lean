module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamin Jung, "The connectivity and phase
   transition in inhomogeneous random graphs of finite types", arXiv:2411.02898,
   https://arxiv.org/abs/2411.02898. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02898.ConnectivityLocal
public import Papers.arxiv_2411_02898.Model

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2411_02898.BinomialPoissonTV
import Papers.arxiv_2411_02898.ChangingVertexType
import Papers.arxiv_2411_02898.Exploration
import Papers.arxiv_2411_02898.ExplorationLaw
import Papers.arxiv_2411_02898.SmallClusterCovariance
import Papers.arxiv_2411_02898.Subcritical
import Papers.arxiv_2411_02898.SupercriticalBridge
import Papers.arxiv_2411_02898.SupercriticalSteps12
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Supercritical Connectivity Phase Transition for Finite-Type and Homogeneous Random Graphs

Formalizes the supercritical connectivity theorem (`main_thm_connectivity_1_supercritical`), the
complete connectivity dichotomy (`main_thm_connectivity_1`) for connected-type inhomogeneous
random graphs `G(n, m, a, c, α log n / n)`, and the homogeneous Erdős–Rényi specialization
`thm_homo_connected` for `G(n, c log n / n)`, under standard Lean axioms.

## Source correspondence

Corresponds to `MultiGraph.tex` (`arXiv:2411.02898`):
* Section 1, `\label{thm: homo connected}`: `thm_homo_connected`.
* Section 1 & Section 4.2, `\label{main thm: connectivity 1}` (ii):
  `main_thm_connectivity_1_supercritical`, `main_thm_connectivity_1`.
-/

public section

namespace Papers.arxiv_2411_02898

open Filter MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset Topology

/-! ### 1. Finite-Graph Two-Way and Four-Way Sprinkling Couplings -/

section SprinklingCoupling

private lemma measurable_sup_prod {V : Type*} :
    Measurable (fun p : SimpleGraph V × SimpleGraph V ↦ p.1 ⊔ p.2) :=
  SimpleGraph.measurable_iff_adj.mpr fun u v ↦ by
    simpa [SimpleGraph.sup_adj] using (SimpleGraph.measurable_iff_adj.mp measurable_fst u v).or
      (SimpleGraph.measurable_iff_adj.mp measurable_snd u v)

private noncomputable def graphEquivBool {V : Type*} [Fintype V] [DecidableEq V] :
    SimpleGraph V ≃ (nonDiagSym2Finset V → Bool) where
  toFun G e := @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _)
  invFun b := fromEdgeSet {e | ∃ he : e ∈ nonDiagSym2Finset V, b ⟨e, he⟩ = true}
  left_inv G := by
    rw [← edgeSet_inj]; ext e
    simp only [edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq, decide_eq_true_eq]
    exact ⟨fun ⟨⟨_, h⟩, _⟩ ↦ h, fun he ↦ ⟨⟨mem_nonDiagSym2Finset_iff.mpr
      (G.not_isDiag_of_mem_edgeSet he), he⟩, G.not_isDiag_of_mem_edgeSet he⟩⟩
  right_inv b := by
    ext e; have hiff : e.1 ∈ (fromEdgeSet {x | ∃ hx : x ∈ nonDiagSym2Finset V,
        b ⟨x, hx⟩ = true}).edgeSet ↔ b e = true := by
      rw [edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨_, h⟩, _⟩ ↦ by convert h, fun h ↦ ⟨⟨e.2, h⟩, mem_nonDiagSym2Finset_iff.mp e.2⟩⟩
    cases hb : b e
    · exact decide_eq_false_iff_not.mpr fun h ↦ by simp [hiff.mp h] at hb
    · exact (@decide_eq_true_eq _ (Classical.propDecidable _)).mpr (hiff.mpr hb)

private noncomputable def unionProb {V : Type*} (q₁ q₂ : Sym2 V → unitInterval)
    (e : Sym2 V) : unitInterval :=
  ⟨1 - (1 - (q₁ e : ℝ)) * (1 - (q₂ e : ℝ)),
    sub_nonneg.mpr <| (mul_le_mul (sub_le_self _ (q₁ e).2.1) (sub_le_self _ (q₂ e).2.1)
      (sub_nonneg.mpr (q₂ e).2.2) zero_le_one).trans_eq (mul_one 1),
    sub_le_self _ (mul_nonneg (sub_nonneg.mpr (q₁ e).2.2) (sub_nonneg.mpr (q₂ e).2.2))⟩

private lemma sum_sup_weight_eq {V : Type*} [Fintype V] [Fintype (SimpleGraph V)]
    [DecidableEq (SimpleGraph V)] (q₁ q₂ : Sym2 V → unitInterval) (G : SimpleGraph V) :
    (∑ H₂ : SimpleGraph V, ∑ H₁ : SimpleGraph V,
      if H₁ ⊔ H₂ = G then inhomogeneousWeight q₁ H₁ * inhomogeneousWeight q₂ H₂ else 0) =
      inhomogeneousWeight (unionProb q₁ q₂) G := by
  classical
  let E := nonDiagSym2Finset V
  let f₁ : E → Bool → ℝ := fun e b ↦ if b then (q₁ e.1 : ℝ) else 1 - (q₁ e.1 : ℝ)
  let f₂ : E → Bool → ℝ := fun e b ↦ if b then (q₂ e.1 : ℝ) else 1 - (q₂ e.1 : ℝ)
  have hw : ∀ (q : Sym2 V → unitInterval) (H : SimpleGraph V), inhomogeneousWeight q H =
      ∏ e : E, if graphEquivBool H e then (q e.1 : ℝ) else 1 - (q e.1 : ℝ) := fun q H ↦ by
    rw [inhomogeneousWeight_def, ← Finset.prod_coe_sort E]
    exact Finset.prod_congr rfl fun e _ ↦ by simp [graphEquivBool]
  have hsup : ∀ H₁ H₂ : SimpleGraph V, (H₁ ⊔ H₂ = G) ↔
      (∀ e : E, (graphEquivBool H₁ e || graphEquivBool H₂ e) = graphEquivBool G e) := fun H₁ H₂ ↦ by
    rw [← graphEquivBool.injective.eq_iff, funext_iff]; refine forall_congr' fun e ↦ ?_
    by_cases h1 : e.1 ∈ H₁.edgeSet <;> by_cases h2 : e.1 ∈ H₂.edgeSet <;>
      simp [graphEquivBool, edgeSet_sup, h1, h2]
  let eqP : (E → Bool) × (E → Bool) ≃ (E → Bool × Bool) :=
    ⟨fun p e ↦ (p.2 e, p.1 e), fun f ↦ (fun e ↦ (f e).2, fun e ↦ (f e).1),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hrew : (∑ H₂ : SimpleGraph V, ∑ H₁ : SimpleGraph V, if H₁ ⊔ H₂ = G then
      inhomogeneousWeight q₁ H₁ * inhomogeneousWeight q₂ H₂ else 0) =
      ∑ f : E → Bool × Bool, ∏ e : E, if ((f e).1 || (f e).2) = graphEquivBool G e then
        f₁ e (f e).1 * f₂ e (f e).2 else 0 := by
    trans ∑ p : (E → Bool) × (E → Bool), if (∀ e : E, (p.2 e || p.1 e) = graphEquivBool G e)
        then (∏ e : E, f₁ e (p.2 e)) * (∏ e : E, f₂ e (p.1 e)) else 0
    · rw [Fintype.sum_prod_type]; exact Fintype.sum_equiv graphEquivBool _ _ fun H₂ ↦
        Fintype.sum_equiv graphEquivBool _ _ fun H₁ ↦ by simp only [hsup, hw, f₁, f₂]
    · refine Fintype.sum_equiv eqP _ _ fun ⟨b₂, b₁⟩ ↦ ?_; rw [← Finset.prod_mul_distrib]
      by_cases hf : ∀ e : E, (b₁ e || b₂ e) = graphEquivBool G e
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hf h]
        exact (Finset.prod_congr rfl fun e _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hf e) h).symm
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hf]; obtain ⟨e₀, he₀⟩ := not_forall.mp hf
        exact (Finset.prod_eq_zero (Finset.mem_univ e₀)
          (ite_eq_right_iff.mpr fun h ↦ absurd h he₀)).symm
  rw [hrew, ← Fintype.prod_sum (fun e (p : Bool × Bool) ↦ if (p.1 || p.2) = graphEquivBool G e
    then f₁ e p.1 * f₂ e p.2 else 0), hw]
  refine Finset.prod_congr rfl fun e _ ↦ ?_; rw [Fintype.sum_prod_type]
  cases hge : graphEquivBool G e <;> simp [f₁, f₂, unionProb]; ring

private lemma inhomogeneousRandomMeasure_map_sup {V : Type*} [Fintype V]
    (q₁ q₂ : Sym2 V → unitInterval) :
    ((SimpleGraph.inhomogeneousRandomMeasure V q₁).prod
        (SimpleGraph.inhomogeneousRandomMeasure V q₂)).map
        (fun p : SimpleGraph V × SimpleGraph V ↦ p.1 ⊔ p.2) =
      SimpleGraph.inhomogeneousRandomMeasure V (unionProb q₁ q₂) := by
  classical
  let _ := Fintype.ofFinite (SimpleGraph V)
  let μ₁ := SimpleGraph.inhomogeneousRandomMeasure V q₁
  let μ₂ := SimpleGraph.inhomogeneousRandomMeasure V q₂
  let w₁ := inhomogeneousWeight q₁; let w₂ := inhomogeneousWeight q₂
  ext A _; rw [(Set.Finite.coe_toFinset (Set.toFinite A)).symm, ← sum_measure_singleton,
    ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  have hmG : MeasurableSet ({G} : Set (SimpleGraph V)) := MeasurableSet.singleton G
  have hnn : ∀ H₁ H₂ : SimpleGraph V,
      0 ≤ (if H₁ ⊔ H₂ = G then w₁ H₁ * w₂ H₂ else 0) := fun H₁ H₂ ↦ by
    split_ifs
    · exact mul_nonneg (inhomogeneousWeight_nonneg _ _) (inhomogeneousWeight_nonneg _ _)
    · rfl
  have hlint : (∫⁻ H₂ : SimpleGraph V, μ₁ ((fun H₁ ↦ (H₁, H₂)) ⁻¹'
        ((fun p : SimpleGraph V × SimpleGraph V ↦ p.1 ⊔ p.2) ⁻¹' {G})) ∂μ₂) =
      ∑ H₂ : SimpleGraph V, ENNReal.ofReal (w₂ H₂) * ∑ H₁ : SimpleGraph V,
        ENNReal.ofReal (if H₁ ⊔ H₂ = G then w₁ H₁ else 0) := by
    change ∫⁻ H₂, μ₁ {H₁ | H₁ ⊔ H₂ = G} ∂μ₂ = _; rw [lintegral_fintype]
    refine Finset.sum_congr rfl fun H₂ _ ↦ ?_
    rw [mul_comm, inhomogeneousRandomMeasure_singleton q₂ H₂, inhomogeneousRandomMeasure_apply]
    congr 1; convert Finset.sum_congr rfl fun H₁ _ ↦ ?_
    · dsimp [w₁]; by_cases h : H₁ ⊔ H₂ = G <;> simp [h]
  have hinner : ∀ H₂ : SimpleGraph V, ENNReal.ofReal (w₂ H₂) *
      ∑ H₁ : SimpleGraph V, ENNReal.ofReal (if H₁ ⊔ H₂ = G then w₁ H₁ else 0) =
      ENNReal.ofReal (∑ H₁ : SimpleGraph V, if H₁ ⊔ H₂ = G then w₁ H₁ * w₂ H₂ else 0) :=
    fun H₂ ↦ by
      have hw2 : 0 ≤ w₂ H₂ := inhomogeneousWeight_nonneg q₂ H₂
      rw [Finset.mul_sum]; simp_rw [← ENNReal.ofReal_mul hw2]
      rw [← ENNReal.ofReal_sum_of_nonneg fun H₁ _ ↦ mul_nonneg hw2 (by
        split_ifs
        · exact inhomogeneousWeight_nonneg _ _
        · rfl)]
      congr 1; exact Finset.sum_congr rfl fun H₁ _ ↦ by split_ifs <;> ring
  rw [Measure.map_apply measurable_sup_prod hmG, Measure.prod_apply_symm (measurable_sup_prod hmG),
    hlint]; simp_rw [hinner]
  rw [← ENNReal.ofReal_sum_of_nonneg fun H₂ _ ↦ Finset.sum_nonneg fun H₁ _ ↦ hnn H₁ H₂,
    inhomogeneousRandomMeasure_singleton, sum_sup_weight_eq q₁ q₂ G]

private lemma map_sup_prod {α β V : Type*} [MeasurableSpace α] [MeasurableSpace β] [Fintype V]
    {μ₁ : Measure α} {μ₂ : Measure β} [SFinite μ₂]
    {f : α → SimpleGraph V} {g : β → SimpleGraph V} (hf : Measurable f) (hg : Measurable g)
    {q₁ q₂ : Sym2 V → unitInterval}
    (h₁ : μ₁.map f = SimpleGraph.inhomogeneousRandomMeasure V q₁)
    (h₂ : μ₂.map g = SimpleGraph.inhomogeneousRandomMeasure V q₂) :
    (μ₁.prod μ₂).map (fun p ↦ f p.1 ⊔ g p.2) =
      SimpleGraph.inhomogeneousRandomMeasure V (unionProb q₁ q₂) := by
  change (μ₁.prod μ₂).map ((fun q : SimpleGraph V × SimpleGraph V ↦ q.1 ⊔ q.2) ∘ Prod.map f g) = _
  rw [← Measure.map_map measurable_sup_prod (hf.prodMap hg),
    ← Measure.map_prod_map _ _ hf hg, h₁, h₂, inhomogeneousRandomMeasure_map_sup]

private lemma unionProb4_edgeProb_le (P : GraphModelParams) (n : ℕ)
    {p₁ p₂ p₃ p₄ p : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : 0 ≤ p₃) (hp₄ : 0 ≤ p₄)
    (hsum : p₁ + p₂ + p₃ + p₄ ≤ p) (e : Sym2 (P.Vertex n)) :
    unionProb (P.edgeProb p₁ n) (unionProb (P.edgeProb p₂ n)
      (unionProb (P.edgeProb p₃ n) (P.edgeProb p₄ n))) e ≤ P.edgeProb p n e := by
  have hub : ∀ (q₁ q₂ : Sym2 (P.Vertex n) → unitInterval) (x : Sym2 (P.Vertex n)),
      (unionProb q₁ q₂ x : ℝ) ≤ (q₁ x : ℝ) + (q₂ x : ℝ) := fun q₁ q₂ x ↦ by
    change 1 - (1 - (q₁ x : ℝ)) * (1 - (q₂ x : ℝ)) ≤ _; nlinarith [(q₁ x).2.1, (q₂ x).2.1]
  induction e using Sym2.ind with | _ u v =>
  rw [P.edgeProb_mk]; have hm := mul_le_mul_of_nonneg_left hsum (P.hc_nonneg u.type v.type)
  refine (le_min ?_ (unionProb _ _ _).2.2).trans (le_max_right 0 _)
  linarith [hub (P.edgeProb p₃ n) (P.edgeProb p₄ n) s(u, v),
    hub (P.edgeProb p₂ n) (unionProb (P.edgeProb p₃ n) (P.edgeProb p₄ n)) s(u, v),
    hub (P.edgeProb p₁ n) (unionProb (P.edgeProb p₂ n)
      (unionProb (P.edgeProb p₃ n) (P.edgeProb p₄ n))) s(u, v),
    P.edgeProb_coe_le hp₁ n u v, P.edgeProb_coe_le hp₂ n u v,
    P.edgeProb_coe_le hp₃ n u v, P.edgeProb_coe_le hp₄ n u v]

private lemma measure_not_connected_le_prod4 (P : GraphModelParams) (n : ℕ)
    {p₁ p₂ p₃ p₄ p : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : 0 ≤ p₃) (hp₄ : 0 ≤ p₄)
    (hsum : p₁ + p₂ + p₃ + p₄ ≤ p) :
    (P.measure (fun _ ↦ p) n).real {G | ¬ G.Connected} ≤
      ((P.measure (fun _ ↦ p₁) n).prod ((P.measure (fun _ ↦ p₂) n).prod
        ((exploreMeasure P p₃ n).prod (P.measure (fun _ ↦ p₄) n)))).real
        {z | ¬ (z.1 ⊔ z.2.1 ⊔ z.2.2.1.1 ⊔ z.2.2.2).Connected} := by
  have h1 : ∀ r, (P.measure (fun _ ↦ r) n).map id =
      SimpleGraph.inhomogeneousRandomMeasure (P.Vertex n) (P.edgeProb r n) := fun r ↦ by
    rw [Measure.map_id, P.measure_def]
  have h3 : (exploreMeasure P p₃ n).map Prod.fst =
      SimpleGraph.inhomogeneousRandomMeasure (P.Vertex n) (P.edgeProb p₃ n) := by
    rw [exploreMeasure_map_fst, P.measure_def]
  have hf₃₄ : Measurable (fun p : ExploreSample P n × SimpleGraph (P.Vertex n) ↦ p.1.1 ⊔ p.2) :=
    measurable_sup_prod.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hf₂₃₄ : Measurable (fun p : SimpleGraph (P.Vertex n) × ExploreSample P n ×
      SimpleGraph (P.Vertex n) ↦ p.1 ⊔ (p.2.1.1 ⊔ p.2.2)) :=
    measurable_sup_prod.comp (measurable_fst.prodMk (hf₃₄.comp measurable_snd))
  have hmap : ((P.measure (fun _ ↦ p₁) n).prod ((P.measure (fun _ ↦ p₂) n).prod
      ((exploreMeasure P p₃ n).prod (P.measure (fun _ ↦ p₄) n)))).map
      (fun z ↦ z.1 ⊔ z.2.1 ⊔ z.2.2.1.1 ⊔ z.2.2.2) =
      SimpleGraph.inhomogeneousRandomMeasure (P.Vertex n) (unionProb (P.edgeProb p₁ n)
        (unionProb (P.edgeProb p₂ n) (unionProb (P.edgeProb p₃ n) (P.edgeProb p₄ n)))) := by
    simpa only [id_eq, sup_assoc] using map_sup_prod measurable_id hf₂₃₄ (h1 p₁)
      (map_sup_prod measurable_id hf₃₄ (h1 p₂)
        (map_sup_prod measurable_fst measurable_id h3 (h1 p₄)))
  have hlow : IsLowerSet {G : SimpleGraph (P.Vertex n) | ¬ G.Connected} :=
    fun _ _ hle hnot hc ↦ let _ := hc.nonempty; hnot ⟨fun u v ↦ (hc.preconnected u v).mono hle⟩
  have hm : Measurable (fun z : SimpleGraph (P.Vertex n) × SimpleGraph (P.Vertex n) ×
      ExploreSample P n × SimpleGraph (P.Vertex n) ↦ z.1 ⊔ z.2.1 ⊔ z.2.2.1.1 ⊔ z.2.2.2) := by
    simpa only [sup_assoc, Function.comp_def] using
      measurable_sup_prod.comp (measurable_fst.prodMk (hf₂₃₄.comp measurable_snd))
  rw [P.measure_def _ n]
  refine (inhomogeneousRandomMeasure_real_antitone_of_isLowerSet
    (fun e _ ↦ unionProb4_edgeProb_le P n hp₁ hp₂ hp₃ hp₄ hsum e) hlow).trans_eq ?_
  rw [← hmap, measureReal_def, measureReal_def, Measure.map_apply hm (Set.toFinite _).measurableSet]
  rfl

end SprinklingCoupling

/-! ### 2. Lower Exploration Tail Estimates and Bridging Helpers -/

section ExplorationAndBridgeHelpers

private lemma sum_card_inter_typeSet (P : GraphModelParams) {n : ℕ} (S : Finset (P.Vertex n)) :
    ∑ l : Fin P.m, (S ∩ P.typeSet n l).card = S.card := by
  classical
  rw [← Finset.card_biUnion fun _ _ _ _ hne ↦
    (P.disjoint_typeSet n hne).mono Finset.inter_subset_right Finset.inter_subset_right]
  exact congrArg Finset.card <| Finset.ext fun x ↦ by
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, P.mem_typeSet_iff, true_and]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨x.type, hx, rfl⟩⟩

private lemma uDotVec_le_card (P : GraphModelParams) {n : ℕ} (S : Finset (P.Vertex n)) :
    ∑ l : Fin P.m, P.perronVec l * ((S ∩ P.typeSet n l).card : ℝ) ≤ (S.card : ℝ) :=
  (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (P.perronVec_le_one l)
    (Nat.cast_nonneg _)).trans_eq (by simp_rw [one_mul]; exact_mod_cast sum_card_inter_typeSet P S)

private lemma uMin_mul_card_le_uDotVec (P : GraphModelParams) {n : ℕ} (S : Finset (P.Vertex n)) :
    P.uMin * (S.card : ℝ) ≤ ∑ l : Fin P.m, P.perronVec l * ((S ∩ P.typeSet n l).card : ℝ) := by
  rw [show (S.card : ℝ) = ∑ l : Fin P.m, ((S ∩ P.typeSet n l).card : ℝ) from by
    exact_mod_cast (sum_card_inter_typeSet P S).symm, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ ↦
    mul_le_mul_of_nonneg_right (P.uMin_le_perronVec l) (by positivity)

private lemma exists_type_card_ge_div (P : GraphModelParams) {n : ℕ} (S : Finset (P.Vertex n)) :
    ∃ k : Fin P.m, S.card ≤ P.m * (S ∩ P.typeSet n k).card := by
  by_contra hnot; push Not at hnot
  have hlt := Finset.sum_lt_sum_of_nonempty P.univ_nonempty fun l _ ↦ hnot l
  rw [← Finset.mul_sum, sum_card_inter_typeSet, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_comm P.m S.card] at hlt
  exact lt_irrefl _ hlt

private lemma tendsto_mul_log_div (C α : ℝ) :
    Tendsto (fun n : ℕ ↦ C * (α * Real.log n / (n : ℝ))) atTop (𝓝 0) := by
  simpa [Function.comp_def, mul_div_assoc] using (((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1
    one_ne_zero).comp tendsto_natCast_atTop_atTop).const_mul α).const_mul C

private lemma card_vertex_le (P : GraphModelParams) (n : ℕ) :
    (Fintype.card (P.Vertex n) : ℝ) ≤ (∑ k : Fin P.m, P.a k) * n := by
  rw [P.card_vertex, P.totalVerts_def, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ ↦ by
    rw [P.typeCard_def]; exact Nat.floor_le (mul_nonneg (P.ha k).le (Nat.cast_nonneg n))

private lemma lowerStep_eq_walk {P : GraphModelParams} {n : ℕ} {A₀ : Finset (P.Vertex n)}
    (δ : ℝ) (ω : ExploreSample P n) (t : ℕ) (l : Fin P.m) :
    lowerWalk P A₀ δ ω (t + 1) l = lowerWalk P A₀ δ ω t l +
      ((lowerTargetSet P ω.1 A₀ δ t ∩ P.typeSet n l).sum fun y ↦
        if lowerStepVars P A₀ δ ω t y then (1 : ℤ) else 0) -
      if l = lowerStepType ω.1 A₀ δ t then (1 : ℤ) else 0 := by
  rw [lowerWalk_def, walkFromOffspring_succ, lowerOffspring_def]; congr 2
  exact Finset.sum_congr rfl fun y hy ↦ by
    rw [lowerStepVars_def, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_inter.mp hy).1 h]

private lemma lowerTargetSet_eq_of_exploreHist {P : GraphModelParams} {n : ℕ}
    {A₀ : Finset (P.Vertex n)} {δ : ℝ} {t : ℕ} {ω₁ ω₂ : ExploreSample P n}
    (h : exploreHist (canContinueLowerState P n δ) (lowerSubsetDelta P n δ) A₀ t ω₁ =
      exploreHist (canContinueLowerState P n δ) (lowerSubsetDelta P n δ) A₀ t ω₂) :
    lowerTargetSet P ω₁.1 A₀ δ t = lowerTargetSet P ω₂.1 A₀ δ t := by
  have htr : lowerExplore ω₁.1 A₀ δ t = lowerExplore ω₂.1 A₀ δ t :=
    congrFun (congrArg Prod.fst h) (Fin.last t)
  have hlt : t < lowerStopTime ω₁.1 A₀ δ ↔ t < lowerStopTime ω₂.1 A₀ δ := by
    rw [lt_lowerStopTime_iff, lt_lowerStopTime_iff]
    change canContinueLowerState P n δ (lowerExplore ω₁.1 A₀ δ t) = true ↔
      canContinueLowerState P n δ (lowerExplore ω₂.1 A₀ δ t) = true; rw [htr]
  rw [lowerTargetSet_def, lowerTargetSet_def]; simp only [hlt, lowerUnexplored_def, htr]

private def badExploreSet (P : GraphModelParams) {n : ℕ} (A₀ : Finset (P.Vertex n))
    (c_lo c_hi : ℝ) : Set (ExploreSample P n) :=
  {ω | ∃ t : ℕ, lowerWalk P A₀ (1 / 2) ω t = 0} ∪
    {ω | uDotW P A₀ (1 / 2) ω ⌊Real.sqrt n⌋₊ - uDotW P A₀ (1 / 2) ω 0 ≤
      c_lo * (⌊Real.sqrt n⌋₊ : ℝ) * Real.log n} ∪
    {ω | c_hi * (⌊Real.sqrt n⌋₊ : ℝ) * Real.log n ≤ uDotW P A₀ (1 / 2) ω ⌊Real.sqrt n⌋₊ -
      uDotW P A₀ (1 / 2) ω 0 + lowerITerm P A₀ (1 / 2) ω ⌊Real.sqrt n⌋₊}

private lemma eventually_prob_bad3_le (P : GraphModelParams) (hconn : P.IsConnectedCollapsed)
    (hμ : 0 < P.perronRoot) {α₃ : ℝ} (hα₃ : 0 < α₃) :
    let c_lo : ℝ := (1 / 8 : ℝ) * α₃ * P.perronRoot * P.uMin * (1 - Real.exp (-1))
    let c_hi : ℝ := P.uMax * α₃ * P.perronRoot * (Real.exp 1 - 1) + 1
    ∀ᶠ n : ℕ in atTop, ∀ A₀ : Finset (P.Vertex n), Real.log n < (A₀.card : ℝ) →
      (exploreMeasure P (α₃ * Real.log n / n) n).real (badExploreSet P A₀ c_lo c_hi) ≤
        3 * (n : ℝ) ^ (-(3 : ℝ)) := by
  intro c_lo c_hi; have huMin := P.uMin_pos hconn
  have h1e : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hc_lo : 0 < c_lo := by dsimp [c_lo]; positivity
  let θ₁ : ℝ := -4 / P.uMin; have hθ₁ : θ₁ < 0 := div_neg_of_neg_of_pos (by norm_num) huMin
  have h1e₁ : 0 < 1 - Real.exp θ₁ := sub_pos.mpr (Real.exp_lt_one_iff.mpr hθ₁)
  filter_upwards [eventually_ge_atTop 9,
    eventually_lowerCutoff_ge P (by norm_num : (1 / 4 : ℝ) < 1 - 1 / 2),
    (tendsto_mul_log_div (maxC P) α₃).eventually (Iic_mem_nhds zero_lt_one),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      ((4 / P.uMin) / ((1 / 4) * α₃ * P.perronRoot * (1 - Real.exp θ₁))),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (max (1 / ((1 / 4) * α₃ * P.perronRoot * (1 - Real.exp (-1)))) (2 * P.uMin / c_lo)),
    eventually_ge_atTop (Nat.ceil ((6 / c_lo + 1) ^ 2) + 9)]
    with n hn hcut hmax hlog1 hlog2 hsqrt A₀ hA₀
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  let p := α₃ * Real.log n / n; let t_n : ℕ := ⌊Real.sqrt n⌋₊
  have hp_nn : 0 ≤ p := div_nonneg (mul_nonneg hα₃.le hlog_nn) hnr.le
  have hp1 : ∀ k l : Fin P.m, P.c k l * p ≤ 1 := fun k l ↦
    (mul_le_mul_of_nonneg_right (le_maxC P k l) hp_nn).trans (Set.mem_Iic.mp hmax)
  have hnp : (n : ℝ) * p = α₃ * Real.log n := mul_div_cancel₀ _ hnr.ne'
  have hrpow3 : Real.exp (-3 * Real.log n) = (n : ℝ) ^ (-(3 : ℝ)) := by
    rw [Real.rpow_def_of_pos hnr]; congr 1; ring
  have hbad1 : (exploreMeasure P p n).real {ω | ∃ t : ℕ, lowerWalk P A₀ (1 / 2) ω t = 0} ≤
      (n : ℝ) ^ (-(3 : ℝ)) := by
    refine (prob_lowerWalk_hitZero_unstopped_le P A₀ (by norm_num) hp_nn hp1 hcut hθ₁.le
      fun k ↦ Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
        (P.perronVec_nonneg k) ?_)).trans ?_
    · have h1 := (div_le_iff₀' (by positivity : 0 < (1 / 4 : ℝ) * α₃ * P.perronRoot *
        (1 - Real.exp θ₁))).mp hlog1
      dsimp only [Function.comp_apply] at h1
      rw [show -θ₁ + (1 / 4 : ℝ) * n * p * P.perronRoot * (Real.exp θ₁ - 1) =
        4 / P.uMin - ((1 / 4) * α₃ * P.perronRoot * (1 - Real.exp θ₁)) * Real.log n by
        dsimp [θ₁]; rw [mul_assoc (1 / 4 : ℝ) (n : ℝ), hnp]; ring]; linarith
    · rw [← hrpow3]; refine Real.exp_le_exp.mpr ?_
      have hm := mul_le_mul_of_nonpos_left ((mul_le_mul_of_nonneg_left hA₀.le huMin.le).trans
        (uMin_mul_card_le_uDotVec P A₀)) hθ₁.le
      rw [show θ₁ * (P.uMin * Real.log n) = -4 * Real.log n by
        dsimp [θ₁]; field_simp [huMin.ne']] at hm; linarith
  have hbad2 : (exploreMeasure P p n).real {ω | uDotW P A₀ (1 / 2) ω t_n -
      uDotW P A₀ (1 / 2) ω 0 ≤ c_lo * t_n * Real.log n} ≤ (n : ℝ) ^ (-(3 : ℝ)) := by
    let rate := 1 + (1 / 4 : ℝ) * n * p * P.perronRoot * (Real.exp (-1) - 1)
    have hrate : rate ≤ 0 := by
      have h1 := (div_le_iff₀' (by positivity : 0 < (1 / 4 : ℝ) * α₃ * P.perronRoot *
        (1 - Real.exp (-1)))).mp ((le_max_left _ _).trans hlog2)
      dsimp only [Function.comp_apply] at h1
      rw [show rate = 1 - ((1 / 4 : ℝ) * α₃ * P.perronRoot * (1 - Real.exp (-1))) * Real.log n by
        dsimp [rate]; rw [mul_assoc (1 / 4 : ℝ) (n : ℝ), hnp]; ring]; linarith
    refine (prob_adWalk_sub_init_le_le (lowerAdapter A₀ (1 / 2)) (r := 1 / 4) (θ := -1)
      (C := Real.exp (P.uMin * rate)) hp_nn hp1 (by norm_num)
      (Real.exp_pos _).le (lowerWalk P A₀ (1 / 2)) (fun h i hi ↦ lowerWalk_eq_of_exploreHist h i hi)
      (fun ω s ↦ lowerTargetSet P ω.1 A₀ (1 / 2) s)
      (fun _ _ _ h ↦ lowerTargetSet_eq_of_exploreHist h) (fun ω s l ↦ by
        rw [card_lowerTargetSet_inter_typeSet P ω.1 A₀ (by norm_num) s l]; exact hcut l)
      (fun ω s l ↦ lowerStep_eq_walk (1 / 2) ω s l) (fun k ↦ Real.exp_le_exp.mpr <| by
        simpa [rate, neg_neg] using mul_le_mul_of_nonpos_right (P.uMin_le_perronVec k) hrate)
      t_n (c_lo * t_n * Real.log n)).trans ?_
    rw [← hrpow3, ← Real.exp_nat_mul, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hlog_ge : 2 * P.uMin ≤ c_lo * Real.log n :=
      (div_le_iff₀' hc_lo).mp ((le_max_right _ _).trans hlog2)
    have ht_sqrt : 6 / c_lo ≤ t_n := by
      have hsq : (6 / c_lo + 1) ^ 2 ≤ n := (Nat.le_ceil _).trans
        (by exact_mod_cast (by omega : Nat.ceil ((6 / c_lo + 1) ^ 2) ≤ n))
      linarith [Real.le_sqrt_of_sq_le hsq, Nat.lt_floor_add_one (Real.sqrt n)]
    have h3t : 3 ≤ (c_lo / 2) * t_n := by
      have hm := mul_le_mul_of_nonneg_left ht_sqrt (half_pos hc_lo).le
      rwa [show (c_lo / 2) * (6 / c_lo) = 3 by field_simp [hc_lo.ne']; norm_num] at hm
    rw [show -(-1 : ℝ) * (c_lo * t_n * Real.log n) + t_n * (P.uMin * rate) =
      t_n * (P.uMin - c_lo * Real.log n) by
        dsimp [rate, c_lo]; rw [mul_assoc (1 / 4 : ℝ) (n : ℝ), hnp]; ring]
    exact (mul_le_mul_of_nonneg_left (by linarith : P.uMin - c_lo * Real.log n ≤
      -(c_lo / 2) * Real.log n) (Nat.cast_nonneg _)).trans <| (by ring : (t_n : ℝ) *
        (-(c_lo / 2) * Real.log n) = -((c_lo / 2) * t_n) * Real.log n).le.trans
        (mul_le_mul_of_nonneg_right (by linarith) hlog_nn)
  have hbad3 : (exploreMeasure P p n).real {ω | c_hi * t_n * Real.log n ≤
      uDotW P A₀ (1 / 2) ω t_n - uDotW P A₀ (1 / 2) ω 0 + lowerITerm P A₀ (1 / 2) ω t_n} ≤
      (n : ℝ) ^ (-(3 : ℝ)) := by
    have hexp1 : 0 ≤ Real.exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp zero_le_one)
    have ht3 : (3 : ℝ) ≤ t_n := by
      exact_mod_cast Nat.le_floor (Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 9 ≤ n)))
    refine (prob_uDotW_add_lowerITerm_ge_le P A₀ hp_nn zero_le_one (Real.exp_pos _).le
      (fun k ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (P.perronVec_le_uMax k)
        (by positivity))) t_n (c_hi * t_n * Real.log n)).trans ?_
    rw [← hrpow3, ← Real.exp_nat_mul, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    rw [show -(1 : ℝ) * (c_hi * t_n * Real.log n) + t_n * (P.uMax * ((n : ℝ) * p *
      P.perronRoot * (Real.exp 1 - 1))) = -t_n * Real.log n by dsimp [c_hi]; rw [hnp]; ring]
    exact mul_le_mul_of_nonneg_right (by linarith) hlog_nn
  exact ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)).trans
    (by linarith)

private lemma eventually_sqrt_mul_log_le (P : GraphModelParams) (hconn : P.IsConnectedCollapsed)
    {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ l : Fin P.m, C * (⌊Real.sqrt n⌋₊ : ℝ) * Real.log n ≤
      P.uMin * ((P.typeCard n l : ℝ) - (lowerCutoff P n (1 / 2) l : ℝ)) := by
  have hu := P.uMin_pos hconn
  let aMin : ℝ := Finset.univ.inf' P.univ_nonempty P.a
  have haMin : 0 < aMin := (Finset.lt_inf'_iff _).mpr fun k _ ↦ P.ha k
  let d : ℝ := P.uMin * aMin / 4; have hd : 0 < d := by positivity
  have hcard : ∀ᶠ n : ℕ in atTop, ∀ l : Fin P.m, aMin / 2 ≤ (P.typeCard n l : ℝ) / n :=
    eventually_all.mpr fun l ↦ (P.tendsto_typeCard_div_nat l).eventually
      (Ici_mem_nhds (by linarith [Finset.inf'_le P.a (Finset.mem_univ l)]))
  filter_upwards [eventually_ge_atTop (Nat.ceil ((4 * C / d) ^ 4) + 1), hcard] with n hn hc l
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let y : ℝ := Real.sqrt (Real.sqrt (n : ℝ))
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hnr)
  have hy2 : y ^ 2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hy4 : y ^ 4 = n := by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy2, Real.sq_sqrt hnr.le]
  have hlog_le : Real.log n ≤ 4 * y := by
    rw [← hy4, Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos hy_pos]
  have h4C_le : 4 * C ≤ d * y := by
    have hpow : (4 * C / d) ^ 4 ≤ y ^ 4 := by
      rw [hy4]; exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
        Nat.ceil ((4 * C / d) ^ 4) ≤ n))
    exact (div_le_iff₀' hd).mp (le_of_pow_le_pow_left₀ (by decide) hy_pos.le hpow)
  have hlhs : C * (⌊Real.sqrt n⌋₊ : ℝ) * Real.log n ≤ d * n :=
    (mul_le_mul (mul_le_mul_of_nonneg_left ((Nat.floor_le (Real.sqrt_nonneg _)).trans_eq hy2.symm)
      hC) hlog_le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (by positivity)).trans
      ((by ring : C * y ^ 2 * (4 * y) = (4 * C) * y ^ 3).trans_le <|
        (mul_le_mul_of_nonneg_right h4C_le (pow_nonneg hy_pos.le 3)).trans_eq (by rw [← hy4]; ring))
  have hcut : (lowerCutoff P n (1 / 2) l : ℝ) ≤ (1 / 2 : ℝ) * P.typeCard n l := by
    rw [lowerCutoff_def]
    exact (Nat.floor_le (by positivity : 0 ≤ (1 - (1 / 2 : ℝ)) * P.typeCard n l)).trans_eq (by ring)
  have htc : (aMin / 2) * n ≤ P.typeCard n l := (le_div_iff₀ hnr).mp (hc l)
  exact hlhs.trans ((by dsimp [d]; ring : d * n = P.uMin * ((aMin / 4) * n)).trans_le
    (mul_le_mul_of_nonneg_left (by linarith) hu.le))

private lemma lower_active_reach_and_card (P : GraphModelParams) (hconn : P.IsConnectedCollapsed)
    {c_lo c_hi : ℝ} {n : ℕ} (H₂ : SimpleGraph (P.Vertex n)) (x : P.Vertex n)
    (ω : ExploreSample P n)
    (hcap : ∀ l : Fin P.m, (c_lo + c_hi) * (⌊Real.sqrt n⌋₊ : ℝ) * Real.log n ≤
      P.uMin * ((P.typeCard n l : ℝ) - (lowerCutoff P n (1 / 2) l : ℝ)))
    (hbad : ω ∉ badExploreSet P (twoBallSet H₂ x) c_lo c_hi) :
    let A₀ := twoBallSet H₂ x; let t_n := ⌊Real.sqrt n⌋₊
    let S_x := if c_lo * t_n * Real.log n ≤ (A₀.card : ℝ) then A₀
      else lowerActive ω.1 A₀ (1 / 2) t_n
    c_lo * t_n * Real.log n ≤ (S_x.card : ℝ) ∧ ∀ z ∈ S_x, (H₂ ⊔ ω.1).Reachable x z := by
  intro A₀ t_n S_x
  by_cases hA : c_lo * t_n * Real.log n ≤ (A₀.card : ℝ)
  · rw [show S_x = A₀ from ite_eq_left_iff.mpr fun h ↦ absurd hA h]
    exact ⟨hA, fun z hz ↦ (reachable_of_mem_twoBallSet hz).mono le_sup_left⟩
  · rw [show S_x = lowerActive ω.1 A₀ (1 / 2) t_n from ite_eq_right_iff.mpr fun h ↦ absurd h hA]
    have h2 : c_lo * t_n * Real.log n < uDotW P A₀ (1 / 2) ω t_n - uDotW P A₀ (1 / 2) ω 0 :=
      not_le.mp fun h ↦ hbad (Or.inl (Or.inr h))
    have h3 : uDotW P A₀ (1 / 2) ω t_n - uDotW P A₀ (1 / 2) ω 0 +
        lowerITerm P A₀ (1 / 2) ω t_n < c_hi * t_n * Real.log n := not_le.mp fun h ↦ hbad (Or.inr h)
    have h0_nn : 0 ≤ uDotW P A₀ (1 / 2) ω 0 := by
      rw [uDotW_def, uDotVec_def]
      exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (P.perronVec_nonneg l) (by simp)
    have h0_le : uDotW P A₀ (1 / 2) ω 0 ≤ (A₀.card : ℝ) := by
      rw [uDotW_def, uDotVec_def]; simpa [lowerWalk_zero] using uDotVec_le_card P A₀
    have ht_stop := lt_lowerStopTime_of_nonzero_and_uDotW_le hconn A₀ (1 / 2) ω t_n
      (fun s _ ht ↦ hbad (Or.inl (Or.inl ⟨s, ht⟩))) fun l ↦ (by linarith [not_le.mp hA] :
        uDotW P A₀ (1 / 2) ω t_n + lowerITerm P A₀ (1 / 2) ω t_n ≤
          (c_lo + c_hi) * t_n * Real.log n).trans (hcap l)
    have hW_eq : uDotW P A₀ (1 / 2) ω t_n ≤ ((lowerActive ω.1 A₀ (1 / 2) t_n).card : ℝ) := by
      rw [uDotW_def, uDotVec_def]
      simp_rw [show ∀ l : Fin P.m, (lowerWalk P A₀ (1 / 2) ω t_n l : ℝ) =
        ((lowerActive ω.1 A₀ (1 / 2) t_n ∩ P.typeSet n l).card : ℝ) from fun l ↦ by
          exact_mod_cast (eq_A_eq_W A₀ (1 / 2) ω ht_stop.le l).symm]
      exact uDotVec_le_card P (lowerActive ω.1 A₀ (1 / 2) t_n)
    refine ⟨by linarith, fun z hz ↦ ?_⟩
    obtain ⟨y, hyA₀, hyz⟩ := lowerRemoved_union_lowerActive_subset_reachable ω.1 A₀ (1 / 2) t_n z
      (Finset.mem_union_right _ hz)
    exact ((reachable_of_mem_twoBallSet hyA₀).mono le_sup_left).trans (hyz.mono le_sup_right)

private lemma prob_no_edge_between_Sx_C1_le (P : GraphModelParams) (hb : 0 < P.bMin)
    {c_lo c_giant α₄ : ℝ} (hc_lo : 0 < c_lo) (hc_giant : 0 < c_giant) (hα₄ : 0 < α₄) :
    ∀ᶠ n : ℕ in atTop, ∀ S C₁ : Finset (P.Vertex n), Disjoint S C₁ →
      c_lo * (⌊Real.sqrt n⌋₊ : ℝ) * Real.log n ≤ (S.card : ℝ) →
      (∀ l : Fin P.m, c_giant * n ≤ ((C₁ ∩ P.typeSet n l).card : ℝ)) →
      (P.measure (fun m ↦ α₄ * Real.log m / m) n).real
          {H₄ | ∀ u ∈ S, ∀ v ∈ C₁, ¬ H₄.Adj u v} ≤ (n : ℝ) ^ (-(3 : ℝ)) := by
  let posPairs := (Finset.univ : Finset (Fin P.m × Fin P.m)).filter fun kl ↦ 0 < P.c kl.1 kl.2
  have hpos_ne : posPairs.Nonempty := by
    obtain ⟨k₀⟩ := P.nonempty_fin; obtain ⟨l₀, hl₀⟩ := (P.bMin_pos_iff.mp hb) k₀
    exact ⟨(k₀, l₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl₀⟩⟩
  let cMinPos : ℝ := posPairs.inf' hpos_ne fun kl ↦ P.c kl.1 kl.2
  have hcMinPos : 0 < cMinPos := (Finset.lt_inf'_iff _).mpr fun _ h ↦ (Finset.mem_filter.mp h).2
  let c₄ : ℝ := (c_lo / P.m) * c_giant * cMinPos * α₄
  have hm_pos : (0 : ℝ) < P.m := Nat.cast_pos.mpr P.hm; have hc₄ : 0 < c₄ := by positivity
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_mul_log_div (maxC P) α₄).eventually (Iic_mem_nhds zero_lt_one),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (3 / c₄)]
    with n hn hmax hlog S C₁ hdisj hS hC₁
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hp_nn : 0 ≤ α₄ * Real.log n / n := div_nonneg (mul_nonneg hα₄.le hlog_nn) hnr.le
  obtain ⟨k, hk⟩ := exists_type_card_ge_div P S; obtain ⟨l, hl⟩ := (P.bMin_pos_iff.mp hb) k
  have hc_ge : cMinPos ≤ P.c k l := Finset.inf'_le (fun kl : Fin P.m × Fin P.m ↦ P.c kl.1 kl.2)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (k, l), hl⟩)
  let S_k := S ∩ P.typeSet n k; let C_l := C₁ ∩ P.typeSet n l
  have hp_edge : ∀ u ∈ S_k, ∀ v ∈ C_l,
      cMinPos * (α₄ * Real.log n / n) ≤ (P.edgeProb (α₄ * Real.log n / n) n s(u, v) : ℝ) :=
    fun u hu v hv ↦ by
      rw [P.edgeProb_mk, (P.mem_typeSet_iff n k u).mp (Finset.mem_inter.mp hu).2,
        (P.mem_typeSet_iff n l v).mp (Finset.mem_inter.mp hv).2, clampedProb_eq_of_mem_Icc
        ⟨mul_nonneg (P.hc_nonneg k l) hp_nn,
          (mul_le_mul_of_nonneg_right (le_maxC P k l) hp_nn).trans (Set.mem_Iic.mp hmax)⟩]
      exact mul_le_mul_of_nonneg_right hc_ge hp_nn
  have hsub : {H₄ : SimpleGraph (P.Vertex n) | ∀ u ∈ S, ∀ v ∈ C₁, ¬ H₄.Adj u v} ⊆
      {H₄ | ∀ u ∈ S_k, ∀ v ∈ C_l, ¬ H₄.Adj u v} :=
    fun _ h u hu v hv ↦ h u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_; rw [P.measure_def]
  refine (inhomogeneousRandomMeasure_real_no_edge_between_const_le_exp _
    (hdisj.mono Finset.inter_subset_left Finset.inter_subset_left) hp_edge).trans ?_
  rw [show (n : ℝ) ^ (-(3 : ℝ)) = Real.exp (-(3 * Real.log n)) by
    rw [Real.rpow_def_of_pos hnr]; congr 1; ring]; refine Real.exp_le_exp.mpr ?_
  have hSk_ge : (c_lo / P.m) * (⌊Real.sqrt n⌋₊ : ℝ) * Real.log n ≤ (S_k.card : ℝ) := by
    have h1 : (S.card : ℝ) / P.m ≤ (S_k.card : ℝ) :=
      (div_le_iff₀' hm_pos).mpr (by exact_mod_cast hk)
    linarith [div_le_div_of_nonneg_right hS hm_pos.le, show (c_lo * (⌊Real.sqrt n⌋₊ : ℝ) *
      Real.log n) / P.m = (c_lo / P.m) * (⌊Real.sqrt n⌋₊ : ℝ) * Real.log n by ring]
  have ht_ge1 : (1 : ℝ) ≤ (⌊Real.sqrt n⌋₊ : ℝ) := by
    exact_mod_cast Nat.le_floor (Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 1 ≤ n)))
  have hprod_ge : 3 * Real.log n ≤
      (S_k.card : ℝ) * (C_l.card : ℝ) * (cMinPos * (α₄ * Real.log n / n)) :=
    calc 3 * Real.log n ≤ (c₄ * Real.log n) * Real.log n :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀' hc₄).mp hlog) hlog_nn
      _ ≤ (c₄ * ⌊Real.sqrt n⌋₊ * Real.log n) * Real.log n := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left ht_ge1 hc₄.le)
            hlog_nn) hlog_nn
      _ = ((c_lo / P.m) * ⌊Real.sqrt n⌋₊ * Real.log n) * (c_giant * n) *
            (cMinPos * (α₄ * Real.log n / n)) := by dsimp [c₄]; field_simp [hnr.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul hSk_ge (hC₁ l) (by positivity) (Nat.cast_nonneg _)) (by positivity)
  rw [show -(S_k.card : ℝ) * (C_l.card : ℝ) * (cMinPos * (α₄ * Real.log n / n)) =
    -((S_k.card : ℝ) * (C_l.card : ℝ) * (cMinPos * (α₄ * Real.log n / n))) by ring]; linarith

end ExplorationAndBridgeHelpers

/-! ### 3. Supercritical Connectivity and Phase Transition Dichotomy -/

section ConnectivityPhaseTransition

private lemma sum_measureReal_singleton_mul_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] (S : Finset α)
    (hm : ∀ a ∈ S, MeasurableSet ({a} : Set α)) {c : ℝ} (hc : 0 ≤ c) :
    ∑ a ∈ S, μ.real {a} * c ≤ c := by
  classical
  rw [← Finset.sum_mul,
    ← measureReal_biUnion_finset (fun _ _ _ _ ↦ Set.disjoint_singleton.mpr) hm]
  exact mul_le_of_le_one_left hc measureReal_le_one

private lemma prod3_union_le (P : GraphModelParams) (n : ℕ)
    (ν₁ ν₂ : Measure (SimpleGraph (P.Vertex n))) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (ν₃₄ : Measure (ExploreSample P n × SimpleGraph (P.Vertex n))) [IsProbabilityMeasure ν₃₄]
    (G₁ G₂ : Finset (SimpleGraph (P.Vertex n)))
    (B : SimpleGraph (P.Vertex n) → SimpleGraph (P.Vertex n) → P.Vertex n →
      Set (ExploreSample P n × SimpleGraph (P.Vertex n)))
    {c : ℝ} (hc : 0 ≤ c)
    (hB : ∀ H₁ ∈ G₁, ∀ H₂ ∈ G₂, ∀ x : P.Vertex n, ν₃₄.real (B H₁ H₂ x) ≤ c) :
    (ν₁.prod (ν₂.prod ν₃₄)).real (⋃ x : P.Vertex n, ⋃ H₁ ∈ G₁, ⋃ H₂ ∈ G₂,
      ({H₁} : Set _) ×ˢ (({H₂} : Set _) ×ˢ B H₁ H₂ x)) ≤ (Fintype.card (P.Vertex n) : ℝ) * c := by
  classical
  have hper_x : ∀ x : P.Vertex n, (ν₁.prod (ν₂.prod ν₃₄)).real (⋃ H₁ ∈ G₁, ⋃ H₂ ∈ G₂,
        ({H₁} : Set _) ×ˢ (({H₂} : Set _) ×ˢ B H₁ H₂ x)) ≤ c := fun x ↦ by
    have hper_H₁ : ∀ H₁ ∈ G₁, (ν₁.prod (ν₂.prod ν₃₄)).real (⋃ H₂ ∈ G₂,
          ({H₁} : Set _) ×ˢ (({H₂} : Set _) ×ˢ B H₁ H₂ x)) ≤ ν₁.real {H₁} * c := fun H₁ hH₁ ↦ by
      have hper_H₂ : ∀ H₂ ∈ G₂, (ν₁.prod (ν₂.prod ν₃₄)).real (({H₁} : Set _) ×ˢ
            (({H₂} : Set _) ×ˢ B H₁ H₂ x)) ≤ ν₁.real {H₁} * (ν₂.real {H₂} * c) := fun H₂ hH₂ ↦ by
        rw [measureReal_prod_prod, measureReal_prod_prod]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hB H₁ hH₁ H₂ hH₂ x) measureReal_nonneg) measureReal_nonneg
      refine (measureReal_biUnion_finset_le G₂ _).trans ((Finset.sum_le_sum hper_H₂).trans ?_)
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_measureReal_singleton_mul_le G₂ (fun _ _ ↦ MeasurableSet.singleton _) hc)
        measureReal_nonneg
    exact (measureReal_biUnion_finset_le G₁ _).trans ((Finset.sum_le_sum hper_H₁).trans
      (sum_measureReal_singleton_mul_le G₁ (fun _ _ ↦ MeasurableSet.singleton _) hc))
  calc (ν₁.prod (ν₂.prod ν₃₄)).real _
      ≤ ∑ x : P.Vertex n, (ν₁.prod (ν₂.prod ν₃₄)).real (⋃ H₁ ∈ G₁, ⋃ H₂ ∈ G₂,
          ({H₁} : Set _) ×ˢ (({H₂} : Set _) ×ˢ B H₁ H₂ x)) := by
        simpa using measureReal_biUnion_finset_le (μ := ν₁.prod (ν₂.prod ν₃₄)) Finset.univ
          (fun x ↦ ⋃ H₁ ∈ G₁, ⋃ H₂ ∈ G₂, ({H₁} : Set _) ×ˢ (({H₂} : Set _) ×ˢ B H₁ H₂ x))
    _ ≤ ∑ _x : P.Vertex n, c := Finset.sum_le_sum fun x _ ↦ hper_x x
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma tendsto_good1_compl_zero (P : GraphModelParams) (hconn : P.IsConnectedCollapsed)
    {lam₁ : ℝ} (hlam₁ : 0 < lam₁) (hsup₁ : 1 < P.perronRoot * lam₁) :
    ∃ c_giant > 0, Tendsto (fun n ↦ (P.measure (fun m ↦ lam₁ / m) n).real
      {H₁ | ∀ k : Fin P.m, c_giant * n ≤ (largestComponentCardType H₁ k : ℝ)}ᶜ) atTop (𝓝 0) := by
  have hgiant := supercritical_giant_asymp P hconn hlam₁ hsup₁
  let q := poissonExtinctionProb P.lambdaMatrix P.lambdaMatrix_nonneg lam₁
  let c_giant : ℝ := Finset.univ.inf' P.univ_nonempty fun k ↦ P.a k * (1 - q k) / 2
  have hc_giant : 0 < c_giant := (Finset.lt_inf'_iff _).mpr fun k _ ↦
    mul_pos (mul_pos (P.ha k) (sub_pos.mpr (hgiant.1 k))) (by norm_num)
  refine ⟨c_giant, hc_giant, ?_⟩
  have hk_tend : ∀ k : Fin P.m, Tendsto (fun n ↦ (P.measure (fun m ↦ lam₁ / m) n).real
      {H₁ | (largestComponentCardType H₁ k : ℝ) < c_giant * n}) atTop (𝓝 0) := fun k ↦ by
    have hrate : 0 < P.a k * (1 - q k) := mul_pos (P.ha k) (sub_pos.mpr (hgiant.1 k))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hgiant.2.2.2.1 k (1 / 2) (by norm_num)) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine measureReal_mono (fun H₁ hH₁ ↦ ?_) (measure_ne_top _ _)
    simp only [Set.mem_ofPred_eq] at hH₁ ⊢
    have hm := mul_le_mul_of_nonneg_right
      (Finset.inf'_le (fun j ↦ P.a j * (1 - q j) / 2) (Finset.mem_univ k)) hnr.le
    have hlt : (largestComponentCardType H₁ k : ℝ) / (P.a k * (1 - q k) * n) < 1 / 2 :=
      (div_lt_iff₀ (mul_pos hrate hnr)).mpr (by linarith [show
        (P.a k * (1 - q k) / 2) * (n : ℝ) = (1 / 2 : ℝ) * (P.a k * (1 - q k) * n) by ring])
    rw [abs_of_neg (by linarith)]; linarith
  have hsum_tend : ∀ s : Finset (Fin P.m), Tendsto (fun n ↦ ∑ k ∈ s, (P.measure (fun m ↦
      lam₁ / m) n).real {H₁ | (largestComponentCardType H₁ k : ℝ) < c_giant * n}) atTop (𝓝 0) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simpa [Finset.sum_insert ha] using (hk_tend a).add ih
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hsum_tend Finset.univ)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
  rw [show {H₁ : SimpleGraph (P.Vertex n) |
      ∀ k : Fin P.m, c_giant * n ≤ (largestComponentCardType H₁ k : ℝ)}ᶜ =
      ⋃ k ∈ Finset.univ,
        {H₁ : SimpleGraph (P.Vertex n) | (largestComponentCardType H₁ k : ℝ) < c_giant * n} by
    ext H₁; simp]
  exact measureReal_biUnion_finset_le Finset.univ _

private lemma tendsto_good2_compl_zero (P : GraphModelParams) (hb : 0 < P.bMin)
    {α₂ : ℝ} (hα₂_sup : 1 < α₂ * P.bMin) :
    Tendsto (fun n ↦ (P.measure (fun m ↦ α₂ * Real.log m / m) n).real
      {H₂ : SimpleGraph (P.Vertex n) | ∀ x : P.Vertex n,
        Real.log n < ((twoBallSet H₂ x).card : ℝ)}ᶜ) atTop (𝓝 0) := by
  let ε₂ : ℝ := min ((α₂ * P.bMin - 1) / 2) (1 / 2)
  have hε₂ : 0 < ε₂ := lt_min (by linarith) (by norm_num)
  let C₂ : ℝ := (∑ k : Fin P.m, P.a k) * 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun n : ℕ ↦ C₂ * (n : ℝ) ^ (-ε₂)) atTop (𝓝 0) from by
      simpa using tendsto_const_nhds.mul
        ((tendsto_rpow_neg_atTop hε₂).comp tendsto_natCast_atTop_atTop))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0, prob_twoBall_card_le_log_le P hb hα₂_sup] with n hn h2b
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [show {H₂ : SimpleGraph (P.Vertex n) |
      ∀ x : P.Vertex n, Real.log n < ((twoBallSet H₂ x).card : ℝ)}ᶜ =
      ⋃ x ∈ Finset.univ,
        {H₂ : SimpleGraph (P.Vertex n) | ((twoBallSet H₂ x).card : ℝ) ≤ Real.log n} by
    ext H₂; simp]
  refine (measureReal_biUnion_finset_le Finset.univ _).trans
    ((Finset.sum_le_sum fun x _ ↦ h2b x).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (card_vertex_le P n) (by positivity)).trans_eq ?_
  rw [show ((∑ k : Fin P.m, P.a k) * n) * (2 * (n : ℝ) ^ (-(1 + ε₂))) =
    C₂ * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 + ε₂))) by rw [Real.rpow_one]; dsimp [C₂]; ring,
    ← Real.rpow_add hnr]; congr 2; ring

private lemma prod4_not_connected_le (P : GraphModelParams) (hconn : P.IsConnectedCollapsed)
    {n : ℕ} (hn : 0 < n) (hneV : Nonempty (P.Vertex n))
    {p₁ p₂ p₃ p₄ c_giant c_lo c_hi : ℝ} (hgiant_one : 1 ≤ c_giant * n)
    (hbad3 : ∀ A₀ : Finset (P.Vertex n), Real.log n < (A₀.card : ℝ) →
      (exploreMeasure P p₃ n).real (badExploreSet P A₀ c_lo c_hi) ≤ 3 * (n : ℝ) ^ (-(3 : ℝ)))
    (hcap : ∀ l : Fin P.m, (c_lo + c_hi) * (⌊Real.sqrt n⌋₊ : ℝ) * Real.log n ≤
      P.uMin * ((P.typeCard n l : ℝ) - (lowerCutoff P n (1 / 2) l : ℝ)))
    (hbridge : ∀ S C₁ : Finset (P.Vertex n), Disjoint S C₁ →
      c_lo * (⌊Real.sqrt n⌋₊ : ℝ) * Real.log n ≤ (S.card : ℝ) →
      (∀ l : Fin P.m, c_giant * n ≤ ((C₁ ∩ P.typeSet n l).card : ℝ)) →
      (P.measure (fun _ ↦ p₄) n).real {H₄ | ∀ u ∈ S, ∀ v ∈ C₁, ¬ H₄.Adj u v} ≤
        (n : ℝ) ^ (-(3 : ℝ))) :
    let Good₁ : Set (SimpleGraph (P.Vertex n)) :=
      {H₁ | ∀ k : Fin P.m, c_giant * n ≤ (largestComponentCardType H₁ k : ℝ)}
    let Good₂ : Set (SimpleGraph (P.Vertex n)) :=
      {H₂ | ∀ x : P.Vertex n, Real.log n < ((twoBallSet H₂ x).card : ℝ)}
    ((P.measure (fun _ ↦ p₁) n).prod ((P.measure (fun _ ↦ p₂) n).prod
      ((exploreMeasure P p₃ n).prod (P.measure (fun _ ↦ p₄) n)))).real
      {z | ¬ (z.1 ⊔ z.2.1 ⊔ z.2.2.1.1 ⊔ z.2.2.2).Connected} ≤
      (P.measure (fun _ ↦ p₁) n).real Good₁ᶜ + (P.measure (fun _ ↦ p₂) n).real Good₂ᶜ +
        (Fintype.card (P.Vertex n) : ℝ) * (4 * (n : ℝ) ^ (-(3 : ℝ))) := by
  classical
  intro Good₁ Good₂; let _ := hneV
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let ν₁ := P.measure (fun _ ↦ p₁) n; let ν₂ := P.measure (fun _ ↦ p₂) n
  let ν₃e := exploreMeasure P p₃ n; let ν₄ := P.measure (fun _ ↦ p₄) n
  let μ_prod := ν₁.prod (ν₂.prod (ν₃e.prod ν₄)); let t_n : ℕ := ⌊Real.sqrt n⌋₊
  let Good₁_fin := Finset.univ.filter (· ∈ Good₁); let Good₂_fin := Finset.univ.filter (· ∈ Good₂)
  let C₁ : SimpleGraph (P.Vertex n) → Finset (P.Vertex n) := fun H₁ ↦
    (Set.toFinite (largestComponentSet H₁)).toFinset
  let Sx : SimpleGraph (P.Vertex n) → P.Vertex n → SimpleGraph (P.Vertex n) →
      Finset (P.Vertex n) := fun H₂ x G₃ ↦ let A₀ := twoBallSet H₂ x
    if c_lo * (t_n : ℝ) * Real.log n ≤ (A₀.card : ℝ) then A₀ else lowerActive G₃ A₀ (1 / 2) t_n
  let Bgraph : SimpleGraph (P.Vertex n) → SimpleGraph (P.Vertex n) → P.Vertex n →
      Set (SimpleGraph (P.Vertex n) × SimpleGraph (P.Vertex n)) := fun H₁ H₂ x ↦
    {q | c_lo * (t_n : ℝ) * Real.log n ≤ ((Sx H₂ x q.1).card : ℝ) ∧
      Disjoint (Sx H₂ x q.1) (C₁ H₁) ∧ ∀ u ∈ Sx H₂ x q.1, ∀ v ∈ C₁ H₁, ¬ q.2.Adj u v}
  let Bad₃₄ : SimpleGraph (P.Vertex n) → SimpleGraph (P.Vertex n) → P.Vertex n →
      Set (ExploreSample P n × SimpleGraph (P.Vertex n)) := fun H₁ H₂ x ↦
    (badExploreSet P (twoBallSet H₂ x) c_lo c_hi ×ˢ Set.univ) ∪
      ((Prod.map Prod.fst id) ⁻¹' Bgraph H₁ H₂ x)
  have hC₁_reach : ∀ H₁ u, u ∈ C₁ H₁ → ∀ v ∈ C₁ H₁, H₁.Reachable u v := fun H₁ u hu v hv ↦ by
    have hu' : u ∈ (largestComponent H₁).supp :=
      largestComponentSet_eq_supp H₁ ▸ (Set.Finite.mem_toFinset _).mp hu
    have hv' : v ∈ (largestComponent H₁).supp :=
      largestComponentSet_eq_supp H₁ ▸ (Set.Finite.mem_toFinset _).mp hv
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu' hv'
    exact SimpleGraph.ConnectedComponent.exact (hu'.trans hv'.symm)
  have hC₁_card : ∀ H₁ k, (C₁ H₁ ∩ P.typeSet n k).card = largestComponentCardType H₁ k :=
    fun H₁ k ↦ by rw [largestComponentCardType_def, ← Set.ncard_coe_finset, Finset.coe_inter,
      Set.Finite.coe_toFinset]
  have hcover : {z : SimpleGraph (P.Vertex n) × SimpleGraph (P.Vertex n) ×
        ExploreSample P n × SimpleGraph (P.Vertex n) |
        ¬ (z.1 ⊔ z.2.1 ⊔ z.2.2.1.1 ⊔ z.2.2.2).Connected} ⊆
      (Good₁ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Good₂ᶜ ×ˢ Set.univ)) ∪
        ⋃ x : P.Vertex n, ⋃ H₁ ∈ Good₁_fin, ⋃ H₂ ∈ Good₂_fin,
          ({H₁} : Set _) ×ˢ (({H₂} : Set _) ×ˢ Bad₃₄ H₁ H₂ x) := by
    rintro ⟨H₁, H₂, ω, H₄⟩ hz
    by_cases h1 : H₁ ∈ Good₁; swap; · exact Or.inl (Or.inl ⟨h1, trivial⟩)
    by_cases h2 : H₂ ∈ Good₂; swap; · exact Or.inl (Or.inr ⟨trivial, h2, trivial⟩)
    refine Or.inr ?_
    obtain ⟨z₀, hz₀⟩ : (C₁ H₁).Nonempty := by
      have hc1 : (1 : ℝ) ≤ ((C₁ H₁ ∩ P.typeSet n ⟨0, P.hm⟩).card : ℝ) := by
        rw [hC₁_card]; exact hgiant_one.trans (h1 ⟨0, P.hm⟩)
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by exact_mod_cast lt_of_lt_of_le zero_lt_one hc1)
      exact ⟨z, (Finset.mem_inter.mp hz).1⟩
    obtain ⟨x, hx⟩ : ∃ x : P.Vertex n, ¬ (H₁ ⊔ H₂ ⊔ ω.1 ⊔ H₄).Reachable x z₀ := by
      by_contra hcon; push Not at hcon; exact hz ⟨fun u v ↦ (hcon u).trans (hcon v).symm⟩
    refine Set.mem_iUnion.mpr ⟨x, Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩) ⟨rfl, rfl, ?_⟩)⟩
    by_contra hnot; rw [Set.mem_union] at hnot; push Not at hnot
    obtain ⟨hSx_card, hSx_reach⟩ := lower_active_reach_and_card P hconn H₂ x ω hcap
      fun hb ↦ hnot.1 ⟨hb, trivial⟩
    have hG₁ : H₁ ≤ H₁ ⊔ H₂ ⊔ ω.1 ⊔ H₄ := le_sup_left.trans (le_sup_left.trans le_sup_left)
    have hG₂₃ : H₂ ⊔ ω.1 ≤ H₁ ⊔ H₂ ⊔ ω.1 ⊔ H₄ :=
      sup_le ((le_sup_right.trans le_sup_left).trans le_sup_left) (le_sup_right.trans le_sup_left)
    by_cases hdisj : Disjoint (Sx H₂ x ω.1) (C₁ H₁)
    · have ⟨u, hu, v, hv, huv⟩ : ∃ u ∈ Sx H₂ x ω.1, ∃ v ∈ C₁ H₁, H₄.Adj u v := by
        by_contra hnone; push Not at hnone; exact hnot.2 ⟨hSx_card, hdisj, hnone⟩
      exact hx (((hSx_reach u hu).mono hG₂₃).trans
        ((huv.reachable.mono le_sup_right).trans ((hC₁_reach H₁ v hv z₀ hz₀).mono hG₁)))
    · obtain ⟨u, huS, huC⟩ := Finset.not_disjoint_iff.mp hdisj
      exact hx (((hSx_reach u huS).mono hG₂₃).trans ((hC₁_reach H₁ u huC z₀ hz₀).mono hG₁))
  have hBad₃₄_le : ∀ H₁ ∈ Good₁_fin, ∀ H₂ ∈ Good₂_fin, ∀ x : P.Vertex n,
      (ν₃e.prod ν₄).real (Bad₃₄ H₁ H₂ x) ≤ 4 * (n : ℝ) ^ (-(3 : ℝ)) := by
    intro H₁ hH₁ H₂ hH₂ x
    have hH₁' := (Finset.mem_filter.mp hH₁).2; have hH₂' := (Finset.mem_filter.mp hH₂).2
    have hpre_map : (ν₃e.prod ν₄).real ((Prod.map Prod.fst id) ⁻¹' Bgraph H₁ H₂ x) =
        ((P.measure (fun _ ↦ p₃) n).prod ν₄).real (Bgraph H₁ H₂ x) := by
      rw [measureReal_def, measureReal_def,
        ← Measure.map_apply (measurable_fst.prodMap measurable_id) (Set.toFinite _).measurableSet,
        ← Measure.map_prod_map ν₃e ν₄ measurable_fst measurable_id, exploreMeasure_map_fst,
        Measure.map_id]
    let ν₃ := P.measure (fun _ ↦ p₃) n
    let G₃_fin := (Finset.univ : Finset (SimpleGraph (P.Vertex n))).filter fun G₃ ↦
      c_lo * (t_n : ℝ) * Real.log n ≤ ((Sx H₂ x G₃).card : ℝ) ∧ Disjoint (Sx H₂ x G₃) (C₁ H₁)
    have hBg_le : (ν₃.prod ν₄).real (Bgraph H₁ H₂ x) ≤ (n : ℝ) ^ (-(3 : ℝ)) := by
      rw [show Bgraph H₁ H₂ x = ⋃ G₃ ∈ G₃_fin, ({G₃} : Set (SimpleGraph (P.Vertex n))) ×ˢ
          {H₄ | ∀ u ∈ Sx H₂ x G₃, ∀ v ∈ C₁ H₁, ¬ H₄.Adj u v} by
        ext ⟨G₃, H₄⟩; simp [Bgraph, G₃_fin, and_assoc]]
      have hterm : ∀ G₃ ∈ G₃_fin, (ν₃.prod ν₄).real (({G₃} : Set _) ×ˢ
          {H₄ | ∀ u ∈ Sx H₂ x G₃, ∀ v ∈ C₁ H₁, ¬ H₄.Adj u v}) ≤
          ν₃.real {G₃} * (n : ℝ) ^ (-(3 : ℝ)) := fun G₃ hG₃ ↦ by
        rw [measureReal_prod_prod]; have hG₃' := (Finset.mem_filter.mp hG₃).2
        exact mul_le_mul_of_nonneg_left (hbridge _ _ hG₃'.2 hG₃'.1
          fun l ↦ hC₁_card H₁ l ▸ hH₁' l) measureReal_nonneg
      exact (measureReal_biUnion_finset_le G₃_fin _).trans ((Finset.sum_le_sum hterm).trans
        (sum_measureReal_singleton_mul_le G₃_fin (fun _ _ ↦ MeasurableSet.singleton _)
          (Real.rpow_nonneg hnr.le _)))
    have hbad3_b : (ν₃e.prod ν₄).real (badExploreSet P (twoBallSet H₂ x) c_lo c_hi ×ˢ Set.univ) ≤
        3 * (n : ℝ) ^ (-(3 : ℝ)) := by
      rw [measureReal_prod_prod, show ν₄.real Set.univ = 1 by simp [Measure.real], mul_one]
      exact hbad3 (twoBallSet H₂ x) (hH₂' x)
    exact (measureReal_union_le _ _).trans (by linarith)
  have htriple_le := prod3_union_le P n ν₁ ν₂ (ν₃e.prod ν₄) Good₁_fin Good₂_fin Bad₃₄
    (by positivity) hBad₃₄_le
  have h12 : μ_prod.real (Good₁ᶜ ×ˢ Set.univ) + μ_prod.real (Set.univ ×ˢ (Good₂ᶜ ×ˢ Set.univ)) =
      ν₁.real Good₁ᶜ + ν₂.real Good₂ᶜ := by
    rw [measureReal_prod_prod, measureReal_prod_prod, measureReal_prod_prod]; simp [Measure.real]
  exact (measureReal_mono hcover (measure_ne_top _ _)).trans
    (((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)).trans
      (by linarith))

/-- Supercritical connectivity for finite-type inhomogeneous random graphs: when
`P.IsConnectedCollapsed` and `1 < α * P.bMin`, `G(n, m, a, c, α log n / n)` is connected with
high probability. -/
theorem main_thm_connectivity_1_supercritical (P : GraphModelParams)
    (hconn : P.IsConnectedCollapsed) {α : ℝ} (hsup : 1 < α * P.bMin) :
    Whp (P.measure fun m ↦ α * Real.log m / m) fun _ ↦ {G | G.Connected} := by
  have hb : 0 < P.bMin :=
    lt_of_le_of_ne P.bMin_nonneg fun h ↦ by rw [← h, mul_zero] at hsup; linarith
  have hα : 0 < α := pos_of_mul_pos_left (zero_lt_one.trans hsup) hb.le
  have hμ : 0 < P.perronRoot := hb.trans_le P.bMin_le_perronRoot
  let lam₁ : ℝ := 2 / P.perronRoot; have hlam₁ : 0 < lam₁ := div_pos zero_lt_two hμ
  have hsup₁ : 1 < P.perronRoot * lam₁ := by
    rw [show P.perronRoot * lam₁ = 2 from mul_div_cancel₀ 2 hμ.ne']; norm_num
  let α₂ : ℝ := (1 / P.bMin + α) / 2
  have hα₂_sup : 1 < α₂ * P.bMin := (div_lt_iff₀ hb).mp (by
    dsimp [α₂]; linarith [(div_lt_iff₀ hb).mpr hsup])
  have hα₂ : 0 < α₂ := pos_of_mul_pos_left (zero_lt_one.trans hα₂_sup) hb.le
  let α₃ : ℝ := (α - α₂) / 4; let α₄ : ℝ := (α - α₂) / 4
  have h1b : 1 / P.bMin < α := (div_lt_iff₀ hb).mpr hsup
  have hα₃ : 0 < α₃ := by dsimp [α₃, α₂]; linarith
  have hα₄ : 0 < α₄ := by dsimp [α₄, α₂]; linarith
  obtain ⟨c_giant, hc_giant, hGood₁_tend⟩ := tendsto_good1_compl_zero P hconn hlam₁ hsup₁
  have hGood₂_tend := tendsto_good2_compl_zero P hb hα₂_sup
  let c_lo : ℝ := (1 / 8 : ℝ) * α₃ * P.perronRoot * P.uMin * (1 - Real.exp (-1))
  let c_hi : ℝ := P.uMax * α₃ * P.perronRoot * (Real.exp 1 - 1) + 1
  have huMin := P.uMin_pos hconn
  have hc_lo : 0 < c_lo := by
    have : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    dsimp [c_lo]; positivity
  have hc_hi : 0 < c_hi := by
    have : 0 ≤ P.uMax := (P.perronVec_nonneg ⟨0, P.hm⟩).trans (P.perronVec_le_uMax ⟨0, P.hm⟩)
    have : 0 ≤ Real.exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp zero_le_one)
    dsimp [c_hi]; positivity
  let C_vert : ℝ := 4 * ∑ k : Fin P.m, P.a k
  have hvert_lim : Tendsto (fun n : ℕ ↦
      (Fintype.card (P.Vertex n) : ℝ) * (4 * (n : ℝ) ^ (-(3 : ℝ)))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n : ℕ ↦ C_vert * (n : ℝ) ^ (-(2 : ℝ))) atTop (𝓝 0) from by
        simpa using tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop
          (by norm_num : (0 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop))
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine (mul_le_mul_of_nonneg_right (card_vertex_le P n) (by positivity)).trans_eq ?_
    rw [show ((∑ k : Fin P.m, P.a k) * n) * (4 * (n : ℝ) ^ (-(3 : ℝ))) =
      C_vert * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(3 : ℝ))) by
        rw [Real.rpow_one]; dsimp [C_vert]; ring, ← Real.rpow_add hnr]; congr 2; norm_num
  have hcompl_le : ∀ᶠ n : ℕ in atTop,
      (P.measure (fun m ↦ α * Real.log m / m) n).real {G | ¬ G.Connected} ≤
      (P.measure (fun m ↦ lam₁ / m) n).real
        {H₁ | ∀ k : Fin P.m, c_giant * n ≤ (largestComponentCardType H₁ k : ℝ)}ᶜ +
      (P.measure (fun m ↦ α₂ * Real.log m / m) n).real
        {H₂ | ∀ x : P.Vertex n, Real.log n < ((twoBallSet H₂ x).card : ℝ)}ᶜ +
      (Fintype.card (P.Vertex n) : ℝ) * (4 * (n : ℝ) ^ (-(3 : ℝ))) := by
    filter_upwards [eventually_ge_atTop 2, P.eventually_nonempty_vertex,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
        (lam₁ / ((α - α₂) / 2)),
      (tendsto_natCast_atTop_atTop.atTop_mul_const hc_giant).eventually_ge_atTop 1,
      eventually_prob_bad3_le P hconn hμ hα₃,
      eventually_sqrt_mul_log_le P hconn (add_pos hc_lo hc_hi).le,
      prob_no_edge_between_Sx_C1_le P hb hc_lo hc_giant hα₄]
      with n hn hneV hlog_spr hgiant_one hbad3 hcap hbridge
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hp_sum : lam₁ / n + α₂ * Real.log n / n + α₃ * Real.log n / n +
        α₄ * Real.log n / n ≤ α * Real.log n / n := by
      have h1 : lam₁ ≤ ((α - α₂) / 2) * Real.log n :=
        (div_le_iff₀' (by dsimp [α₂]; linarith)).mp hlog_spr
      rw [show lam₁ / n + α₂ * Real.log n / n + α₃ * Real.log n / n + α₄ * Real.log n / n =
        (lam₁ + α₂ * Real.log n + α₃ * Real.log n + α₄ * Real.log n) / n by ring]
      exact div_le_div_of_nonneg_right (by dsimp only [α₃, α₄] at *; linarith) hnr.le
    exact (measure_not_connected_le_prod4 P n (div_nonneg hlam₁.le hnr.le)
      (div_nonneg (mul_nonneg hα₂.le hlog_nn) hnr.le)
      (div_nonneg (mul_nonneg hα₃.le hlog_nn) hnr.le)
      (div_nonneg (mul_nonneg hα₄.le hlog_nn) hnr.le) hp_sum).trans
      (prod4_not_connected_le P hconn (by omega) hneV
        (hgiant_one.trans_eq (mul_comm _ _)) hbad3 hcap hbridge)
  rw [whp_iff_compl_tendsto_zero _ _ fun _ ↦ (Set.toFinite _).measurableSet]
  simpa [Set.compl_ofPred] using tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hGood₁_tend.add hGood₂_tend).add hvert_lim)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hcompl_le

/-- Complete connectivity phase-transition dichotomy for finite-type inhomogeneous random graphs:
for `0 < α` and `P.IsConnectedCollapsed`, `G(n, m, a, c, α log n / n)` is disconnected w.h.p. when
`α * P.bMin < 1` and connected w.h.p. when `1 < α * P.bMin`. -/
theorem main_thm_connectivity_1 (P : GraphModelParams) (hconn : P.IsConnectedCollapsed)
    {α : ℝ} (hα : 0 < α) :
    (α * P.bMin < 1 →
        Whp (P.measure fun m ↦ α * Real.log m / m) fun _ ↦ {G | ¬ G.Connected}) ∧
      (1 < α * P.bMin →
        Whp (P.measure fun m ↦ α * Real.log m / m) fun _ ↦ {G | G.Connected}) :=
  ⟨fun hsub ↦ main_thm_connectivity_1_subcritical P hα hsub,
    fun hsup ↦ main_thm_connectivity_1_supercritical P hconn hsup⟩

/-- Connectivity phase-transition dichotomy for the homogeneous Erdős–Rényi random graph
`G(Fin n, clampedProb (c * Real.log n / n))` (`c > 0`): disconnected w.h.p. for `c < 1` and
connected w.h.p. for `1 < c`. -/
theorem thm_homo_connected {c : ℝ} (hc0 : 0 < c) :
    (c < 1 → Whp (fun n ↦ G(Fin n, clampedProb (c * Real.log n / n)))
        fun _ ↦ {G | ¬ G.Connected}) ∧
      (1 < c → Whp (fun n ↦ G(Fin n, clampedProb (c * Real.log n / n)))
        fun _ ↦ {G | G.Connected}) := by
  have hmain := main_thm_connectivity_1 homogeneousParams isConnectedCollapsed_homogeneousParams hc0
  rw [bMin_homogeneousParams, mul_one] at hmain
  rw [whp_binomialRandom_iff_homogeneousParams, whp_binomialRandom_iff_homogeneousParams]
  simpa only [Set.mem_ofPred_eq, connected_comap_iff] using hmain

end ConnectivityPhaseTransition

/-! ### 4. Non-Vacuity Witness -/

section Witnesses

private lemma bMin_sampleTwoTypeParams : sampleTwoTypeParams.bMin = 2 := by
  have hb0 : sampleTwoTypeParams.bVec ⟨0, sampleTwoTypeParams.hm⟩ = 2 := by
    rw [GraphModelParams.bVec_def]
    change ∑ l : Fin 2, (![1, 2] : Fin 2 → ℝ) l * ![![0, 1], ![1, 1]] 0 l = 2
    simp [Fin.sum_univ_two]
  have hb1 : sampleTwoTypeParams.bVec ⟨1, by decide⟩ = 3 := by
    rw [GraphModelParams.bVec_def]
    change ∑ l : Fin 2, (![1, 2] : Fin 2 → ℝ) l * ![![0, 1], ![1, 1]] 1 l = 3
    simp [Fin.sum_univ_two]; norm_num
  rw [GraphModelParams.bMin_def]
  exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ _)).trans_eq hb0)
    (Finset.le_inf' _ _ fun k _ ↦ by fin_cases k <;> linarith [hb0, hb1])

/-- Non-vacuity witness exercising `main_thm_connectivity_1_supercritical`,
`main_thm_connectivity_1`, and `thm_homo_connected` on `sampleTwoTypeParams` (where `bMin = 2`) and
on `G(Fin n, clampedProb (2 * log n / n))`. -/
theorem witness_connectivitySupercritical_sampleTwoTypeParams :
    sampleTwoTypeParams.bMin = 2 ∧
      Whp (sampleTwoTypeParams.measure fun m ↦ (1 : ℝ) * Real.log m / m)
        (fun _ ↦ {G | G.Connected}) ∧
      Whp (sampleTwoTypeParams.measure fun m ↦ (1 / 4 : ℝ) * Real.log m / m)
        (fun _ ↦ {G | ¬ G.Connected}) ∧
      Whp (fun n ↦ G(Fin n, clampedProb (2 * Real.log n / n)))
        (fun _ ↦ {G | G.Connected}) := by
  have hb := bMin_sampleTwoTypeParams
  have h1 := main_thm_connectivity_1 sampleTwoTypeParams isConnectedCollapsed_sampleTwoTypeParams
    (by norm_num : (0 : ℝ) < 1)
  have h2 := main_thm_connectivity_1 sampleTwoTypeParams isConnectedCollapsed_sampleTwoTypeParams
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hh := thm_homo_connected (by norm_num : (0 : ℝ) < 2)
  exact ⟨hb, h1.2 (by rw [hb]; norm_num), h2.1 (by rw [hb]; norm_num), hh.2 (by norm_num)⟩

end Witnesses

end Papers.arxiv_2411_02898
