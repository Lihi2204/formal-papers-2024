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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2411_02898.ChangingVertexType
public import Papers.arxiv_2411_02898.SupercriticalSteps12

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Process.Stopping
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Supercritical Multi-Hop Bridge and Generic Excluded Explorations

This module provides the multi-hop `collapsedGraph` bridge and generic `ExploreAdapter` tail
machinery for Step 3 of the supercritical phase (`MultiGraph.tex` Section 3.2):

1. **Multi-hop `collapsedGraph` bridge**: `freePairs`,
   `measureReal_inter_eq_mul_of_disjoint_edges`, `prob_not_reachable_between_sets_le`, and
   `prob_not_reachable_between_sets_le_rpow`, showing that disjoint vertex sets of size
   `Ω(n^(2/3))` avoid an `o(n)` excluded set with probability `1 - exp(-Ω(n^(1/3)))`.
2. **Generic `ExploreAdapter` tail wrappers**: `isStoppingTime_adStopTime`,
   `exploreTraj_disjoint_of_mask_sdiff`, `revealedPairsAd_subset_freePairs`,
   `prob_adWalk_add_ITerm_ge_le`, `prob_adWalk_sub_init_le_le`,
   `prob_adWalk_sub_init_le_and_le_stop_le`, and `prob_adWalk_hitZero_unstopped_le`.

## Source correspondence

Corresponds to `MultiGraph.tex` (`arXiv:2411.02898`) Section 3.2,
Step 3.
-/

public section

namespace Papers.arxiv_2411_02898

open Filter MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators ENNReal NNReal Topology Matrix

/-! ### 1. Disjoint-Edge Independence and Multi-Hop `collapsedGraph` Bridge -/

section BridgeSection

/-- Non-diagonal unordered pairs of vertices in `V` with neither endpoint in `K`. -/
@[expose] noncomputable def freePairs (V : Type*) [Fintype V] [DecidableEq V] (K : Finset V) :
    Finset (Sym2 V) :=
  @Finset.filter (Sym2 V) (fun e ↦ ∀ v ∈ K, v ∉ e) (Classical.decPred _)
    (SimpleGraph.nonDiagSym2Finset V)

/-- Definitional unfolding of `freePairs`. -/
theorem freePairs_def (V : Type*) [Fintype V] [DecidableEq V] (K : Finset V) :
    freePairs V K =
      @Finset.filter (Sym2 V) (fun e ↦ ∀ v ∈ K, v ∉ e) (Classical.decPred _)
        (SimpleGraph.nonDiagSym2Finset V) := rfl

@[simp]
theorem mem_freePairs_iff {V : Type*} [Fintype V] [DecidableEq V] {K : Finset V}
    {e : Sym2 V} : e ∈ freePairs V K ↔ ¬ e.IsDiag ∧ ∀ v ∈ K, v ∉ e := by
  classical
  simp [freePairs_def, SimpleGraph.mem_nonDiagSym2Finset_iff]

theorem freePairs_nonDiag {V : Type*} [Fintype V] [DecidableEq V] (K : Finset V) :
    ∀ e ∈ freePairs V K, ¬ e.IsDiag := fun _ he ↦ (mem_freePairs_iff.mp he).1

/-- Events supported on disjoint edge sets are independent under
`SimpleGraph.inhomogeneousRandomMeasure`. -/
theorem measureReal_inter_eq_mul_of_disjoint_edges {V : Type*} [Fintype V]
    (q : Sym2 V → unitInterval) (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    {A B : Set (SimpleGraph V)}
    (hA : ∀ G₁ G₂ : SimpleGraph V,
      (∀ e ∉ E, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) → (G₁ ∈ A ↔ G₂ ∈ A))
    (hB : ∀ G₁ G₂ : SimpleGraph V,
      (∀ e ∈ E, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) → (G₁ ∈ B ↔ G₂ ∈ B)) :
    (SimpleGraph.inhomogeneousRandomMeasure V q).real (A ∩ B) =
      (SimpleGraph.inhomogeneousRandomMeasure V q).real A *
        (SimpleGraph.inhomogeneousRandomMeasure V q).real B := by
  classical
  let μ := SimpleGraph.inhomogeneousRandomMeasure V q
  let mkG : (E → Bool) → SimpleGraph V := fun b ↦
    SimpleGraph.fromEdgeSet {e | ∃ h : e ∈ E, b ⟨e, h⟩ = true}
  have hmk : ∀ (G : SimpleGraph V) (e : Sym2 V), e ∈ E →
      (e ∈ (mkG fun f ↦ @decide (f.1 ∈ G.edgeSet) (Classical.propDecidable _)).edgeSet ↔
        e ∈ G.edgeSet) := fun G e he ↦ by
    induction e using Sym2.ind with | _ u v =>
    simp only [mkG, SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq,
      ne_eq, decide_eq_true_eq]
    refine ⟨fun ⟨⟨_, h⟩, _⟩ ↦ h, fun hG ↦ ⟨⟨he, hG⟩, fun heq ↦ ?_⟩⟩
    exact hE s(u, v) he (by rw [heq]; simp)
  let Φ : (E → Bool) → ℝ := fun b ↦ if mkG b ∈ B then 1 else 0
  have hΦ_eq : ∀ G : SimpleGraph V,
      Φ (fun e ↦ @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _)) =
        B.indicator (fun _ ↦ (1 : ℝ)) G := fun G ↦ by
    have hiff : mkG (fun e ↦ @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _)) ∈ B ↔
        G ∈ B := hB _ G (fun e he ↦ hmk G e he)
    by_cases hG : G ∈ B
    · simp [Φ, hiff.mpr hG, Set.indicator_of_mem hG]
    · simp [Φ, mt hiff.mp hG, Set.indicator_of_notMem hG]
  have hAB : ∀ S : Set (SimpleGraph V),
      (∀ G₁ G₂ : SimpleGraph V,
        (∀ e ∉ E, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) → (G₁ ∈ S ↔ G₂ ∈ S)) →
      μ.real (S ∩ B) = μ.real S * ∫ b : E → Bool, Φ b ∂(Measure.pi fun e : E ↦
        ProbabilityTheory.bernoulliMeasure true false (q e.1)) := fun S hS ↦ by
    have hsplit := integral_indicator_mul_inhomogeneousRandomMeasure_split q E hE hS Φ
    have hlhs : ∫ G in S, Φ (fun e ↦ @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _)) ∂μ =
        μ.real (S ∩ B) := by
      simp_rw [hΦ_eq]
      rw [← integral_indicator (Set.toFinite S).measurableSet]
      have hind : ∀ G, S.indicator (B.indicator (fun _ ↦ (1 : ℝ))) G =
          (S ∩ B).indicator (fun _ ↦ (1 : ℝ)) G := fun G ↦ by
        by_cases h1 : G ∈ S <;> by_cases h2 : G ∈ B <;> simp [h1, h2]
      simp_rw [hind, integral_indicator (Set.toFinite (S ∩ B)).measurableSet,
        setIntegral_const, smul_eq_mul, mul_one]
    exact hlhs.symm.trans hsplit
  have hB_eq : μ.real B = ∫ b : E → Bool, Φ b ∂(Measure.pi fun e : E ↦
      ProbabilityTheory.bernoulliMeasure true false (q e.1)) := by
    have h1 := hAB Set.univ (fun _ _ _ ↦ Iff.rfl)
    rw [Set.univ_inter, show μ.real Set.univ = 1 by simp [Measure.real], one_mul] at h1
    exact h1
  rw [hAB A hA, hB_eq]

private lemma exists_pos_type_path (P : GraphModelParams) (hconn : P.IsConnectedCollapsed)
    (hpos : 0 < P.perronRoot) (k l : Fin P.m) :
    ∃ L : ℕ, 1 ≤ L ∧ L ≤ P.m ∧ ∃ f : ℕ → Fin P.m,
      f 0 = k ∧ f L = l ∧ ∀ i < L, 0 < P.c (f i) (f (i + 1)) := by
  classical
  rcases eq_or_ne P.m 1 with hm1 | hmne
  · let z : Fin P.m := ⟨0, P.hm⟩
    have hkz : k = z := Fin.ext (by omega)
    have hlz : l = z := Fin.ext (by omega)
    have hnz : P.perronVec z ≠ 0 := fun hz0 ↦ P.perronVec_ne_zero (funext fun x ↦ by
      rw [show x = z from Fin.ext (by omega), hz0]; rfl)
    have hz_pos : 0 < P.perronVec z := lt_of_le_of_ne (P.perronVec_nonneg z) hnz.symm
    have hrow := congrFun P.lambdaMatrix_mulVec_perronVec z
    have huniv : (Finset.univ : Finset (Fin P.m)) = {z} := by
      ext x; simp [Fin.ext_iff, z]; omega
    have hsum : (P.lambdaMatrix *ᵥ P.perronVec) z = P.a z * P.c z z * P.perronVec z := by
      rw [Matrix.mulVec, dotProduct, huniv, Finset.sum_singleton, P.lambdaMatrix_apply]
    rw [hsum, Pi.smul_apply, smul_eq_mul] at hrow
    have hc_pos : 0 < P.c z z := by
      by_contra hle
      have h0 : P.c z z = 0 := le_antisymm (not_lt.mp hle) (P.hc_nonneg z z)
      rw [h0, mul_zero, zero_mul] at hrow
      linarith [mul_pos hpos hz_pos]
    refine ⟨1, le_rfl, P.hm, fun _ ↦ z, hkz.symm, hlz.symm, fun _ _ ↦ hc_pos⟩
  · have hm2 : 2 ≤ P.m := by have := P.hm; omega
    by_cases hkl : k = l
    · subst hkl
      obtain ⟨k', hkk'⟩ : ∃ k' : Fin P.m, k ≠ k' := by
        by_cases hk0 : k.1 = 0
        · exact ⟨⟨1, hm2⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
        · exact ⟨⟨0, P.hm⟩, fun h ↦ hk0 (congrArg Fin.val h)⟩
      obtain ⟨w₀⟩ := hconn.preconnected k k'
      cases w₀ with
      | nil => exact absurd rfl hkk'
      | @cons _ u _ hku _ =>
        have hku_ne : k ≠ u := (P.collapsedGraph_adj k u).mp hku |>.1
        have hku_pos : 0 < P.c k u := (P.collapsedGraph_adj k u).mp hku |>.2
        obtain ⟨w₁⟩ := hconn.preconnected u k
        let p := w₁.toPath
        have hp_lt : p.1.length < P.m := by
          simpa using p.2.length_lt
        have hp_pos : 1 ≤ p.1.length := by
          cases hpw : p.1 with
          | nil => exact absurd (by simp) hku_ne.symm
          | cons _ _ => simp
        refine ⟨1 + p.1.length, by omega, by omega,
          fun i ↦ if i = 0 then k else p.1.getVert (i - 1), rfl, ?_, fun i hi ↦ ?_⟩
        · simp [p.1.getVert_length]
        · by_cases hi0 : i = 0
          · subst hi0; simp [p.1.getVert_zero, hku_pos]
          · have hi' : i - 1 < p.1.length := by omega
            have hadj := p.1.adj_getVert_succ hi'
            rw [show i - 1 + 1 = i by omega] at hadj
            have hi1 : i + 1 ≠ 0 := by omega
            simp only [hi0, ↓reduceIte, hi1, Nat.add_sub_cancel]
            exact ((P.collapsedGraph_adj _ _).mp hadj).2
    · obtain ⟨w⟩ := hconn.preconnected k l
      let p := w.toPath
      have hp_lt : p.1.length < P.m := by simpa using p.2.length_lt
      have hp_pos : 1 ≤ p.1.length := by
        cases hpw : p.1 with
        | nil => exact absurd (by simp) hkl
        | cons _ _ => simp
      refine ⟨p.1.length, hp_pos, hp_lt.le, fun i ↦ p.1.getVert i, p.1.getVert_zero,
        p.1.getVert_length, fun i hi ↦ ((P.collapsedGraph_adj _ _).mp (p.1.adj_getVert_succ hi)).2⟩

private noncomputable def disjointChunk {P : GraphModelParams} {n : ℕ}
    (T : Finset (P.Vertex n)) (K i : ℕ) (hi : i < K) : Finset (P.Vertex n) :=
  let q := T.card / K
  (Finset.univ : Finset (Fin q)).map
    ⟨fun j ↦ (T.orderEmbOfFin rfl) ⟨i * q + j.1, by
      have h1 : (i + 1) * q ≤ K * q := Nat.mul_le_mul_right q hi
      have h2 : K * q ≤ T.card := Nat.mul_div_le T.card K
      have h3 : (i + 1) * q = i * q + q := by ring
      omega⟩,
     fun j₁ j₂ h ↦ Fin.ext (by
      have hinj := (T.orderEmbOfFin rfl).injective h
      simp only [Fin.ext_iff] at hinj
      omega)⟩

private lemma disjointChunk_subset {P : GraphModelParams} {n : ℕ}
    (T : Finset (P.Vertex n)) {K i : ℕ} (hi : i < K) :
    disjointChunk T K i hi ⊆ T := fun x hx ↦ by
  rw [disjointChunk, Finset.mem_map] at hx
  obtain ⟨j, -, rfl⟩ := hx
  exact Finset.orderEmbOfFin_mem T rfl _

private lemma card_disjointChunk {P : GraphModelParams} {n : ℕ}
    (T : Finset (P.Vertex n)) {K i : ℕ} (hi : i < K) :
    (disjointChunk T K i hi).card = T.card / K := by
  simp [disjointChunk]

private lemma disjoint_disjointChunk {P : GraphModelParams} {n : ℕ}
    (T : Finset (P.Vertex n)) {K i₁ i₂ : ℕ} (hi₁ : i₁ < K) (hi₂ : i₂ < K) (hne : i₁ ≠ i₂) :
    Disjoint (disjointChunk T K i₁ hi₁) (disjointChunk T K i₂ hi₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [disjointChunk, Finset.mem_map] at hx₁ hx₂
  obtain ⟨j₁, -, rfl⟩ := hx₁
  obtain ⟨j₂, -, heq⟩ := hx₂
  have hinj := (T.orderEmbOfFin rfl).injective heq
  simp only [Fin.ext_iff] at hinj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmul : (i₁ + 1) * (T.card / K) ≤ i₂ * (T.card / K) := Nat.mul_le_mul_right _ hlt
    have : (i₁ + 1) * (T.card / K) = i₁ * (T.card / K) + (T.card / K) := by ring
    omega
  · have hmul : (i₂ + 1) * (T.card / K) ≤ i₁ * (T.card / K) := Nat.mul_le_mul_right _ hgt
    have : (i₂ + 1) * (T.card / K) = i₂ * (T.card / K) + (T.card / K) := by ring
    omega

private lemma exists_type_card_ge_div {P : GraphModelParams} {n : ℕ} (S : Finset (P.Vertex n)) :
    ∃ k : Fin P.m, S.card ≤ P.m * (S ∩ P.typeSet n k).card := by
  classical
  have hsum : ∑ l : Fin P.m, (S ∩ P.typeSet n l).card = S.card := by
    rw [← Finset.card_biUnion fun _ _ _ _ hne ↦
      (P.disjoint_typeSet n hne).mono Finset.inter_subset_right Finset.inter_subset_right]
    refine congrArg Finset.card (Finset.ext fun x ↦ ?_)
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, P.mem_typeSet_iff, true_and]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨x.type, hx, rfl⟩⟩
  by_contra hnot; push Not at hnot
  have hlt : ∑ l : Fin P.m, P.m * (S ∩ P.typeSet n l).card <
      ∑ _l : Fin P.m, S.card :=
    Finset.sum_lt_sum_of_nonempty P.univ_nonempty fun l _ ↦ hnot l
  rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_comm P.m S.card] at hlt
  exact lt_irrefl _ hlt

private lemma one_sub_pow_le_one_sub_half_mul {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hkp : (k : ℝ) * p ≤ 1) : 1 - (1 - p) ^ k ≥ (k : ℝ) * p / 2 := by
  have h1 : (1 - p) ^ k ≤ Real.exp (-(k : ℝ) * p) := by
    calc (1 - p) ^ k ≤ (Real.exp (-p)) ^ k :=
          pow_le_pow_left₀ (sub_nonneg.mpr hp1) (by linarith [Real.add_one_le_exp (-p)]) k
      _ = Real.exp (-(k : ℝ) * p) := by rw [← Real.exp_nat_mul]; congr 1; ring
  let t : ℝ := (k : ℝ) * p
  have ht0 : 0 ≤ t := mul_nonneg (Nat.cast_nonneg k) hp0
  have ht1 : t ≤ 1 := hkp
  have hexp_le : Real.exp (-t) ≤ 1 - t / 2 := by
    let f : ℝ → ℝ := fun u ↦ 1 + u + u ^ 2 / 2 - Real.exp u
    have hderiv : ∀ u : ℝ, HasDerivAt f (1 + u - Real.exp u) u := fun u ↦ by
      have ha : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 u := by simpa using (hasDerivAt_id u).const_add 1
      have hb : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) u u := by
        simpa using (hasDerivAt_pow 2 u).div_const 2
      convert (ha.add hb).sub (Real.hasDerivAt_exp u) using 1
    have hanti : AntitoneOn f (Set.Iic (0 : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
        (((continuous_const.add continuous_id).add ((continuous_id.pow 2).div_const 2)).sub
          Real.continuous_exp |>.continuousOn)
        (fun u _ ↦ (hderiv u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
      rw [interior_Iic] at hu; rw [(hderiv u).deriv]
      linarith [Real.add_one_le_exp u]
    have hle := hanti (Set.mem_Iic.mpr (neg_nonpos.mpr ht0)) (Set.mem_Iic.mpr le_rfl)
      (neg_nonpos.mpr ht0)
    dsimp only [f] at hle; norm_num at hle
    have hsq : t ^ 2 ≤ t := by nlinarith
    linarith
  dsimp only [t] at hexp_le
  rw [neg_mul] at h1
  linarith

private noncomputable def bridgeLayer {P : GraphModelParams} {n : ℕ}
    (U : ℕ → Finset (P.Vertex n)) (G : SimpleGraph (P.Vertex n)) : ℕ → Finset (P.Vertex n)
  | 0 => U 0
  | i + 1 =>
    @Finset.filter (P.Vertex n) (fun v ↦ ∃ u ∈ bridgeLayer U G i, G.Adj u v)
      (Classical.decPred _) (U (i + 1))

private lemma mem_bridgeLayer_succ {P : GraphModelParams} {n : ℕ}
    (U : ℕ → Finset (P.Vertex n)) (G : SimpleGraph (P.Vertex n)) (i : ℕ) {v : P.Vertex n} :
    v ∈ bridgeLayer U G (i + 1) ↔ v ∈ U (i + 1) ∧ ∃ u ∈ bridgeLayer U G i, G.Adj u v := by
  rw [bridgeLayer]
  exact @Finset.mem_filter _ _ (Classical.decPred _) _ _

private lemma bridgeLayer_subset {P : GraphModelParams} {n : ℕ}
    (U : ℕ → Finset (P.Vertex n)) (G : SimpleGraph (P.Vertex n)) (i : ℕ) :
    bridgeLayer U G i ⊆ U i := by
  cases i with
  | zero => exact Finset.Subset.rfl
  | succ i => exact @Finset.filter_subset _ _ (Classical.decPred _) _

private lemma bridgeLayer_walk {P : GraphModelParams} {n : ℕ} (U : ℕ → Finset (P.Vertex n))
    (G : SimpleGraph (P.Vertex n)) :
    ∀ (i : ℕ) {v : P.Vertex n}, v ∈ bridgeLayer U G i →
      ∃ x ∈ U 0, ∃ w : G.Walk x v, ∀ z ∈ w.support, ∃ j ≤ i, z ∈ U j
  | 0, v, hv => ⟨v, hv, SimpleGraph.Walk.nil, fun z hz ↦ by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      exact ⟨0, le_rfl, hz ▸ hv⟩⟩
  | i + 1, v, hv => by
    rw [mem_bridgeLayer_succ] at hv
    obtain ⟨hvU, u, hu, huv⟩ := hv
    obtain ⟨x, hx0, w, hw⟩ := bridgeLayer_walk U G i hu
    refine ⟨x, hx0, w.concat huv, fun z hz ↦ ?_⟩
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · obtain ⟨j, hj, hjU⟩ := hw z hz; exact ⟨j, hj.trans i.le_succ, hjU⟩
    · exact ⟨i + 1, le_rfl, hvU⟩

private noncomputable def bridgeStepEdges {P : GraphModelParams} {n : ℕ}
    (U : ℕ → Finset (P.Vertex n)) (i : ℕ) : Finset (Sym2 (P.Vertex n)) := by
  classical exact (U i ×ˢ U (i + 1)).image fun uv ↦ s(uv.1, uv.2)

private lemma bridgeStepEdges_nonDiag {P : GraphModelParams} {n : ℕ}
    {U : ℕ → Finset (P.Vertex n)} {i : ℕ} (hdisj : Disjoint (U i) (U (i + 1))) :
    ∀ e ∈ bridgeStepEdges U i, ¬ e.IsDiag := fun e he ↦ by
  classical
  rw [bridgeStepEdges, Finset.mem_image] at he
  obtain ⟨⟨u, v⟩, huv, rfl⟩ := he
  rw [Finset.mem_product] at huv
  exact Sym2.mk_isDiag_iff.not.mpr fun h ↦ Finset.disjoint_left.mp hdisj huv.1 (h ▸ huv.2)

private lemma bridgeLayer_eq_of_prefix_edges {P : GraphModelParams} {n : ℕ}
    (U : ℕ → Finset (P.Vertex n)) :
    ∀ (i : ℕ) (G₁ G₂ : SimpleGraph (P.Vertex n)),
      (∀ k < i, ∀ e ∈ bridgeStepEdges U k, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) →
      bridgeLayer U G₁ i = bridgeLayer U G₂ i
  | 0, _, _, _ => rfl
  | j + 1, G₁, G₂, h => by
    classical
    have ih : bridgeLayer U G₁ j = bridgeLayer U G₂ j :=
      bridgeLayer_eq_of_prefix_edges U j G₁ G₂ fun k hk ↦ h k (hk.trans j.lt_succ_self)
    ext v
    simp only [mem_bridgeLayer_succ, ih]
    refine and_congr_right fun hv ↦ exists_congr fun u ↦ and_congr_right fun hu ↦ ?_
    have he : s(u, v) ∈ bridgeStepEdges U j := by
      rw [bridgeStepEdges, Finset.mem_image]
      exact ⟨(u, v), Finset.mem_product.mpr ⟨bridgeLayer_subset U G₂ j hu, hv⟩, rfl⟩
    simpa [SimpleGraph.mem_edgeSet] using h j j.lt_succ_self s(u, v) he

private lemma bridgeStepEdges_disjoint {P : GraphModelParams} {n : ℕ}
    {U : ℕ → Finset (P.Vertex n)} {L : ℕ}
    (hdisj : ∀ j ≤ L, ∀ k ≤ L, j ≠ k → Disjoint (U j) (U k))
    {k i : ℕ} (hki : k < i) (hiL : i < L) :
    Disjoint (bridgeStepEdges U k) (bridgeStepEdges U i) := by
  classical
  rw [Finset.disjoint_left]
  intro e hek hei
  rw [bridgeStepEdges, Finset.mem_image] at hek hei
  obtain ⟨⟨u₁, v₁⟩, huv₁, rfl⟩ := hek
  obtain ⟨⟨u₂, v₂⟩, huv₂, heq⟩ := hei
  rw [Finset.mem_product] at huv₁ huv₂
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Finset.disjoint_left.mp (hdisj k (by omega) i hiL.le hki.ne) huv₁.1 huv₂.1
  · exact Finset.disjoint_left.mp (hdisj k (by omega) (i + 1) hiL (by omega)) huv₁.1 huv₂.2

private lemma bridgeLayer_eq_of_outside_step {P : GraphModelParams} {n : ℕ}
    (U : ℕ → Finset (P.Vertex n)) {L : ℕ}
    (hdisj : ∀ j ≤ L, ∀ k ≤ L, j ≠ k → Disjoint (U j) (U k))
    {i : ℕ} (hiL : i < L) (G₁ G₂ : SimpleGraph (P.Vertex n))
    (h : ∀ e ∉ bridgeStepEdges U i, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) :
    bridgeLayer U G₁ i = bridgeLayer U G₂ i :=
  bridgeLayer_eq_of_prefix_edges U i G₁ G₂ fun _ hk e hek ↦
    h e (Finset.disjoint_left.mp (bridgeStepEdges_disjoint hdisj hk hiL) hek)

private lemma measureReal_fiber_inter_le {V : Type*} [Fintype V]
    (q : Sym2 V → unitInterval) (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (U : Finset V) (layer : SimpleGraph V → Finset V)
    (hlayer_sub : ∀ G, layer G ⊆ U)
    (hlayer_ext : ∀ G₁ G₂, (∀ e ∉ E, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) → layer G₁ = layer G₂)
    (P_cell : Finset V → Prop) [DecidablePred P_cell]
    (Bad : Finset V → Set (SimpleGraph V))
    (hBad_ext : ∀ A ∈ U.powerset.filter P_cell, ∀ G₁ G₂,
      (∀ e ∈ E, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) → (G₁ ∈ Bad A ↔ G₂ ∈ Bad A))
    {eps : ℝ} (heps : 0 ≤ eps)
    (hBad_le : ∀ A ∈ U.powerset.filter P_cell,
      (SimpleGraph.inhomogeneousRandomMeasure V q).real (Bad A) ≤ eps) :
    (SimpleGraph.inhomogeneousRandomMeasure V q).real
      {G : SimpleGraph V | P_cell (layer G) ∧ G ∈ Bad (layer G)} ≤ eps := by
  classical
  let μ := SimpleGraph.inhomogeneousRandomMeasure V q
  let cells := U.powerset.filter P_cell
  have hsub : {G : SimpleGraph V | P_cell (layer G) ∧ G ∈ Bad (layer G)} ⊆
      ⋃ A ∈ cells, ({G : SimpleGraph V | layer G = A} ∩ Bad A) := fun G ⟨hPG, hBG⟩ ↦
    Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hlayer_sub G), hPG⟩)
      ⟨rfl, hBG⟩
  have hdisj : (cells : Set (Finset V)).PairwiseDisjoint
      fun A ↦ {G : SimpleGraph V | layer G = A} :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hsum1 : ∑ A ∈ cells, μ.real {G : SimpleGraph V | layer G = A} ≤ 1 := by
    rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ (Set.toFinite _).measurableSet)]
    exact measureReal_le_one
  calc μ.real {G : SimpleGraph V | P_cell (layer G) ∧ G ∈ Bad (layer G)}
      ≤ μ.real (⋃ A ∈ cells, ({G : SimpleGraph V | layer G = A} ∩ Bad A)) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ A ∈ cells, μ.real ({G : SimpleGraph V | layer G = A} ∩ Bad A) :=
        measureReal_biUnion_finset_le cells _
    _ ≤ ∑ A ∈ cells, μ.real {G : SimpleGraph V | layer G = A} * eps := by
        refine Finset.sum_le_sum fun A hA ↦ ?_
        rw [measureReal_inter_eq_mul_of_disjoint_edges q E hE
          (fun G₁ G₂ hext ↦ by simp [hlayer_ext G₁ G₂ hext]) (hBad_ext A hA)]
        exact mul_le_mul_of_nonneg_left (hBad_le A hA) measureReal_nonneg
    _ = (∑ A ∈ cells, μ.real {G : SimpleGraph V | layer G = A}) * eps :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ eps := by simpa using mul_le_mul_of_nonneg_right hsum1 heps

private lemma bridge_step_fail_le {P : GraphModelParams} {n L : ℕ} {lam : ℝ}
    (hlam : 0 < lam) (hnr : (0 : ℝ) < n)
    (hp_mem : ∀ k l : Fin P.m, P.c k l * (lam / n) ∈ Set.Icc (0 : ℝ) 1)
    {cMinPos cMax c_U r_step c_thr0 c_thrMin c_mid c_bridge : ℝ}
    (hcMinPos_pos : 0 < cMinPos) (hc_le_cMax : ∀ k l : Fin P.m, P.c k l ≤ cMax)
    (hc_U_pos : 0 < c_U) (hr_step_pos : 0 < r_step)
    (hr_step_le : r_step ≤ c_U * cMinPos * lam / 8)
    (hc_thr0_pos : 0 < c_thr0) (hc_thrMin_pos : 0 < c_thrMin)
    (hc_mid_def : c_mid = c_U * cMinPos * lam * c_thrMin / 32)
    (hc_bridge_le : c_bridge ≤ c_mid)
    (hnr_23 : 2 / c_thrMin ≤ (n : ℝ) ^ (2 / 3 : ℝ))
    (h13_le_23 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ))
    (hn_m13 : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (c_thr0 * (max cMax 1 * lam))⁻¹)
    {f : ℕ → Fin P.m} (hLm : L ≤ P.m) (hc_ge_min : ∀ i < L, cMinPos ≤ P.c (f i) (f (i + 1)))
    (U : ℕ → Finset (P.Vertex n))
    (hU_type : ∀ i ≤ L, ∀ v ∈ U i, v.type = f i)
    (hU_disj : ∀ j ≤ L, ∀ k ≤ L, j ≠ k → Disjoint (U j) (U k))
    (hUmid_card : ∀ i, 0 < i → i < L → c_U * n ≤ ((U i).card : ℝ))
    (thr : ℕ → ℝ)
    (hthr_ge_min : ∀ i ≤ P.m, c_thrMin * (n : ℝ) ^ (2 / 3 : ℝ) ≤ thr i)
    (hthr_le_0 : ∀ i, thr i ≤ c_thr0 * (n : ℝ) ^ (2 / 3 : ℝ))
    (hthr_succ : ∀ i, thr (i + 1) = r_step * thr i)
    (i : ℕ) (hi : i < L - 1) :
    (P.measure (fun m ↦ lam / m) n).real
        ({G | thr i ≤ ((bridgeLayer U G i).card : ℝ)} ∩
          {G | thr (i + 1) ≤ ((bridgeLayer U G (i + 1)).card : ℝ)}ᶜ) ≤
      Real.exp (-c_bridge * (n : ℝ) ^ (1 / 3 : ℝ)) := by
  classical
  have hiL : i < L := lt_of_lt_of_le hi (Nat.sub_le L 1)
  have hi1_pos : 0 < i + 1 := Nat.succ_pos i
  have hi1_lt : i + 1 < L := by omega
  have hdisj_i : Disjoint (U i) (U (i + 1)) :=
    hU_disj i hiL.le (i + 1) hi1_lt.le (Nat.ne_of_lt i.lt_succ_self)
  have hc_ge : cMinPos ≤ P.c (f i) (f (i + 1)) := hc_ge_min i hiL
  rw [show ({G : SimpleGraph (P.Vertex n) | thr i ≤ ((bridgeLayer U G i).card : ℝ)} ∩
      {G | thr (i + 1) ≤ ((bridgeLayer U G (i + 1)).card : ℝ)}ᶜ) =
      {G | thr i ≤ ((bridgeLayer U G i).card : ℝ) ∧
        ¬ thr (i + 1) ≤ ((bipartiteNeighborCount (bridgeLayer U G i) (U (i + 1)) G : ℝ))} by
    ext G; simp [bridgeLayer, bipartiteNeighborCount_def]]
  rw [P.measure_def]
  refine measureReal_fiber_inter_le (P.edgeProb (lam / n) n) (bridgeStepEdges U i)
    (bridgeStepEdges_nonDiag hdisj_i) (U i) (fun G ↦ bridgeLayer U G i)
    (fun G ↦ bridgeLayer_subset U G i)
    (bridgeLayer_eq_of_outside_step U hU_disj hiL)
    (fun A ↦ thr i ≤ (A.card : ℝ))
    (fun A ↦ {G | ¬ thr (i + 1) ≤ (bipartiteNeighborCount A (U (i + 1)) G : ℝ)})
    (fun A hA G₁ G₂ hext ↦ by
      have hA_sub : A ⊆ U i := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
      have hflt : bipartiteNeighborCount A (U (i + 1)) G₁ =
          bipartiteNeighborCount A (U (i + 1)) G₂ := by
        simp only [bipartiteNeighborCount_def]; congr 1; ext y; simp only [Finset.mem_filter]
        refine and_congr_right fun hy ↦ exists_congr fun u ↦ and_congr_right fun hu ↦ ?_
        have he : s(u, y) ∈ bridgeStepEdges U i := by
          rw [bridgeStepEdges, Finset.mem_image]
          exact ⟨(u, y), Finset.mem_product.mpr ⟨hA_sub hu, hy⟩, rfl⟩
        simpa [SimpleGraph.mem_edgeSet] using hext s(u, y) he
      simp [hflt])
    (Real.exp_pos _).le fun A hA ↦ ?_
  have hA_sub : A ⊆ U i := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
  have hA_thr : thr i ≤ (A.card : ℝ) := (Finset.mem_filter.mp hA).2
  have hdisj_A : Disjoint A (U (i + 1)) := hdisj_i.mono_left hA_sub
  let p_i : unitInterval := ⟨P.c (f i) (f (i + 1)) * (lam / n), hp_mem (f i) (f (i + 1))⟩
  have hq_eq : ∀ u ∈ A, ∀ v ∈ U (i + 1),
      (P.edgeProb (lam / n) n s(u, v) : ℝ) = (p_i : ℝ) := fun u hu v hv ↦ by
    rw [P.edgeProb_mk, hU_type i hiL.le u (hA_sub hu), hU_type (i + 1) hi1_lt.le v hv,
      clampedProb_eq_of_mem_Icc (hp_mem (f i) (f (i + 1)))]
  let k : ℕ := ⌊thr i⌋₊
  have hk_le_A : k ≤ A.card := Nat.floor_le_of_le hA_thr
  have hthr_2 : 2 ≤ thr i := by
    have h1 : 2 ≤ c_thrMin * (n : ℝ) ^ (2 / 3 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hnr_23 hc_thrMin_pos.le
      rwa [mul_div_cancel₀ _ hc_thrMin_pos.ne'] at this
    exact h1.trans (hthr_ge_min i (hiL.le.trans hLm))
  have hk_ge_half : thr i / 2 ≤ (k : ℝ) := by
    have hfl := Nat.lt_floor_add_one (thr i); change thr i < (k : ℝ) + 1 at hfl; linarith
  have hkp_le_1 : (k : ℝ) * (p_i : ℝ) ≤ 1 := by
    have hk_le : (k : ℝ) ≤ c_thr0 * (n : ℝ) ^ (2 / 3 : ℝ) :=
      (Nat.floor_le (by positivity)).trans (hthr_le_0 i)
    have hp_le : (p_i : ℝ) ≤ max cMax 1 * (lam / n) :=
      mul_le_mul_of_nonneg_right ((hc_le_cMax _ _).trans (le_max_left _ _))
        (div_nonneg hlam.le hnr.le)
    have hrpow_id : (n : ℝ) ^ (2 / 3 : ℝ) / n = (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
      nth_rw 2 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_sub hnr]; congr 1; norm_num
    refine (mul_le_mul hk_le hp_le (by exact p_i.2.1) (by positivity)).trans ?_
    rw [show c_thr0 * (n : ℝ) ^ (2 / 3 : ℝ) * (max cMax 1 * (lam / n)) =
        (c_thr0 * (max cMax 1 * lam)) * ((n : ℝ) ^ (2 / 3 : ℝ) / n) by ring, hrpow_id]
    calc (c_thr0 * (max cMax 1 * lam)) * (n : ℝ) ^ (-(1 / 3 : ℝ))
        ≤ (c_thr0 * (max cMax 1 * lam)) * (c_thr0 * (max cMax 1 * lam))⁻¹ :=
          mul_le_mul_of_nonneg_left hn_m13 (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have h1sub : (k : ℝ) * (p_i : ℝ) / 2 ≤ 1 - (1 - (p_i : ℝ)) ^ A.card := by
    have hpow_le : (1 - (p_i : ℝ)) ^ A.card ≤ (1 - (p_i : ℝ)) ^ k :=
      pow_le_pow_of_le_one (sub_nonneg.mpr p_i.2.2) (sub_le_self 1 p_i.2.1) hk_le_A
    linarith [one_sub_pow_le_one_sub_half_mul p_i.2.1 p_i.2.2 hkp_le_1]
  have hp_ge : cMinPos * lam / n ≤ (p_i : ℝ) := by
    change cMinPos * lam / n ≤ P.c (f i) (f (i + 1)) * (lam / n)
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right hc_ge (div_nonneg hlam.le hnr.le)
  let E : ℝ := ((U (i + 1)).card : ℝ) * (1 - (1 - (p_i : ℝ)) ^ A.card)
  have hE_ge : (c_U * cMinPos * lam / 4) * thr i ≤ E := by
    have h1 : (thr i / 2) * (cMinPos * lam / n) / 2 ≤ 1 - (1 - (p_i : ℝ)) ^ A.card := by
      linarith [mul_le_mul hk_ge_half hp_ge (by positivity) (by positivity)]
    refine le_trans ?_ (mul_le_mul (hUmid_card (i + 1) hi1_pos hi1_lt) h1
      (by positivity) (by positivity))
    rw [show (c_U * (n : ℝ)) * ((thr i / 2) * (cMinPos * lam / n) / 2) =
        (c_U * cMinPos * lam / 4) * thr i by field_simp [hnr.ne']; ring]
  have hthr_next : thr (i + 1) ≤ (1 - 1 / 2 : ℝ) * E := by
    rw [hthr_succ i]; nlinarith [show (0 : ℝ) ≤ thr i by positivity]
  have hchern := measureReal_bipartiteNeighborCount_le_one_sub_mul_le_exp
    (P.edgeProb (lam / n) n) hdisj_A p_i hq_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hsub_ch : {G : SimpleGraph (P.Vertex n) |
        ¬ thr (i + 1) ≤ (bipartiteNeighborCount A (U (i + 1)) G : ℝ)} ⊆
      {G | (bipartiteNeighborCount A (U (i + 1)) G : ℝ) ≤ (1 - 1 / 2) * E} :=
    fun _ hG ↦ (not_le.mp hG).le.trans hthr_next
  refine (measureReal_mono hsub_ch (measure_ne_top _ _)).trans
    (hchern.trans (Real.exp_le_exp.mpr ?_))
  have hti := hthr_ge_min i (hiL.le.trans hLm)
  have h32 : c_mid * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (c_U * cMinPos * lam / 4) * thr i / 8 := by
    rw [hc_mid_def]; nlinarith [show (0 : ℝ) ≤ c_U * cMinPos * lam / 32 by positivity]
  have h23 : c_bridge * (n : ℝ) ^ (1 / 3 : ℝ) ≤ c_mid * (n : ℝ) ^ (2 / 3 : ℝ) :=
    mul_le_mul hc_bridge_le h13_le_23 (Real.rpow_nonneg hnr.le _)
      (by rw [hc_mid_def]; positivity)
  linarith

private lemma bridge_final_fail_le {P : GraphModelParams} {n L : ℕ} {lam : ℝ}
    (hlam : 0 < lam) (hnr : (0 : ℝ) < n)
    (hp_mem : ∀ k l : Fin P.m, P.c k l * (lam / n) ∈ Set.Icc (0 : ℝ) 1)
    {cMinPos c_thr0 c_thrMin c_end c_bridge : ℝ}
    (hcMinPos_pos : 0 < cMinPos) (hc_thr0_pos : 0 < c_thr0) (hc_thrMin_pos : 0 < c_thrMin)
    {f : ℕ → Fin P.m} (hcMinPos_le : cMinPos ≤ P.c (f (L - 1)) (f L))
    (hc_end_def : c_end = c_thrMin * c_thr0 * (cMinPos * lam) / 2)
    (hc_bridge_le : c_bridge ≤ c_end)
    (hL1 : 1 ≤ L) (hLm : L ≤ P.m) (U : ℕ → Finset (P.Vertex n))
    (hU_type : ∀ i ≤ L, ∀ v ∈ U i, v.type = f i)
    (hU_disj : ∀ j ≤ L, ∀ k ≤ L, j ≠ k → Disjoint (U j) (U k))
    (hUL_card : c_thr0 * (n : ℝ) ^ (2 / 3 : ℝ) ≤ ((U L).card : ℝ))
    (thr : ℕ → ℝ) (hthr_ge_min : ∀ i ≤ P.m, c_thrMin * (n : ℝ) ^ (2 / 3 : ℝ) ≤ thr i) :
    (P.measure (fun m ↦ lam / m) n).real
        ({G | thr (L - 1) ≤ ((bridgeLayer U G (L - 1)).card : ℝ)} ∩
          {G | ∀ u ∈ bridgeLayer U G (L - 1), ∀ v ∈ U L, ¬ G.Adj u v}) ≤
      Real.exp (-c_bridge * (n : ℝ) ^ (1 / 3 : ℝ)) := by
  classical
  have hLm1_lt : L - 1 < L := Nat.sub_lt hL1 zero_lt_one
  have hL_eq : L - 1 + 1 = L := Nat.sub_add_cancel hL1
  have hdisj_last : Disjoint (U (L - 1)) (U L) :=
    hU_disj (L - 1) hLm1_lt.le L le_rfl hLm1_lt.ne
  rw [show ({G : SimpleGraph (P.Vertex n) | thr (L - 1) ≤ ((bridgeLayer U G (L - 1)).card : ℝ)} ∩
      {G | ∀ u ∈ bridgeLayer U G (L - 1), ∀ v ∈ U L, ¬ G.Adj u v}) =
      {G | thr (L - 1) ≤ ((bridgeLayer U G (L - 1)).card : ℝ) ∧
        ∀ u ∈ bridgeLayer U G (L - 1), ∀ v ∈ U L, ¬ G.Adj u v} from rfl]
  rw [P.measure_def]
  refine measureReal_fiber_inter_le (P.edgeProb (lam / n) n) (bridgeStepEdges U (L - 1))
    (bridgeStepEdges_nonDiag (by rw [hL_eq]; exact hdisj_last)) (U (L - 1))
    (fun G ↦ bridgeLayer U G (L - 1)) (fun G ↦ bridgeLayer_subset U G (L - 1))
    (bridgeLayer_eq_of_outside_step U hU_disj hLm1_lt)
    (fun A ↦ thr (L - 1) ≤ (A.card : ℝ))
    (fun A ↦ {G | ∀ u ∈ A, ∀ v ∈ U L, ¬ G.Adj u v})
    (fun A hA G₁ G₂ hext ↦ by
      have hA_sub : A ⊆ U (L - 1) := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
      simp only [Set.mem_ofPred_eq]
      refine forall₂_congr fun u hu ↦ forall₂_congr fun v hv ↦ not_congr ?_
      have he : s(u, v) ∈ bridgeStepEdges U (L - 1) := by
        rw [bridgeStepEdges, Finset.mem_image]
        exact ⟨(u, v), Finset.mem_product.mpr ⟨hA_sub hu, by rw [hL_eq]; exact hv⟩, rfl⟩
      simpa [SimpleGraph.mem_edgeSet] using hext s(u, v) he)
    (Real.exp_pos _).le fun A hA ↦ ?_
  have hA_sub : A ⊆ U (L - 1) := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
  have hA_thr : thr (L - 1) ≤ (A.card : ℝ) := (Finset.mem_filter.mp hA).2
  have hdisj_A : Disjoint A (U L) := hdisj_last.mono_left hA_sub
  have hno := inhomogeneousRandomMeasure_real_no_edge_between_const_le_exp
    (P.edgeProb (lam / n) n) hdisj_A (p := cMinPos * lam / n) fun u hu v hv ↦ by
      rw [P.edgeProb_mk, hU_type (L - 1) hLm1_lt.le u (hA_sub hu), hU_type L le_rfl v hv,
        clampedProb_eq_of_mem_Icc (hp_mem (f (L - 1)) (f L)), mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hcMinPos_le (div_nonneg hlam.le hnr.le)
  refine hno.trans (Real.exp_le_exp.mpr ?_)
  have hA_ge : c_thrMin * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (A.card : ℝ) :=
    (hthr_ge_min (L - 1) ((Nat.sub_le L 1).trans hLm)).trans hA_thr
  have hrpow_43 : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ) =
      (n : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hnr]; nth_rw 2 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_sub hnr]; congr 1; norm_num
  have h1 := mul_le_mul (mul_le_mul hA_ge hUL_card (by positivity) (by positivity))
    (le_refl (cMinPos * lam / n)) (by positivity) (by positivity)
  have h2 : (c_thrMin * (n : ℝ) ^ (2 / 3 : ℝ)) * (c_thr0 * (n : ℝ) ^ (2 / 3 : ℝ)) *
      (cMinPos * lam / n) = 2 * c_end * (n : ℝ) ^ (1 / 3 : ℝ) := by
    rw [hc_end_def, show (c_thrMin * (n : ℝ) ^ (2 / 3 : ℝ)) * (c_thr0 * (n : ℝ) ^ (2 / 3 : ℝ)) *
        (cMinPos * lam / n) = (c_thrMin * c_thr0 * (cMinPos * lam)) *
          ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) / n) by ring, hrpow_43]
    ring
  have hc_end_nn : 0 ≤ c_end := by rw [hc_end_def]; positivity
  nlinarith [Real.rpow_nonneg hnr.le (1 / 3 : ℝ)]

private lemma exists_bridge_probs_bound (P : GraphModelParams) (hconn : P.IsConnectedCollapsed)
    {lam c_lo : ℝ} (hlam : 0 < lam) (hsup : 1 < P.perronRoot * lam) (hc_lo : 0 < c_lo) :
    ∃ c_excl > 0, ∃ c_bridge > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (B_excl S_x S_y : Finset (P.Vertex n)),
        Disjoint S_x S_y → Disjoint B_excl S_x → Disjoint B_excl S_y →
        ((B_excl ∪ S_x ∪ S_y).card : ℝ) ≤ c_excl * n →
        c_lo * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (S_x.card : ℝ) →
        c_lo * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (S_y.card : ℝ) →
        (P.measure (fun m ↦ lam / m) n).real
          {G : SimpleGraph (P.Vertex n) |
            ¬ ∃ x ∈ S_x, ∃ y ∈ S_y, ∃ w : G.Walk x y, ∀ v ∈ w.support, v ∉ B_excl} ≤
          (P.m : ℝ) * Real.exp (-c_bridge * (n : ℝ) ^ (1 / 3 : ℝ)) := by
  classical
  have hperron_pos : 0 < P.perronRoot :=
    pos_of_mul_pos_left (zero_lt_one.trans hsup) hlam.le
  let aMin : ℝ := Finset.univ.inf' P.univ_nonempty P.a
  have haMin_pos : 0 < aMin := by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' P.univ_nonempty P.a
    have hEq : aMin = P.a k := hk
    rw [hEq]; exact P.ha k
  let posPairs : Finset (Fin P.m × Fin P.m) :=
    Finset.univ.filter fun kl ↦ 0 < P.c kl.1 kl.2
  have hposPairs_ne : posPairs.Nonempty := by
    obtain ⟨L, hL1, _, f, _, _, hf⟩ :=
      exists_pos_type_path P hconn hperron_pos ⟨0, P.hm⟩ ⟨0, P.hm⟩
    exact ⟨(f 0, f 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf 0 hL1⟩⟩
  let cMinPos : ℝ := posPairs.inf' hposPairs_ne fun kl ↦ P.c kl.1 kl.2
  have hcMinPos_pos : 0 < cMinPos := by
    obtain ⟨kl, hkl, hEq⟩ := Finset.exists_mem_eq_inf' hposPairs_ne fun kl ↦ P.c kl.1 kl.2
    have hEq' : cMinPos = P.c kl.1 kl.2 := hEq
    rw [hEq']; exact (Finset.mem_filter.mp hkl).2
  let cMax : ℝ := Finset.univ.sup' ⟨(⟨0, P.hm⟩, ⟨0, P.hm⟩), Finset.mem_univ _⟩
    fun kl ↦ P.c kl.1 kl.2
  have hc_le_cMax : ∀ k l : Fin P.m, P.c k l ≤ cMax := fun k l ↦
    Finset.le_sup' (fun kl : Fin P.m × Fin P.m ↦ P.c kl.1 kl.2) (Finset.mem_univ (k, l))
  let c_excl : ℝ := (1 / 4 : ℝ) * aMin
  let c_U : ℝ := aMin / (4 * (P.m : ℝ))
  let r_step : ℝ := min (c_U * cMinPos * lam / 8) 1
  let c_thr0 : ℝ := c_lo / (2 * (P.m : ℝ))
  let c_thrMin : ℝ := r_step ^ P.m * c_thr0
  let c_mid : ℝ := c_U * cMinPos * lam * c_thrMin / 32
  let c_end : ℝ := c_thrMin * c_thr0 * (cMinPos * lam) / 2
  let c_bridge : ℝ := min c_mid c_end
  have hm_pos : (0 : ℝ) < P.m := Nat.cast_pos.mpr P.hm
  have hc_U_pos : 0 < c_U := by positivity
  have hr_step_pos : 0 < r_step := lt_min (by positivity) zero_lt_one
  have hc_thr0_pos : 0 < c_thr0 := by positivity
  have hc_thrMin_pos : 0 < c_thrMin := by positivity
  have hc_bridge_pos : 0 < c_bridge := lt_min (by positivity) (by positivity)
  refine ⟨c_excl, by positivity, c_bridge, hc_bridge_pos, ?_⟩
  have hrpow13_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have hrpow23_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_natCast_atTop_atTop
  have hrpowm13_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have hcMax_pos : 0 < cMax := by
    obtain ⟨kl, hkl⟩ := hposPairs_ne
    exact (Finset.mem_filter.mp hkl).2.trans_le (hc_le_cMax kl.1 kl.2)
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (2 * cMax * lam))),
    eventually_ge_atTop (Nat.ceil (16 * (P.m : ℝ) / aMin) + 1),
    eventually_all.mpr fun l : Fin P.m ↦
      (P.tendsto_typeCard_div_nat l).eventually (Ioi_mem_nhds (by linarith [P.ha l] :
        (3 / 4 : ℝ) * P.a l < P.a l)),
    hrpow23_top.eventually (eventually_ge_atTop (2 / c_thrMin)),
    hrpow13_top.eventually (eventually_ge_atTop (1 : ℝ)),
    hrpowm13_zero.eventually (Iic_mem_nhds (by positivity :
      (0 : ℝ) < (c_thr0 * (max cMax 1 * lam))⁻¹))]
    with n hn1 hn_a htype hn_23 hn_13 hn_m13 B_excl S_x S_y hdisj_xy hdisj_Bx hdisj_By
      hB_le hSx_ge hSy_ge
  have hn_pos : 0 < n := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hn1)
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn1_real : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
  have hnr_23 : 2 / c_thrMin ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Set.mem_Ici.mp hn_23
  have h13_le_23 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1_real (by norm_num)
  have htype_ge : ∀ l : Fin P.m, (3 / 4 : ℝ) * (P.a l * n) ≤ (P.typeCard n l : ℝ) := fun l ↦ by
    have hlt := Set.mem_Ioi.mp (htype l)
    calc (3 / 4 : ℝ) * (P.a l * n) = (3 / 4 * P.a l) * n := by ring
      _ ≤ (P.typeCard n l : ℝ) / n * n := (mul_lt_mul_of_pos_right hlt hnr).le
      _ = (P.typeCard n l : ℝ) := div_mul_cancel₀ _ hnr.ne'
  have hp_half : ∀ k l : Fin P.m, P.c k l * (lam / n) ≤ 1 / 2 := fun k l ↦ by
    have hle : 2 * cMax * lam ≤ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn1)
    rw [← mul_div_assoc, div_le_iff₀ hnr]; nlinarith [hc_le_cMax k l]
  have hp_mem : ∀ k l : Fin P.m, P.c k l * (lam / n) ∈ Set.Icc (0 : ℝ) 1 := fun k l ↦
    ⟨mul_nonneg (P.hc_nonneg k l) (div_nonneg hlam.le hnr.le), (hp_half k l).trans (by norm_num)⟩
  obtain ⟨k_x, hk_x⟩ := exists_type_card_ge_div S_x
  obtain ⟨k_y, hk_y⟩ := exists_type_card_ge_div S_y
  obtain ⟨L, hL1, hLm, f, hf0, hfL, hfc⟩ :=
    exists_pos_type_path P hconn hperron_pos k_x k_y
  let T : Fin P.m → Finset (P.Vertex n) := fun l ↦ P.typeSet n l \ (B_excl ∪ S_x ∪ S_y)
  have hT_ge : ∀ l : Fin P.m, (1 / 2 : ℝ) * aMin * n ≤ ((T l).card : ℝ) := fun l ↦ by
    have hcard_sdiff : (P.typeSet n l).card ≤ (T l).card + (B_excl ∪ S_x ∪ S_y).card :=
      (Finset.card_le_card fun v hv ↦ by
        by_cases h : v ∈ B_excl ∪ S_x ∪ S_y
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, h⟩)).trans
        (Finset.card_union_le _ _)
    have hcardR : ((P.typeSet n l).card : ℝ) ≤
        ((T l).card : ℝ) + ((B_excl ∪ S_x ∪ S_y).card : ℝ) := by exact_mod_cast hcard_sdiff
    have haMin_l : aMin ≤ P.a l := Finset.inf'_le P.a (Finset.mem_univ l)
    have hc_ex : c_excl = (1 / 4 : ℝ) * aMin := rfl
    have ha_le : (3 / 4 : ℝ) * (aMin * n) ≤ (3 / 4 : ℝ) * (P.a l * n) := by gcongr
    rw [P.card_typeSet] at hcardR; nlinarith [htype_ge l, hB_le, ha_le, hc_ex]
  let U : ℕ → Finset (P.Vertex n) := fun i ↦
    if i = 0 then S_x ∩ P.typeSet n (f 0)
    else if i = L then S_y ∩ P.typeSet n (f L)
    else if hi : i < P.m then disjointChunk (T (f i)) P.m i hi
    else ∅
  have hU_0 : U 0 = S_x ∩ P.typeSet n (f 0) := rfl
  have hU_L : U L = S_y ∩ P.typeSet n (f L) := by
    dsimp only [U]; simp only [Nat.ne_of_gt hL1, ↓reduceIte]
  have hU_mid : ∀ i, 0 < i → i < L → ∀ hi : i < P.m,
      U i = disjointChunk (T (f i)) P.m i hi := fun i hi0 hiL hi ↦ by
    dsimp only [U]; simp only [hi0.ne', hiL.ne, ↓reduceIte, hi, ↓reduceDIte]
  have hU_sub_compl : ∀ i ≤ L, U i ⊆ Finset.univ \ B_excl := fun i hiL v hv ↦ by
    rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, ?_⟩
    by_cases hi0 : i = 0
    · subst hi0; rw [hU_0] at hv
      exact Finset.disjoint_right.mp hdisj_Bx (Finset.mem_inter.mp hv).1
    · by_cases hiL' : i = L
      · rw [hiL', hU_L] at hv
        exact Finset.disjoint_right.mp hdisj_By (Finset.mem_inter.mp hv).1
      · have hi_m : i < P.m := lt_of_lt_of_le (lt_of_le_of_ne hiL hiL') hLm
        rw [hU_mid i (Nat.pos_of_ne_zero hi0) (lt_of_le_of_ne hiL hiL') hi_m] at hv
        intro hvB
        exact (Finset.mem_sdiff.mp (disjointChunk_subset (T (f i)) hi_m hv)).2
          (Finset.mem_union_left _ (Finset.mem_union_left _ hvB))
  have hU_type : ∀ i ≤ L, ∀ v ∈ U i, v.type = f i := fun i hiL v hv ↦ by
    by_cases hi0 : i = 0
    · subst hi0; rw [hU_0] at hv
      exact (P.mem_typeSet_iff n (f 0) v).mp (Finset.mem_inter.mp hv).2
    · by_cases hiL' : i = L
      · rw [hiL', hU_L] at hv
        exact ((P.mem_typeSet_iff n (f L) v).mp (Finset.mem_inter.mp hv).2).trans
          (congrArg f hiL'.symm)
      · have hi_m : i < P.m := lt_of_lt_of_le (lt_of_le_of_ne hiL hiL') hLm
        rw [hU_mid i (Nat.pos_of_ne_zero hi0) (lt_of_le_of_ne hiL hiL') hi_m] at hv
        exact (P.mem_typeSet_iff n (f i) v).mp
          (Finset.mem_sdiff.mp (disjointChunk_subset (T (f i)) hi_m hv)).1
  have hU_disj_lt : ∀ j k, j < k → k ≤ L → Disjoint (U j) (U k) := fun j k hjk hkL ↦ by
    rw [Finset.disjoint_left]; intro v hvj hvk
    by_cases hj0 : j = 0
    · subst hj0; rw [hU_0] at hvj; have hvSx := (Finset.mem_inter.mp hvj).1
      by_cases hkL' : k = L
      · rw [hkL', hU_L] at hvk
        exact Finset.disjoint_left.mp hdisj_xy hvSx (Finset.mem_inter.mp hvk).1
      · have hk_m : k < P.m := (lt_of_le_of_ne hkL hkL').trans_le hLm
        rw [hU_mid k hjk (lt_of_le_of_ne hkL hkL') hk_m] at hvk
        exact (Finset.mem_sdiff.mp (disjointChunk_subset (T (f k)) hk_m hvk)).2
          (Finset.mem_union_left _ (Finset.mem_union_right _ hvSx))
    · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
      have hjL : j < L := hjk.trans_le hkL
      have hj_m : j < P.m := hjL.trans_le hLm
      rw [hU_mid j hj_pos hjL hj_m] at hvj
      have hvTj := disjointChunk_subset (T (f j)) hj_m hvj
      by_cases hkL' : k = L
      · rw [hkL', hU_L] at hvk
        exact (Finset.mem_sdiff.mp hvTj).2
          (Finset.mem_union_right _ (Finset.mem_inter.mp hvk).1)
      · have hk_m : k < P.m := (lt_of_le_of_ne hkL hkL').trans_le hLm
        have hvk' := hvk
        rw [hU_mid k (hj_pos.trans hjk) (lt_of_le_of_ne hkL hkL') hk_m] at hvk
        by_cases hfk : f j = f k
        · exact Finset.disjoint_left.mp (disjoint_disjointChunk (T (f k)) hj_m hk_m hjk.ne)
            (hfk ▸ hvj) hvk
        · exact hfk (((P.mem_typeSet_iff n (f j) v).mp (Finset.mem_sdiff.mp hvTj).1).symm.trans
            (hU_type k hkL v hvk'))
  have hU_disj : ∀ j ≤ L, ∀ k ≤ L, j ≠ k → Disjoint (U j) (U k) := fun j hj k hk hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    exacts [hU_disj_lt j k hlt hk, (hU_disj_lt k j hgt hj).symm]
  have hU0_card : c_thr0 * (n : ℝ) ^ (2 / 3 : ℝ) ≤ ((U 0).card : ℝ) := by
    rw [hU_0, hf0]
    have h1 : (S_x.card : ℝ) ≤ P.m * ((S_x ∩ P.typeSet n k_x).card : ℝ) := by exact_mod_cast hk_x
    have hdiv : c_lo * (n : ℝ) ^ (2 / 3 : ℝ) / P.m ≤ ((S_x ∩ P.typeSet n k_x).card : ℝ) :=
      (div_le_iff₀' hm_pos).mpr (hSx_ge.trans h1)
    have h2 : c_thr0 * (n : ℝ) ^ (2 / 3 : ℝ) = (c_lo * (n : ℝ) ^ (2 / 3 : ℝ) / P.m) / 2 := by
      dsimp only [c_thr0]; ring
    linarith [h2, hdiv, show (0 : ℝ) ≤ c_lo * (n : ℝ) ^ (2 / 3 : ℝ) / P.m by positivity]
  have hUL_card : c_thr0 * (n : ℝ) ^ (2 / 3 : ℝ) ≤ ((U L).card : ℝ) := by
    rw [hU_L, hfL]
    have h1 : (S_y.card : ℝ) ≤ P.m * ((S_y ∩ P.typeSet n k_y).card : ℝ) := by exact_mod_cast hk_y
    have hdiv : c_lo * (n : ℝ) ^ (2 / 3 : ℝ) / P.m ≤ ((S_y ∩ P.typeSet n k_y).card : ℝ) :=
      (div_le_iff₀' hm_pos).mpr (hSy_ge.trans h1)
    have h2 : c_thr0 * (n : ℝ) ^ (2 / 3 : ℝ) = (c_lo * (n : ℝ) ^ (2 / 3 : ℝ) / P.m) / 2 := by
      dsimp only [c_thr0]; ring
    linarith [h2, hdiv, show (0 : ℝ) ≤ c_lo * (n : ℝ) ^ (2 / 3 : ℝ) / P.m by positivity]
  have hUmid_card : ∀ i, 0 < i → i < L → c_U * n ≤ ((U i).card : ℝ) := fun i hi0 hiL ↦ by
    have hi_m : i < P.m := hiL.trans_le hLm
    rw [hU_mid i hi0 hiL hi_m, card_disjointChunk]
    have hdiv : ((T (f i)).card : ℝ) / P.m - 1 < (((T (f i)).card / P.m : ℕ) : ℝ) := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀' hm_pos]
      have hmod : (((T (f i)).card % P.m : ℕ) : ℝ) < P.m := Nat.cast_lt.mpr (Nat.mod_lt _ P.hm)
      have hcast : ((T (f i)).card : ℝ) = P.m * ((T (f i)).card / P.m : ℕ) +
          (((T (f i)).card % P.m : ℕ) : ℝ) := by exact_mod_cast (Nat.div_add_mod _ _).symm
      linarith
    have ha_ge : 16 * (P.m : ℝ) / aMin ≤ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (16 * (P.m : ℝ) / aMin) ≤ n))
    have h4 : 4 * (P.m : ℝ) ≤ aMin * n := by
      have : 16 * (P.m : ℝ) ≤ aMin * n := (div_le_iff₀' haMin_pos).mp ha_ge; nlinarith
    have hhalf : ((1 / 2 : ℝ) * aMin * n) / P.m - 1 ≥ c_U * n := by
      dsimp only [c_U]
      have : (1 / 2 : ℝ) * aMin * n / P.m - aMin / (4 * P.m) * n = aMin * n / (4 * P.m) := by
        field_simp [hm_pos.ne']; ring
      linarith [(one_le_div (by positivity : (0 : ℝ) < 4 * P.m)).mpr h4]
    have hTdiv : ((1 / 2 : ℝ) * aMin * n) / P.m ≤ ((T (f i)).card : ℝ) / P.m :=
      div_le_div_of_nonneg_right (hT_ge (f i)) hm_pos.le
    linarith
  let μ := P.measure (fun m ↦ lam / m) n
  let thr : ℕ → ℝ := fun i ↦ r_step ^ i * c_thr0 * (n : ℝ) ^ (2 / 3 : ℝ)
  have hthr_ge_min : ∀ i ≤ P.m, c_thrMin * (n : ℝ) ^ (2 / 3 : ℝ) ≤ thr i := fun i hi ↦ by
    dsimp only [thr, c_thrMin]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hr_step_pos.le (min_le_right _ _) hi) hc_thr0_pos.le) (by positivity)
  have hthr_le_0 : ∀ i, thr i ≤ c_thr0 * (n : ℝ) ^ (2 / 3 : ℝ) := fun i ↦ by
    dsimp only [thr]
    have hpow : r_step ^ i ≤ 1 := pow_le_one₀ hr_step_pos.le (min_le_right _ _)
    nlinarith [show (0 : ℝ) ≤ c_thr0 * (n : ℝ) ^ (2 / 3 : ℝ) by positivity]
  let Good : ℕ → Set (SimpleGraph (P.Vertex n)) :=
    fun i ↦ {G | thr i ≤ ((bridgeLayer U G i).card : ℝ)}
  have hGood0 : Good 0 = Set.univ := by
    ext G; simp only [Good, Set.mem_ofPred_eq, Set.mem_univ, iff_true, bridgeLayer, thr,
      pow_zero, one_mul]; exact hU0_card
  have hstep_fail : ∀ i < L - 1,
      μ.real (Good i ∩ (Good (i + 1))ᶜ) ≤ Real.exp (-c_bridge * (n : ℝ) ^ (1 / 3 : ℝ)) :=
    fun i hi ↦ bridge_step_fail_le hlam hnr hp_mem hcMinPos_pos hc_le_cMax hc_U_pos hr_step_pos
      (min_le_left _ _) hc_thr0_pos hc_thrMin_pos rfl (min_le_left _ _) hnr_23
      h13_le_23 hn_m13 hLm
      (fun j hj ↦ Finset.inf'_le (fun kl : Fin P.m × Fin P.m ↦ P.c kl.1 kl.2)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (f j, f (j + 1)), hfc j hj⟩))
      U hU_type hU_disj hUmid_card thr hthr_ge_min hthr_le_0
      (fun j ↦ by dsimp only [thr]; rw [pow_succ']; ring) i hi
  have hGood_compl : ∀ k ≤ L - 1,
      μ.real (Good k)ᶜ ≤ (k : ℝ) * Real.exp (-c_bridge * (n : ℝ) ^ (1 / 3 : ℝ)) := by
    intro k hk
    induction k with
    | zero => simp [hGood0]
    | succ k ih =>
      have hkL : k < L - 1 := hk
      have hsub : (Good (k + 1))ᶜ ⊆ (Good k)ᶜ ∪ (Good k ∩ (Good (k + 1))ᶜ) := fun G hG ↦ by
        by_cases hGk : G ∈ Good k
        · exact Or.inr ⟨hGk, hG⟩
        · exact Or.inl hGk
      calc μ.real (Good (k + 1))ᶜ
          ≤ μ.real ((Good k)ᶜ ∪ (Good k ∩ (Good (k + 1))ᶜ)) :=
            measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ μ.real (Good k)ᶜ + μ.real (Good k ∩ (Good (k + 1))ᶜ) := measureReal_union_le _ _
        _ ≤ (k : ℝ) * Real.exp (-c_bridge * (n : ℝ) ^ (1 / 3 : ℝ)) +
              Real.exp (-c_bridge * (n : ℝ) ^ (1 / 3 : ℝ)) :=
            add_le_add (ih hkL.le) (hstep_fail k hkL)
        _ = ((k + 1 : ℕ) : ℝ) * Real.exp (-c_bridge * (n : ℝ) ^ (1 / 3 : ℝ)) := by
            push_cast; ring
  have hfinal_fail :
      μ.real (Good (L - 1) ∩ {G | ∀ u ∈ bridgeLayer U G (L - 1), ∀ v ∈ U L, ¬ G.Adj u v}) ≤
        Real.exp (-c_bridge * (n : ℝ) ^ (1 / 3 : ℝ)) := by
    have hLm1_lt : L - 1 < L := Nat.sub_lt hL1 zero_lt_one
    have hfc_last : 0 < P.c (f (L - 1)) (f L) := by
      have := hfc (L - 1) hLm1_lt; rwa [show L - 1 + 1 = L by omega] at this
    exact bridge_final_fail_le hlam hnr hp_mem hcMinPos_pos hc_thr0_pos hc_thrMin_pos
      (Finset.inf'_le (fun kl : Fin P.m × Fin P.m ↦ P.c kl.1 kl.2)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (f (L - 1), f L), hfc_last⟩)) rfl
      (min_le_right _ _) hL1 hLm U hU_type hU_disj hUL_card thr hthr_ge_min
  have hsub_ev : {G : SimpleGraph (P.Vertex n) |
        ¬ ∃ x ∈ S_x, ∃ y ∈ S_y, ∃ w : G.Walk x y, ∀ v ∈ w.support, v ∉ B_excl} ⊆
      (Good (L - 1))ᶜ ∪
        (Good (L - 1) ∩ {G | ∀ u ∈ bridgeLayer U G (L - 1), ∀ v ∈ U L, ¬ G.Adj u v}) := by
    intro G hno
    by_cases hG : G ∈ Good (L - 1)
    · refine Or.inr ⟨hG, fun u hu v hv huv ↦ hno ?_⟩
      obtain ⟨x, hx0, w, hw⟩ := bridgeLayer_walk U G (L - 1) hu
      have hxSx : x ∈ S_x := by rw [hU_0] at hx0; exact (Finset.mem_inter.mp hx0).1
      have hvSy : v ∈ S_y := by rw [hU_L] at hv; exact (Finset.mem_inter.mp hv).1
      refine ⟨x, hxSx, v, hvSy, w.concat huv, fun z hz ↦ ?_⟩
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · obtain ⟨j, hj, hjU⟩ := hw z hz
        exact (Finset.mem_sdiff.mp (hU_sub_compl j (hj.trans (Nat.sub_le L 1)) hjU)).2
      · exact (Finset.mem_sdiff.mp (hU_sub_compl L le_rfl hv)).2
    · exact Or.inl hG
  calc μ.real {G : SimpleGraph (P.Vertex n) |
        ¬ ∃ x ∈ S_x, ∃ y ∈ S_y, ∃ w : G.Walk x y, ∀ v ∈ w.support, v ∉ B_excl}
      ≤ μ.real ((Good (L - 1))ᶜ ∪
          (Good (L - 1) ∩ {G | ∀ u ∈ bridgeLayer U G (L - 1), ∀ v ∈ U L, ¬ G.Adj u v})) :=
        measureReal_mono hsub_ev (measure_ne_top _ _)
    _ ≤ μ.real (Good (L - 1))ᶜ +
          μ.real (Good (L - 1) ∩ {G | ∀ u ∈ bridgeLayer U G (L - 1), ∀ v ∈ U L, ¬ G.Adj u v}) :=
        measureReal_union_le _ _
    _ ≤ ((L - 1 : ℕ) : ℝ) * Real.exp (-c_bridge * (n : ℝ) ^ (1 / 3 : ℝ)) +
          Real.exp (-c_bridge * (n : ℝ) ^ (1 / 3 : ℝ)) :=
        add_le_add (hGood_compl (L - 1) le_rfl) hfinal_fail
    _ = (L : ℝ) * Real.exp (-c_bridge * (n : ℝ) ^ (1 / 3 : ℝ)) := by
        have hL_cast : ((L - 1 : ℕ) : ℝ) + 1 = (L : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hL1
        linear_combination Real.exp (-c_bridge * (n : ℝ) ^ (1 / 3 : ℝ)) * hL_cast
    _ ≤ (P.m : ℝ) * Real.exp (-c_bridge * (n : ℝ) ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hLm) (Real.exp_pos _).le

/-- Exponential failure bound (`≤ P.m * exp (-c_bridge * n^(1/3))`) for connecting two disjoint
sets `S_x, S_y ⊆ V \ B_excl` of size `≥ c_lo * n^(2/3)` avoiding an `o(n)` set `B_excl`. -/
theorem prob_not_reachable_between_sets_le (P : GraphModelParams)
    (hconn : P.IsConnectedCollapsed) {lam c_lo : ℝ} (hlam : 0 < lam)
    (hsup : 1 < P.perronRoot * lam) (hc_lo : 0 < c_lo) :
    ∃ c_excl > 0, ∃ c_bridge > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (B_excl S_x S_y : Finset (P.Vertex n)),
        Disjoint S_x S_y → Disjoint B_excl S_x → Disjoint B_excl S_y →
        ((B_excl ∪ S_x ∪ S_y).card : ℝ) ≤ c_excl * n →
        c_lo * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (S_x.card : ℝ) →
        c_lo * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (S_y.card : ℝ) →
        (P.measure (fun m ↦ lam / m) n).real
          {G : SimpleGraph (P.Vertex n) |
            ¬ ∃ x ∈ S_x, ∃ y ∈ S_y, ∃ w : G.Walk x y, ∀ v ∈ w.support, v ∉ B_excl} ≤
          (P.m : ℝ) * Real.exp (-c_bridge * (n : ℝ) ^ (1 / 3 : ℝ)) :=
  exists_bridge_probs_bound P hconn hlam hsup hc_lo

/-- `O(n^{-3})` corollary of `prob_not_reachable_between_sets_le`. -/
theorem prob_not_reachable_between_sets_le_rpow (P : GraphModelParams)
    (hconn : P.IsConnectedCollapsed) {lam c_lo : ℝ} (hlam : 0 < lam)
    (hsup : 1 < P.perronRoot * lam) (hc_lo : 0 < c_lo) :
    ∃ c_excl > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (B_excl S_x S_y : Finset (P.Vertex n)),
        Disjoint S_x S_y → Disjoint B_excl S_x → Disjoint B_excl S_y →
        ((B_excl ∪ S_x ∪ S_y).card : ℝ) ≤ c_excl * n →
        c_lo * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (S_x.card : ℝ) →
        c_lo * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (S_y.card : ℝ) →
        (P.measure (fun m ↦ lam / m) n).real
          {G : SimpleGraph (P.Vertex n) |
            ¬ ∃ x ∈ S_x, ∃ y ∈ S_y, ∃ w : G.Walk x y, ∀ v ∈ w.support, v ∉ B_excl} ≤
          (n : ℝ) ^ (-(3 : ℝ)) := by
  obtain ⟨c_excl, hc_excl, c_bridge, hc_bridge, hev⟩ :=
    prob_not_reachable_between_sets_le P hconn hlam hsup hc_lo
  have hlim : Tendsto (fun n : ℕ ↦ (P.m : ℝ) * ((n : ℝ) ^ 3 *
      Real.exp (-c_bridge * (n : ℝ) ^ (1 / 3 : ℝ)))) atTop (𝓝 0) := by
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 9).comp
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop hc_bridge)
    have h1 := h0.const_mul ((P.m : ℝ) / c_bridge ^ 9)
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpow : (c_bridge * (n : ℝ) ^ (1 / 3 : ℝ)) ^ 9 = c_bridge ^ 9 * (n : ℝ) ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 3 : ℝ)) 9, ← Real.rpow_mul hnr.le]
      norm_num
    simp only [Function.comp_apply, hpow]
    field_simp [hc_bridge.ne']
  refine ⟨c_excl, hc_excl, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hev,
    hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn hbr hle
      B_excl S_x S_y h1 h2 h3 h4 h5 h6
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hle1 : (P.m : ℝ) * ((n : ℝ) ^ 3 * Real.exp (-c_bridge * (n : ℝ) ^ (1 / 3 : ℝ))) ≤ 1 :=
    Set.mem_Iic.mp hle
  have hpow3 : (P.m : ℝ) * Real.exp (-c_bridge * (n : ℝ) ^ (1 / 3 : ℝ)) ≤ (n : ℝ) ^ (-(3 : ℝ)) := by
    rw [show (n : ℝ) ^ (-(3 : ℝ)) = ((n : ℝ) ^ 3)⁻¹ by rw [Real.rpow_neg hnr.le]; norm_num,
      inv_eq_one_div, le_div_iff₀ (pow_pos hnr 3)]
    calc ((P.m : ℝ) * Real.exp (-c_bridge * (n : ℝ) ^ (1 / 3 : ℝ))) * (n : ℝ) ^ 3
        = (P.m : ℝ) * ((n : ℝ) ^ 3 * Real.exp (-c_bridge * (n : ℝ) ^ (1 / 3 : ℝ))) := by ring
      _ ≤ 1 := hle1
  exact (hbr B_excl S_x S_y h1 h2 h3 h4 h5 h6).trans hpow3

end BridgeSection

/-! ### 2. Generic `ExploreAdapter` Tails and Revealed-Edge Containment -/

section GenericAdapterTails

section
variable {P : GraphModelParams} {n : ℕ}

/-- Stopping time `ad.stopTime` is a stopping time for `exploreFiltration cond mask A₀`. -/
theorem isStoppingTime_adStopTime {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ : Finset (P.Vertex n)}
    (ad : ExploreAdapter P n cond mask A₀) :
    IsStoppingTime (exploreFiltration cond mask A₀) (fun ω ↦ (ad.stopTime ω.1 : ℕ∞)) := fun t ↦ by
  refine measurableSet_comap_top_of_eq fun ω₁ ω₂ h ↦ ?_
  have htr : exploreTraj cond mask ω₁.1 A₀ t = exploreTraj cond mask ω₂.1 A₀ t :=
    congrFun (congrArg Prod.fst h) (Fin.last t)
  change (ad.stopTime ω₁.1 : ℕ∞) ≤ t ↔ (ad.stopTime ω₂.1 : ℕ∞) ≤ t
  norm_cast
  rw [← not_iff_not, not_le, not_le, ad.lt_stop_iff, ad.lt_stop_iff, htr]

/-- When `Disjoint K A₀` and `∀ U, mask U ⊆ U \ K`, the exploration trajectory remains outside `K`
and all revealed pairs lie in `freePairs (P.Vertex n) K`. -/
theorem exploreTraj_disjoint_of_mask_sdiff {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ K : Finset (P.Vertex n)}
    (hdisj : Disjoint K A₀) (hmask : ∀ U, mask U ⊆ U \ K)
    (G : SimpleGraph (P.Vertex n)) :
    ∀ t : ℕ, Disjoint K ((exploreTraj cond mask G A₀ t).R ∪ (exploreTraj cond mask G A₀ t).A)
  | 0 => by simp only [exploreTraj, upperInit_def, Finset.empty_union]; exact hdisj
  | t + 1 => by
    classical
    have ih := exploreTraj_disjoint_of_mask_sdiff (cond := cond) hdisj hmask G t
    change Disjoint K ((exploreStep cond mask G _).R ∪ (exploreStep cond mask G _).A)
    by_cases h : cond (exploreTraj cond mask G A₀ t) = true ∧
        (exploreTraj cond mask G A₀ t).A.Nonempty
    · rw [exploreStep_of_cond G h]
      let st := exploreTraj cond mask G A₀ t
      let v := st.A.min' h.2
      have hvK : Disjoint K {v} := Finset.disjoint_singleton_right.mpr
        (Finset.disjoint_right.mp ih (Finset.mem_union_right _ (Finset.min'_mem _ h.2)))
      have hnbhK : Disjoint K ((mask st.U).filter fun y ↦ G.Adj v y) :=
        Finset.disjoint_right.mpr fun y hy ↦
          (Finset.mem_sdiff.mp (hmask st.U (Finset.filter_subset _ _ hy))).2
      rw [Finset.insert_eq, Finset.disjoint_union_right, Finset.disjoint_union_right,
        Finset.disjoint_union_right]
      exact ⟨⟨hvK, ih.mono_right Finset.subset_union_left⟩,
        ⟨ih.mono_right ((Finset.erase_subset _ _).trans Finset.subset_union_right), hnbhK⟩⟩
    · rw [exploreStep_of_not_cond G h]; exact ih

/-- All pairs queried by an `ExploreAdapter` with `mask U ⊆ U \ K` starting disjointly from `K`
lie in `freePairs (P.Vertex n) K`. -/
theorem revealedPairsAd_subset_freePairs {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ K : Finset (P.Vertex n)}
    (ad : ExploreAdapter P n cond mask A₀) (hdisj : Disjoint K A₀)
    (hmask : ∀ U, mask U ⊆ U \ K) (G : SimpleGraph (P.Vertex n)) (t : ℕ) :
    revealedPairsAd ad G t ⊆ freePairs (P.Vertex n) K := by
  classical
  intro e he
  rw [mem_freePairs_iff]
  refine ⟨revealedPairsAd_nonDiag ad G t e he, fun w hwK hwe ↦ ?_⟩
  obtain ⟨s, _, hs, y, hyM, rfl⟩ := exists_endpoints_of_mem_revealedPairsAd ad G t he
  rcases Sym2.mem_iff.mp hwe with rfl | rfl
  · exact Finset.disjoint_left.mp (exploreTraj_disjoint_of_mask_sdiff hdisj hmask G s)
      hwK (Finset.mem_union_right _ (Finset.min'_mem _ (ad_nonempty ad hs)))
  · exact (Finset.mem_sdiff.mp (hmask _ hyM)).2 hwK

/-- Generic upper-tail exponential bound for `uDotVec W t - uDotVec W 0 + stepITerm t` on an
`ExploreAdapter`. -/
theorem prob_adWalk_add_ITerm_ge_le {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ : Finset (P.Vertex n)}
    (ad : ExploreAdapter P n cond mask A₀) {p θ C : ℝ} (hp : 0 ≤ p) (hθ : 0 ≤ θ) (hC0 : 0 ≤ C)
    (W : ExploreSample P n → ℕ → Fin P.m → ℤ)
    (hW_sm : ∀ {t} {ω₁ ω₂}, exploreHist cond mask A₀ t ω₁ = exploreHist cond mask A₀ t ω₂ →
      ∀ i ≤ t, W ω₁ i = W ω₂ i)
    (S : ExploreSample P n → ℕ → Finset (P.Vertex n))
    (hS_sm : ∀ s ω₁ ω₂, exploreHist cond mask A₀ s ω₁ = exploreHist cond mask A₀ s ω₂ →
      S ω₁ s = S ω₂ s)
    (hW_step : ∀ ω s l, W ω (s + 1) l = W ω s l +
      ((S ω s ∩ P.typeSet n l).sum fun y ↦ if ad.stepVars ω s y then (1 : ℤ) else 0) -
      if l = ad.chosenType ω.1 s then (1 : ℤ) else 0)
    (hC : ∀ k : Fin P.m,
      Real.exp (P.perronVec k * ((n : ℝ) * p * P.perronRoot * (Real.exp θ - 1))) ≤ C)
    (t : ℕ) (B : ℝ) :
    (exploreMeasure P p n).real
        {ω | B ≤ uDotVec P (W ω t) - uDotVec P (W ω 0) +
          stepITerm P (fun i ↦ ad.chosenType ω.1 i) t} ≤
      Real.exp (-θ * B) * C ^ t := by
  let IT : ExploreSample P n → ℕ → ℝ :=
    fun ω s ↦ stepITerm P (fun i ↦ ad.chosenType ω.1 i) s
  let M : ExploreSample P n → ℕ → ℝ := fun ω s ↦
    uDotVec P (W ω s) - uDotVec P (W ω 0) + IT ω s
  have hsub : {ω : ExploreSample P n | B ≤ M ω t} ⊆
      {ω : ExploreSample P n | Real.exp (θ * B) ≤ Real.exp (θ * M ω t)} := fun ω hω ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hθ)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    (tower_mgf_prob_le (cond := cond) (mask := mask)
    (A₀ := A₀) p θ C hC0 M (fun s ↦ (measurable_of_comap_explore fun ω₁ ω₂ h ↦ by
      simp only [M, IT, stepITerm_def]
      rw [hW_sm h s le_rfl, hW_sm h 0 (Nat.zero_le s)]
      congr 1; exact Finset.sum_congr rfl fun i hi ↦ congrArg P.perronVec <|
        ad.chosenType_eq ω₁.1 ω₂.1 i (congrFun (congrArg Prod.fst h)
          ⟨i, (Finset.mem_range.mp hi).trans (Nat.lt_succ_self s)⟩)).stronglyMeasurable)
    (fun ω ↦ by simp [M, IT, stepITerm_def]) (fun s g hg hg0 ↦ by
      refine integral_mul_exp_add_I_step_ad_le ad p s W hW_sm (fun ω ↦ S ω s) (hS_sm s)
        (fun ω l ↦ hW_step ω s l) θ C hg hg0 fun ω _ ↦ ?_
      refine (stepBernoulliExpectation_exp_le_of_nonneg P hp (ad.chosenType ω.1 s)
        (S ω s) hθ).trans ?_
      have heq : P.perronVec (ad.chosenType ω.1 s) *
            (-θ + (n : ℝ) * p * P.perronRoot * (Real.exp θ - 1)) =
          -θ * P.perronVec (ad.chosenType ω.1 s) + P.perronVec (ad.chosenType ω.1 s) *
            ((n : ℝ) * p * P.perronRoot * (Real.exp θ - 1)) := by ring
      rw [heq, Real.exp_add]
      exact (mul_le_mul_of_nonneg_left (hC (ad.chosenType ω.1 s)) (Real.exp_pos _).le).trans_eq
        (mul_comm _ _)) t B)

/-- Generic unstopped lower-tail exponential bound for `uDotVec W t - uDotVec W 0` on an
`ExploreAdapter`. -/
theorem prob_adWalk_sub_init_le_le {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ : Finset (P.Vertex n)}
    (ad : ExploreAdapter P n cond mask A₀) {p r θ C : ℝ} (hp : 0 ≤ p)
    (hp1 : ∀ k l, P.c k l * p ≤ 1) (hθ : θ ≤ 0) (hC0 : 0 ≤ C)
    (W : ExploreSample P n → ℕ → Fin P.m → ℤ)
    (hW_sm : ∀ {t} {ω₁ ω₂}, exploreHist cond mask A₀ t ω₁ = exploreHist cond mask A₀ t ω₂ →
      ∀ i ≤ t, W ω₁ i = W ω₂ i)
    (S : ExploreSample P n → ℕ → Finset (P.Vertex n))
    (hS_sm : ∀ s ω₁ ω₂, exploreHist cond mask A₀ s ω₁ = exploreHist cond mask A₀ s ω₂ →
      S ω₁ s = S ω₂ s)
    (hS_card : ∀ ω s l, r * (P.a l * (n : ℝ)) ≤ ((S ω s ∩ P.typeSet n l).card : ℝ))
    (hW_step : ∀ ω s l, W ω (s + 1) l = W ω s l +
      ((S ω s ∩ P.typeSet n l).sum fun y ↦ if ad.stepVars ω s y then (1 : ℤ) else 0) -
      if l = ad.chosenType ω.1 s then (1 : ℤ) else 0)
    (hC : ∀ k : Fin P.m,
      Real.exp (P.perronVec k * (-θ + r * (n : ℝ) * p * P.perronRoot * (Real.exp θ - 1))) ≤ C)
    (t : ℕ) (B : ℝ) :
    (exploreMeasure P p n).real {ω | uDotVec P (W ω t) - uDotVec P (W ω 0) ≤ B} ≤
      Real.exp (-θ * B) * C ^ t := by
  let M : ExploreSample P n → ℕ → ℝ := fun ω s ↦ uDotVec P (W ω s) - uDotVec P (W ω 0)
  have hsub : {ω : ExploreSample P n | M ω t ≤ B} ⊆
      {ω : ExploreSample P n | Real.exp (θ * B) ≤ Real.exp (θ * M ω t)} := fun ω hω ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hω hθ)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    (tower_mgf_prob_le (cond := cond) (mask := mask)
    (A₀ := A₀) p θ C hC0 M (fun s ↦ (measurable_of_comap_explore fun _ _ h ↦ by
      simp only [M]; rw [hW_sm h s le_rfl, hW_sm h 0 (Nat.zero_le s)]).stronglyMeasurable)
    (fun ω ↦ by simp [M]) (fun s g hg hg0 ↦ by
      let g' : ExploreSample P n → ℝ := fun ω ↦ g ω * Real.exp (θ * (-uDotVec P (W ω 0)))
      have hg' : StronglyMeasurable[(exploreFiltration cond mask A₀ s)] g' :=
        (hg.mul ((measurable_of_comap_explore fun _ _ h ↦ by
          simp [hW_sm h 0 (Nat.zero_le s)]).stronglyMeasurable))
      have hs := (integral_mul_exp_walk_step_ad_le ad p s W (fun _ _ h ↦ hW_sm h s le_rfl)
        (fun ω ↦ S ω s) (hS_sm s) (fun ω l ↦ hW_step ω s l) hg'
        (fun ω ↦ mul_nonneg (hg0 ω) (Real.exp_pos _).le) (fun ω _ ↦
          stepBernoulliExpectation_exp_le_of_nonpos P hp hp1 (ad.chosenType ω.1 s) (S ω s)
            (hS_card ω s) hθ) (B := fun k ↦ Real.exp (P.perronVec k *
          (-θ + r * (n : ℝ) * p * P.perronRoot * (Real.exp θ - 1))))).trans
        (integral_mul_B_le_const ad s hC (fun _ _ h ↦ hW_sm h s le_rfl) hg'
          (fun ω ↦ mul_nonneg (hg0 ω) (Real.exp_pos _).le) θ p)
      have heq : ∀ s' ω, g ω * Real.exp (θ * (uDotVec P (W ω s') - uDotVec P (W ω 0))) =
          g' ω * Real.exp (θ * uDotVec P (W ω s')) := fun s' ω ↦ by
        dsimp only [g']; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      simpa [M, heq] using hs) t B)

/-- Generic stopped lower-tail exponential bound for `uDotVec W t - uDotVec W 0` when
`t ≤ ad.stopTime`. -/
theorem prob_adWalk_sub_init_le_and_le_stop_le {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ : Finset (P.Vertex n)}
    (ad : ExploreAdapter P n cond mask A₀) {p r θ C : ℝ} (hp : 0 ≤ p)
    (hp1 : ∀ k l, P.c k l * p ≤ 1) (hθ : θ ≤ 0) (hC0 : 0 < C)
    (W : ExploreSample P n → ℕ → Fin P.m → ℤ)
    (hW_sm : ∀ {t} {ω₁ ω₂}, exploreHist cond mask A₀ t ω₁ = exploreHist cond mask A₀ t ω₂ →
      ∀ i ≤ t, W ω₁ i = W ω₂ i)
    (S : ExploreSample P n → ℕ → Finset (P.Vertex n))
    (hS_sm : ∀ s ω₁ ω₂, exploreHist cond mask A₀ s ω₁ = exploreHist cond mask A₀ s ω₂ →
      S ω₁ s = S ω₂ s)
    (hS_card : ∀ ω s, s < ad.stopTime ω.1 →
      ∀ l, r * (P.a l * (n : ℝ)) ≤ ((S ω s ∩ P.typeSet n l).card : ℝ))
    (hW_step : ∀ ω s l, W ω (s + 1) l = W ω s l +
      ((S ω s ∩ P.typeSet n l).sum fun y ↦ if ad.stepVars ω s y then (1 : ℤ) else 0) -
      if l = ad.chosenType ω.1 s then (1 : ℤ) else 0)
    (hC : ∀ k : Fin P.m,
      Real.exp (P.perronVec k * (-θ + r * (n : ℝ) * p * P.perronRoot * (Real.exp θ - 1))) ≤ C)
    (t : ℕ) (B : ℝ) :
    (exploreMeasure P p n).real
        {ω | t ≤ ad.stopTime ω.1 ∧ uDotVec P (W ω t) - uDotVec P (W ω 0) ≤ B} ≤
      Real.exp (-θ * B) * C ^ t := by
  let X : ExploreSample P n → ℕ → ℝ := fun ω s ↦
    Real.exp (θ * (uDotVec P (W ω s) - uDotVec P (W ω 0)))
  have hX_ad : StronglyAdapted (exploreFiltration cond mask A₀) (fun s ω ↦ X ω s) := fun s ↦
    (measurable_of_comap_explore fun _ _ h ↦ by
      simp [X, hW_sm h s le_rfl, hW_sm h 0 (Nat.zero_le s)]).stronglyMeasurable
  have hstop := stopped_exp_integral_le (cond := cond) (mask := mask) (A₀ := A₀) p C hC0 X
    hX_ad (fun ω ↦ ad.stopTime ω.1) (isStoppingTime_adStopTime ad)
    (fun s g hg hg0 hg_lt ↦ by
      let g' : ExploreSample P n → ℝ := fun ω ↦ g ω * Real.exp (θ * (-uDotVec P (W ω 0)))
      have hg' : StronglyMeasurable[(exploreFiltration cond mask A₀ s)] g' :=
        (hg.mul ((measurable_of_comap_explore fun _ _ h ↦ by
          simp [hW_sm h 0 (Nat.zero_le s)]).stronglyMeasurable))
      have hs := (integral_mul_exp_walk_step_ad_le ad p s W (fun _ _ h ↦ hW_sm h s le_rfl)
        (fun ω ↦ S ω s) (hS_sm s) (fun ω l ↦ hW_step ω s l) hg'
        (fun ω ↦ mul_nonneg (hg0 ω) (Real.exp_pos _).le)
        (fun ω hgz ↦ stepBernoulliExpectation_exp_le_of_nonpos P hp hp1 (ad.chosenType ω.1 s)
          (S ω s) (hS_card ω s (hg_lt ω fun h0 ↦ hgz (by simp [g', h0]))) hθ)
        (B := fun k ↦ Real.exp (P.perronVec k *
          (-θ + r * (n : ℝ) * p * P.perronRoot * (Real.exp θ - 1))))).trans
        (integral_mul_B_le_const ad s hC (fun _ _ h ↦ hW_sm h s le_rfl) hg'
          (fun ω ↦ mul_nonneg (hg0 ω) (Real.exp_pos _).le) θ p)
      have heq : ∀ s' ω, g ω * Real.exp (θ * (uDotVec P (W ω s') - uDotVec P (W ω 0))) =
          g' ω * Real.exp (θ * uDotVec P (W ω s')) := fun s' ω ↦ by
        dsimp only [g']; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      simpa [X, heq] using hs) t
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := exploreMeasure P p n)
    (f := fun ω ↦ C ^ (-(Nat.cast (min (ad.stopTime ω.1) t) : ℤ)) *
      X ω (min (ad.stopTime ω.1) t))
    (ae_of_all _ fun _ ↦ mul_nonneg (zpow_pos hC0 _).le (Real.exp_pos _).le)
    (integrable_of_restrict_range t (fun ω₁ ω₂ hG hζ ↦ by
      have hhist := exploreHist_eq_of_restrict (cond := cond) (mask := mask) (A₀ := A₀)
        le_rfl hG hζ
      simp [X, hG, hW_sm hhist _ (min_le_right _ _), hW_sm hhist 0 (Nat.zero_le t)]) p)
    (C ^ (-(t : ℤ)) * Real.exp (θ * B))
  have hsub : {ω : ExploreSample P n | t ≤ ad.stopTime ω.1 ∧
        uDotVec P (W ω t) - uDotVec P (W ω 0) ≤ B} ⊆
      {ω : ExploreSample P n | C ^ (-(t : ℤ)) * Real.exp (θ * B) ≤
        C ^ (-(Nat.cast (min (ad.stopTime ω.1) t) : ℤ)) * X ω (min (ad.stopTime ω.1) t)} :=
    fun ω ⟨ht, hB⟩ ↦ by
      dsimp only [Set.mem_ofPred_eq]; rw [min_eq_right ht]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hB hθ))
        (zpow_pos hC0 _).le
  have h0 : ∫ ω, X ω 0 ∂(exploreMeasure P p n) = 1 := by simp [X]
  have hle : C ^ (-(t : ℤ)) * Real.exp (θ * B) * (exploreMeasure P p n).real
        {ω | t ≤ ad.stopTime ω.1 ∧ uDotVec P (W ω t) - uDotVec P (W ω 0) ≤ B} ≤ 1 :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top _ _))
      (mul_nonneg (zpow_pos hC0 _).le (Real.exp_pos _).le)).trans
      (hmarkov.trans (hstop.trans h0.le))
  have hinv : Real.exp (-θ * B) * C ^ t * (C ^ (-(t : ℤ)) * Real.exp (θ * B)) = 1 := by
    rw [← zpow_natCast, show Real.exp (-θ * B) * C ^ (t : ℤ) * (C ^ (-(t : ℤ)) * Real.exp (θ * B)) =
      (Real.exp (-θ * B) * Real.exp (θ * B)) * (C ^ (t : ℤ) * C ^ (-(t : ℤ))) from by ring,
      ← Real.exp_add, ← zpow_add₀ hC0.ne']
    simp
  calc (exploreMeasure P p n).real
        {ω | t ≤ ad.stopTime ω.1 ∧ uDotVec P (W ω t) - uDotVec P (W ω 0) ≤ B}
      = (Real.exp (-θ * B) * C ^ t) * (C ^ (-(t : ℤ)) * Real.exp (θ * B) *
          (exploreMeasure P p n).real {ω | t ≤ ad.stopTime ω.1 ∧
            uDotVec P (W ω t) - uDotVec P (W ω 0) ≤ B}) := by
        rw [← mul_assoc, hinv, one_mul]
    _ ≤ Real.exp (-θ * B) * C ^ t := by
        simpa [mul_one] using mul_le_mul_of_nonneg_left hle
          (mul_nonneg (Real.exp_pos _).le (pow_nonneg hC0.le t))

/-- Generic unstopped eventual zero-hitting bound for any `ExploreAdapter` walk with
`W ω 0 l = (A₀ ∩ P.typeSet n l).card`. -/
theorem prob_adWalk_hitZero_unstopped_le {cond : UpperState P n → Bool}
    {mask : Finset (P.Vertex n) → Finset (P.Vertex n)} {A₀ : Finset (P.Vertex n)}
    (ad : ExploreAdapter P n cond mask A₀) {p r θ : ℝ} (hp : 0 ≤ p)
    (hp1 : ∀ k l, P.c k l * p ≤ 1) (hθ : θ ≤ 0)
    (W : ExploreSample P n → ℕ → Fin P.m → ℤ)
    (hW0 : ∀ ω l, W ω 0 l = ((A₀ ∩ P.typeSet n l).card : ℤ))
    (hW_sm : ∀ {t} {ω₁ ω₂}, exploreHist cond mask A₀ t ω₁ = exploreHist cond mask A₀ t ω₂ →
      ∀ i ≤ t, W ω₁ i = W ω₂ i)
    (S : ExploreSample P n → ℕ → Finset (P.Vertex n))
    (hS_sm : ∀ s ω₁ ω₂, exploreHist cond mask A₀ s ω₁ = exploreHist cond mask A₀ s ω₂ →
      S ω₁ s = S ω₂ s)
    (hS_card : ∀ ω s l, r * (P.a l * (n : ℝ)) ≤ ((S ω s ∩ P.typeSet n l).card : ℝ))
    (hW_step : ∀ ω s l, W ω (s + 1) l = W ω s l +
      ((S ω s ∩ P.typeSet n l).sum fun y ↦ if ad.stepVars ω s y then (1 : ℤ) else 0) -
      if l = ad.chosenType ω.1 s then (1 : ℤ) else 0)
    (hC : ∀ k : Fin P.m,
      Real.exp (P.perronVec k * (-θ + r * (n : ℝ) * p * P.perronRoot * (Real.exp θ - 1))) ≤ 1) :
    (exploreMeasure P p n).real {ω | ∃ t : ℕ, W ω t = 0} ≤
      Real.exp (θ * ∑ l : Fin P.m, P.perronVec l * ((A₀ ∩ P.typeSet n l).card : ℝ)) := by
  have hwithin : ∀ N : ℕ, (exploreMeasure P p n).real {ω | ∃ t ≤ N, W ω t = 0} ≤
      Real.exp (θ * ∑ l : Fin P.m, P.perronVec l * ((A₀ ∩ P.typeSet n l).card : ℝ)) := by
    intro N
    let τ : ExploreSample P n → ℕ := fun ω ↦ truncatedHitZero (W ω) N
    have hτ : IsStoppingTime (exploreFiltration cond mask A₀) (fun ω ↦ (τ ω : ℕ∞)) := fun t ↦ by
      refine measurableSet_comap_top_of_eq fun ω₁ ω₂ h ↦ ?_
      have heq : τ ω₁ ≤ t ↔ τ ω₂ ≤ t := by
        by_cases ht : t < N
        · rw [truncatedHitZero_le_iff_of_lt (W ω₁) ht, truncatedHitZero_le_iff_of_lt (W ω₂) ht]
          exact exists_congr fun s ↦ and_congr_right fun hs ↦ by rw [hW_sm h s hs]
        · simp [τ, (truncatedHitZero_le _ N).trans (not_lt.mp ht)]
      change (τ ω₁ : ℕ∞) ≤ t ↔ (τ ω₂ : ℕ∞) ≤ t
      exact_mod_cast heq
    let X : ExploreSample P n → ℕ → ℝ := fun ω t ↦ Real.exp (θ * uDotVec P (W ω t))
    have hstop := stopped_exp_integral_le (cond := cond) (mask := mask) (A₀ := A₀) p 1 one_pos X
      (fun t ↦ (measurable_of_comap_explore fun _ _ h ↦ by
        simp [X, hW_sm h t le_rfl]).stronglyMeasurable)
      τ hτ (fun s g hg hg0 _ ↦
        (integral_mul_exp_walk_step_ad_le ad p s W (fun _ _ h ↦ hW_sm h s le_rfl)
          (fun ω ↦ S ω s) (hS_sm s) (fun ω l ↦ hW_step ω s l) hg hg0 (fun ω _ ↦
          stepBernoulliExpectation_exp_le_of_nonpos P hp hp1 (ad.chosenType ω.1 s) (S ω s)
            (hS_card ω s) hθ) (B := fun k ↦ Real.exp (P.perronVec k *
          (-θ + r * (n : ℝ) * p * P.perronRoot * (Real.exp θ - 1))))).trans
          (integral_mul_B_le_const ad s hC (fun _ _ h ↦ hW_sm h s le_rfl) hg hg0 θ p)) N
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := exploreMeasure P p n)
      (f := fun ω ↦ (1 : ℝ) ^ (-(Nat.cast (min (τ ω) N) : ℤ)) * X ω (min (τ ω) N))
      (ae_of_all _ fun _ ↦ mul_nonneg (by simp) (Real.exp_pos _).le)
      (integrable_of_restrict_range N (fun ω₁ ω₂ hG hζ ↦ by
        have heqW := hW_sm (exploreHist_eq_of_restrict (cond := cond) (mask := mask)
          (A₀ := A₀) le_rfl hG hζ)
        dsimp only [X]
        rw [show min (τ ω₁) N = min (τ ω₂) N from by
          simp [τ, truncatedHitZero_congr fun s hs ↦ heqW s hs], heqW _ (min_le_right _ _)]) p) 1
    have hsub : {ω : ExploreSample P n | ∃ t ≤ N, W ω t = 0} ⊆
        {ω | 1 ≤ (1 : ℝ) ^ (-(Nat.cast (min (τ ω) N) : ℤ)) * X ω (min (τ ω) N)} := by
      rintro ω ⟨t, ht, ht0⟩; change 1 ≤ _
      rw [min_eq_left (truncatedHitZero_le _ N)]
      simp [X, uDotVec_def, truncatedHitZero_eq_zero_of_exists (W ω) N ⟨t, ht, ht0⟩]
    have h0 : ∫ ω, X ω 0 ∂(exploreMeasure P p n) =
        Real.exp (θ * ∑ l : Fin P.m, P.perronVec l * ((A₀ ∩ P.typeSet n l).card : ℝ)) := by
      simp_rw [show ∀ ω, X ω 0 = Real.exp (θ * ∑ l : Fin P.m, P.perronVec l *
          ((A₀ ∩ P.typeSet n l).card : ℝ)) from fun ω ↦ by
        simp [X, uDotVec_def, hW0 ω], integral_const, measureReal_def, measure_univ,
        ENNReal.toReal_one, one_smul]
    rw [one_mul] at hmarkov
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hmarkov.trans (hstop.trans h0.le))
  let E : ℕ → Set (ExploreSample P n) := fun N ↦ {ω | ∃ t ≤ N, W ω t = 0}
  rw [show {ω : ExploreSample P n | ∃ t : ℕ, W ω t = 0} = ⋃ N : ℕ, E N from by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, t, le_rfl, ht⟩, fun ⟨_, t, _, ht⟩ ↦ ⟨t, ht⟩⟩,
    measureReal_def, (show Monotone E from fun _ _ hN ω ⟨t, ht, ht0⟩ ↦
      ⟨t, ht.trans hN, ht0⟩).measure_iUnion]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (iSup_le fun N ↦
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).mpr
      (hwithin N))).trans_eq (ENNReal.toReal_ofReal (Real.exp_pos _).le)

end

end GenericAdapterTails

end Papers.arxiv_2411_02898

