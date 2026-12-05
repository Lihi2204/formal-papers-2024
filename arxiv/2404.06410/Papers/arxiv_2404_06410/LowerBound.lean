module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Frieze, Aditya Raut, "The maximum
   degree of the $r$th power of a sparse random graph", arXiv:2404.06410,
   https://arxiv.org/abs/2404.06410. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06410.IteratedLogEstimates
public import Papers.arxiv_2404_06410.SphereExploration

import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment

/-!
# Second-Moment Asymptotic Lower Bounds on the Maximum Degree of `G(Fin n, p)^r`

This module formalizes under standard Lean axioms the second-moment lower-bound analysis for the
maximum degree `Δ(G^r)` (`powerMaxDegree G r`) of the `r`-th distance power of a sparse
Erdős–Rényi random graph `G(Fin n, p_n)` with `p_n = c / n` (`c > 0`, `r ≥ 2`).

## Main declarations

- **Isomorphism invariance and vertex-transitivity in `G(V, p)`**:
  `Papers.«arxiv-2404.06410».ncard_neighborSet_graphPower_congr`,
  `Papers.«arxiv-2404.06410».powerMaxDegree_congr`,
  `Papers.«arxiv-2404.06410».binomialRandom_real_ncard_neighborSet_graphPower_eq_congr`,
  `Papers.«arxiv-2404.06410».binomialRandom_real_lt_ncard_neighborSet_graphPower_eq`.
- **Reusable Paley–Zygmund second-moment engine**:
  `Papers.«arxiv-2404.06410».tendsto_binomialRandom_powerMaxDegree_gt_of_marginal_ge`.
- **Quantitative relative-error lower bound**:
  `Papers.«arxiv-2404.06410».lowerRateConst`,
  `Papers.«arxiv-2404.06410».lowerRateConst_def`,
  `Papers.«arxiv-2404.06410».lowerRateConst_pos`,
  `Papers.«arxiv-2404.06410».tendsto_binomialRandom_powerMaxDegree_gt_quantitative`,
  `Papers.«arxiv-2404.06410».tendsto_sparseRandom_powerMaxDegree_gt_quantitative`.
- **Fixed-`ε` asymptotic lower bound**:
  `Papers.«arxiv-2404.06410».tendsto_binomialRandom_powerMaxDegree_ge`,
  `Papers.«arxiv-2404.06410».tendsto_sparseRandom_powerMaxDegree_ge`.
- **Standing-assumption counterexample to unscaled `1 / log_{(r+1)} n` upper perturbation**:
  `Papers.«arxiv-2404.06410».tendsto_sparseRandom_powerMaxDegree_gt_unscaled_add_one`,
  `Papers.«arxiv-2404.06410».tendsto_sparseRandom_powerMaxDegree_le_unscaled_add_zero`.

## Source correspondence

- `main.tex` (arXiv:2404.06410v1, Section 2.2, lines 371–399):
  - First-moment marginal bound via the constructive witness profile `ℓ_*` (lines 373–382):
    `eventually_witnessProfile_marginal_ge`,
    `tendsto_binomialRandom_powerMaxDegree_gt_quantitative`.
  - Paley–Zygmund second-moment decomposition separating pairs at graph distance `> 2r` from pairs
    in the closed `2r`-ball and truncating on `Δ(G_{n,p}) ≤ ⌊(1 + η_n) μ_n⌋` via multiplicative
    Chernoff concentration (lines 384–399):
    `tendsto_binomialRandom_powerMaxDegree_gt_of_marginal_ge`.
  - Asymptotic lower half of Theorem 1 (`Δ(G^r) ≥ (1 - ε) d_*` w.h.p. for fixed `ε > 0`,
    lines 36–40 and 372): `tendsto_binomialRandom_powerMaxDegree_ge`,
    `tendsto_sparseRandom_powerMaxDegree_ge`.

## Formalization notes

- In Section 2.1 (line 328), the intermediate claim writes an unscaled relative error
  `ε = 1 / log_{(r+1)} n` independent of `c` and `r`, whereas in Section 2.2 (lines 387–394) the
  balls of radius `r` around `v_1` and `v_j` are disjoint once `d(v_1, v_j) > 2r` (rather than
  `d(v_1, v_j) > r`). Both `tendsto_binomialRandom_powerMaxDegree_gt_of_marginal_ge` (splitting at
  radius `2r`) and `lowerRateConst` (incorporating explicit `c`- and `r`-dependent constants) make
  the quantitative argument sharp. Moreover,
  `tendsto_sparseRandom_powerMaxDegree_le_unscaled_add_zero` demonstrates under all standing
  assumptions of the paper (`r ≥ 2`, `c = 4 * exp (4r + 4) > 0`, `p_n = min (c / n) 1`) that
  `P(Δ(G^r) ≤ d_* (1 + 1 / log_{(r+1)} n)) → 0` as `n → ∞`, confirming that the `O_{c,r}(1)`
  constant factor on `1 / log_{(r+1)} n` is genuinely required when `c` is large.
-/

public section

namespace Papers.arxiv_2404_06410

open Filter MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Isomorphism invariance and vertex-transitivity of `r`-ball degrees -/

private def comapPermIso {V : Type*} (G : SimpleGraph V) (π : Equiv.Perm V) :
    G.comap π ≃g G where
  toEquiv := π
  map_rel_iff' := by intro a b; simp

private lemma image_neighborSet_iso {V W : Type*} {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (e : H₁ ≃g H₂) (u : V) :
    e '' H₁.neighborSet u = H₂.neighborSet (e u) := by
  ext w
  simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
  refine ⟨fun ⟨x, hx, hxw⟩ ↦ hxw ▸ e.map_rel_iff.mpr hx,
    fun hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩⟩
  rw [← e.map_rel_iff, e.apply_symm_apply]; exact hw

/-- Graph isomorphisms preserve neighbor-set cardinalities in every `r`-th distance power. -/
theorem ncard_neighborSet_graphPower_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : ℕ) (u : V) :
    ((G.graphPower r).neighborSet u).ncard = ((H.graphPower r).neighborSet (e u)).ncard := by
  have himg := image_neighborSet_iso (e.graphPower r) u
  rw [SimpleGraph.Iso.graphPower_apply] at himg
  rw [← himg, Set.ncard_image_of_injective _ (e.graphPower r).injective]

/-- Graph isomorphisms between finite vertex types preserve `powerMaxDegree`. -/
theorem powerMaxDegree_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (r : ℕ) :
    powerMaxDegree G r = powerMaxDegree H r := by
  refine le_antisymm (powerMaxDegree_le_iff.mpr fun u ↦ ?_) (powerMaxDegree_le_iff.mpr fun w ↦ ?_)
  · rw [ncard_neighborSet_graphPower_congr e r u]
    exact ncard_neighborSet_graphPower_le_powerMaxDegree H r (e u)
  · rw [ncard_neighborSet_graphPower_congr e.symm r w]
    exact ncard_neighborSet_graphPower_le_powerMaxDegree G r (e.symm w)

private lemma binomialRandom_real_neighborSet_graphPower_pred_eq {V : Type*} [Finite V]
    (u v : V) (p : unitInterval) (r : ℕ) (Q : ℕ → Prop) :
    (G(V, p)).real {G : SimpleGraph V | Q ((G.graphPower r).neighborSet u).ncard} =
      (G(V, p)).real {G : SimpleGraph V | Q ((G.graphPower r).neighborSet v).ncard} := by
  classical
  let π : Equiv.Perm V := Equiv.swap u v
  let Sv : Set (SimpleGraph V) := {G : SimpleGraph V | Q ((G.graphPower r).neighborSet v).ncard}
  have hpre : SimpleGraph.comap π ⁻¹' Sv =
      {G : SimpleGraph V | Q ((G.graphPower r).neighborSet u).ncard} := by
    ext G
    have hncard := ncard_neighborSet_graphPower_congr (comapPermIso G π) r v
    change Q (((G.comap π).graphPower r).neighborSet v).ncard ↔
      Q ((G.graphPower r).neighborSet u).ncard
    rw [hncard]
    simp [comapPermIso, π]
  calc
    (G(V, p)).real {G : SimpleGraph V | Q ((G.graphPower r).neighborSet u).ncard}
      = (G(V, p)).real (SimpleGraph.comap π ⁻¹' Sv) := by rw [hpre]
    _ = ((G(V, p)).map (SimpleGraph.comap π)).real Sv :=
        (MeasureTheory.map_measureReal_apply
          (SimpleGraph.measurable_of_fintype_simpleGraph _)
          (Set.toFinite Sv).measurableSet).symm
    _ = (G(V, p)).real Sv := by rw [SimpleGraph.map_comap_perm_binomialRandom π p]

/-- **Vertex-transitivity of exact `r`-power degree events in `G(V, p)`**: on any finite vertex
type `V`, every pair of vertices `u, v : V` has the same marginal `r`-power degree distribution. -/
theorem binomialRandom_real_ncard_neighborSet_graphPower_eq_congr {V : Type*} [Finite V]
    (u v : V) (p : unitInterval) (r d : ℕ) :
    (G(V, p)).real {G : SimpleGraph V | ((G.graphPower r).neighborSet u).ncard = d} =
      (G(V, p)).real {G : SimpleGraph V | ((G.graphPower r).neighborSet v).ncard = d} :=
  binomialRandom_real_neighborSet_graphPower_pred_eq u v p r (· = d)

/-- **Vertex-transitivity of upper-tail `r`-power degree events in `G(V, p)`**: on any finite
vertex type `V`, `{G | L < |N_{G^r}(u)|}` has the same probability under `G(V, p)` for all
`u, v : V`. -/
theorem binomialRandom_real_lt_ncard_neighborSet_graphPower_eq {V : Type*} [Finite V]
    (u v : V) (p : unitInterval) (r L : ℕ) :
    (G(V, p)).real {G : SimpleGraph V | L < ((G.graphPower r).neighborSet u).ncard} =
      (G(V, p)).real {G : SimpleGraph V | L < ((G.graphPower r).neighborSet v).ncard} :=
  binomialRandom_real_neighborSet_graphPower_pred_eq u v p r (L < ·)

/-! ### 2. Reusable Paley–Zygmund second-moment engine for `powerMaxDegree` -/

private noncomputable def baseMaxDeg {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  @SimpleGraph.maxDegree V G _ (Classical.decRel _)

private def highDegEvent (n r L : ℕ) (u : Fin n) : Set (SimpleGraph (Fin n)) :=
  {G : SimpleGraph (Fin n) | L < ((G.graphPower r).neighborSet u).ncard}

private noncomputable def highDegCount (n r L : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ u : Fin n, (highDegEvent n r L u).indicator (1 : SimpleGraph (Fin n) → ℝ) G

private lemma highDegCount_nonneg (n r L : ℕ) (G : SimpleGraph (Fin n)) :
    0 ≤ highDegCount n r L G :=
  Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) G

private lemma memLp_highDegCount (n r L : ℕ) (p : unitInterval) :
    MemLp (highDegCount n r L) 2 G(Fin n, p) :=
  memLp_finsetSum Finset.univ fun u _ ↦
    (memLp_const (μ := G(Fin n, p)) (p := 2) (1 : ℝ)).indicator
      (Set.toFinite (highDegEvent n r L u)).measurableSet.nullMeasurableSet

private lemma pos_highDegCount_subset (n r L : ℕ) :
    {G : SimpleGraph (Fin n) | 0 < highDegCount n r L G} ⊆
      {G : SimpleGraph (Fin n) | L < powerMaxDegree G r} := by
  intro G hG
  rw [Set.mem_ofPred_eq] at hG ⊢
  by_contra hle
  push Not at hle
  have hzero : highDegCount n r L G = 0 :=
    Finset.sum_eq_zero fun u _ ↦ Set.indicator_of_notMem
      (fun (hu : L < ((G.graphPower r).neighborSet u).ncard) ↦
        (hu.trans_le (ncard_neighborSet_graphPower_le_powerMaxDegree G r u)).not_ge hle)
      (1 : SimpleGraph (Fin n) → ℝ)
  linarith

private lemma integral_highDegCount {n : ℕ} (hn : 0 < n) (p : unitInterval) (r L : ℕ) :
    ∫ G, highDegCount n r L G ∂G(Fin n, p) =
      (n : ℝ) * (G(Fin n, p)).real (highDegEvent n r L ⟨0, hn⟩) := by
  change ∫ G, (∑ u ∈ (Finset.univ : Finset (Fin n)),
      (highDegEvent n r L u).indicator (1 : SimpleGraph (Fin n) → ℝ) G) ∂G(Fin n, p) = _
  rw [ProbabilityTheory.integral_sum_indicator_one G(Fin n, p) Finset.univ (highDegEvent n r L)
    (fun _ _ ↦ (Set.toFinite _).measurableSet)]
  have hcongr : ∀ u ∈ (Finset.univ : Finset (Fin n)),
      (G(Fin n, p)).real (highDegEvent n r L u) =
        (G(Fin n, p)).real (highDegEvent n r L ⟨0, hn⟩) := fun u _ ↦
    binomialRandom_real_lt_ncard_neighborSet_graphPower_eq u ⟨0, hn⟩ p r L
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

private lemma sum_indicator_near_eq_mul_ncard_metricBall (n r L : ℕ)
    (G : SimpleGraph (Fin n)) (u : Fin n) :
    (∑ v : Fin n, Set.indicator
        (highDegEvent n r L u ∩ {G' : SimpleGraph (Fin n) | G'.edist u v ≤ ((2 * r : ℕ) : ℕ∞)})
        (1 : SimpleGraph (Fin n) → ℝ) G) =
      (highDegEvent n r L u).indicator (1 : SimpleGraph (Fin n) → ℝ) G *
        ((G.metricBall u (2 * r)).ncard : ℝ) := by
  classical
  let B (v : Fin n) : Set (SimpleGraph (Fin n)) := {G' | G'.edist u v ≤ ((2 * r : ℕ) : ℕ∞)}
  change (∑ v : Fin n, (highDegEvent n r L u ∩ B v).indicator (1 : SimpleGraph (Fin n) → ℝ) G) = _
  by_cases hu : G ∈ highDegEvent n r L u
  · rw [Set.indicator_of_mem hu, Pi.one_apply, one_mul]
    have hterm : ∀ v : Fin n,
        (highDegEvent n r L u ∩ B v).indicator (1 : SimpleGraph (Fin n) → ℝ) G =
        if v ∈ G.metricBall u (2 * r) then (1 : ℝ) else 0 := fun v ↦ by
      by_cases hv : v ∈ G.metricBall u (2 * r)
      · have hmem : G ∈ highDegEvent n r L u ∩ B v := ⟨hu, SimpleGraph.mem_metricBall_iff.mp hv⟩
        simp only [hv, ↓reduceIte, Set.indicator_of_mem hmem, Pi.one_apply]
      · have hnot : G ∉ highDegEvent n r L u ∩ B v :=
          fun h ↦ hv (SimpleGraph.mem_metricBall_iff.mpr h.2)
        simp only [hv, ↓reduceIte, Set.indicator_of_notMem hnot]
    simp_rw [hterm]
    rw [Finset.sum_boole]
    have hfin : (Finset.univ.filter fun v : Fin n ↦ v ∈ G.metricBall u (2 * r)) =
        (G.metricBall u (2 * r)).toFinset := by ext v; simp
    rw [hfin, ← Set.ncard_coe_finset, Set.coe_toFinset]
  · rw [Set.indicator_of_notMem hu, zero_mul]
    exact Finset.sum_eq_zero fun v _ ↦ Set.indicator_of_notMem
      (fun (h : G ∈ highDegEvent n r L u ∩ B v) ↦ hu h.1) (1 : SimpleGraph (Fin n) → ℝ)

private lemma integral_sq_highDegCount_le {n : ℕ} (hn : 0 < n) (p : unitInterval) (r L : ℕ)
    {η : ℝ} (hη : 0 ≤ η) :
    let μ : ℝ := ((n - 1 : ℕ) : ℝ) * (p : ℝ)
    let M : ℕ := ⌊(1 + η) * μ⌋₊
    ∫ G, (highDegCount n r L G) ^ 2 ∂G(Fin n, p) ≤
      (∫ G, highDegCount n r L G ∂G(Fin n, p)) ^ 2 +
        ((M + 1 : ℕ) : ℝ) ^ (2 * r) * (∫ G, highDegCount n r L G ∂G(Fin n, p)) +
        (n : ℝ) ^ 3 * Real.exp (-μ * η ^ 2 / (2 + 2 * η / 3)) := by
  classical
  intro μ M
  let P := G(Fin n, p)
  let A := highDegEvent n r L
  have hsq : ∫ G, (highDegCount n r L G) ^ 2 ∂P = ∑ u : Fin n, ∑ v : Fin n, P.real (A u ∩ A v) :=
    ProbabilityTheory.integral_sq_sum_indicator_one P Finset.univ A
      (fun _ _ ↦ (Set.toFinite _).measurableSet)
  have hfst : ∫ G, highDegCount n r L G ∂P = ∑ u : Fin n, P.real (A u) :=
    ProbabilityTheory.integral_sum_indicator_one P Finset.univ A
      (fun _ _ ↦ (Set.toFinite _).measurableSet)
  let Dnear (u v : Fin n) : Set (SimpleGraph (Fin n)) := {G | G.edist u v ≤ ((2 * r : ℕ) : ℕ∞)}
  let Dfar (u v : Fin n) : Set (SimpleGraph (Fin n)) := {G | ((2 * r : ℕ) : ℕ∞) < G.edist u v}
  have hpair_le : ∀ u v : Fin n,
      P.real (A u ∩ A v) ≤ P.real (A u) * P.real (A v) + P.real (A u ∩ Dnear u v) := fun u v ↦ by
    have hunion : A u ∩ A v = ((A u ∩ A v) ∩ Dfar u v) ∪ ((A u ∩ A v) ∩ Dnear u v) := by
      ext G; simp only [Set.mem_inter_iff, Set.mem_union, Dfar, Dnear, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ (lt_or_ge (((2 * r : ℕ) : ℕ∞)) (G.edist u v)).elim
        (fun hlt ↦ Or.inl ⟨h, hlt⟩) (fun hle ↦ Or.inr ⟨h, hle⟩), fun h ↦ h.elim And.left And.left⟩
    have hdisj : Disjoint ((A u ∩ A v) ∩ Dfar u v) ((A u ∩ A v) ∩ Dnear u v) :=
      Set.disjoint_left.mpr fun G h₁ h₂ ↦ by
        have hlt : ((2 * r : ℕ) : ℕ∞) < G.edist u v := h₁.2
        exact hlt.not_ge h₂.2
    rw [hunion, measureReal_union hdisj (Set.toFinite _).measurableSet]
    have hfar_eq : (A u ∩ A v) ∩ Dfar u v =
        {G : SimpleGraph (Fin n) | L < ((G.graphPower r).neighborSet u).ncard ∧
          L < ((G.graphPower r).neighborSet v).ncard ∧ ((2 * r : ℕ) : ℕ∞) < G.edist u v} := by
      ext G; simp only [A, highDegEvent, Dfar, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
    exact add_le_add
      (hfar_eq ▸ binomialRandom_real_highPowerDeg_inter_edist_gt_le u v p r L)
      (measureReal_mono (fun _ h ↦ ⟨h.1.1, h.2⟩) (measure_ne_top _ _))
  have hsum_split : ∑ u : Fin n, ∑ v : Fin n, P.real (A u ∩ A v) ≤
      (∫ G, highDegCount n r L G ∂P) ^ 2 + ∑ u : Fin n, ∑ v : Fin n, P.real (A u ∩ Dnear u v) := by
    calc
      ∑ u : Fin n, ∑ v : Fin n, P.real (A u ∩ A v)
        ≤ ∑ u : Fin n, ∑ v : Fin n, (P.real (A u) * P.real (A v) + P.real (A u ∩ Dnear u v)) :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hpair_le u v
      _ = (∑ u : Fin n, ∑ v : Fin n, P.real (A u) * P.real (A v)) +
            ∑ u : Fin n, ∑ v : Fin n, P.real (A u ∩ Dnear u v) := by
          simp_rw [Finset.sum_add_distrib]
      _ = (∫ G, highDegCount n r L G ∂P) ^ 2 +
            ∑ u : Fin n, ∑ v : Fin n, P.real (A u ∩ Dnear u v) := by
          rw [hfst, sq, Finset.sum_mul_sum]
  have hnear_int : (∑ u : Fin n, ∑ v : Fin n, P.real (A u ∩ Dnear u v)) =
      ∫ G, (∑ u : Fin n, (A u).indicator (1 : SimpleGraph (Fin n) → ℝ) G *
        ((G.metricBall u (2 * r)).ncard : ℝ)) ∂P := by
    have hinner : ∀ u : Fin n, (∑ v : Fin n, P.real (A u ∩ Dnear u v)) =
        ∫ G, ((A u).indicator (1 : SimpleGraph (Fin n) → ℝ) G *
          ((G.metricBall u (2 * r)).ncard : ℝ)) ∂P := fun u ↦ by
      simp_rw [← integral_indicator_one (s := A u ∩ Dnear u _) (Set.toFinite _).measurableSet]
      rw [← integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
      exact congrArg (fun f ↦ ∫ G, f G ∂P)
        (funext fun G ↦ sum_indicator_near_eq_mul_ncard_metricBall n r L G u)
    simp_rw [hinner]; rw [← integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  let Bad : Set (SimpleGraph (Fin n)) := {G | (1 + η) * μ ≤ (baseMaxDeg G : ℝ)}
  have hpt_bound : ∀ G : SimpleGraph (Fin n),
      (∑ u : Fin n, (A u).indicator (1 : SimpleGraph (Fin n) → ℝ) G *
        ((G.metricBall u (2 * r)).ncard : ℝ)) ≤
      ((M + 1 : ℕ) : ℝ) ^ (2 * r) * highDegCount n r L G +
        (n : ℝ) ^ 2 * Bad.indicator (1 : SimpleGraph (Fin n) → ℝ) G := fun G ↦ by
    by_cases hBad : G ∈ Bad
    · rw [Set.indicator_of_mem hBad, Pi.one_apply, mul_one]
      have hterm_n : ∀ u ∈ (Finset.univ : Finset (Fin n)),
          (A u).indicator (1 : SimpleGraph (Fin n) → ℝ) G *
            ((G.metricBall u (2 * r)).ncard : ℝ) ≤ (n : ℝ) := fun u _ ↦ by
        have hind_le : (A u).indicator (1 : SimpleGraph (Fin n) → ℝ) G ≤ 1 := by
          by_cases hGu : G ∈ A u <;> simp [hGu]
        have hball_le : (G.metricBall u (2 * r)).ncard ≤ n :=
          (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq
            (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin])
        have hball_real : ((G.metricBall u (2 * r)).ncard : ℝ) ≤ (n : ℝ) :=
          by exact_mod_cast hball_le
        exact (mul_le_mul hind_le hball_real (Nat.cast_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hsum_n : (∑ u : Fin n, (A u).indicator (1 : SimpleGraph (Fin n) → ℝ) G *
          ((G.metricBall u (2 * r)).ncard : ℝ)) ≤ (n : ℝ) ^ 2 :=
        (Finset.sum_le_sum hterm_n).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq])
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ (2 * r))
        (highDegCount_nonneg n r L G)]
    · rw [Set.indicator_of_notMem hBad, mul_zero, add_zero]
      have hGM : baseMaxDeg G ≤ M := Nat.le_floor (lt_of_not_ge hBad).le
      have hmax_eq : baseMaxDeg G = G.maxDegree := rfl
      have hdeg_le : ∀ w : Fin n, G.degree w ≤ M :=
        fun w ↦ (G.degree_le_maxDegree w).trans (hmax_eq ▸ hGM)
      have hterm_M : ∀ u ∈ (Finset.univ : Finset (Fin n)),
          (A u).indicator (1 : SimpleGraph (Fin n) → ℝ) G *
            ((G.metricBall u (2 * r)).ncard : ℝ) ≤
          ((M + 1 : ℕ) : ℝ) ^ (2 * r) * (A u).indicator (1 : SimpleGraph (Fin n) → ℝ) G :=
        fun u _ ↦ by
          have hball_M : ((G.metricBall u (2 * r)).ncard : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ (2 * r) := by
            exact_mod_cast G.ncard_metricBall_le hdeg_le u (2 * r)
          have hind_nn : 0 ≤ (A u).indicator (1 : SimpleGraph (Fin n) → ℝ) G :=
            Set.indicator_nonneg (fun _ _ ↦ zero_le_one) G
          exact (mul_le_mul_of_nonneg_left hball_M hind_nn).trans_eq (mul_comm _ _)
      exact (Finset.sum_le_sum hterm_M).trans_eq (by rw [← Finset.mul_sum]; rfl)
  have hint_le : ∫ G, (∑ u : Fin n, (A u).indicator (1 : SimpleGraph (Fin n) → ℝ) G *
        ((G.metricBall u (2 * r)).ncard : ℝ)) ∂P ≤
      ((M + 1 : ℕ) : ℝ) ^ (2 * r) * (∫ G, highDegCount n r L G ∂P) + (n : ℝ) ^ 2 * P.real Bad := by
    refine (integral_mono Integrable.of_finite Integrable.of_finite hpt_bound).trans_eq ?_
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_const_mul, integral_indicator_one (Set.toFinite Bad).measurableSet]
  have hchernoff : P.real Bad ≤ (n : ℝ) * Real.exp (-μ * η ^ 2 / (2 + 2 * η / 3)) := by
    have hraw := @SimpleGraph.binomialRandom_real_maxDegree_ge_le_exp (Fin n) inferInstance
      ⟨⟨0, hn⟩⟩ (fun G ↦ Classical.decRel G.Adj) p η hη
    simpa [P, Bad, μ, baseMaxDeg, Fintype.card_fin] using hraw
  have hbad_term : (n : ℝ) ^ 2 * P.real Bad ≤
      (n : ℝ) ^ 3 * Real.exp (-μ * η ^ 2 / (2 + 2 * η / 3)) :=
    (mul_le_mul_of_nonneg_left hchernoff (sq_nonneg _)).trans_eq (by ring)
  rw [hsq]
  linarith [hsum_split, hnear_int, hint_le, hbad_term]

private lemma iteratedLog_le_of_le {i j : ℕ} (hij : i ≤ j) {x : ℝ}
    (hx : Real.iteratedExp j 0 < x) :
    Real.iteratedLog j x ≤ Real.iteratedLog i x := by
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hxm : Real.iteratedExp m 0 < x := (Real.iteratedExp_lt_iteratedExp_succ m 0).trans hx
    have hpos : 0 < Real.iteratedLog m x := Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hxm
    rw [Real.iteratedLog_succ]
    exact ((Real.log_le_sub_one_of_pos hpos).trans (by linarith)).trans (ih hxm)

private lemma eventually_mul_iteratedLog_two_le_targetDegree {r : ℕ} (hr : 1 ≤ r) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * Real.iteratedLog 2 (n : ℝ) ≤ targetDegree r n := by
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog2 : Tendsto (fun n : ℕ ↦ Real.iteratedLog 2 (n : ℝ)) atTop atTop :=
    (Real.tendsto_iteratedLog_atTop 2).comp hcast
  filter_upwards [hcast.eventually (eventually_ge_atTop (Real.iteratedExp (r + 1) 1)),
    hlog2.eventually (eventually_ge_atTop (max 1 (6 * C)))] with n hn_exp hn_y
  set y := Real.iteratedLog 2 (n : ℝ)
  have hy1 : 1 ≤ y := (le_max_left _ _).trans hn_y
  have hy6C : 6 * C ≤ y := (le_max_right _ _).trans hn_y
  have hy_pos : 0 < y := by linarith
  have h0 : Real.iteratedExp (r + 1) 0 < (n : ℝ) :=
    (Real.iteratedExp_zero_lt_one (r + 1)).trans_le hn_exp
  have hrp1_pos : 0 < Real.iteratedLog (r + 1) (n : ℝ) := Real.iteratedLog_pos le_rfl hn_exp
  have hrp1_le_y : Real.iteratedLog (r + 1) (n : ℝ) ≤ y :=
    iteratedLog_le_of_le (by omega : 2 ≤ r + 1) h0
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    rw [← Real.iteratedLog_one]
    exact Real.iteratedLog_pos (by omega : 1 ≤ r + 1) hn_exp
  have hexp_y : Real.exp y = Real.log (n : ℝ) := by
    dsimp only [y]
    rw [Real.iteratedLog_succ, Real.iteratedLog_one, Real.exp_log hlog_pos]
  have hcubic : y ^ 3 / 6 ≤ Real.log (n : ℝ) := by
    have h := Real.pow_div_factorial_le_exp y hy_pos.le 3
    rw [hexp_y, show (Nat.factorial 3 : ℝ) = 6 by norm_num] at h
    exact h
  rw [targetDegree_def]
  calc
    C * y ≤ (y / 6) * y := by nlinarith
    _ = (y ^ 3 / 6) / y := by field_simp [hy_pos.ne']
    _ ≤ Real.log (n : ℝ) / Real.iteratedLog (r + 1) (n : ℝ) :=
        div_le_div₀ (by positivity) hcubic hrp1_pos hrp1_le_y

/-- **Reusable Paley–Zygmund second-moment engine for `powerMaxDegree`**: if `p_n = c / n`
eventually (`c > 0`, `r ≥ 1`) and the marginal probability that vertex `0` has `r`-power degree
`> L_n` is eventually at least `exp (δ * targetDegree r n) / n` (`δ > 0`), then
`P(L_n < powerMaxDegree G r) → 1` as `n → ∞`. -/
theorem tendsto_binomialRandom_powerMaxDegree_gt_of_marginal_ge
    {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) {r : ℕ} (hr : 1 ≤ r)
    {p : ℕ → unitInterval} (hp : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) = c / (n : ℝ))
    {L : ℕ → ℕ}
    (hmarg : ∀ᶠ n : ℕ in Filter.atTop, ∀ hn : 0 < n,
      Real.exp (δ * targetDegree r n) / (n : ℝ) ≤
        (G(Fin n, p n)).real
          {G : SimpleGraph (Fin n) | L n < ((G.graphPower r).neighborSet ⟨0, hn⟩).ncard}) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | L n < powerMaxDegree G r})
      Filter.atTop (nhds 1) := by
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hcast
  have htd : Tendsto (targetDegree r) atTop atTop := tendsto_targetDegree_atTop hr
  let ε₁ : ℕ → ℝ := fun n ↦ Real.exp (-((δ / 2) * targetDegree r n))
  let ε₂ : ℕ → ℝ := fun n ↦ Real.exp (-((2 * δ) * targetDegree r n))
  have hε₁_zero : Tendsto ε₁ atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (htd.const_mul_atTop (half_pos hδ)))
  have hε₂_zero : Tendsto ε₂ atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (htd.const_mul_atTop (by positivity : 0 < 2 * δ)))
  have hlow_tendsto : Tendsto (fun n : ℕ ↦ 1 / (1 + ε₁ n + ε₂ n)) atTop (nhds 1) := by
    have hden : Tendsto (fun n : ℕ ↦ 1 + ε₁ n + ε₂ n) atTop (nhds (1 + 0 + 0)) :=
      (tendsto_const_nhds.add hε₁_zero).add hε₂_zero
    have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (1 + ε₁ n + ε₂ n)) atTop
        (nhds ((1 : ℝ) / (1 + 0 + 0))) := tendsto_const_nhds.div hden (by norm_num)
    rwa [show ((1 : ℝ) / (1 + 0 + 0)) = 1 by norm_num] at hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hp, hmarg,
    hlog.eventually (eventually_ge_atTop (max 11 (max (c + 1) (3 * c / 5)))),
    eventually_mul_iteratedLog_two_le_targetDegree hr (8 * (r : ℝ) / δ)] with
    n hn2 hp_n hmarg_n hlog_ge hiter_le
  have hn_pos : 0 < n := by omega
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hlog11 : 11 ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hlog_ge
  have hlog_c1 : c + 1 ≤ Real.log (n : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hlog_ge
  have hlog_3c5 : 3 * c / 5 ≤ Real.log (n : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hlog_ge
  let μ : ℝ := ((n - 1 : ℕ) : ℝ) * (p n : ℝ)
  have hnm1_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hμ_ge_half : c / 2 ≤ μ := by
    have hn_real2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hhalf_n : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by linarith
    dsimp only [μ]; rw [hp_n]
    exact (by field_simp : c / 2 = ((n : ℝ) / 2) * (c / (n : ℝ))).trans_le
      (mul_le_mul_of_nonneg_right hhalf_n (by positivity))
  have hμ_pos : 0 < μ := lt_of_lt_of_le (half_pos hc) hμ_ge_half
  have hμ_le_c : μ ≤ c := by
    dsimp only [μ]; rw [hp_n, hnm1_eq]
    exact (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans_eq
      (mul_div_cancel₀ c hn_real_pos.ne')
  let η : ℝ := 10 * Real.log (n : ℝ) / μ
  have hη_ge6 : 6 ≤ η := by
    dsimp only [η]; rw [le_div_iff₀ hμ_pos]
    linarith [mul_le_mul_of_nonneg_left hμ_le_c (by norm_num : (0 : ℝ) ≤ 6)]
  have hη_nn : 0 ≤ η := by linarith
  let M : ℕ := ⌊(1 + η) * μ⌋₊
  have hMp1_le : ((M + 1 : ℕ) : ℝ) ≤ 11 * Real.log (n : ℝ) := by
    have hprod_eq : (1 + η) * μ = μ + 10 * Real.log (n : ℝ) := by
      dsimp only [η]; field_simp [hμ_pos.ne']
    have hfloor_le : (M : ℝ) ≤ μ + 10 * Real.log (n : ℝ) :=
      (Nat.floor_le (by positivity)).trans_eq hprod_eq
    rw [Nat.cast_add, Nat.cast_one]; linarith
  have hchernoff_le_one : (n : ℝ) ^ 3 * Real.exp (-μ * η ^ 2 / (2 + 2 * η / 3)) ≤ 1 := by
    have hden_pos : 0 < 2 + 2 * η / 3 := by linarith
    have hquot_ge : 10 * Real.log (n : ℝ) ≤ μ * η ^ 2 / (2 + 2 * η / 3) := by
      have h1 : μ * η ^ 2 / η ≤ μ * η ^ 2 / (2 + 2 * η / 3) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith)
      have hη_ne : η ≠ 0 := by linarith
      have h2 : μ * η ^ 2 / η = 10 * Real.log (n : ℝ) :=
        (by field_simp [hη_ne] : μ * η ^ 2 / η = μ * η).trans
          (by dsimp only [η]; field_simp [hμ_pos.ne'])
      linarith
    have hexp_arg : -μ * η ^ 2 / (2 + 2 * η / 3) ≤ -((3 : ℕ) * Real.log (n : ℝ)) := by
      rw [show -μ * η ^ 2 / (2 + 2 * η / 3) = -(μ * η ^ 2 / (2 + 2 * η / 3)) by ring]
      push_cast; linarith
    calc
      (n : ℝ) ^ 3 * Real.exp (-μ * η ^ 2 / (2 + 2 * η / 3))
        ≤ (n : ℝ) ^ 3 * Real.exp (-((3 : ℕ) * Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (by positivity)
      _ = (n : ℝ) ^ 3 * ((n : ℝ) ^ 3)⁻¹ := by
          rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_real_pos]
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero 3 hn_real_pos.ne')
  let E1 : ℝ := ∫ G, highDegCount n r (L n) G ∂G(Fin n, p n)
  let E2 : ℝ := ∫ G, (highDegCount n r (L n) G) ^ 2 ∂G(Fin n, p n)
  have hE1_ge : Real.exp (δ * targetDegree r n) ≤ E1 := by
    dsimp only [E1]; rw [integral_highDegCount hn_pos (p n) r (L n)]; dsimp only [highDegEvent]
    have hm := (div_le_iff₀ hn_real_pos).mp (hmarg_n hn_pos)
    linarith [mul_comm ((G(Fin n, p n)).real
      {G : SimpleGraph (Fin n) | L n < ((G.graphPower r).neighborSet ⟨0, hn_pos⟩).ncard}) (n : ℝ)]
  have hE1_pos : 0 < E1 := (Real.exp_pos _).trans_le hE1_ge
  have hball_div_le : ((M + 1 : ℕ) : ℝ) ^ (2 * r) ≤ ε₁ n * E1 := by
    have h11_pos : 0 < 11 * Real.log (n : ℝ) := by linarith
    have hlog_11 : Real.log (11 * Real.log (n : ℝ)) ≤ 2 * Real.iteratedLog 2 (n : ℝ) := by
      have hl := Real.log_le_log h11_pos
        (by nlinarith : 11 * Real.log (n : ℝ) ≤ Real.log (n : ℝ) ^ 2)
      rwa [Real.log_pow, Nat.cast_ofNat, ← Real.iteratedLog_one (n : ℝ),
        ← Real.iteratedLog_succ 1 (n : ℝ)] at hl
    have hexp_bound :
        ((2 * r : ℕ) : ℝ) * Real.log (11 * Real.log (n : ℝ)) ≤ (δ / 2) * targetDegree r n := by
      have hmul1 : ((2 * r : ℕ) : ℝ) * Real.log (11 * Real.log (n : ℝ)) ≤
          4 * (r : ℝ) * Real.iteratedLog 2 (n : ℝ) := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) r]
      have h := mul_le_mul_of_nonneg_left hiter_le (half_pos hδ).le
      have hcoeff : (δ / 2) * (8 * (r : ℝ) / δ * Real.iteratedLog 2 (n : ℝ)) =
          4 * (r : ℝ) * Real.iteratedLog 2 (n : ℝ) := by field_simp [hδ.ne']; ring
      linarith
    calc
      ((M + 1 : ℕ) : ℝ) ^ (2 * r)
        ≤ (11 * Real.log (n : ℝ)) ^ (2 * r) := pow_le_pow_left₀ (Nat.cast_nonneg _) hMp1_le (2 * r)
      _ = Real.exp (((2 * r : ℕ) : ℝ) * Real.log (11 * Real.log (n : ℝ))) := by
          rw [Real.exp_nat_mul, Real.exp_log h11_pos]
      _ ≤ Real.exp ((δ / 2) * targetDegree r n) := Real.exp_le_exp.mpr hexp_bound
      _ = ε₁ n * Real.exp (δ * targetDegree r n) := by
          dsimp only [ε₁]; rw [← Real.exp_add]; congr 1; ring
      _ ≤ ε₁ n * E1 := mul_le_mul_of_nonneg_left hE1_ge (Real.exp_pos _).le
  have hone_le_eps2 : 1 ≤ ε₂ n * E1 ^ 2 := by
    have hsq_ge : Real.exp ((2 * δ) * targetDegree r n) ≤ E1 ^ 2 :=
      (by rw [sq, ← Real.exp_add]; congr 1; ring :
          Real.exp ((2 * δ) * targetDegree r n) = (Real.exp (δ * targetDegree r n)) ^ 2).le.trans
        (pow_le_pow_left₀ (Real.exp_pos _).le hE1_ge 2)
    calc
      (1 : ℝ) = ε₂ n * Real.exp ((2 * δ) * targetDegree r n) := by
        dsimp only [ε₂]; rw [← Real.exp_add]; ring_nf; exact Real.exp_zero.symm
      _ ≤ ε₂ n * E1 ^ 2 := mul_le_mul_of_nonneg_left hsq_ge (Real.exp_pos _).le
  have hE2_le : E2 ≤ E1 ^ 2 * (1 + ε₁ n + ε₂ n) := by
    have hraw := integral_sq_highDegCount_le hn_pos (p n) r (L n) hη_nn
    dsimp only [μ, M] at hraw
    have hmid : ((M + 1 : ℕ) : ℝ) ^ (2 * r) * E1 ≤ ε₁ n * E1 ^ 2 := by
      have := mul_le_mul_of_nonneg_right hball_div_le hE1_pos.le
      linarith [show ε₁ n * E1 * E1 = ε₁ n * E1 ^ 2 by ring]
    change E2 ≤ E1 ^ 2 + ((M + 1 : ℕ) : ℝ) ^ (2 * r) * E1 +
      (n : ℝ) ^ 3 * Real.exp (-μ * η ^ 2 / (2 + 2 * η / 3)) at hraw
    nlinarith [hchernoff_le_one]
  have hE2_pos : 0 < E2 :=
    ProbabilityTheory.integral_sq_pos_of_integral_pos (memLp_highDegCount n r (L n) (p n)) hE1_pos
  have hpz := ProbabilityTheory.paley_zygmund_pos (memLp_highDegCount n r (L n) (p n))
    (Eventually.of_forall (highDegCount_nonneg n r (L n))) hE1_pos
  have hden_pos : 0 < 1 + ε₁ n + ε₂ n := by dsimp only [ε₁, ε₂]; positivity
  have hratio_ge : 1 / (1 + ε₁ n + ε₂ n) ≤ E1 ^ 2 / E2 := by
    rw [div_le_div_iff₀ hden_pos hE2_pos, one_mul]; exact hE2_le
  exact (hratio_ge.trans hpz).trans
    (measureReal_mono (pos_highDegCount_subset n r (L n)) (measure_ne_top _ _))

/-! ### 3. Quantitative relative-error lower bound (`lowerRateConst`) -/

/-- Explicit constant `|log (c / 4)| + 2c + 4r + 4` governing the quantitative `1 / log_{(r+1)} n`
lower-tail relative error for `powerMaxDegree G r` under `p_n = c / n`. -/
noncomputable def lowerRateConst (c : ℝ) (r : ℕ) : ℝ :=
  |Real.log (c / 4)| + 2 * c + 4 * (r : ℝ) + 4

/-- Definitional expansion of `lowerRateConst`. -/
theorem lowerRateConst_def (c : ℝ) (r : ℕ) :
    lowerRateConst c r = |Real.log (c / 4)| + 2 * c + 4 * (r : ℝ) + 4 := by rfl

/-- Strict positivity of `lowerRateConst c r` for every `c ≥ 0` and `r : ℕ`. -/
theorem lowerRateConst_pos {c : ℝ} (hc : 0 ≤ c) (r : ℕ) : 0 < lowerRateConst c r := by
  rw [lowerRateConst_def]
  positivity

private lemma eventually_mul_one_add_log_le_self (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (1 + Real.log (n : ℝ)) ≤ (n : ℝ) := by
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hcast
  filter_upwards [hcast.eventually (eventually_gt_atTop (0 : ℝ)),
    hlog.eventually (eventually_ge_atTop (max 1 (4 * max 0 C + 2)))] with n hn_pos hlog_ge
  set x := Real.log (n : ℝ)
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hlog_ge
  have hxB : 4 * max 0 C + 2 ≤ x := (le_max_right _ _).trans hlog_ge
  have hquad : x ^ 2 / 2 ≤ (n : ℝ) := by
    have h := Real.pow_div_factorial_le_exp x (by linarith) 2
    rw [Real.exp_log hn_pos, show (Nat.factorial 2 : ℝ) = 2 by norm_num] at h
    exact h
  have hC : C ≤ max 0 C := le_max_right 0 C
  have hC0 : 0 ≤ max 0 C := le_max_left 0 C
  calc
    C * (1 + x) ≤ max 0 C * (2 * x) := by nlinarith
    _ ≤ x ^ 2 / 2 := by nlinarith
    _ ≤ (n : ℝ) := hquad

private lemma eventually_witnessProfile_marginal_ge
    {c : ℝ} (hc : 0 < c) {r : ℕ} (hr : 1 ≤ r)
    {p : ℕ → unitInterval} (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = c / (n : ℝ))
    {L : ℕ → ℕ}
    (hd_exp : ∀ᶠ n : ℕ in atTop, Real.iteratedExp r (4 * (r : ℝ)) ≤ ((L n + 1 : ℕ) : ℝ))
    (hd_log : ∀ᶠ n : ℕ in atTop, ((L n + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      let d := L n + 1
      Real.exp ((d : ℝ) * Real.log (c / 4) -
          2 * c * (1 + (d : ℝ) - (witnessProfile r d r : ℝ)) -
          ((d : ℝ) * Real.iteratedLog (r + 1) (n : ℝ) + 4 * (r : ℝ) * (d : ℝ))) ≤
        (G(Fin n, p n)).real
          {G : SimpleGraph (Fin n) | L n < ((G.graphPower r).neighborSet ⟨0, hn⟩).ncard} := by
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hp, hd_exp, hd_log, hcast.eventually (eventually_ge_atTop (2 * c)),
    eventually_mul_one_add_log_le_self (max 2 c)] with n hp_n hd_n hd_le_log hn_2c hlin_log hn
  set d := L n + 1
  let ℓ := witnessProfile r d
  rcases isPosLayerProfile_iff.mp (witnessProfile_isPosLayerProfile hr hd_n) with ⟨hℓ0, hsum, hpos⟩
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp_card : (p n : ℝ) = c / (Fintype.card (Fin n) : ℝ) := by
    simpa [Fintype.card_fin] using hp_n
  have hp_half : (p n : ℝ) ≤ 1 / 2 := by
    rw [hp_n, div_le_div_iff₀ hn_real_pos two_pos]; linarith
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := hd_nn.trans hd_le_log
  have hcard_real : 2 * (1 + (d : ℝ)) ≤ (n : ℝ) :=
    (mul_le_mul (le_max_left 2 c) (by linarith) (by positivity) (by positivity)).trans hlin_log
  have hcard : 2 * (1 + d) ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; exact_mod_cast hcard_real
  have hcd : c * (1 + (d : ℝ)) ≤ (Fintype.card (Fin n) : ℝ) := by
    rw [Fintype.card_fin]
    exact (mul_le_mul (le_max_right 2 c) (by linarith) (by positivity) (by positivity)).trans
      hlin_log
  have hprof_prob := binomialRandom_real_forall_sphereSize_ge_exp (V := Fin n) ⟨0, hn⟩ (p n) hc
    hp_card hp_half hr hℓ0 hsum hpos hcard hcd
  rw [← layerEntropy_def] at hprof_prob
  have hd_gt0 : Real.iteratedExp r 0 < (d : ℝ) :=
    (Real.strictMono_iteratedExp r (by
      have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      positivity : (0 : ℝ) < 4 * (r : ℝ))).trans_le hd_n
  have hent_le : layerEntropy r ℓ ≤
      (d : ℝ) * Real.iteratedLog (r + 1) (n : ℝ) + 4 * (r : ℝ) * (d : ℝ) := by
    have h1 := layerEntropy_witnessProfile_le hr hd_n
    have h2 := mul_le_mul_of_nonneg_left
      (iteratedLog_le_iteratedLog_succ_of_le_log r hd_gt0 hd_le_log) hd_nn
    linarith
  have hsub : {G : SimpleGraph (Fin n) | ∀ t ∈ Finset.Icc 1 r, sphereSize G ⟨0, hn⟩ t = ℓ t} ⊆
      {G : SimpleGraph (Fin n) | L n < ((G.graphPower r).neighborSet ⟨0, hn⟩).ncard} := by
    intro G hG
    rw [Set.mem_ofPred_eq, ncard_neighborSet_graphPower_eq_sum_sphereSize,
      Finset.sum_congr rfl hG, hsum]
    omega
  exact (Real.exp_le_exp.mpr (by linarith)).trans
    (hprof_prob.trans (measureReal_mono hsub (measure_ne_top _ _)))

/-- **Quantitative asymptotic lower bound on `powerMaxDegree G r`**: for any `c > 0`, `r ≥ 2`, and
schedule `p_n` eventually equal to `c / n`, with probability tending to `1` as `n → ∞`,
`targetDegree r n * (1 - lowerRateConst c r / log_{(r+1)} n) < powerMaxDegree G r`. -/
theorem tendsto_binomialRandom_powerMaxDegree_gt_quantitative
    {c : ℝ} (hc : 0 < c) {r : ℕ} (hr : 2 ≤ r) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) = c / (n : ℝ)) :
    Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        targetDegree r n *
          (1 - lowerRateConst c r / Real.iteratedLog (r + 1) (n : ℝ)) <
          (powerMaxDegree G r : ℝ)})
      Filter.atTop (nhds 1) := by
  have hr1 : 1 ≤ r := by omega
  let K : ℝ := lowerRateConst c r
  have hK_pos : 0 < K := lowerRateConst_pos hc.le r
  let f : ℕ → ℝ := fun n ↦ targetDegree r n * (1 - K / Real.iteratedLog (r + 1) (n : ℝ))
  let L : ℕ → ℕ := fun n ↦ ⌊f n⌋₊
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hcast
  have hrp1 : Tendsto (fun n : ℕ ↦ Real.iteratedLog (r + 1) (n : ℝ)) atTop atTop :=
    (Real.tendsto_iteratedLog_atTop (r + 1)).comp hcast
  have htd : Tendsto (targetDegree r) atTop atTop := tendsto_targetDegree_atTop hr1
  have hf_bounds : ∀ᶠ n : ℕ in atTop,
      0 < targetDegree r n ∧ targetDegree r n / 2 ≤ f n ∧ f n ≤ targetDegree r n := by
    filter_upwards [hcast.eventually (eventually_ge_atTop (Real.iteratedExp (r + 1) 1)),
      hrp1.eventually (eventually_ge_atTop (2 * K))] with n hn_exp h2K
    have htd_pos : 0 < targetDegree r n := targetDegree_pos hn_exp
    have hrp1_pos : 0 < Real.iteratedLog (r + 1) (n : ℝ) := by linarith
    have hrat_le : K / Real.iteratedLog (r + 1) (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hrp1_pos two_pos]; linarith
    have hrat_nn : 0 ≤ K / Real.iteratedLog (r + 1) (n : ℝ) := by positivity
    refine ⟨htd_pos, ?_, ?_⟩ <;> · dsimp only [f]; nlinarith
  have hev_eq : (fun n : ℕ ↦
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | L n < powerMaxDegree G r}) =ᶠ[atTop]
      fun n : ℕ ↦
        (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | f n < (powerMaxDegree G r : ℝ)} := by
    filter_upwards [hf_bounds] with n ⟨htd_pos, hf_lo, _⟩
    have hf_nn : 0 ≤ f n := by linarith
    congr 1; ext G; simp only [Set.mem_ofPred_eq, L, Nat.floor_lt hf_nn]
  refine (tendsto_congr' hev_eq).mp ?_
  have hd_exp : ∀ᶠ n : ℕ in atTop, Real.iteratedExp r (4 * (r : ℝ)) ≤ ((L n + 1 : ℕ) : ℝ) := by
    filter_upwards [hf_bounds,
      htd.eventually (eventually_ge_atTop (2 * Real.iteratedExp r (4 * (r : ℝ))))] with
      n ⟨_, hf_lo, _⟩ htd_ge
    linarith [show f n < ((L n + 1 : ℕ) : ℝ) by
      rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one (f n)]
  have hd_log : ∀ᶠ n : ℕ in atTop, ((L n + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
    filter_upwards [hf_bounds, hrp1.eventually (eventually_ge_atTop (2 : ℝ)),
      hlog.eventually (eventually_ge_atTop (2 : ℝ))] with n ⟨htd_pos, hf_lo, hf_hi⟩ hrp1_2 hlog2
    have hL_le : (L n : ℝ) ≤ targetDegree r n := (Nat.floor_le (by linarith)).trans hf_hi
    have htd_half_log : targetDegree r n ≤ Real.log (n : ℝ) / 2 := by
      rw [targetDegree_def, div_le_div_iff₀ (by linarith : 0 < Real.iteratedLog (r + 1) (n : ℝ))
        two_pos]; nlinarith
    rw [Nat.cast_add, Nat.cast_one]; linarith
  refine tendsto_binomialRandom_powerMaxDegree_gt_of_marginal_ge hc zero_lt_one hr1 hp ?_
  filter_upwards [eventually_witnessProfile_marginal_ge hc hr1 hp hd_exp hd_log, hd_exp, hf_bounds,
    hcast.eventually (eventually_ge_atTop (Real.iteratedExp (r + 1) 1)),
    hrp1.eventually (eventually_ge_atTop (4 : ℝ)),
    eventually_mul_iteratedLog_two_le_targetDegree hr1 1,
    htd.eventually (eventually_ge_atTop (max 1 ((K - 4) / 2)))] with
    n hwm hd_n ⟨htd_pos, hf_lo, _⟩ hn_exp hrp1_4 hiter2_le htd_K hn
  set d := L n + 1; set Λ := Real.iteratedLog (r + 1) (n : ℝ)
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hΛ_pos : 0 < Λ := by linarith
  rcases isPosLayerProfile_iff.mp (witnessProfile_isPosLayerProfile hr1 hd_n) with ⟨_, _, hpos_each⟩
  have h1_le_last : (1 : ℝ) ≤ (witnessProfile r d r : ℝ) := by
    exact_mod_cast hpos_each r (Finset.mem_Icc.mpr ⟨hr1, le_rfl⟩)
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hlog_c4 : -(d : ℝ) * |Real.log (c / 4)| ≤ (d : ℝ) * Real.log (c / 4) := by
    nlinarith [neg_abs_le (Real.log (c / 4))]
  have h2c_term : -2 * c * (d : ℝ) ≤ -2 * c * (1 + (d : ℝ) - (witnessProfile r d r : ℝ)) := by
    nlinarith
  have hK4_eq : K - 4 = |Real.log (c / 4)| + 2 * c + 4 * (r : ℝ) := by
    dsimp only [K]; rw [lowerRateConst_def]; ring
  have hK4_nn : 0 ≤ K - 4 := by rw [hK4_eq]; positivity
  have hΛ_le_td : Λ ≤ targetDegree r n :=
    (iteratedLog_le_of_le (by omega : 2 ≤ r + 1)
      ((Real.iteratedExp_zero_lt_one (r + 1)).trans_le hn_exp)).trans (by simpa using hiter2_le)
  have hK4_le_2td : K - 4 ≤ 2 * targetDegree r n := by linarith [(le_max_right _ _).trans htd_K]
  have hd_le_fp1 : (d : ℝ) ≤ f n + 1 := by
    rw [Nat.cast_add, Nat.cast_one]; linarith [Nat.floor_le (by linarith : 0 ≤ f n)]
  have hf_prod_le : f n * (Λ + (K - 4)) ≤ Real.log (n : ℝ) - 4 * targetDegree r n := by
    have hfac : (1 - K / Λ) * (Λ + (K - 4)) ≤ Λ - 4 := by
      have hid : (1 - K / Λ) * (Λ + (K - 4)) = Λ - 4 - K * (K - 4) / Λ := by
        field_simp [hΛ_pos.ne']; ring
      linarith [show 0 ≤ K * (K - 4) / Λ by positivity]
    have htd_Λ : targetDegree r n * Λ = Real.log (n : ℝ) := by
      dsimp only [Λ]; rw [targetDegree_def]; exact div_mul_cancel₀ _ hΛ_pos.ne'
    calc
      f n * (Λ + (K - 4)) = targetDegree r n * ((1 - K / Λ) * (Λ + (K - 4))) := by
        dsimp only [f]; ring
      _ ≤ targetDegree r n * (Λ - 4) := mul_le_mul_of_nonneg_left hfac htd_pos.le
      _ = Real.log (n : ℝ) - 4 * targetDegree r n := by linear_combination htd_Λ
  have hd_prod_le : (d : ℝ) * (Λ + (K - 4)) ≤ Real.log (n : ℝ) - targetDegree r n :=
    (mul_le_mul_of_nonneg_right hd_le_fp1 (by linarith)).trans (by linarith)
  have hexp_ge : targetDegree r n - Real.log (n : ℝ) ≤
      (d : ℝ) * Real.log (c / 4) - 2 * c * (1 + (d : ℝ) - (witnessProfile r d r : ℝ)) -
        ((d : ℝ) * Λ + 4 * (r : ℝ) * (d : ℝ)) := by
    have hK_expand : (d : ℝ) * (Λ + (K - 4)) = (d : ℝ) * |Real.log (c / 4)| + 2 * c * (d : ℝ) +
        (d : ℝ) * Λ + 4 * (r : ℝ) * (d : ℝ) := by rw [hK4_eq]; ring
    linarith
  have hdiv_eq : Real.exp (1 * targetDegree r n) / (n : ℝ) =
      Real.exp (targetDegree r n - Real.log (n : ℝ)) := by
    rw [one_mul, Real.exp_sub, Real.exp_log hn_real_pos]
  exact hdiv_eq ▸ (Real.exp_le_exp.mpr hexp_ge).trans (hwm hn)

/-- Specialization of `tendsto_binomialRandom_powerMaxDegree_gt_quantitative` to the canonical
sparse probability schedule `sparseProb c hc.le`. -/
theorem tendsto_sparseRandom_powerMaxDegree_gt_quantitative
    {c : ℝ} (hc : 0 < c) {r : ℕ} (hr : 2 ≤ r) :
    Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, sparseProb c hc.le n)).real {G : SimpleGraph (Fin n) |
        targetDegree r n *
          (1 - lowerRateConst c r / Real.iteratedLog (r + 1) (n : ℝ)) <
          (powerMaxDegree G r : ℝ)})
      Filter.atTop (nhds 1) :=
  tendsto_binomialRandom_powerMaxDegree_gt_quantitative hc hr (eventually_coe_sparseProb hc.le)

/-! ### 4. Fixed-`ε` asymptotic lower bound -/

/-- **Fixed-`ε` asymptotic lower bound on `powerMaxDegree G r`**: for every `c > 0`, `r ≥ 2`,
`ε > 0`, and schedule `p_n` eventually equal to `c / n`,
`P((1 - ε) * targetDegree r n ≤ powerMaxDegree G r) → 1` as `n → ∞`. -/
theorem tendsto_binomialRandom_powerMaxDegree_ge
    {c : ℝ} (hc : 0 < c) {r : ℕ} (hr : 2 ≤ r) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) = c / (n : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        (1 - ε) * targetDegree r n ≤ (powerMaxDegree G r : ℝ)})
      Filter.atTop (nhds 1) := by
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hrp1 : Tendsto (fun n : ℕ ↦ Real.iteratedLog (r + 1) (n : ℝ)) atTop atTop :=
    (Real.tendsto_iteratedLog_atTop (r + 1)).comp hcast
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_binomialRandom_powerMaxDegree_gt_quantitative hc hr hp) tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [hcast.eventually (eventually_ge_atTop (Real.iteratedExp (r + 1) 1)),
    hrp1.eventually (eventually_ge_atTop (lowerRateConst c r / ε))] with n hn_exp hΛ_ge
  refine measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _)
  have htd_pos : 0 < targetDegree r n := targetDegree_pos hn_exp
  have hΛ_pos : 0 < Real.iteratedLog (r + 1) (n : ℝ) := Real.iteratedLog_pos le_rfl hn_exp
  have hdiv_le : lowerRateConst c r / Real.iteratedLog (r + 1) (n : ℝ) ≤ ε :=
    (div_le_iff₀ hΛ_pos).mpr (((div_le_iff₀ hε).mp hΛ_ge).trans_eq (mul_comm _ _))
  have hmul : (1 - ε) * targetDegree r n ≤
      targetDegree r n * (1 - lowerRateConst c r / Real.iteratedLog (r + 1) (n : ℝ)) := by
    nlinarith [show 1 - ε ≤ 1 - lowerRateConst c r / Real.iteratedLog (r + 1) (n : ℝ) by linarith]
  exact hmul.trans hG.le

/-- Specialization of `tendsto_binomialRandom_powerMaxDegree_ge` to `sparseProb c hc.le`. -/
theorem tendsto_sparseRandom_powerMaxDegree_ge
    {c : ℝ} (hc : 0 < c) {r : ℕ} (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, sparseProb c hc.le n)).real {G : SimpleGraph (Fin n) |
        (1 - ε) * targetDegree r n ≤ (powerMaxDegree G r : ℝ)})
      Filter.atTop (nhds 1) :=
  tendsto_binomialRandom_powerMaxDegree_ge hc hr (eventually_coe_sparseProb hc.le) hε

/-! ### 5. Standing-assumption counterexample to unscaled `1 / log_{(r+1)} n` upper bound -/

/-- For every `r ≥ 2`, at `c = 4 * exp (4r + 4) > 0`, `powerMaxDegree G r` strictly exceeds the
unscaled upper-perturbation threshold `targetDegree r n * (1 + 1 / log_{(r+1)} n)` with probability
tending to `1` as `n → ∞`. -/
theorem tendsto_sparseRandom_powerMaxDegree_gt_unscaled_add_one
    {r : ℕ} (hr : 2 ≤ r) :
    Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, sparseProb (4 * Real.exp (4 * (r : ℝ) + 4)) (by positivity) n)).real
        {G : SimpleGraph (Fin n) |
          targetDegree r n * (1 + 1 / Real.iteratedLog (r + 1) (n : ℝ)) <
            (powerMaxDegree G r : ℝ)})
      Filter.atTop (nhds 1) := by
  have hr1 : 1 ≤ r := by omega
  let c : ℝ := 4 * Real.exp (4 * (r : ℝ) + 4)
  have hc : 0 < c := by positivity
  let p : ℕ → unitInterval := sparseProb c (by positivity)
  have hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = c / (n : ℝ) := eventually_coe_sparseProb (by positivity)
  let g : ℕ → ℝ := fun n ↦ targetDegree r n * (1 + 1 / Real.iteratedLog (r + 1) (n : ℝ))
  let L : ℕ → ℕ := fun n ↦ ⌊g n⌋₊
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hcast
  have hrp1 : Tendsto (fun n : ℕ ↦ Real.iteratedLog (r + 1) (n : ℝ)) atTop atTop :=
    (Real.tendsto_iteratedLog_atTop (r + 1)).comp hcast
  have htd : Tendsto (targetDegree r) atTop atTop := tendsto_targetDegree_atTop hr1
  have hg_bounds : ∀ᶠ n : ℕ in atTop,
      0 < targetDegree r n ∧ targetDegree r n ≤ g n ∧ g n ≤ Real.log (n : ℝ) / 2 := by
    filter_upwards [hcast.eventually (eventually_ge_atTop (Real.iteratedExp (r + 1) 1)),
      hrp1.eventually (eventually_ge_atTop (4 : ℝ))] with n hn_exp hrp1_4
    have htd_pos : 0 < targetDegree r n := targetDegree_pos hn_exp
    have hΛ_pos : 0 < Real.iteratedLog (r + 1) (n : ℝ) := by linarith
    have h1_div_nn : 0 ≤ 1 / Real.iteratedLog (r + 1) (n : ℝ) := by positivity
    have h1_div_le : 1 / Real.iteratedLog (r + 1) (n : ℝ) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) hrp1_4
    have hlog_pos : 0 < Real.log (n : ℝ) := by
      rw [← Real.iteratedLog_one]; exact Real.iteratedLog_pos (by omega : 1 ≤ r + 1) hn_exp
    have htd_le_q : targetDegree r n ≤ Real.log (n : ℝ) / 4 := by
      rw [targetDegree_def, div_le_div_iff₀ hΛ_pos (by norm_num)]; nlinarith
    refine ⟨htd_pos, ?_, ?_⟩ <;> · dsimp only [g]; nlinarith
  have hev_eq : (fun n : ℕ ↦
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | L n < powerMaxDegree G r}) =ᶠ[atTop]
      fun n : ℕ ↦
        (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | g n < (powerMaxDegree G r : ℝ)} := by
    filter_upwards [hg_bounds] with n ⟨htd_pos, hg_lo, _⟩
    have hg_nn : 0 ≤ g n := by linarith
    congr 1; ext G; simp only [Set.mem_ofPred_eq, L, Nat.floor_lt hg_nn]
  refine (tendsto_congr' hev_eq).mp ?_
  have hd_tendsto : Tendsto (fun n : ℕ ↦ ((L n + 1 : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ htd
    filter_upwards [hg_bounds] with n ⟨_, hg_lo, _⟩
    linarith [show g n < ((L n + 1 : ℕ) : ℝ) by
      rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one (g n)]
  have hd_exp : ∀ᶠ n : ℕ in atTop, Real.iteratedExp r (4 * (r : ℝ)) ≤ ((L n + 1 : ℕ) : ℝ) :=
    hd_tendsto.eventually (eventually_ge_atTop _)
  have hd_log : ∀ᶠ n : ℕ in atTop, ((L n + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
    filter_upwards [hg_bounds, hlog.eventually (eventually_ge_atTop (2 : ℝ))] with
      n ⟨htd_pos, hg_lo, hg_hi⟩ hlog2
    have hL_le : (L n : ℝ) ≤ Real.log (n : ℝ) / 2 := (Nat.floor_le (by linarith)).trans hg_hi
    rw [Nat.cast_add, Nat.cast_one]; linarith
  have hrm1_tendsto : Tendsto (fun n : ℕ ↦ Real.iteratedLog (r - 1) ((L n + 1 : ℕ) : ℝ))
      atTop atTop := (Real.tendsto_iteratedLog_atTop (r - 1)).comp hd_tendsto
  refine tendsto_binomialRandom_powerMaxDegree_gt_of_marginal_ge hc zero_lt_one hr1 hp ?_
  filter_upwards [eventually_witnessProfile_marginal_ge hc hr1 hp hd_exp hd_log, hd_exp, hg_bounds,
    hcast.eventually (eventually_ge_atTop (Real.iteratedExp (r + 1) 1)),
    hd_tendsto.eventually (eventually_ge_atTop (4 * c)),
    hrm1_tendsto.eventually (eventually_ge_atTop (8 * c * (r : ℝ))),
    eventually_mul_iteratedLog_two_le_targetDegree hr1 2] with
    n hwm hd_n ⟨htd_pos, hg_lo, _⟩ hn_exp hd_4c hrm1_ge hiter2_le hn
  set d := L n + 1; set Λ := Real.iteratedLog (r + 1) (n : ℝ)
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_c4 : Real.log (c / 4) = 4 * (r : ℝ) + 4 := by
    dsimp only [c]; rw [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0), Real.log_exp]
  rcases isPosLayerProfile_iff.mp (witnessProfile_isPosLayerProfile hr1 hd_n) with ⟨_, hsum_prof, _⟩
  have hlast_le_d : witnessProfile r d r ≤ d := by
    conv_rhs => rw [← hsum_prof]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hr1, le_rfl⟩)
  have hsub_cast : (d : ℝ) - (witnessProfile r d r : ℝ) = ((d - witnessProfile r d r : ℕ) : ℝ) :=
    (Nat.cast_sub hlast_le_d).symm
  have hinit_le := witnessProfile_sum_init_le hr hd_n
  have hrm1_pos : 0 < Real.iteratedLog (r - 1) (d : ℝ) := by
    have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    linarith [show 0 < 8 * c * (r : ℝ) by positivity]
  have h2c_init : 2 * c * ((d : ℝ) - (witnessProfile r d r : ℝ)) ≤ (d : ℝ) / 2 := by
    rw [hsub_cast]
    calc
      2 * c * ((d - witnessProfile r d r : ℕ) : ℝ)
        ≤ 2 * c * (2 * (r : ℝ) * (d : ℝ) / Real.iteratedLog (r - 1) (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hinit_le (by positivity)
      _ = (4 * c * (r : ℝ) / Real.iteratedLog (r - 1) (d : ℝ)) * (d : ℝ) := by ring
      _ ≤ (1 / 2) * (d : ℝ) := mul_le_mul_of_nonneg_right
          (by rw [div_le_div_iff₀ hrm1_pos two_pos]; linarith) (Nat.cast_nonneg d)
      _ = (d : ℝ) / 2 := by ring
  have h2c_full : 2 * c * (1 + (d : ℝ) - (witnessProfile r d r : ℝ)) ≤ (d : ℝ) := by linarith
  have hΛ_pos : 0 < Λ := Real.iteratedLog_pos le_rfl hn_exp
  have hΛ_le_half_td : Λ ≤ (1 / 2) * targetDegree r n := by
    have hΛ_y := iteratedLog_le_of_le (by omega : 2 ≤ r + 1)
      ((Real.iteratedExp_zero_lt_one (r + 1)).trans_le hn_exp)
    linarith
  have hd_le_gp1 : (d : ℝ) ≤ g n + 1 := by
    rw [Nat.cast_add, Nat.cast_one]; linarith [Nat.floor_le (by linarith : 0 ≤ g n)]
  have hg_mul_Λ : g n * Λ = Real.log (n : ℝ) + targetDegree r n := by
    have htd_Λ : targetDegree r n * Λ = Real.log (n : ℝ) := by
      dsimp only [Λ]; rw [targetDegree_def]; exact div_mul_cancel₀ _ hΛ_pos.ne'
    calc
      g n * Λ = targetDegree r n * Λ + targetDegree r n * (Λ / Λ) := by dsimp only [g]; ring
      _ = Real.log (n : ℝ) + targetDegree r n := by rw [htd_Λ, div_self hΛ_pos.ne', mul_one]
  have hdΛ_le : (d : ℝ) * Λ ≤ Real.log (n : ℝ) + (3 / 2) * targetDegree r n :=
    (mul_le_mul_of_nonneg_right hd_le_gp1 hΛ_pos.le).trans (by linarith)
  have htd_le_d : targetDegree r n ≤ (d : ℝ) := by
    linarith [show g n < (d : ℝ) by
      dsimp only [d]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one (g n)]
  have hexp_ge : targetDegree r n - Real.log (n : ℝ) ≤
      (d : ℝ) * Real.log (c / 4) - 2 * c * (1 + (d : ℝ) - (witnessProfile r d r : ℝ)) -
        ((d : ℝ) * Λ + 4 * (r : ℝ) * (d : ℝ)) := by rw [hlog_c4]; nlinarith
  have hdiv_eq : Real.exp (1 * targetDegree r n) / (n : ℝ) =
      Real.exp (targetDegree r n - Real.log (n : ℝ)) := by
    rw [one_mul, Real.exp_sub, Real.exp_log hn_real_pos]
  exact hdiv_eq ▸ (Real.exp_le_exp.mpr hexp_ge).trans (hwm hn)

/-- **Standing-assumption counterexample to an unscaled `1 / log_{(r+1)} n` upper bound**: for every
`r ≥ 2`, at `c = 4 * exp (4r + 4) > 0`, the probability under `G(Fin n, sparseProb c _ n)` that
`powerMaxDegree G r ≤ targetDegree r n * (1 + 1 / log_{(r+1)} n)` tends to `0` as `n → ∞`. -/
theorem tendsto_sparseRandom_powerMaxDegree_le_unscaled_add_zero
    {r : ℕ} (hr : 2 ≤ r) :
    Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, sparseProb (4 * Real.exp (4 * (r : ℝ) + 4)) (by positivity) n)).real
        {G : SimpleGraph (Fin n) |
          (powerMaxDegree G r : ℝ) ≤
            targetDegree r n * (1 + 1 / Real.iteratedLog (r + 1) (n : ℝ))})
      Filter.atTop (nhds 0) := by
  let p : ℕ → unitInterval := sparseProb (4 * Real.exp (4 * (r : ℝ) + 4)) (by positivity)
  let S (n : ℕ) : Set (SimpleGraph (Fin n)) :=
    {G : SimpleGraph (Fin n) |
      targetDegree r n * (1 + 1 / Real.iteratedLog (r + 1) (n : ℝ)) < (powerMaxDegree G r : ℝ)}
  have heq : (fun n : ℕ ↦ (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
      (powerMaxDegree G r : ℝ) ≤ targetDegree r n * (1 + 1 / Real.iteratedLog (r + 1) (n : ℝ))}) =
      fun n : ℕ ↦ 1 - (G(Fin n, p n)).real (S n) := funext fun n ↦ by
    have hcpl : {G : SimpleGraph (Fin n) | (powerMaxDegree G r : ℝ) ≤
        targetDegree r n * (1 + 1 / Real.iteratedLog (r + 1) (n : ℝ))} = (S n)ᶜ := by
      ext G; simp [S]
    rw [hcpl, probReal_compl_eq_one_sub (Set.toFinite (S n)).measurableSet]
  rw [heq]
  exact (sub_self (1 : ℝ)) ▸
    tendsto_const_nhds.sub (tendsto_sparseRandom_powerMaxDegree_gt_unscaled_add_one hr)

end Papers.arxiv_2404_06410
