module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lenka Kopfová, Josef Tkadlec, "Colonization
   times in Moran process on graphs", arXiv:2410.09476 (v1), https://arxiv.org/abs/2410.09476.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2410_09476.SpecificGraphs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Section 5: Isomorphism Invariance, Star Graphs, and Double Star Graphs

Formalizes isomorphism invariance of continuous colonization times together with the star-graph
and double-star-graph theorems from Section 5 (*Specific graphs*) of Lenka Kopfová and Josef
Tkadlec, *"Colonization times in Moran process on graphs"* (`arXiv:2410.09476v1`).

## Main declarations

* `Papers.arxiv_2410_09476.colonizationTimeFrom_map_iso`, `colonizationTime_map_iso`,
  `maxColonizationTime_iso`, `colonizationTime_simpleGraph_iso`,
  `maxColonizationTime_simpleGraph_iso`: invariance of starting states, expansion/gain
  probabilities, and colonization times under `Digraph.Iso` and `SimpleGraph.Iso`.
* `Papers.arxiv_2410_09476.colonizationTime_starGraph`, `maxColonizationTime_starGraph`,
  `isTheta_colonizationTime_starGraph`, `isTheta_maxColonizationTime_starGraph`: exact formula
  `T(S_n, v) = T(S_n) = n(n - 1) H_{n - 1}` and `Θ(n^2 log n)` asymptotic on
  `SimpleGraph.starGraph r`.
* `Papers.arxiv_2410_09476.doubleStarGraph`, `doubleStarGraphIso`: double star graph `D_{2k+2}`
  on `Fin (2 * k + 2)` and its explicit graph isomorphism to canonical
  `SimpleGraph.doubleStar k k`.
* `Papers.arxiv_2410_09476.colonizationTime_doubleStarGraph_ge`,
  `colonizationTime_doubleStarGraph_le`, `isTheta_colonizationTime_doubleStarGraph`,
  `isTheta_maxColonizationTime_doubleStarGraph`, and canonical `SimpleGraph.doubleStar`
  analogues `colonizationTime_doubleStar_ge`, `colonizationTime_doubleStar_le`,
  `isTheta_colonizationTime_doubleStar`, `isTheta_maxColonizationTime_doubleStar`:
  two-sided bounds and `Θ(n^2 log n)` asymptotics.

## Source correspondence

* Star and double star definitions — `arxiv.tex`, lines 924–936.
* Star graph `\label{thm:star}` — `arxiv.tex`, lines 980–995.
* Double star graph `\label{thm:doublestar}` — `arxiv.tex`, lines 999–1032.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_09476

open Asymptotics Filter SimpleGraph

section IsoInvariance

private lemma reflTransGen_map_iso_iff {V W : Type*} {D₁ : Digraph V} {D₂ : Digraph W}
    (e : D₁.Iso D₂) {u v : V} :
    Relation.ReflTransGen D₂.Adj (e u) (e v) ↔ Relation.ReflTransGen D₁.Adj u v := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : ∀ w, Relation.ReflTransGen D₂.Adj (e u) w →
        Relation.ReflTransGen D₁.Adj u (e.symm w) := by
      intro w hw
      induction hw with
      | refl => simp [Relation.ReflTransGen.refl]
      | tail _ hbc ih => exact ih.tail (e.map_rel_iff.mp (by simpa using hbc))
    simpa using h' (e v) h
  · induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail (e.map_rel_iff.mpr hbc)

/-- A digraph isomorphism preserves starting mutant configurations. -/
theorem isStartingState_map_iso_iff {V W : Type*} {D₁ : Digraph V} {D₂ : Digraph W}
    (e : D₁.Iso D₂) (M : Set V) :
    IsStartingState D₂ (e '' M) ↔ IsStartingState D₁ M := by
  simp only [isStartingState_iff]
  refine ⟨fun h u hu ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain ⟨v', hv', hvu⟩ := h (e u) (by rwa [e.injective.mem_set_image])
    obtain ⟨v, hv, rfl⟩ := hv'
    exact ⟨v, hv, (reflTransGen_map_iso_iff e).mp hvu⟩
  · obtain ⟨u, rfl⟩ := e.surjective w
    obtain ⟨v, hv, hvu⟩ := h u (fun hu ↦ hw (Set.mem_image_of_mem e hu))
    exact ⟨e v, Set.mem_image_of_mem e hv, (reflTransGen_map_iso_iff e).mpr hvu⟩

/-- A digraph isomorphism preserves incoming mutant weights. -/
theorem inMutantWeight_map_iso {V W : Type*} [Fintype V] [Fintype W]
    {D₁ : Digraph V} {D₂ : Digraph W} (e : D₁.Iso D₂) (M : Set V) (w : V) :
    inMutantWeight D₂ (e '' M) (e w) = inMutantWeight D₁ M w := by
  classical
  rw [inMutantWeight_def, inMutantWeight_def, ← e.toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : u ∈ M <;> by_cases hadj : D₁.Adj u w <;>
    simp [hu, hadj, e.map_rel_iff, e.outDegree_eq]

/-- A digraph isomorphism preserves one-step continuous expansion probabilities. -/
theorem continuousExpandProb_map_iso {V W : Type*} [Fintype V] [Fintype W]
    {D₁ : Digraph V} {D₂ : Digraph W} (e : D₁.Iso D₂) (M : Set V) (w : V) :
    continuousExpandProb D₂ (e '' M) (e w) = continuousExpandProb D₁ M w := by
  have hcard : Fintype.card W = Fintype.card V := (Fintype.card_congr e.toEquiv).symm
  by_cases hw : w ∈ M
  · rw [continuousExpandProb_of_mem hw, continuousExpandProb_of_mem (Set.mem_image_of_mem e hw)]
  · have hew : e w ∉ e '' M := by rwa [e.injective.mem_set_image]
    rw [continuousExpandProb_of_notMem hw, continuousExpandProb_of_notMem hew,
      hcard, inMutantWeight_map_iso]

/-- A digraph isomorphism preserves stage gain probabilities under the continuous process. -/
theorem continuousGainProb_map_iso {V W : Type*} [Fintype V] [Fintype W]
    {D₁ : Digraph V} {D₂ : Digraph W} (e : D₁.Iso D₂) (M : Set V) :
    continuousGainProb D₂ (e '' M) = continuousGainProb D₁ M := by
  rw [continuousGainProb_def, continuousGainProb_def, ← e.toEquiv.sum_comp]
  exact Finset.sum_congr rfl fun w _ ↦ continuousExpandProb_map_iso e M w

/-- Expected continuous colonization time from `M` is invariant under digraph isomorphisms. -/
theorem colonizationTimeFrom_map_iso {V W : Type*} [Fintype V] [Fintype W]
    {D₁ : Digraph V} {D₂ : Digraph W} (e : D₁.Iso D₂) (M : Set V) :
    colonizationTimeFrom D₂ (e '' M) = colonizationTimeFrom D₁ M := by
  classical
  by_cases hM : IsStartingState D₁ M
  · have hM₂ : IsStartingState D₂ (e '' M) := (isStartingState_map_iso_iff e M).mpr hM
    let Φ : Set W → ℝ := fun Y ↦ colonizationTimeFrom D₁ (e.symm '' Y)
    have hinv_img : ∀ Y : Set W, e '' (e.symm '' Y) = Y := fun Y ↦ by
      ext y; constructor
      · rintro ⟨x, ⟨y', hy', rfl⟩, rfl⟩; simpa using hy'
      · intro hy; exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
    have himg_inv : ∀ X : Set V, e.symm '' (e '' X) = X := fun X ↦ by
      ext x; simp
    have he_univ : e '' (Set.univ : Set V) = Set.univ :=
      Set.image_univ.trans (Set.range_eq_univ.mpr e.surjective)
    have hes_univ : e.symm '' (Set.univ : Set W) = Set.univ :=
      Set.image_univ.trans (Set.range_eq_univ.mpr e.symm.surjective)
    rw [colonizationTimeFrom_eq_hittingTimeFrom]
    refine (hittingTimeFrom_eq_of_step (D := D₂) (B := {Set.univ}) (I := Set.univ)
      (M₀ := e '' M) (Φ := Φ) rfl hM₂ trivial (fun _ _ _ _ _ _ _ ↦ trivial)
      (fun Y _ _ hYB ↦ by rw [Set.mem_singleton_iff.mp hYB]; simp [Φ, hes_univ])
      (fun Y _ hsub hYB ↦ by
        let X : Set V := e.symm '' Y
        have hYX : Y = e '' X := (hinv_img Y).symm
        have hMX : M ⊆ X := fun x hx ↦
          ⟨e x, hsub (Set.mem_image_of_mem e hx), e.symm_apply_apply x⟩
        have hX : IsStartingState D₁ X := hM.mono hMX
        have hX_ne : X ≠ Set.univ := fun hXu ↦ by
          apply Set.mem_singleton_iff.not.mp hYB
          rw [hYX, hXu, he_univ]
        have hjump := hittingTimeFrom_jump_eq (D := D₁) (B := {Set.univ}) rfl hX
          (Set.mem_singleton_iff.not.mpr hX_ne)
        simp_rw [← colonizationTimeFrom_eq_hittingTimeFrom] at hjump
        have hsum : ∑ w' : W, continuousExpandProb D₂ Y w' * Φ (insert w' Y) =
            ∑ w : V, continuousExpandProb D₁ X w * colonizationTimeFrom D₁ (insert w X) := by
          rw [← e.toEquiv.sum_comp]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          have hins : e.symm '' insert (e w) Y = insert w X := by
            rw [Set.image_insert_eq, e.symm_apply_apply]
          have hprob := continuousExpandProb_map_iso e X w
          change continuousExpandProb D₂ Y (e w) * Φ (insert (e w) Y) = _
          rw [hYX, hprob]
          simp [Φ, ← hYX, hins]
        rw [hsum, hYX, continuousGainProb_map_iso e X]
        simpa [Φ, himg_inv X] using hjump)).trans ?_
    simp [Φ, himg_inv M]
  · have hM₂ : ¬ IsStartingState D₂ (e '' M) := by
      rwa [isStartingState_map_iso_iff]
    have htop₁ : colonizationTimeENNReal D₁ M = ⊤ := by
      by_contra hlt
      exact hM (colonizationTimeENNReal_lt_top_iff.mp (lt_top_iff_ne_top.mpr hlt))
    have htop₂ : colonizationTimeENNReal D₂ (e '' M) = ⊤ := by
      by_contra hlt
      exact hM₂ (colonizationTimeENNReal_lt_top_iff.mp (lt_top_iff_ne_top.mpr hlt))
    simp [colonizationTimeFrom_def, htop₁, htop₂]

/-- Expected continuous colonization time from a vertex `v` is invariant under digraph
isomorphisms. -/
theorem colonizationTime_map_iso {V W : Type*} [Fintype V] [Fintype W]
    {D₁ : Digraph V} {D₂ : Digraph W} (e : D₁.Iso D₂) (v : V) :
    colonizationTime D₂ (e v) = colonizationTime D₁ v := by
  rw [colonizationTime_def, colonizationTime_def, ← Set.image_singleton (f := e)]
  exact colonizationTimeFrom_map_iso e {v}

/-- Worst-case expected continuous colonization time is invariant under digraph isomorphisms. -/
theorem maxColonizationTime_iso {V W : Type*} [Fintype V] [Fintype W]
    {D₁ : Digraph V} {D₂ : Digraph W} (e : D₁.Iso D₂) :
    maxColonizationTime D₂ = maxColonizationTime D₁ := by
  rw [maxColonizationTime_def, maxColonizationTime_def]
  congr 1; ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨w, hw, hy⟩ ↦ ?_, fun ⟨v, hv, hy⟩ ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := e.surjective w
    have hv : IsStartingState D₁ {v} := by
      rwa [← isStartingState_map_iso_iff e {v}, Set.image_singleton]
    exact ⟨v, hv, by simpa [colonizationTime_map_iso e v] using hy⟩
  · have hw : IsStartingState D₂ {e v} := by
      rw [← Set.image_singleton (f := e)]
      exact (isStartingState_map_iso_iff e {v}).mpr hv
    exact ⟨e v, hw, by simpa [colonizationTime_map_iso e v] using hy⟩

/-- Expected continuous colonization time from a vertex `v` is invariant under simple graph
isomorphisms. -/
theorem colonizationTime_simpleGraph_iso {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) (v : V) :
    colonizationTime G₂.toDigraph (e v) = colonizationTime G₁.toDigraph v :=
  colonizationTime_map_iso (D₁ := G₁.toDigraph) (D₂ := G₂.toDigraph) e v

/-- Worst-case expected continuous colonization time is invariant under simple graph
isomorphisms. -/
theorem maxColonizationTime_simpleGraph_iso {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    maxColonizationTime G₂.toDigraph = maxColonizationTime G₁.toDigraph :=
  maxColonizationTime_iso (D₁ := G₁.toDigraph) (D₂ := G₂.toDigraph) e

end IsoInvariance

section StarGraph

/-- Exact colonization time on the star graph (Definition 10, `arxiv.tex:L926-929`;
`\label{thm:star}`, Theorem 8, `arxiv.tex:L980-982`): `T(S_n, v) = n(n - 1) H_{n - 1}` for any
center `r : V` and initial vertex `v : V`. -/
theorem colonizationTime_starGraph {V : Type*} [Fintype V] (r v : V) :
    colonizationTime (starGraph r).toDigraph v =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
        (harmonic (Fintype.card V - 1) : ℝ) := by
  classical
  by_cases hcard : Fintype.card V ≤ 1
  · simp [colonizationTime_eq_zero_of_card_le_one _ v hcard, show Fintype.card V - 1 = 0 by omega]
  · set n := Fintype.card V
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hstart := isStartingState_toDigraph_of_connected
      (connected_starGraph r) (Set.singleton_nonempty v)
    let Φ : Set V → ℝ := fun X ↦ (n : ℝ) * ((n : ℝ) - 1) * (harmonic ((Xᶜ).ncard) : ℝ)
    let δ : Set V → ℝ := fun X ↦ (n : ℝ) * ((n : ℝ) - 1) * ((Xᶜ).ncard : ℝ)⁻¹
    rw [colonizationTime_def, colonizationTimeFrom_eq_of_const_drop
      (I := {X : Set V | r ∈ X ∨ X.ncard = 1}) (Φ := Φ) (δ := δ) hstart
      (Or.inr (Set.ncard_singleton v))
      (fun X _ _ _ w hw hpos ↦ by
        by_cases hrX : r ∈ X; · exact Or.inl (Set.mem_insert_of_mem w hrX)
        obtain ⟨u, huX, hadj⟩ := exists_adj_of_expandProb_pos hw hpos
        exact Or.inl (((starGraph_adj.mp hadj).2.resolve_left fun h ↦ hrX (h ▸ huX)) ▸
          Set.mem_insert r X))
      (by simp [Φ])
      (fun X w _ _ _ hw ↦ by
        dsimp only [Φ, δ]; rw [harmonic_eq_succ_of_eq (ncard_compl_insert_add_one hw).symm]; ring)
      (fun X hXI hsub hne ↦ by
        obtain ⟨w₀, hw₀⟩ : ∃ w₀ : V, w₀ ∉ X := by
          by_contra! hall; exact hne (Set.eq_univ_of_forall hall)
        have hm_r : (0 : ℝ) < (Xᶜ).ncard :=
          Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite Xᶜ)).mpr ⟨w₀, hw₀⟩)
        have hgain : continuousGainProb (starGraph r).toDigraph X =
            ((Xᶜ).ncard : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
          by_cases hrX : r ∈ X
          · have hr_act : activeOutDegree (starGraph r).toDigraph X r = (Xᶜ).ncard := by
              rw [activeOutDegree_def]; congr 1; ext z
              simp only [mem_activeOutNeighborSet_iff, toDigraph_adj, starGraph_adj_center_iff,
                Set.mem_compl_iff]
              exact ⟨fun h ↦ h.1, fun hz ↦ ⟨hz, fun hrz ↦ hz (hrz ▸ hrX)⟩⟩
            have hr_deg : ((starGraph r).toDigraph.outDegree r : ℝ) = (n : ℝ) - 1 := by
              rw [outDegree_toDigraph_eq_degree, degree_starGraph_center,
                Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
            rw [continuousGainProb_eq_of_single hrX fun u _ hur ↦ by
              ext z; simp only [mem_activeOutNeighborSet_iff, toDigraph_adj, starGraph_adj,
                Set.mem_empty_iff_false, iff_false, not_and]
              exact fun hzX _ hor ↦ hzX ((hor.resolve_left hur) ▸ hrX), hr_act, hr_deg]
            change (n : ℝ)⁻¹ * (((Xᶜ).ncard : ℝ) / ((n : ℝ) - 1)) = _
            field_simp [hn_pos.ne', hn1_pos.ne']
          · have hX_eq : X = {v} := (Set.eq_of_subset_of_ncard_le hsub
              (by simp [hXI.resolve_left hrX]) (Set.toFinite X)).symm
            have hvr : v ≠ r := fun h ↦ hrX (h ▸ hsub rfl)
            have hv_act : activeOutDegree (starGraph r).toDigraph X v = 1 := by
              rw [activeOutDegree_def,
                show activeOutNeighborSet (starGraph r).toDigraph X v = {r} by
                  ext z; simp only [mem_activeOutNeighborSet_iff, toDigraph_adj, starGraph_adj,
                    Set.mem_singleton_iff]
                  exact ⟨fun ⟨_, _, hor⟩ ↦ hor.resolve_left hvr,
                    fun hzr ↦ ⟨hzr ▸ hrX, hzr ▸ hvr, Or.inr hzr⟩⟩, Set.ncard_singleton]
            have hv_deg : (starGraph r).toDigraph.outDegree v = 1 := by
              rw [outDegree_toDigraph_eq_degree, degree_starGraph_of_ne_center hvr]
            rw [continuousGainProb_eq_of_single (hsub rfl) fun u huX huv ↦
              False.elim (huv (Set.mem_singleton_iff.mp (hX_eq ▸ huX))), hv_act, hv_deg, hX_eq,
              ncard_compl_singleton, Nat.cast_sub (show 1 ≤ n by omega)]
            simp only [Nat.cast_one, div_one, mul_one]
            change (n : ℝ)⁻¹ = ((n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))
            field_simp [hn_pos.ne', hn1_pos.ne']
        dsimp only [δ]; rw [hgain]; field_simp [hn_pos.ne', hn1_pos.ne', hm_r.ne'])]
    dsimp only [Φ]; rw [ncard_compl_singleton]

/-- Worst-case colonization time on the star graph (Definition 10, `arxiv.tex:L926-929`;
`\label{thm:star}`, Theorem 8, `arxiv.tex:L980-982`): `T(S_n) = n(n - 1) H_{n - 1}`. -/
theorem maxColonizationTime_starGraph {V : Type*} [Fintype V] (r : V) :
    maxColonizationTime (starGraph r).toDigraph =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
        (harmonic (Fintype.card V - 1) : ℝ) :=
  maxColonizationTime_eq_of_const
    (isStartingState_toDigraph_of_connected (connected_starGraph r) ⟨r, rfl⟩)
    fun v _ ↦ colonizationTime_starGraph r v

/-- Star graph colonization time asymptotics (`\label{thm:star}`, Theorem 8,
`arxiv.tex:L980-982`): `T(S_{n+1}, v_n) = Θ((n + 1) ^ 2 log(n + 1))`. -/
theorem isTheta_colonizationTime_starGraph (v : ∀ n : ℕ, Fin (n + 1)) :
    (fun n : ℕ ↦ colonizationTime (starGraph (0 : Fin (n + 1))).toDigraph (v n)) =Θ[atTop]
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2 * Real.log ((n + 1 : ℕ) : ℝ)) := by
  refine isTheta_of_eventually_bounds (c₁ := 1 / 2) (c₂ := 1 + (Real.log 2)⁻¹) (by norm_num) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [colonizationTime_starGraph, Fintype.card_fin]; set m := n + 1
  have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
  obtain ⟨hlo_h, hhi_h⟩ := harmonic_pred_bounds (show 2 ≤ m by omega)
  have hlo : (1 / 2 : ℝ) * ((m : ℝ) ^ 2 * Real.log (m : ℝ)) ≤
      (m : ℝ) * ((m : ℝ) - 1) * Real.log (m : ℝ) :=
    (by ring : (1 / 2 : ℝ) * ((m : ℝ) ^ 2 * Real.log (m : ℝ)) =
      (1 / 2 : ℝ) * (m : ℝ) ^ 2 * Real.log (m : ℝ)).trans_le
      (mul_le_mul_of_nonneg_right (by nlinarith) hlog_nn)
  exact ⟨by positivity, hlo.trans (mul_le_mul_of_nonneg_left hlo_h (by nlinarith)),
    (mul_le_mul (by nlinarith : (m : ℝ) * ((m : ℝ) - 1) ≤ (m : ℝ) ^ 2) hhi_h
      (harmonic_cast_nonneg _) (by positivity)).trans_eq (by ring)⟩

/-- Worst-case star graph colonization time asymptotics (`\label{thm:star}`, Theorem 8,
`arxiv.tex:L980-982`): `T(S_{n+1}) = Θ((n + 1) ^ 2 log(n + 1))`. -/
theorem isTheta_maxColonizationTime_starGraph :
    (fun n : ℕ ↦ maxColonizationTime (starGraph (0 : Fin (n + 1))).toDigraph) =Θ[atTop]
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2 * Real.log ((n + 1 : ℕ) : ℝ)) :=
  EventuallyEq.trans_isTheta
    (Eventually.of_forall fun n ↦ (maxColonizationTime_starGraph (0 : Fin (n + 1))).trans
      (colonizationTime_starGraph (0 : Fin (n + 1)) 0).symm)
    (isTheta_colonizationTime_starGraph fun _ ↦ 0)

end StarGraph

section DoubleStarGraph

/-- Double star graph `D_{2k+2}` on `Fin (2 * k + 2)` (Definition 11, `arxiv.tex:L933-936`) with
left center `k`, left leaves `0, ..., k - 1`, right center `2 * k + 1`, and right leaves
`k + 1, ..., 2 * k`. -/
def doubleStarGraph (k : ℕ) : SimpleGraph (Fin (2 * k + 2)) where
  Adj x y := (x.val = k ∧ (y.val < k ∨ y.val = 2 * k + 1)) ∨
    (y.val = k ∧ (x.val < k ∨ x.val = 2 * k + 1)) ∨
    (x.val = 2 * k + 1 ∧ k + 1 ≤ y.val ∧ y.val ≤ 2 * k) ∨
    (y.val = 2 * k + 1 ∧ k + 1 ≤ x.val ∧ x.val ≤ 2 * k)
  symm := ⟨fun _ _ h ↦ by omega⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Definitional unfolding of `doubleStarGraph`. -/
lemma doubleStarGraph_def (k : ℕ) : doubleStarGraph k =
    { Adj := fun x y ↦ (x.val = k ∧ (y.val < k ∨ y.val = 2 * k + 1)) ∨
        (y.val = k ∧ (x.val < k ∨ x.val = 2 * k + 1)) ∨
        (x.val = 2 * k + 1 ∧ k + 1 ≤ y.val ∧ y.val ≤ 2 * k) ∨
        (y.val = 2 * k + 1 ∧ k + 1 ≤ x.val ∧ x.val ≤ 2 * k)
      symm := ⟨fun _ _ h ↦ by omega⟩, loopless := ⟨fun _ h ↦ by omega⟩ } := by
  unfold doubleStarGraph; rfl

/-- Adjacency characterization in `doubleStarGraph k`. -/
@[simp]
theorem doubleStarGraph_adj {k : ℕ} {x y : Fin (2 * k + 2)} :
    (doubleStarGraph k).Adj x y ↔ (x.val = k ∧ (y.val < k ∨ y.val = 2 * k + 1)) ∨
      (y.val = k ∧ (x.val < k ∨ x.val = 2 * k + 1)) ∨
      (x.val = 2 * k + 1 ∧ k + 1 ≤ y.val ∧ y.val ≤ 2 * k) ∨
      (y.val = 2 * k + 1 ∧ k + 1 ≤ x.val ∧ x.val ≤ 2 * k) := by
  unfold doubleStarGraph; rfl

/-- Every double star graph `D_{2k+2}` is connected. -/
theorem connected_doubleStarGraph (k : ℕ) : (doubleStarGraph k).Connected := by
  have hb : (doubleStarGraph k).Adj ⟨k, by omega⟩ ⟨2 * k + 1, by omega⟩ := by simp
  have hr : ∀ x : Fin (2 * k + 2), (doubleStarGraph k).Reachable ⟨k, by omega⟩ x := fun x ↦ by
    rcases lt_trichotomy x.val k with hlt | heq | hgt
    · exact SimpleGraph.Adj.reachable (by simp [hlt])
    · exact (Fin.ext heq : x = ⟨k, by omega⟩) ▸ SimpleGraph.Reachable.refl _
    · by_cases hxR : x.val = 2 * k + 1
      · exact (Fin.ext hxR : x = ⟨2 * k + 1, by omega⟩) ▸ hb.reachable
      · refine hb.reachable.trans (SimpleGraph.Adj.reachable ?_); have := x.isLt; simp; omega
  exact ⟨fun u w ↦ (hr u).symm.trans (hr w)⟩

/-- Canonical vertex equivalence identifying `Fin (2 * k + 2)` with
`Option (Fin k) ⊕ Option (Fin k)` for the balanced double star `doubleStarGraph k`. -/
def doubleStarEquiv (k : ℕ) :
    Fin (2 * k + 2) ≃ Option (Fin k) ⊕ Option (Fin k) where
  toFun x :=
    if h1 : x.val < k then .inl (some ⟨x.val, h1⟩)
    else if h2 : x.val = k then .inl none
    else if _h3 : x.val ≤ 2 * k then .inr (some ⟨x.val - (k + 1), by omega⟩)
    else .inr none
  invFun
    | .inl none => ⟨k, by omega⟩
    | .inl (some i) => ⟨i.val, by omega⟩
    | .inr none => ⟨2 * k + 1, by omega⟩
    | .inr (some j) => ⟨k + 1 + j.val, by omega⟩
  left_inv x := by
    dsimp; have := x.isLt
    split_ifs with h1 h2 h3
    · rfl
    · ext; dsimp; omega
    · ext; dsimp; omega
    · ext; dsimp; omega
  right_inv y := by
    rcases y with (none | i) | (none | j)
    · simp
    · simp [i.isLt]
    · dsimp
      split_ifs with h1 h2 h3
      · omega
      · omega
      · omega
      · rfl
    · have hj := j.isLt
      simp [show ¬ k + 1 + j.val < k by omega, show k + 1 + j.val ≠ k by omega,
        show k + 1 + j.val ≤ 2 * k by omega]

/-- Explicit graph isomorphism identifying `doubleStarGraph k` with the canonical double star
`SimpleGraph.doubleStar k k`. -/
def doubleStarGraphIso (k : ℕ) : doubleStarGraph k ≃g SimpleGraph.doubleStar k k where
  toEquiv := doubleStarEquiv k
  map_rel_iff' {x y} := by
    obtain ⟨a, rfl⟩ := (doubleStarEquiv k).symm.surjective x
    obtain ⟨b, rfl⟩ := (doubleStarEquiv k).symm.surjective y
    simp only [Equiv.apply_symm_apply]
    rcases a with (none | i) | (none | j) <;> rcases b with (none | i') | (none | j') <;>
      simp only [doubleStarEquiv, Equiv.coe_fn_symm_mk, doubleStarGraph_adj,
        doubleStar_adj_inl_inl, doubleStar_adj_inl_inr, doubleStar_adj_inr_inl,
        doubleStar_adj_inr_inr, reduceCtorEq, ne_eq, not_false_eq_true, not_true_eq_false,
        and_true, and_false, and_self, or_true, or_false, or_self, true_iff, false_iff,
        Order.add_one_le_iff, not_or, not_and, not_lt, not_le]
    all_goals first
      | exact Or.inl ⟨trivial, Or.inl i'.isLt⟩
      | exact Or.inl trivial
      | exact Or.inr (Or.inl ⟨trivial, Or.inl i.isLt⟩)
      | exact Or.inr (Or.inl trivial)
      | exact Or.inr (Or.inr (Or.inl ⟨trivial, by omega, by omega⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨trivial, by omega, by omega⟩))
      | omega

/-- Underlying vertex equivalence of `doubleStarGraphIso k`. -/
theorem doubleStarGraphIso_toEquiv (k : ℕ) :
    (doubleStarGraphIso k).toEquiv = doubleStarEquiv k := by
  unfold doubleStarGraphIso; rfl

/-- Inverse evaluation of `doubleStarGraphIso k` at the left center `.inl none`. -/
@[simp]
theorem doubleStarGraphIso_symm_apply_inl_none (k : ℕ) :
    (doubleStarGraphIso k).symm (.inl none) = ⟨k, by omega⟩ := by
  unfold doubleStarGraphIso doubleStarEquiv; rfl

/-- Inverse evaluation of `doubleStarGraphIso k` at a left leaf `.inl (some i)`. -/
@[simp]
theorem doubleStarGraphIso_symm_apply_inl_some (k : ℕ) (i : Fin k) :
    (doubleStarGraphIso k).symm (.inl (some i)) = ⟨i.val, by omega⟩ := by
  unfold doubleStarGraphIso doubleStarEquiv; rfl

/-- Inverse evaluation of `doubleStarGraphIso k` at the right center `.inr none`. -/
@[simp]
theorem doubleStarGraphIso_symm_apply_inr_none (k : ℕ) :
    (doubleStarGraphIso k).symm (.inr none) = ⟨2 * k + 1, by omega⟩ := by
  unfold doubleStarGraphIso doubleStarEquiv; rfl

/-- Inverse evaluation of `doubleStarGraphIso k` at a right leaf `.inr (some j)`. -/
@[simp]
theorem doubleStarGraphIso_symm_apply_inr_some (k : ℕ) (j : Fin k) :
    (doubleStarGraphIso k).symm (.inr (some j)) = ⟨k + 1 + j.val, by omega⟩ := by
  unfold doubleStarGraphIso doubleStarEquiv; rfl

private def nearCenter (k : ℕ) (x : Fin (2 * k + 2)) : Fin (2 * k + 2) :=
  if x.val ≤ k then ⟨k, by omega⟩ else ⟨2 * k + 1, by omega⟩

private lemma outDegree_doubleStar_left_center (k : ℕ) :
    (doubleStarGraph k).toDigraph.outDegree ⟨k, by omega⟩ = k + 1 := by
  rw [Digraph.outDegree_eq_ncard,
    show (doubleStarGraph k).toDigraph.outNeighborSet ⟨k, by omega⟩ =
      insert (⟨2 * k + 1, by omega⟩ : Fin (2 * k + 2))
        {x : Fin (2 * k + 2) | 0 ≤ x.val ∧ x.val < 0 + k} by
    ext y; have := y.isLt; simp [Fin.ext_iff]; omega,
    Set.ncard_insert_of_notMem (by simp; omega) (Set.toFinite _),
    ncard_interval_fin (by omega), add_comm]

private lemma outDegree_doubleStar_right_center (k : ℕ) :
    (doubleStarGraph k).toDigraph.outDegree ⟨2 * k + 1, by omega⟩ = k + 1 := by
  rw [Digraph.outDegree_eq_ncard, show (doubleStarGraph k).toDigraph.outNeighborSet
      ⟨2 * k + 1, by omega⟩ = {x : Fin (2 * k + 2) | k ≤ x.val ∧ x.val < k + (k + 1)} by
    ext y; have := y.isLt; simp; omega, ncard_interval_fin (by omega)]

private lemma outDegree_nearCenter (k : ℕ) (x : Fin (2 * k + 2)) :
    (doubleStarGraph k).toDigraph.outDegree (nearCenter k x) = k + 1 := by
  unfold nearCenter; split_ifs
  exacts [outDegree_doubleStar_left_center k, outDegree_doubleStar_right_center k]

private lemma adj_and_outDegree_of_ne_nearCenter {k : ℕ} {x : Fin (2 * k + 2)}
    (hne : x ≠ nearCenter k x) : (doubleStarGraph k).Adj x (nearCenter k x) ∧
      (doubleStarGraph k).toDigraph.outDegree x = 1 := by
  have hL : x.val ≠ k := fun h ↦
    hne (by unfold nearCenter; split_ifs; exacts [Fin.ext h, by omega])
  have hR : x.val ≠ 2 * k + 1 :=
    fun h ↦ hne (by unfold nearCenter; split_ifs; exacts [by omega, Fin.ext h])
  refine ⟨by have := x.isLt; unfold nearCenter; split_ifs <;> (simp; omega), ?_⟩
  rw [Digraph.outDegree_eq_ncard, show (doubleStarGraph k).toDigraph.outNeighborSet x =
      {nearCenter k x} by
    ext y; have := x.isLt; have := y.isLt; unfold nearCenter
    split_ifs <;> (simp [Fin.ext_iff]; omega), Set.ncard_singleton]

/-- Double star colonization time lower bound: `(2k + 2)(k + 1) H_k ≤ T(D_{2k+2}, v)`. -/
theorem colonizationTime_doubleStarGraph_ge {k : ℕ} (v : Fin (2 * k + 2)) :
    ((2 * k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (harmonic k : ℝ) ≤
      colonizationTime (doubleStarGraph k).toDigraph v := by
  have hstart := isStartingState_toDigraph_of_connected
    (connected_doubleStarGraph k) (Set.singleton_nonempty v)
  let a := if v.val ≤ k then k + 1 else 0
  let c : Fin (2 * k + 2) := if v.val ≤ k then ⟨2 * k + 1, by omega⟩ else ⟨k, by omega⟩
  let S : Set (Fin (2 * k + 2)) := {x | a ≤ x.val ∧ x.val < a + k}
  have hSv : (S \ {v}).ncard = k := by
    rw [show S \ {v} = S by
      ext x; dsimp only [S, a]; split_ifs <;>
        (simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq, Fin.ext_iff]; omega)]
    exact ncard_interval_fin (by dsimp only [a]; split_ifs <;> omega)
  have hdeg : (doubleStarGraph k).toDigraph.outDegree c = k + 1 := by
    dsimp only [c]; split_ifs
    exacts [outDegree_doubleStar_right_center k, outDegree_doubleStar_left_center k]
  rw [colonizationTime_def]
  have hle := le_colonizationTimeFrom (S := S) (C := ((2 * k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))
    hstart (by positivity) fun X _ _ w ⟨hwS, hwX⟩ ↦ by
      have huniq : ∀ u, (doubleStarGraph k).toDigraph.Adj u w → u = c := fun u hadj ↦ by
        apply Fin.ext; simp only [SimpleGraph.toDigraph_adj, doubleStarGraph_adj] at hadj
        rw [Set.mem_ofPred_eq] at hwS; dsimp only [a, c] at hwS ⊢
        split_ifs at hwS ⊢ <;> (simp; omega)
      have h := expandProb_le_of_unique_inNeighbor (D := (doubleStarGraph k).toDigraph) hwX huniq
      rwa [Fintype.card_fin, hdeg] at h
  rwa [hSv] at hle

/-- Double star colonization time upper bound:
`T(D_{2k+2}, v) ≤ (2k + 2) + (2k + 2)(k + 1)(1 + H_{2k})`. -/
theorem colonizationTime_doubleStarGraph_le {k : ℕ} (v : Fin (2 * k + 2)) :
    colonizationTime (doubleStarGraph k).toDigraph v ≤
      (2 * k + 2 : ℝ) + (2 * k + 2 : ℝ) * ((k + 1 : ℕ) : ℝ) * (1 + (harmonic (2 * k) : ℝ)) := by
  set D := (doubleStarGraph k).toDigraph
  let c := nearCenter k v
  let c' : Fin (2 * k + 2) := if v.val ≤ k then ⟨2 * k + 1, by omega⟩ else ⟨k, by omega⟩
  set nR : ℝ := ((2 * k + 2 : ℕ) : ℝ)
  set C : ℝ := nR * ((k + 1 : ℕ) : ℝ)
  have hstart := isStartingState_toDigraph_of_connected
    (connected_doubleStarGraph k) (Set.singleton_nonempty v)
  let B₁ : Set (Set (Fin (2 * k + 2))) := {X | ({c} : Set _) ⊆ X}
  let B₂ : Set (Set (Fin (2 * k + 2))) := {X | ({c, c'} : Set _) ⊆ X}
  have hcc' : D.Adj c c' := by dsimp only [D, c, nearCenter, c']; split_ifs <;> simp
  have hne_cc' : c ≠ c' := by
    dsimp only [c, nearCenter, c']; split_ifs <;> (simp [Fin.ext_iff]; omega)
  have hphase1 : hittingTimeFrom D B₁ {v} ≤ nR := by
    have h1 := hittingTimeFrom_superset_le (D := D) (S := {c}) (C := nR) (m := 1) hstart
      (by positivity) ((Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _)).trans_eq
        (Set.ncard_singleton c)) fun X hsubX _ w ⟨hwS, hwX⟩ ↦ by
        rw [Set.mem_singleton_iff.mp hwS] at hwX ⊢
        obtain ⟨hadj, hdeg⟩ := adj_and_outDegree_of_ne_nearCenter fun h : v = c ↦
          hwX (h ▸ hsubX rfl)
        have h := inv_mul_le_expandProb_of_adj (D := D) (hsubX rfl) hwX hadj
        rwa [Fintype.card_fin, hdeg, Nat.cast_one, mul_one] at h
    rwa [show (harmonic 1 : ℝ) = 1 by simp [harmonic], mul_one] at h1
  have hphase2 : ∀ ⦃Z⦄, Z ∈ B₁ → {v} ⊆ Z → hittingTimeFrom D B₂ Z ≤ C := fun Z hZB₁ hvZ ↦ by
    have hcZ : c ∈ Z := hZB₁ rfl
    have hm : (({c, c'} : Set _) \ Z).ncard ≤ 1 :=
      (Set.ncard_le_ncard (s := ({c, c'} : Set _) \ Z) (t := {c'})
        (fun x hx ↦ Set.mem_singleton_iff.mpr
          ((Set.mem_insert_iff.mp hx.1).resolve_left fun hxc ↦ hx.2 (hxc ▸ hcZ)))
        (Set.toFinite _)).trans_eq (Set.ncard_singleton c')
    have h2 := hittingTimeFrom_superset_le (D := D) (S := {c, c'}) (C := C) (m := 1)
      (hstart.mono hvZ) (by positivity) hm fun X hZX _ w ⟨hwS, hwX⟩ ↦ by
        have hcX : c ∈ X := hZX hcZ
        obtain rfl : w = c' := Set.mem_singleton_iff.mp
          ((Set.mem_insert_iff.mp hwS).resolve_left fun hwc ↦ hwX (hwc ▸ hcX))
        have h := inv_mul_le_expandProb_of_adj (D := D) hcX hwX hcc'
        rwa [Fintype.card_fin, outDegree_nearCenter] at h
    rwa [show (harmonic 1 : ℝ) = 1 by simp [harmonic], mul_one] at h2
  have hphase3 : ∀ ⦃Z⦄, Z ∈ B₂ → {v} ⊆ Z →
      hittingTimeFrom D {Set.univ} Z ≤ C * (harmonic (2 * k) : ℝ) := fun Z hZB₂ hvZ ↦ by
    rw [show ({Set.univ} : Set (Set (Fin (2 * k + 2)))) = {X | Set.univ ⊆ X} by
      ext X; simp [Set.univ_subset_iff]]
    have hm : (Set.univ \ Z).ncard ≤ 2 * k := by
      have hZ_ge : 2 ≤ Z.ncard := by
        simpa [Set.ncard_pair hne_cc'] using Set.ncard_le_ncard hZB₂ (Set.toFinite Z)
      have htot := Set.ncard_add_ncard_compl Z
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, Set.compl_eq_univ_sdiff] at htot; omega
    exact hittingTimeFrom_superset_le (D := D) (S := Set.univ) (C := C) (m := 2 * k)
      (hstart.mono hvZ) (by positivity) hm fun X hZX _ w ⟨_, hwX⟩ ↦ by
        have hcX : nearCenter k w ∈ X := by
          have hc_mem := hZX (hZB₂ (Set.mem_insert c _))
          have hc'_mem := hZX (hZB₂ (Set.mem_insert_of_mem c (Set.mem_singleton c')))
          dsimp only [c, c', nearCenter] at hc_mem hc'_mem ⊢
          split_ifs at hc_mem hc'_mem ⊢ <;> assumption
        have hadj := (adj_and_outDegree_of_ne_nearCenter fun h : w = nearCenter k w ↦
          hwX (h ▸ hcX)).1.symm
        have h := inv_mul_le_expandProb_of_adj (D := D) hcX hwX hadj
        rwa [Fintype.card_fin, outDegree_nearCenter] at h
  have h12 := hittingTimeFrom_le_hittingTimeFrom_add (B₁ := B₁) (B₂ := B₂) (Set.subset_univ _)
    (Set.subset_univ _) (fun _ _ h hXY ↦ h.trans hXY) hstart (by positivity) hphase2
  have h13 := hittingTimeFrom_le_hittingTimeFrom_add (B₁ := B₂) (B₂ := {Set.univ})
    (Set.subset_univ _) rfl (fun _ _ h hXY ↦ h.trans hXY) hstart
    (mul_nonneg (by positivity) (harmonic_cast_nonneg _)) hphase3
  have hnR_eq : nR = (2 * k + 2 : ℝ) := by dsimp only [nR]; push_cast; ring
  have hC_eq : C = (2 * k + 2 : ℝ) * ((k + 1 : ℕ) : ℝ) := by dsimp only [C]; rw [hnR_eq]
  rw [colonizationTime_def, colonizationTimeFrom_eq_hittingTimeFrom]
  rw [hnR_eq] at hphase1; rw [hC_eq] at h12 h13; linarith

private lemma doubleStar_bounds_eventually (k : ℕ) :
    let m : ℝ := ((2 * (k + 1) + 2 : ℕ) : ℝ)
    0 ≤ m ^ 2 * Real.log m ∧
      (1 / 4 : ℝ) * (m ^ 2 * Real.log m) ≤
        m * ((k + 1 + 1 : ℕ) : ℝ) * (harmonic (k + 1) : ℝ) ∧
      ((2 * (k + 1 : ℕ) + 2 : ℝ) + (2 * (k + 1 : ℕ) + 2 : ℝ) * ((k + 1 + 1 : ℕ) : ℝ) *
        (1 + (harmonic (2 * (k + 1)) : ℝ))) ≤
        (2 + 2 * (Real.log 2)⁻¹) * (m ^ 2 * Real.log m) := by
  intro m
  have hm_eq : m = 2 * ((k + 1 + 1 : ℕ) : ℝ) := by dsimp only [m]; push_cast; ring
  have hm_ge4 : (4 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast (by omega : 4 ≤ 2 * (k + 1) + 2)
  have h1_log : 1 ≤ (Real.log 2)⁻¹ * Real.log m :=
    (one_le_inv_mul₀ (Real.log_pos one_lt_two)).mpr (Real.log_le_log zero_lt_two (by linarith))
  have hlo_h : (1 / 2 : ℝ) * Real.log m ≤ (harmonic (k + 1) : ℝ) := by
    have h1 : Real.log ((k + 1 + 1 : ℕ) : ℝ) ≤ (harmonic (k + 1) : ℝ) := by
      simpa using log_add_one_le_harmonic (k + 1)
    have h2 := Real.log_le_log (by linarith) (show m ≤ (((k + 1 + 1 : ℕ) : ℝ)) ^ 2 by nlinarith)
    rw [Real.log_pow, Nat.cast_ofNat] at h2; linarith
  have hhi_h : (harmonic (2 * (k + 1)) : ℝ) ≤ 1 + Real.log m := by
    have hle_m : ((2 * (k + 1) : ℕ) : ℝ) ≤ m := by
      dsimp only [m]; exact_mod_cast (show 2 * (k + 1) ≤ 2 * (k + 1) + 2 by omega)
    linarith [harmonic_le_one_add_log (2 * (k + 1)), Real.log_le_log (by positivity) hle_m]
  have hprod : m * ((k + 1 + 1 : ℕ) : ℝ) = (1 / 2 : ℝ) * m ^ 2 := by nlinarith
  refine ⟨by positivity, ?_, ?_⟩
  · exact (by rw [hprod]; ring : (1 / 4 : ℝ) * (m ^ 2 * Real.log m) =
      m * ((k + 1 + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * Real.log m)).trans_le
      (mul_le_mul_of_nonneg_left hlo_h (by positivity))
  · rw [show (2 * (k + 1 : ℕ) + 2 : ℝ) = m by dsimp only [m]; push_cast; ring, hprod]
    have hlog_nn : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
    have h3 : 3 + Real.log m ≤ 4 * Real.log m + 4 * ((Real.log 2)⁻¹ * Real.log m) := by linarith
    exact (by nlinarith : m + (1 / 2 : ℝ) * m ^ 2 * (1 + (harmonic (2 * (k + 1)) : ℝ)) ≤
      (1 / 2 : ℝ) * m ^ 2 * (3 + Real.log m)).trans
      ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by ring))

/-- Double star colonization time asymptotics (`\label{thm:doublestar}`, Theorem 9,
`arxiv.tex:L999-1001`): `T(D_{2(k+1)+2}, v_k) = Θ(n ^ 2 log n)` where `n = 2(k + 1) + 2`. -/
theorem isTheta_colonizationTime_doubleStarGraph (v : ∀ k : ℕ, Fin (2 * (k + 1) + 2)) :
    (fun k : ℕ ↦ colonizationTime (doubleStarGraph (k + 1)).toDigraph (v k)) =Θ[atTop]
      (fun k : ℕ ↦ ((2 * (k + 1) + 2 : ℕ) : ℝ) ^ 2 * Real.log ((2 * (k + 1) + 2 : ℕ) : ℝ)) := by
  refine isTheta_of_eventually_bounds (c₁ := 1 / 4) (c₂ := 2 + 2 * (Real.log 2)⁻¹) (by norm_num)
    (Eventually.of_forall fun k ↦ ?_)
  obtain ⟨hnn, hlo, hhi⟩ := doubleStar_bounds_eventually k
  exact ⟨hnn, hlo.trans (colonizationTime_doubleStarGraph_ge (v k)),
    (colonizationTime_doubleStarGraph_le (v k)).trans hhi⟩

/-- Worst-case double star colonization time asymptotics (`\label{thm:doublestar}`, Theorem 9,
`arxiv.tex:L999-1001`): `T(D_{2(k+1)+2}) = Θ(n ^ 2 log n)` where `n = 2(k + 1) + 2`. -/
theorem isTheta_maxColonizationTime_doubleStarGraph :
    (fun k : ℕ ↦ maxColonizationTime (doubleStarGraph (k + 1)).toDigraph) =Θ[atTop]
      (fun k : ℕ ↦ ((2 * (k + 1) + 2 : ℕ) : ℝ) ^ 2 * Real.log ((2 * (k + 1) + 2 : ℕ) : ℝ)) := by
  refine isTheta_of_eventually_bounds (c₁ := 1 / 4) (c₂ := 2 + 2 * (Real.log 2)⁻¹) (by norm_num)
    (Eventually.of_forall fun k ↦ ?_)
  obtain ⟨hnn, hlo, hhi⟩ := doubleStar_bounds_eventually k
  let v₀ : Fin (2 * (k + 1) + 2) := ⟨0, by omega⟩
  have hv₀ := isStartingState_toDigraph_of_connected
    (connected_doubleStarGraph (k + 1)) (Set.singleton_nonempty v₀)
  have hge : colonizationTime (doubleStarGraph (k + 1)).toDigraph v₀ ≤
      maxColonizationTime (doubleStarGraph (k + 1)).toDigraph := by
    rw [maxColonizationTime_def]; exact le_csSup (Set.toFinite _).bddAbove ⟨v₀, hv₀, rfl⟩
  have hle : maxColonizationTime (doubleStarGraph (k + 1)).toDigraph ≤
      (2 * (k + 1 : ℕ) + 2 : ℝ) + (2 * (k + 1 : ℕ) + 2 : ℝ) * ((k + 1 + 1 : ℕ) : ℝ) *
        (1 + (harmonic (2 * (k + 1)) : ℝ)) := by
    rw [maxColonizationTime_def]
    exact csSup_le ⟨_, v₀, hv₀, rfl⟩ fun _ ⟨v, _, hv_eq⟩ ↦
      hv_eq ▸ colonizationTime_doubleStarGraph_le v
  exact ⟨hnn, hlo.trans ((colonizationTime_doubleStarGraph_ge v₀).trans hge), hle.trans hhi⟩

/-- Colonization time lower bound on canonical `SimpleGraph.doubleStar k k`. -/
theorem colonizationTime_doubleStar_ge {k : ℕ} (v : Option (Fin k) ⊕ Option (Fin k)) :
    ((2 * k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (harmonic k : ℝ) ≤
      colonizationTime (SimpleGraph.doubleStar k k).toDigraph v := by
  rw [← (doubleStarGraphIso k).apply_symm_apply v,
    colonizationTime_simpleGraph_iso (doubleStarGraphIso k)]
  exact colonizationTime_doubleStarGraph_ge ((doubleStarGraphIso k).symm v)

/-- Colonization time upper bound on canonical `SimpleGraph.doubleStar k k`. -/
theorem colonizationTime_doubleStar_le {k : ℕ} (v : Option (Fin k) ⊕ Option (Fin k)) :
    colonizationTime (SimpleGraph.doubleStar k k).toDigraph v ≤
      (2 * k + 2 : ℝ) + (2 * k + 2 : ℝ) * ((k + 1 : ℕ) : ℝ) * (1 + (harmonic (2 * k) : ℝ)) := by
  rw [← (doubleStarGraphIso k).apply_symm_apply v,
    colonizationTime_simpleGraph_iso (doubleStarGraphIso k)]
  exact colonizationTime_doubleStarGraph_le ((doubleStarGraphIso k).symm v)

/-- Colonization time asymptotics on canonical `SimpleGraph.doubleStar (k + 1) (k + 1)`. -/
theorem isTheta_colonizationTime_doubleStar
    (v : ∀ k : ℕ, Option (Fin (k + 1)) ⊕ Option (Fin (k + 1))) :
    (fun k : ℕ ↦
      colonizationTime (SimpleGraph.doubleStar (k + 1) (k + 1)).toDigraph (v k)) =Θ[atTop]
      (fun k : ℕ ↦ ((2 * (k + 1) + 2 : ℕ) : ℝ) ^ 2 * Real.log ((2 * (k + 1) + 2 : ℕ) : ℝ)) := by
  refine EventuallyEq.trans_isTheta (Eventually.of_forall fun k ↦ ?_)
    (isTheta_colonizationTime_doubleStarGraph fun k ↦ (doubleStarGraphIso (k + 1)).symm (v k))
  rw [← colonizationTime_simpleGraph_iso (doubleStarGraphIso (k + 1)),
    (doubleStarGraphIso (k + 1)).apply_symm_apply]

/-- Worst-case colonization time asymptotics on canonical
`SimpleGraph.doubleStar (k + 1) (k + 1)` (`\label{thm:doublestar}`, Theorem 9,
`arxiv.tex:L999-1001`). -/
theorem isTheta_maxColonizationTime_doubleStar :
    (fun k : ℕ ↦ maxColonizationTime (SimpleGraph.doubleStar (k + 1) (k + 1)).toDigraph)
      =Θ[atTop]
      (fun k : ℕ ↦
        ((2 * (k + 1) + 2 : ℕ) : ℝ) ^ 2 * Real.log ((2 * (k + 1) + 2 : ℕ) : ℝ)) :=
  EventuallyEq.trans_isTheta
    (Eventually.of_forall fun k ↦
      maxColonizationTime_simpleGraph_iso (doubleStarGraphIso (k + 1)))
    isTheta_maxColonizationTime_doubleStarGraph

/-- **Plain stars are a constant factor slower than double stars** (`arxiv.tex:L354`,
`arxiv.tex:L423`): for every `k ≥ 2` (`n = 2k + 2 ≥ 6`) and any center `r : Fin (2 * k + 2)`,
`(10 / 9) · T(D_{2k+2}) ≤ T(S_{2k+2})` (and in particular `T(D_{2k+2}) < T(S_{2k+2})`). -/
theorem maxColonizationTime_doubleStarGraph_lt_starGraph {k : ℕ} (hk : 2 ≤ k)
    (r : Fin (2 * k + 2)) :
    (10 / 9 : ℝ) * maxColonizationTime (doubleStarGraph k).toDigraph ≤
        maxColonizationTime (starGraph r).toDigraph ∧
      maxColonizationTime (doubleStarGraph k).toDigraph <
        maxColonizationTime (starGraph r).toDigraph := by
  let v₀ : Fin (2 * k + 2) := ⟨0, by omega⟩
  have hv₀ := isStartingState_toDigraph_of_connected
    (connected_doubleStarGraph k) (Set.singleton_nonempty v₀)
  have hmax_le : maxColonizationTime (doubleStarGraph k).toDigraph ≤
      (2 * k + 2 : ℝ) + (2 * k + 2 : ℝ) * ((k + 1 : ℕ) : ℝ) * (1 + (harmonic (2 * k) : ℝ)) := by
    rw [maxColonizationTime_def]
    exact csSup_le ⟨_, v₀, hv₀, rfl⟩ fun _ ⟨v, _, hv_eq⟩ ↦
      hv_eq ▸ colonizationTime_doubleStarGraph_le v
  have hmax_pos : 0 < maxColonizationTime (doubleStarGraph k).toDigraph := by
    have hge : colonizationTime (doubleStarGraph k).toDigraph v₀ ≤
        maxColonizationTime (doubleStarGraph k).toDigraph := by
      rw [maxColonizationTime_def]
      exact le_csSup (Set.toFinite _).bddAbove ⟨v₀, hv₀, rfl⟩
    have hlo := colonizationTime_doubleStarGraph_ge v₀
    have hk_pos : (0 : ℝ) < (harmonic k : ℝ) := by
      have h1 : (harmonic 1 : ℝ) ≤ (harmonic k : ℝ) := by
        exact_mod_cast Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega : 1 ≤ k)) fun _ _ _ ↦ by positivity
      have hH1 : (harmonic 1 : ℝ) = 1 := by simp [harmonic]
      linarith
    exact lt_of_lt_of_le (by positivity) (hlo.trans hge)
  rw [maxColonizationTime_starGraph r, Fintype.card_fin, show 2 * k + 2 - 1 = 2 * k + 1 by omega]
  have hh_succ := harmonic_eq_succ_of_eq (m := 2 * k + 1) (k := 2 * k) rfl
  have hh_ge : (25 / 12 : ℝ) ≤ (harmonic (2 * k) : ℝ) := by
    have hmono : (harmonic 4 : ℝ) ≤ (harmonic (2 * k) : ℝ) := by
      exact_mod_cast Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega : 4 ≤ 2 * k)) fun _ _ _ ↦ by positivity
    have hH4 : (harmonic 4 : ℝ) = 25 / 12 := by simp [harmonic]; norm_num
    linarith
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2k1_pos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  have hprod_h : (((2 * k + 2 : ℕ) : ℝ) - 1) * (harmonic (2 * k + 1) : ℝ) =
      (2 * (k : ℝ) + 1) * (harmonic (2 * k) : ℝ) + 1 := by
    have hc1 : (((2 * k + 2 : ℕ) : ℝ) - 1) = ((2 * k + 1 : ℕ) : ℝ) := by push_cast; ring
    have hc2 : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
    rw [hc1, hh_succ, mul_add, mul_inv_cancel₀ h2k1_pos.ne', hc2]
  have hstep_r : (10 / 9 : ℝ) *
      (1 + ((k + 1 : ℕ) : ℝ) * (1 + (harmonic (2 * k) : ℝ))) ≤
      (2 * (k : ℝ) + 1) * (harmonic (2 * k) : ℝ) + 1 := by
    push_cast
    nlinarith
  have hn_cast : ((2 * k + 2 : ℕ) : ℝ) = (2 * k + 2 : ℝ) := by push_cast; ring
  have hfac : (10 / 9 : ℝ) * maxColonizationTime (doubleStarGraph k).toDigraph ≤
      ((2 * k + 2 : ℕ) : ℝ) * (((2 * k + 2 : ℕ) : ℝ) - 1) * (harmonic (2 * k + 1) : ℝ) := by
    rw [mul_assoc ((2 * k + 2 : ℕ) : ℝ), hprod_h, hn_cast]
    have hn_nn : (0 : ℝ) ≤ (2 * k + 2 : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hstep_r hn_nn
    linarith
  exact ⟨hfac, by linarith⟩

end DoubleStarGraph

end Papers.arxiv_2410_09476
