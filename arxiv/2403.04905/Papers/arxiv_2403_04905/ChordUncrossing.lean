module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Mark de Berg, Leonidas
   Theocharous, "A Clique-Based Separator for Intersection Graphs of Geodesic Disks in
   $\mathbb{R}^2$", arXiv:2403.04905, https://arxiv.org/abs/2403.04905. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04905.GeneralPositionTubes
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Extremal Straight-Chord Lane Uncrossing for Lemma 2.7

Steps 1–4 of the constructive proof of Lemma 2.7 of `arXiv:2403.04905`:

- General-position vertex placement `ν : ι → ℂ` and per-edge lane offsets `slotOff` packaged in
  `LaneSetup` (`exists_laneSetup`);
- Exact chord-endpoint sets `LaneSetup.chordEndSet` (cardinality 2 at every vertex of a simple
  path) and straight open chords `LaneSetup.openChord`;
- Extremal crossing-count minimization (`exists_uncrossed_assign`): a lane permutation `ρstar`
  with at most ONE crossing vertex per non-incident edge pair and ZERO crossings for incident
  edge pairs.
-/

open scoped unitInterval

namespace Papers.arxiv_2403_04905

public section

namespace ProperPathSet

open PolylineTubes

/-! ### 1. Simple-Path Walk Helpers -/

lemma walk_mem_edges_mem_support {V : Type*} {G : SimpleGraph V} {a b w : V}
    (p : G.Walk a b) {e : Sym2 V} (he : e ∈ p.edges) (hw : w ∈ e) : w ∈ p.support := by
  induction p with
  | nil => simp at he
  | @cons u v c h rest ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
    rcases he with rfl | hrest
    · rw [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rest.start_mem_support
    · exact Or.inr (ih hrest)

lemma walk_edges_incident_of_isPath {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    ∀ w ∈ p.support,
      let inc := p.edges.toFinset.filter (fun e ↦ w ∈ e)
      (a = b → inc = ∅) ∧
      (a ≠ b → (w = a ∨ w = b) → inc.card = 1) ∧
      (w ≠ a → w ≠ b → inc.card = 2) := by
  induction p with
  | nil =>
    intro w hw
    simp only [SimpleGraph.Walk.edges_nil, List.toFinset_nil, Finset.filter_empty,
      SimpleGraph.Walk.support_nil, List.mem_singleton] at hw ⊢
    refine ⟨fun _ ↦ trivial, fun hne _ ↦ (hne rfl).elim, fun hne _ ↦ (hne hw).elim⟩
  | @cons u v c h rest ih =>
    have hrest_path : rest.IsPath := hp.of_cons
    have hu_not_rest : u ∉ rest.support := by
      have hnd := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hu_not_edges : ∀ e ∈ rest.edges, u ∉ e := fun e he hu ↦
      hu_not_rest (walk_mem_edges_mem_support rest he hu)
    have hfirst_not : s(u, v) ∉ rest.edges := fun hm ↦
      hu_not_edges s(u, v) hm (Sym2.mem_mk_left u v)
    intro w hw
    have hinc_eq : (SimpleGraph.Walk.cons h rest).edges.toFinset.filter (fun e ↦ w ∈ e) =
        (if w ∈ s(u, v) then {s(u, v)} else ∅) ∪ rest.edges.toFinset.filter (fun e ↦ w ∈ e) := by
      ext e
      simp only [SimpleGraph.Walk.edges_cons, List.toFinset_cons, Finset.mem_filter,
        Finset.mem_insert, Finset.mem_union]
      split_ifs with hwu
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hr, hwe⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hr, hwe⟩
        · rintro (rfl | ⟨hr, hwe⟩)
          · exact ⟨Or.inl rfl, hwu⟩
          · exact ⟨Or.inr hr, hwe⟩
      · simp only [Finset.notMem_empty, false_or]
        constructor
        · rintro ⟨rfl | hr, hwe⟩
          · exact (hwu hwe).elim
          · exact ⟨hr, hwe⟩
        · rintro ⟨hr, hwe⟩; exact ⟨Or.inr hr, hwe⟩
    have huc : u ≠ c := fun heq ↦ hu_not_rest (heq ▸ rest.end_mem_support)
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw_rest
    · have hrest_empty : rest.edges.toFinset.filter (fun e ↦ w ∈ e) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he; exact hu_not_edges e (List.mem_toFinset.mp he)
      have hinc_u : (SimpleGraph.Walk.cons h rest).edges.toFinset.filter (fun e ↦ w ∈ e) =
          {s(w, v)} := by
        rw [hinc_eq]; simp only [Sym2.mem_mk_left, ↓reduceIte, hrest_empty, Finset.union_empty]
      refine ⟨fun h1 ↦ (huc h1).elim, fun _ _ ↦ by rw [hinc_u, Finset.card_singleton],
        fun h1 _ ↦ (h1 rfl).elim⟩
    · have hwu : w ≠ u := fun h1 ↦ hu_not_rest (h1 ▸ hw_rest)
      obtain ⟨ih_eq, ih_end, ih_mid⟩ := ih hrest_path w hw_rest
      have hdisj : Disjoint ({s(u, v)} : Finset (Sym2 V))
          (rest.edges.toFinset.filter (fun e ↦ w ∈ e)) := by
        rw [Finset.disjoint_singleton_left, Finset.mem_filter]
        rintro ⟨hm, _⟩; exact hfirst_not (List.mem_toFinset.mp hm)
      by_cases hwv : w = v
      · subst hwv
        have hinc_v : (SimpleGraph.Walk.cons h rest).edges.toFinset.filter (fun e ↦ w ∈ e) =
            {s(u, w)} ∪ rest.edges.toFinset.filter (fun e ↦ w ∈ e) := by
          rw [hinc_eq]; simp only [Sym2.mem_mk_right, ↓reduceIte]
        refine ⟨fun h1 ↦ (huc h1).elim, ?_, ?_⟩
        · intro _ hwc
          have hwc' : w = c := hwc.resolve_left hwu
          rw [hinc_v, ih_eq hwc', Finset.union_empty, Finset.card_singleton]
        · intro _ hwc
          rw [hinc_v, Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
            ih_end hwc (Or.inl rfl)]
      · have hnot_in : w ∉ s(u, v) := by
          rw [Sym2.mem_iff]; push Not; exact ⟨hwu, hwv⟩
        have hinc_w : (SimpleGraph.Walk.cons h rest).edges.toFinset.filter (fun e ↦ w ∈ e) =
            rest.edges.toFinset.filter (fun e ↦ w ∈ e) := by
          rw [hinc_eq]; simp only [hnot_in, ↓reduceIte, Finset.empty_union]
        have hvc : v ≠ c := by
          intro heq; subst heq
          have hnil : rest = .nil := by
            cases rest with
            | nil => rfl
            | @cons _ x _ h' r' =>
              have hnd := hrest_path.support_nodup
              rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
              exact (hnd.1 r'.end_mem_support).elim
          subst hnil
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw_rest
          exact hwv hw_rest
        refine ⟨fun h1 ↦ (huc h1).elim, ?_, ?_⟩
        · intro _ hwc; rw [hinc_w]; exact ih_end hvc (Or.inr (hwc.resolve_left hwu))
        · intro _ hwc; rw [hinc_w]; exact ih_mid hwv hwc

lemma isPath_dropUntil_of_not_dropUntil {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    {w₁ w₂ : V} (hw₁ : w₁ ∈ p.support) (hw₂ : w₂ ∈ p.support)
    (hne : w₁ ≠ w₂) (hnot : w₂ ∉ (p.dropUntil w₁ hw₁).support) :
    w₁ ∈ (p.dropUntil w₂ hw₂).support := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw₁ hw₂
    exact (hne (hw₁.trans hw₂.symm)).elim
  | @cons u v c h rest ih =>
    by_cases hu1 : u = w₁
    · subst hu1
      exfalso; apply hnot
      simp only [SimpleGraph.Walk.dropUntil, ↓reduceDIte]
      exact hw₂
    · by_cases hu2 : u = w₂
      · subst hu2
        simp only [SimpleGraph.Walk.dropUntil, ↓reduceDIte]
        exact hw₁
      · have hw₁' : w₁ ∈ rest.support := by
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw₁
          exact hw₁.resolve_left (Ne.symm hu1)
        have hw₂' : w₂ ∈ rest.support := by
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw₂
          exact hw₂.resolve_left (Ne.symm hu2)
        have hdrop1 : (SimpleGraph.Walk.cons h rest).dropUntil w₁ hw₁ =
            rest.dropUntil w₁ hw₁' := by
          simp only [SimpleGraph.Walk.dropUntil, hu1, ↓reduceDIte]
        have hdrop2 : (SimpleGraph.Walk.cons h rest).dropUntil w₂ hw₂ =
            rest.dropUntil w₂ hw₂' := by
          simp only [SimpleGraph.Walk.dropUntil, hu2, ↓reduceDIte]
        rw [hdrop1] at hnot
        rw [hdrop2]
        exact ih hp.of_cons hw₁' hw₂' hnot

lemma walk_dropUntil_start_support {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (ha : a ∈ p.support) :
    (p.dropUntil a ha).support = p.support := by
  cases p with
  | nil => rfl
  | cons h rest => simp only [SimpleGraph.Walk.dropUntil, ↓reduceDIte]

/-! ### 2. General-Position Vertices & Lane Offsets (`LaneSetup`) -/

private lemma exists_general_position_vertices {V₀ ι : Type*} [Fintype V₀] [DecidableEq V₀]
    [Finite ι] {G₀ : SimpleGraph V₀} {z₀ : V₀ → ℂ}
    (S : PlaneGraphRadialSkeleton G₀ z₀) (center : ι → V₀) :
    ∃ (ν : ι → ℂ) (Spts : V₀ → Finset ℂ),
      Function.Injective ν ∧
      (∀ i : ι, ‖ν i - z₀ (center i)‖ = S.r) ∧
      (∀ i : ι, ν i ∈ Spts (center i)) ∧
      (∀ w : V₀, InGeneralPosition (z₀ w) S.r (Spts w)) ∧
      (∀ e : { e : Sym2 V₀ // e ∈ G₀.edgeSet }, ∀ i : ι,
        ν i ≠ (S.poly e).L[0]'(by have := (S.poly e).length_ge; omega) ∧
        ν i ≠ (S.poly e).L[(S.poly e).L.length - 1]'(by have := (S.poly e).length_ge; omega)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let E₀ := { e : Sym2 V₀ // e ∈ G₀.edgeSet }
  let skelEnds : Set ℂ :=
    ⋃ e : E₀, { (S.poly e).L[0]'(by have := (S.poly e).length_ge; omega),
                (S.poly e).L[(S.poly e).L.length - 1]'(by have := (S.poly e).length_ge; omega) }
  have hskel_fin : skelEnds.Finite :=
    Set.finite_iUnion fun _ ↦ (Set.finite_singleton _).insert _
  let eqv := Fintype.equivFin ι
  have hrec : ∀ n : ℕ, ∃ (f : Fin n → ℂ) (Spts : V₀ → Finset ℂ),
      (∀ (k : Fin n) (hk : k.1 < Fintype.card ι),
        let i := eqv.symm ⟨k.1, hk⟩
        ‖f k - z₀ (center i)‖ = S.r ∧ f k ∈ Spts (center i) ∧ f k ∉ skelEnds) ∧
      (∀ (k₁ k₂ : Fin n) (h1 : k₁.1 < Fintype.card ι) (h2 : k₂.1 < Fintype.card ι),
        k₁ ≠ k₂ → f k₁ ≠ f k₂) ∧
      (∀ w : V₀, InGeneralPosition (z₀ w) S.r (Spts w)) := by
    intro n
    induction n with
    | zero =>
      exact ⟨Fin.elim0, fun _ ↦ ∅, fun k ↦ k.elim0, fun k ↦ k.elim0,
        fun w ↦ inGeneralPosition_empty _ _⟩
    | succ m ih =>
      obtain ⟨f, Spts, hf_prop, hf_inj, hSpts⟩ := ih
      by_cases hm : m < Fintype.card ι
      · let i₀ := eqv.symm ⟨m, hm⟩
        let w₀ := center i₀
        obtain ⟨p, hp_sph, hp_forb, _, hgp_new⟩ :=
          exists_general_position_ext S.r_pos (hSpts w₀) (sphere_infinite S.r_pos)
            Set.Subset.rfl (hskel_fin.union (Set.finite_range f))
        let f' : Fin (m + 1) → ℂ := Fin.snoc f p
        let Spts' : V₀ → Finset ℂ := Function.update Spts w₀ (insert p (Spts w₀))
        refine ⟨f', Spts', ?_, ?_, ?_⟩
        · intro k
          refine Fin.lastCases ?_ ?_ k
          · intro _
            simp only [f', Fin.snoc_last, Fin.val_last]
            refine ⟨hp_sph, ?_, fun h ↦ hp_forb (Or.inl h)⟩
            simp [Spts', w₀, i₀]
          · intro j hj
            simp only [f', Fin.snoc_castSucc, Fin.val_castSucc]
            obtain ⟨h1, h2, h3⟩ := hf_prop j (by omega)
            refine ⟨h1, ?_, h3⟩
            by_cases heq : center (eqv.symm ⟨j.1, by omega⟩) = w₀
            · simp only [Spts', heq, Function.update_self]
              exact Finset.mem_insert_of_mem (heq ▸ h2)
            · simp only [Spts', Function.update_of_ne heq]
              exact h2
        · intro k₁ k₂
          refine Fin.lastCases ?_ (fun j₁ ↦ ?_) k₁ <;> refine Fin.lastCases ?_ (fun j₂ ↦ ?_) k₂
          · intro _ _ hne; exact (hne rfl).elim
          · intro _ _ _
            simp only [f', Fin.snoc_last, Fin.snoc_castSucc]
            intro heq; exact hp_forb (Or.inr ⟨j₂, heq.symm⟩)
          · intro _ _ _
            simp only [f', Fin.snoc_last, Fin.snoc_castSucc]
            intro heq; exact hp_forb (Or.inr ⟨j₁, heq⟩)
          · intro h1 h2 hne
            simp only [f', Fin.snoc_castSucc]
            exact hf_inj j₁ j₂ (by omega) (by omega) (fun h ↦ hne (congrArg Fin.castSucc h))
        · intro w
          dsimp only [Spts', Function.update]
          split_ifs with heq
          · subst heq; exact hgp_new
          · exact hSpts w
      · refine ⟨Fin.snoc f 0, Spts, ?_, ?_, hSpts⟩
        · intro k
          refine Fin.lastCases (fun h ↦ (hm h).elim) (fun j hj ↦ ?_) k
          simpa [Fin.snoc_castSucc] using hf_prop j hj
        · intro k₁ k₂
          refine Fin.lastCases (fun h _ _ ↦ (hm h).elim) (fun j₁ ↦ ?_) k₁
          refine Fin.lastCases (fun _ h _ ↦ (hm h).elim) (fun j₂ h1' h2' hne' ↦ ?_) k₂
          simp only [Fin.snoc_castSucc]
          exact hf_inj j₁ j₂ h1' h2' (fun h ↦ hne' (congrArg Fin.castSucc h))
  obtain ⟨f, Spts, hf_prop, hf_inj, hSpts⟩ := hrec (Fintype.card ι)
  let ν : ι → ℂ := fun i ↦ f (eqv i)
  refine ⟨ν, Spts, ?_, ?_, ?_, hSpts, ?_⟩
  · intro i j hij
    by_contra hne
    exact hf_inj (eqv i) (eqv j) (eqv i).2 (eqv j).2 (eqv.injective.ne hne) hij
  · intro i; simpa [ν] using (hf_prop (eqv i) (eqv i).2).1
  · intro i; simpa [ν] using (hf_prop (eqv i) (eqv i).2).2.1
  · intro e i
    have hnot : ν i ∉ skelEnds := by simpa [ν] using (hf_prop (eqv i) (eqv i).2).2.2
    exact ⟨fun h ↦ hnot (Set.mem_iUnion.mpr ⟨e, Or.inl h⟩),
      fun h ↦ hnot (Set.mem_iUnion.mpr ⟨e, Or.inr h⟩)⟩

private lemma exists_general_position_lane_offsets {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]
    {G₀ : SimpleGraph V₀} {z₀ : V₀ → ℂ} (S : PlaneGraphRadialSkeleton G₀ z₀)
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ S.r / 4)
    (Spts₀ : V₀ → Finset ℂ) (hSpts₀ : ∀ w : V₀, InGeneralPosition (z₀ w) S.r (Spts₀ w))
    (cap : { e : Sym2 V₀ // e ∈ G₀.edgeSet } → ℕ) :
    ∃ (slotOff : ∀ e, Fin (cap e) → ℝ) (Spts : V₀ → Finset ℂ),
      (∀ e k, |slotOff e k| ≤ ε) ∧
      (∀ e, Function.Injective (slotOff e)) ∧
      (∀ w : V₀, Spts₀ w ⊆ Spts w) ∧
      (∀ w : V₀, InGeneralPosition (z₀ w) S.r (Spts w)) ∧
      (∀ e k, startCirclePt (S.poly e) (slotOff e k) ∈ Spts (S.src e) ∧
              endCirclePt (S.poly e) (slotOff e k) ∈ Spts (S.dst e)) := by
  classical
  let E₀ := { e : Sym2 V₀ // e ∈ G₀.edgeSet }
  let Slot := Σ e : E₀, Fin (cap e)
  let eqv := Fintype.equivFin Slot
  have hIoo_inf : (Set.Ioo (-ε) ε).Infinite := Set.Ioo_infinite (by linarith)
  have hrec : ∀ n : ℕ, ∃ (g : Fin n → ℝ) (Spts : V₀ → Finset ℂ),
      (∀ (m : Fin n) (hm : m.1 < Fintype.card Slot),
        let sl := eqv.symm ⟨m.1, hm⟩
        |g m| ≤ ε ∧
        startCirclePt (S.poly sl.1) (g m) ∈ Spts (S.src sl.1) ∧
        endCirclePt (S.poly sl.1) (g m) ∈ Spts (S.dst sl.1)) ∧
      (∀ (m₁ m₂ : Fin n) (h1 : m₁.1 < Fintype.card Slot) (h2 : m₂.1 < Fintype.card Slot),
        m₁ ≠ m₂ → g m₁ ≠ g m₂) ∧
      (∀ w : V₀, Spts₀ w ⊆ Spts w) ∧
      (∀ w : V₀, InGeneralPosition (z₀ w) S.r (Spts w)) := by
    intro n
    induction n with
    | zero =>
      exact ⟨Fin.elim0, Spts₀, fun m ↦ m.elim0, fun m ↦ m.elim0,
        fun _ ↦ Finset.Subset.rfl, hSpts₀⟩
    | succ k ih =>
      obtain ⟨g, Spts, hg_prop, hg_inj, hsub, hgp⟩ := ih
      by_cases hk : k < Fintype.card Slot
      · let sl := eqv.symm ⟨k, hk⟩
        let e := sl.1
        have hne_uv : S.src e ≠ S.dst e := (S.adj e).ne
        have hsph1 : ∀ s ∈ Set.Ioo (-ε) ε, ‖startCirclePt (S.poly e) s - z₀ (S.src e)‖ = S.r := by
          intro s hs
          exact startCirclePt_on_sphere S.r_pos (S.poly e)
            (le_trans (abs_le.mpr ⟨le_of_lt hs.1, le_of_lt hs.2⟩) (by linarith [S.r_pos]))
        have hsph2 : ∀ s ∈ Set.Ioo (-ε) ε, ‖endCirclePt (S.poly e) s - z₀ (S.dst e)‖ = S.r := by
          intro s hs
          exact endCirclePt_on_sphere S.r_pos (S.poly e)
            (le_trans (abs_le.mpr ⟨le_of_lt hs.1, le_of_lt hs.2⟩) (by linarith [S.r_pos]))
        obtain ⟨s, hsIoo, hs_new, _, _, hgp1, hgp2⟩ :=
          exists_general_position_pair_ext S.r_pos (hgp (S.src e)) (hgp (S.dst e))
            (startCirclePt_injective (S.poly e)) (endCirclePt_injective (S.poly e))
            hIoo_inf (Set.finite_range g) hsph1 hsph2
        let Spts1 : V₀ → Finset ℂ :=
          Function.update
            (Function.update Spts (S.src e) (insert (startCirclePt (S.poly e) s) (Spts (S.src e))))
            (S.dst e) (insert (endCirclePt (S.poly e) s) (Spts (S.dst e)))
        have hSpts1_sub : ∀ w : V₀, Spts w ⊆ Spts1 w := by
          intro w; dsimp only [Spts1, Function.update]
          split_ifs with h1 h2
          · subst h1; exact Finset.subset_insert _ _
          · subst h2; exact Finset.subset_insert _ _
          · exact Finset.Subset.rfl
        refine ⟨Fin.snoc g s, Spts1, ?_, ?_, fun w ↦ (hsub w).trans (hSpts1_sub w), ?_⟩
        · intro m
          refine Fin.lastCases ?_ ?_ m
          · intro _
            simp only [Fin.snoc_last, Fin.val_last]
            refine ⟨abs_le.mpr ⟨le_of_lt hsIoo.1, le_of_lt hsIoo.2⟩, ?_, ?_⟩
            · change startCirclePt (S.poly e) s ∈ Spts1 (S.src e)
              simp only [Spts1, Function.update_of_ne hne_uv, Function.update_self]
              exact Finset.mem_insert_self _ _
            · change endCirclePt (S.poly e) s ∈ Spts1 (S.dst e)
              simp only [Spts1, Function.update_self]
              exact Finset.mem_insert_self _ _
          · intro j hj
            simp only [Fin.snoc_castSucc, Fin.val_castSucc]
            obtain ⟨h1, h2, h3⟩ := hg_prop j (by omega)
            exact ⟨h1, hSpts1_sub _ h2, hSpts1_sub _ h3⟩
        · intro m₁ m₂
          refine Fin.lastCases ?_ (fun j₁ ↦ ?_) m₁ <;> refine Fin.lastCases ?_ (fun j₂ ↦ ?_) m₂
          · intro _ _ hne; exact (hne rfl).elim
          · intro _ _ _
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            intro heq; exact hs_new ⟨j₂, heq.symm⟩
          · intro _ _ _
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            intro heq; exact hs_new ⟨j₁, heq⟩
          · intro h1 h2 hne
            simp only [Fin.snoc_castSucc]
            exact hg_inj j₁ j₂ (by omega) (by omega) (fun h ↦ hne (congrArg Fin.castSucc h))
        · intro w; dsimp only [Spts1, Function.update]
          split_ifs with h1 h2
          · subst h1; exact hgp2
          · subst h2; exact hgp1
          · exact hgp w
      · refine ⟨Fin.snoc g 0, Spts, ?_, ?_, hsub, hgp⟩
        · intro m
          refine Fin.lastCases (fun h ↦ (hk h).elim) (fun j hj ↦ ?_) m
          simpa [Fin.snoc_castSucc] using hg_prop j hj
        · intro m₁ m₂
          refine Fin.lastCases (fun h _ _ ↦ (hk h).elim) (fun j₁ ↦ ?_) m₁
          refine Fin.lastCases (fun _ h _ ↦ (hk h).elim) (fun j₂ h1' h2' hne' ↦ ?_) m₂
          simp only [Fin.snoc_castSucc]
          exact hg_inj j₁ j₂ h1' h2' (fun h ↦ hne' (congrArg Fin.castSucc h))
  obtain ⟨g, Spts, hg_prop, hg_inj, hsub, hgp⟩ := hrec (Fintype.card Slot)
  let slotOff : ∀ e : E₀, Fin (cap e) → ℝ := fun e k ↦ g (eqv ⟨e, k⟩)
  refine ⟨slotOff, Spts, ?_, ?_, hsub, hgp, ?_⟩
  · intro e k; simpa [slotOff] using (hg_prop (eqv ⟨e, k⟩) (eqv ⟨e, k⟩).2).1
  · intro e k₁ k₂ heq
    by_contra hne
    have hne_sl : (⟨e, k₁⟩ : Slot) ≠ ⟨e, k₂⟩ := fun h ↦ hne (by cases h; rfl)
    exact hg_inj (eqv ⟨e, k₁⟩) (eqv ⟨e, k₂⟩) (eqv ⟨e, k₁⟩).2 (eqv ⟨e, k₂⟩).2
      (eqv.injective.ne hne_sl) heq
  · intro e k
    have h := (hg_prop (eqv ⟨e, k⟩) (eqv ⟨e, k⟩).2).2
    have hsym : eqv.symm ⟨(eqv ⟨e, k⟩).1, (eqv ⟨e, k⟩).2⟩ = ⟨e, k⟩ := by simp
    rw [hsym] at h
    exact h

/-- General-position vertex placement and tube-lane slots on a `PlaneGraphRadialSkeleton`. -/
structure LaneSetup {V₀ ι : Type*} [Fintype V₀] [DecidableEq V₀] [Fintype ι] [DecidableEq ι]
    {G₀ : SimpleGraph V₀} [DecidableRel G₀.Adj] {z₀ : V₀ → ℂ}
    (S : PlaneGraphRadialSkeleton G₀ z₀) (center : ι → V₀)
    (G : SimpleGraph ι) [DecidableRel G.Adj]
    (π : ∀ ⦃i j : ι⦄, G.Adj i j → G₀.Path (center i) (center j)) where
  /-- Canonical orientation of each undirected edge of `G`. -/
  gOr : { e : Sym2 ι // e ∈ G.edgeSet } → ι × ι
  gAdj : ∀ e, G.Adj (gOr e).1 (gOr e).2
  gEq : ∀ e, s((gOr e).1, (gOr e).2) = e.1
  /-- General-position vertex placement on the vertex circles `sphere (z₀ (center i)) S.r`. -/
  ν : ι → ℂ
  ν_inj : Function.Injective ν
  ν_sph : ∀ i, ‖ν i - z₀ (center i)‖ = S.r
  /-- General-position finite point set on each vertex circle containing all `ν i` and lane ends. -/
  Spts : V₀ → Finset ℂ
  ν_mem_Spts : ∀ i, ν i ∈ Spts (center i)
  Spts_gp : ∀ w, InGeneralPosition (z₀ w) S.r (Spts w)
  /-- Uniform safe offset width `ε > 0`. -/
  ε : ℝ
  ε_pos : 0 < ε
  ε_le : ε ≤ S.r / 4
  lane_inj : ∀ (d : { e : Sym2 V₀ // e ∈ G₀.edgeSet }) (s : ℝ), |s| ≤ ε →
    Function.Injective (offsetLanePath (S.poly d) s)
  lane_avoid_ν : ∀ (d : { e : Sym2 V₀ // e ∈ G₀.edgeSet }) (s : ℝ), |s| ≤ ε →
    ∀ i : ι, ν i ∉ Set.range (offsetLanePath (S.poly d) s)
  lane_outside : ∀ (d : { e : Sym2 V₀ // e ∈ G₀.edgeSet }) (s : ℝ), |s| ≤ ε →
    ∀ t ∈ Set.Ioo (0 : I) 1, ∀ w : V₀, S.r < ‖offsetLanePath (S.poly d) s t - z₀ w‖
  lane_disj : ∀ (d₁ d₂ : { e : Sym2 V₀ // e ∈ G₀.edgeSet }) (s₁ s₂ : ℝ),
    |s₁| ≤ ε → |s₂| ≤ ε → (d₁ ≠ d₂ ∨ s₁ ≠ s₂) →
    Disjoint (Set.range (offsetLanePath (S.poly d₁) s₁))
      (Set.range (offsetLanePath (S.poly d₂) s₂))
  /-- Per-edge lane offset slots for the paths using each host edge `d`. -/
  slotOff : ∀ d : { e : Sym2 V₀ // e ∈ G₀.edgeSet },
    Fin (Fintype.card { e : { e : Sym2 ι // e ∈ G.edgeSet } //
      d.1 ∈ (π (gAdj e)).1.edges }) → ℝ
  slot_le : ∀ d k, |slotOff d k| ≤ ε
  slot_inj : ∀ d, Function.Injective (slotOff d)
  slot_mem : ∀ d k,
    startCirclePt (S.poly d) (slotOff d k) ∈ Spts (S.src d) ∧
    endCirclePt (S.poly d) (slotOff d k) ∈ Spts (S.dst d)

/-- Construct a `LaneSetup` for any `PlaneGraphRadialSkeleton` and family of paths `π`. -/
theorem exists_laneSetup {V₀ ι : Type*} [Fintype V₀] [DecidableEq V₀] [Fintype ι] [DecidableEq ι]
    {G₀ : SimpleGraph V₀} [DecidableRel G₀.Adj] {z₀ : V₀ → ℂ}
    (S : PlaneGraphRadialSkeleton G₀ z₀) (center : ι → V₀)
    (G : SimpleGraph ι) [DecidableRel G.Adj]
    (π : ∀ ⦃i j : ι⦄, G.Adj i j → G₀.Path (center i) (center j)) :
    Nonempty (LaneSetup S center G π) := by
  classical
  let E₀ := { e : Sym2 V₀ // e ∈ G₀.edgeSet }
  let EG := { e : Sym2 ι // e ∈ G.edgeSet }
  have hG_or : ∀ e : EG, ∃ p : ι × ι, G.Adj p.1 p.2 ∧ s(p.1, p.2) = e.1 := by
    intro ⟨e, he⟩; induction e using Sym2.ind with | _ i j => exact ⟨(i, j), he, rfl⟩
  choose gOr gAdj gEq using hG_or
  obtain ⟨ν, Spts₀, hν_inj, hν_sph, hν_mem, hSpts₀, hν_avoid⟩ :=
    exists_general_position_vertices S center
  let Vpts : Finset ℂ := Finset.univ.image ν
  have hVpts_sph : ∀ p ∈ Vpts, ∃ w : V₀, ‖p - z₀ w‖ = S.r := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; exact ⟨center i, hν_sph i⟩
  have hVpts_avoid : ∀ d : E₀,
      (S.poly d).L[0]'(by have := (S.poly d).length_ge; omega) ∉ Vpts ∧
      (S.poly d).L[(S.poly d).L.length - 1]'(by have := (S.poly d).length_ge; omega) ∉ Vpts := by
    intro d
    constructor <;> (rintro hp; rcases Finset.mem_image.mp hp with ⟨i, _, hi⟩)
    · exact (hν_avoid d i).1 hi
    · exact (hν_avoid d i).2 hi
  obtain ⟨ε, hε_pos, hε_r4, hlane_inj, hlane_avoid, hlane_out, hlane_disj⟩ :=
    exists_tube_width_avoiding S Vpts hVpts_sph hVpts_avoid
  let cap : E₀ → ℕ := fun d ↦ Fintype.card { e : EG // d.1 ∈ (π (gAdj e)).1.edges }
  obtain ⟨slotOff, Spts, hslot_le, hslot_inj, hSpts_sub, hSpts_gp, hslot_mem⟩ :=
    exists_general_position_lane_offsets S hε_pos hε_r4 Spts₀ hSpts₀ cap
  refine ⟨⟨gOr, gAdj, gEq, ν, hν_inj, hν_sph, Spts, fun i ↦ hSpts_sub _ (hν_mem i),
    hSpts_gp, ε, hε_pos, hε_r4, hlane_inj,
    fun d s hs i ↦ hlane_avoid d s hs (ν i) (Finset.mem_image_of_mem ν (Finset.mem_univ i)),
    hlane_out, hlane_disj, slotOff, hslot_le, hslot_inj, hslot_mem⟩⟩

/-! ### 3. Lane Assignments, Chord-Endpoint Sets, and Crossing Scores -/

namespace LaneSetup

section Defs

variable {V₀ ι : Type*} [Fintype V₀] [DecidableEq V₀] [Fintype ι] [DecidableEq ι]
variable {G₀ : SimpleGraph V₀} [DecidableRel G₀.Adj] {z₀ : V₀ → ℂ}
variable {S : PlaneGraphRadialSkeleton G₀ z₀} {center : ι → V₀}
variable {G : SimpleGraph ι} [DecidableRel G.Adj]
variable {π : ∀ ⦃i j : ι⦄, G.Adj i j → G₀.Path (center i) (center j)}
variable (L : LaneSetup S center G π)

/-- First endpoint of the canonical orientation `L.gOr e` of a graph edge `e`. -/
abbrev gSrc (e : { e : Sym2 ι // e ∈ G.edgeSet }) : ι := (L.gOr e).1
/-- Second endpoint of the canonical orientation `L.gOr e` of a graph edge `e`. -/
abbrev gDst (e : { e : Sym2 ι // e ∈ G.edgeSet }) : ι := (L.gOr e).2
/-- Canonical host-graph path assigned to a graph edge `e`. -/
abbrev πE (e : { e : Sym2 ι // e ∈ G.edgeSet }) :
    G₀.Path (center (L.gSrc e)) (center (L.gDst e)) := π (L.gAdj e)

/-- The subtype of graph edges whose host-graph path traverses host edge `d`. -/
abbrev Users (d : { e : Sym2 V₀ // e ∈ G₀.edgeSet }) :=
  { e : { e : Sym2 ι // e ∈ G.edgeSet } // d.1 ∈ (L.πE e).1.edges }

/-- A lane assignment ordering the users of every host edge `d` into distinct slots. -/
abbrev Assign := ∀ d : { e : Sym2 V₀ // e ∈ G₀.edgeSet },
  L.Users d ≃ Fin (Fintype.card (L.Users d))

/-- Signed perpendicular offset assigned to user `u` along host edge `d` under `ρ`. -/
@[expose] def laneOff (ρ : L.Assign) (d : { e : Sym2 V₀ // e ∈ G₀.edgeSet }) (u : L.Users d) : ℝ :=
  L.slotOff d (ρ d u)

/-- Collar-circle endpoint where user `u`'s offset lane along host edge `d` meets vertex `w`. -/
@[expose] noncomputable def edgeEndPt (ρ : L.Assign) (d : { e : Sym2 V₀ // e ∈ G₀.edgeSet })
    (u : L.Users d) (w : V₀) : ℂ :=
  if w = S.src d then startCirclePt (S.poly d) (L.laneOff ρ d u)
  else endCirclePt (S.poly d) (L.laneOff ρ d u)

lemma edgeEndPt_of_eq_src (ρ : L.Assign) (d : { e : Sym2 V₀ // e ∈ G₀.edgeSet })
    (u : L.Users d) {w : V₀} (hw : w = S.src d) :
    L.edgeEndPt ρ d u w = startCirclePt (S.poly d) (L.laneOff ρ d u) := by
  simp [edgeEndPt, hw]

lemma edgeEndPt_of_ne_src (ρ : L.Assign) (d : { e : Sym2 V₀ // e ∈ G₀.edgeSet })
    (u : L.Users d) {w : V₀} (hw : w ≠ S.src d) :
    L.edgeEndPt ρ d u w = endCirclePt (S.poly d) (L.laneOff ρ d u) := by
  simp [edgeEndPt, hw]

lemma edgeEndPt_sph (ρ : L.Assign) (d : { e : Sym2 V₀ // e ∈ G₀.edgeSet })
    (u : L.Users d) {w : V₀} (hw : w ∈ d.1) :
    ‖L.edgeEndPt ρ d u w - z₀ w‖ = S.r := by
  dsimp only [edgeEndPt]
  rw [← S.edge_eq d, Sym2.mem_iff] at hw
  have hle : |L.laneOff ρ d u| ≤ S.r := (L.slot_le d (ρ d u)).trans (by linarith [L.ε_le, S.r_pos])
  split_ifs with h1
  · subst h1; exact startCirclePt_on_sphere S.r_pos (S.poly d) hle
  · rcases hw with rfl | rfl
    · exact (h1 rfl).elim
    · exact endCirclePt_on_sphere S.r_pos (S.poly d) hle

lemma edgeEndPt_mem_Spts (ρ : L.Assign) (d : { e : Sym2 V₀ // e ∈ G₀.edgeSet })
    (u : L.Users d) {w : V₀} (hw : w ∈ d.1) :
    L.edgeEndPt ρ d u w ∈ L.Spts w := by
  dsimp only [edgeEndPt]
  rw [← S.edge_eq d, Sym2.mem_iff] at hw
  split_ifs with h1
  · subst h1; exact (L.slot_mem d (ρ d u)).1
  · rcases hw with rfl | rfl
    · exact (h1 rfl).elim
    · exact (L.slot_mem d (ρ d u)).2

lemma edgeEndPt_mem_range (ρ : L.Assign) (d : { e : Sym2 V₀ // e ∈ G₀.edgeSet })
    (u : L.Users d) {w : V₀} (_hw : w ∈ d.1) :
    L.edgeEndPt ρ d u w ∈ Set.range (offsetLanePath (S.poly d) (L.laneOff ρ d u)) := by
  dsimp only [edgeEndPt]
  split_ifs with h1
  · exact ⟨0, (offsetLanePath (S.poly d) (L.laneOff ρ d u)).source⟩
  · exact ⟨1, (offsetLanePath (S.poly d) (L.laneOff ρ d u)).target⟩

lemma edgeEndPt_ne_ν (ρ : L.Assign) (d : { e : Sym2 V₀ // e ∈ G₀.edgeSet })
    (u : L.Users d) {w : V₀} (hw : w ∈ d.1) (i : ι) :
    L.edgeEndPt ρ d u w ≠ L.ν i := by
  intro heq
  have h1 := L.edgeEndPt_mem_range ρ d u hw
  rw [heq] at h1
  exact L.lane_avoid_ν d (L.laneOff ρ d u) (L.slot_le d _) i h1

lemma edgeEndPt_inj (ρ : L.Assign) {d₁ d₂ : { e : Sym2 V₀ // e ∈ G₀.edgeSet }}
    {u₁ : L.Users d₁} {u₂ : L.Users d₂} {w₁ w₂ : V₀} (hw₁ : w₁ ∈ d₁.1) (hw₂ : w₂ ∈ d₂.1)
    (heq : L.edgeEndPt ρ d₁ u₁ w₁ = L.edgeEndPt ρ d₂ u₂ w₂) :
    d₁ = d₂ ∧ HEq u₁ u₂ := by
  have h1 := L.edgeEndPt_mem_range ρ d₁ u₁ hw₁
  have h2 := L.edgeEndPt_mem_range ρ d₂ u₂ hw₂
  by_cases hd : d₁ = d₂
  · subst hd
    have hs : L.laneOff ρ d₁ u₁ = L.laneOff ρ d₁ u₂ := by
      by_contra hsne
      exact Set.disjoint_left.mp
        (L.lane_disj d₁ d₁ _ _ (L.slot_le d₁ _) (L.slot_le d₁ _) (Or.inr hsne)) h1 (heq ▸ h2)
    have hu : u₁ = u₂ := (ρ d₁).injective (L.slot_inj d₁ hs)
    exact ⟨rfl, hu ▸ HEq.rfl⟩
  · exfalso
    exact Set.disjoint_left.mp
      (L.lane_disj d₁ d₂ _ _ (L.slot_le d₁ _) (L.slot_le d₂ _) (Or.inl hd)) h1 (heq ▸ h2)

/-- The unordered set of circle endpoints of path `πE e` on `sphere (z₀ w) S.r`. -/
noncomputable def chordEndSet (ρ : L.Assign) (w : V₀)
    (e : { e : Sym2 ι // e ∈ G.edgeSet }) : Finset ℂ :=
  let _ : DecidableEq ℂ := Classical.decEq ℂ
  (if w = center (L.gSrc e) then {L.ν (L.gSrc e)} else ∅) ∪
  (if w = center (L.gDst e) then {L.ν (L.gDst e)} else ∅) ∪
  (Finset.univ.filter (fun d : { e : Sym2 V₀ // e ∈ G₀.edgeSet } ↦
      d.1 ∈ (L.πE e).1.edges ∧ w ∈ d.1)).attach.image
    (fun d ↦ L.edgeEndPt ρ d.1 ⟨e, (Finset.mem_filter.mp d.2).2.1⟩ w)

lemma mem_chordEndSet (ρ : L.Assign) (w : V₀)
    (e : { e : Sym2 ι // e ∈ G.edgeSet }) (p : ℂ) :
    p ∈ L.chordEndSet ρ w e ↔
      (w = center (L.gSrc e) ∧ p = L.ν (L.gSrc e)) ∨
      (w = center (L.gDst e) ∧ p = L.ν (L.gDst e)) ∨
      ∃ (d : { e : Sym2 V₀ // e ∈ G₀.edgeSet }) (hd : d.1 ∈ (L.πE e).1.edges),
        w ∈ d.1 ∧ p = L.edgeEndPt ρ d ⟨e, hd⟩ w := by
  classical
  simp only [chordEndSet, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and]
  constructor
  · rintro ((h1 | h2) | ⟨⟨d, hd⟩, rfl⟩)
    · split_ifs at h1 with hw
      · exact Or.inl ⟨hw, Finset.mem_singleton.mp h1⟩
      · exact (Finset.notMem_empty _ h1).elim
    · split_ifs at h2 with hw
      · exact Or.inr (Or.inl ⟨hw, Finset.mem_singleton.mp h2⟩)
      · exact (Finset.notMem_empty _ h2).elim
    · obtain ⟨hd1, hd2⟩ := (Finset.mem_filter.mp hd).2
      exact Or.inr (Or.inr ⟨d, hd1, hd2, rfl⟩)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨d, hd1, hd2, rfl⟩)
    · left; left; simp [h1, h2]
    · left; right; simp [h1, h2]
    · right
      exact ⟨⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd1, hd2⟩⟩, rfl⟩

lemma chordEndSet_subset_Spts (ρ : L.Assign) (w : V₀)
    (e : { e : Sym2 ι // e ∈ G.edgeSet }) :
    L.chordEndSet ρ w e ⊆ L.Spts w := by
  intro p hp
  rw [L.mem_chordEndSet] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨d, _, hwd, rfl⟩
  · exact L.ν_mem_Spts (L.gSrc e)
  · exact L.ν_mem_Spts (L.gDst e)
  · exact L.edgeEndPt_mem_Spts ρ d _ hwd

lemma chordEndSet_card (ρ : L.Assign) (w : V₀)
    (e : { e : Sym2 ι // e ∈ G.edgeSet }) (hw : w ∈ (L.πE e).1.support) :
    (L.chordEndSet ρ w e).card = 2 := by
  classical
  have hdeg := walk_edges_incident_of_isPath (L.πE e).1 (L.πE e).2 w hw
  let E₀ := { e : Sym2 V₀ // e ∈ G₀.edgeSet }
  let incSym := (L.πE e).1.edges.toFinset.filter (fun s ↦ w ∈ s)
  let incE : Finset E₀ := Finset.univ.filter (fun d : E₀ ↦ d.1 ∈ (L.πE e).1.edges ∧ w ∈ d.1)
  have hcard_inc : incE.card = incSym.card := by
    refine Finset.card_bij (fun d _ ↦ d.1) ?_ ?_ ?_
    · intro d hd
      obtain ⟨hd1, hd2⟩ := (Finset.mem_filter.mp hd).2
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hd1, hd2⟩
    · intro d₁ _ d₂ _ h; exact Subtype.ext h
    · intro s hs
      obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hs
      have hs_ed : s ∈ G₀.edgeSet := (L.πE e).1.edges_subset_edgeSet (List.mem_toFinset.mp hs1)
      exact ⟨⟨s, hs_ed⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mp hs1, hs2⟩,
        rfl⟩
  let imgE := incE.attach.image
    (fun d ↦ L.edgeEndPt ρ d.1 ⟨e, (Finset.mem_filter.mp d.2).2.1⟩ w)
  have hcard_img : imgE.card = incE.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ heq
      have hw1 := (Finset.mem_filter.mp hd₁).2.2
      have hw2 := (Finset.mem_filter.mp hd₂).2.2
      exact Subtype.ext (L.edgeEndPt_inj ρ hw1 hw2 heq).1
  have hdisj_img : ∀ i : ι, Disjoint ({L.ν i} : Finset ℂ) imgE := by
    intro i; rw [Finset.disjoint_singleton_left]
    intro hm; rcases Finset.mem_image.mp hm with ⟨⟨d, hd⟩, _, heq⟩
    exact L.edgeEndPt_ne_ν ρ d _ (Finset.mem_filter.mp hd).2.2 i heq
  have hne_nu : L.ν (L.gSrc e) ≠ L.ν (L.gDst e) := L.ν_inj.ne (L.gAdj e).ne
  have hce_eq : L.chordEndSet ρ w e =
      (if w = center (L.gSrc e) then {L.ν (L.gSrc e)} else ∅) ∪
      (if w = center (L.gDst e) then {L.ν (L.gDst e)} else ∅) ∪ imgE := rfl
  rw [hce_eq]
  by_cases hcen : center (L.gSrc e) = center (L.gDst e)
  · have hw_eq : w = center (L.gSrc e) := by
      have hsupp_eq : ∀ {a b : V₀} (p : G₀.Walk a b), p.IsPath → a = b → p.support = [a] := by
        intro a b p hp hab
        cases p with
        | nil => rfl
        | @cons u v c h' rest =>
          have hnd := hp.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact (hnd.1 (hab ▸ rest.end_mem_support)).elim
      have hnil_supp := hsupp_eq (L.πE e).1 (L.πE e).2 hcen
      rw [hnil_supp, List.mem_singleton] at hw; exact hw
    have hinc0 : incSym = ∅ := hdeg.1 hcen
    have himg0 : imgE = ∅ := Finset.card_eq_zero.mp (by rw [hcard_img, hcard_inc, hinc0]; simp)
    simp only [hw_eq, hcen, ↓reduceIte, himg0, Finset.union_empty]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr hne_nu),
      Finset.card_singleton, Finset.card_singleton]
  · by_cases hws : w = center (L.gSrc e)
    · have hwd : w ≠ center (L.gDst e) := fun h ↦ hcen (hws.symm.trans h)
      simp only [hws, hcen, ↓reduceIte, Finset.union_empty]
      rw [Finset.card_union_of_disjoint (hdisj_img (L.gSrc e)),
        Finset.card_singleton, hcard_img, hcard_inc, hdeg.2.1 hcen (Or.inl hws)]
    · by_cases hwd : w = center (L.gDst e)
      · have hne' : center (L.gDst e) ≠ center (L.gSrc e) := Ne.symm hcen
        simp only [hwd, hne', ↓reduceIte, Finset.empty_union]
        rw [Finset.card_union_of_disjoint (hdisj_img (L.gDst e)),
          Finset.card_singleton, hcard_img, hcard_inc, hdeg.2.1 hcen (Or.inr hwd)]
      · simp only [hws, hwd, ↓reduceIte, Finset.empty_union]
        rw [hcard_img, hcard_inc, hdeg.2.2 hws hwd]

lemma exists_chord_pair (ρ : L.Assign) (w : V₀)
    (e : { e : Sym2 ι // e ∈ G.edgeSet }) (hw : w ∈ (L.πE e).1.support) :
    ∃ a b, a ≠ b ∧ L.chordEndSet ρ w e = {a, b} :=
  Finset.card_eq_two.mp (L.chordEndSet_card ρ w e hw)

/-- Canonical open straight chord of edge `e` inside `ball (z₀ w) S.r`. -/
noncomputable def openChord (ρ : L.Assign) (w : V₀)
    (e : { e : Sym2 ι // e ∈ G.edgeSet }) : Set ℂ :=
  @dite (Set ℂ) (∃ a b, a ≠ b ∧ L.chordEndSet ρ w e = {a, b}) (Classical.propDecidable _)
    (fun h ↦ openSegSet h.choose h.choose_spec.choose) (fun _ ↦ ∅)

lemma openChord_eq (ρ : L.Assign) (w : V₀)
    (e : { e : Sym2 ι // e ∈ G.edgeSet }) {a b : ℂ} (hab : a ≠ b)
    (heq : L.chordEndSet ρ w e = {a, b}) :
    L.openChord ρ w e = openSegSet a b := by
  classical
  have hex : ∃ a' b', a' ≠ b' ∧ L.chordEndSet ρ w e = {a', b'} := ⟨a, b, hab, heq⟩
  dsimp only [openChord]; simp only [hex, ↓reduceDIte]
  set x := hex.choose
  set y := hex.choose_spec.choose
  have hxy : x ≠ y := hex.choose_spec.choose_spec.1
  have hpair : ({a, b} : Finset ℂ) = {x, y} :=
    heq.symm.trans hex.choose_spec.choose_spec.2
  have h1 : x ∈ ({a, b} : Finset ℂ) := hpair ▸ Finset.mem_insert_self _ _
  have h2 : y ∈ ({a, b} : Finset ℂ) :=
    hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with ha | hb <;> rcases h2 with ha' | hb'
  · exact (hxy (ha.trans ha'.symm)).elim
  · change openSegSet x y = openSegSet a b; rw [ha, hb']
  · change openSegSet x y = openSegSet a b; rw [hb, ha', openSegSet_symm]
  · exact (hxy (hb.trans hb'.symm)).elim

lemma openChord_congr {ρ₁ ρ₂ : L.Assign} {w₁ w₂ : V₀}
    {e₁ e₂ : { e : Sym2 ι // e ∈ G.edgeSet }}
    (h : L.chordEndSet ρ₁ w₁ e₁ = L.chordEndSet ρ₂ w₂ e₂) :
    L.openChord ρ₁ w₁ e₁ = L.openChord ρ₂ w₂ e₂ := by
  classical
  by_cases hex : ∃ a b, a ≠ b ∧ L.chordEndSet ρ₁ w₁ e₁ = {a, b}
  · obtain ⟨a, b, hab, h1⟩ := hex
    rw [L.openChord_eq ρ₁ w₁ e₁ hab h1, L.openChord_eq ρ₂ w₂ e₂ hab (h.symm.trans h1)]
  · have hex2 : ¬ ∃ a b, a ≠ b ∧ L.chordEndSet ρ₂ w₂ e₂ = {a, b} := by
      rintro ⟨a, b, hab, h2⟩; exact hex ⟨a, b, hab, h.trans h2⟩
    dsimp only [openChord]
    simp only [hex, hex2, ↓reduceDIte]

/-- Predicate: distinct edges `e₁, e₂` cross inside vertex ball `ball (z₀ w) S.r`. -/
@[expose] def ChordsCross (ρ : L.Assign) (w : V₀)
    (e₁ e₂ : { e : Sym2 ι // e ∈ G.edgeSet }) : Prop :=
  e₁ ≠ e₂ ∧ w ∈ (L.πE e₁).1.support ∧ w ∈ (L.πE e₂).1.support ∧
    (L.openChord ρ w e₁ ∩ L.openChord ρ w e₂).Nonempty

/-- Number of ordered pairs of distinct graph edges whose chords cross inside `w`'s collar. -/
noncomputable def vtxScore (ρ : L.Assign) (w : V₀) : ℕ :=
  ∑ e₁ : { e : Sym2 ι // e ∈ G.edgeSet }, ∑ e₂ : { e : Sym2 ι // e ∈ G.edgeSet },
    @ite ℕ (L.ChordsCross ρ w e₁ e₂) (Classical.propDecidable _) 1 0

/-- Total chord-crossing potential summed across all host-graph vertices `w : V₀`. -/
noncomputable def totalScore (ρ : L.Assign) : ℕ :=
  ∑ w : V₀, L.vtxScore ρ w

/-! ### 4. Subpath Lane-Swapping Analysis -/

/-- Swap the lanes of `e₁` and `e₂` along all edges of a subpath `P`. -/
def swapAssign (ρ : L.Assign) {e₁ e₂ : { e : Sym2 ι // e ∈ G.edgeSet }}
    {w₁ w₂ : V₀} (P : G₀.Walk w₁ w₂)
    (hP1 : ∀ s ∈ P.edges, s ∈ (L.πE e₁).1.edges)
    (hP2 : ∀ s ∈ P.edges, s ∈ (L.πE e₂).1.edges) : L.Assign :=
  fun d ↦
    if hd : d.1 ∈ P.edges then
      (Equiv.swap (⟨e₁, hP1 d.1 hd⟩ : L.Users d) (⟨e₂, hP2 d.1 hd⟩ : L.Users d)).trans (ρ d)
    else ρ d

private lemma edgeEndPt_swapAssign (ρ : L.Assign) {e₁ e₂ : { e : Sym2 ι // e ∈ G.edgeSet }}
    {w₁ w₂ : V₀} (P : G₀.Walk w₁ w₂)
    (hP1 : ∀ s ∈ P.edges, s ∈ (L.πE e₁).1.edges)
    (hP2 : ∀ s ∈ P.edges, s ∈ (L.πE e₂).1.edges)
    (d : { e : Sym2 V₀ // e ∈ G₀.edgeSet }) (u : L.Users d) (w : V₀) :
    L.edgeEndPt (L.swapAssign ρ P hP1 hP2) d u w =
      if hd : d.1 ∈ P.edges then
        if u.1 = e₁ then L.edgeEndPt ρ d ⟨e₂, hP2 d.1 hd⟩ w
        else if u.1 = e₂ then L.edgeEndPt ρ d ⟨e₁, hP1 d.1 hd⟩ w
        else L.edgeEndPt ρ d u w
      else L.edgeEndPt ρ d u w := by
  dsimp only [edgeEndPt, laneOff, swapAssign]
  by_cases hd : d.1 ∈ P.edges
  · simp only [hd, ↓reduceDIte]
    by_cases h1 : u.1 = e₁
    · have hu : u = ⟨e₁, hP1 d.1 hd⟩ := Subtype.ext h1
      subst hu; simp only [↓reduceIte, Equiv.trans_apply, Equiv.swap_apply_left]
    · by_cases h2 : u.1 = e₂
      · have hu : u = ⟨e₂, hP2 d.1 hd⟩ := Subtype.ext h2
        subst hu; simp only [h1, ↓reduceIte, Equiv.trans_apply, Equiv.swap_apply_right]
      · have hne1 : u ≠ ⟨e₁, hP1 d.1 hd⟩ := fun h ↦ h1 (congrArg Subtype.val h)
        have hne2 : u ≠ ⟨e₂, hP2 d.1 hd⟩ := fun h ↦ h2 (congrArg Subtype.val h)
        simp only [h1, h2, ↓reduceIte, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  · simp only [hd, ↓reduceDIte]

private lemma chordEndSet_swap_third (ρ : L.Assign) {e₁ e₂ : { e : Sym2 ι // e ∈ G.edgeSet }}
    {w₁ w₂ : V₀} (P : G₀.Walk w₁ w₂)
    (hP1 : ∀ s ∈ P.edges, s ∈ (L.πE e₁).1.edges)
    (hP2 : ∀ s ∈ P.edges, s ∈ (L.πE e₂).1.edges)
    (w : V₀) (e : { e : Sym2 ι // e ∈ G.edgeSet }) (h1 : e ≠ e₁) (h2 : e ≠ e₂) :
    L.chordEndSet (L.swapAssign ρ P hP1 hP2) w e = L.chordEndSet ρ w e := by
  ext p; simp only [L.mem_chordEndSet]
  have hconv : ∀ (d : { e : Sym2 V₀ // e ∈ G₀.edgeSet }) (hd : d.1 ∈ (L.πE e).1.edges),
      L.edgeEndPt (L.swapAssign ρ P hP1 hP2) d ⟨e, hd⟩ w = L.edgeEndPt ρ d ⟨e, hd⟩ w := by
    intro d hd; rw [L.edgeEndPt_swapAssign]
    by_cases hdP : d.1 ∈ P.edges
    · simp only [hdP, h1, h2, ↓reduceDIte, ↓reduceIte]
    · simp only [hdP, ↓reduceDIte]
  simp only [hconv]

private lemma vtxScore_eq_of_swap (ρ₁ ρ₂ : L.Assign) (e₁ e₂ : { e : Sym2 ι // e ∈ G.edgeSet })
    (w : V₀)
    (hsw : ∀ e, L.openChord ρ₁ w e = L.openChord ρ₂ w (Equiv.swap e₁ e₂ e))
    (hsupp : w ∈ (L.πE e₁).1.support ↔ w ∈ (L.πE e₂).1.support) :
    L.vtxScore ρ₁ w = L.vtxScore ρ₂ w := by
  classical
  let τ := Equiv.swap e₁ e₂
  have hτ1 : τ e₁ = e₂ := Equiv.swap_apply_left e₁ e₂
  have hτ2 : τ e₂ = e₁ := Equiv.swap_apply_right e₁ e₂
  have hcr_iff : ∀ a b, L.ChordsCross ρ₁ w a b ↔ L.ChordsCross ρ₂ w (τ a) (τ b) := by
    intro a b; dsimp only [ChordsCross]
    rw [hsw a, hsw b, τ.injective.ne_iff]
    have hma : w ∈ (L.πE a).1.support ↔ w ∈ (L.πE (τ a)).1.support := by
      by_cases ha1 : a = e₁
      · rw [ha1, hτ1]; exact hsupp
      · by_cases ha2 : a = e₂
        · rw [ha2, hτ2]; exact hsupp.symm
        · have hτa : τ a = a := Equiv.swap_apply_of_ne_of_ne ha1 ha2
          rw [hτa]
    have hmb : w ∈ (L.πE b).1.support ↔ w ∈ (L.πE (τ b)).1.support := by
      by_cases hb1 : b = e₁
      · rw [hb1, hτ1]; exact hsupp
      · by_cases hb2 : b = e₂
        · rw [hb2, hτ2]; exact hsupp.symm
        · have hτb : τ b = b := Equiv.swap_apply_of_ne_of_ne hb1 hb2
          rw [hτb]
    rw [hma, hmb]
  dsimp only [vtxScore]
  simp only [hcr_iff]
  rw [Fintype.sum_equiv τ _ (fun a ↦ ∑ b, if L.ChordsCross ρ₂ w a (τ b) then 1 else 0)
    (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact Fintype.sum_equiv τ _ (fun b ↦ if L.ChordsCross ρ₂ w a b then 1 else 0) (fun _ ↦ rfl)

private lemma swap_endpoint_struct (ρ : L.Assign) {e₁ e₂ : { e : Sym2 ι // e ∈ G.edgeSet }}
    (he12 : e₁ ≠ e₂) {w₁ w₂ : V₀} (hw12 : w₁ ≠ w₂)
    (P : G₀.Walk w₁ w₂) (hP_path : P.IsPath)
    (hP1 : ∀ s ∈ P.edges, s ∈ (L.πE e₁).1.edges)
    (hP2 : ∀ s ∈ P.edges, s ∈ (L.πE e₂).1.edges)
    {w : V₀} (hww : w = w₁ ∨ w = w₂) :
    let ρ' := L.swapAssign ρ P hP1 hP2
    ∃ (d_w : { e : Sym2 V₀ // e ∈ G₀.edgeSet }) (hdP : d_w.1 ∈ P.edges) (_hwd : w ∈ d_w.1),
      ∃ b₁ b₂ : ℂ,
        let a₁ := L.edgeEndPt ρ d_w ⟨e₁, hP1 d_w.1 hdP⟩ w
        let a₂ := L.edgeEndPt ρ d_w ⟨e₂, hP2 d_w.1 hdP⟩ w
        a₁ ≠ b₁ ∧ a₂ ≠ b₂ ∧ a₁ ≠ a₂ ∧
        a₁ ∉ L.chordEndSet ρ w e₂ ∧ a₂ ∉ L.chordEndSet ρ w e₁ ∧
        L.chordEndSet ρ w e₁ = {a₁, b₁} ∧ L.chordEndSet ρ w e₂ = {a₂, b₂} ∧
        L.chordEndSet ρ' w e₁ = {a₂, b₁} ∧ L.chordEndSet ρ' w e₂ = {a₁, b₂} ∧
        (∀ e, e ≠ e₁ → e ≠ e₂ → a₁ ∉ L.chordEndSet ρ w e ∧ a₂ ∉ L.chordEndSet ρ w e) := by
  classical
  let ρ' := L.swapAssign ρ P hP1 hP2
  have hwP : w ∈ P.support := by
    rcases hww with rfl | rfl
    · exact P.start_mem_support
    · exact P.end_mem_support
  have hinc1 : (P.edges.toFinset.filter (fun s ↦ w ∈ s)).card = 1 :=
    (walk_edges_incident_of_isPath P hP_path w hwP).2.1 hw12 hww
  obtain ⟨s₀, hs₀_eq⟩ := Finset.card_eq_one.mp hinc1
  have hs₀_mem : s₀ ∈ P.edges.toFinset.filter (fun s ↦ w ∈ s) :=
    hs₀_eq ▸ Finset.mem_singleton_self s₀
  obtain ⟨hs₀P', hws₀⟩ := Finset.mem_filter.mp hs₀_mem
  have hs₀P : s₀ ∈ P.edges := List.mem_toFinset.mp hs₀P'
  let d_w : { e : Sym2 V₀ // e ∈ G₀.edgeSet } := ⟨s₀, P.edges_subset_edgeSet hs₀P⟩
  have huniq : ∀ s ∈ P.edges, w ∈ s → s = d_w.1 := fun s hsP hws ↦
    Finset.mem_singleton.mp (hs₀_eq ▸ Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hsP, hws⟩)
  have hw_e1 : w ∈ (L.πE e₁).1.support :=
    walk_mem_edges_mem_support (L.πE e₁).1 (hP1 d_w.1 hs₀P) hws₀
  have hw_e2 : w ∈ (L.πE e₂).1.support :=
    walk_mem_edges_mem_support (L.πE e₂).1 (hP2 d_w.1 hs₀P) hws₀
  set a₁ := L.edgeEndPt ρ d_w ⟨e₁, hP1 d_w.1 hs₀P⟩ w
  set a₂ := L.edgeEndPt ρ d_w ⟨e₂, hP2 d_w.1 hs₀P⟩ w
  have ha_not_other : ∀ e, e ≠ e₁ → a₁ ∉ L.chordEndSet ρ w e := by
    intro e hne hm; rw [L.mem_chordEndSet] at hm
    rcases hm with ⟨_, h⟩ | ⟨_, h⟩ | ⟨d, _, hwd, h⟩
    · exact L.edgeEndPt_ne_ν ρ d_w _ hws₀ _ h
    · exact L.edgeEndPt_ne_ν ρ d_w _ hws₀ _ h
    · obtain ⟨rfl, hu⟩ := L.edgeEndPt_inj ρ hws₀ hwd h
      exact hne (congrArg Subtype.val (eq_of_heq hu)).symm
  have ha2_not_other : ∀ e, e ≠ e₂ → a₂ ∉ L.chordEndSet ρ w e := by
    intro e hne hm; rw [L.mem_chordEndSet] at hm
    rcases hm with ⟨_, h⟩ | ⟨_, h⟩ | ⟨d, _, hwd, h⟩
    · exact L.edgeEndPt_ne_ν ρ d_w _ hws₀ _ h
    · exact L.edgeEndPt_ne_ν ρ d_w _ hws₀ _ h
    · obtain ⟨rfl, hu⟩ := L.edgeEndPt_inj ρ hws₀ hwd h
      exact hne (congrArg Subtype.val (eq_of_heq hu)).symm
  have ha12 : a₁ ≠ a₂ := fun heq ↦ ha_not_other e₂ he12.symm
    ((L.mem_chordEndSet ρ w e₂ a₁).mpr (Or.inr (Or.inr ⟨d_w, hP2 d_w.1 hs₀P, hws₀, heq⟩)))
  have ha1_in : a₁ ∈ L.chordEndSet ρ w e₁ :=
    (L.mem_chordEndSet ρ w e₁ a₁).mpr (Or.inr (Or.inr ⟨d_w, hP1 d_w.1 hs₀P, hws₀, rfl⟩))
  have ha2_in : a₂ ∈ L.chordEndSet ρ w e₂ :=
    (L.mem_chordEndSet ρ w e₂ a₂).mpr (Or.inr (Or.inr ⟨d_w, hP2 d_w.1 hs₀P, hws₀, rfl⟩))
  obtain ⟨x₁, y₁, hxy₁, hset₁⟩ := L.exists_chord_pair ρ w e₁ hw_e1
  obtain ⟨x₂, y₂, hxy₂, hset₂⟩ := L.exists_chord_pair ρ w e₂ hw_e2
  have hex_b1 : ∃ b₁, a₁ ≠ b₁ ∧ L.chordEndSet ρ w e₁ = {a₁, b₁} := by
    rw [hset₁] at ha1_in
    rcases Finset.mem_insert.mp ha1_in with rfl | hb
    · exact ⟨y₁, hxy₁, hset₁⟩
    · rw [Finset.mem_singleton] at hb; subst hb
      exact ⟨x₁, hxy₁.symm, by rw [hset₁, Finset.pair_comm]⟩
  have hex_b2 : ∃ b₂, a₂ ≠ b₂ ∧ L.chordEndSet ρ w e₂ = {a₂, b₂} := by
    rw [hset₂] at ha2_in
    rcases Finset.mem_insert.mp ha2_in with rfl | hb
    · exact ⟨y₂, hxy₂, hset₂⟩
    · rw [Finset.mem_singleton] at hb; subst hb
      exact ⟨x₂, hxy₂.symm, by rw [hset₂, Finset.pair_comm]⟩
  obtain ⟨b₁, hab₁, hce₁⟩ := hex_b1
  obtain ⟨b₂, hab₂, hce₂⟩ := hex_b2
  have hce₁' : L.chordEndSet ρ' w e₁ = {a₂, b₁} := by
    ext p; simp only [L.mem_chordEndSet, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | ⟨d, hd, hwd, rfl⟩)
      · have hp_old : p ∈ L.chordEndSet ρ w e₁ := (L.mem_chordEndSet _ _ _ _).mpr (Or.inl h)
        rw [hce₁, Finset.mem_insert, Finset.mem_singleton] at hp_old
        rcases hp_old with rfl | rfl
        · exact (L.edgeEndPt_ne_ν ρ d_w _ hws₀ _ h.2).elim
        · exact Or.inr rfl
      · have hp_old : p ∈ L.chordEndSet ρ w e₁ :=
          (L.mem_chordEndSet _ _ _ _).mpr (Or.inr (Or.inl h))
        rw [hce₁, Finset.mem_insert, Finset.mem_singleton] at hp_old
        rcases hp_old with rfl | rfl
        · exact (L.edgeEndPt_ne_ν ρ d_w _ hws₀ _ h.2).elim
        · exact Or.inr rfl
      · rw [L.edgeEndPt_swapAssign]
        by_cases hdP : d.1 ∈ P.edges
        · have hdeq : d = d_w := Subtype.ext (huniq d.1 hdP hwd)
          subst hdeq; simp only [hdP, ↓reduceDIte, ↓reduceIte]; exact Or.inl rfl
        · simp only [hdP, ↓reduceDIte]
          have hp_old : L.edgeEndPt ρ d ⟨e₁, hd⟩ w ∈ L.chordEndSet ρ w e₁ :=
            (L.mem_chordEndSet _ _ _ _).mpr (Or.inr (Or.inr ⟨d, hd, hwd, rfl⟩))
          rw [hce₁, Finset.mem_insert, Finset.mem_singleton] at hp_old
          rcases hp_old with heq | heq
          · exact (hdP ((L.edgeEndPt_inj ρ hwd hws₀ heq).1 ▸ hs₀P)).elim
          · exact Or.inr heq
    · rintro (hp | hp)
      · rw [hp]; right; right; refine ⟨d_w, hP1 d_w.1 hs₀P, hws₀, ?_⟩
        rw [L.edgeEndPt_swapAssign]; dsimp only [d_w, a₂]; simp only [hs₀P, ↓reduceDIte, ↓reduceIte]
      · rw [hp]
        have hb1_old : b₁ ∈ L.chordEndSet ρ w e₁ := by rw [hce₁]; simp
        rw [L.mem_chordEndSet] at hb1_old
        rcases hb1_old with h | h | ⟨d, hd, hwd, rfl⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · right; right; refine ⟨d, hd, hwd, ?_⟩
          have hdP : d.1 ∉ P.edges := fun hP ↦ by
            have hdeq : d = d_w := Subtype.ext (huniq d.1 hP hwd)
            subst hdeq; exact hab₁ rfl
          rw [L.edgeEndPt_swapAssign]; simp [hdP]
  have hce₂' : L.chordEndSet ρ' w e₂ = {a₁, b₂} := by
    ext p; simp only [L.mem_chordEndSet, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | ⟨d, hd, hwd, rfl⟩)
      · have hp_old : p ∈ L.chordEndSet ρ w e₂ := (L.mem_chordEndSet _ _ _ _).mpr (Or.inl h)
        rw [hce₂, Finset.mem_insert, Finset.mem_singleton] at hp_old
        rcases hp_old with rfl | rfl
        · exact (L.edgeEndPt_ne_ν ρ d_w _ hws₀ _ h.2).elim
        · exact Or.inr rfl
      · have hp_old : p ∈ L.chordEndSet ρ w e₂ :=
          (L.mem_chordEndSet _ _ _ _).mpr (Or.inr (Or.inl h))
        rw [hce₂, Finset.mem_insert, Finset.mem_singleton] at hp_old
        rcases hp_old with rfl | rfl
        · exact (L.edgeEndPt_ne_ν ρ d_w _ hws₀ _ h.2).elim
        · exact Or.inr rfl
      · rw [L.edgeEndPt_swapAssign]
        by_cases hdP : d.1 ∈ P.edges
        · have hdeq : d = d_w := Subtype.ext (huniq d.1 hdP hwd)
          subst hdeq; simp only [hdP, he12.symm, ↓reduceDIte, ↓reduceIte]; exact Or.inl rfl
        · simp only [hdP, ↓reduceDIte]
          have hp_old : L.edgeEndPt ρ d ⟨e₂, hd⟩ w ∈ L.chordEndSet ρ w e₂ :=
            (L.mem_chordEndSet _ _ _ _).mpr (Or.inr (Or.inr ⟨d, hd, hwd, rfl⟩))
          rw [hce₂, Finset.mem_insert, Finset.mem_singleton] at hp_old
          rcases hp_old with heq | heq
          · exact (hdP ((L.edgeEndPt_inj ρ hwd hws₀ heq).1 ▸ hs₀P)).elim
          · exact Or.inr heq
    · rintro (hp | hp)
      · rw [hp]; right; right; refine ⟨d_w, hP2 d_w.1 hs₀P, hws₀, ?_⟩
        rw [L.edgeEndPt_swapAssign]; dsimp only [d_w, a₁]
        simp only [hs₀P, he12.symm, ↓reduceDIte, ↓reduceIte]
      · rw [hp]
        have hb2_old : b₂ ∈ L.chordEndSet ρ w e₂ := by rw [hce₂]; simp
        rw [L.mem_chordEndSet] at hb2_old
        rcases hb2_old with h | h | ⟨d, hd, hwd, rfl⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · right; right; refine ⟨d, hd, hwd, ?_⟩
          have hdP : d.1 ∉ P.edges := fun hP ↦ by
            have hdeq : d = d_w := Subtype.ext (huniq d.1 hP hwd)
            subst hdeq; exact hab₂ rfl
          rw [L.edgeEndPt_swapAssign]; simp [hdP]
  exact ⟨d_w, hs₀P, hws₀, b₁, b₂, hab₁, hab₂, ha12, ha_not_other e₂ he12.symm,
    ha2_not_other e₁ he12, hce₁, hce₂, hce₁', hce₂',
    fun e h1 h2 ↦ ⟨ha_not_other e h1, ha2_not_other e h2⟩⟩

private lemma swap_strict_at_cross (ρ : L.Assign) {e₁ e₂ : { e : Sym2 ι // e ∈ G.edgeSet }}
    (he12 : e₁ ≠ e₂) {w₁ w₂ : V₀} (hw12 : w₁ ≠ w₂)
    (P : G₀.Walk w₁ w₂) (hP_path : P.IsPath)
    (hP1 : ∀ s ∈ P.edges, s ∈ (L.πE e₁).1.edges)
    (hP2 : ∀ s ∈ P.edges, s ∈ (L.πE e₂).1.edges)
    {w : V₀} (hww : w = w₁ ∨ w = w₂) (hcr : L.ChordsCross ρ w e₁ e₂) :
    L.vtxScore (L.swapAssign ρ P hP1 hP2) w + 2 ≤ L.vtxScore ρ w := by
  classical
  let ρ' := L.swapAssign ρ P hP1 hP2
  obtain ⟨d_w, hdP, _, b₁, b₂, hab₁, hab₂, ha12, ha1_not2, ha2_not1,
    hce₁, hce₂, hce₁', hce₂', hnot3⟩ :=
    L.swap_endpoint_struct ρ he12 hw12 P hP_path hP1 hP2 hww
  set a₁ := L.edgeEndPt ρ d_w ⟨e₁, hP1 d_w.1 hdP⟩ w
  set a₂ := L.edgeEndPt ρ d_w ⟨e₂, hP2 d_w.1 hdP⟩ w
  have ha1_sph : ‖a₁ - z₀ w‖ = S.r :=
    (L.Spts_gp w).1 a₁ (L.chordEndSet_subset_Spts ρ w e₁ (by rw [hce₁]; simp))
  have hb1_sph : ‖b₁ - z₀ w‖ = S.r :=
    (L.Spts_gp w).1 b₁ (L.chordEndSet_subset_Spts ρ w e₁ (by rw [hce₁]; simp))
  have ha2_sph : ‖a₂ - z₀ w‖ = S.r :=
    (L.Spts_gp w).1 a₂ (L.chordEndSet_subset_Spts ρ w e₂ (by rw [hce₂]; simp))
  have hb2_sph : ‖b₂ - z₀ w‖ = S.r :=
    (L.Spts_gp w).1 b₂ (L.chordEndSet_subset_Spts ρ w e₂ (by rw [hce₂]; simp))
  have hoc1 : L.openChord ρ w e₁ = openSegSet a₁ b₁ := L.openChord_eq ρ w e₁ hab₁ hce₁
  have hoc2 : L.openChord ρ w e₂ = openSegSet a₂ b₂ := L.openChord_eq ρ w e₂ hab₂ hce₂
  have hcr_seg : (openSegSet a₁ b₁ ∩ openSegSet a₂ b₂).Nonempty := by
    rw [← hoc1, ← hoc2]; exact hcr.2.2.2
  have ha1b2 : a₁ ≠ b₂ := fun h ↦ ha1_not2 (by rw [hce₂, h]; simp)
  have hb1a2 : b₁ ≠ a₂ := fun h ↦ ha2_not1 (by rw [hce₁, h]; simp)
  have hb12 : b₁ ≠ b₂ := fun h ↦ by
    subst h
    obtain ⟨z, hz1, hz2⟩ := hcr_seg
    rw [openSegSet_symm] at hz1 hz2
    exact Set.disjoint_left.mp
      (openSeg_disjoint_of_shared_endpoint hb1_sph ha1_sph ha2_sph hab₁.symm hab₂.symm ha12) hz1 hz2
  have hdist4 : a₁ ≠ b₁ ∧ a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ a₂ ≠ b₂ :=
    ⟨hab₁, ha12, ha1b2, hb1a2, hb12, hab₂⟩
  obtain ⟨hdisj_new, hquad⟩ :=
    quad_swap_crossing_le S.r_pos ha1_sph hb1_sph ha2_sph hb2_sph hdist4 hcr_seg
  have hoc1' : L.openChord ρ' w e₁ = openSegSet a₂ b₁ := L.openChord_eq ρ' w e₁ hb1a2.symm hce₁'
  have hoc2' : L.openChord ρ' w e₂ = openSegSet a₁ b₂ := L.openChord_eq ρ' w e₂ ha1b2 hce₂'
  have hcr_new12 : ¬ L.ChordsCross ρ' w e₁ e₂ := by
    intro h; dsimp only [ChordsCross] at h; rw [hoc1', hoc2'] at h
    exact Set.disjoint_left.mp hdisj_new h.2.2.2.choose_spec.2 h.2.2.2.choose_spec.1
  have hcr_new21 : ¬ L.ChordsCross ρ' w e₂ e₁ := by
    intro h; dsimp only [ChordsCross] at h; rw [hoc1', hoc2'] at h
    exact Set.disjoint_left.mp hdisj_new h.2.2.2.choose_spec.1 h.2.2.2.choose_spec.2
  have hcr_old21 : L.ChordsCross ρ w e₂ e₁ :=
    ⟨he12.symm, hcr.2.2.1, hcr.2.1, by rw [Set.inter_comm]; exact hcr.2.2.2⟩
  have hthird_open : ∀ e, e ≠ e₁ → e ≠ e₂ → L.openChord ρ' w e = L.openChord ρ w e := fun e h1 h2 ↦
    L.openChord_congr (L.chordEndSet_swap_third ρ P hP1 hP2 w e h1 h2)
  let others : Finset { e : Sym2 ι // e ∈ G.edgeSet } :=
    Finset.univ.filter (fun e ↦ e ≠ e₁ ∧ e ≠ e₂)
  have hthird_le : ∀ e ∈ others,
      ((if L.ChordsCross ρ' w e e₁ then 1 else 0) +
       (if L.ChordsCross ρ' w e e₂ then 1 else 0) : ℕ) ≤
      ((if L.ChordsCross ρ w e e₁ then 1 else 0) +
       (if L.ChordsCross ρ w e e₂ then 1 else 0) : ℕ) := by
    intro e he
    obtain ⟨he_1, he_2⟩ := (Finset.mem_filter.mp he).2
    by_cases hwe : w ∈ (L.πE e).1.support
    · obtain ⟨p, q, hpq, hcep⟩ := L.exists_chord_pair ρ w e hwe
      have hp_sph := (L.Spts_gp w).1 p (L.chordEndSet_subset_Spts ρ w e (by rw [hcep]; simp))
      have hq_sph := (L.Spts_gp w).1 q (L.chordEndSet_subset_Spts ρ w e (by rw [hcep]; simp))
      have hoc_e : L.openChord ρ w e = openSegSet p q := L.openChord_eq ρ w e hpq hcep
      have hoc_e' : L.openChord ρ' w e = openSegSet p q := by rw [hthird_open e he_1 he_2, hoc_e]
      have hnot := hnot3 e he_1 he_2
      rw [hcep] at hnot
      have hpa1 : p ≠ a₁ := fun h ↦ hnot.1 (by rw [h]; simp)
      have hpa2 : p ≠ a₂ := fun h ↦ hnot.2 (by rw [h]; simp)
      have hqa1 : q ≠ a₁ := fun h ↦ hnot.1 (by rw [h]; simp)
      have hqa2 : q ≠ a₂ := fun h ↦ hnot.2 (by rw [h]; simp)
      have h1 : L.ChordsCross ρ' w e e₁ ↔ (openSegSet p q ∩ openSegSet a₂ b₁).Nonempty := by
        simp [ChordsCross, he_1, hwe, hcr.2.1, hoc_e', hoc1']
      have h2 : L.ChordsCross ρ' w e e₂ ↔ (openSegSet p q ∩ openSegSet a₁ b₂).Nonempty := by
        simp [ChordsCross, he_2, hwe, hcr.2.2.1, hoc_e', hoc2']
      have h3 : L.ChordsCross ρ w e e₁ ↔ (openSegSet p q ∩ openSegSet a₁ b₁).Nonempty := by
        simp [ChordsCross, he_1, hwe, hcr.2.1, hoc_e, hoc1]
      have h4 : L.ChordsCross ρ w e e₂ ↔ (openSegSet p q ∩ openSegSet a₂ b₂).Nonempty := by
        simp [ChordsCross, he_2, hwe, hcr.2.2.1, hoc_e, hoc2]
      simp only [h1, h2, h3, h4]
      have := hquad p q hp_sph hq_sph hpq hpa1 hpa2 hqa1 hqa2
      omega
    · simp [ChordsCross, hwe]
  have hthird_symm : ∀ ρ₀ a b, L.ChordsCross ρ₀ w a b ↔ L.ChordsCross ρ₀ w b a := fun _ _ _ ↦
    ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.symm, h3, h2, by rwa [Set.inter_comm]⟩,
     fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.symm, h3, h2, by rwa [Set.inter_comm]⟩⟩
  have hsplit_sum : ∀ f : { e : Sym2 ι // e ∈ G.edgeSet } → ℕ,
      ∑ e, f e = f e₁ + f e₂ + ∑ e ∈ others, f e := by
    intro f
    have hdisj : Disjoint ({e₁, e₂} : Finset _) others := by
      rw [Finset.disjoint_left]; intro e he ho
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp ho).2
      rcases he with rfl | rfl <;> contradiction
    have hunion : ({e₁, e₂} : Finset _) ∪ others = Finset.univ := by
      ext e; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        others, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_pair he12]
  have hsum_vtx : ∀ ρ₀ : L.Assign, L.vtxScore ρ₀ w =
      (if L.ChordsCross ρ₀ w e₁ e₂ then 1 else 0) + (if L.ChordsCross ρ₀ w e₂ e₁ then 1 else 0) +
      2 * (∑ e ∈ others, ((if L.ChordsCross ρ₀ w e e₁ then 1 else 0) +
                          (if L.ChordsCross ρ₀ w e e₂ then 1 else 0))) +
      ∑ a ∈ others, ∑ b ∈ others, if L.ChordsCross ρ₀ w a b then 1 else 0 := by
    intro ρ₀; dsimp only [vtxScore]
    rw [hsplit_sum (fun a ↦ ∑ b, if L.ChordsCross ρ₀ w a b then 1 else 0)]
    have hself : ∀ a, ¬ L.ChordsCross ρ₀ w a a := fun a h ↦ h.1 rfl
    have hrow1 : ∑ b, (if L.ChordsCross ρ₀ w e₁ b then 1 else 0) =
        (if L.ChordsCross ρ₀ w e₁ e₂ then 1 else 0) +
          ∑ b ∈ others, (if L.ChordsCross ρ₀ w b e₁ then 1 else 0) := by
      rw [hsplit_sum]; simp only [hself e₁, ↓reduceIte, zero_add]
      congr 1; exact Finset.sum_congr rfl fun b _ ↦ by simp only [hthird_symm ρ₀ e₁ b]
    have hrow2 : ∑ b, (if L.ChordsCross ρ₀ w e₂ b then 1 else 0) =
        (if L.ChordsCross ρ₀ w e₂ e₁ then 1 else 0) +
          ∑ b ∈ others, (if L.ChordsCross ρ₀ w b e₂ then 1 else 0) := by
      rw [hsplit_sum]; simp only [hself e₂, ↓reduceIte, add_zero]
      congr 1; exact Finset.sum_congr rfl fun b _ ↦ by simp only [hthird_symm ρ₀ e₂ b]
    have hrow_o : ∑ a ∈ others, ∑ b, (if L.ChordsCross ρ₀ w a b then 1 else 0) =
        ∑ a ∈ others, ((if L.ChordsCross ρ₀ w a e₁ then 1 else 0) +
          (if L.ChordsCross ρ₀ w a e₂ then 1 else 0)) +
        ∑ a ∈ others, ∑ b ∈ others, (if L.ChordsCross ρ₀ w a b then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ hsplit_sum _
    rw [hrow1, hrow2, hrow_o, Finset.sum_add_distrib]; ring
  change L.vtxScore ρ' w + 2 ≤ L.vtxScore ρ w
  rw [hsum_vtx ρ', hsum_vtx ρ]
  have hoth_eq : (∑ a ∈ others, ∑ b ∈ others, if L.ChordsCross ρ' w a b then 1 else 0) =
      ∑ a ∈ others, ∑ b ∈ others, if L.ChordsCross ρ w a b then 1 else 0 := by
    refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    obtain ⟨ha1, ha2⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨hb1, hb2⟩ := (Finset.mem_filter.mp hb).2
    refine if_congr ?_ rfl rfl
    simp only [ChordsCross, hthird_open a ha1 ha2, hthird_open b hb1 hb2]
  have hmid_le : (∑ e ∈ others, ((if L.ChordsCross ρ' w e e₁ then 1 else 0) +
        (if L.ChordsCross ρ' w e e₂ then 1 else 0))) ≤
      ∑ e ∈ others, ((if L.ChordsCross ρ w e e₁ then 1 else 0) +
        (if L.ChordsCross ρ w e e₂ then 1 else 0)) :=
    Finset.sum_le_sum hthird_le
  simp only [hcr_new12, hcr_new21, hcr, hcr_old21, ↓reduceIte, hoth_eq]
  omega

private lemma swap_score_lt (ρ : L.Assign) {e₁ e₂ : { e : Sym2 ι // e ∈ G.edgeSet }}
    (he12 : e₁ ≠ e₂) {w₁ w₂ : V₀} (hw12 : w₁ ≠ w₂)
    (P : G₀.Walk w₁ w₂) (hP_path : P.IsPath)
    (hP1 : ∀ s ∈ P.edges, s ∈ (L.πE e₁).1.edges)
    (hP2 : ∀ s ∈ P.edges, s ∈ (L.πE e₂).1.edges)
    (hcross2 : L.ChordsCross ρ w₂ e₁ e₂)
    (hw1_ok : L.ChordsCross ρ w₁ e₁ e₂ ∨
      ∃ i : ι, w₁ = center i ∧ L.ν i ∈ L.chordEndSet ρ w₁ e₁ ∧ L.ν i ∈ L.chordEndSet ρ w₁ e₂) :
    L.totalScore (L.swapAssign ρ P hP1 hP2) < L.totalScore ρ := by
  classical
  let ρ' := L.swapAssign ρ P hP1 hP2
  have hthird_open : ∀ w e, e ≠ e₁ → e ≠ e₂ → L.openChord ρ' w e = L.openChord ρ w e :=
    fun w e h1 h2 ↦ L.openChord_congr (L.chordEndSet_swap_third ρ P hP1 hP2 w e h1 h2)
  have hall_le : ∀ w : V₀, L.vtxScore ρ' w ≤ L.vtxScore ρ w := by
    intro w
    by_cases hw2 : w = w₂
    · subst hw2
      have hstr : L.vtxScore ρ' w + 2 ≤ L.vtxScore ρ w :=
        L.swap_strict_at_cross ρ he12 hw12 P hP_path hP1 hP2 (Or.inr rfl) hcross2
      omega
    · by_cases hw1 : w = w₁
      · subst hw1
        rcases hw1_ok with hcr1 | ⟨i, rfl, hi1, hi2⟩
        · have hstr : L.vtxScore ρ' w + 2 ≤ L.vtxScore ρ w :=
            L.swap_strict_at_cross ρ he12 hw12 P hP_path hP1 hP2 (Or.inl rfl) hcr1
          omega
        · obtain ⟨d_w, hdP, hwd, b₁, b₂, _, _, _, _, _, hce₁, hce₂, hce₁', hce₂', _⟩ :=
            L.swap_endpoint_struct ρ he12 hw12 P hP_path hP1 hP2 (Or.inl rfl)
          have hb1_eq : b₁ = L.ν i := by
            rw [hce₁, Finset.mem_insert, Finset.mem_singleton] at hi1
            exact (hi1.resolve_left (L.edgeEndPt_ne_ν ρ d_w _ hwd i).symm).symm
          have hb2_eq : b₂ = L.ν i := by
            rw [hce₂, Finset.mem_insert, Finset.mem_singleton] at hi2
            exact (hi2.resolve_left (L.edgeEndPt_ne_ν ρ d_w _ hwd i).symm).symm
          rw [hb1_eq] at hce₁ hce₁'; rw [hb2_eq] at hce₂ hce₂'
          apply le_of_eq
          refine L.vtxScore_eq_of_swap ρ' ρ e₁ e₂ (center i) ?_ ?_
          · intro e; rw [Equiv.swap_apply_def]
            split_ifs with h1 h2
            · rw [h1]; exact L.openChord_congr (hce₁'.trans hce₂.symm)
            · rw [h2]; exact L.openChord_congr (hce₂'.trans hce₁.symm)
            · exact hthird_open _ e h1 h2
          · exact ⟨fun _ ↦ walk_mem_edges_mem_support (L.πE e₂).1 (hP2 d_w.1 hdP) hwd,
                   fun _ ↦ walk_mem_edges_mem_support (L.πE e₁).1 (hP1 d_w.1 hdP) hwd⟩
      · by_cases hwP : w ∈ P.support
        · have hinc2 : (P.edges.toFinset.filter (fun s ↦ w ∈ s)).card = 2 :=
            (walk_edges_incident_of_isPath P hP_path w hwP).2.2 hw1 hw2
          obtain ⟨s₁, s₂, hs12, hPeq⟩ := Finset.card_eq_two.mp hinc2
          have hs1_m : s₁ ∈ P.edges.toFinset.filter (fun s ↦ w ∈ s) := hPeq ▸ by simp
          have hs2_m : s₂ ∈ P.edges.toFinset.filter (fun s ↦ w ∈ s) := hPeq ▸ by simp
          obtain ⟨hs1P', hws1⟩ := Finset.mem_filter.mp hs1_m
          obtain ⟨hs2P', hws2⟩ := Finset.mem_filter.mp hs2_m
          have hs1P : s₁ ∈ P.edges := List.mem_toFinset.mp hs1P'
          have hs2P : s₂ ∈ P.edges := List.mem_toFinset.mp hs2P'
          let d₁ : { e : Sym2 V₀ // e ∈ G₀.edgeSet } := ⟨s₁, P.edges_subset_edgeSet hs1P⟩
          let d₂ : { e : Sym2 V₀ // e ∈ G₀.edgeSet } := ⟨s₂, P.edges_subset_edgeSet hs2P⟩
          have hw_e1 : w ∈ (L.πE e₁).1.support :=
            walk_mem_edges_mem_support (L.πE e₁).1 (hP1 s₁ hs1P) hws1
          have hw_e2 : w ∈ (L.πE e₂).1.support :=
            walk_mem_edges_mem_support (L.πE e₂).1 (hP2 s₁ hs1P) hws1
          have hce_of_two : ∀ ρ₀ e (h1 : d₁.1 ∈ (L.πE e).1.edges) (h2 : d₂.1 ∈ (L.πE e).1.edges),
              L.chordEndSet ρ₀ w e =
                {L.edgeEndPt ρ₀ d₁ ⟨e, h1⟩ w, L.edgeEndPt ρ₀ d₂ ⟨e, h2⟩ w} := by
            intro ρ₀ e h1 h2
            have hsub : ({L.edgeEndPt ρ₀ d₁ ⟨e, h1⟩ w, L.edgeEndPt ρ₀ d₂ ⟨e, h2⟩ w} : Finset ℂ) ⊆
                L.chordEndSet ρ₀ w e := by
              intro p hp; rw [Finset.mem_insert, Finset.mem_singleton] at hp
              rw [L.mem_chordEndSet]
              rcases hp with rfl | rfl
              · exact Or.inr (Or.inr ⟨d₁, h1, hws1, rfl⟩)
              · exact Or.inr (Or.inr ⟨d₂, h2, hws2, rfl⟩)
            have hne_pts : L.edgeEndPt ρ₀ d₁ ⟨e, h1⟩ w ≠ L.edgeEndPt ρ₀ d₂ ⟨e, h2⟩ w := fun heq ↦
              hs12 (congrArg Subtype.val (L.edgeEndPt_inj ρ₀ hws1 hws2 heq).1)
            have hc := L.chordEndSet_card ρ₀ w e (walk_mem_edges_mem_support (L.πE e).1 h1 hws1)
            exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne_pts, hc])).symm
          apply le_of_eq
          refine L.vtxScore_eq_of_swap ρ' ρ e₁ e₂ w ?_ (by simp [hw_e1, hw_e2])
          intro e; rw [Equiv.swap_apply_def]
          split_ifs with h1 h2
          · rw [h1]
            have hA := hce_of_two ρ' e₁ (hP1 s₁ hs1P) (hP1 s₂ hs2P)
            have hB := hce_of_two ρ e₂ (hP2 s₁ hs1P) (hP2 s₂ hs2P)
            have heq_set : L.chordEndSet ρ' w e₁ = L.chordEndSet ρ w e₂ := by
              rw [hA, hB, L.edgeEndPt_swapAssign, L.edgeEndPt_swapAssign]
              simp only [d₁, d₂, hs1P, hs2P, ↓reduceDIte, ↓reduceIte]
            exact L.openChord_congr heq_set
          · rw [h2]
            have hA := hce_of_two ρ' e₂ (hP2 s₁ hs1P) (hP2 s₂ hs2P)
            have hB := hce_of_two ρ e₁ (hP1 s₁ hs1P) (hP1 s₂ hs2P)
            have heq_set : L.chordEndSet ρ' w e₂ = L.chordEndSet ρ w e₁ := by
              rw [hA, hB, L.edgeEndPt_swapAssign, L.edgeEndPt_swapAssign]
              simp only [d₁, d₂, hs1P, hs2P, he12.symm, ↓reduceDIte, ↓reduceIte]
            exact L.openChord_congr heq_set
          · exact hthird_open w e h1 h2
        · have hce_same : ∀ e, L.chordEndSet ρ' w e = L.chordEndSet ρ w e := by
            intro e; ext p; simp only [L.mem_chordEndSet]
            have hc : ∀ (d : { e : Sym2 V₀ // e ∈ G₀.edgeSet }) (hd : d.1 ∈ (L.πE e).1.edges),
                w ∈ d.1 → L.edgeEndPt ρ' d ⟨e, hd⟩ w = L.edgeEndPt ρ d ⟨e, hd⟩ w := by
              intro d hd hwd
              have hnotP : d.1 ∉ P.edges := fun hP ↦ hwP (walk_mem_edges_mem_support P hP hwd)
              rw [L.edgeEndPt_swapAssign]; simp [hnotP]
            constructor <;> rintro (h | h | ⟨d, hd, hwd, rfl⟩)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr ⟨d, hd, hwd, hc d hd hwd⟩)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr ⟨d, hd, hwd, (hc d hd hwd).symm⟩)
          apply le_of_eq
          have hoc_same : ∀ e, L.openChord ρ' w e = L.openChord ρ w e := fun e ↦
            L.openChord_congr (hce_same e)
          dsimp only [vtxScore]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
            if_congr ?_ rfl rfl
          simp only [ChordsCross, hoc_same]
  have hlt_w2 : L.vtxScore ρ' w₂ < L.vtxScore ρ w₂ := by
    have hstr : L.vtxScore ρ' w₂ + 2 ≤ L.vtxScore ρ w₂ :=
      L.swap_strict_at_cross ρ he12 hw12 P hP_path hP1 hP2 (Or.inr rfl) hcross2
    omega
  exact Finset.sum_lt_sum (fun w _ ↦ hall_le w) ⟨w₂, Finset.mem_univ w₂, hlt_w2⟩

/-! ### 5. Extremal Uncrossed Lane Assignment Theorem -/

/-- **Extremal Lane Uncrossing Theorem**: under the single-subpath intersection property for `π`,
there exists a lane assignment `ρstar : L.Assign` such that:
1. any two distinct edges cross at **at most one** vertex `w : V₀`;
2. any two distinct **incident** edges NEVER cross at any vertex `w : V₀`. -/
theorem exists_uncrossed_assign
    (hπ_single : ∀ ⦃i₁ j₁ i₂ j₂ : ι⦄ (h₁ : G.Adj i₁ j₁) (h₂ : G.Adj i₂ j₂)
      (w₁ w₂ : V₀) (hw₁ : w₁ ∈ (π h₁).1.support) (hw₂ : w₂ ∈ ((π h₁).1.dropUntil w₁ hw₁).support),
      w₁ ∈ (π h₂).1.support → w₂ ∈ (π h₂).1.support →
      ∀ e ∈ (((π h₁).1.dropUntil w₁ hw₁).takeUntil w₂ hw₂).edges, e ∈ (π h₂).1.edges) :
    ∃ ρstar : L.Assign,
      (∀ e₁ e₂ w₁ w₂, L.ChordsCross ρstar w₁ e₁ e₂ → L.ChordsCross ρstar w₂ e₁ e₂ → w₁ = w₂) ∧
      (∀ e₁ e₂ (i : ι), e₁ ≠ e₂ → i ∈ e₁.1 → i ∈ e₂.1 → ∀ w, ¬ L.ChordsCross ρstar w e₁ e₂) := by
  classical
  have hAssign_ne : (Finset.univ : Finset L.Assign).Nonempty :=
    ⟨fun d ↦ Fintype.equivFin (L.Users d), Finset.mem_univ _⟩
  obtain ⟨ρstar, _, hρstar_min⟩ := Finset.exists_min_image Finset.univ L.totalScore hAssign_ne
  refine ⟨ρstar, ?_, ?_⟩
  · -- (1) At most one crossing vertex per edge pair
    intro e₁ e₂ w₁ w₂ h1 h2
    by_contra hne
    by_cases horder : w₂ ∈ ((L.πE e₁).1.dropUntil w₁ h1.2.1).support
    · let P := ((L.πE e₁).1.dropUntil w₁ h1.2.1).takeUntil w₂ horder
      have hP_path : P.IsPath := ((L.πE e₁).2.dropUntil h1.2.1).takeUntil horder
      have hP1 : ∀ s ∈ P.edges, s ∈ (L.πE e₁).1.edges := fun s hs ↦
        (L.πE e₁).1.edges_dropUntil_subset_edges h1.2.1
          (((L.πE e₁).1.dropUntil w₁ h1.2.1).edges_takeUntil_subset_edges horder hs)
      have hP2 : ∀ s ∈ P.edges, s ∈ (L.πE e₂).1.edges :=
        hπ_single (L.gAdj e₁) (L.gAdj e₂) w₁ w₂ h1.2.1 horder h1.2.2.1 h2.2.2.1
      exact not_lt_of_ge (hρstar_min _ (Finset.mem_univ _))
        (L.swap_score_lt ρstar h1.1 hne P hP_path hP1 hP2 h2 (Or.inl h1))
    · have hw1_after : w₁ ∈ ((L.πE e₁).1.dropUntil w₂ h2.2.1).support :=
        isPath_dropUntil_of_not_dropUntil (L.πE e₁).1 (L.πE e₁).2 h1.2.1 h2.2.1 hne horder
      let P := ((L.πE e₁).1.dropUntil w₂ h2.2.1).takeUntil w₁ hw1_after
      have hP_path : P.IsPath := ((L.πE e₁).2.dropUntil h2.2.1).takeUntil hw1_after
      have hP1 : ∀ s ∈ P.edges, s ∈ (L.πE e₁).1.edges := fun s hs ↦
        (L.πE e₁).1.edges_dropUntil_subset_edges h2.2.1
          (((L.πE e₁).1.dropUntil w₂ h2.2.1).edges_takeUntil_subset_edges hw1_after hs)
      have hP2 : ∀ s ∈ P.edges, s ∈ (L.πE e₂).1.edges :=
        hπ_single (L.gAdj e₁) (L.gAdj e₂) w₂ w₁ h2.2.1 hw1_after h2.2.2.1 h1.2.2.1
      exact not_lt_of_ge (hρstar_min _ (Finset.mem_univ _))
        (L.swap_score_lt ρstar h1.1 (Ne.symm hne) P hP_path hP1 hP2 h1 (Or.inl h2))
  · -- (2) Zero crossings for incident edge pairs
    intro e₁ e₂ i he12 hi1 hi2 w hcr
    have hmem_nu : ∀ e, i ∈ e.1 → L.ν i ∈ L.chordEndSet ρstar (center i) e := by
      intro e hie
      rw [← L.gEq e, Sym2.mem_iff] at hie
      rw [L.mem_chordEndSet]
      rcases hie with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    have hmem1 := hmem_nu e₁ hi1
    have hmem2 := hmem_nu e₂ hi2
    by_cases hw : w = center i
    · subst hw
      have hex_other : ∀ e, i ∈ e.1 → ∃ q, q ≠ L.ν i ∧
          L.chordEndSet ρstar (center i) e = {L.ν i, q} ∧
          L.openChord ρstar (center i) e = openSegSet (L.ν i) q := by
        intro e hie
        have hme := hmem_nu e hie
        have hw_e : center i ∈ (L.πE e).1.support := by
          rw [← L.gEq e, Sym2.mem_iff] at hie
          rcases hie with rfl | rfl
          · exact (L.πE e).1.start_mem_support
          · exact (L.πE e).1.end_mem_support
        obtain ⟨x, y, hxy, hce⟩ := L.exists_chord_pair ρstar (center i) e hw_e
        rw [hce, Finset.mem_insert, Finset.mem_singleton] at hme
        rcases hme with rfl | rfl
        · exact ⟨y, hxy.symm, hce, L.openChord_eq ρstar _ e hxy hce⟩
        · exact ⟨x, hxy, by rw [hce, Finset.pair_comm],
            L.openChord_eq ρstar _ e hxy.symm (by rw [hce, Finset.pair_comm])⟩
      obtain ⟨q₁, hq1_ne, hce1', hoc1'⟩ := hex_other e₁ hi1
      obtain ⟨q₂, hq2_ne, hce2', hoc2'⟩ := hex_other e₂ hi2
      have hq12 : q₁ ≠ q₂ := by
        intro heq; subst heq
        have hq1_m : q₁ ∈ L.chordEndSet ρstar (center i) e₁ := by rw [hce1']; simp
        have hq2_m : q₁ ∈ L.chordEndSet ρstar (center i) e₂ := by rw [hce2']; simp
        rw [L.mem_chordEndSet] at hq1_m hq2_m
        have hsame_edge : ∀ j : ι, j ≠ i → j ∈ e₁.1 → j ∈ e₂.1 → False := by
          intro j hji hj1 hj2
          apply he12; apply Subtype.ext
          rw [← L.gEq e₁, ← L.gEq e₂]
          rw [← L.gEq e₁, Sym2.mem_iff] at hi1 hj1
          rw [← L.gEq e₂, Sym2.mem_iff] at hi2 hj2
          rcases hi1 with h1 | h1 <;> rcases hj1 with h2 | h2 <;>
            rcases hi2 with h3 | h3 <;> rcases hj2 with h4 | h4
          all_goals first
            | exact (hji (h2.trans h1.symm)).elim
            | exact (hji (h4.trans h3.symm)).elim
            | (rw [← h1, ← h2, ← h3, ← h4]; done)
            | (rw [← h1, ← h2, ← h3, ← h4]; exact Sym2.eq_swap)
        rcases hq1_m with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨d₁, _, hwd₁, h1⟩
        · rcases hq2_m with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨d₂, _, hwd₂, h2⟩
          · have hse : L.gSrc e₁ = L.gSrc e₂ := L.ν_inj (h1.symm.trans h2)
            exact hsame_edge (L.gSrc e₁) (fun h ↦ hq1_ne (h1.trans (congrArg L.ν h)))
              (L.gEq e₁ ▸ Sym2.mem_mk_left _ _) (L.gEq e₂ ▸ hse ▸ Sym2.mem_mk_left _ _)
          · have hse : L.gSrc e₁ = L.gDst e₂ := L.ν_inj (h1.symm.trans h2)
            exact hsame_edge (L.gSrc e₁) (fun h ↦ hq1_ne (h1.trans (congrArg L.ν h)))
              (L.gEq e₁ ▸ Sym2.mem_mk_left _ _) (L.gEq e₂ ▸ hse ▸ Sym2.mem_mk_right _ _)
          · exact L.edgeEndPt_ne_ν ρstar d₂ _ hwd₂ _ (h2.symm.trans h1)
        · rcases hq2_m with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨d₂, _, hwd₂, h2⟩
          · have hse : L.gDst e₁ = L.gSrc e₂ := L.ν_inj (h1.symm.trans h2)
            exact hsame_edge (L.gDst e₁) (fun h ↦ hq1_ne (h1.trans (congrArg L.ν h)))
              (L.gEq e₁ ▸ Sym2.mem_mk_right _ _) (L.gEq e₂ ▸ hse ▸ Sym2.mem_mk_left _ _)
          · have hse : L.gDst e₁ = L.gDst e₂ := L.ν_inj (h1.symm.trans h2)
            exact hsame_edge (L.gDst e₁) (fun h ↦ hq1_ne (h1.trans (congrArg L.ν h)))
              (L.gEq e₁ ▸ Sym2.mem_mk_right _ _) (L.gEq e₂ ▸ hse ▸ Sym2.mem_mk_right _ _)
          · exact L.edgeEndPt_ne_ν ρstar d₂ _ hwd₂ _ (h2.symm.trans h1)
        · rcases hq2_m with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨d₂, _, hwd₂, h2⟩
          · exact L.edgeEndPt_ne_ν ρstar d₁ _ hwd₁ _ (h1.symm.trans h2)
          · exact L.edgeEndPt_ne_ν ρstar d₁ _ hwd₁ _ (h1.symm.trans h2)
          · obtain ⟨rfl, hu⟩ := L.edgeEndPt_inj ρstar hwd₁ hwd₂ (h1.symm.trans h2)
            exact he12 (congrArg Subtype.val (eq_of_heq hu))
      have hdisj := openSeg_disjoint_of_shared_endpoint (L.ν_sph i)
        ((L.Spts_gp (center i)).1 q₁ (L.chordEndSet_subset_Spts ρstar _ e₁ (by rw [hce1']; simp)))
        ((L.Spts_gp (center i)).1 q₂ (L.chordEndSet_subset_Spts ρstar _ e₂ (by rw [hce2']; simp)))
        hq1_ne.symm hq2_ne.symm hq12
      dsimp only [ChordsCross] at hcr
      rw [hoc1', hoc2'] at hcr
      exact Set.disjoint_left.mp hdisj hcr.2.2.2.choose_spec.1 hcr.2.2.2.choose_spec.2
    · have hi2_m : center i ∈ (L.πE e₂).1.support := by
        rw [← L.gEq e₂, Sym2.mem_iff] at hi2
        rcases hi2 with rfl | rfl
        · exact (L.πE e₂).1.start_mem_support
        · exact (L.πE e₂).1.end_mem_support
      rw [← L.gEq e₁, Sym2.mem_iff] at hi1
      rcases hi1 with hsrc | hdst
      · subst hsrc
        have hi1_m : center (L.gSrc e₁) ∈ (L.πE e₁).1.support := (L.πE e₁).1.start_mem_support
        have hw_drop : w ∈ ((L.πE e₁).1.dropUntil (center (L.gSrc e₁)) hi1_m).support := by
          rw [walk_dropUntil_start_support]; exact hcr.2.1
        let P := ((L.πE e₁).1.dropUntil (center (L.gSrc e₁)) hi1_m).takeUntil w hw_drop
        have hP_path : P.IsPath := ((L.πE e₁).2.dropUntil hi1_m).takeUntil hw_drop
        have hP1 : ∀ s ∈ P.edges, s ∈ (L.πE e₁).1.edges := fun s hs ↦
          (L.πE e₁).1.edges_dropUntil_subset_edges hi1_m
            (((L.πE e₁).1.dropUntil (center (L.gSrc e₁)) hi1_m).edges_takeUntil_subset_edges
              hw_drop hs)
        have hP2 : ∀ s ∈ P.edges, s ∈ (L.πE e₂).1.edges :=
          hπ_single (L.gAdj e₁) (L.gAdj e₂) (center (L.gSrc e₁)) w hi1_m hw_drop hi2_m hcr.2.2.1
        exact not_lt_of_ge (hρstar_min _ (Finset.mem_univ _))
          (L.swap_score_lt ρstar he12 (Ne.symm hw) P hP_path hP1 hP2 hcr
            (Or.inr ⟨L.gSrc e₁, rfl, hmem1, hmem2⟩))
      · subst hdst
        have hw_end : center (L.gDst e₁) ∈ ((L.πE e₁).1.dropUntil w hcr.2.1).support :=
          ((L.πE e₁).1.dropUntil w hcr.2.1).end_mem_support
        let P_fwd := ((L.πE e₁).1.dropUntil w hcr.2.1).takeUntil (center (L.gDst e₁)) hw_end
        let P := P_fwd.reverse
        have hP_path : P.IsPath := (((L.πE e₁).2.dropUntil hcr.2.1).takeUntil hw_end).reverse
        have hP1 : ∀ s ∈ P.edges, s ∈ (L.πE e₁).1.edges := fun s hs ↦ by
          rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hs
          exact (L.πE e₁).1.edges_dropUntil_subset_edges hcr.2.1
            (((L.πE e₁).1.dropUntil w hcr.2.1).edges_takeUntil_subset_edges hw_end hs)
        have hP2 : ∀ s ∈ P.edges, s ∈ (L.πE e₂).1.edges := fun s hs ↦ by
          rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hs
          exact hπ_single (L.gAdj e₁) (L.gAdj e₂) w (center (L.gDst e₁)) hcr.2.1 hw_end
            hcr.2.2.1 hi2_m s hs
        exact not_lt_of_ge (hρstar_min _ (Finset.mem_univ _))
          (L.swap_score_lt ρstar he12 (Ne.symm hw) P hP_path hP1 hP2 hcr
            (Or.inr ⟨L.gDst e₁, rfl, hmem1, hmem2⟩))

end Defs

end LaneSetup

end ProperPathSet

end

end Papers.arxiv_2403_04905
