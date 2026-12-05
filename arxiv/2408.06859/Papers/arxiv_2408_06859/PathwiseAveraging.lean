module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Gantert, Timo Vilkas, "The averaging
   process on infinite graphs", arXiv:2408.06859v1, https://arxiv.org/abs/2408.06859. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06859.GraphicalProcess

/-!
# Pathwise Graphical Construction, Semigroup Property, and SAD Kernel Bounds

This module builds on `Papers.arxiv_2408_06859.GraphicalProcess` to establish deterministic,
pathwise properties of the continuous-time averaging process and Sharing-a-Drink (SAD) kernel on
locally finite graphs:

* `SimpleGraph.Connected.countable_of_hasBoundedDegree`: every connected bounded-degree graph has
  a countable vertex set.
* `IsPathwiseGood`, `IsEdgePoissonClocks.ae_isPathwiseGood`: pathwise subcritical slice-cluster
  finiteness and simplicity/non-simultaneity of edge clocks on all sufficiently short intervals,
  holding almost surely for Poisson edge clocks.
* `foldSliceUpdates`, `foldSliceUpdates_eq_sliceUpdate_of_isGoodSlice`,
  `avgProcess_add_of_isPathwiseGood`, `avgProcess_eq_applyUpdates_interval_of_isPathwiseGood`:
  subdivision invariance, deterministic arbitrary-time semigroup composition, and local finite
  update representation on any time interval `[t₁, t₂]`.
* Deterministic `sadKernel` properties under `IsPathwiseGood`: nonnegativity, upper bound `1`,
  Gollin et al. inverse-distance bound `1 / (d(u, v) + 1)` (Theorem 2.1), finite support and
  unit mass on both left and right coordinates, exact SAD duality representation, Chapman–Kolmogorov
  composition, and shift-equivariance under additive constants.

## Source correspondence

* `main.tex` (`arXiv:2408.06859v1`): Section 2, Theorem 2.1, Lemma 2.2,
  and Corollary 2.3.

## Formalization Notes

None.
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_06859

section CountableBoundedDegree

/-- Any connected simple graph of bounded degree has a countable vertex type. -/
theorem SimpleGraph.Connected.countable_of_hasBoundedDegree {V : Type*} {G : SimpleGraph V}
    {d : ℕ} (hconn : G.Connected) (hG : G.HasBoundedDegree d) : Countable V := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have huniv : (Set.univ : Set V) = ⋃ R : ℕ, {u : V | G.dist v₀ u ≤ R} := by
    ext u
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact ⟨G.dist v₀ u, le_rfl⟩
  have hcount_univ : (Set.univ : Set V).Countable := by
    rw [huniv]
    exact Set.countable_iUnion fun R ↦
      (SimpleGraph.HasBoundedDegree.finite_ball hG hconn v₀ R).countable
  exact Set.countable_univ_iff.mp hcount_univ

end CountableBoundedDegree

section PathwiseGoodClocks

/-- Pathwise regularity of a family of edge clock measures `M : G.edgeSet → Measure ℝ` at rate `r`
and degree bound `d`: `G` is locally finite and every subcritical interval `(a, b]` with
`0 ≤ a ≤ b` and `r * (b - a) < 1 / (2 (d + 1))` has finite connected components and simple,
non-simultaneous arrivals. -/
def IsPathwiseGood {V : Type*} (G : SimpleGraph V) (d : ℕ) (r : ℝ)
    (M : G.edgeSet → Measure ℝ) : Prop :=
  (∀ x : V, (G.neighborSet x).Finite) ∧
    ∀ (a b : ℝ), 0 ≤ a → a ≤ b → r * (b - a) < 1 / (2 * (d + 1 : ℝ)) →
      (∀ v : V, (sliceCluster G M a b v).Finite) ∧
        ∀ F : Finset G.edgeSet, IsSimpleDisjointOn F M (Set.Ioc a b)

/-- Definitional characterization of `IsPathwiseGood`. -/
theorem isPathwiseGood_iff {V : Type*} {G : SimpleGraph V} {d : ℕ} {r : ℝ}
    {M : G.edgeSet → Measure ℝ} :
    IsPathwiseGood G d r M ↔
      (∀ x : V, (G.neighborSet x).Finite) ∧
        ∀ (a b : ℝ), 0 ≤ a → a ≤ b → r * (b - a) < 1 / (2 * (d + 1 : ℝ)) →
          (∀ v : V, (sliceCluster G M a b v).Finite) ∧
            ∀ F : Finset G.edgeSet, IsSimpleDisjointOn F M (Set.Ioc a b) :=
  Iff.rfl

/-- Extract `IsGoodSlice` on any interval `(a, b]` satisfying the subcritical bound. -/
theorem IsPathwiseGood.isGoodSlice {V : Type*} {G : SimpleGraph V} {d : ℕ} {r : ℝ}
    {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hsub : r * (b - a) < 1 / (2 * (d + 1 : ℝ))) :
    IsGoodSlice G M a b :=
  isGoodSlice_iff.mpr ⟨h.1, (h.2 a b ha hab hsub).1, (h.2 a b ha hab hsub).2⟩

/-- `IsPathwiseGood` implies `IsGoodAllSlices` for every `t ≥ 0` when `0 ≤ r`. -/
theorem IsPathwiseGood.isGoodAllSlices {V : Type*} {G : SimpleGraph V} {d : ℕ} {r : ℝ}
    {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (_hr : 0 ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    IsGoodAllSlices G d r M t := by
  rw [isGoodAllSlices_iff]
  intro k _
  let K := sliceCount d r t
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast sliceCount_pos d r t
  have hd_pos : (0 : ℝ) < 2 * (d + 1 : ℝ) := by positivity
  have hstep : 0 ≤ t / (K : ℝ) := div_nonneg ht hK_pos.le
  have hceil_lt : 2 * (d + 1 : ℝ) * r * t < (K : ℝ) := by
    have h1 : 2 * (d + 1 : ℝ) * r * t ≤ (Nat.ceil (2 * (d + 1 : ℝ) * r * t) : ℝ) :=
      Nat.le_ceil _
    dsimp [K]
    rw [sliceCount_def, Nat.cast_add, Nat.cast_one]
    linarith
  have hsub_strict : r * (((k : ℝ) + 1) * (t / (K : ℝ)) - (k : ℝ) * (t / (K : ℝ))) <
      1 / (2 * (d + 1 : ℝ)) := by
    have hdiff : ((k : ℝ) + 1) * (t / (K : ℝ)) - (k : ℝ) * (t / (K : ℝ)) = t / (K : ℝ) := by ring
    rw [hdiff]
    have hrew : r * (t / (K : ℝ)) = (r * t) / (K : ℝ) := by ring
    rw [hrew, div_lt_div_iff₀ hK_pos hd_pos]
    nlinarith
  exact h.isGoodSlice (mul_nonneg (Nat.cast_nonneg k) hstep) (by nlinarith) hsub_strict

/-- Restricted version of `IsPathwiseGood.isGoodAllSlices` on `(0, t]`. -/
theorem IsPathwiseGood.isGoodAllSlices_restrict_Ioc {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {r : ℝ} {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r) {t : ℝ}
    (ht : 0 ≤ t) :
    IsGoodAllSlices G d r (fun e ↦ (M e).restrict (Set.Ioc 0 t)) t :=
  Papers.arxiv_2408_06859.isGoodAllSlices_restrict_Ioc ht (h.isGoodAllSlices hr ht)

/-- Time-shifting a pathwise good clock configuration forward by `t₁ ≥ 0` preserves
`IsPathwiseGood`. -/
theorem IsPathwiseGood.shift {V : Type*} {G : SimpleGraph V} {d : ℕ} {r : ℝ}
    {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    IsPathwiseGood G d r (fun e ↦ (M e).map (fun s ↦ s - t₁)) := by
  let M' : G.edgeSet → Measure ℝ := fun e ↦ (M e).map (fun s ↦ s - t₁)
  have hm_sub : Measurable (fun s : ℝ ↦ s - t₁) := measurable_id.sub measurable_const
  have hM'_Ioc : ∀ (e : G.edgeSet) (a b : ℝ),
      M' e (Set.Ioc a b) = M e (Set.Ioc (a + t₁) (b + t₁)) := fun e a b ↦ by
      rw [Measure.map_apply hm_sub measurableSet_Ioc]
      congr 1
      ext s
      simp only [Set.mem_preimage, Set.mem_Ioc]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hM'_sing : ∀ (e : G.edgeSet) (s : ℝ), M' e {s} = M e {s + t₁} := fun e s ↦ by
    rw [Measure.map_apply hm_sub (measurableSet_singleton s)]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor <;> intro hx <;> linarith
  refine ⟨(isPathwiseGood_iff.mp h).1, fun a b ha hab hsub ↦ ?_⟩
  have ha' : 0 ≤ a + t₁ := add_nonneg ha ht₁
  have hab' : a + t₁ ≤ b + t₁ := by linarith
  have hsub' : r * ((b + t₁) - (a + t₁)) < 1 / (2 * (d + 1 : ℝ)) := by
    have : (b + t₁) - (a + t₁) = b - a := by ring
    rwa [this]
  obtain ⟨hfin', hdisj'⟩ := (isPathwiseGood_iff.mp h).2 (a + t₁) (b + t₁) ha' hab' hsub'
  have hgraph_eq : sliceGraph G M' a b = sliceGraph G M (a + t₁) (b + t₁) := by
    ext u w
    exact exists_congr fun hadj ↦ by rw [hM'_Ioc]
  refine ⟨fun v ↦ ?_, fun F ↦ ?_⟩
  · change {u : V | (sliceGraph G M' a b).Reachable v u}.Finite
    rw [hgraph_eq]
    exact hfin' v
  · have h0 := isSimpleDisjointOn_iff.mp (hdisj' F)
    refine isSimpleDisjointOn_iff.mpr ⟨fun e he ↦ (h0.1 e he).map, fun e he ↦ ?_,
      fun e he s hs ↦ ?_, fun e₁ he₁ e₂ he₂ hne s hs ↦ ?_⟩
    · rw [hM'_Ioc]
      exact h0.2.1 e he
    · rw [hM'_sing]
      exact h0.2.2.1 e he (s + t₁) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · rw [hM'_sing, hM'_sing]
      exact h0.2.2.2 e₁ he₁ e₂ he₂ hne (s + t₁) ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- Almost-sure pathwise regularity of independent Poisson edge clocks on a countable
bounded-degree graph for any rate `r ≥ 0`. -/
theorem IsEdgePoissonClocks.ae_isPathwiseGood {V Ω : Type*} [MeasurableSpace Ω] [Countable V]
    {G : SimpleGraph V} {d : ℕ} (hG : G.HasBoundedDegree d) {r : ℝ} {P : Measure Ω}
    {N : G.edgeSet → Ω → Measure ℝ} (hN : IsEdgePoissonClocks G r P N) (hr : 0 ≤ r) :
    ∀ᵐ ω ∂P, IsPathwiseGood G d r (fun e ↦ N e ω) := by
  have := hN.isProbabilityMeasure
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have h_zero : ∀ᵐ ω ∂P, ∀ (e : G.edgeSet) (n : ℕ),
        N e ω (Set.Ioc 0 ((n : ℝ) + 1)) = 0 ∧ (N e ω).IsIntegerValued := by
      rw [ae_all_iff]
      intro e
      rw [ae_all_iff]
      intro n
      have hnull : P {ω | 0 < N e ω (Set.Ioc 0 ((n : ℝ) + 1))} = 0 := by
        rw [hN.measure_ring_Ioc le_rfl le_rfl (by positivity) e]
        simp
      have hae0 : ∀ᵐ ω ∂P, N e ω (Set.Ioc 0 ((n : ℝ) + 1)) = 0 := by
        rw [ae_iff]
        convert hnull using 2
        ext ω
        simp [pos_iff_ne_zero]
      have hint : ∀ᵐ ω ∂P, (N e ω).IsIntegerValued := by
        filter_upwards [hN.ae_isSimpleDisjointOn_Ioc le_rfl le_rfl (by positivity) {e}] with ω hω
        exact (isSimpleDisjointOn_iff.mp hω).1 e (Finset.mem_singleton_self e)
      filter_upwards [hae0, hint] with ω h0 hi
      exact ⟨h0, hi⟩
    filter_upwards [h_zero] with ω hω
    refine ⟨hG.finite_neighborSet, fun a b ha hab _ ↦ ?_⟩
    let n : ℕ := ⌈b⌉₊
    have hsub_n : Set.Ioc a b ⊆ Set.Ioc 0 ((n : ℝ) + 1) := by
      intro s hs
      refine ⟨lt_of_le_of_lt ha hs.1, ?_⟩
      have hb_le : b ≤ (n : ℝ) := Nat.le_ceil b
      linarith [hs.2]
    have hIoc0 : ∀ e : G.edgeSet, N e ω (Set.Ioc a b) = 0 := fun e ↦
      le_antisymm ((measure_mono hsub_n).trans_eq (hω e n).1) bot_le
    refine ⟨fun v ↦ ?_, fun F ↦ ?_⟩
    · refine (Set.finite_singleton v).subset fun u hu ↦ ?_
      rw [sliceCluster_def, Set.mem_ofPred_eq] at hu
      obtain ⟨p⟩ := hu
      cases p with
      | nil => exact Set.mem_singleton v
      | @cons _ w _ hadj _ =>
        have hpos := hadj.2
        rw [hIoc0] at hpos
        exact False.elim (lt_irrefl 0 hpos)
    · refine isSimpleDisjointOn_iff.mpr ⟨fun e _ ↦ (hω e 0).2, fun e _ ↦ ?_,
        fun e _ s hs ↦ ?_, fun e₁ _ e₂ _ _ s hs ↦ ?_⟩
      · rw [hIoc0]
        exact ENNReal.zero_lt_top
      · calc N e ω {s} ≤ N e ω (Set.Ioc a b) := measure_mono (Set.singleton_subset_iff.mpr hs)
          _ = 0 := hIoc0 e
          _ ≤ 1 := zero_le_one
      · left
        exact le_antisymm
          ((measure_mono (Set.singleton_subset_iff.mpr hs)).trans_eq (hIoc0 e₁)) bot_le
  · let L : ℝ := 1 / (2 * (d + 1 : ℝ) * r)
    have hL_pos : 0 < L := by positivity
    let δ : ℕ → ℝ := fun m ↦ L / ((m : ℝ) + 2)
    have hδ_pos : ∀ m : ℕ, 0 < δ m := fun m ↦ by dsimp [δ]; positivity
    let aw : ℕ → ℕ → ℝ := fun m k ↦ (k : ℝ) * δ m
    let bw : ℕ → ℕ → ℝ := fun m k ↦ ((k : ℝ) + (m : ℝ) + 1) * δ m
    have hwin : ∀ᵐ ω ∂P, ∀ (m k : ℕ), IsGoodSlice G (fun e ↦ N e ω) (aw m k) (bw m k) := by
      rw [ae_all_iff]
      intro m
      rw [ae_all_iff]
      intro k
      have haw_nonneg : 0 ≤ aw m k := mul_nonneg (Nat.cast_nonneg k) (hδ_pos m).le
      have hbw_ge : aw m k ≤ bw m k := by
        dsimp [aw, bw]
        nlinarith [(hδ_pos m).le]
      have hsub_win : r * (bw m k - aw m k) ≤ 1 / (2 * (d + 1 : ℝ)) := by
        have hdiff : bw m k - aw m k = ((m : ℝ) + 1) * δ m := by dsimp [aw, bw]; ring
        have hlen_le : ((m : ℝ) + 1) * δ m ≤ L := by
          dsimp [δ]
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
        calc r * (bw m k - aw m k) = r * (((m : ℝ) + 1) * δ m) := by rw [hdiff]
          _ ≤ r * L := mul_le_mul_of_nonneg_left hlen_le hr_pos.le
          _ = 1 / (2 * (d + 1 : ℝ)) := by dsimp [L]; field_simp
      exact hN.ae_isGoodSlice hG hr haw_nonneg hbw_ge hsub_win
    filter_upwards [hwin] with ω hω
    refine ⟨hG.finite_neighborSet, fun a b ha hab hsub ↦ ?_⟩
    have hba_lt : b - a < L := by
      have hrL : r * L = 1 / (2 * (d + 1 : ℝ)) := by dsimp [L]; field_simp
      rw [← hrL] at hsub
      exact lt_of_mul_lt_mul_left hsub hr_pos.le
    have hgap_pos : 0 < L - (b - a) := sub_pos.mpr hba_lt
    let m : ℕ := ⌈2 * L / (L - (b - a))⌉₊
    have hm_bound : b - a ≤ (m : ℝ) * δ m := by
      have hm_ge : 2 * L / (L - (b - a)) ≤ (m : ℝ) := Nat.le_ceil _
      have hm_ge' : 2 * L ≤ (m : ℝ) * (L - (b - a)) := (div_le_iff₀ hgap_pos).mp hm_ge
      have h2δ : 2 * δ m ≤ L - (b - a) := by
        dsimp [δ]
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      have hL_eq : ((m : ℝ) + 2) * δ m = L := by
        dsimp [δ]
        field_simp
      linarith
    let k : ℕ := ⌊a / δ m⌋₊
    have hk_le : aw m k ≤ a := by
      dsimp [aw, k]
      rw [← le_div_iff₀ (hδ_pos m)]
      exact Nat.floor_le (div_nonneg ha (hδ_pos m).le)
    have hk_gt : a < ((k : ℝ) + 1) * δ m := by
      dsimp [k]
      rw [← div_lt_iff₀ (hδ_pos m)]
      exact Nat.lt_floor_add_one (a / δ m)
    have hsub_ioc : Set.Ioc a b ⊆ Set.Ioc (aw m k) (bw m k) := by
      intro s hs
      refine ⟨lt_of_le_of_lt hk_le hs.1, ?_⟩
      dsimp [bw]
      linarith [hs.2]
    have hgood_ab : IsGoodSlice G (fun e ↦ N e ω) a b := (hω m k).mono hsub_ioc
    exact ⟨hgood_ab.2.1, hgood_ab.2.2⟩

end PathwiseGoodClocks

section SliceSubdivisionAndSemigroup

/-- Sequential application of `sliceUpdate` along a list of time intervals `L`. -/
def foldSliceUpdates {V : Type*} (G : SimpleGraph V) (μ : Sym2 V → ℝ → ℝ)
    (M : G.edgeSet → Measure ℝ) (L : List (ℝ × ℝ)) (η : V → ℝ) : V → ℝ :=
  L.foldl (fun acc p ↦ sliceUpdate G μ M p.1 p.2 acc) η

/-- Definitional equation for `foldSliceUpdates`. -/
theorem foldSliceUpdates_def {V : Type*} (G : SimpleGraph V) (μ : Sym2 V → ℝ → ℝ)
    (M : G.edgeSet → Measure ℝ) (L : List (ℝ × ℝ)) (η : V → ℝ) :
    foldSliceUpdates G μ M L η = L.foldl (fun acc p ↦ sliceUpdate G μ M p.1 p.2 acc) η := by
  unfold foldSliceUpdates
  rfl

@[simp]
theorem foldSliceUpdates_nil {V : Type*} (G : SimpleGraph V) (μ : Sym2 V → ℝ → ℝ)
    (M : G.edgeSet → Measure ℝ) (η : V → ℝ) :
    foldSliceUpdates G μ M [] η = η := by
  unfold foldSliceUpdates
  rfl

@[simp]
theorem foldSliceUpdates_cons {V : Type*} (G : SimpleGraph V) (μ : Sym2 V → ℝ → ℝ)
    (M : G.edgeSet → Measure ℝ) (p : ℝ × ℝ) (L : List (ℝ × ℝ)) (η : V → ℝ) :
    foldSliceUpdates G μ M (p :: L) η =
      foldSliceUpdates G μ M L (sliceUpdate G μ M p.1 p.2 η) := by
  unfold foldSliceUpdates
  rfl

@[simp]
theorem foldSliceUpdates_append {V : Type*} (G : SimpleGraph V) (μ : Sym2 V → ℝ → ℝ)
    (M : G.edgeSet → Measure ℝ) (L₁ L₂ : List (ℝ × ℝ)) (η : V → ℝ) :
    foldSliceUpdates G μ M (L₁ ++ L₂) η =
      foldSliceUpdates G μ M L₂ (foldSliceUpdates G μ M L₁ η) := by
  simp [foldSliceUpdates, List.foldl_append]

/-- Predicate asserting that a list of intervals `L` forms a contiguous ordered partition of
`[a, b]`. -/
def IsContigIoc : ℝ → ℝ → List (ℝ × ℝ) → Prop
  | a, b, [] => a = b
  | a, b, p :: L => a = p.1 ∧ p.1 ≤ p.2 ∧ IsContigIoc p.2 b L

@[simp]
theorem isContigIoc_nil {a b : ℝ} : IsContigIoc a b [] ↔ a = b :=
  Iff.rfl

@[simp]
theorem isContigIoc_cons {a b : ℝ} {p : ℝ × ℝ} {L : List (ℝ × ℝ)} :
    IsContigIoc a b (p :: L) ↔ a = p.1 ∧ p.1 ≤ p.2 ∧ IsContigIoc p.2 b L :=
  Iff.rfl

/-- Endpoints of a contiguous list of intervals satisfy `a ≤ b`. -/
theorem IsContigIoc.le {a b : ℝ} {L : List (ℝ × ℝ)} (h : IsContigIoc a b L) : a ≤ b := by
  induction L generalizing a with
  | nil => exact le_of_eq h
  | cons p L ih =>
    rcases h with ⟨rfl, h12, hrest⟩
    exact h12.trans (ih hrest)

/-- Concatenating two contiguous interval partitions produces a contiguous partition. -/
theorem IsContigIoc.append {a b c : ℝ} {L₁ L₂ : List (ℝ × ℝ)}
    (h1 : IsContigIoc a b L₁) (h2 : IsContigIoc b c L₂) : IsContigIoc a c (L₁ ++ L₂) := by
  induction L₁ generalizing a with
  | nil =>
    rw [isContigIoc_nil] at h1
    subst h1
    exact h2
  | cons p L₁ ih =>
    rcases h1 with ⟨rfl, h12, hrest⟩
    exact ⟨rfl, h12, ih hrest⟩

/-- Zero-length `sliceUpdate` acts as the identity. -/
theorem sliceUpdate_self {V : Type*} {G : SimpleGraph V} (μ : Sym2 V → ℝ → ℝ)
    (M : G.edgeSet → Measure ℝ) (a : ℝ) (η : V → ℝ) (v : V) :
    sliceUpdate G μ M a a η v = η v := by
  by_cases hgood : IsGoodSlice G M a a
  · have hsealed : IsSealedFinset G M a a {v} := by
      intro u hu w hw
      rw [Finset.mem_singleton] at hu
      subst u
      rw [sliceCluster_def, Set.mem_ofPred_eq] at hw
      obtain ⟨p⟩ := hw
      cases p with
      | nil => exact Finset.mem_singleton_self v
      | @cons _ z _ hadj _ =>
        have hpos := hadj.2
        simp at hpos
    rw [sliceUpdate_eq_applyUpdates_of_sealed hgood hsealed (Finset.mem_singleton_self v),
      chronologicalEdges_self, applyUpdates_nil]
  · exact sliceUpdate_of_not_good G μ M hgood η v

/-- Folding `sliceUpdate` over any contiguous partition of a good slice `(a, b]` equals the
single-slice update `sliceUpdate G μ M a b`. -/
theorem foldSliceUpdates_eq_sliceUpdate_of_isGoodSlice {V : Type*} {G : SimpleGraph V}
    {μ : Sym2 V → ℝ → ℝ} {M : G.edgeSet → Measure ℝ} {a b : ℝ} {L : List (ℝ × ℝ)}
    (hcontig : IsContigIoc a b L) (hgood : IsGoodSlice G M a b) (η : V → ℝ) (v : V) :
    foldSliceUpdates G μ M L η v = sliceUpdate G μ M a b η v := by
  induction L generalizing a η with
  | nil =>
    rw [isContigIoc_nil] at hcontig
    subst hcontig
    rw [foldSliceUpdates_nil, sliceUpdate_self]
  | cons p L ih =>
    rcases hcontig with ⟨rfl, h12, hrest⟩
    rw [foldSliceUpdates_cons, ih hrest (hgood.mono (Set.Ioc_subset_Ioc_left h12)),
      sliceUpdate_subdivide h12 hrest.le hgood]

/-- Deterministic semigroup composition of `avgProcess` under time addition `t₁ + t₂`
(`0 ≤ t₁`, `0 ≤ t₂`) on any pathwise good clock configuration. -/
theorem avgProcess_add_of_isPathwiseGood {V : Type*} {G : SimpleGraph V} {d : ℕ} {r : ℝ}
    {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (μ : Sym2 V → ℝ → ℝ) (η₀ : V → ℝ) (v : V) :
    avgProcess G d r μ M (t₁ + t₂) η₀ v =
      avgProcess G d r (fun e s ↦ μ e (s + t₁)) (fun e ↦ (M e).map (fun s ↦ s - t₁)) t₂
        (avgProcess G d r μ M t₁ η₀) v := by
  classical
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
  · simp only [zero_add, add_zero]
    have hmap : (fun e : G.edgeSet ↦ (M e).map (fun s ↦ s - 0)) = M := by
      ext e s; simp
    have hη0 : avgProcess G d r μ M 0 η₀ = η₀ := by
      ext u; exact avgProcess_of_nonpos G d r μ M le_rfl η₀ u
    rw [hmap, hη0]
  · rcases eq_or_lt_of_le ht₂ with rfl | ht₂_pos
    · simp only [add_zero, avgProcess_of_nonpos G d r _ _ le_rfl]
    · let T := t₁ + t₂
      have hT_pos : 0 < T := add_pos ht₁_pos ht₂_pos
      let M_sh : G.edgeSet → Measure ℝ := fun e ↦ (M e).map (fun s ↦ s - t₁)
      have h_sh : IsPathwiseGood G d r M_sh := h.shift ht₁
      have hg12' := h.isGoodAllSlices_restrict_Ioc hr hT_pos.le
      have hg1' := h.isGoodAllSlices_restrict_Ioc hr ht₁_pos.le
      have hg2' := h_sh.isGoodAllSlices_restrict_Ioc hr ht₂_pos.le
      let S₁₂ := causalFinsetOfGoodAllSlices hg12' {v}
      let S₂ := causalFinsetOfGoodAllSlices hg2' {v}
      let F₂ := incidentEdgeFinset G (isPathwiseGood_iff.mp h).1 S₂
      let φ₂_init := chronologicalEdges F₂ M_sh 0 t₂ (fun e s ↦ μ e.val (s + t₁))
      obtain ⟨S₂_ext, hv_ext, hφ₂_rev_supp, hφ₂_rev_zero⟩ :=
        exists_finset_support_sadProfile v φ₂_init.reverse
      have hφ₂_supp : ∀ p ∈ φ₂_init, ∀ w ∈ p.1, w ∈ S₂_ext := fun p hp w hw ↦
        hφ₂_rev_supp p (List.mem_reverse.mpr hp) w hw
      let S := S₁₂ ∪ S₂ ∪ S₂_ext ∪ S₂_ext.biUnion fun u ↦ causalFinsetOfGoodAllSlices hg1' {u}
      let F := incidentEdgeFinset G (isPathwiseGood_iff.mp h).1 S
      have hF12 : incidentEdgeFinset G (hg12' 0
          (Finset.mem_range.mpr (sliceCount_pos d r T))).1 S = F := by
        ext e; simp only [F, mem_incidentEdgeFinset]
      have hF1 : incidentEdgeFinset G (hg1' 0
          (Finset.mem_range.mpr (sliceCount_pos d r t₁))).1 S = F := by
        ext e; simp only [F, mem_incidentEdgeFinset]
      have hF2 : incidentEdgeFinset G (hg2' 0
          (Finset.mem_range.mpr (sliceCount_pos d r t₂))).1 S = F := by
        ext e; simp only [F, mem_incidentEdgeFinset]
      have hF2_init : incidentEdgeFinset G (hg2' 0
          (Finset.mem_range.mpr (sliceCount_pos d r t₂))).1 S₂ = F₂ := by
        ext e; simp only [F₂, mem_incidentEdgeFinset]
      have hS₁₂_S : causalFinsetOfGoodAllSlices hg12' {v} ⊆ S :=
        Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      have hS₂_S : causalFinsetOfGoodAllSlices hg2' {v} ⊆ S :=
        Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      have hagree1 : ∀ u ∈ S₂_ext,
          avgProcess G d r μ M t₁ η₀ u =
            applyUpdates (chronologicalEdges F M 0 t₁ (fun e s ↦ μ e.val s)) η₀ u := by
        intro u hu
        have hu_S : causalFinsetOfGoodAllSlices hg1' {u} ⊆ S :=
          (Finset.subset_biUnion_of_mem
            (fun w ↦ causalFinsetOfGoodAllSlices hg1' {w}) hu).trans Finset.subset_union_right
        rw [avgProcess_eq_applyUpdates_of_sealed ht₁_pos hg1' hu_S, hF1]
      have hbridge2 :
          avgProcess G d r (fun e s ↦ μ e (s + t₁)) M_sh t₂ (avgProcess G d r μ M t₁ η₀) v =
            applyUpdates (chronologicalEdges F M_sh 0 t₂ (fun e s ↦ μ e.val (s + t₁)))
              (applyUpdates (chronologicalEdges F M 0 t₁ (fun e s ↦ μ e.val s)) η₀) v := by
        rw [avgProcess_eq_applyUpdates_of_sealed ht₂_pos hg2' Finset.Subset.rfl, hF2_init]
        change applyUpdates φ₂_init (avgProcess G d r μ M t₁ η₀) v = _
        rw [applyUpdates_eq_sum_sadProfile hv_ext hφ₂_supp]
        have hsum_eq : ∑ u ∈ S₂_ext, sadProfile u φ₂_init v * avgProcess G d r μ M t₁ η₀ u =
            ∑ u ∈ S₂_ext, sadProfile u φ₂_init v *
              applyUpdates (chronologicalEdges F M 0 t₁ (fun e s ↦ μ e.val s)) η₀ u :=
          Finset.sum_congr rfl fun u hu ↦ by rw [hagree1 u hu]
        rw [hsum_eq, ← applyUpdates_eq_sum_sadProfile hv_ext hφ₂_supp]
        have hstep_back :
            applyUpdates φ₂_init
                (applyUpdates (chronologicalEdges F M 0 t₁ (fun e s ↦ μ e.val s)) η₀) v =
              avgProcess G d r (fun e s ↦ μ e (s + t₁)) M_sh t₂
                (applyUpdates (chronologicalEdges F M 0 t₁ (fun e s ↦ μ e.val s)) η₀) v := by
          rw [avgProcess_eq_applyUpdates_of_sealed ht₂_pos hg2' Finset.Subset.rfl, hF2_init]
        rw [hstep_back, avgProcess_eq_applyUpdates_of_sealed ht₂_pos hg2' hS₂_S, hF2]
      have hfin_0T : ∀ e ∈ F, M e (Set.Ioc 0 T) < ∞ := by
        intro e he
        let K := sliceCount d r T
        have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast sliceCount_pos d r T
        have hmul : (K : ℝ) * (T / (K : ℝ)) = T := mul_div_cancel₀ T hK_pos.ne'
        calc M e (Set.Ioc 0 T)
            ≤ M e (⋃ k ∈ Finset.range K,
                Set.Ioc ((k : ℝ) * (T / (K : ℝ))) (((k : ℝ) + 1) * (T / (K : ℝ)))) :=
              measure_mono (subset_iUnion_sliceIoc (one_le_sliceCount d r T))
          _ ≤ ∑ k ∈ Finset.range K,
                M e (Set.Ioc ((k : ℝ) * (T / (K : ℝ))) (((k : ℝ) + 1) * (T / (K : ℝ)))) :=
              measure_biUnion_finset_le _ _
          _ < ∞ := by
              refine ENNReal.sum_lt_top.mpr fun k hk ↦ ?_
              have h0 := ((isGoodAllSlices_iff.mp hg12') k hk).2.2 F |>.2.1 e he
              rw [Measure.restrict_apply measurableSet_Ioc] at h0
              have hk_lt := Finset.mem_range.mp hk
              have hk1 : ((k : ℝ) + 1) ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk_lt
              have hsub_k : Set.Ioc ((k : ℝ) * (T / (K : ℝ))) (((k : ℝ) + 1) * (T / (K : ℝ))) ⊆
                  Set.Ioc 0 T := by
                refine Set.Ioc_subset_Ioc
                  (mul_nonneg (Nat.cast_nonneg k) (div_nonneg hT_pos.le hK_pos.le)) ?_
                calc ((k : ℝ) + 1) * (T / (K : ℝ))
                    ≤ (K : ℝ) * (T / (K : ℝ)) :=
                      mul_le_mul_of_nonneg_right hk1 (div_nonneg hT_pos.le hK_pos.le)
                  _ = T := hmul
              rwa [Set.inter_eq_left.mpr hsub_k] at h0
      have hfin_t₁T : ∀ e ∈ F, M e (Set.Ioc t₁ (t₁ + t₂)) < ∞ := fun e he ↦
        (measure_mono (Set.Ioc_subset_Ioc_left ht₁_pos.le)).trans_lt (hfin_0T e he)
      have hcongr_pos :
          chronologicalEdges F M_sh 0 t₂ (fun e s ↦ μ e.val (s + t₁)) =
            chronologicalEdges F (fun e ↦ ((M e).map (fun s ↦ s - t₁)).restrict (Set.Ioi 0))
              0 t₂ (fun e s ↦ μ e.val (s + t₁)) := by
        refine chronologicalEdges_congr (fun e _ s hs ↦ ?_) _
        rw [Measure.restrict_apply (measurableSet_singleton s), Set.singleton_inter_of_mem hs.1]
      rw [avgProcess_eq_applyUpdates_of_sealed hT_pos hg12' hS₁₂_S, hF12, hbridge2,
        hcongr_pos, chronologicalEdges_shift_Ioc F M hfin_t₁T (fun e s ↦ μ e.val s),
        ← applyUpdates_append,
        ← chronologicalEdges_append ht₁_pos.le (le_add_of_nonneg_right ht₂_pos.le) hfin_0T]

/-- Local finite representation on any interval `[t₁, t₂]` (`0 ≤ t₁ ≤ t₂`): for any finite target
set `B₀`, there exists a finite set `S ⊇ B₀` such that `avgProcess` at time `t₂` on `B₀` agrees
with applying the chronological updates on `incidentEdgeFinset G h.1 S` over `(t₁, t₂]` to the
time-`t₁` state. -/
theorem avgProcess_eq_applyUpdates_interval_of_isPathwiseGood {V : Type*} {G : SimpleGraph V}
    {d : ℕ} {r : ℝ} {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (B₀ : Finset V) :
    ∃ S : Finset V, B₀ ⊆ S ∧ ∀ v ∈ B₀, ∀ (μ : Sym2 V → ℝ → ℝ) (η₀ : V → ℝ),
      avgProcess G d r μ M t₂ η₀ v =
        applyUpdates
          (chronologicalEdges (incidentEdgeFinset G (isPathwiseGood_iff.mp h).1 S) M t₁ t₂
            (fun e s ↦ μ e.val s))
          (avgProcess G d r μ M t₁ η₀) v := by
  classical
  let M_sh : G.edgeSet → Measure ℝ := fun e ↦ (M e).map (fun s ↦ s - t₁)
  have h_sh : IsPathwiseGood G d r M_sh := h.shift ht₁
  let Δ := t₂ - t₁
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr ht₁₂
  let hg2 := h_sh.isGoodAllSlices_restrict_Ioc hr hΔ
  let S := B₀.biUnion fun w ↦ causalFinsetOfGoodAllSlices hg2 {w}
  have hB₀_S : B₀ ⊆ S := fun v hv ↦
    Finset.mem_biUnion.mpr ⟨v, hv,
      subset_causalFinsetOfGoodAllSlices hg2 {v} (Finset.mem_singleton_self v)⟩
  refine ⟨S, hB₀_S, fun v hv μ η₀ ↦ ?_⟩
  rcases eq_or_lt_of_le ht₁₂ with rfl | ht₁₂_lt
  · rw [chronologicalEdges_self, applyUpdates_nil]
  · have hΔ_pos : 0 < Δ := sub_pos.mpr ht₁₂_lt
    have ht₂_eq : t₁ + Δ = t₂ := add_sub_cancel t₁ t₂
    have hadd := avgProcess_add_of_isPathwiseGood h hr ht₁ hΔ μ η₀ v
    rw [ht₂_eq] at hadd
    rw [hadd]
    have hsub_v : causalFinsetOfGoodAllSlices hg2 {v} ⊆ S :=
      Finset.subset_biUnion_of_mem (fun w ↦ causalFinsetOfGoodAllSlices hg2 {w}) hv
    rw [avgProcess_eq_applyUpdates_of_sealed hΔ_pos hg2 hsub_v (fun e s ↦ μ e (s + t₁))
      (avgProcess G d r μ M t₁ η₀)]
    let F := incidentEdgeFinset G (isPathwiseGood_iff.mp h).1 S
    have hF_eq : incidentEdgeFinset G ((isGoodAllSlices_iff.mp hg2) 0
        (Finset.mem_range.mpr (sliceCount_pos d r Δ))).1 S = F := by
      ext e; simp only [F, mem_incidentEdgeFinset]
    rw [hF_eq]
    have hfin_t₁₂ : ∀ e ∈ F, M e (Set.Ioc t₁ (t₁ + Δ)) < ∞ := by
      intro e he
      rw [ht₂_eq]
      let K := sliceCount d r Δ
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast sliceCount_pos d r Δ
      have hmul : (K : ℝ) * (Δ / (K : ℝ)) = Δ := mul_div_cancel₀ Δ hK_pos.ne'
      have hcov : Set.Ioc t₁ t₂ ⊆ ⋃ k ∈ Finset.range K,
          Set.Ioc (t₁ + (k : ℝ) * (Δ / (K : ℝ))) (t₁ + ((k : ℝ) + 1) * (Δ / (K : ℝ))) := by
        intro s hs
        have hs0 : s - t₁ ∈ Set.Ioc 0 Δ := ⟨sub_pos.mpr hs.1, sub_le_sub_right hs.2 t₁⟩
        obtain ⟨k, hk, hsk⟩ := Set.mem_iUnion₂.mp
          (subset_iUnion_sliceIoc (T := Δ) (one_le_sliceCount d r Δ) hs0)
        refine Set.mem_iUnion₂.mpr ⟨k, hk, ?_⟩
        simp only [Set.mem_Ioc] at hsk ⊢
        exact ⟨by linarith [hsk.1], by linarith [hsk.2]⟩
      calc M e (Set.Ioc t₁ t₂)
          ≤ M e (⋃ k ∈ Finset.range K,
              Set.Ioc (t₁ + (k : ℝ) * (Δ / (K : ℝ))) (t₁ + ((k : ℝ) + 1) * (Δ / (K : ℝ)))) :=
            measure_mono hcov
        _ ≤ ∑ k ∈ Finset.range K,
              M e (Set.Ioc (t₁ + (k : ℝ) * (Δ / (K : ℝ)))
                (t₁ + ((k : ℝ) + 1) * (Δ / (K : ℝ)))) :=
            measure_biUnion_finset_le _ _
        _ < ∞ := by
            refine ENNReal.sum_lt_top.mpr fun k hk ↦ ?_
            have h0 := ((isGoodAllSlices_iff.mp hg2) k hk).2.2 F |>.2.1 e he
            rw [Measure.restrict_apply measurableSet_Ioc] at h0
            have hk_lt := Finset.mem_range.mp hk
            have hk1 : ((k : ℝ) + 1) ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk_lt
            have hsub_k : Set.Ioc ((k : ℝ) * (Δ / (K : ℝ))) (((k : ℝ) + 1) * (Δ / (K : ℝ))) ⊆
                Set.Ioc 0 Δ := by
              refine Set.Ioc_subset_Ioc
                (mul_nonneg (Nat.cast_nonneg k) (div_nonneg hΔ hK_pos.le)) ?_
              calc ((k : ℝ) + 1) * (Δ / (K : ℝ))
                  ≤ (K : ℝ) * (Δ / (K : ℝ)) :=
                    mul_le_mul_of_nonneg_right hk1 (div_nonneg hΔ hK_pos.le)
                _ = Δ := hmul
            rw [Set.inter_eq_left.mpr hsub_k] at h0
            have hm_sub : Measurable (fun s : ℝ ↦ s - t₁) := measurable_id.sub measurable_const
            dsimp [M_sh] at h0
            rw [Measure.map_apply hm_sub measurableSet_Ioc] at h0
            convert h0 using 2
            ext s
            simp only [Set.mem_preimage, Set.mem_Ioc]
            constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hcongr_pos :
        chronologicalEdges F M_sh 0 Δ (fun e s ↦ μ e.val (s + t₁)) =
          chronologicalEdges F (fun e ↦ ((M e).map (fun s ↦ s - t₁)).restrict (Set.Ioi 0))
            0 Δ (fun e s ↦ μ e.val (s + t₁)) := by
      refine chronologicalEdges_congr (fun e _ s hs ↦ ?_) _
      rw [Measure.restrict_apply (measurableSet_singleton s), Set.singleton_inter_of_mem hs.1]
    rw [hcongr_pos, chronologicalEdges_shift_Ioc F M hfin_t₁₂ (fun e s ↦ μ e.val s), ht₂_eq]

end SliceSubdivisionAndSemigroup

section PathwiseSADKernel

private theorem applyUpdates_chronologicalEdges_eq_zero_of_notMem {V : Type*} {G : SimpleGraph V}
    {F : Finset G.edgeSet} {M : G.edgeSet → Measure ℝ} {a b : ℝ}
    (hfin : ∀ u : V, (sliceCluster G M a b u).Finite) {B : Finset V}
    (μ : G.edgeSet → ℝ → ℝ) {η : V → ℝ} (hη : ∀ u ∉ B, η u = 0)
    {v : V} (hv : ∀ u ∈ B, v ∉ sliceCluster G M a b u) :
    applyUpdates (chronologicalEdges F M a b μ) η v = 0 := by
  classical
  let B' : Finset V := B.biUnion fun u ↦ (hfin u).toFinset
  have hv_B' : v ∉ B' := by
    dsimp only [B']
    rw [Finset.mem_biUnion]
    rintro ⟨u, hu, hvu⟩
    rw [Set.Finite.mem_toFinset] at hvu
    exact hv u hu hvu
  have hB_B' : B ⊆ B' := fun x hx ↦
    Finset.mem_biUnion.mpr ⟨x, hx, (hfin x).mem_toFinset.mpr (SimpleGraph.Reachable.refl x)⟩
  have hsealed : IsSealedFinset G M a b B' := by
    intro u hu w hw
    dsimp only [B'] at hu
    rw [Finset.mem_biUnion] at hu
    obtain ⟨u₀, hu₀, hu_reach⟩ := hu
    rw [Set.Finite.mem_toFinset] at hu_reach
    rw [sliceCluster_def, Set.mem_ofPred_eq] at hw
    change w ∈ B'
    dsimp only [B']
    rw [Finset.mem_biUnion]
    exact ⟨u₀, hu₀, (hfin u₀).mem_toFinset.mpr (hu_reach.trans hw)⟩
  have hgen : ∀ (φ : List (Sym2 V × ℝ)) (η₀ : V → ℝ),
      (∀ p ∈ φ, ∃ e : G.edgeSet, p.1 = e.val ∧ 0 < M e (Set.Ioc a b)) →
      (∀ u ∉ B', η₀ u = 0) →
      ∀ w ∉ B', applyUpdates φ η₀ w = 0 := by
    intro φ
    induction φ with
    | nil => intro η₀ _ hη₀ w hw; exact hη₀ w hw
    | cons p φ ih =>
      intro η₀ hφ hη₀ w hw
      rw [applyUpdates_cons]
      refine ih (edgeUpdate p.1 p.2 η₀) (fun q hq ↦ hφ q (List.mem_cons_of_mem p hq))
        (fun z hz ↦ ?_) w hw
      obtain ⟨e, he_eq, hpos⟩ := hφ p List.mem_cons_self
      rcases e with ⟨e_val, he_adj⟩
      dsimp only at he_eq
      rw [he_eq]
      induction e_val using Sym2.ind with
      | _ a₁ a₂ =>
        have hadj_s : (sliceGraph G M a b).Adj a₁ a₂ := ⟨he_adj, hpos⟩
        by_cases hza₁ : z = a₁
        · subst hza₁
          have hmem_a₂ : z ∈ sliceCluster G M a b a₂ := hadj_s.symm.reachable
          have ha₂ : a₂ ∉ B' := fun ha₂B ↦ hz (hsealed a₂ ha₂B hmem_a₂)
          by_cases hza₂ : z = a₂
          · subst hza₂; simp [hη₀ z hz]
          · simp [edgeUpdate_sym2_left hza₂, hη₀ z hz, hη₀ a₂ ha₂]
        · by_cases hza₂ : z = a₂
          · subst a₂
            have hmem_a₁ : z ∈ sliceCluster G M a b a₁ := hadj_s.reachable
            have ha₁ : a₁ ∉ B' := fun ha₁B ↦ hz (hsealed a₁ ha₁B hmem_a₁)
            simp [edgeUpdate_sym2_right (Ne.symm hza₁), hη₀ a₁ ha₁, hη₀ z hz]
          · have hnot : z ∉ s(a₁, a₂) := by
              rw [Sym2.mem_iff]; push Not; exact ⟨hza₁, hza₂⟩
            rw [edgeUpdate_of_notMem hnot]
            exact hη₀ z hz
  refine hgen _ η (fun p hp ↦ ?_) (fun u hu ↦ hη u fun huB ↦ hu (hB_B' huB)) v hv_B'
  obtain ⟨e, _, s, _, rfl, hpos⟩ := mem_chronologicalEdges_imp hp
  exact ⟨e, rfl, hpos⟩

private noncomputable def forwardCausalFinsetOfGoodAllSlices {V : Type*} {G : SimpleGraph V}
    {d : ℕ} {r t : ℝ} {M : G.edgeSet → Measure ℝ}
    (hgood : IsGoodAllSlices G d r M t) (B₀ : Finset V) : Finset V := by
  classical
  let K := sliceCount d r t
  let buildFwd : ℕ → Finset V :=
    Nat.rec B₀ fun k rec ↦
      if hk : k < K then
        rec.biUnion fun w ↦ ((isGoodAllSlices_iff.mp hgood) k (Finset.mem_range.mpr hk)).2.1 w
          |>.toFinset
      else rec
  exact buildFwd K

private theorem sadProfile_chronologicalEdges_eq_zero_of_notMem_forward {V : Type*}
    {G : SimpleGraph V} {d : ℕ} {r t : ℝ} (ht : 0 < t)
    {M : G.edgeSet → Measure ℝ}
    (hgood' : IsGoodAllSlices G d r (fun e ↦ (M e).restrict (Set.Ioc 0 t)) t)
    (F : Finset G.edgeSet) (μ : Sym2 V → ℝ → ℝ) {u v : V}
    (hv : v ∉ forwardCausalFinsetOfGoodAllSlices hgood' {u}) :
    sadProfile u (chronologicalEdges F M 0 t (fun e s ↦ μ e.val s)) v = 0 := by
  classical
  let M₀ : G.edgeSet → Measure ℝ := fun e ↦ (M e).restrict (Set.Ioc 0 t)
  let K := sliceCount d r t
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast sliceCount_pos d r t
  have hstep : 0 ≤ t / (K : ℝ) := div_nonneg ht.le hK_pos.le
  have hmul : (K : ℝ) * (t / (K : ℝ)) = t := mul_div_cancel₀ t hK_pos.ne'
  let a (k : ℕ) : ℝ := (k : ℝ) * (t / (K : ℝ))
  let b (k : ℕ) : ℝ := ((k : ℝ) + 1) * (t / (K : ℝ))
  let buildFwd : ℕ → Finset V :=
    Nat.rec {u} fun k rec ↦
      if hk : k < K then
        rec.biUnion fun w ↦ ((isGoodAllSlices_iff.mp hgood') k (Finset.mem_range.mpr hk)).2.1 w
          |>.toFinset
      else rec
  have hfin_0t : ∀ e ∈ F, M e (Set.Ioc 0 t) < ∞ := by
    intro e he
    calc M e (Set.Ioc 0 t)
        ≤ M e (⋃ k ∈ Finset.range K, Set.Ioc (a k) (b k)) :=
          measure_mono (subset_iUnion_sliceIoc (one_le_sliceCount d r t))
      _ ≤ ∑ k ∈ Finset.range K, M e (Set.Ioc (a k) (b k)) := measure_biUnion_finset_le _ _
      _ < ∞ := by
          refine ENNReal.sum_lt_top.mpr fun k hk ↦ ?_
          have h0 := ((isGoodAllSlices_iff.mp hgood') k hk).2.2 F |>.2.1 e he
          rw [Measure.restrict_apply measurableSet_Ioc] at h0
          have hk_lt := Finset.mem_range.mp hk
          have hk1 : ((k : ℝ) + 1) ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk_lt
          have hsub_k : Set.Ioc (a k) (b k) ⊆ Set.Ioc 0 t := by
            refine Set.Ioc_subset_Ioc (mul_nonneg (Nat.cast_nonneg k) hstep) ?_
            calc ((k : ℝ) + 1) * (t / (K : ℝ))
                ≤ (K : ℝ) * (t / (K : ℝ)) := mul_le_mul_of_nonneg_right hk1 hstep
              _ = t := hmul
          rwa [Set.inter_eq_left.mpr hsub_k] at h0
  have hstep_gen : ∀ (m : ℕ) (hm : m ≤ K) (w : V), w ∉ buildFwd m →
      applyUpdates (chronologicalEdges F M 0 (a m) (fun e s ↦ μ e.val s))
        (diracProfile u) w = 0 := by
    intro m
    induction m with
    | zero =>
      intro _ w hw
      have hwa : a 0 = 0 := by dsimp [a]; simp
      rw [hwa, chronologicalEdges_self, applyUpdates_nil]
      have h0 : buildFwd 0 = {u} := rfl
      rw [h0, Finset.mem_singleton] at hw
      exact diracProfile_of_ne hw
    | succ m ih =>
      intro hm w hw
      have hm_lt : m < K := Nat.lt_of_succ_le hm
      have ha_le : 0 ≤ a m := mul_nonneg (Nat.cast_nonneg m) hstep
      have hab_le : a m ≤ b m := by dsimp [a, b]; nlinarith
      have hb_eq : b m = a (m + 1) := by dsimp [a, b]; push_cast; ring
      have hfin_bm : ∀ e ∈ F, M e (Set.Ioc 0 (b m)) < ∞ := by
        intro e he
        have hm1 : ((m : ℝ) + 1) ≤ (K : ℝ) := by exact_mod_cast hm
        have hle_t : b m ≤ t := by
          dsimp [b]
          calc ((m : ℝ) + 1) * (t / (K : ℝ))
              ≤ (K : ℝ) * (t / (K : ℝ)) := mul_le_mul_of_nonneg_right hm1 hstep
            _ = t := hmul
        exact (measure_mono (Set.Ioc_subset_Ioc_right hle_t)).trans_lt (hfin_0t e he)
      rw [← hb_eq, chronologicalEdges_append ha_le hab_le hfin_bm, applyUpdates_append]
      have hcongr_M :
          chronologicalEdges F M (a m) (b m) (fun e s ↦ μ e.val s) =
            chronologicalEdges F M₀ (a m) (b m) (fun e s ↦ μ e.val s) := by
        refine chronologicalEdges_congr (fun e _ s hs ↦ ?_) _
        have hm1 : ((m : ℝ) + 1) ≤ (K : ℝ) := by exact_mod_cast hm
        have hle_t : b m ≤ t := by
          dsimp [b]
          calc ((m : ℝ) + 1) * (t / (K : ℝ))
              ≤ (K : ℝ) * (t / (K : ℝ)) := mul_le_mul_of_nonneg_right hm1 hstep
            _ = t := hmul
        dsimp [M₀]
        rw [Measure.restrict_apply (measurableSet_singleton s),
          Set.singleton_inter_of_mem
            (Set.mem_Ioc.mpr ⟨lt_of_le_of_lt ha_le hs.1, hs.2.trans hle_t⟩)]
      rw [hcongr_M]
      have hw' : ∀ z ∈ buildFwd m,
          w ∉ sliceCluster G M₀ (a m) (b m) z := by
        intro z hzB hzw
        apply hw
        simp only [buildFwd, hm_lt, ↓reduceDIte, Finset.mem_biUnion, Set.Finite.mem_toFinset]
        exact ⟨z, hzB, hzw⟩
      exact applyUpdates_chronologicalEdges_eq_zero_of_notMem
        ((isGoodAllSlices_iff.mp hgood') m (Finset.mem_range.mpr hm_lt)).2.1
        (fun e s ↦ μ e.val s) (ih (Nat.le_of_succ_le hm)) hw'
  rw [sadProfile_def]
  have h := hstep_gen K le_rfl v hv
  have haK : a K = t := hmul
  rwa [haK] at h

/-- Nonnegativity of `sadKernel` on any pathwise good clock configuration when edge weights lie
in `[0, 1 / 2]`. -/
theorem sadKernel_nonneg_of_isPathwiseGood {V : Type*} {G : SimpleGraph V} {d : ℕ} {r : ℝ}
    {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    {μ : Sym2 V → ℝ → ℝ} (hμ : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) (1 / 2))
    (t : ℝ) (u v : V) :
    0 ≤ sadKernel G d r μ M t u v := by
  rcases le_or_gt t 0 with ht | ht
  · rw [sadKernel_of_nonpos G d r μ M ht]
    by_cases huv : v = u
    · subst huv; simp
    · simp [huv]
  · have hgood' := h.isGoodAllSlices_restrict_Ioc hr ht.le
    rw [sadKernel_eq_avgProcess_dirac,
      avgProcess_eq_applyUpdates_of_sealed ht hgood' Finset.Subset.rfl, ← sadProfile_def]
    refine sadProfile_nonneg u (fun p hp ↦ ?_) v
    obtain ⟨e, _, s, _, rfl, _⟩ := mem_chronologicalEdges_imp hp
    exact ⟨(hμ e.val s).1, (hμ e.val s).2.trans (by norm_num)⟩

/-- Upper bound `sadKernel ≤ 1` on any pathwise good clock configuration when edge weights lie
in `[0, 1 / 2]`. -/
theorem sadKernel_le_one_of_isPathwiseGood {V : Type*} {G : SimpleGraph V} {d : ℕ} {r : ℝ}
    {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    {μ : Sym2 V → ℝ → ℝ} (hμ : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) (1 / 2))
    (t : ℝ) (u v : V) :
    sadKernel G d r μ M t u v ≤ 1 := by
  rcases le_or_gt t 0 with ht | ht
  · rw [sadKernel_of_nonpos G d r μ M ht]
    by_cases huv : v = u
    · subst huv; simp
    · simp [huv]
  · have hgood' := h.isGoodAllSlices_restrict_Ioc hr ht.le
    rw [sadKernel_eq_avgProcess_dirac,
      avgProcess_eq_applyUpdates_of_sealed ht hgood' Finset.Subset.rfl, ← sadProfile_def]
    refine sadProfile_le_one u (fun p hp ↦ ?_) v
    obtain ⟨e, _, s, _, rfl, _⟩ := mem_chronologicalEdges_imp hp
    exact ⟨(hμ e.val s).1, (hμ e.val s).2.trans (by norm_num)⟩

/-- Deterministic continuous-time Gollin et al. inverse-distance bound (Theorem 2.1): for any
pathwise good clock configuration and weights in `[0, 1 / 2]`,
`sadKernel G d r μ M t u v ≤ 1 / (G.dist u v + 1)`. -/
theorem sadKernel_le_inv_dist_add_one_of_isPathwiseGood {V : Type*} {G : SimpleGraph V}
    {d : ℕ} {r : ℝ} {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    {μ : Sym2 V → ℝ → ℝ} (hμ : ∀ e s, μ e s ∈ Set.Icc (0 : ℝ) (1 / 2))
    (t : ℝ) (u v : V) :
    sadKernel G d r μ M t u v ≤ 1 / ((G.dist u v : ℝ) + 1) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [sadKernel_of_nonpos G d r μ M ht]
    by_cases huv : v = u
    · subst huv; simp
    · simp only [diracProfile_of_ne huv]
      positivity
  · have hgood' := h.isGoodAllSlices_restrict_Ioc hr ht.le
    rw [sadKernel_eq_avgProcess_dirac,
      avgProcess_eq_applyUpdates_of_sealed ht hgood' Finset.Subset.rfl, ← sadProfile_def]
    refine sadProfile_le_inv_dist_add_one G u v fun p hp ↦ ?_
    obtain ⟨e, _, s, _, rfl, _⟩ := mem_chronologicalEdges_imp hp
    exact ⟨e.2, hμ e.val s⟩

/-- Finite left-support of `sadKernel` under `IsPathwiseGood`: `{u | 0 < sadKernel ... t u v}` is
finite for every `t : ℝ` and `v : V`. -/
theorem finite_support_sadKernel_left_of_isPathwiseGood {V : Type*} {G : SimpleGraph V}
    {d : ℕ} {r : ℝ} {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    (μ : Sym2 V → ℝ → ℝ) (t : ℝ) (v : V) :
    {u : V | 0 < sadKernel G d r μ M t u v}.Finite := by
  rcases le_or_gt t 0 with ht | ht
  · refine (Set.finite_singleton v).subset fun u hu ↦ ?_
    simp only [sadKernel_of_nonpos G d r μ M ht, Set.mem_ofPred_eq] at hu
    by_contra huv
    rw [diracProfile_of_ne (Ne.symm huv)] at hu
    exact lt_irrefl 0 hu
  · have hgood' := h.isGoodAllSlices_restrict_Ioc hr ht.le
    let F := incidentEdgeFinset G (isPathwiseGood_iff.mp h).1
      (causalFinsetOfGoodAllSlices hgood' {v})
    let φ := chronologicalEdges F M 0 t (fun e s ↦ μ e.val s)
    obtain ⟨S', _, _, hφ_rev_zero⟩ := exists_finset_support_sadProfile v φ.reverse
    refine S'.finite_toSet.subset fun u hu ↦ ?_
    by_contra huS
    have h0 := hφ_rev_zero u huS
    rw [sadProfile_reverse_eq] at h0
    simp only [Set.mem_ofPred_eq] at hu
    rw [sadKernel_eq_avgProcess_dirac,
      avgProcess_eq_applyUpdates_of_sealed ht hgood' Finset.Subset.rfl, ← sadProfile_def] at hu
    change 0 < sadProfile u φ v at hu
    linarith

/-- Unit total left-mass of `sadKernel` under `IsPathwiseGood`: `∑' u, sadKernel ... t u v = 1`. -/
theorem tsum_sadKernel_left_eq_one_of_isPathwiseGood {V : Type*} {G : SimpleGraph V}
    {d : ℕ} {r : ℝ} {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    (μ : Sym2 V → ℝ → ℝ) (t : ℝ) (v : V) :
    ∑' u : V, sadKernel G d r μ M t u v = 1 := by
  rcases le_or_gt t 0 with ht | ht
  · rw [tsum_eq_single v]
    · simp [sadKernel_of_nonpos G d r μ M ht]
    · intro u huv
      simp [sadKernel_of_nonpos G d r μ M ht, Ne.symm huv]
  · have hgood' := h.isGoodAllSlices_restrict_Ioc hr ht.le
    let F := incidentEdgeFinset G (isPathwiseGood_iff.mp h).1
      (causalFinsetOfGoodAllSlices hgood' {v})
    let φ := chronologicalEdges F M 0 t (fun e s ↦ μ e.val s)
    obtain ⟨S', hv', hφ_rev_supp, hφ_rev_zero⟩ := exists_finset_support_sadProfile v φ.reverse
    have hsad_eq : ∀ u : V, sadKernel G d r μ M t u v = sadProfile v φ.reverse u := fun u ↦ by
      rw [sadKernel_eq_avgProcess_dirac,
        avgProcess_eq_applyUpdates_of_sealed ht hgood' Finset.Subset.rfl, sadProfile_reverse_eq]
      rfl
    rw [tsum_eq_sum (s := S') fun u hu ↦ by rw [hsad_eq u, hφ_rev_zero u hu]]
    calc ∑ u ∈ S', sadKernel G d r μ M t u v
        = ∑ u ∈ S', sadProfile v φ.reverse u := Finset.sum_congr rfl fun u _ ↦ hsad_eq u
      _ = 1 := sum_sadProfile_eq_one hv' hφ_rev_supp

/-- Finite right-support of `sadKernel` under `IsPathwiseGood`: `{v | 0 < sadKernel ... t u v}` is
finite for every `t : ℝ` and `u : V`. -/
theorem finite_support_sadKernel_right_of_isPathwiseGood {V : Type*} {G : SimpleGraph V}
    {d : ℕ} {r : ℝ} {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    (μ : Sym2 V → ℝ → ℝ) (t : ℝ) (u : V) :
    {v : V | 0 < sadKernel G d r μ M t u v}.Finite := by
  rcases le_or_gt t 0 with ht | ht
  · refine (Set.finite_singleton u).subset fun v hv ↦ ?_
    simp only [sadKernel_of_nonpos G d r μ M ht, Set.mem_ofPred_eq] at hv
    by_contra hvu
    rw [diracProfile_of_ne hvu] at hv
    exact lt_irrefl 0 hv
  · have hgood' := h.isGoodAllSlices_restrict_Ioc hr ht.le
    let S_fwd := forwardCausalFinsetOfGoodAllSlices hgood' {u}
    refine S_fwd.finite_toSet.subset fun v hv ↦ ?_
    by_contra hvS
    let F := incidentEdgeFinset G (isPathwiseGood_iff.mp h).1
      (causalFinsetOfGoodAllSlices hgood' {v})
    have h0 := sadProfile_chronologicalEdges_eq_zero_of_notMem_forward ht hgood' F μ hvS
    simp only [Set.mem_ofPred_eq] at hv
    rw [sadKernel_eq_avgProcess_dirac,
      avgProcess_eq_applyUpdates_of_sealed ht hgood' Finset.Subset.rfl, ← sadProfile_def] at hv
    change 0 < sadProfile u (chronologicalEdges F M 0 t (fun e s ↦ μ e.val s)) v at hv
    linarith

/-- Unit total right-mass of `sadKernel` under `IsPathwiseGood`: `∑' v, sadKernel ... t u v = 1`. -/
theorem tsum_sadKernel_right_eq_one_of_isPathwiseGood {V : Type*} {G : SimpleGraph V}
    {d : ℕ} {r : ℝ} {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    (μ : Sym2 V → ℝ → ℝ) (t : ℝ) (u : V) :
    ∑' v : V, sadKernel G d r μ M t u v = 1 := by
  classical
  rcases le_or_gt t 0 with ht | ht
  · rw [tsum_eq_single u]
    · simp [sadKernel_of_nonpos G d r μ M ht]
    · intro v hvu
      simp [sadKernel_of_nonpos G d r μ M ht, hvu]
  · have hgood' := h.isGoodAllSlices_restrict_Ioc hr ht.le
    let S_fwd := forwardCausalFinsetOfGoodAllSlices hgood' {u}
    let S := S_fwd ∪ S_fwd.biUnion fun w ↦ causalFinsetOfGoodAllSlices hgood' {w}
    let F := incidentEdgeFinset G (isPathwiseGood_iff.mp h).1 S
    let φ := chronologicalEdges F M 0 t (fun e s ↦ μ e.val s)
    obtain ⟨S_ext, hu_ext, hφ_supp, hφ_zero⟩ := exists_finset_support_sadProfile u φ
    have hsad_eq_all : ∀ v : V, sadKernel G d r μ M t u v = sadProfile u φ v := by
      intro v
      by_cases hv : v ∈ S_fwd
      · have hsub_v : causalFinsetOfGoodAllSlices hgood' {v} ⊆ S :=
          (Finset.subset_biUnion_of_mem
            (fun w ↦ causalFinsetOfGoodAllSlices hgood' {w}) hv).trans Finset.subset_union_right
        rw [sadKernel_eq_avgProcess_dirac, avgProcess_eq_applyUpdates_of_sealed ht hgood' hsub_v]
        rfl
      · have hv_back : v ∉ S_fwd := hv
        let F_v := incidentEdgeFinset G (isPathwiseGood_iff.mp h).1
          (causalFinsetOfGoodAllSlices hgood' {v})
        have h0_left :=
          sadProfile_chronologicalEdges_eq_zero_of_notMem_forward ht hgood' F_v μ hv_back
        have h0_right :=
          sadProfile_chronologicalEdges_eq_zero_of_notMem_forward ht hgood' F μ hv_back
        rw [sadKernel_eq_avgProcess_dirac,
          avgProcess_eq_applyUpdates_of_sealed ht hgood' Finset.Subset.rfl]
        change sadProfile u (chronologicalEdges F_v M 0 t (fun e s ↦ μ e.val s)) v =
          sadProfile u φ v
        rw [h0_left, h0_right]
    rw [tsum_eq_sum (s := S_ext) fun v hv ↦ by rw [hsad_eq_all v, hφ_zero v hv]]
    calc ∑ v ∈ S_ext, sadKernel G d r μ M t u v
        = ∑ v ∈ S_ext, sadProfile u φ v := Finset.sum_congr rfl fun v _ ↦ hsad_eq_all v
      _ = 1 := sum_sadProfile_eq_one hu_ext hφ_supp

/-- Deterministic pathwise SAD duality: on any pathwise good clock configuration (`0 ≤ r`,
`0 ≤ t`), `avgProcess` at `v` equals the sum of initial values weighted by `sadKernel`. -/
theorem avgProcess_eq_tsum_sadKernel_of_isPathwiseGood {V : Type*} {G : SimpleGraph V}
    {d : ℕ} {r : ℝ} {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    {t : ℝ} (ht : 0 ≤ t) (μ : Sym2 V → ℝ → ℝ) (η₀ : V → ℝ) (v : V) :
    avgProcess G d r μ M t η₀ v = ∑' u : V, sadKernel G d r μ M t u v * η₀ u := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [avgProcess_of_nonpos G d r μ M le_rfl, tsum_eq_single v]
    · simp [sadKernel_of_nonpos G d r μ M le_rfl]
    · intro u huv
      simp [sadKernel_of_nonpos G d r μ M le_rfl, Ne.symm huv]
  · have hgood' := h.isGoodAllSlices_restrict_Ioc hr ht_pos.le
    let F := incidentEdgeFinset G (isPathwiseGood_iff.mp h).1
      (causalFinsetOfGoodAllSlices hgood' {v})
    let φ := chronologicalEdges F M 0 t (fun e s ↦ μ e.val s)
    obtain ⟨S', hv', hφ_rev_supp, hφ_rev_zero⟩ := exists_finset_support_sadProfile v φ.reverse
    have hφ_supp : ∀ p ∈ φ, ∀ w ∈ p.1, w ∈ S' := fun p hp w hw ↦
      hφ_rev_supp p (List.mem_reverse.mpr hp) w hw
    have hsad_eq : ∀ u : V, sadKernel G d r μ M t u v = sadProfile u φ v := fun u ↦ by
      rw [sadKernel_eq_avgProcess_dirac,
        avgProcess_eq_applyUpdates_of_sealed ht_pos hgood' Finset.Subset.rfl]
      rfl
    have hvanish : ∀ u ∉ S', sadKernel G d r μ M t u v = 0 := fun u hu ↦ by
      rw [hsad_eq u, ← sadProfile_reverse_eq]
      exact hφ_rev_zero u hu
    rw [avgProcess_eq_applyUpdates_of_sealed ht_pos hgood' Finset.Subset.rfl,
      applyUpdates_eq_sum_sadProfile hv' hφ_supp,
      tsum_eq_sum (s := S') fun u hu ↦ by rw [hvanish u hu, zero_mul]]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [hsad_eq u]

/-- Chapman–Kolmogorov semigroup identity for `sadKernel` under time addition `t₁ + t₂`
(`0 ≤ t₁`, `0 ≤ t₂`) on any pathwise good clock configuration. -/
theorem sadKernel_add_of_isPathwiseGood {V : Type*} {G : SimpleGraph V} {d : ℕ} {r : ℝ}
    {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (μ : Sym2 V → ℝ → ℝ) (u v : V) :
    sadKernel G d r μ M (t₁ + t₂) u v =
      ∑' w : V, sadKernel G d r μ M t₁ u w *
        sadKernel G d r (fun e s ↦ μ e (s + t₁)) (fun e ↦ (M e).map (fun s ↦ s - t₁)) t₂ w v := by
  rw [sadKernel_eq_avgProcess_dirac,
    avgProcess_add_of_isPathwiseGood h hr ht₁ ht₂ μ (diracProfile u) v,
    avgProcess_eq_tsum_sadKernel_of_isPathwiseGood (h.shift ht₁) hr ht₂]
  refine tsum_congr fun w ↦ ?_
  rw [← sadKernel_eq_avgProcess_dirac, mul_comm]

/-- Equivariance of `avgProcess` under subtracting a global constant `c : ℝ` on any pathwise
good clock configuration. -/
theorem avgProcess_sub_const_of_isPathwiseGood {V : Type*} {G : SimpleGraph V} {d : ℕ} {r : ℝ}
    {M : G.edgeSet → Measure ℝ} (h : IsPathwiseGood G d r M) (hr : 0 ≤ r)
    {t : ℝ} (ht : 0 ≤ t) (μ : Sym2 V → ℝ → ℝ) (η₀ : V → ℝ) (c : ℝ) (v : V) :
    avgProcess G d r μ M t (fun u ↦ η₀ u - c) v = avgProcess G d r μ M t η₀ v - c := by
  have hex_S : ∃ S : Finset V, ∀ u ∉ S, sadKernel G d r μ M t u v = 0 := by
    rcases le_or_gt t 0 with ht0 | ht0
    · refine ⟨{v}, fun u hu ↦ ?_⟩
      rw [Finset.mem_singleton] at hu
      rw [sadKernel_of_nonpos G d r μ M ht0, diracProfile_of_ne (Ne.symm hu)]
    · have hgood' := h.isGoodAllSlices_restrict_Ioc hr ht0.le
      let F := incidentEdgeFinset G (isPathwiseGood_iff.mp h).1
        (causalFinsetOfGoodAllSlices hgood' {v})
      let φ := chronologicalEdges F M 0 t (fun e s ↦ μ e.val s)
      obtain ⟨S', _, _, hφ_rev_zero⟩ := exists_finset_support_sadProfile v φ.reverse
      refine ⟨S', fun u hu ↦ ?_⟩
      rw [sadKernel_eq_avgProcess_dirac,
        avgProcess_eq_applyUpdates_of_sealed ht0 hgood' Finset.Subset.rfl]
      change sadProfile u φ v = 0
      rw [← sadProfile_reverse_eq]
      exact hφ_rev_zero u hu
  obtain ⟨S, hvanish⟩ := hex_S
  rw [avgProcess_eq_tsum_sadKernel_of_isPathwiseGood h hr ht μ (fun u ↦ η₀ u - c) v,
    avgProcess_eq_tsum_sadKernel_of_isPathwiseGood h hr ht μ η₀ v,
    tsum_eq_sum (s := S) fun u hu ↦ by rw [hvanish u hu, zero_mul],
    tsum_eq_sum (s := S) fun u hu ↦ by rw [hvanish u hu, zero_mul]]
  have hsum1 : ∑' u : V, sadKernel G d r μ M t u v = ∑ u ∈ S, sadKernel G d r μ M t u v :=
    tsum_eq_sum (s := S) fun u hu ↦ hvanish u hu
  have hone : ∑ u ∈ S, sadKernel G d r μ M t u v = 1 :=
    hsum1.symm.trans (tsum_sadKernel_left_eq_one_of_isPathwiseGood h hr μ t v)
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hone, one_mul]

end PathwiseSADKernel

end Papers.arxiv_2408_06859
end
