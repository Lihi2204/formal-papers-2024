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

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Tournament
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2410_09476.PhaseBounds
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Section 5: Complete Graphs, Cycles, Total Orders, and Shared Specific-Graph Tools

Formalizes the complete-graph, cycle-graph, and total-order digraph results from Section 5
(*Specific graphs*) of Lenka Kopfová and Josef Tkadlec, *"Colonization times in Moran process on
graphs"* (`arXiv:2410.09476v1`), together with shared drift-potential, harmonic-number, and
asymptotic comparison lemmas used by `Papers.arxiv_2410_09476.StarGraphs`.

## Main declarations

* `Papers.arxiv_2410_09476.colonizationTime_completeGraph`,
  `maxColonizationTime_completeGraph`, `isTheta_maxColonizationTime_completeGraph`:
  exact formula `T(K_n, v) = T(K_n) = 2(n - 1) H_{n - 1}` and `Θ(n log n)` asymptotic on `⊤`.
* `Papers.arxiv_2410_09476.colonizationTime_cycleGraph`, `maxColonizationTime_cycleGraph`,
  `isTheta_maxColonizationTime_cycleGraph`: exact formula `T(C_n, v) = T(C_n) = n(n - 1)` and
  `Θ(n^2)` asymptotic on `SimpleGraph.cycleGraph n`.
* `Papers.arxiv_2410_09476.totalOrderDigraph`: canonical total-order tournament
  `Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n))` on `Fin n`, with acyclicity,
  two-sided bounds `n(n - 1) ≤ T(TO_n, 0) ≤ 4 n^2`, and `Θ(n^2)` asymptotics.

## Source correspondence

* Section 5 overview — `arxiv.tex`, lines 897–900.
* Cycle graph `\label{thm:cycle}` — `arxiv.tex`, lines 901–908.
* Complete graph `\label{thm:complete}` — `arxiv.tex`, lines 910–922.
* Total order digraph `\label{thm:total-order}` — `arxiv.tex`, lines 1034–1063.

## Formalization Notes

* Proof of `\label{thm:total-order}` (`arxiv.tex`,
  lines 1058–1062): writes `H_{2^{i-1}} ≈ i - 1` (omitting `log 2` under the paper's `≈`
  convention) and bounds `∑_{i=1}^k (n² / 2^{i-1}) H_{2^{i-1}} ≤ 2 n²`. For `n = 8` (`k = 3`),
  this sum equals `(109 / 48) · 8² = 436 / 3 > 128 = 2 · 8²` (witnessed in
  `errata_totalOrder_dyadicSum_gt_two_sq`). Using `H_{2^m} ≤ m + 1` yields the valid upper bound
  `4 n²` (`colonizationTime_totalOrderDigraph_le`).
-/

public section

namespace Papers.arxiv_2410_09476

open Asymptotics Filter SimpleGraph

section SharedHelpers

/-- Out-degree in `G.toDigraph` coincides with undirected degree in `G`. -/
lemma outDegree_toDigraph_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : G.toDigraph.outDegree v = G.degree v := by
  rw [Digraph.outDegree_eq_ncard, ← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
  congr 1; ext w; simp

/-- Cardinality of the complement of a singleton in a finite type is `|V| - 1`. -/
lemma ncard_compl_singleton {V : Type*} [Fintype V] (v : V) :
    (({v} : Set V)ᶜ).ncard = Fintype.card V - 1 := by
  have h := Set.ncard_add_ncard_compl ({v} : Set V)
  rw [Set.ncard_singleton, Nat.card_eq_fintype_card] at h; omega

/-- Any single-vertex (or empty) digraph has colonization time `0`. -/
lemma colonizationTime_eq_zero_of_card_le_one {V : Type*} [Fintype V] (D : Digraph V)
    (v : V) (h : Fintype.card V ≤ 1) : colonizationTime D v = 0 := by
  have hs : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h
  have hv : ({v} : Set V) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Set.mem_singleton_iff.mpr (hs.elim x v)
  simp [colonizationTime_def, hv]

/-- Nonnegativity of `harmonic n` cast to `ℝ`. -/
lemma harmonic_cast_nonneg (n : ℕ) : (0 : ℝ) ≤ (harmonic n : ℝ) := by
  exact_mod_cast Finset.sum_nonneg (s := Finset.range n) fun _ _ ↦ by positivity

private lemma harmonic_mono {a b : ℕ} (hab : a ≤ b) : (harmonic a : ℝ) ≤ (harmonic b : ℝ) := by
  exact_mod_cast Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ ↦ by
    positivity

/-- Recurrence `(harmonic m : ℝ) = (harmonic k : ℝ) + m⁻¹` when `m = k + 1`. -/
lemma harmonic_eq_succ_of_eq {m k : ℕ} (h : m = k + 1) :
    (harmonic m : ℝ) = (harmonic k : ℝ) + (m : ℝ)⁻¹ := by
  have hs := congrArg (fun q : ℚ ↦ (q : ℝ)) (harmonic_succ k); rw [← h] at hs; push_cast at hs
  simpa [show (k : ℝ) + 1 = (m : ℝ) by exact_mod_cast h.symm] using hs

private lemma sum_indicator_const_eq_ncard_mul {V : Type*} [Fintype V] (X : Set V) (c : ℝ) :
    ∑ u : V, X.indicator (fun _ ↦ c) u = (X.ncard : ℝ) * c := by
  classical
  have hc : (Finset.univ.filter (· ∈ X)).card = X.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext u; simp
  calc ∑ u : V, X.indicator (fun _ ↦ c) u = ∑ _u ∈ Finset.univ.filter (· ∈ X), c := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hu : u ∈ X <;> simp [hu]
    _ = (X.ncard : ℝ) * c := by simp [hc]

/-- If `colonizationTime D v = c` for all starting singletons `{v}` and one exists,
then `maxColonizationTime D = c`. -/
lemma maxColonizationTime_eq_of_const {V : Type*} [Fintype V] {D : Digraph V} {c : ℝ}
    {v₀ : V} (hv₀ : IsStartingState D {v₀})
    (h : ∀ v : V, IsStartingState D {v} → colonizationTime D v = c) :
    maxColonizationTime D = c := by
  rw [maxColonizationTime_def, show colonizationTime D '' {v : V | IsStartingState D {v}} = {c} by
    ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨v, hv, hy⟩ ↦ hy ▸ h v hv, fun hy ↦ ⟨v₀, hv₀, hy ▸ h v₀ hv₀⟩⟩, csSup_singleton]

/-- Derive `f =Θ[atTop] g` from eventual two-sided multiplicative bounds `c₁ g ≤ f ≤ c₂ g`. -/
lemma isTheta_of_eventually_bounds {f g : ℕ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hfg : ∀ᶠ n in atTop, 0 ≤ g n ∧ c₁ * g n ≤ f n ∧ f n ≤ c₂ * g n) : f =Θ[atTop] g := by
  refine ⟨IsBigO.of_bound c₂ (hfg.mono fun n ⟨hgn, hlo, _⟩ ↦ ?_),
    IsBigO.of_bound c₁⁻¹ (hfg.mono fun n ⟨hgn, hlo, _⟩ ↦ ?_)⟩
  · rwa [Real.norm_of_nonneg (le_trans (mul_nonneg hc₁.le hgn) hlo), Real.norm_of_nonneg hgn]
  · rw [Real.norm_of_nonneg hgn, Real.norm_of_nonneg (le_trans (mul_nonneg hc₁.le hgn) hlo)]
    exact (le_inv_mul_iff₀ hc₁).mpr (by linarith)

/-- Two-sided logarithmic bounds on `harmonic (m - 1)` for `m ≥ 2`. -/
lemma harmonic_pred_bounds {m : ℕ} (hm : 2 ≤ m) :
    Real.log (m : ℝ) ≤ (harmonic (m - 1) : ℝ) ∧
      (harmonic (m - 1) : ℝ) ≤ (1 + (Real.log 2)⁻¹) * Real.log (m : ℝ) := by
  have h1 : 1 ≤ (Real.log 2)⁻¹ * Real.log (m : ℝ) :=
    (one_le_inv_mul₀ (Real.log_pos one_lt_two)).mpr
      (Real.log_le_log zero_lt_two (by exact_mod_cast hm))
  have hpos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
  have h2 := Real.log_le_log hpos (by exact_mod_cast Nat.sub_le m 1 : ((m - 1 : ℕ) : ℝ) ≤ m)
  have hlo := log_add_one_le_harmonic (m - 1); rw [show (m - 1 + 1 : ℕ) = m by omega] at hlo
  exact ⟨hlo, by nlinarith [harmonic_le_one_add_log (m - 1)]⟩

/-- Exact colonization time from an invariant potential dropping by `δ X = 1 / gainProb X`. -/
lemma colonizationTimeFrom_eq_of_const_drop {V : Type*} [Fintype V] {D : Digraph V}
    {I : Set (Set V)} {M₀ : Set V} {Φ δ : Set V → ℝ}
    (hstart : IsStartingState D M₀) (hM₀I : M₀ ∈ I)
    (hclosed : ∀ ⦃X⦄, X ∈ I → M₀ ⊆ X → X ≠ Set.univ →
      ∀ ⦃w⦄, w ∉ X → 0 < continuousExpandProb D X w → insert w X ∈ I) (hB : Φ Set.univ = 0)
    (hdrop : ∀ ⦃X w⦄, X ∈ I → M₀ ⊆ X → X ≠ Set.univ → w ∉ X → Φ (insert w X) = Φ X - δ X)
    (hprod : ∀ ⦃X⦄, X ∈ I → M₀ ⊆ X → X ≠ Set.univ → continuousGainProb D X * δ X = 1) :
    colonizationTimeFrom D M₀ = Φ M₀ := by
  rw [colonizationTimeFrom_eq_hittingTimeFrom]
  refine hittingTimeFrom_eq_of_step rfl hstart hM₀I
    (fun X hXI hsub hXB w hw hp ↦ hclosed hXI hsub (Set.mem_singleton_iff.not.mp hXB) hw hp)
    (fun X _ _ hXB ↦ by rw [Set.mem_singleton_iff.mp hXB, hB]) fun X hXI hsub hXB ↦ ?_
  have hne : X ≠ Set.univ := Set.mem_singleton_iff.not.mp hXB
  have hs : ∑ w, continuousExpandProb D X w * Φ (insert w X) =
      continuousGainProb D X * (Φ X - δ X) := by
    rw [continuousGainProb_def, Finset.sum_mul]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : w ∈ X <;> simp [hw, continuousExpandProb_of_mem, hdrop hXI hsub hne]
  rw [hs]; linarith [hprod hXI hsub hne]

/-- Expression for `continuousGainProb D X` when only a single mutant `u₀ ∈ X` has active
outgoing edges. -/
lemma continuousGainProb_eq_of_single {V : Type*} [Fintype V] {D : Digraph V} {X : Set V}
    {u₀ : V} (hu₀ : u₀ ∈ X) (hzero : ∀ u ∈ X, u ≠ u₀ → activeOutNeighborSet D X u = ∅) :
    continuousGainProb D X =
      (Fintype.card V : ℝ)⁻¹ * ((activeOutDegree D X u₀ : ℝ) / (D.outDegree u₀ : ℝ)) := by
  rw [continuousGainProb_eq_sum_activeOutDegree]; congr 1; rw [Finset.sum_eq_single u₀]
  · simp [Set.indicator_of_mem hu₀]
  · intro u _ hu; by_cases huX : u ∈ X
    · simp [Set.indicator_of_mem huX, activeOutDegree_def, hzero u huX hu]
    · simp [huX]
  · exact fun h ↦ False.elim (h (Finset.mem_univ u₀))

private lemma ncard_sdiff_insert_add_one {V : Type*} [Finite V] {S X : Set V} {w : V}
    (hwS : w ∈ S) (hwX : w ∉ X) : (S \ insert w X).ncard + 1 = (S \ X).ncard := by
  classical
  have heq : insert w (S \ insert w X) = S \ X := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_sdiff, not_or]
    exact ⟨by rintro (rfl | ⟨hxS, _, hxX⟩); exacts [⟨hwS, hwX⟩, ⟨hxS, hxX⟩],
      fun ⟨hxS, hxX⟩ ↦ if hxw : x = w then Or.inl hxw else Or.inr ⟨hxS, hxw, hxX⟩⟩
  rw [← heq, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _)]

private lemma sum_expandProb_harmonic_sdiff {V : Type*} [Fintype V] (D : Digraph V)
    (S X : Set V) (C : ℝ) :
    ∑ w : V, continuousExpandProb D X w * (C * (harmonic ((S \ insert w X).ncard) : ℝ)) =
      continuousGainProb D X * (C * (harmonic ((S \ X).ncard) : ℝ)) -
        C * ((S \ X).ncard : ℝ)⁻¹ * ∑ w : V, (S \ X).indicator (continuousExpandProb D X) w := by
  classical
  have hterm : ∀ w : V,
      continuousExpandProb D X w * (C * (harmonic ((S \ insert w X).ncard) : ℝ)) =
        continuousExpandProb D X w * (C * (harmonic ((S \ X).ncard) : ℝ)) -
          C * ((S \ X).ncard : ℝ)⁻¹ * (S \ X).indicator (continuousExpandProb D X) w := fun w ↦ by
    by_cases hwX : w ∈ X
    · simp [continuousExpandProb_of_mem hwX, Set.indicator_of_notMem fun h : w ∈ S \ X ↦ h.2 hwX]
    · by_cases hwS : w ∈ S
      · rw [Set.indicator_of_mem (⟨hwS, hwX⟩ : w ∈ S \ X),
          harmonic_eq_succ_of_eq (ncard_sdiff_insert_add_one hwS hwX).symm]; ring
      · have heq : S \ insert w X = S \ X := by
          ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, not_or]
          exact ⟨fun ⟨hxS, _, hxX⟩ ↦ ⟨hxS, hxX⟩,
            fun ⟨hxS, hxX⟩ ↦ ⟨hxS, fun h ↦ hwS (h ▸ hxS), hxX⟩⟩
        rw [Set.indicator_of_notMem fun h : w ∈ S \ X ↦ hwS h.1, heq]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← continuousGainProb_def]

/-- Harmonic coupon-collector upper bound for hitting supersets of `S`. -/
lemma hittingTimeFrom_superset_le {V : Type*} [Fintype V] {D : Digraph V} {S M₀ : Set V}
    {C : ℝ} {m : ℕ} (hstart : IsStartingState D M₀) (hC : 0 < C) (hm : (S \ M₀).ncard ≤ m)
    (hlb : ∀ ⦃X⦄, M₀ ⊆ X → ¬ S ⊆ X → ∀ ⦃w⦄, w ∈ S \ X → C⁻¹ ≤ continuousExpandProb D X w) :
    hittingTimeFrom D {X : Set V | S ⊆ X} M₀ ≤ C * (harmonic m : ℝ) := by
  refine (hittingTimeFrom_le_of_step (I := Set.univ)
    (Φ := fun X ↦ C * (harmonic ((S \ X).ncard) : ℝ))
    (Set.subset_univ S) hstart trivial (fun _ _ _ _ _ _ _ ↦ trivial)
    (fun _ _ _ _ ↦ mul_nonneg hC.le (harmonic_cast_nonneg _)) fun X _ hsub hXB ↦ ?_).trans
    (mul_le_mul_of_nonneg_left (harmonic_mono hm) hC.le)
  obtain ⟨w₀, hw₀S, hw₀X⟩ := Set.not_subset.mp hXB
  have hm_r : (0 : ℝ) < (S \ X).ncard :=
    Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr ⟨w₀, hw₀S, hw₀X⟩)
  rw [sum_expandProb_harmonic_sdiff]
  have hsum : ((S \ X).ncard : ℝ) * C⁻¹ ≤
      ∑ w, (S \ X).indicator (continuousExpandProb D X) w := by
    rw [← sum_indicator_const_eq_ncard_mul (S \ X) C⁻¹]; refine Finset.sum_le_sum fun w _ ↦ ?_
    by_cases hw : w ∈ S \ X; · simpa [Set.indicator_of_mem hw] using hlb hsub hXB hw
    · simp [hw]
  have h1 : 1 ≤ C * ((S \ X).ncard : ℝ)⁻¹ * ∑ w, (S \ X).indicator (continuousExpandProb D X) w :=
    (by field_simp [hC.ne', hm_r.ne'] :
      (1 : ℝ) = C * ((S \ X).ncard : ℝ)⁻¹ * (((S \ X).ncard : ℝ) * C⁻¹)).trans_le
      (mul_le_mul_of_nonneg_left hsum (by positivity))
  linarith

/-- Harmonic coupon-collector lower bound on `colonizationTimeFrom D M₀` via a subset `S`. -/
lemma le_colonizationTimeFrom {V : Type*} [Fintype V] {D : Digraph V} {S M₀ : Set V}
    {C : ℝ} (hstart : IsStartingState D M₀) (hC : 0 < C)
    (hub : ∀ ⦃X⦄, M₀ ⊆ X → X ≠ Set.univ → ∀ ⦃w⦄, w ∈ S \ X → continuousExpandProb D X w ≤ C⁻¹) :
    C * (harmonic ((S \ M₀).ncard) : ℝ) ≤ colonizationTimeFrom D M₀ := by
  rw [colonizationTimeFrom_eq_hittingTimeFrom]
  refine le_hittingTimeFrom_of_step (I := Set.univ)
    (Ψ := fun X ↦ C * (harmonic ((S \ X).ncard) : ℝ))
    rfl hstart trivial (fun _ _ _ _ _ _ _ ↦ trivial)
    (fun X _ _ hXB ↦ by rw [Set.mem_singleton_iff.mp hXB]; simp) fun X _ hsub hXB ↦ ?_
  have hne : X ≠ Set.univ := Set.mem_singleton_iff.not.mp hXB
  rw [sum_expandProb_harmonic_sdiff]
  by_cases hSX : (S \ X).ncard = 0; · simp [hSX]
  have hm_r : (0 : ℝ) < (S \ X).ncard := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hSX)
  have hsum : ∑ w, (S \ X).indicator (continuousExpandProb D X) w ≤
      ((S \ X).ncard : ℝ) * C⁻¹ := by
    rw [← sum_indicator_const_eq_ncard_mul (S \ X) C⁻¹]; refine Finset.sum_le_sum fun w _ ↦ ?_
    by_cases hw : w ∈ S \ X; · simpa [Set.indicator_of_mem hw] using hub hsub hne hw
    · simp [hw]
  have h1 : C * ((S \ X).ncard : ℝ)⁻¹ * ∑ w, (S \ X).indicator (continuousExpandProb D X) w ≤ 1 :=
    (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hC.ne', hm_r.ne'])
  linarith

/-- Any resident `w ∉ X` with positive expansion probability has a mutant in-neighbor `u ∈ X`. -/
lemma exists_adj_of_expandProb_pos {V : Type*} [Fintype V] {D : Digraph V} {X : Set V}
    {w : V} (hw : w ∉ X) (hpos : 0 < continuousExpandProb D X w) : ∃ u ∈ X, D.Adj u w := by
  rw [continuousExpandProb_of_notMem hw] at hpos
  have hin := pos_of_mul_pos_right hpos (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [inMutantWeight_def] at hin
  obtain ⟨u, _, hu_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hin.ne'
  by_contra! hall
  exact hu_pos (Set.indicator_of_notMem (fun h : u ∈ X ∧ D.Adj u w ↦ hall u h.1 h.2) _)

/-- Single active arc `(u, w)` gives expansion probability at least `(|V| * outDegree u)⁻¹`. -/
lemma inv_mul_le_expandProb_of_adj {V : Type*} [Fintype V] {D : Digraph V} {X : Set V}
    {u w : V} (hu : u ∈ X) (hw : w ∉ X) (hadj : D.Adj u w) :
    ((Fintype.card V : ℝ) * (D.outDegree u : ℝ))⁻¹ ≤ continuousExpandProb D X w := by
  rw [mul_inv_rev, mul_comm]
  exact inv_card_mul_outDegree_le_continuousExpandProb (isActiveEdge_iff.mpr ⟨hu, hw, hadj⟩)

/-- Upper bound on `continuousExpandProb` when `w` has a unique possible in-neighbor `u₀`. -/
lemma expandProb_le_of_unique_inNeighbor {V : Type*} [Fintype V] {D : Digraph V}
    {X : Set V} {u₀ w : V} (hw : w ∉ X) (huniq : ∀ u, D.Adj u w → u = u₀) :
    continuousExpandProb D X w ≤ ((Fintype.card V : ℝ) * (D.outDegree u₀ : ℝ))⁻¹ := by
  rw [continuousExpandProb_of_notMem hw, mul_inv_rev, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [inMutantWeight_def, Finset.sum_eq_single u₀]
  · by_cases hm : u₀ ∈ {u : V | u ∈ X ∧ D.Adj u w}
    · rw [Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm]; exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact fun u _ hu0 ↦ Set.indicator_of_notMem (fun h : u ∈ X ∧ D.Adj u w ↦ hu0 (huniq u h.2)) _
  · exact fun h ↦ False.elim (h (Finset.mem_univ u₀))

/-- Cardinality of a half-open interval `{x : Fin n | a ≤ x.val ∧ x.val < a + d}` when
`a + d ≤ n`. -/
lemma ncard_interval_fin {n a d : ℕ} (had : a + d ≤ n) :
    ({x : Fin n | a ≤ x.val ∧ x.val < a + d}).ncard = d := by
  let g : Fin d → Fin n := fun i ↦ ⟨a + i.val, by omega⟩
  have hg : Function.Injective g := fun i₁ i₂ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [g] at this; omega)
  have himg : {x : Fin n | a ≤ x.val ∧ x.val < a + d} = ↑(Finset.univ.image g) := by
    ext x; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_univ,
      true_and, g, Fin.ext_iff]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨⟨x.val - a, by omega⟩, by dsimp; omega⟩,
      fun ⟨i, _⟩ ↦ ⟨by omega, by have := i.isLt; omega⟩⟩
  rw [himg, Set.ncard_coe_finset, Finset.card_image_of_injective _ hg, Finset.card_univ,
    Fintype.card_fin]

end SharedHelpers

section CompleteGraph

/-- Exact colonization time on the complete graph (`\label{thm:complete}`, Theorem 7,
`arxiv.tex:L912-916`): `T(K_n, v) = 2(n - 1) H_{n - 1}`. -/
theorem colonizationTime_completeGraph {V : Type*} [Fintype V] (v : V) :
    colonizationTime (⊤ : SimpleGraph V).toDigraph v =
      2 * ((Fintype.card V : ℝ) - 1) * (harmonic (Fintype.card V - 1) : ℝ) := by
  classical
  have : Nonempty V := ⟨v⟩
  by_cases hcard : Fintype.card V ≤ 1
  · simp [colonizationTime_eq_zero_of_card_le_one _ v hcard, show Fintype.card V - 1 = 0 by omega]
  · set n := Fintype.card V
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hstart := isStartingState_toDigraph_of_connected
      SimpleGraph.connected_top (Set.singleton_nonempty v)
    let Φ : Set V → ℝ := fun X ↦ ((n : ℝ) - 1) *
      ((harmonic (n - 1) : ℝ) - (harmonic (X.ncard - 1) : ℝ) + (harmonic ((Xᶜ).ncard) : ℝ))
    let δ : Set V → ℝ := fun X ↦ ((n : ℝ) - 1) * ((X.ncard : ℝ)⁻¹ + ((Xᶜ).ncard : ℝ)⁻¹)
    rw [colonizationTime_def, colonizationTimeFrom_eq_of_const_drop (I := Set.univ) (Φ := Φ)
      (δ := δ) hstart trivial (fun _ _ _ _ _ _ _ ↦ trivial)
      (by simp [Φ, (Set.ncard_univ V).trans Nat.card_eq_fintype_card, n])
      (fun X w _ hsub _ hw ↦ by
        have hk : 1 ≤ X.ncard := (Set.ncard_pos (Set.toFinite X)).mpr ⟨v, hsub rfl⟩
        have hins : (insert w X).ncard - 1 = X.ncard := by
          rw [Set.ncard_insert_of_notMem hw (Set.toFinite X)]; omega
        dsimp only [Φ, δ]
        rw [hins, harmonic_eq_succ_of_eq (m := X.ncard) (k := X.ncard - 1) (by omega),
          harmonic_eq_succ_of_eq (m := (Xᶜ).ncard) (ncard_compl_insert_add_one hw).symm]
        ring)
      (fun X _ hsub hne ↦ by
        have hk_r : (0 : ℝ) < X.ncard :=
          Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite X)).mpr ⟨v, hsub rfl⟩)
        obtain ⟨w₀, hw₀⟩ : ∃ w₀ : V, w₀ ∉ X := by
          by_contra! hall; exact hne (Set.eq_univ_of_forall hall)
        have hm_r : (0 : ℝ) < (Xᶜ).ncard :=
          Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite Xᶜ)).mpr ⟨w₀, hw₀⟩)
        have hkm : (X.ncard : ℝ) + ((Xᶜ).ncard : ℝ) = (n : ℝ) := by
          exact_mod_cast (Set.ncard_add_ncard_compl X).trans Nat.card_eq_fintype_card
        have hgain : continuousGainProb (⊤ : SimpleGraph V).toDigraph X =
            ((X.ncard : ℝ) * ((Xᶜ).ncard : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
          rw [continuousGainProb_eq_sum_activeOutDegree]
          have hterm : ∀ u : V, X.indicator (fun u ↦
              (activeOutDegree (⊤ : SimpleGraph V).toDigraph X u : ℝ) /
                ((⊤ : SimpleGraph V).toDigraph.outDegree u : ℝ)) u =
              X.indicator (fun _ ↦ ((Xᶜ).ncard : ℝ) / ((n : ℝ) - 1)) u := fun u ↦ by
            by_cases hu : u ∈ X
            · have hact : activeOutDegree (⊤ : SimpleGraph V).toDigraph X u = (Xᶜ).ncard := by
                rw [activeOutDegree_def]; congr 1; ext z
                simp only [mem_activeOutNeighborSet_iff, toDigraph_adj, top_adj, ne_eq,
                  Set.mem_compl_iff]
                exact ⟨fun h ↦ h.1, fun hz ↦ ⟨hz, fun huz ↦ hz (huz ▸ hu)⟩⟩
              have hdn : (⊤ : SimpleGraph V).toDigraph.outDegree u = n - 1 := by
                rw [Digraph.outDegree_eq_ncard, ← ncard_compl_singleton u]
                congr 1; ext z; simp [eq_comm]
              simp [Set.indicator_of_mem hu, hact, hdn, Nat.cast_sub (show 1 ≤ n by omega)]
            · simp [hu]
          simp_rw [hterm, sum_indicator_const_eq_ncard_mul]
          change (n : ℝ)⁻¹ * ((X.ncard : ℝ) * (((Xᶜ).ncard : ℝ) / ((n : ℝ) - 1))) = _
          field_simp [hn_pos.ne', hn1_pos.ne']
        dsimp only [δ]; rw [hgain]; field_simp [hn_pos.ne', hn1_pos.ne', hk_r.ne', hm_r.ne']
        linarith)]
    dsimp only [Φ]; rw [Set.ncard_singleton, ncard_compl_singleton]; simp; ring

/-- Worst-case colonization time on the complete graph (`\label{thm:complete}`, Theorem 7,
`arxiv.tex:L912-916`): `T(K_n) = 2(n - 1) H_{n - 1}`. -/
theorem maxColonizationTime_completeGraph {V : Type*} [Fintype V] [Nonempty V] :
    maxColonizationTime (⊤ : SimpleGraph V).toDigraph =
      2 * ((Fintype.card V : ℝ) - 1) * (harmonic (Fintype.card V - 1) : ℝ) :=
  let ⟨v₀⟩ := ‹Nonempty V›
  maxColonizationTime_eq_of_const
    (isStartingState_toDigraph_of_connected SimpleGraph.connected_top ⟨v₀, rfl⟩)
    fun v _ ↦ colonizationTime_completeGraph v

/-- Complete graph colonization time asymptotics (`\label{thm:complete}`, Theorem 7,
`arxiv.tex:L912-916`): `T(K_n) = Θ(n log n)`. -/
theorem isTheta_maxColonizationTime_completeGraph :
    (fun n : ℕ ↦ maxColonizationTime (⊤ : SimpleGraph (Fin n)).toDigraph) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) := by
  refine isTheta_of_eventually_bounds (c₁ := 1) (c₂ := 2 * (1 + (Real.log 2)⁻¹)) zero_lt_one ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [maxColonizationTime_completeGraph, Fintype.card_fin]
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  obtain ⟨hlo_h, hhi_h⟩ := harmonic_pred_bounds hn
  exact ⟨by positivity, (by nlinarith : 1 * ((n : ℝ) * Real.log (n : ℝ)) ≤
      2 * ((n : ℝ) - 1) * Real.log (n : ℝ)).trans (mul_le_mul_of_nonneg_left hlo_h (by linarith)),
    (mul_le_mul (by linarith : 2 * ((n : ℝ) - 1) ≤ 2 * (n : ℝ)) hhi_h (harmonic_cast_nonneg _)
      (by positivity)).trans_eq (by ring)⟩

end CompleteGraph

section CycleGraph

private lemma val_add_one_fin {m : ℕ} (z : Fin (m + 3)) :
    (z + 1).val = if z.val = m + 2 then 0 else z.val + 1 := by
  rw [Fin.val_add, show (1 : Fin (m + 3)).val = 1 from rfl]; split_ifs with hz
  · rw [hz]; exact Nat.mod_self (m + 3)
  · have := z.isLt; exact Nat.mod_eq_of_lt (by omega)

private lemma val_sub_one_fin {m : ℕ} (z : Fin (m + 3)) :
    (z - 1).val = if z.val = 0 then m + 2 else z.val - 1 := by
  have h := val_add_one_fin (z - 1); rw [sub_add_cancel] at h
  have := (z - 1).isLt; split_ifs at h ⊢ <;> omega

private def cycleArc (m : ℕ) (a : Fin (m + 3)) (k : ℕ) : Set (Fin (m + 3)) :=
  {x | (x - a).val < k}

private def IsCycleArc {m : ℕ} (X : Set (Fin (m + 3))) : Prop :=
  ∃ (a : Fin (m + 3)) (k : ℕ), 1 ≤ k ∧ k ≤ m + 3 ∧ X = cycleArc m a k

private lemma mem_cycleArc_sub_one_notMem {m : ℕ} {a : Fin (m + 3)} {k : ℕ}
    (hk1 : 1 ≤ k) (hlt : k < m + 3) (u : Fin (m + 3)) :
    (u ∈ cycleArc m a k ∧ u - 1 ∉ cycleArc m a k) ↔ u = a := by
  simp only [cycleArc, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hu, hnot⟩ ↦ sub_eq_zero.mp (Fin.ext ?_), fun h ↦ ?_⟩
  · have hval := val_sub_one_fin (u - a)
    rw [← show u - 1 - a = (u - a) - 1 by abel] at hval
    change (u - a).val = 0; split_ifs at hval <;> omega
  · subst h; rw [sub_self, show u - 1 - u = (0 : Fin (m + 3)) - 1 by abel, val_sub_one_fin]
    simp; omega

private lemma mem_cycleArc_add_one_notMem {m : ℕ} {a : Fin (m + 3)} {k : ℕ}
    (hk1 : 1 ≤ k) (hlt : k < m + 3) (u : Fin (m + 3)) :
    (u ∈ cycleArc m a k ∧ u + 1 ∉ cycleArc m a k) ↔ u = a + ⟨k - 1, by omega⟩ := by
  let b : Fin (m + 3) := a + ⟨k - 1, by omega⟩
  have hb : (b - a).val = k - 1 := by simp [b]
  simp only [cycleArc, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hu, hnot⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hval := val_add_one_fin (u - a)
    rw [← show u + 1 - a = (u - a) + 1 by abel] at hval
    have heq : u - a = b - a := Fin.ext (by rw [hb]; split_ifs at hval <;> omega)
    exact sub_left_inj.mp heq
  · rw [h]
    refine ⟨by simp; omega, ?_⟩
    have h1 : b + 1 - a = (⟨k - 1, by omega⟩ : Fin (m + 3)) + 1 := by dsimp only [b]; abel
    rw [h1, val_add_one_fin]; dsimp; split_ifs <;> omega

private lemma cycleArc_closed {m : ℕ} {X : Set (Fin (m + 3))} (hX : IsCycleArc X)
    (hne : X ≠ Set.univ) {w : Fin (m + 3)} (hw : w ∉ X)
    (hpos : 0 < continuousExpandProb (cycleGraph (m + 3)).toDigraph X w) :
    IsCycleArc (insert w X) := by
  rcases hX with ⟨a, k, hk1, hkle, rfl⟩
  have hlt : k < m + 3 := lt_of_le_of_ne hkle fun hk ↦
    hne (Set.eq_univ_of_forall fun x ↦ Set.mem_ofPred_eq.mpr (hk ▸ (x - a).isLt))
  obtain ⟨u, huX, hadj⟩ := exists_adj_of_expandProb_pos hw hpos
  have hmem : w ∈ (cycleGraph (m + 3)).neighborSet u := hadj
  rw [cycleGraph_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with rfl | rfl
  · obtain rfl := (mem_cycleArc_sub_one_notMem hk1 hlt u).mp ⟨huX, hw⟩
    refine ⟨u - 1, k + 1, by omega, by omega, ?_⟩
    ext x; simp only [cycleArc, Set.mem_insert_iff, Set.mem_ofPred_eq]
    have hx_val := val_add_one_fin (x - u)
    rw [← show x - (u - 1) = (x - u) + 1 by abel] at hx_val; have := (x - u).isLt
    by_cases hxu : (x - u).val = m + 2
    · obtain rfl : x = u - 1 := sub_eq_zero.mp (Fin.ext (by
        change (x - (u - 1)).val = 0; split_ifs at hx_val; exact hx_val))
      simp
    · have hxw : x ≠ u - 1 := fun h ↦ hxu (by
        rw [h, show u - 1 - u = (0 : Fin (m + 3)) - 1 by abel, val_sub_one_fin]; simp)
      have hx_eq : (x - (u - 1)).val = (x - u).val + 1 := by split_ifs at hx_val; exact hx_val
      simp only [hxw, false_or, hx_eq]; omega
  · have hwk : (u + 1 - a).val = k := by
      have hval := val_add_one_fin (u - a); rw [← show u + 1 - a = (u - a) + 1 by abel] at hval
      simp only [cycleArc, Set.mem_ofPred_eq] at huX hw; split_ifs at hval <;> omega
    refine ⟨a, k + 1, by omega, by omega, ?_⟩
    ext x; simp only [cycleArc, Set.mem_insert_iff, Set.mem_ofPred_eq]
    rw [show (x = u + 1 ↔ (x - a).val = k) from
      ⟨fun h ↦ h ▸ hwk, fun h ↦ sub_left_inj.mp (Fin.ext (h.trans hwk.symm))⟩]; omega

private lemma continuousGainProb_cycleArc {m : ℕ} {X : Set (Fin (m + 3))}
    (hX : IsCycleArc X) (hne : X ≠ Set.univ) :
    continuousGainProb (cycleGraph (m + 3)).toDigraph X = ((m + 3 : ℕ) : ℝ)⁻¹ := by
  classical
  rcases hX with ⟨a, k, hk1, hkle, rfl⟩
  set S := cycleArc m a k
  have hlt : k < m + 3 := lt_of_le_of_ne hkle fun hk ↦
    hne (Set.eq_univ_of_forall fun x ↦ Set.mem_ofPred_eq.mpr (hk ▸ (x - a).isLt))
  rw [continuousGainProb_eq_sum_activeOutDegree, Fintype.card_fin]
  suffices hs : ∑ u : Fin (m + 3), S.indicator
      (fun u ↦ (activeOutDegree (cycleGraph (m + 3)).toDigraph S u : ℝ) /
        ((cycleGraph (m + 3)).toDigraph.outDegree u : ℝ)) u = 1 by rw [hs, mul_one]
  have hne_nb : ∀ u : Fin (m + 3), u - 1 ≠ u + 1 := fun u heq ↦ by
    have h1 : (u - 1 - u).val = m + 2 := by
      rw [show u - 1 - u = (0 : Fin (m + 3)) - 1 by abel, val_sub_one_fin]; simp
    have h2 : (u + 1 - u).val = 1 := by
      rw [show u + 1 - u = (0 : Fin (m + 3)) + 1 by abel, val_add_one_fin]; simp
    rw [heq] at h1; omega
  have hsplit : ∀ u : Fin (m + 3), S.indicator
      (fun u ↦ (activeOutDegree (cycleGraph (m + 3)).toDigraph S u : ℝ) /
        ((cycleGraph (m + 3)).toDigraph.outDegree u : ℝ)) u =
      (1 / 2 : ℝ) * (if u ∈ S ∧ u - 1 ∉ S then 1 else 0) +
        (1 / 2 : ℝ) * (if u ∈ S ∧ u + 1 ∉ S then 1 else 0) := fun u ↦ by
    by_cases huS : u ∈ S
    · have hdeg : (cycleGraph (m + 3)).toDigraph.outDegree u = 2 := by
        rw [outDegree_toDigraph_eq_degree, cycleGraph_degree_three_le]
      let F : Finset (Fin (m + 3)) := ({u - 1, u + 1} : Finset (Fin (m + 3))).filter (· ∉ S)
      have hact : activeOutDegree (cycleGraph (m + 3)).toDigraph S u = F.card := by
        rw [activeOutDegree_def, ← Set.ncard_coe_finset]; congr 1; ext w
        simp [F, mem_activeOutNeighborSet_iff, ← SimpleGraph.mem_neighborSet,
          cycleGraph_neighborSet, and_comm]
      rw [Set.indicator_of_mem huS, hact, hdeg]
      by_cases hm : u - 1 ∈ S <;> by_cases hp : u + 1 ∈ S <;>
        simp [F, Finset.filter_insert, Finset.filter_singleton, huS, hm, hp, hne_nb u]
      norm_num
    · simp [huS]
  simp_rw [hsplit]
  dsimp only [S]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    mem_cycleArc_sub_one_notMem hk1 hlt, mem_cycleArc_add_one_notMem hk1 hlt]
  simp; norm_num

/-- Exact colonization time on the cycle graph `C_n` (`\label{thm:cycle}`, Theorem 6,
`arxiv.tex:L903-905`): `T(C_n, v) = n(n - 1)`. -/
theorem colonizationTime_cycleGraph {n : ℕ} (v : Fin n) :
    colonizationTime (cycleGraph n).toDigraph v = (n : ℝ) * ((n : ℝ) - 1) := by
  match n with
  | 0 => exact v.elim0
  | 1 => rw [cycleGraph_one_eq_top, colonizationTime_completeGraph, Fintype.card_fin]; norm_num
  | 2 =>
    rw [cycleGraph_two_eq_top, colonizationTime_completeGraph, Fintype.card_fin]
    simp [harmonic]
  | m + 3 =>
    have hstart := isStartingState_toDigraph_of_connected (G := cycleGraph (m + 3))
      connected_cycleGraph_add_one (Set.singleton_nonempty v)
    have hvI : IsCycleArc ({v} : Set (Fin (m + 3))) := ⟨v, 1, le_rfl, by omega, by
      ext x; simp only [cycleArc, Nat.lt_one_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ by subst h; simp, fun h ↦ sub_eq_zero.mp (Fin.ext h)⟩⟩
    rw [colonizationTime_def, colonizationTimeFrom_eq_of_const_drop (I := {X | IsCycleArc X})
      (Φ := fun X : Set (Fin (m + 3)) ↦ ((m + 3 : ℕ) : ℝ) * ((Xᶜ).ncard : ℝ))
      (δ := fun _ ↦ ((m + 3 : ℕ) : ℝ)) hstart hvI
      (fun _ hXI _ hne _ hw hp ↦ cycleArc_closed hXI hne hw hp) (by simp)
      (fun X w _ _ _ hw ↦ by
        have hc : ((((insert w X)ᶜ).ncard + 1 : ℕ) : ℝ) = ((Xᶜ).ncard : ℝ) := by
          exact_mod_cast ncard_compl_insert_add_one hw
        push_cast at hc; nlinarith)
      (fun X hXI _ hne ↦ by
        rw [continuousGainProb_cycleArc hXI hne]; exact inv_mul_cancel₀ (by positivity)),
      ncard_compl_singleton, Fintype.card_fin, show m + 3 - 1 = m + 2 by omega]
    push_cast; ring

/-- Worst-case colonization time on the cycle graph `C_n` (`n ≥ 1`,
Theorem 6, `arxiv.tex:L903-905`): `T(C_n) = n(n - 1)`. -/
theorem maxColonizationTime_cycleGraph {n : ℕ} (hn : 0 < n) :
    maxColonizationTime (cycleGraph n).toDigraph = (n : ℝ) * ((n : ℝ) - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact maxColonizationTime_eq_of_const
    (isStartingState_toDigraph_of_connected connected_cycleGraph_add_one ⟨(0 : Fin (m + 1)), rfl⟩)
    fun v _ ↦ colonizationTime_cycleGraph v

/-- Cycle graph colonization time asymptotics (`\label{thm:cycle}`, Theorem 6,
`arxiv.tex:L903-905`): `T(C_n) = Θ(n ^ 2)`. -/
theorem isTheta_maxColonizationTime_cycleGraph :
    (fun n : ℕ ↦ maxColonizationTime (cycleGraph n).toDigraph) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine isTheta_of_eventually_bounds (c₁ := 1 / 2) (c₂ := 1) (by norm_num) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [maxColonizationTime_cycleGraph (by omega)]
  exact ⟨by positivity, by nlinarith, by nlinarith⟩

end CycleGraph

section TotalOrderDigraph

/-- Total order graph `TO_n` on `Fin n` (Definition 12, `arxiv.tex:L1036-1039`) with directed arcs
`x → y` whenever `x < y`. -/
abbrev totalOrderDigraph (n : ℕ) : Digraph (Fin n) :=
  Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n))

/-- Unfolding identity identifying `totalOrderDigraph n` with `Digraph.ofLinearOrder`. -/
theorem totalOrderDigraph_eq_ofLinearOrder (n : ℕ) :
    totalOrderDigraph n = Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n)) :=
  rfl

/-- Adjacency in `totalOrderDigraph n` holds precisely when `x < y`. -/
theorem totalOrderDigraph_adj {n : ℕ} {x y : Fin n} :
    (totalOrderDigraph n).Adj x y ↔ x < y :=
  Digraph.ofLinearOrder_adj _ x y

/-- Every total order digraph `totalOrderDigraph n` is acyclic. -/
theorem isAcyclic_totalOrderDigraph (n : ℕ) : (totalOrderDigraph n).IsAcyclic :=
  Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun _ _ h ↦ h⟩

/-- The minimum vertex `⟨0, hn⟩` is a starting state of `totalOrderDigraph n`. -/
theorem isStartingState_totalOrderDigraph_zero {n : ℕ} (hn : 0 < n) :
    IsStartingState (totalOrderDigraph n) {⟨0, hn⟩} := by
  rw [isStartingState_singleton_iff]; intro u
  by_cases hu : u.val = 0
  · exact (Fin.ext hu : u = ⟨0, hn⟩) ▸ Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (Fin.lt_def.mpr (Nat.pos_of_ne_zero hu))

/-- Total order digraph colonization time lower bound: `n(n - 1) ≤ T(TO_n, 0)` for `n ≥ 2`. -/
theorem colonizationTime_totalOrderDigraph_ge {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * ((n : ℝ) - 1) ≤ colonizationTime (totalOrderDigraph n) ⟨0, by omega⟩ := by
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, hn⟩
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdeg0 : ((totalOrderDigraph n).outDegree v₀ : ℝ) = (n : ℝ) - 1 := by
    have hdn : (totalOrderDigraph n).outDegree v₀ = n - 1 := by
      rw [Digraph.outDegree_eq_ncard, show n - 1 = (({v₀} : Set (Fin n))ᶜ).ncard by
        rw [ncard_compl_singleton, Fintype.card_fin]]
      congr 1; ext y; simp [v₀, Fin.lt_def, Fin.ext_iff]; omega
    rw [hdn, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  have hle := le_colonizationTimeFrom (S := {v₁}) (C := (n : ℝ) * ((n : ℝ) - 1))
    (isStartingState_totalOrderDigraph_zero (by omega)) (by nlinarith) fun X _ _ w ⟨hwS, hwX⟩ ↦ by
      rw [Set.mem_singleton_iff.mp hwS] at hwX ⊢
      have h := expandProb_le_of_unique_inNeighbor (D := totalOrderDigraph n) (u₀ := v₀) hwX
        fun u hlt ↦ Fin.ext (by
          have hlt' : u.val < 1 := Fin.lt_def.mp (totalOrderDigraph_adj.mp hlt)
          change u.val = 0; omega)
      rwa [Fintype.card_fin, hdeg0] at h
  have hsd : (({v₁} : Set (Fin n)) \ {v₀}).ncard = 1 := by
    rw [show ({v₁} : Set (Fin n)) \ {v₀} = {v₁} by
      ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff, v₀, v₁, Fin.ext_iff]; omega,
      Set.ncard_singleton]
  rw [colonizationTime_def]; rw [hsd] at hle; simpa [harmonic] using hle

private lemma harmonic_two_pow_le (m : ℕ) : (harmonic (2 ^ m) : ℝ) ≤ (m : ℝ) + 1 := by
  induction m with
  | zero => simp [harmonic]
  | succ m ih =>
    have hsplit : (harmonic (2 ^ (m + 1)) : ℝ) =
        (harmonic (2 ^ m) : ℝ) + ∑ i ∈ Finset.range (2 ^ m), ((2 ^ m + i + 1 : ℕ) : ℝ)⁻¹ := by
      rw [show 2 ^ (m + 1) = 2 ^ m + 2 ^ m by ring, harmonic, Finset.sum_range_add, ← harmonic]
      push_cast; rfl
    have htail : ∑ i ∈ Finset.range (2 ^ m), ((2 ^ m + i + 1 : ℕ) : ℝ)⁻¹ ≤ 1 :=
      (Finset.sum_le_sum fun i _ ↦ inv_anti₀ (by positivity)
        (by exact_mod_cast (show 2 ^ m ≤ 2 ^ m + i + 1 by omega) :
          (2 : ℝ) ^ m ≤ ((2 ^ m + i + 1 : ℕ) : ℝ))).trans_eq
        (by simp)
    rw [hsplit, show ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 1 + 1 by push_cast; ring]; linarith

private lemma sum_dyadic_linear_eq (K : ℕ) :
    ∑ m ∈ Finset.range K, ((m : ℝ) + 1) / (2 : ℝ) ^ m = 4 - (2 * (K : ℝ) + 4) / (2 : ℝ) ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]; push_cast
    field_simp [show (2 : ℝ) ^ K ≠ 0 by positivity]; ring

/-- Total order digraph dyadic-block upper bound: `T(TO_n, 0) ≤ 4 n ^ 2` for `n ≥ 1`. -/
theorem colonizationTime_totalOrderDigraph_le {n : ℕ} (hn : 0 < n) :
    colonizationTime (totalOrderDigraph n) ⟨0, hn⟩ ≤ 4 * (n : ℝ) ^ 2 := by
  set D := totalOrderDigraph n
  let v₀ : Fin n := ⟨0, hn⟩
  have hstart := isStartingState_totalOrderDigraph_zero hn
  let pref : ℕ → Set (Set (Fin n)) := fun m ↦ {X | {x : Fin n | x.val < min n (2 ^ m)} ⊆ X}
  have hchain : ∀ m : ℕ, hittingTimeFrom D (pref m) {v₀} ≤
      (n : ℝ) ^ 2 * ∑ j ∈ Finset.range m, ((j : ℝ) + 1) / (2 : ℝ) ^ j := fun m ↦ by
    induction m with
    | zero =>
      have h0 : ({v₀} : Set (Fin n)) ∈ pref 0 := fun x hx ↦ Set.mem_singleton_iff.mpr (Fin.ext (by
        simpa [v₀] using lt_of_lt_of_le (Set.mem_ofPred_eq.mp hx) (Nat.min_le_right n 1)))
      simp [hittingTimeFrom_eq_zero_of_mem h0]
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hadd := hittingTimeFrom_le_hittingTimeFrom_add (B₁ := pref m) (B₂ := pref (m + 1))
        (C := (n : ℝ) ^ 2 * (((m : ℝ) + 1) / (2 : ℝ) ^ m))
        (Set.subset_univ _) (Set.subset_univ _) (fun _ _ hX hXY ↦ hX.trans hXY)
        hstart (by positivity) fun Z hZm hvZ ↦ ?_
      · linarith
      · have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
        by_cases hle : n ≤ 2 ^ m
        · have hZn : Z ∈ pref (m + 1) := fun x hx ↦
            hZm (by simp only [Set.mem_ofPred_eq] at hx ⊢; omega)
          rw [hittingTimeFrom_eq_zero_of_mem hZn]; positivity
        · have hle' : 2 ^ m < n := Nat.lt_of_not_ge hle
          let S : Set (Fin n) := {x | x.val < min n (2 ^ (m + 1))}
          have hsub_int : S \ Z ⊆ {x : Fin n | 2 ^ m ≤ x.val ∧
              x.val < 2 ^ m + (min n (2 ^ (m + 1)) - 2 ^ m)} := fun x ⟨hxS, hxZ⟩ ↦
            ⟨by by_contra hlt; exact hxZ (hZm (by simp [Nat.min_eq_right hle'.le]; omega)),
              by rw [Set.mem_ofPred_eq] at hxS; omega⟩
          have hd_le : min n (2 ^ (m + 1)) - 2 ^ m ≤ 2 ^ m :=
            Nat.sub_le_iff_le_add.mpr ((Nat.min_le_right n (2 ^ (m + 1))).trans_eq hpow)
          have hcard_le : (S \ Z).ncard ≤ 2 ^ m :=
            (Set.ncard_le_ncard hsub_int (Set.toFinite _)).trans
              ((ncard_interval_fin (by omega)).trans_le hd_le)
          refine (hittingTimeFrom_superset_le (D := D) (S := S)
            (C := (n : ℝ) ^ 2 / (2 : ℝ) ^ m) (m := 2 ^ m) (hstart.mono hvZ) (by positivity)
            hcard_le fun X hZX _ w ⟨_, hwX⟩ ↦ ?_).trans
            ((mul_le_mul_of_nonneg_left (harmonic_two_pow_le m)
              (by positivity)).trans_eq (by ring))
          have hw_ge : 2 ^ m ≤ w.val := by
            by_contra hlt; exact hwX (hZX (hZm (by simp [Nat.min_eq_right hle'.le]; omega)))
          let P : Set (Fin n) := {u | 0 ≤ u.val ∧ u.val < 0 + 2 ^ m}
          rw [continuousExpandProb_of_notMem hwX, Fintype.card_fin]
          have hin_ge : (2 : ℝ) ^ m * (n : ℝ)⁻¹ ≤ inMutantWeight D X w := by
            rw [show (2 : ℝ) ^ m = (P.ncard : ℝ) by
                rw [ncard_interval_fin (by omega)]; push_cast; rfl,
              ← sum_indicator_const_eq_ncard_mul P (n : ℝ)⁻¹, inMutantWeight_def]
            refine Finset.sum_le_sum fun u _ ↦ ?_
            by_cases huP : u ∈ P
            · have hu_lt : u.val < 2 ^ m := by simpa [P] using huP
              have huX : u ∈ X := hZX (hZm (by simp [Nat.min_eq_right hle'.le, hu_lt]))
              have hadj : D.Adj u w := Fin.lt_def.mpr (lt_of_lt_of_le hu_lt hw_ge)
              have hdeg : (D.outDegree u : ℝ) ≤ (n : ℝ) := by
                have h := outDegree_le_card D u; rw [Fintype.card_fin] at h; exact_mod_cast h
              have hinv : (n : ℝ)⁻¹ ≤ (D.outDegree u : ℝ)⁻¹ :=
                inv_anti₀ (by exact_mod_cast Digraph.outDegree_pos_iff.mpr ⟨w, hadj⟩) hdeg
              rw [Set.indicator_of_mem huP,
                Set.indicator_of_mem (⟨huX, hadj⟩ : u ∈ {u | u ∈ X ∧ D.Adj u w})]; exact hinv
            · rw [Set.indicator_of_notMem huP]
              exact Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) u
          exact (by field_simp : ((n : ℝ) ^ 2 / (2 : ℝ) ^ m)⁻¹ =
            (n : ℝ)⁻¹ * ((2 : ℝ) ^ m * (n : ℝ)⁻¹)).trans_le
            (mul_le_mul_of_nonneg_left hin_ge (by positivity))
  have hpref_n : pref n = {Set.univ} := by
    ext X; simp only [pref, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    have hmin : min n (2 ^ n) = n := Nat.min_eq_left n.lt_two_pow_self.le
    exact ⟨fun h ↦ Set.eq_univ_of_forall fun x ↦
        h (by rw [Set.mem_ofPred_eq, hmin]; exact x.isLt),
      fun h ↦ h ▸ Set.subset_univ _⟩
  rw [colonizationTime_def, colonizationTimeFrom_eq_hittingTimeFrom, ← hpref_n]
  refine (hchain n).trans ?_; rw [sum_dyadic_linear_eq]
  have : 0 ≤ (2 * (n : ℝ) + 4) / (2 : ℝ) ^ n := by positivity
  nlinarith

/-- On `totalOrderDigraph n` (`n ≥ 1`), `⟨0, hn⟩` is the unique singleton starting state, so
`T(TO_n) = T(TO_n, 0)`. -/
theorem maxColonizationTime_totalOrderDigraph {n : ℕ} (hn : 0 < n) :
    maxColonizationTime (totalOrderDigraph n) =
      colonizationTime (totalOrderDigraph n) ⟨0, hn⟩ := by
  refine maxColonizationTime_eq_of_const (isStartingState_totalOrderDigraph_zero hn) fun v hv ↦ ?_
  have hsrc : (totalOrderDigraph n).IsSource ⟨0, hn⟩ := fun _ hlt ↦ by simp [Fin.lt_def] at hlt
  rw [hsrc.eq_of_reflTransGen ((isStartingState_singleton_iff.mp hv) ⟨0, hn⟩)]

/-- Total order digraph colonization time asymptotics (`\label{thm:total-order}`, Theorem 10,
`arxiv.tex:L1041-1043`): `T(TO_{n+1}, 0) = Θ((n + 1) ^ 2)`. -/
theorem isTheta_colonizationTime_totalOrderDigraph :
    (fun n : ℕ ↦ colonizationTime (totalOrderDigraph (n + 1)) ⟨0, Nat.succ_pos n⟩) =Θ[atTop]
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2) := by
  refine isTheta_of_eventually_bounds (c₁ := 1 / 2) (c₂ := 4) (by norm_num) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hm2 : 2 ≤ n + 1 := by omega
  have hm_r : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hm2
  have hlo := colonizationTime_totalOrderDigraph_ge hm2
  exact ⟨by positivity, by nlinarith, colonizationTime_totalOrderDigraph_le (Nat.succ_pos n)⟩

/-- Worst-case total order digraph colonization time asymptotics (`\label{thm:total-order}`,
Theorem 10, `arxiv.tex:L1041-1043`): `T(TO_{n+1}) = Θ((n + 1) ^ 2)`. -/
theorem isTheta_maxColonizationTime_totalOrderDigraph :
    (fun n : ℕ ↦ maxColonizationTime (totalOrderDigraph (n + 1))) =Θ[atTop]
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2) :=
  EventuallyEq.trans_isTheta
    (Eventually.of_forall fun n ↦ maxColonizationTime_totalOrderDigraph (Nat.succ_pos n))
    isTheta_colonizationTime_totalOrderDigraph

/-- Witness at `n = 8` (`k = 3`, `totalOrderDigraph 8`) for `arxiv.tex:L1058-1062` (proof of
`\label{thm:total-order}`) that while `T(TO_8, 0) ≤ 4 · 8²`, the exact dyadic block harmonic sum
`∑_{i=1}^3 (8² / 2^{i-1}) H_{2^{i-1}}` equals `(109 / 48) · 8² = 436 / 3`, refuting the intermediate
claim `∑_{i=1}^k (n² / 2^{i-1}) H_{2^{i-1}} ≤ 2 n²` caused by omitting `log 2` in
`H_{2^{i-1}} ≈ i - 1`. -/
theorem errata_totalOrder_dyadicSum_gt_two_sq :
    let n : ℕ := 8
    colonizationTime (totalOrderDigraph n) ⟨0, by decide⟩ ≤ 4 * (n : ℝ) ^ 2 ∧
    (∑ i ∈ Finset.Icc 1 3, ((n : ℝ) ^ 2 / (2 : ℝ) ^ (i - 1)) * (harmonic (2 ^ (i - 1)) : ℝ)) =
      (109 / 48 : ℝ) * (n : ℝ) ^ 2 ∧
    ¬ ((∑ i ∈ Finset.Icc 1 3,
        ((n : ℝ) ^ 2 / (2 : ℝ) ^ (i - 1)) * (harmonic (2 ^ (i - 1)) : ℝ)) ≤
      2 * (n : ℝ) ^ 2) := by
  intro n
  have hcol : colonizationTime (totalOrderDigraph n) ⟨0, by decide⟩ ≤ 4 * (n : ℝ) ^ 2 :=
    colonizationTime_totalOrderDigraph_le (by decide)
  have hsum : (∑ i ∈ Finset.Icc 1 3, ((n : ℝ) ^ 2 / (2 : ℝ) ^ (i - 1)) *
      (harmonic (2 ^ (i - 1)) : ℝ)) = (109 / 48 : ℝ) * (n : ℝ) ^ 2 := by
    have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
    have hH1 : (harmonic 1 : ℝ) = 1 := by simp [harmonic]
    have hH2 : (harmonic 2 : ℝ) = 3 / 2 := by simp [harmonic]; norm_num
    have hH4 : (harmonic 4 : ℝ) = 25 / 12 := by simp [harmonic]; norm_num
    rw [hIcc]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      or_self, not_false_eq_true]
    dsimp only [n]
    norm_num [hH1, hH2, hH4]
  refine ⟨hcol, hsum, ?_⟩
  rw [hsum]
  dsimp only [n]
  norm_num

end TotalOrderDigraph

end Papers.arxiv_2410_09476
