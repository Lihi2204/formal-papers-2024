module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Fahrbach, Srikumar Ramalingam,
   Morteza Zadimoghaddam, Sara Ahmadian, Gui Citovsky, Giulia DeSalvo, "GIST: Greedy Independent
   Set Thresholding for Max-Min Diversification with Submodular Utility", arXiv:2405.18754,
   https://arxiv.org/abs/2405.18754. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import CslibFrontier.Algorithms.Lean.Submodular.Greedy
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Max-Min Diversification with Monotone Submodular Utility (MDMS)

Formalizes Section 2, Section 2.1, Appendix A (`app:not_submodular`), and Appendix B
(`sec:greedy-no-approx`) of Matthew Fahrbach, Srikumar Ramalingam, Morteza Zadimoghaddam,
Sara Ahmadian, Gui Citovsky, and Giulia DeSalvo, *GIST: Greedy Independent Set Thresholding for
Max-Min Diversification with Submodular Utility* (`arXiv:2405.18754`).

## Main definitions

* `Papers.arxiv_2405_18754.diameter`: the pairwise diameter `max_{u, v ∈ V} dist u v`.
* `Papers.arxiv_2405_18754.diversity`: the max-min diversity `div(S)` equal to
  `min_{u ≠ v ∈ S} dist u v` for `|S| ≥ 2` and `diameter V` for `|S| ≤ 1`.
* `Papers.arxiv_2405_18754.mdmsObj`, `Papers.arxiv_2405_18754.mdmsOpt`: the MDMS objective
  `f(S) = g(S) + λ · div(S)` and its cardinality-constrained optimum `OPT`.
* `Papers.arxiv_2405_18754.intersectionGraph`: the distance-`d` intersection graph `G_d(V)`.
* `Papers.arxiv_2405_18754.simpleWarmupAlg`: the warm-up `(e - 1)/(2e - 1) > 0.387` algorithm.
* `Papers.arxiv_2405_18754.standardGreedy`, `Papers.arxiv_2405_18754.unrestrictedGreedy`:
  standard and negative-marginal greedy heuristics on `f`.

## Main results

* `Papers.arxiv_2405_18754.diversity_antitone`: `div(S)` is antitone on subsets of `V`.
* `Papers.arxiv_2405_18754.simpleWarmupAlg_approx`: the `(e - 1)/(2e - 1)`-approximation
  guarantee for the warm-up algorithm (Section 2.1) together with `0.387 < (e - 1)/(2e - 1)`.
* `Papers.arxiv_2405_18754.mdmsObj_not_submodular_pseudometric`,
  `Papers.arxiv_2405_18754.mdmsObj_monotone_not_submodular_pseudometric`,
  `Papers.arxiv_2405_18754.mdmsObj_not_submodular_metric`,
  `Papers.arxiv_2405_18754.mdmsObj_monotone_not_submodular_metric`:
  non-submodularity of `f(S)` (Remark in Section 2 & Appendix A `app:not_submodular`).
* `Papers.arxiv_2405_18754.standardGreedy_no_const_approx`,
  `Papers.arxiv_2405_18754.unrestrictedGreedy_no_const_approx`:
  failure of standard and unrestricted greedy to achieve any constant-factor approximation
  (Appendix B `sec:greedy-no-approx`).
-/

public section

namespace Papers.arxiv_2405_18754

open Cslib.Algorithms.Lean.Submodular

/-! ### Diameter and max-min diversity -/

section Diversity

variable {α : Type*} [PseudoMetricSpace α]

/-- The pairwise diameter `max_{u, v ∈ V} dist u v` of a finite point set `V` (taking value `0`
when `V` is empty). -/
noncomputable def diameter (V : Finset α) : ℝ :=
  if h : (V ×ˢ V).Nonempty then
    (V ×ˢ V).sup' h (fun p ↦ dist p.1 p.2)
  else
    0

/-- Diameter of the empty set is `0`. -/
@[simp]
theorem diameter_empty : diameter (∅ : Finset α) = 0 := by
  simp [diameter]

/-- Diameter is always nonnegative. -/
theorem diameter_nonneg (V : Finset α) : 0 ≤ diameter V := by
  unfold diameter
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    exact dist_nonneg.trans (Finset.le_sup' (f := fun q : α × α ↦ dist q.1 q.2) hp)
  · exact le_rfl

/-- Every pairwise distance inside `V` is bounded above by `diameter V`. -/
theorem dist_le_diameter {V : Finset α} {u v : α} (hu : u ∈ V) (hv : v ∈ V) :
    dist u v ≤ diameter V := by
  unfold diameter
  have hmem : (u, v) ∈ V ×ˢ V := Finset.mem_product.2 ⟨hu, hv⟩
  have hne : (V ×ˢ V).Nonempty := ⟨(u, v), hmem⟩
  rw [dite_eq_left hne]
  exact Finset.le_sup' (f := fun q : α × α ↦ dist q.1 q.2) hmem

/-- A nonempty finite set attains its diameter at some pair of points. -/
theorem exists_dist_eq_diameter {V : Finset α} (hV : V.Nonempty) :
    ∃ u ∈ V, ∃ v ∈ V, dist u v = diameter V := by
  unfold diameter
  have hne : (V ×ˢ V).Nonempty := hV.product hV
  rw [dite_eq_left hne]
  obtain ⟨⟨u, v⟩, huv, heq⟩ := Finset.exists_mem_eq_sup' hne (fun q : α × α ↦ dist q.1 q.2)
  obtain ⟨hu, hv⟩ := Finset.mem_product.1 huv
  exact ⟨u, hu, v, hv, heq.symm⟩

/-- Upper-bound characterization of `diameter V` for nonempty `V`. -/
theorem diameter_le_iff {V : Finset α} (hV : V.Nonempty) {c : ℝ} :
    diameter V ≤ c ↔ ∀ u ∈ V, ∀ v ∈ V, dist u v ≤ c := by
  constructor
  · intro h u hu v hv
    exact (dist_le_diameter hu hv).trans h
  · intro h
    obtain ⟨u, hu, v, hv, heq⟩ := exists_dist_eq_diameter hV
    rw [← heq]
    exact h u hu v hv

/-- The diameter of a subset is at most the diameter of the ambient set. -/
theorem diameter_mono {S V : Finset α} (hSV : S ⊆ V) : diameter S ≤ diameter V := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have h0 : diameter (∅ : Finset α) = 0 := by simp [diameter]
    rw [h0]
    exact diameter_nonneg V
  · exact (diameter_le_iff hS).2 fun u hu v hv ↦ dist_le_diameter (hSV hu) (hSV hv)

/-- The max-min diversity `div(S)` with respect to ground set `V`: the minimum pairwise distance
between distinct points of `S` when `|S| ≥ 2`, and `diameter V` when `|S| ≤ 1`. -/
noncomputable def diversity (V S : Finset α) : ℝ := by
  classical
  exact if h : S.offDiag.Nonempty then
    S.offDiag.inf' h (fun p ↦ dist p.1 p.2)
  else
    diameter V

/-- When `|S| ≤ 1`, `diversity V S` equals `diameter V`. -/
theorem diversity_eq_diameter_of_card_le_one {V S : Finset α} (hS : S.card ≤ 1) :
    diversity V S = diameter V := by
  classical
  unfold diversity
  have hempty : ¬ S.offDiag.Nonempty := by
    rintro ⟨⟨u, v⟩, huv⟩
    obtain ⟨hu, hv, hne⟩ := Finset.mem_offDiag.1 huv
    have h2 : 2 ≤ S.card := Finset.one_lt_card.2 ⟨u, hu, v, hv, hne⟩
    omega
  simp [hempty]

/-- `diversity V ∅ = diameter V`. -/
@[simp]
theorem diversity_empty (V : Finset α) : diversity V ∅ = diameter V :=
  diversity_eq_diameter_of_card_le_one (by simp)

/-- `diversity V {x} = diameter V`. -/
@[simp]
theorem diversity_singleton (V : Finset α) (x : α) : diversity V {x} = diameter V :=
  diversity_eq_diameter_of_card_le_one (by simp)

/-- Max-min diversity is always nonnegative. -/
theorem diversity_nonneg (V S : Finset α) : 0 ≤ diversity V S := by
  classical
  unfold diversity
  split_ifs with h
  · exact (Finset.le_inf'_iff h _).2 fun p _ ↦ dist_nonneg
  · exact diameter_nonneg V

/-- For distinct `u, v ∈ S`, `diversity V S ≤ dist u v`. -/
theorem diversity_le_dist {V S : Finset α} {u v : α} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
    diversity V S ≤ dist u v := by
  classical
  unfold diversity
  have hmem : (u, v) ∈ S.offDiag := Finset.mem_offDiag.2 ⟨hu, hv, huv⟩
  have hne : S.offDiag.Nonempty := ⟨(u, v), hmem⟩
  rw [dite_eq_left hne]
  exact Finset.inf'_le (f := fun q : α × α ↦ dist q.1 q.2) hmem

/-- When `|S| ≥ 2`, `diversity V S` is attained by some distinct pair in `S`. -/
theorem exists_dist_eq_diversity {V S : Finset α} (hS : 2 ≤ S.card) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ dist u v = diversity V S := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
  have hne : S.offDiag.Nonempty := ⟨(a, b), Finset.mem_offDiag.2 ⟨ha, hb, hab⟩⟩
  unfold diversity
  rw [dite_eq_left hne]
  obtain ⟨⟨u, v⟩, huv, heq⟩ := Finset.exists_mem_eq_inf' hne (fun q : α × α ↦ dist q.1 q.2)
  obtain ⟨hu, hv, hne'⟩ := Finset.mem_offDiag.1 huv
  exact ⟨u, hu, v, hv, hne', heq.symm⟩

/-- For any subset `S ⊆ V`, `diversity V S ≤ diameter V`. -/
theorem diversity_le_diameter {V S : Finset α} (hSV : S ⊆ V) : diversity V S ≤ diameter V := by
  by_cases hS : 2 ≤ S.card
  · obtain ⟨u, hu, v, hv, huv, heq⟩ := exists_dist_eq_diversity (V := V) hS
    rw [← heq]
    exact dist_le_diameter (hSV hu) (hSV hv)
  · rw [diversity_eq_diameter_of_card_le_one (by omega)]

/-- The max-min diversity `div(S)` is monotone decreasing on subsets of `V`. -/
theorem diversity_antitone {V S T : Finset α} (hST : S ⊆ T) (hTV : T ⊆ V) :
    diversity V T ≤ diversity V S := by
  by_cases hS : 2 ≤ S.card
  · obtain ⟨u, hu, v, hv, huv, heq⟩ := exists_dist_eq_diversity (V := V) hS
    rw [← heq]
    exact diversity_le_dist (hST hu) (hST hv) huv
  · rw [diversity_eq_diameter_of_card_le_one (V := V) (S := S) (by omega)]
    exact diversity_le_diameter hTV

/-- Lower-bound criterion for `diversity V S`. -/
theorem le_diversity_of_forall_dist {V S : Finset α} {d : ℝ} (hd : d ≤ diameter V)
    (hpair : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → d ≤ dist u v) : d ≤ diversity V S := by
  by_cases hS : 2 ≤ S.card
  · obtain ⟨u, hu, v, hv, huv, heq⟩ := exists_dist_eq_diversity (V := V) hS
    rw [← heq]
    exact hpair u hu v hv huv
  · rw [diversity_eq_diameter_of_card_le_one (by omega)]
    exact hd

/-- Lower-bound criterion for `diversity V S` when `|S| ≥ 2`. -/
theorem le_diversity_of_card_ge_two {V S : Finset α} {d : ℝ} (hS : 2 ≤ S.card)
    (hpair : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → d ≤ dist u v) : d ≤ diversity V S := by
  obtain ⟨u, hu, v, hv, huv, heq⟩ := exists_dist_eq_diversity (V := V) hS
  rw [← heq]
  exact hpair u hu v hv huv

/-- Diversity of a distinct pair `{u, v}` is `dist u v`. -/
theorem diversity_pair [DecidableEq α] {V : Finset α} {u v : α} (huv : u ≠ v) :
    diversity V {u, v} = dist u v := by
  apply le_antisymm
  · exact diversity_le_dist (by simp) (by simp) huv
  · apply le_diversity_of_card_ge_two
    · rw [Finset.card_pair huv]
    · intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact le_rfl
      · rw [dist_comm]
      · exact absurd rfl hab

/-! ### MDMS objective, optimal value, and intersection graph -/

/-- The MDMS objective function `f(S) = g(S) + λ · div(S)` (Eq. `eqn:objective_function`). -/
noncomputable def mdmsObj (V : Finset α) (g : Finset α → ℝ) (lam : ℝ) (S : Finset α) : ℝ :=
  g S + lam * diversity V S

/-- Additive decomposition of the MDMS objective `f(S) = g(S) + λ · div(S)`. -/
theorem mdmsObj_eq_add (V : Finset α) (g : Finset α → ℝ) (lam : ℝ) (S : Finset α) :
    mdmsObj V g lam S = g S + lam * diversity V S := by
  rfl

/-- The finite collection of feasible subsets `S ⊆ V` with `|S| ≤ k`. -/
def feasibleSubsets (V : Finset α) (k : ℕ) : Finset (Finset α) :=
  V.powerset.filter (fun S ↦ S.card ≤ k)

omit [PseudoMetricSpace α] in
/-- `∅` is always feasible, so `feasibleSubsets V k` is nonempty. -/
theorem empty_mem_feasibleSubsets (V : Finset α) (k : ℕ) : ∅ ∈ feasibleSubsets V k := by
  simp [feasibleSubsets]

omit [PseudoMetricSpace α] in
/-- `feasibleSubsets V k` is always nonempty. -/
theorem feasibleSubsets_nonempty (V : Finset α) (k : ℕ) : (feasibleSubsets V k).Nonempty :=
  ⟨∅, empty_mem_feasibleSubsets V k⟩

omit [PseudoMetricSpace α] in
/-- Membership characterization for `feasibleSubsets`. -/
theorem mem_feasibleSubsets_iff {V S : Finset α} {k : ℕ} :
    S ∈ feasibleSubsets V k ↔ S ⊆ V ∧ S.card ≤ k := by
  simp [feasibleSubsets]

/-- The optimal MDMS objective value `OPT = max_{S ⊆ V : |S| ≤ k} f(S)`. -/
noncomputable def mdmsOpt (V : Finset α) (g : Finset α → ℝ) (lam : ℝ) (k : ℕ) : ℝ :=
  (feasibleSubsets V k).sup' (feasibleSubsets_nonempty V k) (mdmsObj V g lam)

/-- Every feasible subset has objective value at most `mdmsOpt`. -/
theorem mdmsObj_le_mdmsOpt {V S : Finset α} {g : Finset α → ℝ} {lam : ℝ} {k : ℕ}
    (hSV : S ⊆ V) (hSk : S.card ≤ k) :
    mdmsObj V g lam S ≤ mdmsOpt V g lam k :=
  Finset.le_sup' (f := mdmsObj V g lam) (mem_feasibleSubsets_iff.2 ⟨hSV, hSk⟩)

/-- Some feasible subset attains `mdmsOpt`. -/
theorem exists_mdmsOpt_eq (V : Finset α) (g : Finset α → ℝ) (lam : ℝ) (k : ℕ) :
    ∃ S ⊆ V, S.card ≤ k ∧ mdmsObj V g lam S = mdmsOpt V g lam k := by
  obtain ⟨S, hS, heq⟩ := Finset.exists_mem_eq_sup' (feasibleSubsets_nonempty V k) (mdmsObj V g lam)
  obtain ⟨hSV, hSk⟩ := mem_feasibleSubsets_iff.1 hS
  exact ⟨S, hSV, hSk, heq.symm⟩

/-- Nonnegativity of `mdmsObj` when `g` is nonnegative and `lam ≥ 0`. -/
theorem mdmsObj_nonneg {V S : Finset α} {g : Finset α → ℝ} {lam : ℝ}
    (hg : 0 ≤ g S) (hlam : 0 ≤ lam) : 0 ≤ mdmsObj V g lam S := by
  unfold mdmsObj
  exact add_nonneg hg (mul_nonneg hlam (diversity_nonneg V S))

/-- Nonnegativity of `mdmsOpt` when `0 ≤ g ∅` and `lam ≥ 0`. -/
theorem mdmsOpt_nonneg {V : Finset α} {g : Finset α → ℝ} {lam : ℝ} {k : ℕ}
    (hg0 : 0 ≤ g ∅) (hlam : 0 ≤ lam) : 0 ≤ mdmsOpt V g lam k :=
  (mdmsObj_nonneg hg0 hlam).trans (mdmsObj_le_mdmsOpt (Finset.empty_subset V) (by simp))

/-- The distance-`d` intersection graph `G_d(V)` on ground set `V`: distinct points `u, v ∈ V`
are adjacent iff `dist u v < d` (Section 2). -/
def intersectionGraph (V : Finset α) (d : ℝ) : SimpleGraph α where
  Adj u v := u ∈ V ∧ v ∈ V ∧ u ≠ v ∧ dist u v < d
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.1.symm, by rw [dist_comm]; exact h.2.2.2⟩⟩
  loopless := ⟨fun _ h ↦ h.2.2.1 rfl⟩

/-- Characterization of independent sets of `G_d(V)` among subsets of `V`. -/
theorem isIndepSet_intersectionGraph_iff {V S : Finset α} {d : ℝ} (hSV : S ⊆ V) :
    (intersectionGraph V d).IsIndepSet (S : Set α) ↔
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → d ≤ dist u v := by
  constructor
  · intro hind u hu v hv huv
    have hnot := hind hu hv huv
    by_contra hlt
    exact hnot ⟨hSV hu, hSV hv, huv, not_le.1 hlt⟩
  · intro h u hu v hv huv hadj
    exact not_le.2 hadj.2.2.2 (h u hu v hv huv)

/-- An independent set `S ⊆ V` of `G_d(V)` has diversity at least `d`, provided `d ≤ diameter V`
or `|S| ≥ 2`. -/
theorem le_diversity_of_isIndepSet {V S : Finset α} {d : ℝ} (hSV : S ⊆ V)
    (hind : (intersectionGraph V d).IsIndepSet (S : Set α))
    (hguard : d ≤ diameter V ∨ 2 ≤ S.card) :
    d ≤ diversity V S := by
  have hpair := (isIndepSet_intersectionGraph_iff hSV).1 hind
  rcases hguard with hd | hcard
  · exact le_diversity_of_forall_dist hd hpair
  · exact le_diversity_of_card_ge_two hcard hpair

/-! ### Diametrical pair selection -/

/-- Scan a list of pairs `(u, v)` to find a pair maximizing `dist u v`. -/
noncomputable def scanBestPair (best : α × α) : List (α × α) → α × α
  | [] => best
  | p :: ps =>
    if dist best.1 best.2 < dist p.1 p.2 then
      scanBestPair p ps
    else
      scanBestPair best ps

private theorem scanBestPair_mem {best : α × α} {ps : List (α × α)} :
    scanBestPair best ps = best ∨ scanBestPair best ps ∈ ps := by
  induction ps generalizing best with
  | nil => exact Or.inl rfl
  | cons p ps ih =>
    unfold scanBestPair
    split_ifs
    · rcases ih (best := p) with h | h
      · exact Or.inr (by rw [h]; exact List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem p h)
    · rcases ih (best := best) with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem p h)

private theorem dist_le_scanBestPair (best : α × α) (ps : List (α × α)) :
    dist best.1 best.2 ≤ dist (scanBestPair best ps).1 (scanBestPair best ps).2 ∧
      ∀ p ∈ ps, dist p.1 p.2 ≤ dist (scanBestPair best ps).1 (scanBestPair best ps).2 := by
  induction ps generalizing best with
  | nil => exact ⟨le_rfl, fun _ h ↦ absurd h (List.not_mem_nil)⟩
  | cons p ps ih =>
    unfold scanBestPair
    split_ifs with hlt
    · obtain ⟨h1, h2⟩ := ih p
      refine ⟨hlt.le.trans h1, fun q hq ↦ ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact h1
      · exact h2 q hq
    · obtain ⟨h1, h2⟩ := ih best
      refine ⟨h1, fun q hq ↦ ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact (not_lt.1 hlt).trans h1
      · exact h2 q hq

/-- Deterministic diametrical pair `{u, v} ⊆ xs.toFinset` achieving `diameter xs.toFinset`. -/
noncomputable def diametricalPair [DecidableEq α] (xs : List α) : Finset α :=
  match xs with
  | [] => ∅
  | x :: rest =>
    let pairs := (x :: rest).flatMap fun u ↦ (x :: rest).map fun v ↦ (u, v)
    let best := scanBestPair (x, x) pairs
    {best.1, best.2}

/-- `diametricalPair xs` is a subset of `xs.toFinset`. -/
theorem diametricalPair_subset [DecidableEq α] (xs : List α) :
    diametricalPair xs ⊆ xs.toFinset := by
  cases xs with
  | nil => simp [diametricalPair]
  | cons x rest =>
    dsimp only [diametricalPair]
    set pairs := (x :: rest).flatMap fun u ↦ (x :: rest).map fun v ↦ (u, v)
    have hmem := scanBestPair_mem (best := (x, x)) (ps := pairs)
    have h12 : (scanBestPair (x, x) pairs).1 ∈ x :: rest ∧
        (scanBestPair (x, x) pairs).2 ∈ x :: rest := by
      rcases hmem with heq | hmem'
      · rw [heq]
        exact ⟨List.mem_cons_self .., List.mem_cons_self ..⟩
      · simp only [pairs, List.mem_flatMap, List.mem_map] at hmem'
        obtain ⟨u, hu, v, hv, heq⟩ := hmem'
        rw [← heq]
        exact ⟨hu, hv⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [List.mem_toFinset]
    rcases hz with rfl | rfl
    · exact h12.1
    · exact h12.2

/-- `diametricalPair xs` has cardinality at most `2`. -/
theorem card_diametricalPair_le [DecidableEq α] (xs : List α) :
    (diametricalPair xs).card ≤ 2 := by
  cases xs with
  | nil => simp [diametricalPair]
  | cons x rest =>
    dsimp only [diametricalPair]
    exact Finset.card_le_two

/-- `diametricalPair xs` attains the full diameter of `xs.toFinset`. -/
theorem diversity_diametricalPair [DecidableEq α] (xs : List α) :
    diversity xs.toFinset (diametricalPair xs) = diameter xs.toFinset := by
  cases xs with
  | nil => simp [diametricalPair]
  | cons x rest =>
    dsimp only [diametricalPair]
    set V := (x :: rest).toFinset
    set pairs := (x :: rest).flatMap fun u ↦ (x :: rest).map fun v ↦ (u, v)
    set best := scanBestPair (x, x) pairs
    have hspec := dist_le_scanBestPair (x, x) pairs
    have hmem := scanBestPair_mem (best := (x, x)) (ps := pairs)
    have hbest_mem : best.1 ∈ V ∧ best.2 ∈ V := by
      rcases hmem with heq | hmem'
      · change (scanBestPair (x, x) pairs).1 ∈ V ∧ (scanBestPair (x, x) pairs).2 ∈ V
        rw [heq]
        exact ⟨by simp [V], by simp [V]⟩
      · simp only [pairs, List.mem_flatMap, List.mem_map] at hmem'
        obtain ⟨u, hu, v, hv, heq⟩ := hmem'
        change (scanBestPair (x, x) pairs).1 ∈ V ∧ (scanBestPair (x, x) pairs).2 ∈ V
        rw [← heq]
        exact ⟨List.mem_toFinset.2 hu, List.mem_toFinset.2 hv⟩
    have hdist_eq : dist best.1 best.2 = diameter V := by
      apply le_antisymm
      · exact dist_le_diameter hbest_mem.1 hbest_mem.2
      · refine (diameter_le_iff ⟨x, by simp [V]⟩).2 fun u hu v hv ↦ ?_
        have hp : (u, v) ∈ pairs := by
          simp only [pairs, List.mem_flatMap, List.mem_map]
          exact ⟨u, List.mem_toFinset.1 hu, v, List.mem_toFinset.1 hv, rfl⟩
        exact hspec.2 (u, v) hp
    by_cases hne : best.1 ≠ best.2
    · rw [diversity_pair hne, hdist_eq]
    · push Not at hne
      rw [hne, Finset.pair_eq_singleton, diversity_singleton]

/-! ### Section 2.1: Warm-up 0.387-approximation algorithm -/

/-- The warm-up algorithm of Section 2.1: runs classic greedy for `g` to obtain `S₁`, takes a
diametrical pair `S₂` (when `k ≥ 2`), and returns whichever feasible set maximizes `f`. -/
noncomputable def simpleWarmupAlg [DecidableEq α] (xs : List α) (g : Finset α → ℝ)
    (lam : ℝ) (k : ℕ) : Finset α :=
  let s1 := submodularGreedy g xs k
  let s2 := diametricalPair xs
  if 2 ≤ k ∧ mdmsObj xs.toFinset g lam s1 < mdmsObj xs.toFinset g lam s2 then
    s2
  else
    s1

/-- `simpleWarmupAlg` outputs a subset of `xs.toFinset`. -/
theorem simpleWarmupAlg_subset [DecidableEq α] (xs : List α) (g : Finset α → ℝ)
    (lam : ℝ) (k : ℕ) :
    simpleWarmupAlg xs g lam k ⊆ xs.toFinset := by
  unfold simpleWarmupAlg
  dsimp only
  split_ifs
  · exact diametricalPair_subset xs
  · exact submodularGreedy_subset_toFinset g xs k

/-- `simpleWarmupAlg` respects the cardinality budget `k`. -/
theorem card_simpleWarmupAlg_le [DecidableEq α] (xs : List α) (g : Finset α → ℝ)
    (lam : ℝ) (k : ℕ) :
    (simpleWarmupAlg xs g lam k).card ≤ k := by
  unfold simpleWarmupAlg
  dsimp only
  split_ifs with h
  · exact (card_diametricalPair_le xs).trans h.1
  · exact card_submodularGreedy_le g xs k

/-- Numerical lower bound `0.387 < (e - 1) / (2e - 1)` from Section 2.1. -/
theorem warmup_ratio_gt : (0.387 : ℝ) < (Real.exp 1 - 1) / (2 * Real.exp 1 - 1) := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hden : 0 < 2 * Real.exp 1 - 1 := by linarith
  rw [lt_div_iff₀ hden]
  linarith

omit [PseudoMetricSpace α] in
/-- For `k ≤ 1`, `submodularGreedy g xs k` achieves `g(S₁) ≥ g(S)` for all feasible `S` of size
at most `k` when `g` is monotone. -/
theorem submodularGreedy_ge_of_card_le_one [DecidableEq α] {xs : List α} {g : Finset α → ℝ}
    (hmono : Monotone g) {k : ℕ} (hk : k ≤ 1) {S : Finset α}
    (hSV : S ⊆ xs.toFinset) (hSk : S.card ≤ k) :
    g S ≤ g (submodularGreedy g xs k) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
  · have hS0 : S = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hSk)
    rw [hS0]
    exact hmono (Finset.empty_subset _)
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hSk with hcard0 | hcard1
    · rw [Finset.card_eq_zero.1 hcard0]
      exact hmono (Finset.empty_subset _)
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hcard1
      have hx : x ∈ xs.eraseDups := by
        rw [List.mem_eraseDups]
        exact List.mem_toFinset.1 (hSV (Finset.mem_singleton_self x))
      have hfilt : x ∈ xs.eraseDups.filter (· ∉ (∅ : Finset α)) := by
        simp [hx]
      unfold submodularGreedy submodularGreedyLoop submodularGreedyStep
      cases hfl : xs.eraseDups.filter (· ∉ (∅ : Finset α)) with
      | nil =>
        rw [hfl] at hfilt
        exact absurd hfilt List.not_mem_nil
      | cons c₀ cs =>
        rw [hfl] at hfilt
        have hsnd := scanCandidates_snd_eq g ∅ (best := c₀) rfl cs
        have hle0 := le_scanCandidates_snd g ∅ c₀ (g (insert c₀ ∅)) cs
        have hle := forall_le_scanCandidates_snd g ∅ c₀ (g (insert c₀ ∅)) cs
        simp only [submodularGreedyLoop]
        rw [← hsnd]
        rcases List.mem_cons.1 hfilt with rfl | hmem
        · exact hle0
        · exact hle x hmem

/-- **Warm-up Approximation Guarantee (Section 2.1)**: For any nonnegative monotone submodular
function `g` and `λ ≥ 0`, `simpleWarmupAlg` outputs a feasible subset achieving at least
`(e - 1) / (2e - 1) > 0.387` of `OPT`. -/
theorem simpleWarmupAlg_approx [DecidableEq α] (xs : List α) {g : Finset α → ℝ}
    (hsub : IsSubmodular g) (hmono : Monotone g) (hg0 : 0 ≤ g ∅)
    {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) :
    (Real.exp 1 - 1) / (2 * Real.exp 1 - 1) * mdmsOpt xs.toFinset g lam k ≤
      mdmsObj xs.toFinset g lam (simpleWarmupAlg xs g lam k) := by
  set V := xs.toFinset
  obtain ⟨Sstar, hSstarV, hSstark, hopt⟩ := exists_mdmsOpt_eq V g lam k
  have he_gt : (1 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hden_pos : 0 < 2 * Real.exp 1 - 1 := by linarith
  have hratio_le_one : (Real.exp 1 - 1) / (2 * Real.exp 1 - 1) ≤ 1 := by
    rw [div_le_one hden_pos]; linarith
  by_cases hk2 : 2 ≤ k
  · set s1 := submodularGreedy g xs k
    set s2 := diametricalPair xs
    have halg_ge_s1 : mdmsObj V g lam s1 ≤ mdmsObj V g lam (simpleWarmupAlg xs g lam k) := by
      unfold simpleWarmupAlg
      dsimp only
      split_ifs with h
      · exact h.2.le
      · exact le_rfl
    have halg_ge_s2 : mdmsObj V g lam s2 ≤ mdmsObj V g lam (simpleWarmupAlg xs g lam k) := by
      unfold simpleWarmupAlg
      dsimp only
      split_ifs with h
      · exact le_rfl
      · push Not at h
        exact h hk2
    have hg_s1 : (1 - Real.exp (-1)) * g Sstar ≤ g s1 :=
      one_sub_exp_neg_one_mul_le_submodularGreedy hsub hmono hg0 xs k hSstarV hSstark
    have hf_s1 : g s1 ≤ mdmsObj V g lam s1 := by
      unfold mdmsObj
      have := mul_nonneg hlam (diversity_nonneg V s1)
      linarith
    have hf_s2 : lam * diversity V Sstar ≤ mdmsObj V g lam s2 := by
      unfold mdmsObj
      have hg_s2 : 0 ≤ g s2 := nonneg_of_empty_nonneg_of_monotone hg0 hmono s2
      have hdiv_s2 : diversity V Sstar ≤ diversity V s2 := by
        rw [diversity_diametricalPair]
        exact diversity_le_diameter hSstarV
      have := mul_le_mul_of_nonneg_left hdiv_s2 hlam
      linarith
    set p : ℝ := Real.exp 1 / (2 * Real.exp 1 - 1)
    have hp0 : 0 ≤ p := div_nonneg (by positivity) hden_pos.le
    have hp1 : 0 ≤ 1 - p := by
      have : p ≤ 1 := (div_le_one hden_pos).2 (by linarith)
      linarith
    have hcoeff1 : p * (1 - Real.exp (-1)) = (Real.exp 1 - 1) / (2 * Real.exp 1 - 1) := by
      have hexp : Real.exp 1 * Real.exp (-1) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      dsimp only [p]
      rw [div_mul_eq_mul_div, mul_sub, mul_one, hexp]
    have hcoeff2 : 1 - p = (Real.exp 1 - 1) / (2 * Real.exp 1 - 1) := by
      dsimp only [p]
      rw [one_sub_div hden_pos.ne']
      ring_nf
    have hcomb1 : p * ((1 - Real.exp (-1)) * g Sstar) ≤
        p * mdmsObj V g lam (simpleWarmupAlg xs g lam k) :=
      mul_le_mul_of_nonneg_left (hg_s1.trans (hf_s1.trans halg_ge_s1)) hp0
    have hcomb2 : (1 - p) * (lam * diversity V Sstar) ≤
        (1 - p) * mdmsObj V g lam (simpleWarmupAlg xs g lam k) :=
      mul_le_mul_of_nonneg_left (hf_s2.trans halg_ge_s2) hp1
    rw [← hopt]
    unfold mdmsObj
    calc (Real.exp 1 - 1) / (2 * Real.exp 1 - 1) * (g Sstar + lam * diversity V Sstar)
        = p * ((1 - Real.exp (-1)) * g Sstar) + (1 - p) * (lam * diversity V Sstar) := by
            rw [← mul_assoc, hcoeff1, hcoeff2]; ring
      _ ≤ p * mdmsObj V g lam (simpleWarmupAlg xs g lam k) +
            (1 - p) * mdmsObj V g lam (simpleWarmupAlg xs g lam k) := add_le_add hcomb1 hcomb2
      _ = mdmsObj V g lam (simpleWarmupAlg xs g lam k) := by ring
  · have hk1 : k ≤ 1 := by omega
    have halg_eq : simpleWarmupAlg xs g lam k = submodularGreedy g xs k := by
      unfold simpleWarmupAlg
      simp [hk2]
    rw [halg_eq]
    have hopt_le : mdmsOpt V g lam k ≤ mdmsObj V g lam (submodularGreedy g xs k) := by
      rw [← hopt]
      unfold mdmsObj
      have hg_ge := submodularGreedy_ge_of_card_le_one hmono hk1 hSstarV hSstark
      have hdiv1 : diversity V Sstar = diameter V :=
        diversity_eq_diameter_of_card_le_one (hSstark.trans hk1)
      have hdiv2 : diversity V (submodularGreedy g xs k) = diameter V :=
        diversity_eq_diameter_of_card_le_one ((card_submodularGreedy_le g xs k).trans hk1)
      rw [hdiv1, hdiv2]
      linarith
    have hopt_nonneg := mdmsOpt_nonneg (V := V) (k := k) hg0 hlam
    exact (mul_le_of_le_one_left hopt_nonneg hratio_le_one).trans hopt_le

end Diversity

/-! ### Remark & Appendix A (`app:not_submodular`): `f(S)` is not submodular -/

section NotSubmodular

/-- Coordinate map `a = 0, b = 1, c = 2, d = 2` on `Fin 4` from Appendix A
(`app:not_submodular`). -/
def appendixACoord : Fin 4 → ℝ := ![0, 1, 2, 2]

/-- Collinear pseudometric on `Fin 4` induced by `a = 0, b = 1, c = d = 2`. -/
local instance instPseudoMetricFin4 : PseudoMetricSpace (Fin 4) :=
  PseudoMetricSpace.induced appendixACoord inferInstance

private theorem dist_fin4_val (i j : Fin 4) :
    dist i j = |appendixACoord i - appendixACoord j| :=
  Real.dist_eq (appendixACoord i) (appendixACoord j)

private theorem diameter_fin4 : diameter (Finset.univ : Finset (Fin 4)) = 2 := by
  apply le_antisymm
  · refine (diameter_le_iff Finset.univ_nonempty).2 fun i _ j _ ↦ ?_
    rw [dist_fin4_val]
    fin_cases i <;> fin_cases j <;> simp [appendixACoord] <;> norm_num
  · have h : dist (0 : Fin 4) (2 : Fin 4) = 2 := by
      rw [dist_fin4_val]; simp [appendixACoord]
    rw [← h]
    exact dist_le_diameter (Finset.mem_univ 0) (Finset.mem_univ 2)

private theorem div_ac_fin4 :
    diversity (Finset.univ : Finset (Fin 4)) ({0, 2} : Finset (Fin 4)) = 2 := by
  rw [diversity_pair (by decide : (0 : Fin 4) ≠ 2), dist_fin4_val]
  simp [appendixACoord]

private theorem div_abc_fin4 :
    diversity (Finset.univ : Finset (Fin 4)) ({0, 1, 2} : Finset (Fin 4)) = 1 := by
  apply le_antisymm
  · have h := diversity_le_dist (V := Finset.univ) (S := ({0, 1, 2} : Finset (Fin 4)))
      (u := 0) (v := 1) (by decide) (by decide) (by decide)
    rw [dist_fin4_val] at h
    simpa [appendixACoord] using h
  · refine le_diversity_of_card_ge_two (by decide) fun u hu v hv huv ↦ ?_
    rw [dist_fin4_val]
    fin_cases u <;> fin_cases v <;> simp_all [appendixACoord] <;> norm_num

private theorem div_acd_fin4 :
    diversity (Finset.univ : Finset (Fin 4)) ({0, 2, 3} : Finset (Fin 4)) = 0 := by
  apply le_antisymm
  · have h := diversity_le_dist (V := Finset.univ) (S := ({0, 2, 3} : Finset (Fin 4)))
      (u := 2) (v := 3) (by decide) (by decide) (by decide)
    rw [dist_fin4_val] at h
    simpa [appendixACoord] using h
  · exact diversity_nonneg _ _

private theorem div_abcd_fin4 :
    diversity (Finset.univ : Finset (Fin 4)) ({0, 1, 2, 3} : Finset (Fin 4)) = 0 := by
  apply le_antisymm
  · have h := diversity_le_dist (V := Finset.univ) (S := ({0, 1, 2, 3} : Finset (Fin 4)))
      (u := 2) (v := 3) (by decide) (by decide) (by decide)
    rw [dist_fin4_val] at h
    simpa [appendixACoord] using h
  · exact diversity_nonneg _ _

/-- **Remark (Section 2) & Appendix A (`app:not_submodular`)**: On the 4-point collinear instance
`a = 0, b = 1, c = d = 2` with `g(S) = 0` and `λ = 1`, the MDMS objective `f(S)` is not
submodular (with `f({a, b, c}) - f({a, c}) = -1 < 0 = f({a, b, c, d}) - f({a, c, d})`). -/
theorem mdmsObj_not_submodular_pseudometric :
    ¬ IsSubmodular (mdmsObj (Finset.univ : Finset (Fin 4)) (fun _ ↦ 0) 1) := by
  intro hsub
  have hS : ({0, 2} : Finset (Fin 4)) ⊆ ({0, 2, 3} : Finset (Fin 4)) := by decide
  have hx : (1 : Fin 4) ∉ ({0, 2, 3} : Finset (Fin 4)) := by decide
  have hmg := hsub.marginalGain_le (A := {0, 2}) (B := {0, 2, 3}) 1 hS hx
  have h1 : insert (1 : Fin 4) ({0, 2} : Finset (Fin 4)) = {0, 1, 2} := by decide
  have h2 : insert (1 : Fin 4) ({0, 2, 3} : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  simp only [marginalGain, mdmsObj, h1, h2, div_ac_fin4, div_abc_fin4, div_acd_fin4,
    div_abcd_fin4] at hmg
  linarith

/-- **Appendix A (`app:not_submodular`, monotone variant)**: With `g(S) = ∑ v ∈ S, 2` and `λ = 1`
on the 4-point instance `a = 0, b = 1, c = d = 2`, `f(S)` is monotone yet still not submodular. -/
theorem mdmsObj_monotone_not_submodular_pseudometric :
    let g : Finset (Fin 4) → ℝ := fun S ↦ ∑ _v ∈ S, (2 : ℝ)
    Monotone (mdmsObj (Finset.univ : Finset (Fin 4)) g 1) ∧
      ¬ IsSubmodular (mdmsObj (Finset.univ : Finset (Fin 4)) g 1) := by
  intro g
  constructor
  · intro S T hST
    unfold mdmsObj
    by_cases heq : S = T
    · rw [heq]
    · have hlt : S.card < T.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hST, heq⟩)
      have hcard : (S.card : ℝ) + 1 ≤ T.card := by exact_mod_cast hlt
      have hdivS : diversity (Finset.univ : Finset (Fin 4)) S ≤ 2 := by
        rw [← diameter_fin4]
        exact diversity_le_diameter (Finset.subset_univ S)
      have hdivT : 0 ≤ diversity (Finset.univ : Finset (Fin 4)) T := diversity_nonneg _ _
      simp only [g, Finset.sum_const, nsmul_eq_mul, one_mul]
      linarith
  · intro hsub
    have hS : ({0, 2} : Finset (Fin 4)) ⊆ ({0, 2, 3} : Finset (Fin 4)) := by decide
    have hx : (1 : Fin 4) ∉ ({0, 2, 3} : Finset (Fin 4)) := by decide
    have hmg := hsub.marginalGain_le (A := {0, 2}) (B := {0, 2, 3}) 1 hS hx
    have h1 : insert (1 : Fin 4) ({0, 2} : Finset (Fin 4)) = {0, 1, 2} := by decide
    have h2 : insert (1 : Fin 4) ({0, 2, 3} : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    simp only [marginalGain, mdmsObj, g, h1, h2, div_ac_fin4, div_abc_fin4, div_acd_fin4,
      div_abcd_fin4, Finset.sum_const, nsmul_eq_mul] at hmg
    have hc1 : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
    have hc2 : ({0, 2} : Finset (Fin 4)).card = 2 := by decide
    have hc3 : ({0, 1, 2, 3} : Finset (Fin 4)).card = 4 := by decide
    have hc4 : ({0, 2, 3} : Finset (Fin 4)).card = 3 := by decide
    rw [hc1, hc2, hc3, hc4] at hmg
    norm_num at hmg

/-- Non-submodularity also holds in a genuine `MetricSpace` (`ℝ`) with four distinct points
`{0, 2, 4, 5}` (`g = 0`, `λ = 1`). -/
theorem mdmsObj_not_submodular_metric :
    let V : Finset ℝ := {0, 2, 4, 5}
    ¬ IsSubmodular (mdmsObj V (fun _ ↦ 0) 1) := by
  intro V hsub
  have hS : ({0, 4} : Finset ℝ) ⊆ ({0, 4, 5} : Finset ℝ) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hx : (2 : ℝ) ∉ ({0, 4, 5} : Finset ℝ) := by norm_num
  have hmg := hsub.marginalGain_le (A := {0, 4}) (B := {0, 4, 5}) 2 hS hx
  have hdiv_04 : diversity V ({0, 4} : Finset ℝ) = 4 := by
    rw [diversity_pair (by norm_num : (0 : ℝ) ≠ 4), Real.dist_eq]; norm_num
  have hdiv_024 : diversity V (insert (2 : ℝ) ({0, 4} : Finset ℝ)) = 2 := by
    apply le_antisymm
    · have h := diversity_le_dist (V := V) (S := insert (2 : ℝ) ({0, 4} : Finset ℝ))
        (u := 0) (v := 2) (by simp) (by simp) (by norm_num)
      rw [Real.dist_eq] at h; norm_num at h; exact h
    · refine le_diversity_of_card_ge_two ?_ fun u hu v hv huv ↦ ?_
      · have hcard : (insert (2 : ℝ) ({0, 4} : Finset ℝ)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_pair (by norm_num)]
        omega
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rw [Real.dist_eq]
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          first | exact absurd rfl huv | norm_num
  have hdiv_045 : diversity V ({0, 4, 5} : Finset ℝ) = 1 := by
    apply le_antisymm
    · have h := diversity_le_dist (V := V) (S := ({0, 4, 5} : Finset ℝ))
        (u := 4) (v := 5) (by simp) (by simp) (by norm_num)
      rw [Real.dist_eq] at h; norm_num at h; exact h
    · refine le_diversity_of_card_ge_two ?_ fun u hu v hv huv ↦ ?_
      · have hcard : ({0, 4, 5} : Finset ℝ).card = 3 := by
          rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_pair (by norm_num)]
        omega
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rw [Real.dist_eq]
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          first | exact absurd rfl huv | norm_num
  have hdiv_0245 : diversity V (insert (2 : ℝ) ({0, 4, 5} : Finset ℝ)) = 1 := by
    apply le_antisymm
    · have h := diversity_le_dist (V := V) (S := insert (2 : ℝ) ({0, 4, 5} : Finset ℝ))
        (u := 4) (v := 5) (by simp) (by simp) (by norm_num)
      rw [Real.dist_eq] at h; norm_num at h; exact h
    · refine le_diversity_of_card_ge_two ?_ fun u hu v hv huv ↦ ?_
      · have hcard : (insert (2 : ℝ) ({0, 4, 5} : Finset ℝ)).card = 4 := by
          rw [Finset.card_insert_of_notMem (by norm_num),
            Finset.card_insert_of_notMem (by norm_num), Finset.card_pair (by norm_num)]
        omega
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rw [Real.dist_eq]
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl huv | norm_num
  simp only [marginalGain, mdmsObj, hdiv_04, hdiv_024, hdiv_045, hdiv_0245] at hmg
  linarith

/-- Monotone yet non-submodular MDMS objective in a genuine `MetricSpace` (`ℝ`) on `{0, 2, 4, 5}`
with linear utility `g(S) = 5 · |S|` and `λ = 1`. -/
theorem mdmsObj_monotone_not_submodular_metric :
    let V : Finset ℝ := {0, 2, 4, 5}
    let g : Finset ℝ → ℝ := fun S ↦ ∑ _v ∈ S, (5 : ℝ)
    (∀ S T, S ⊆ T → T ⊆ V → mdmsObj V g 1 S ≤ mdmsObj V g 1 T) ∧
      ¬ IsSubmodular (mdmsObj V g 1) := by
  intro V g
  have hdiam : diameter V = 5 := by
    apply le_antisymm
    · refine (diameter_le_iff ⟨0, by simp [V]⟩).2 fun u hu v hv ↦ ?_
      simp only [V, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rw [Real.dist_eq]
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;> norm_num
    · have h : dist (0 : ℝ) (5 : ℝ) = 5 := by rw [Real.dist_eq]; norm_num
      rw [← h]
      exact dist_le_diameter (by simp [V]) (by simp [V])
  constructor
  · intro S T hST hTV
    unfold mdmsObj
    by_cases heq : S = T
    · rw [heq]
    · have hlt : S.card < T.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hST, heq⟩)
      have hcard : (S.card : ℝ) + 1 ≤ T.card := by exact_mod_cast hlt
      have hdivS : diversity V S ≤ 5 := by
        rw [← hdiam]
        exact diversity_le_diameter (hST.trans hTV)
      have hdivT : 0 ≤ diversity V T := diversity_nonneg _ _
      simp only [g, Finset.sum_const, nsmul_eq_mul, one_mul]
      linarith
  · intro hsub
    have hS : ({0, 4} : Finset ℝ) ⊆ ({0, 4, 5} : Finset ℝ) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    have hx : (2 : ℝ) ∉ ({0, 4, 5} : Finset ℝ) := by norm_num
    have hmg := hsub.marginalGain_le (A := {0, 4}) (B := {0, 4, 5}) 2 hS hx
    have hdiv_04 : diversity V ({0, 4} : Finset ℝ) = 4 := by
      rw [diversity_pair (by norm_num : (0 : ℝ) ≠ 4), Real.dist_eq]; norm_num
    have hdiv_024 : diversity V (insert (2 : ℝ) ({0, 4} : Finset ℝ)) = 2 := by
      apply le_antisymm
      · have h := diversity_le_dist (V := V) (S := insert (2 : ℝ) ({0, 4} : Finset ℝ))
          (u := 0) (v := 2) (by simp) (by simp) (by norm_num)
        rw [Real.dist_eq] at h; norm_num at h; exact h
      · refine le_diversity_of_card_ge_two ?_ fun u hu v hv huv ↦ ?_
        · have hcard : (insert (2 : ℝ) ({0, 4} : Finset ℝ)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_pair (by norm_num)]
          omega
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rw [Real.dist_eq]
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
            first | exact absurd rfl huv | norm_num
    have hdiv_045 : diversity V ({0, 4, 5} : Finset ℝ) = 1 := by
      apply le_antisymm
      · have h := diversity_le_dist (V := V) (S := ({0, 4, 5} : Finset ℝ))
          (u := 4) (v := 5) (by simp) (by simp) (by norm_num)
        rw [Real.dist_eq] at h; norm_num at h; exact h
      · refine le_diversity_of_card_ge_two ?_ fun u hu v hv huv ↦ ?_
        · have hcard : ({0, 4, 5} : Finset ℝ).card = 3 := by
            rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_pair (by norm_num)]
          omega
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rw [Real.dist_eq]
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
            first | exact absurd rfl huv | norm_num
    have hdiv_0245 : diversity V (insert (2 : ℝ) ({0, 4, 5} : Finset ℝ)) = 1 := by
      apply le_antisymm
      · have h := diversity_le_dist (V := V) (S := insert (2 : ℝ) ({0, 4, 5} : Finset ℝ))
          (u := 4) (v := 5) (by simp) (by simp) (by norm_num)
        rw [Real.dist_eq] at h; norm_num at h; exact h
      · refine le_diversity_of_card_ge_two ?_ fun u hu v hv huv ↦ ?_
        · have hcard : (insert (2 : ℝ) ({0, 4, 5} : Finset ℝ)).card = 4 := by
            rw [Finset.card_insert_of_notMem (by norm_num),
              Finset.card_insert_of_notMem (by norm_num), Finset.card_pair (by norm_num)]
          omega
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rw [Real.dist_eq]
          rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl huv | norm_num
    simp only [marginalGain, mdmsObj, g, hdiv_04, hdiv_024, hdiv_045, hdiv_0245,
      Finset.sum_const, nsmul_eq_mul, one_mul] at hmg
    rw [Finset.card_insert_of_notMem (by norm_num : (2 : ℝ) ∉ ({0, 4} : Finset ℝ)),
      Finset.card_insert_of_notMem (by norm_num : (2 : ℝ) ∉ ({0, 4, 5} : Finset ℝ))] at hmg
    push_cast at hmg
    linarith

end NotSubmodular

/-! ### Appendix B (`sec:greedy-no-approx`): Standard greedy has no constant-factor guarantee -/

section GreedyNoApprox

/-- One round of the standard greedy algorithm on `f`: adds the element `x ∈ u \ S` maximizing
`f (insert x S)` provided `f (insert x S) ≥ f S` (rejecting negative marginal gain). -/
noncomputable def standardGreedyStep {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (u : List α) (S : Finset α) : Finset α :=
  match u.filter (· ∉ S) with
  | [] => S
  | c₀ :: cs =>
    let best := scanCandidates f S c₀ (f (insert c₀ S)) cs
    if f S ≤ best.2 then insert best.1 S else S

/-- Standard greedy loop running for at most `k` rounds, halting when no remaining element has
nonnegative marginal gain. -/
noncomputable def standardGreedyLoop {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (u : List α) : ℕ → Finset α → Finset α
  | 0, S => S
  | k + 1, S => standardGreedyLoop f u k (standardGreedyStep f u S)

/-- Standard greedy algorithm on `f` over ground list `xs` with budget `k` (Appendix B). -/
noncomputable def standardGreedy {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (xs : List α) (k : ℕ) : Finset α :=
  standardGreedyLoop f xs.eraseDups k ∅

/-- Modified greedy algorithm that accepts elements even with negative marginal gain (taking `k`
greedy steps without prefix maximization, Appendix B). -/
noncomputable def unrestrictedGreedy {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (xs : List α) (k : ℕ) : Finset α :=
  submodularGreedy f xs k

/-- The hard metric space of Appendix B on `Fin n` (`n ≥ 2`): `dist 0 1 = 2 + 2ε`, while all
other distinct pairs are at distance `1 + ε`. -/
@[instance_reducible]
def appendixBMetric (n : ℕ) (ε : ℝ) (hε : 0 < ε) : MetricSpace (Fin n) where
  dist x y :=
    if x = y then 0
    else if (x.1 = 0 ∧ y.1 = 1) ∨ (x.1 = 1 ∧ y.1 = 0) then 2 + 2 * ε
    else 1 + ε
  dist_self x := by simp
  dist_comm x y := by
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, Ne.symm hxy, ↓reduceIte]
      by_cases h : (x.1 = 0 ∧ y.1 = 1) ∨ (x.1 = 1 ∧ y.1 = 0)
      · have h' : (y.1 = 0 ∧ x.1 = 1) ∨ (y.1 = 1 ∧ x.1 = 0) := by tauto
        simp [h, h']
      · have h' : ¬ ((y.1 = 0 ∧ x.1 = 1) ∨ (y.1 = 1 ∧ x.1 = 0)) := by tauto
        simp [h, h']
  dist_triangle x y z := by
    by_cases hxy : x = y
    · subst hxy; simp
    · by_cases hyz : y = z
      · subst hyz; simp
      · by_cases hxz : x = z
        · subst hxz
          simp only [↓reduceIte, hxy, Ne.symm hxy]
          split_ifs <;> linarith
        · simp only [hxy, hyz, hxz, ↓reduceIte]
          split_ifs <;> linarith
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    simp only [hne, ↓reduceIte] at h
    split_ifs at h <;> linarith

private theorem standardGreedyStep_fixed {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {u : List α} {S : Finset α}
    (hneg : ∀ x ∈ u, x ∉ S → f (insert x S) < f S) :
    standardGreedyStep f u S = S := by
  unfold standardGreedyStep
  cases hfl : u.filter (· ∉ S) with
  | nil => rfl
  | cons c₀ cs =>
    have hmem_c₀ : c₀ ∈ u ∧ c₀ ∉ S := by
      have := List.mem_filter.1 (hfl ▸ List.mem_cons_self)
      exact ⟨this.1, by simpa using this.2⟩
    have hfst := scanCandidates_fst_mem f S c₀ (f (insert c₀ S)) cs
    have hsnd := scanCandidates_snd_eq f S (best := c₀) rfl cs
    have hbest_mem : (scanCandidates f S c₀ (f (insert c₀ S)) cs).1 ∈ u ∧
        (scanCandidates f S c₀ (f (insert c₀ S)) cs).1 ∉ S := by
      rcases List.mem_cons.1 hfst with heq | hmem
      · rw [heq]; exact hmem_c₀
      · have := List.mem_filter.1 (hfl ▸ List.mem_cons_of_mem c₀ hmem)
        exact ⟨this.1, by simpa using this.2⟩
    have hlt : (scanCandidates f S c₀ (f (insert c₀ S)) cs).2 < f S := by
      rw [hsnd]
      exact hneg _ hbest_mem.1 hbest_mem.2
    simp [not_le.2 hlt]

private theorem standardGreedyLoop_fixed {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {u : List α} {S : Finset α}
    (hneg : ∀ x ∈ u, x ∉ S → f (insert x S) < f S) (m : ℕ) :
    standardGreedyLoop f u m S = S := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [standardGreedyLoop, standardGreedyStep_fixed hneg, ih]

/-- **Appendix B (`sec:greedy-no-approx`) hard-instance bound**: On `appendixBMetric k ε` (`k ≥ 2`)
with `g(S) = |S|` and `λ = 1`, `standardGreedy` achieves at most `4 + 2ε` regardless of the
ground-list ordering, whereas `OPT ≥ k + 1 + ε ≥ k`. -/
theorem standardGreedy_appendixB_bound {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (xs : List (Fin k)) (hxs : ∀ v : Fin k, v ∈ xs) :
    let _ : MetricSpace (Fin k) := appendixBMetric k ε hε
    let g : Finset (Fin k) → ℝ := fun S ↦ (S.card : ℝ)
    mdmsObj Finset.univ g 1 (standardGreedy (mdmsObj Finset.univ g 1) xs k) ≤ 4 + 2 * ε ∧
      (k : ℝ) ≤ mdmsOpt Finset.univ g 1 k := by
  let : MetricSpace (Fin k) := appendixBMetric k ε hε
  let g : Finset (Fin k) → ℝ := fun S ↦ (S.card : ℝ)
  let f : Finset (Fin k) → ℝ := mdmsObj Finset.univ g 1
  have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp
  have hdiam : diameter (Finset.univ : Finset (Fin k)) = 2 + 2 * ε := by
    apply le_antisymm
    · refine (diameter_le_iff ⟨⟨0, by omega⟩, Finset.mem_univ _⟩).2 fun x _ y _ ↦ ?_
      change (if x = y then 0 else
        if (x.1 = 0 ∧ y.1 = 1) ∨ (x.1 = 1 ∧ y.1 = 0) then 2 + 2 * ε else 1 + ε) ≤ 2 + 2 * ε
      split_ifs <;> linarith
    · have h : dist (⟨0, by omega⟩ : Fin k) ⟨1, by omega⟩ = 2 + 2 * ε := by
        change (if (⟨0, by omega⟩ : Fin k) = ⟨1, by omega⟩ then 0 else
          if (0 = 0 ∧ 1 = 1) ∨ (0 = 1 ∧ 1 = 0) then 2 + 2 * ε else 1 + ε) = 2 + 2 * ε
        simp [h01]
      rw [← h]
      exact dist_le_diameter (Finset.mem_univ _) (Finset.mem_univ _)
  have hopt : (k : ℝ) ≤ mdmsOpt Finset.univ g 1 k := by
    have hle := mdmsObj_le_mdmsOpt (V := Finset.univ) (S := Finset.univ) (g := g) (lam := 1)
      (k := k) (Finset.Subset.refl _) (by simp)
    have hdiv := diversity_nonneg (Finset.univ : Finset (Fin k)) Finset.univ
    have hcard : (Finset.univ : Finset (Fin k)).card = k := Fintype.card_fin k
    simp only [mdmsObj, g, hcard, one_mul] at hle
    linarith
  refine ⟨?_, hopt⟩
  -- Trace standardGreedy for at most 2 steps; after step 2 every remaining item has negative gain.
  have hpair_f (x y : Fin k) (hxy : x ≠ y) :
      f {x, y} = if (x.1 = 0 ∧ y.1 = 1) ∨ (x.1 = 1 ∧ y.1 = 0) then 4 + 2 * ε else 3 + ε := by
    simp only [f, mdmsObj, g, one_mul, Finset.card_pair hxy, diversity_pair hxy]
    change (2 : ℝ) + (if x = y then 0 else
      if (x.1 = 0 ∧ y.1 = 1) ∨ (x.1 = 1 ∧ y.1 = 0) then 2 + 2 * ε else 1 + ε) = _
    simp only [hxy, ↓reduceIte]
    split_ifs <;> ring
  have hsingle_f (x : Fin k) : f {x} = 3 + 2 * ε := by
    simp only [f, mdmsObj, g, one_mul, Finset.card_singleton, diversity_singleton, hdiam]
    norm_num; ring
  have htri_f (S : Finset (Fin k)) (x : Fin k) (hx : x ∉ S) (hS2 : 2 ≤ S.card)
      (hdivS : diversity Finset.univ S = 2 + 2 * ε) :
      f (insert x S) < f S := by
    have hS_eq : S = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      have hsub : ∀ z ∈ S, z.1 = 0 ∨ z.1 = 1 := by
        intro z hz
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
        by_contra hnot
        push Not at hnot
        have hpick : ∃ w ∈ S, w ≠ z := by
          by_cases hza : z = a
          · exact ⟨b, hb, fun h ↦ hab (hza.symm.trans h.symm)⟩
          · exact ⟨a, ha, Ne.symm hza⟩
        obtain ⟨w, hw, hwz⟩ := hpick
        have hd := diversity_le_dist (V := Finset.univ) hw hz hwz
        rw [hdivS] at hd
        change 2 + 2 * ε ≤ (if w = z then 0 else
          if (w.1 = 0 ∧ z.1 = 1) ∨ (w.1 = 1 ∧ z.1 = 0) then 2 + 2 * ε else 1 + ε) at hd
        simp only [hwz, ↓reduceIte, hnot.1, hnot.2, and_false, or_self] at hd
        linarith
      have hsub' : S ⊆ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin k)) := by
        intro z hz
        rcases hsub z hz with h0 | h1
        · exact Finset.mem_insert.2 (Or.inl (Fin.ext h0))
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 (Fin.ext h1))
      exact Finset.eq_of_subset_of_card_le hsub'
        ((Finset.card_pair h01).le.trans hS2)
    have hdiv_ins : diversity Finset.univ (insert x S) ≤ 1 + ε := by
      have h0mem : (⟨0, by omega⟩ : Fin k) ∈ insert x S := by
        rw [hS_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
      have hxne0 : x ≠ ⟨0, by omega⟩ := by
        intro heq; apply hx; rw [hS_eq, heq]; exact Finset.mem_insert_self ..
      have hxne1 : x ≠ ⟨1, by omega⟩ := by
        intro heq; apply hx; rw [hS_eq, heq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hd := diversity_le_dist (V := Finset.univ) (Finset.mem_insert_self x S) h0mem hxne0
      have hx0 : x.1 ≠ 0 := fun h ↦ hxne0 (Fin.ext h)
      have hx1 : x.1 ≠ 1 := fun h ↦ hxne1 (Fin.ext h)
      refine hd.trans ?_
      change (if x = ⟨0, by omega⟩ then 0 else
        if (x.1 = 0 ∧ 0 = 1) ∨ (x.1 = 1 ∧ 0 = 0) then 2 + 2 * ε else 1 + ε) ≤ 1 + ε
      simp [hxne0, hx0, hx1]
    simp only [f, mdmsObj, g, one_mul, Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one,
      hdivS]
    linarith
  -- Run step 1 on ∅
  set u := xs.eraseDups
  have hu_all : ∀ v : Fin k, v ∈ u := fun v ↦ List.mem_eraseDups.2 (hxs v)
  have hstep1 : ∃ x₁ : Fin k, standardGreedyStep f u ∅ = {x₁} := by
    unfold standardGreedyStep
    cases hfl : u.filter (· ∉ (∅ : Finset (Fin k))) with
    | nil =>
      have h0 := hu_all ⟨0, by omega⟩
      have : (⟨0, by omega⟩ : Fin k) ∈ u.filter (· ∉ (∅ : Finset (Fin k))) := by simp [h0]
      rw [hfl] at this
      exact absurd this List.not_mem_nil
    | cons c₀ cs =>
      set best := scanCandidates f ∅ c₀ (f (insert c₀ ∅)) cs
      have hsnd := scanCandidates_snd_eq f ∅ (best := c₀) rfl cs
      have hf0 : f ∅ = 2 + 2 * ε := by
        simp [f, mdmsObj, g, hdiam]
      have hbest_eq : best.2 = 3 + 2 * ε := by
        rw [hsnd]
        exact hsingle_f _
      have hle : f ∅ ≤ best.2 := by rw [hf0, hbest_eq]; linarith
      refine ⟨best.1, ?_⟩
      dsimp only
      rw [ite_eq_left hle]
      rfl
  obtain ⟨x₁, hx₁⟩ := hstep1
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  change f (standardGreedyLoop f u (k' + 2) ∅) ≤ 4 + 2 * ε
  rw [standardGreedyLoop, hx₁, standardGreedyLoop]
  -- Now consider step 2 from {x₁}
  by_cases hx₁_special : x₁.1 = 0 ∨ x₁.1 = 1
  · -- Step 2 picks the partner in {0, 1}, reaching {0, 1}, and then stops forever.
    have hstep2 : standardGreedyStep f u {x₁} = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      let y₁ : Fin (k' + 2) := if x₁.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hy₁_ne : y₁ ≠ x₁ := by
        rcases hx₁_special with h0 | h1
        · intro h
          have hv := congrArg Fin.val h
          simp [y₁, h0] at hv
        · intro h
          have hv := congrArg Fin.val h
          simp [y₁, h1] at hv
      have hpair_x₁y₁ : ({y₁, x₁} : Finset (Fin (k' + 2))) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        rcases hx₁_special with h0 | h1
        · have hx1_eq : x₁ = ⟨0, by omega⟩ := Fin.ext h0
          simp [y₁, hx1_eq, Finset.pair_comm]
        · have hx1_eq : x₁ = ⟨1, by omega⟩ := Fin.ext h1
          simp [y₁, hx1_eq]
      have hfy₁ : f (insert y₁ {x₁}) = 4 + 2 * ε := by
        rw [hpair_x₁y₁, hpair_f _ _ h01]
        simp
      unfold standardGreedyStep
      cases hfl : u.filter (· ∉ ({x₁} : Finset (Fin (k' + 2)))) with
      | nil =>
        have : y₁ ∈ u.filter (· ∉ ({x₁} : Finset (Fin (k' + 2)))) := by
          simp [hu_all y₁, hy₁_ne]
        rw [hfl] at this
        exact absurd this List.not_mem_nil
      | cons c₀ cs =>
        set best := scanCandidates f {x₁} c₀ (f (insert c₀ {x₁})) cs
        have hfst := scanCandidates_fst_mem f {x₁} c₀ (f (insert c₀ {x₁})) cs
        have hsnd := scanCandidates_snd_eq f {x₁} (best := c₀) rfl cs
        have hle0 := le_scanCandidates_snd f {x₁} c₀ (f (insert c₀ {x₁})) cs
        have hle := forall_le_scanCandidates_snd f {x₁} c₀ (f (insert c₀ {x₁})) cs
        have hy₁_in : y₁ ∈ c₀ :: cs := by
          rw [← hfl]; simp [hu_all y₁, hy₁_ne]
        have hge : 4 + 2 * ε ≤ best.2 := by
          rw [← hfy₁]
          rcases List.mem_cons.1 hy₁_in with rfl | hy₁_cs
          · exact hle0
          · exact hle y₁ hy₁_cs
        have hbest_ne : best.1 ≠ x₁ := by
          have hmem' : best.1 ∈ c₀ :: cs := hfst
          rw [← hfl, List.mem_filter] at hmem'
          simpa using hmem'.2
        have hbest_eq_y₁ : best.1 = y₁ := by
          by_contra hne
          have hval : best.2 = 3 + ε := by
            rw [hsnd, hpair_f _ _ hbest_ne]
            have hnot : ¬ ((best.1.1 = 0 ∧ x₁.1 = 1) ∨ (best.1.1 = 1 ∧ x₁.1 = 0)) := by
              rcases hx₁_special with h0 | h1
              · simp only [h0, zero_ne_one, and_false, false_or, and_true]
                intro hb1; exact hne (Fin.ext (by simp [y₁, h0, hb1]))
              · simp only [h1, one_ne_zero, and_false, or_false, and_true]
                intro hb0; exact hne (Fin.ext (by simp [y₁, h1, hb0]))
            exact ite_eq_right hnot
          linarith
        have hle_step : f {x₁} ≤ best.2 := by rw [hsingle_f]; linarith
        simp only [best, hle_step, ↓reduceIte, hbest_eq_y₁]
        exact hpair_x₁y₁
    rw [hstep2]
    have hdiv01 : diversity (Finset.univ : Finset (Fin (k' + 2)))
        ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (k' + 2))) = 2 + 2 * ε := by
      rw [diversity_pair h01]
      change (if (⟨0, by omega⟩ : Fin (k' + 2)) = ⟨1, by omega⟩ then 0 else
        if (0 = 0 ∧ 1 = 1) ∨ (0 = 1 ∧ 1 = 0) then 2 + 2 * ε else 1 + ε) = 2 + 2 * ε
      simp
    rw [standardGreedyLoop_fixed (fun x _ hx ↦
      htri_f _ x hx (by rw [Finset.card_pair h01]) hdiv01)]
    rw [hpair_f _ _ h01]
    simp
  · -- x₁ ∉ {0, 1}: every 2nd element causes negative marginal gain, so greedy stops at {x₁}!
    push Not at hx₁_special
    have hneg : ∀ x ∈ u, x ∉ ({x₁} : Finset (Fin (k' + 2))) → f (insert x {x₁}) < f {x₁} := by
      intro x _ hx
      have hne : x ≠ x₁ := by simpa using hx
      change f ({x, x₁} : Finset (Fin (k' + 2))) < f {x₁}
      rw [hpair_f _ _ hne, hsingle_f]
      simp [hx₁_special.1, hx₁_special.2]
      linarith
    rw [standardGreedyStep_fixed hneg, standardGreedyLoop_fixed hneg, hsingle_f]
    linarith

/-- **Appendix B (`sec:greedy-no-approx`)**: Standard greedy provides no constant-factor
approximation guarantee for MDMS (even with unit-weight linear utility and `λ = 1`). -/
theorem standardGreedy_no_const_approx {c : ℝ} (hc : 0 < c) :
    ∃ (k : ℕ) (_ : MetricSpace (Fin k)) (g : Finset (Fin k) → ℝ),
      IsSubmodular g ∧ Monotone g ∧ 0 ≤ g ∅ ∧
      mdmsObj Finset.univ g 1
        (standardGreedy (mdmsObj Finset.univ g 1) (List.finRange k) k) <
      c * mdmsOpt Finset.univ g 1 k := by
  let k : ℕ := max 2 (Nat.ceil (6 / c) + 1)
  have hk2 : 2 ≤ k := le_max_left _ _
  have hk_gt : 6 / c < (k : ℝ) := by
    have h1 : Nat.ceil (6 / c) + 1 ≤ k := le_max_right _ _
    have h2 : 6 / c ≤ (Nat.ceil (6 / c) : ℝ) := Nat.le_ceil _
    have h3 : ((Nat.ceil (6 / c) : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast h1
    linarith
  let instM : MetricSpace (Fin k) := appendixBMetric k 1 zero_lt_one
  let g : Finset (Fin k) → ℝ := fun S ↦ (S.card : ℝ)
  refine ⟨k, instM, g, ?_, ?_, by simp [g], ?_⟩
  · -- Linear cardinality is submodular
    intro A B
    have h := Finset.card_union_add_card_inter A B
    have h' : ((A ∪ B).card : ℝ) + ((A ∩ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
      exact_mod_cast h
    simp only [g]; linarith
  · intro A B hAB
    dsimp only [g]
    exact_mod_cast Finset.card_le_card hAB
  · have hbound := standardGreedy_appendixB_bound (k := k) hk2 (ε := 1) zero_lt_one
      (List.finRange k) (fun v ↦ List.mem_finRange v)
    have hck : 6 < c * (k : ℝ) := (div_lt_iff₀ hc).1 hk_gt |> fun h ↦ by linarith
    have h1 : mdmsObj Finset.univ g 1
        (standardGreedy (mdmsObj Finset.univ g 1) (List.finRange k) k) ≤ 6 := by
      have := hbound.1; linarith
    have h2 : c * (k : ℝ) ≤ c * mdmsOpt Finset.univ g 1 k :=
      mul_le_mul_of_nonneg_left hbound.2 hc.le
    linarith

/-- Metric on `Fin n` (`n ≥ 3`) where `dist 0 1 = D` and all vertices `i ≥ 2` sit at distance
`δ` from `0` (and pairwise `δ` apart, `D - δ` from `1`), used for the second claim of Appendix B. -/
@[instance_reducible]
def appendixBClusterMetric (n : ℕ) (D δ : ℝ) (hδ : 0 < δ) (hD : 2 * δ < D) :
    MetricSpace (Fin n) where
  dist x y :=
    if x = y then 0
    else if x.1 = 1 ∨ y.1 = 1 then
      if x.1 = 0 ∨ y.1 = 0 then D else D - δ
    else δ
  dist_self x := by simp
  dist_comm x y := by
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, Ne.symm hxy, ↓reduceIte]
      by_cases h1 : x.1 = 1 ∨ y.1 = 1
      · have h1' : y.1 = 1 ∨ x.1 = 1 := h1.symm
        by_cases h0 : x.1 = 0 ∨ y.1 = 0
        · have h0' : y.1 = 0 ∨ x.1 = 0 := h0.symm
          simp [h1, h1', h0, h0']
        · have h0' : ¬ (y.1 = 0 ∨ x.1 = 0) := fun h ↦ h0 h.symm
          simp [h1, h1', h0, h0']
      · have h1' : ¬ (y.1 = 1 ∨ x.1 = 1) := fun h ↦ h1 h.symm
        simp [h1, h1']
  dist_triangle x y z := by
    by_cases hxy : x = y
    · subst hxy; simp
    · by_cases hyz : y = z
      · subst hyz; simp
      · by_cases hxz : x = z
        · subst hxz
          simp only [↓reduceIte, hxy, Ne.symm hxy]
          split_ifs <;> linarith
        · simp only [hxy, hyz, hxz, ↓reduceIte]
          split_ifs <;> first | linarith | tauto
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    simp only [hne, ↓reduceIte] at h
    split_ifs at h <;> linarith

/-- **Appendix B (`sec:greedy-no-approx`, second claim)**: Modifying greedy to accept negative
marginal gains (returning a full size-`k` set) also fails to achieve any constant-factor
approximation when `OPT` is dominated by diversity. -/
theorem unrestrictedGreedy_no_const_approx {c : ℝ} (hc : 0 < c) :
    ∃ (k : ℕ) (_ : MetricSpace (Fin k)) (g : Finset (Fin k) → ℝ),
      IsSubmodular g ∧ Monotone g ∧ 0 ≤ g ∅ ∧
      mdmsObj Finset.univ g 1
        (unrestrictedGreedy (mdmsObj Finset.univ g 1) (List.finRange k) k) <
      c * mdmsOpt Finset.univ g 1 k := by
  let D : ℝ := max 3 (2 / c)
  have hD2 : 2 * (1 : ℝ) < D := by
    have : (3 : ℝ) ≤ D := le_max_left _ _
    linarith
  let instM : MetricSpace (Fin 3) := appendixBClusterMetric 3 D 1 zero_lt_one hD2
  let g : Finset (Fin 3) → ℝ := fun _ ↦ 0
  refine ⟨3, instM, g, isSubmodular_const 0, monotone_const, le_rfl, ?_⟩
  have hcard : (unrestrictedGreedy (mdmsObj Finset.univ g 1) (List.finRange 3) 3).card = 3 := by
    unfold unrestrictedGreedy
    rw [card_submodularGreedy_eq_min]
    simp
  have huniv : unrestrictedGreedy (mdmsObj Finset.univ g 1) (List.finRange 3) 3 = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hcard)
  rw [huniv]
  have hdiv_univ : diversity (Finset.univ : Finset (Fin 3)) Finset.univ ≤ 1 := by
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have hd := diversity_le_dist (V := (Finset.univ : Finset (Fin 3)))
      (Finset.mem_univ (0 : Fin 3)) (Finset.mem_univ (2 : Fin 3)) h02
    refine hd.trans ?_
    change (if (0 : Fin 3) = 2 then 0 else
      if (0 : Fin 3).1 = 1 ∨ (2 : Fin 3).1 = 1 then
        if (0 : Fin 3).1 = 0 ∨ (2 : Fin 3).1 = 0 then D else D - 1
      else 1) ≤ 1
    simp
  have hopt_ge : D ≤ mdmsOpt (Finset.univ : Finset (Fin 3)) g 1 3 := by
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have hle := mdmsObj_le_mdmsOpt (V := (Finset.univ : Finset (Fin 3)))
      (S := ({0, 1} : Finset (Fin 3))) (g := g) (lam := 1) (k := 3)
      (Finset.subset_univ _) (by rw [Finset.card_pair h01]; decide)
    rw [mdmsObj, diversity_pair h01] at hle
    have hdist01 : dist (0 : Fin 3) 1 = D := by
      change (if (0 : Fin 3) = 1 then 0 else
        if (0 : Fin 3).1 = 1 ∨ (1 : Fin 3).1 = 1 then
          if (0 : Fin 3).1 = 0 ∨ (1 : Fin 3).1 = 0 then D else D - 1
        else 1) = D
      simp
    simp only [g, zero_add, one_mul, hdist01] at hle
    exact hle
  have hD_gt : 1 < c * D := by
    have h2c : 2 / c ≤ D := le_max_right _ _
    have h2 : 2 ≤ c * D := (div_le_iff₀ hc).1 h2c |> fun h ↦ by linarith
    linarith
  have hobj_le : mdmsObj (Finset.univ : Finset (Fin 3)) g 1 Finset.univ ≤ 1 := by
    simp only [mdmsObj, g, zero_add, one_mul]
    exact hdiv_univ
  have hopt_mul : c * D ≤ c * mdmsOpt (Finset.univ : Finset (Fin 3)) g 1 3 :=
    mul_le_mul_of_nonneg_left hopt_ge hc.le
  linarith

end GreedyNoApprox

end Papers.arxiv_2405_18754
