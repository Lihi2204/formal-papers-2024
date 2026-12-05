module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Arnau, J. M. Calabuig, L. M. García
   Raffi, E. A. Sánchez Pérez, S. Sanjuan, "A Bellman-Ford algorithm for the
   path-length-weighted distance in graphs", arXiv:2411.00819, https://arxiv.org/abs/2411.00819,
   DOI: https://doi.org/10.3390/math12162590. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2411_00819.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Path Concatenation, Pareto Dominance, and Tuple Filtering

Formalizes Section 3 and the tuple-filtering operator of Section 4 of R. Arnau, J. M. Calabuig,
L. M. García Raffi, E. A. Sánchez Pérez, and S. Sanjuan, *"A Bellman-Ford algorithm for the
path-length-weighted distance in graphs"* (`arXiv:2411.00819`,
`main.tex`).

## Main definitions

* `Papers.arxiv_2411_00819.boxplus` and `Papers.arxiv_2411_00819.boxplusPaper`: the exact
  concatenation operation `(d(R), l(R)) ⊞ (d(P), l(P))` and the paper's Eq. (3.1) formula
  (`eq:sum_dist`, `main.tex:231`).
* `Papers.arxiv_2411_00819.pathLe`, `Papers.arxiv_2411_00819.pathLt`,
  `Papers.arxiv_2411_00819.pathPareto`, and `Papers.arxiv_2411_00819.pathParetoLiteral`:
  the Pareto preorder `P ≼ Q` (`eq:orden_relation`, `main.tex:272-274`) and Pareto front
  `𝒫*(a, b)` (`set:filter_path`, `main.tex:279`).
* `Papers.arxiv_2411_00819.tupleLe` and `Papers.arxiv_2411_00819.paretoFilter`: the partial
  order and Pareto filter `𝒫*(D_j)` on weight-sum/length tuples (`eq:path_filtering`,
  `main.tex:373`).

## Main results

* `Papers.arxiv_2411_00819.boxplus_totalDist` and
  `Papers.arxiv_2411_00819.boxplusPaper_ne_totalDist_counterexample`: exact concatenation law for
  `boxplus`, agreement with `boxplusPaper` when `W_{l(R)} = 1`, and a counterexample when
  `W_{l(R)} ≠ 1`.
* `Papers.arxiv_2411_00819.proposition_filter_path` and
  `Papers.arxiv_2411_00819.proposition_filter_path_left`: Proposition 3.2 (`prop:filter_path`,
  `main.tex:290-312`) and its left-concatenation Remark (`main.tex:314-315`).
* `Papers.arxiv_2411_00819.plwDist_eq_iInf_pathPareto` and
  `Papers.arxiv_2411_00819.pathParetoLiteral_empty_on_diamond`: sufficiency of `pathPareto` and
  the tie-breaking discrepancy of literal `P' ≠ P` on equal-`(s, l)` paths.
* `Papers.arxiv_2411_00819.exists_mem_paretoFilter_le` and
  `Papers.arxiv_2411_00819.top_zero_not_mem_paretoFilter`: soundness, dominance preservation, and
  `(∞, 0)`-elimination (`main.tex:376`) for `paretoFilter`.
-/

public section

namespace Papers.arxiv_2411_00819

open scoped NNReal ENNReal

section Boxplus

/-- Exact path-distance concatenation operation `⊞` computing `(d(R ⊔ P), l(R ⊔ P))` from
`(d(R), l(R))` and `(d(P), l(P))`. -/
noncomputable def boxplus (W : ℕ → ℝ≥0) (x y : ℝ≥0 × ℕ) : ℝ≥0 × ℕ :=
  ((W (y.2 + x.2) / W x.2) * x.1 + (W (y.2 + x.2) / W y.2) * y.1, y.2 + x.2)

/-- Literal formula of Equation (3.1) (`eq:sum_dist`, `main.tex:231`), omitting the factor
`1 / W_{l(R)}` on the first summand. -/
noncomputable def boxplusPaper (W : ℕ → ℝ≥0) (x y : ℝ≥0 × ℕ) : ℝ≥0 × ℕ :=
  (W (y.2 + x.2) * x.1 + (W (y.2 + x.2) / W y.2) * y.1, y.2 + x.2)

/-- Formula for `boxplus`. -/
theorem boxplus_eq (W : ℕ → ℝ≥0) (x y : ℝ≥0 × ℕ) :
    boxplus W x y =
      ((W (y.2 + x.2) / W x.2) * x.1 + (W (y.2 + x.2) / W y.2) * y.1, y.2 + x.2) := by
  rfl

/-- Formula for `boxplusPaper`. -/
theorem boxplusPaper_eq (W : ℕ → ℝ≥0) (x y : ℝ≥0 × ℕ) :
    boxplusPaper W x y =
      (W (y.2 + x.2) * x.1 + (W (y.2 + x.2) / W y.2) * y.1, y.2 + x.2) := by
  rfl

/-- `boxplus` computes `(d(R ⊔ P), l(R ⊔ P))` whenever `W_{l(R)} ≠ 0` and `W_{l(P)} ≠ 0`. -/
theorem boxplus_totalDist {V : Type*} {G : Digraph V} {W : ℕ → ℝ≥0} {φ : V → V → ℝ≥0}
    {a b c : V} (r : Walk G a b) (p : Walk G b c)
    (hr : W r.length ≠ 0) (hp : W p.length ≠ 0) :
    boxplus W (r.totalDist W φ, r.length) (p.totalDist W φ, p.length) =
      ((r.append p).totalDist W φ, (r.append p).length) := by
  rw [boxplus_eq]
  ext
  · simp only [Walk.totalDist_eq, Walk.length_append, Walk.weightSum_append, mul_add]
    have hcomm : p.length + r.length = r.length + p.length := Nat.add_comm _ _
    rw [hcomm]
    have h1 : W (r.length + p.length) / W r.length * (W r.length * r.weightSum φ) =
        W (r.length + p.length) * r.weightSum φ := by
      rw [← mul_assoc, div_mul_cancel₀ _ hr]
    have h2 : W (r.length + p.length) / W p.length * (W p.length * p.weightSum φ) =
        W (r.length + p.length) * p.weightSum φ := by
      rw [← mul_assoc, div_mul_cancel₀ _ hp]
    rw [h1, h2]
  · simp [Nat.add_comm]

/-- `boxplusPaper` agrees with `boxplus` whenever `W x.2 = 1` (e.g., single-edge `R` with
`W 1 = 1`, as in Example 3.1). -/
theorem boxplusPaper_eq_boxplus_of_weight_eq_one {W : ℕ → ℝ≥0} {x y : ℝ≥0 × ℕ}
    (hx : W x.2 = 1) : boxplusPaper W x y = boxplus W x y := by
  rw [boxplusPaper_eq, boxplus_eq, hx, div_one]

/-- Single-edge specialization of Eq. (3.1): when `W 1 = 1` and `W_{l(P)} ≠ 0`, `boxplusPaper`
matches prepending edge `(u, v)` to `p`. -/
theorem boxplusPaper_totalDist_single {V : Type*} {G : Digraph V} {W : ℕ → ℝ≥0} {φ : V → V → ℝ≥0}
    (hW1 : W 1 = 1) {u v w : V} (h : G.Adj u v) (p : Walk G v w) (hp : W p.length ≠ 0) :
    boxplusPaper W (φ u v, 1) (p.totalDist W φ, p.length) =
      ((Walk.cons h p).totalDist W φ, (Walk.cons h p).length) := by
  have hsingle : (Walk.single h).totalDist W φ = φ u v := by simp [hW1]
  have hW1ne : W (Walk.single h).length ≠ 0 := by simp [hW1]
  rw [← hsingle, ← Walk.length_single h,
    boxplusPaper_eq_boxplus_of_weight_eq_one (by simp [hW1]),
    boxplus_totalDist (Walk.single h) p hW1ne hp, Walk.single_append]

/-- **Discrepancy witness for Eq. (3.1) (`eq:sum_dist`, `main.tex:231`)**: on the 4-vertex acyclic
chain `0 → 1 → 2 → 3` with unit edge weights and `W_t = 1 / t`, `boxplusPaper` yields distance
`2 / 3` instead of `d(R ⊔ P) = 1` when `l(R) = 2` (`W_2 = 1 / 2 ≠ 1`). -/
theorem boxplusPaper_ne_totalDist_counterexample :
    ∃ (G : Digraph (Fin 4)) (φ : Fin 4 → Fin 4 → ℝ≥0)
      (r : Walk G 0 2) (p : Walk G 2 3),
      Relation.Acyclic G.Adj ∧ (∀ u v, G.Adj u v → 0 < φ u v) ∧
      (boxplusPaper invLengthWeight (r.totalDist invLengthWeight φ, r.length)
        (p.totalDist invLengthWeight φ, p.length)).1 ≠
        (r.append p).totalDist invLengthWeight φ := by
  let G : Digraph (Fin 4) := ⟨fun u v ↦ u.val + 1 = v.val⟩
  let φ : Fin 4 → Fin 4 → ℝ≥0 := fun _ _ ↦ 1
  have h01 : G.Adj 0 1 := rfl
  have h12 : G.Adj 1 2 := rfl
  have h23 : G.Adj 2 3 := rfl
  let r : Walk G 0 2 := .cons h01 (.single h12)
  let p : Walk G 2 3 := .single h23
  refine ⟨G, φ, r, p, ⟨fun x hx ↦ ?_⟩, fun _ _ _ ↦ zero_lt_one, ?_⟩
  · have hlt : ∀ a b : Fin 4, Relation.TransGen G.Adj a b → a.val < b.val := by
      intro a b hab
      induction hab with
      | single h => omega
      | tail _ h ih => omega
    exact (Nat.lt_irrefl x.val) (hlt x x hx)
  · have hr_len : r.length = 2 := by simp [r]
    have hp_len : p.length = 1 := by simp [p]
    have hr_dist : r.totalDist invLengthWeight φ = 1 := by
      rw [Walk.totalDist_eq, invLengthWeight_eq, hr_len]
      simp [r, φ]
      norm_num
    have hp_dist : p.totalDist invLengthWeight φ = 1 := by
      rw [Walk.totalDist_eq, invLengthWeight_eq, hp_len]
      simp [p, φ]
    have happ_dist : (r.append p).totalDist invLengthWeight φ = 1 := by
      rw [Walk.totalDist_eq, invLengthWeight_eq, Walk.length_append, Walk.weightSum_append,
        hr_len, hp_len]
      simp [r, p, φ]
      norm_num
    rw [boxplusPaper_eq, hr_len, hp_len, hr_dist, hp_dist, happ_dist]
    simp only [invLengthWeight_eq]
    norm_num

end Boxplus

section PathParetoOrder

variable {V : Type*} {G : Digraph V}

/-- The Pareto preorder `P ≼ Q` on `𝒫(a, b)` (`eq:orden_relation`, `main.tex:272-274`):
`l(P) ≥ l(Q)` and `s(P) ≤ s(Q)`. -/
def pathLe (φ : V → V → ℝ≥0) {a b : V} (p q : Walk G a b) : Prop :=
  q.length ≤ p.length ∧ p.weightSum φ ≤ q.weightSum φ

/-- Strict Pareto dominance on `𝒫(a, b)`: `P ≼ Q` and not `Q ≼ P`. -/
def pathLt (φ : V → V → ℝ≥0) {a b : V} (p q : Walk G a b) : Prop :=
  pathLe φ p q ∧ ¬ pathLe φ q p

/-- Characterization of `pathLe`. -/
theorem pathLe_iff {φ : V → V → ℝ≥0} {a b : V} {p q : Walk G a b} :
    pathLe φ p q ↔ q.length ≤ p.length ∧ p.weightSum φ ≤ q.weightSum φ := by
  rfl

/-- Reflexivity of `pathLe`. -/
theorem pathLe_refl (φ : V → V → ℝ≥0) {a b : V} (p : Walk G a b) : pathLe φ p p :=
  ⟨le_rfl, le_rfl⟩

/-- Transitivity of `pathLe`. -/
theorem pathLe_trans {φ : V → V → ℝ≥0} {a b : V} {p q r : Walk G a b}
    (hpq : pathLe φ p q) (hqr : pathLe φ q r) : pathLe φ p r :=
  ⟨le_trans hqr.1 hpq.1, le_trans hpq.2 hqr.2⟩

/-- Strict Pareto dominance is equivalent to `P ≼ Q` with distinct `(s, l)` signatures. -/
theorem pathLt_iff_ne_pair {φ : V → V → ℝ≥0} {a b : V} {p q : Walk G a b} :
    pathLt φ p q ↔ pathLe φ p q ∧ (p.weightSum φ, p.length) ≠ (q.weightSum φ, q.length) := by
  constructor
  · rintro ⟨hpq, hnot⟩
    refine ⟨hpq, fun heq ↦ hnot ?_⟩
    have hs : p.weightSum φ = q.weightSum φ := congrArg Prod.fst heq
    have hl : p.length = q.length := congrArg Prod.snd heq
    exact ⟨hl.le, hs.ge⟩
  · rintro ⟨hpq, hne⟩
    refine ⟨hpq, fun hqp ↦ hne ?_⟩
    exact Prod.ext (le_antisymm hpq.2 hqp.2) (le_antisymm hqp.1 hpq.1)

/-- Strict Pareto dominance is irreflexive. -/
theorem pathLt_irrefl (φ : V → V → ℝ≥0) {a b : V} (p : Walk G a b) : ¬ pathLt φ p p :=
  fun h ↦ h.2 h.1

/-- Strict Pareto dominance is transitive. -/
theorem pathLt_trans {φ : V → V → ℝ≥0} {a b : V} {p q r : Walk G a b}
    (hpq : pathLt φ p q) (hqr : pathLt φ q r) : pathLt φ p r :=
  ⟨pathLe_trans hpq.1 hqr.1, fun hrp ↦ hpq.2 (pathLe_trans hqr.1 hrp)⟩

/-- `P ≼ Q` implies `d(P) ≤ d(Q)` for any non-increasing weight sequence `W` (`main.tex:276`). -/
theorem totalDist_le_of_pathLe {W : ℕ → ℝ≥0} {φ : V → V → ℝ≥0}
    (hW : AntitoneOn W (Set.Ici 1)) {a b : V} {p q : Walk G a b} (h : pathLe φ p q) :
    p.totalDist W φ ≤ q.totalDist W φ := by
  rw [Walk.totalDist_eq, Walk.totalDist_eq]
  rcases Nat.eq_zero_or_pos q.length with hq0 | hqpos
  · obtain ⟨rfl, hqnil⟩ := Walk.eq_nil_of_length_eq_zero q hq0
    have hqsum : q.weightSum φ = 0 := by rw [hqnil]; simp
    have hpsum : p.weightSum φ = 0 := le_antisymm (hqsum ▸ h.2) zero_le
    simp [hpsum, hqsum]
  · have hppos : 1 ≤ p.length := le_trans hqpos h.1
    have hWle : W p.length ≤ W q.length := hW hqpos hppos h.1
    exact mul_le_mul' hWle h.2

/-- **Proposition 3.2 (`prop:filter_path`, `main.tex:290-312`)**: if `P ≼ P'` in `𝒫(a, b)`, then
for every `R ∈ 𝒫(b, c)`, `P ⊔ R ≼ P' ⊔ R` and `d(P ⊔ R) ≤ d(P' ⊔ R)`. -/
theorem proposition_filter_path {W : ℕ → ℝ≥0} {φ : V → V → ℝ≥0}
    (hW : AntitoneOn W (Set.Ici 1)) {a b c : V} {p p' : Walk G a b}
    (h : pathLe φ p p') (r : Walk G b c) :
    pathLe φ (p.append r) (p'.append r) ∧
      (p.append r).totalDist W φ ≤ (p'.append r).totalDist W φ := by
  have hle : pathLe φ (p.append r) (p'.append r) := by
    rw [pathLe_iff, Walk.length_append, Walk.length_append, Walk.weightSum_append,
      Walk.weightSum_append]
    exact ⟨Nat.add_le_add_right h.1 r.length, add_le_add_left h.2 (r.weightSum φ)⟩
  exact ⟨hle, totalDist_le_of_pathLe hW hle⟩

/-- **Remark following Proposition 3.2 (`main.tex:314-315`)**: left concatenation also preserves
`≼` and total distance: if `P ≼ P'` in `𝒫(b, c)`, then for every `R ∈ 𝒫(a, b)`,
`R ⊔ P ≼ R ⊔ P'` and `d(R ⊔ P) ≤ d(R ⊔ P')`. -/
theorem proposition_filter_path_left {W : ℕ → ℝ≥0} {φ : V → V → ℝ≥0}
    (hW : AntitoneOn W (Set.Ici 1)) {a b c : V} (r : Walk G a b) {p p' : Walk G b c}
    (h : pathLe φ p p') :
    pathLe φ (r.append p) (r.append p') ∧
      (r.append p).totalDist W φ ≤ (r.append p').totalDist W φ := by
  have hle : pathLe φ (r.append p) (r.append p') := by
    rw [pathLe_iff, Walk.length_append, Walk.length_append, Walk.weightSum_append,
      Walk.weightSum_append]
    exact ⟨Nat.add_le_add_left h.1 r.length, add_le_add_right h.2 (r.weightSum φ)⟩
  exact ⟨hle, totalDist_le_of_pathLe hW hle⟩

/-- The preorder-minimal Pareto front `𝒫*(a, b)` of walks from `a` to `b`: walks not strictly
dominated under `pathLt` (`set:filter_path`, `main.tex:279`). -/
def pathPareto (G : Digraph V) (φ : V → V → ℝ≥0) (a b : V) : Set (Walk G a b) :=
  { p | ∀ p' : Walk G a b, ¬ pathLt φ p' p }

/-- The literal expression of Equation (3.3) (`set:filter_path`, `main.tex:279`) using path
inequality `P' ≠ P` rather than strict dominance `pathLt`. -/
def pathParetoLiteral (G : Digraph V) (φ : V → V → ℝ≥0) (a b : V) : Set (Walk G a b) :=
  { p | ∀ p' : Walk G a b, pathLe φ p' p → p' = p }

/-- Membership characterization for `pathPareto`. -/
theorem mem_pathPareto_iff {φ : V → V → ℝ≥0} {a b : V} {p : Walk G a b} :
    p ∈ pathPareto G φ a b ↔ ∀ p' : Walk G a b, ¬ pathLt φ p' p := by
  rfl

/-- In a finite acyclic digraph, every walk `p : Walk G a b` is dominated by some walk in the
Pareto front `pathPareto G φ a b`. -/
theorem exists_mem_pathPareto_le_of_acyclic [Finite V] (hacyc : Relation.Acyclic G.Adj)
    (φ : V → V → ℝ≥0) {a b : V} (p : Walk G a b) :
    ∃ p' ∈ pathPareto G φ a b, pathLe φ p' p := by
  classical
  have : Finite (Walk G a b) := Walk.finite_of_acyclic hacyc a b
  have : Fintype (Walk G a b) := Fintype.ofFinite (Walk G a b)
  let S : Finset (Walk G a b) := Finset.univ.filter fun q ↦ pathLe φ q p
  have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ p, pathLe_refl φ p⟩
  have hS_ne : S.Nonempty := ⟨p, hpS⟩
  have haux : ∀ (n : ℕ) (T : Finset (Walk G a b)), T.card = n → T.Nonempty →
      ∃ q ∈ T, ∀ r ∈ T, ¬ pathLt φ r q := by
    intro n
    refine Nat.strong_induction_on n fun n ih T hcard hne ↦ ?_
    obtain ⟨x, hx⟩ := hne
    by_cases hmin : ∀ r ∈ T, ¬ pathLt φ r x
    · exact ⟨x, hx, hmin⟩
    · push Not at hmin
      obtain ⟨y, hyT, hyx⟩ := hmin
      let T' : Finset (Walk G a b) := T.filter fun r ↦ pathLt φ r x
      have hyT' : y ∈ T' := Finset.mem_filter.mpr ⟨hyT, hyx⟩
      have hsub : T' ⊂ T := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ T, fun heq ↦ ?_⟩
        have hx' : x ∈ T' := heq ▸ hx
        exact pathLt_irrefl φ x (Finset.mem_filter.mp hx').2
      have hlt : T'.card < n := hcard ▸ Finset.card_lt_card hsub
      obtain ⟨q, hqT', hqmin⟩ := ih T'.card hlt T' rfl ⟨y, hyT'⟩
      have hqT : q ∈ T := (Finset.mem_filter.mp hqT').1
      have hqx : pathLt φ q x := (Finset.mem_filter.mp hqT').2
      refine ⟨q, hqT, fun r hrT hrq ↦ ?_⟩
      exact hqmin r (Finset.mem_filter.mpr ⟨hrT, pathLt_trans hrq hqx⟩) hrq
  obtain ⟨q, hqS, hqmin⟩ := haux S.card S rfl hS_ne
  have hqp : pathLe φ q p := (Finset.mem_filter.mp hqS).2
  refine ⟨q, fun r hrq ↦ ?_, hqp⟩
  exact hqmin r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, pathLe_trans hrq.1 hqp⟩) hrq

/-- In a finite acyclic digraph with non-increasing weights `W`, restricting the infimum to the
Pareto front `pathPareto G φ a b` preserves `d_φ(a, b)` (`main.tex:277-280`). -/
theorem plwDist_eq_iInf_pathPareto [Finite V] (hacyc : Relation.Acyclic G.Adj)
    {W : ℕ → ℝ≥0} (hW : AntitoneOn W (Set.Ici 1)) (φ : V → V → ℝ≥0) (a b : V) :
    plwDist G W φ a b = ⨅ p ∈ pathPareto G φ a b, (p.totalDist W φ : ℝ≥0∞) := by
  apply le_antisymm
  · refine le_iInf fun p ↦ le_iInf fun _ ↦ plwDist_le_totalDist p
  · rw [le_plwDist_iff]
    intro p
    obtain ⟨q, hqmem, hqp⟩ := exists_mem_pathPareto_le_of_acyclic hacyc φ p
    calc
      (⨅ r ∈ pathPareto G φ a b, (r.totalDist W φ : ℝ≥0∞))
        ≤ (q.totalDist W φ : ℝ≥0∞) := biInf_le (fun r ↦ (r.totalDist W φ : ℝ≥0∞)) hqmem
      _ ≤ (p.totalDist W φ : ℝ≥0∞) := by
        exact_mod_cast totalDist_le_of_pathLe hW hqp

/-- **Tie-breaking discrepancy witness for Eq. (3.3) (`set:filter_path`, `main.tex:279`)**: on a
symmetric 4-vertex acyclic diamond `0 → 1 → 3`, `0 → 2 → 3` with unit weights, the two walks from
`0` to `3` mutually satisfy `P ≼ Q` with `P ≠ Q`, so `pathParetoLiteral` is empty. -/
theorem pathParetoLiteral_empty_on_diamond :
    ∃ (G : Digraph (Fin 4)) (φ : Fin 4 → Fin 4 → ℝ≥0),
      Relation.Acyclic G.Adj ∧ (∀ u v, G.Adj u v → 0 < φ u v) ∧
      Nonempty (Walk G 0 3) ∧ pathParetoLiteral G φ 0 3 = ∅ := by
  let G : Digraph (Fin 4) := ⟨fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)⟩
  let φ : Fin 4 → Fin 4 → ℝ≥0 := fun _ _ ↦ 1
  have h01 : G.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h02 : G.Adj 0 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h13 : G.Adj 1 3 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h23 : G.Adj 2 3 := Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  let p₁ : Walk G 0 3 := .cons h01 (.single h13)
  let p₂ : Walk G 0 3 := .cons h02 (.single h23)
  have hne : p₁ ≠ p₂ := by
    intro heq
    have hsup : p₁.support = p₂.support := congrArg Walk.support heq
    simp [p₁, p₂] at hsup
  have h12 : pathLe φ p₁ p₂ := by
    rw [pathLe_iff]
    simp [p₁, p₂, φ]
  have h21 : pathLe φ p₂ p₁ := by
    rw [pathLe_iff]
    simp [p₁, p₂, φ]
  refine ⟨G, φ, ⟨fun x hx ↦ ?_⟩, fun _ _ _ ↦ zero_lt_one, ⟨p₁⟩, ?_⟩
  · have hlt : ∀ a b : Fin 4, Relation.TransGen G.Adj a b → a.val < b.val := by
      intro a b hab
      induction hab with
      | single h =>
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h ih =>
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact Nat.lt_irrefl x.val (hlt x x hx)
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro q hq
    by_cases hqp1 : q = p₁
    · subst hqp1
      exact hne.symm (hq p₂ h21)
    · have hq_p2 : q = p₂ := by
        cases q with
        | cons ha q' =>
          rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
          · cases q' with
            | cons hb q'' =>
              rcases hb with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨h1, _⟩
              · cases h1
              · cases h1
              · cases q'' with
                | nil =>
                  exact absurd (by simp [p₁, Walk.single_eq_cons]) hqp1
                | cons hc _ =>
                  rcases hc with ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨h3, _⟩ <;> cases h3
              · cases h1
          · cases q' with
            | cons hb q'' =>
              rcases hb with ⟨h2, _⟩ | ⟨h2, _⟩ | ⟨h2, _⟩ | ⟨_, rfl⟩
              · cases h2
              · cases h2
              · cases h2
              · cases q'' with
                | nil => simp [p₂, Walk.single_eq_cons]
                | cons hc _ =>
                  rcases hc with ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨h3, _⟩ <;> cases h3
          · cases h0
          · cases h0
      subst hq_p2
      exact hne (hq p₁ h12)

end PathParetoOrder

section TupleParetoFilter

/-- Partial order on `(sum, length)` tuples in `ℝ≥0∞ × ℕ` (`eq:path_filtering`, `main.tex:373`):
`(s', l') ≼ (s, l)` iff `s' ≤ s` and `l' ≥ l`. -/
def tupleLe (x y : ℝ≥0∞ × ℕ) : Prop :=
  x.1 ≤ y.1 ∧ y.2 ≤ x.2

/-- Characterization of `tupleLe`. -/
theorem tupleLe_iff {x y : ℝ≥0∞ × ℕ} : tupleLe x y ↔ x.1 ≤ y.1 ∧ y.2 ≤ x.2 := by
  rfl

/-- First-coordinate monotonicity from `tupleLe`. -/
theorem tupleLe_fst_le {x y : ℝ≥0∞ × ℕ} (h : tupleLe x y) : x.1 ≤ y.1 :=
  (tupleLe_iff.mp h).1

/-- Second-coordinate antitoneness from `tupleLe`. -/
theorem tupleLe_snd_le {x y : ℝ≥0∞ × ℕ} (h : tupleLe x y) : y.2 ≤ x.2 :=
  (tupleLe_iff.mp h).2

/-- Reflexivity of `tupleLe`. -/
theorem tupleLe_refl (x : ℝ≥0∞ × ℕ) : tupleLe x x :=
  ⟨le_rfl, le_rfl⟩

/-- Transitivity of `tupleLe`. -/
theorem tupleLe_trans {x y z : ℝ≥0∞ × ℕ} (hxy : tupleLe x y) (hyz : tupleLe y z) :
    tupleLe x z :=
  ⟨le_trans hxy.1 hyz.1, le_trans hyz.2 hxy.2⟩

/-- Antisymmetry of `tupleLe`: unlike `pathLe` on walks, `tupleLe` is a genuine partial order. -/
theorem tupleLe_antisymm {x y : ℝ≥0∞ × ℕ} (hxy : tupleLe x y) (hyx : tupleLe y x) : x = y :=
  Prod.ext (le_antisymm hxy.1 hyx.1) (le_antisymm hyx.2 hxy.2)

/-- The Pareto filter `𝒫*(D)` on a finite set of `(sum, length)` tuples (`eq:path_filtering`,
`main.tex:373`). -/
noncomputable def paretoFilter (D : Finset (ℝ≥0∞ × ℕ)) : Finset (ℝ≥0∞ × ℕ) := by
  classical
  exact D.filter fun x ↦ ∀ y ∈ D, y ≠ x → ¬ tupleLe y x

/-- Membership characterization for `paretoFilter`. -/
theorem mem_paretoFilter_iff {D : Finset (ℝ≥0∞ × ℕ)} {x : ℝ≥0∞ × ℕ} :
    x ∈ paretoFilter D ↔ x ∈ D ∧ ∀ y ∈ D, y ≠ x → ¬ tupleLe y x := by
  classical
  simp [paretoFilter]

/-- The Pareto filter is a subset of the original set. -/
theorem paretoFilter_subset (D : Finset (ℝ≥0∞ × ℕ)) : paretoFilter D ⊆ D := by
  intro x hx
  exact (mem_paretoFilter_iff.mp hx).1

/-- Every element of a finite set `D` is dominated under `tupleLe` by an element of
`paretoFilter D`. -/
theorem exists_mem_paretoFilter_le (D : Finset (ℝ≥0∞ × ℕ)) {x : ℝ≥0∞ × ℕ} (hx : x ∈ D) :
    ∃ y ∈ paretoFilter D, tupleLe y x := by
  classical
  have haux : ∀ (n : ℕ) (S : Finset (ℝ≥0∞ × ℕ)), S.card = n →
      ∀ z ∈ S, ∃ y ∈ S, tupleLe y z ∧ ∀ w ∈ S, w ≠ y → ¬ tupleLe w y := by
    intro n
    refine Nat.strong_induction_on n fun n ih S hcard z hz ↦ ?_
    by_cases hmin : ∀ w ∈ S, w ≠ z → ¬ tupleLe w z
    · exact ⟨z, hz, tupleLe_refl z, hmin⟩
    · push Not at hmin
      obtain ⟨w, hwS, hwne, hwz⟩ := hmin
      let S' : Finset (ℝ≥0∞ × ℕ) := S.filter fun u ↦ u ≠ z ∧ tupleLe u z
      have hwS' : w ∈ S' := Finset.mem_filter.mpr ⟨hwS, hwne, hwz⟩
      have hsub : S' ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ S, fun heq ↦ ?_⟩
        have hz' : z ∈ S' := heq ▸ hz
        exact (Finset.mem_filter.mp hz').2.1 rfl
      have hlt : S'.card < n := hcard ▸ Finset.card_lt_card hsub
      obtain ⟨y, hyS', hyw, hymin⟩ := ih S'.card hlt S' rfl w hwS'
      have hyS : y ∈ S := (Finset.mem_filter.mp hyS').1
      have hyz : tupleLe y z := tupleLe_trans hyw hwz
      refine ⟨y, hyS, hyz, fun u huS huy hle ↦ ?_⟩
      have huz : tupleLe u z := tupleLe_trans hle hyz
      have hune : u ≠ z := fun heq ↦ by
        subst heq
        exact huy (tupleLe_antisymm hle hyz)
      exact hymin u (Finset.mem_filter.mpr ⟨huS, hune, huz⟩) huy hle
  obtain ⟨y, hyD, hyx, hymin⟩ := haux D.card D rfl x hx
  exact ⟨y, mem_paretoFilter_iff.mpr ⟨hyD, hymin⟩, hyx⟩

/-- `paretoFilter` preserves nonemptiness. -/
theorem paretoFilter_nonempty {D : Finset (ℝ≥0∞ × ℕ)} (hD : D.Nonempty) :
    (paretoFilter D).Nonempty := by
  obtain ⟨x, hx⟩ := hD
  obtain ⟨y, hy, _⟩ := exists_mem_paretoFilter_le D hx
  exact ⟨y, hy⟩

/-- The Pareto filter of a singleton is the singleton itself. -/
@[simp] theorem paretoFilter_singleton (x : ℝ≥0∞ × ℕ) : paretoFilter {x} = {x} := by
  ext y
  rw [mem_paretoFilter_iff, Finset.mem_singleton]
  constructor
  · exact And.left
  · rintro rfl
    refine ⟨rfl, fun z hz hne ↦ ?_⟩
    exact absurd (Finset.mem_singleton.mp hz) hne

/-- `paretoFilter` is idempotent. -/
@[simp] theorem paretoFilter_idempotent (D : Finset (ℝ≥0∞ × ℕ)) :
    paretoFilter (paretoFilter D) = paretoFilter D := by
  ext x
  rw [mem_paretoFilter_iff]
  constructor
  · exact And.left
  · intro hx
    refine ⟨hx, fun y hy hne ↦ (mem_paretoFilter_iff.mp hx).2 y (paretoFilter_subset D hy) hne⟩

/-- **Sentinel elimination (`main.tex:376`)**: as soon as `D` contains any finite tuple `(s, l)`
(`s ≠ ∞`), the sentinel `(∞, 0)` is removed by `paretoFilter D`. -/
theorem top_zero_not_mem_paretoFilter {D : Finset (ℝ≥0∞ × ℕ)}
    (h : ∃ x ∈ D, x.1 ≠ ⊤) : ((⊤ : ℝ≥0∞), 0) ∉ paretoFilter D := by
  intro hmem
  obtain ⟨x, hxD, hxfin⟩ := h
  have hne : x ≠ (⊤, 0) := fun heq ↦ hxfin (congrArg Prod.fst heq)
  have hle : tupleLe x (⊤, 0) := ⟨le_top, Nat.zero_le x.2⟩
  exact (mem_paretoFilter_iff.mp hmem).2 x hxD hne hle

end TupleParetoFilter

end Papers.arxiv_2411_00819
