module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon, Abhay
   Sharma, "Optimal Tree-Based Mechanisms for Differentially Private Approximate CDFs",
   arXiv:2409.18573, https://arxiv.org/abs/2409.18573, DOI:
   https://doi.org/10.1109/tit.2026.3704677. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18573.Defs

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Trellis Dynamic Programming Post-Processing for Consistent Private CDFs

This module formalizes Section VI (`consistency.tex`) of Rameshwar,
Tandon, and Sharma (`arXiv:2409.18573`) under standard Lean axioms:

1. **CDF and cumulative-count consistency (`\eqref{eq:optcons}`)**: integer-valued non-decreasing
   cumulative count vectors bounded by $N$ with $h_{K-1} = N$ (`IsConsistentCumCount`), real-valued
   non-negative non-decreasing CDF vectors with $F_{K-1} = 1$ (`IsConsistentCDF`), and verification
   that the true empirical cumulative counts and `approxCDF` satisfy these predicates.
2. **Additive error objective and trellis dynamic programming
   (`\eqref{eq:cons1}`–`\eqref{eq:cons3}`)**:
   deterministic earliest-minimizer selection `argMinIcc` on $\{v, \dots, N\}$, backward
   value-to-go recursion `trellisAlpha`, backpointer table `trellisNext`, and forward
   reconstruction `trellisOptimalCumCount` ($\mathbf{h}^{\mathrm{DP}}$) and `trellisOptimalCDF`
   ($\mathbf{F}^{\mathrm{cons}}_\Delta = \frac{1}{N} \mathbf{h}^{\mathrm{DP}}$).
3. **Consistency, global optimality, and differential privacy preservation**:
   `trellisOptimalCumCount` and `trellisOptimalCDF` are consistent, achieve the exact minimum
   additive error $\Delta(\mathbf{h}^{\mathrm{DP}}, \widehat{\mathbf{h}}) = \alpha(0, 0)$ over
   all consistent cumulative count vectors for any coordinatewise loss $d : \mathbb{R}^2 \to
   \mathbb{R}$, and preserve pure $\varepsilon$-differential privacy whenever $d$ is jointly
   measurable (instantiated directly for $\ell_1$ and squared $\ell_2$ losses).

## Main declarations

- `Papers.arxiv_2409_18573.IsConsistentCumCount`, `Papers.arxiv_2409_18573.IsConsistentCDF`:
  consistency predicates for cumulative count vectors and approximate CDF vectors.
- `Papers.arxiv_2409_18573.isConsistentCumCount_trueCumCount`,
  `Papers.arxiv_2409_18573.isConsistentCDF_approxCDF`:
  consistency of true empirical cumulative counts and `approxCDF`.
- `Papers.arxiv_2409_18573.additiveError`:
  coordinatewise additive error $\Delta(\mathbf{u}, \mathbf{v}) = \sum_{j} d(u_j, v_j)$.
- `Papers.arxiv_2409_18573.argMinIcc`, `Papers.arxiv_2409_18573.trellisAlpha`,
  `Papers.arxiv_2409_18573.trellisNext`, `Papers.arxiv_2409_18573.trellisOptimalCumCount`,
  `Papers.arxiv_2409_18573.trellisOptimalCDF`:
  trellis dynamic programming solver and forward CDF reconstruction.
- `Papers.arxiv_2409_18573.isConsistentCumCount_trellisOptimalCumCount`,
  `Papers.arxiv_2409_18573.isConsistentCDF_trellisOptimalCDF`:
  consistency of the reconstructed cumulative count and CDF vectors.
- `Papers.arxiv_2409_18573.additiveError_trellisOptimalCumCount_eq_alpha`,
  `Papers.arxiv_2409_18573.additiveError_trellisOptimalCumCount_le`:
  Bellman value identity and global optimality over all consistent cumulative count vectors.
- `Papers.arxiv_2409_18573.measurable_trellisOptimalCDF`,
  `Papers.arxiv_2409_18573.trellisOptimalCDF_isDifferentiallyPrivate`,
  `Papers.arxiv_2409_18573.trellisOptimalCDF_isDifferentiallyPrivate_l1`,
  `Papers.arxiv_2409_18573.trellisOptimalCDF_isDifferentiallyPrivate_sqL2`:
  Borel measurability and $\varepsilon$-differential privacy post-processing guarantees.

## Source correspondence

From `consistency.tex` (Section VI):

- Optimization problem `\eqref{eq:optcons}`: `IsConsistentCumCount`, `IsConsistentCDF`,
  `additiveError`, `isConsistentCumCount_trueCumCount`, `isConsistentCDF_approxCDF`.
- Trellis backward recursion `\eqref{eq:cons1}`: `argMinIcc`, `trellisAlphaRem`, `trellisAlpha`,
  `trellisNext`.
- Forward reconstruction `\eqref{eq:cons2}`, `\eqref{eq:cons3}`: `trellisForward`,
  `trellisOptimalCumCount`, `trellisOptimalCDF`.
- Consistency, optimality, and post-processing privacy:
  `isConsistentCumCount_trellisOptimalCumCount`, `isConsistentCDF_trellisOptimalCDF`,
  `additiveError_trellisOptimalCumCount_eq_alpha`, `additiveError_trellisOptimalCumCount_le`,
  `measurable_trellisOptimalCDF`, `trellisOptimalCDF_isDifferentiallyPrivate`.

## Formalization Notes

In `consistency.tex` (`consistency.tex:34`), the trellis has
stages $\mathcal{V}_0 = \{\mathsf{root}\}$, $\mathcal{V}_1, \dots, \mathcal{V}_{K-1} = \{0,
\dots, N\}$, and $\mathcal{V}_K = \{\mathsf{toor}\}$, with stage $i \in \{1, \dots, K\}$ indexing
the $i$-th cumulative count $h_i$ ($h_K = N$). For an edge $(v, v') \in \mathcal{E}_{i+1}$ from
$v \in \mathcal{V}_i$ to $v' \in \mathcal{V}_{i+1}$ ($i \in \{0, \dots, K-1\}$), the source writes
$w(v, v') = d(v, \widehat{h}_i)$, which at $i = 0$ evaluates at the dummy $\mathsf{root}$ and
undefined $\widehat{h}_0$ while omitting the terminal coordinate cost at $i = K - 1$. Shifting to
$w(v, v') = d(v', \widehat{h}_{i+1})$ (in $0$-indexed coordinates $j \in \{0, \dots, K-1\}$,
weighting $v' \in \mathcal{V}_{j+1}$ by $d(v', \widehat{h}_j)$ with $v'_K = N$) aligns the trellis
path cost with $\Delta(\mathbf{h}, \widehat{\mathbf{h}})$ in `\eqref{eq:optcons}`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2409_18573

/-! ### Cumulative Count and CDF Consistency Predicates -/

section ConsistencyPredicates

/-- Consistency predicate for a discrete cumulative count vector $\mathbf{h} \in \mathbb{N}^K$
(`\eqref{eq:optcons}`): non-decreasing, bounded above by $N$, and terminating at
$h_{K-1} = N$ when $K \ge 1$. -/
@[expose] def IsConsistentCumCount (N K : ℕ) (h : Fin K → ℕ) : Prop :=
  Monotone h ∧ (∀ j : Fin K, h j ≤ N) ∧ ∀ hK : 0 < K, h ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ = N

/-- Unfolding formula for `IsConsistentCumCount`. -/
lemma isConsistentCumCount_def (N K : ℕ) (h : Fin K → ℕ) :
    IsConsistentCumCount N K h =
      (Monotone h ∧ (∀ j : Fin K, h j ≤ N) ∧
        ∀ hK : 0 < K, h ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ = N) :=
  rfl

/-- Characterization of `IsConsistentCumCount`. -/
@[simp, grind =] lemma isConsistentCumCount_iff (N K : ℕ) (h : Fin K → ℕ) :
    IsConsistentCumCount N K h ↔
      Monotone h ∧ (∀ j : Fin K, h j ≤ N) ∧
        ∀ hK : 0 < K, h ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ = N :=
  Iff.rfl

/-- Consistency predicate for an approximate CDF vector $\mathbf{F} \in \mathbb{R}^K$: entrywise
non-negative, non-decreasing, and terminating at $F_{K-1} = 1$ when $K \ge 1$. -/
@[expose] def IsConsistentCDF (K : ℕ) (f : Fin K → ℝ) : Prop :=
  (∀ j : Fin K, 0 ≤ f j) ∧ Monotone f ∧ ∀ hK : 0 < K, f ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ = 1

/-- Unfolding formula for `IsConsistentCDF`. -/
lemma isConsistentCDF_def (K : ℕ) (f : Fin K → ℝ) :
    IsConsistentCDF K f =
      ((∀ j : Fin K, 0 ≤ f j) ∧ Monotone f ∧
        ∀ hK : 0 < K, f ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ = 1) :=
  rfl

/-- Characterization of `IsConsistentCDF`. -/
@[simp, grind =] lemma isConsistentCDF_iff (K : ℕ) (f : Fin K → ℝ) :
    IsConsistentCDF K f ↔
      (∀ j : Fin K, 0 ≤ f j) ∧ Monotone f ∧
        ∀ hK : 0 < K, f ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ = 1 :=
  Iff.rfl

/-- Dividing a consistent cumulative count vector by $N \ge 1$ yields a consistent CDF vector. -/
lemma IsConsistentCumCount.isConsistentCDF_div {N K : ℕ} (hN : 0 < N) {h : Fin K → ℕ}
    (hh : IsConsistentCumCount N K h) :
    IsConsistentCDF K (fun j ↦ (h j : ℝ) / (N : ℝ)) := by
  refine ⟨fun j ↦ by positivity, ?_, fun hK ↦ ?_⟩
  · intro j₁ j₂ hj
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hh.1 hj)) (Nat.cast_nonneg N)
  · dsimp only
    rw [hh.2.2 hK, div_self (Nat.cast_ne_zero.mpr hN.ne')]

/-- For datasets in $[a, b)$ with $a < b$ and $K \ge 1$, the true empirical cumulative bin counts
satisfy `IsConsistentCumCount N K`. -/
theorem isConsistentCumCount_trueCumCount {N : ℕ} {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K)
    {x : Fin N → ℝ} (hx : InInterval a b x) :
    IsConsistentCumCount N K
      (fun j ↦ by
        classical
        exact (Finset.univ.filter fun i : Fin N ↦ x i ∈ ⋃ r ≤ j, binInterval a b K r).card) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro j₁ j₂ hj
    refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iUnion, exists_prop] at hi ⊢
    obtain ⟨r, hr, hmem⟩ := hi
    exact ⟨r, le_trans hr hj, hmem⟩
  · intro j
    calc
      (Finset.univ.filter fun i : Fin N ↦ x i ∈ ⋃ r ≤ j, binInterval a b K r).card
          ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
      _ = N := Finset.card_fin N
  · intro _
    have huniv :
        (Finset.univ.filter fun i : Fin N ↦
          x i ∈ ⋃ r ≤ (⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ : Fin K), binInterval a b K r) =
        Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Set.mem_iUnion,
        exists_prop]
      obtain ⟨r, hr, _⟩ := existsUnique_binInterval_mem hab hK ((inInterval_iff a b x).mp hx i)
      refine ⟨r, ?_, hr⟩
      change r.1 ≤ K - 1
      omega
    dsimp only
    rw [huniv, Finset.card_fin]

/-- Bridge relating `cumCount` to the cardinality of samples lying in $\bigcup_{r \le j} B_r$. -/
private lemma cumCount_eq_card_iUnion {N : ℕ} {a b : ℝ} (hab : a < b) (K : ℕ)
    (x : Fin N → ℝ) (j : Fin K) :
    cumCount a b K x j =
      ((by
        classical
        exact (Finset.univ.filter fun i : Fin N ↦
          x i ∈ ⋃ r ≤ j, binInterval a b K r).card : ℕ) : ℝ) := by
  classical
  rw [cumCount_def]
  simp only [binCount_def, ← Nat.cast_sum]
  congr 1
  have hdisj :
      Set.PairwiseDisjoint (Finset.univ.filter fun r : Fin K ↦ r ≤ j)
        (fun r : Fin K ↦ Finset.univ.filter fun i : Fin N ↦ x i ∈ binInterval a b K r) := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_filter]
    intro i _ hi₁ hi₂
    exact Set.disjoint_left.mp (pairwise_disjoint_binInterval hab K hne) hi₁ hi₂
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iUnion,
    exists_prop]

/-- For $N \ge 1$, $a < b$, $K \ge 1$, and datasets in $[a, b)$, the empirical approximate CDF
`approxCDF a b K x` satisfies `IsConsistentCDF K`. -/
theorem isConsistentCDF_approxCDF {N : ℕ} (hN : 0 < N) {a b : ℝ} (hab : a < b)
    {K : ℕ} (hK : 0 < K) {x : Fin N → ℝ} (hx : InInterval a b x) :
    IsConsistentCDF K (approxCDF a b K x) := by
  classical
  have hfun :
      approxCDF a b K x =
        fun j ↦ ((Finset.univ.filter fun i : Fin N ↦
          x i ∈ ⋃ r ≤ j, binInterval a b K r).card : ℝ) / (N : ℝ) := by
    ext j
    rw [approxCDF_def, cumCount_eq_card_iUnion hab K x j]
  rw [hfun]
  exact (isConsistentCumCount_trueCumCount hab hK hx).isConsistentCDF_div hN

end ConsistencyPredicates

/-! ### Additive Error Objective and Trellis Dynamic Programming -/

section TrellisDP

/-- Additive error objective $\Delta(\mathbf{u}, \mathbf{v}) = \sum_{j=0}^{K-1} d(u_j, v_j)$
(`\eqref{eq:optcons}`). -/
@[expose] def additiveError {K : ℕ} (d : ℝ → ℝ → ℝ) (u v : Fin K → ℝ) : ℝ :=
  ∑ j : Fin K, d (u j) (v j)

/-- Unfolding formula for `additiveError`. -/
lemma additiveError_def {K : ℕ} (d : ℝ → ℝ → ℝ) (u v : Fin K → ℝ) :
    additiveError d u v = ∑ j : Fin K, d (u j) (v j) := rfl

/-- Evaluation lemma for `additiveError`. -/
@[simp] lemma additiveError_apply {K : ℕ} (d : ℝ → ℝ → ℝ) (u v : Fin K → ℝ) :
    additiveError d u v = ∑ j : Fin K, d (u j) (v j) := rfl

/-- Deterministic earliest-minimizer selection on $\{v, \dots, N\}$ (`Finset.Icc v N`): scans
`List.range' (v + 1) (N - v)` in increasing order and updates the incumbent only on strict
improvement, yielding the smallest $w \in \{v, \dots, N\}$ minimizing $g(w)$ when $v \le N$. -/
@[expose] noncomputable def argMinIcc (v N : ℕ) (g : ℕ → ℝ) : ℕ :=
  (List.range' (v + 1) (N - v)).foldl (fun best w ↦ if g w < g best then w else best) v

/-- Unfolding formula for `argMinIcc`. -/
lemma argMinIcc_def (v N : ℕ) (g : ℕ → ℝ) :
    argMinIcc v N g =
      (List.range' (v + 1) (N - v)).foldl (fun best w ↦ if g w < g best then w else best) v :=
  rfl

private lemma foldl_argMin_mem (g : ℕ → ℝ) : ∀ (L : List ℕ) (init : ℕ),
    L.foldl (fun best w ↦ if g w < g best then w else best) init ∈ init :: L
  | [], _ => List.mem_cons_self
  | a :: ws, init => by
    simp only [List.foldl_cons]
    split_ifs
    · exact List.mem_cons_of_mem init (foldl_argMin_mem g ws a)
    · rcases List.mem_cons.mp (foldl_argMin_mem g ws init) with h | hmem
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem init (List.mem_cons_of_mem a hmem)

private lemma foldl_argMin_le (g : ℕ → ℝ) : ∀ (L : List ℕ) (init w : ℕ),
    w ∈ init :: L → g (L.foldl (fun best u ↦ if g u < g best then u else best) init) ≤ g w
  | [], init, w, hw => by
    simp only [List.mem_singleton] at hw
    subst w
    simp
  | a :: ws, init, w, hw => by
    simp only [List.foldl_cons]
    split_ifs with hlt
    · rcases List.mem_cons.mp hw with h | hmem
      · rw [h]
        exact le_trans (foldl_argMin_le g ws a a List.mem_cons_self) (le_of_lt hlt)
      · exact foldl_argMin_le g ws a w hmem
    · rcases List.mem_cons.mp hw with h | hmem
      · rw [h]; exact foldl_argMin_le g ws init init List.mem_cons_self
      · rcases List.mem_cons.mp hmem with h' | hmem'
        · rw [h']
          exact le_trans (foldl_argMin_le g ws init init List.mem_cons_self) (not_lt.mp hlt)
        · exact foldl_argMin_le g ws init w (List.mem_cons_of_mem init hmem')

private lemma foldl_argMin_le_of_le (g : ℕ → ℝ) : ∀ (L : List ℕ) (init : ℕ),
    (∀ w ∈ L, init ≤ w) → L.Pairwise (· ≤ ·) → ∀ w ∈ init :: L,
      g w ≤ g (L.foldl (fun best u ↦ if g u < g best then u else best) init) →
      L.foldl (fun best u ↦ if g u < g best then u else best) init ≤ w
  | [], init, _, _, w, hw, _ => by
    simp only [List.mem_singleton] at hw
    subst w
    simp
  | a :: ws, init, hInit, hPair, w, hw, hgw => by
    have ha_ws : ∀ u ∈ ws, a ≤ u := (List.pairwise_cons.mp hPair).1
    have hws_pair : ws.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hPair).2
    have hInit' : ∀ u ∈ ws, init ≤ u := fun u hu ↦ hInit u (List.mem_cons_of_mem a hu)
    simp only [List.foldl_cons] at hgw ⊢
    split_ifs at hgw ⊢ with hlt
    · rcases List.mem_cons.mp hw with h | hmem
      · exfalso
        have hle := foldl_argMin_le g ws a a List.mem_cons_self
        rw [h] at hgw
        linarith
      · exact foldl_argMin_le_of_le g ws a ha_ws hws_pair w hmem hgw
    · rcases List.mem_cons.mp hw with h | hmem
      · rw [h] at hgw ⊢
        exact foldl_argMin_le_of_le g ws init hInit' hws_pair init List.mem_cons_self hgw
      · rcases List.mem_cons.mp hmem with h' | hmem'
        · rw [h'] at hgw ⊢
          have h1 := foldl_argMin_le g ws init init List.mem_cons_self
          have hle_init :
              g init ≤ g (ws.foldl (fun best u ↦ if g u < g best then u else best) init) := by
            linarith [not_lt.mp hlt]
          have hbest_le :
              ws.foldl (fun best u ↦ if g u < g best then u else best) init ≤ init :=
            foldl_argMin_le_of_le g ws init hInit' hws_pair init List.mem_cons_self hle_init
          exact le_trans hbest_le (hInit a List.mem_cons_self)
        · exact foldl_argMin_le_of_le g ws init hInit' hws_pair w
            (List.mem_cons_of_mem init hmem') hgw

private lemma mem_cons_range'_iff_mem_Icc {v N w : ℕ} (hv : v ≤ N) :
    w ∈ v :: List.range' (v + 1) (N - v) ↔ w ∈ Finset.Icc v N := by
  simp only [List.mem_cons, List.mem_range', Finset.mem_Icc]
  constructor
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨le_rfl, hv⟩
    · omega
  · rintro ⟨hvw, hwN⟩
    by_cases hEq : w = v
    · exact Or.inl hEq
    · exact Or.inr ⟨w - (v + 1), by omega, by omega⟩

/-- `argMinIcc v N g` belongs to `Finset.Icc v N` whenever `v ≤ N`. -/
lemma argMinIcc_mem {v N : ℕ} (hv : v ≤ N) (g : ℕ → ℝ) :
    argMinIcc v N g ∈ Finset.Icc v N :=
  (mem_cons_range'_iff_mem_Icc hv).mp (foldl_argMin_mem g (List.range' (v + 1) (N - v)) v)

/-- `argMinIcc v N g` minimizes `g` over all `w ∈ Finset.Icc v N` when `v ≤ N`. -/
lemma argMinIcc_le {v N : ℕ} (hv : v ≤ N) (g : ℕ → ℝ) {w : ℕ} (hw : w ∈ Finset.Icc v N) :
    g (argMinIcc v N g) ≤ g w :=
  foldl_argMin_le g (List.range' (v + 1) (N - v)) v w ((mem_cons_range'_iff_mem_Icc hv).mpr hw)

private lemma pairwise_le_range' : ∀ (s n : ℕ), (List.range' s n).Pairwise (· ≤ ·)
  | _, 0 => List.Pairwise.nil
  | s, n + 1 => by
    rw [List.range'_succ, List.pairwise_cons]
    refine ⟨fun u hu ↦ ?_, pairwise_le_range' (s + 1) n⟩
    rcases List.mem_range'.mp hu with ⟨i, _, rfl⟩
    omega

/-- `argMinIcc v N g` selects the smallest minimizer in `Finset.Icc v N` when `v ≤ N`. -/
lemma argMinIcc_le_of_le {v N : ℕ} (hv : v ≤ N) (g : ℕ → ℝ) {w : ℕ} (hw : w ∈ Finset.Icc v N)
    (hgw : g w ≤ g (argMinIcc v N g)) :
    argMinIcc v N g ≤ w := by
  refine foldl_argMin_le_of_le g (List.range' (v + 1) (N - v)) v ?_ ?_ w
    ((mem_cons_range'_iff_mem_Icc hv).mpr hw) hgw
  · intro u hu
    rcases List.mem_range'.mp hu with ⟨i, _, rfl⟩
    omega
  · exact pairwise_le_range' (v + 1) (N - v)

/-- Backward dynamic-programming table indexed by remaining stages `rem = K - i`. -/
@[expose] noncomputable def trellisAlphaRem (N K : ℕ) (d : ℝ → ℝ → ℝ) (hHat : Fin K → ℝ) :
    ℕ → ℕ → ℝ
  | 0, _ => 0
  | rem + 1, v =>
    let i := K - (rem + 1)
    if hi : i < K then
      if v ≤ N then
        if i = K - 1 then
          d (N : ℝ) (hHat ⟨i, hi⟩)
        else
          let prev := trellisAlphaRem N K d hHat rem
          let w := argMinIcc v N (fun v' ↦ d (v' : ℝ) (hHat ⟨i, hi⟩) + prev v')
          d (w : ℝ) (hHat ⟨i, hi⟩) + prev w
      else 0
    else 0

/-- Backward value-to-go function $\alpha(v, i)$ on the consistency trellis (`\eqref{eq:cons1}`),
evaluated at stage $i \in \{0, \dots, K\}$ and cumulative-count state $v \in \{0, \dots, N\}$. -/
@[expose] noncomputable def trellisAlpha (N K : ℕ) (d : ℝ → ℝ → ℝ) (hHat : Fin K → ℝ)
    (i v : ℕ) : ℝ :=
  trellisAlphaRem N K d hHat (K - i) v

/-- Unfolding formula for `trellisAlpha`. -/
lemma trellisAlpha_def (N K : ℕ) (d : ℝ → ℝ → ℝ) (hHat : Fin K → ℝ) (i v : ℕ) :
    trellisAlpha N K d hHat i v = trellisAlphaRem N K d hHat (K - i) v := rfl

/-- Boundary value of `trellisAlpha` at stage $i \ge K$. -/
lemma trellisAlpha_of_ge (N K : ℕ) (d : ℝ → ℝ → ℝ) (hHat : Fin K → ℝ) {i : ℕ} (hi : K ≤ i)
    (v : ℕ) :
    trellisAlpha N K d hHat i v = 0 := by
  have hsub : K - i = 0 := Nat.sub_eq_zero_of_le hi
  simp [trellisAlpha_def, hsub, trellisAlphaRem]

/-- Boundary value of `trellisAlpha` at terminal stage $K$. -/
@[simp] lemma trellisAlpha_stage_last (N K : ℕ) (d : ℝ → ℝ → ℝ) (hHat : Fin K → ℝ) (v : ℕ) :
    trellisAlpha N K d hHat K v = 0 :=
  trellisAlpha_of_ge N K d hHat le_rfl v

/-- Terminal-stage value of `trellisAlpha` at $i = K - 1$ for $v \le N$. -/
lemma trellisAlpha_last (N K : ℕ) (d : ℝ → ℝ → ℝ) (hHat : Fin K → ℝ) {i : ℕ} (hi : i < K)
    (hLast : i = K - 1) {v : ℕ} (hv : v ≤ N) :
    trellisAlpha N K d hHat i v = d (N : ℝ) (hHat ⟨i, hi⟩) := by
  have hsub : K - i = 1 := by omega
  have hback : K - (0 + 1) = i := by omega
  rw [trellisAlpha_def, hsub]
  dsimp only [trellisAlphaRem]
  rw [dite_eq_left (by omega : K - (0 + 1) < K), ite_eq_left hv, ite_eq_left (hback.trans hLast)]
  congr 2
  exact Fin.ext hback

/-- Bellman recursion step for `trellisAlpha` at $i < K - 1$ and $v \le N$ (`\eqref{eq:cons1}`). -/
lemma trellisAlpha_step (N K : ℕ) (d : ℝ → ℝ → ℝ) (hHat : Fin K → ℝ) {i : ℕ} (hi : i < K)
    (hNotLast : i ≠ K - 1) {v : ℕ} (hv : v ≤ N) :
    trellisAlpha N K d hHat i v =
      let w := argMinIcc v N
        (fun v' ↦ d (v' : ℝ) (hHat ⟨i, hi⟩) + trellisAlpha N K d hHat (i + 1) v')
      d (w : ℝ) (hHat ⟨i, hi⟩) + trellisAlpha N K d hHat (i + 1) w := by
  have hsub : K - i = (K - (i + 1)) + 1 := by omega
  have hback : K - ((K - (i + 1)) + 1) = i := by omega
  rw [trellisAlpha_def, hsub]
  dsimp only [trellisAlphaRem]
  rw [dite_eq_left (hback.symm ▸ hi), ite_eq_left hv, ite_eq_right (hback.symm ▸ hNotLast)]
  have hfin : (⟨K - ((K - (i + 1)) + 1), hback.symm ▸ hi⟩ : Fin K) = ⟨i, hi⟩ := Fin.ext hback
  simp only [hfin, trellisAlpha_def]

/-- Next-node backpointer $\iota(v, i)$ in the consistency trellis (`\eqref{eq:cons1}`,
`\eqref{eq:cons3}`): selects $N$ at the final stage $i = K - 1$, and the earliest
value-to-go minimizer $v' \in \{v, \dots, N\}$ for $i < K - 1$. -/
@[expose] noncomputable def trellisNext (N K : ℕ) (d : ℝ → ℝ → ℝ) (hHat : Fin K → ℝ)
    (i v : ℕ) : ℕ :=
  if hi : i < K then
    if v ≤ N then
      if i = K - 1 then N
      else
        argMinIcc v N
          (fun v' ↦ d (v' : ℝ) (hHat ⟨i, hi⟩) + trellisAlpha N K d hHat (i + 1) v')
    else max v N
  else N

/-- Unfolding formula for `trellisNext`. -/
lemma trellisNext_def (N K : ℕ) (d : ℝ → ℝ → ℝ) (hHat : Fin K → ℝ) (i v : ℕ) :
    trellisNext N K d hHat i v =
      if hi : i < K then
        if v ≤ N then
          if i = K - 1 then N
          else
            argMinIcc v N
              (fun v' ↦ d (v' : ℝ) (hHat ⟨i, hi⟩) + trellisAlpha N K d hHat (i + 1) v')
        else max v N
      else N :=
  rfl

/-- At the final stage $i = K - 1$, `trellisNext` selects $N$. -/
lemma trellisNext_last (N K : ℕ) (d : ℝ → ℝ → ℝ) (hHat : Fin K → ℝ) {i : ℕ} (hi : i < K)
    (hLast : i = K - 1) {v : ℕ} (hv : v ≤ N) :
    trellisNext N K d hHat i v = N := by
  rw [trellisNext_def, dite_eq_left hi, ite_eq_left hv, ite_eq_left hLast]

/-- At stages $i < K - 1$, `trellisNext` selects the earliest Bellman minimizer in $\{v, \dots,
N\}$. -/
lemma trellisNext_step (N K : ℕ) (d : ℝ → ℝ → ℝ) (hHat : Fin K → ℝ) {i : ℕ} (hi : i < K)
    (hNotLast : i ≠ K - 1) {v : ℕ} (hv : v ≤ N) :
    trellisNext N K d hHat i v =
      argMinIcc v N
        (fun v' ↦ d (v' : ℝ) (hHat ⟨i, hi⟩) + trellisAlpha N K d hHat (i + 1) v') := by
  rw [trellisNext_def, dite_eq_left hi, ite_eq_left hv, ite_eq_right hNotLast]

/-- For $i < K$ and $v \le N$, `trellisNext N K d hHat i v` lies in `Finset.Icc v N`. -/
lemma trellisNext_mem (N K : ℕ) (d : ℝ → ℝ → ℝ) (hHat : Fin K → ℝ) {i : ℕ} (hi : i < K)
    {v : ℕ} (hv : v ≤ N) :
    trellisNext N K d hHat i v ∈ Finset.Icc v N := by
  by_cases hLast : i = K - 1
  · rw [trellisNext_last N K d hHat hi hLast hv]
    exact Finset.right_mem_Icc.mpr hv
  · rw [trellisNext_step N K d hHat hi hLast hv]
    exact argMinIcc_mem hv _

/-- Bellman equation expressed in terms of the backpointer `trellisNext`. -/
lemma trellisAlpha_eq_trellisNext (N K : ℕ) (d : ℝ → ℝ → ℝ) (hHat : Fin K → ℝ)
    {i : ℕ} (hi : i < K) {v : ℕ} (hv : v ≤ N) :
    trellisAlpha N K d hHat i v =
      d (trellisNext N K d hHat i v : ℝ) (hHat ⟨i, hi⟩) +
        trellisAlpha N K d hHat (i + 1) (trellisNext N K d hHat i v) := by
  by_cases hLast : i = K - 1
  · have hiSucc : i + 1 = K := by omega
    rw [trellisAlpha_last N K d hHat hi hLast hv, trellisNext_last N K d hHat hi hLast hv,
      hiSucc, trellisAlpha_stage_last, add_zero]
  · rw [trellisAlpha_step N K d hHat hi hLast hv, trellisNext_step N K d hHat hi hLast hv]

/-- Forward path reconstruction $j \mapsto h_j^{\mathrm{DP}}$ along the trellis backpointers
starting from $h_{-1} = 0$ (`\eqref{eq:cons2}`, `\eqref{eq:cons3}`). -/
@[expose] noncomputable def trellisForward (N K : ℕ) (d : ℝ → ℝ → ℝ) (hHat : Fin K → ℝ) :
    ℕ → ℕ
  | 0 => trellisNext N K d hHat 0 0
  | j + 1 => trellisNext N K d hHat (j + 1) (trellisForward N K d hHat j)

/-- Base case of `trellisForward`. -/
@[simp] lemma trellisForward_zero (N K : ℕ) (d : ℝ → ℝ → ℝ) (hHat : Fin K → ℝ) :
    trellisForward N K d hHat 0 = trellisNext N K d hHat 0 0 := rfl

/-- Step equation of `trellisForward`. -/
@[simp] lemma trellisForward_succ (N K : ℕ) (d : ℝ → ℝ → ℝ) (hHat : Fin K → ℝ) (j : ℕ) :
    trellisForward N K d hHat (j + 1) =
      trellisNext N K d hHat (j + 1) (trellisForward N K d hHat j) := rfl

/-- Optimal consistent cumulative count vector $\mathbf{h}^{\mathrm{DP}} \in \mathbb{N}^K$
reconstructed forward along the trellis backpointers (`\eqref{eq:cons2}`, `\eqref{eq:cons3}`). -/
@[expose] noncomputable def trellisOptimalCumCount (N K : ℕ) (d : ℝ → ℝ → ℝ) (hHat : Fin K → ℝ) :
    Fin K → ℕ :=
  fun j ↦ trellisForward N K d hHat j.1

/-- Unfolding formula for `trellisOptimalCumCount`. -/
lemma trellisOptimalCumCount_def (N K : ℕ) (d : ℝ → ℝ → ℝ) (hHat : Fin K → ℝ) (j : Fin K) :
    trellisOptimalCumCount N K d hHat j = trellisForward N K d hHat j.1 := rfl

/-- Evaluation lemma for `trellisOptimalCumCount`. -/
@[simp] lemma trellisOptimalCumCount_apply (N K : ℕ) (d : ℝ → ℝ → ℝ) (hHat : Fin K → ℝ)
    (j : Fin K) :
    trellisOptimalCumCount N K d hHat j = trellisForward N K d hHat j.1 := rfl

/-- Optimal consistent approximate CDF vector $\mathbf{F}^{\mathrm{cons}}_\Delta = \frac{1}{N}
\mathbf{h}^{\mathrm{DP}}$ (`\eqref{eq:optcons}`). -/
@[expose] noncomputable def trellisOptimalCDF (N K : ℕ) (d : ℝ → ℝ → ℝ) (hHat : Fin K → ℝ) :
    Fin K → ℝ :=
  fun j ↦ (trellisOptimalCumCount N K d hHat j : ℝ) / (N : ℝ)

/-- Unfolding formula for `trellisOptimalCDF`. -/
lemma trellisOptimalCDF_def (N K : ℕ) (d : ℝ → ℝ → ℝ) (hHat : Fin K → ℝ) (j : Fin K) :
    trellisOptimalCDF N K d hHat j = (trellisOptimalCumCount N K d hHat j : ℝ) / (N : ℝ) := rfl

/-- Evaluation lemma for `trellisOptimalCDF`. -/
@[simp] lemma trellisOptimalCDF_apply (N K : ℕ) (d : ℝ → ℝ → ℝ) (hHat : Fin K → ℝ) (j : Fin K) :
    trellisOptimalCDF N K d hHat j = (trellisOptimalCumCount N K d hHat j : ℝ) / (N : ℝ) := rfl

end TrellisDP

/-! ### Consistency and Global Optimality of the Trellis Solution -/

section Optimality

private lemma trellisForward_le_N (N K : ℕ) (d : ℝ → ℝ → ℝ) (hHat : Fin K → ℝ) :
    ∀ {j : ℕ}, j < K → trellisForward N K d hHat j ≤ N
  | 0, hj =>
    (Finset.mem_Icc.mp (trellisNext_mem N K d hHat hj (Nat.zero_le N))).2
  | j + 1, hj => by
    have hprev : trellisForward N K d hHat j ≤ N :=
      trellisForward_le_N N K d hHat (Nat.lt_of_succ_lt hj)
    exact (Finset.mem_Icc.mp (trellisNext_mem N K d hHat hj hprev)).2

private lemma trellisForward_mono_of_lt (N K : ℕ) (d : ℝ → ℝ → ℝ) (hHat : Fin K → ℝ)
    {j : ℕ} (hj : j + 1 < K) :
    trellisForward N K d hHat j ≤ trellisForward N K d hHat (j + 1) := by
  have hprev : trellisForward N K d hHat j ≤ N :=
    trellisForward_le_N N K d hHat (Nat.lt_of_succ_lt hj)
  exact (Finset.mem_Icc.mp (trellisNext_mem N K d hHat hj hprev)).1

/-- The reconstructed cumulative count vector $\mathbf{h}^{\mathrm{DP}}$ satisfies
`IsConsistentCumCount N K` for every noisy estimate $\widehat{\mathbf{h}} \in \mathbb{R}^K$. -/
theorem isConsistentCumCount_trellisOptimalCumCount (N K : ℕ) (d : ℝ → ℝ → ℝ)
    (hHat : Fin K → ℝ) :
    IsConsistentCumCount N K (trellisOptimalCumCount N K d hHat) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j₁ j₂ hj
    change trellisForward N K d hHat j₁.1 ≤ trellisForward N K d hHat j₂.1
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj
    induction m generalizing j₂ with
    | zero =>
      have heq : j₁ = j₂ := Fin.ext (by omega)
      subst heq
      exact le_rfl
    | succ m ih =>
      have hlt : j₁.1 + m + 1 < K := by omega
      have hmid_lt : j₁.1 + m < K := by omega
      let jMid : Fin K := ⟨j₁.1 + m, hmid_lt⟩
      have h1 : trellisForward N K d hHat j₁.1 ≤ trellisForward N K d hHat jMid.1 :=
        @ih jMid (Fin.le_def.mpr (Nat.le_add_right _ _)) rfl
      have h2 : trellisForward N K d hHat jMid.1 ≤ trellisForward N K d hHat j₂.1 := by
        have hstep := trellisForward_mono_of_lt N K d hHat hlt
        have hj2 : j₂.1 = j₁.1 + m + 1 := by omega
        simpa [jMid, hj2] using hstep
      exact le_trans h1 h2
  · intro j
    exact trellisForward_le_N N K d hHat j.2
  · intro hK
    rcases Nat.eq_zero_or_pos (K - 1) with hZero | hPos
    · simp only [trellisOptimalCumCount_apply, hZero, trellisForward_zero]
      exact trellisNext_last N K d hHat (by omega : 0 < K) hZero.symm (Nat.zero_le N)
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hPos.ne'
      simp only [trellisOptimalCumCount_apply, hm, trellisForward_succ]
      have hprev : trellisForward N K d hHat m ≤ N :=
        trellisForward_le_N N K d hHat (by omega)
      exact trellisNext_last N K d hHat (by omega : m + 1 < K) hm.symm hprev

/-- For $N \ge 1$, the post-processed CDF vector $\mathbf{F}^{\mathrm{cons}}_\Delta$ satisfies
`IsConsistentCDF K`. -/
theorem isConsistentCDF_trellisOptimalCDF {N : ℕ} (hN : 0 < N) (K : ℕ) (d : ℝ → ℝ → ℝ)
    (hHat : Fin K → ℝ) :
    IsConsistentCDF K (trellisOptimalCDF N K d hHat) :=
  (isConsistentCumCount_trellisOptimalCumCount N K d hHat).isConsistentCDF_div hN

private noncomputable def trellisState (N K : ℕ) (d : ℝ → ℝ → ℝ) (hHat : Fin K → ℝ) :
    ℕ → ℕ
  | 0 => 0
  | m + 1 => trellisForward N K d hHat m

private lemma trellisState_le_N (N K : ℕ) (d : ℝ → ℝ → ℝ) (hHat : Fin K → ℝ)
    {m : ℕ} (hm : m < K) :
    trellisState N K d hHat m ≤ N := by
  cases m with
  | zero => exact Nat.zero_le N
  | succ m => exact trellisForward_le_N N K d hHat (Nat.lt_of_succ_lt hm)

private lemma trellisState_succ_eq_trellisNext (N K : ℕ) (d : ℝ → ℝ → ℝ) (hHat : Fin K → ℝ)
    (m : ℕ) :
    trellisState N K d hHat (m + 1) = trellisNext N K d hHat m (trellisState N K d hHat m) := by
  cases m <;> rfl

private lemma sum_fin_eq_sum_range {K : ℕ} (f : Fin K → ℝ) :
    ∑ j : Fin K, f j = ∑ m ∈ Finset.range K, if hm : m < K then f ⟨m, hm⟩ else 0 := by
  refine Finset.sum_bij (fun (j : Fin K) _ ↦ j.1)
    (fun j _ ↦ Finset.mem_range.mpr j.2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩)
    (fun j _ ↦ ?_)
  split_ifs with h
  · rfl
  · exact False.elim (h j.2)

/-- The additive error of the reconstructed cumulative count vector $\mathbf{h}^{\mathrm{DP}}$
equals the backward Bellman value $\alpha(0, 0)$ at the root. -/
theorem additiveError_trellisOptimalCumCount_eq_alpha (N K : ℕ) (d : ℝ → ℝ → ℝ)
    (hHat : Fin K → ℝ) :
    additiveError d (fun j ↦ (trellisOptimalCumCount N K d hHat j : ℝ)) hHat =
      trellisAlpha N K d hHat 0 0 := by
  rw [additiveError_apply, sum_fin_eq_sum_range]
  have hterm :
      ∀ m ∈ Finset.range K,
        (if hm : m < K then
            d (trellisOptimalCumCount N K d hHat ⟨m, hm⟩ : ℝ) (hHat ⟨m, hm⟩)
          else 0) =
          trellisAlpha N K d hHat m (trellisState N K d hHat m) -
            trellisAlpha N K d hHat (m + 1) (trellisState N K d hHat (m + 1)) := by
    intro m hm
    have hmK : m < K := Finset.mem_range.mp hm
    have hle : trellisState N K d hHat m ≤ N := trellisState_le_N N K d hHat hmK
    have hbell := trellisAlpha_eq_trellisNext N K d hHat hmK hle
    rw [← trellisState_succ_eq_trellisNext] at hbell
    split_ifs
    change d (trellisState N K d hHat (m + 1) : ℝ) (hHat ⟨m, hmK⟩) = _
    linarith
  calc
    (∑ m ∈ Finset.range K,
        if hm : m < K then
          d (trellisOptimalCumCount N K d hHat ⟨m, hm⟩ : ℝ) (hHat ⟨m, hm⟩)
        else 0)
        = ∑ m ∈ Finset.range K,
            (trellisAlpha N K d hHat m (trellisState N K d hHat m) -
              trellisAlpha N K d hHat (m + 1) (trellisState N K d hHat (m + 1))) :=
      Finset.sum_congr rfl hterm
    _ = trellisAlpha N K d hHat 0 0 - trellisAlpha N K d hHat K (trellisState N K d hHat K) :=
      Finset.sum_range_sub' (fun m ↦ trellisAlpha N K d hHat m (trellisState N K d hHat m)) K
    _ = trellisAlpha N K d hHat 0 0 := by
      rw [trellisAlpha_stage_last, sub_zero]

/-- Global optimality (`\eqref{eq:optcons}`): for every consistent cumulative count vector
$\mathbf{h}' \in \mathbb{N}^K$, $\Delta(\mathbf{h}^{\mathrm{DP}}, \widehat{\mathbf{h}}) \le
\Delta(\mathbf{h}', \widehat{\mathbf{h}})$. -/
theorem additiveError_trellisOptimalCumCount_le (N K : ℕ) (d : ℝ → ℝ → ℝ) (hHat : Fin K → ℝ)
    {h' : Fin K → ℕ} (hh' : IsConsistentCumCount N K h') :
    additiveError d (fun j ↦ (trellisOptimalCumCount N K d hHat j : ℝ)) hHat ≤
      additiveError d (fun j ↦ (h' j : ℝ)) hHat := by
  rw [additiveError_trellisOptimalCumCount_eq_alpha, additiveError_apply, sum_fin_eq_sum_range]
  let u : ℕ → ℕ := fun m ↦
    match m with
    | 0 => 0
    | m + 1 => if hm : m < K then h' ⟨m, hm⟩ else N
  have hu_le_N : ∀ m : ℕ, u m ≤ N := by
    intro m
    cases m with
    | zero => exact Nat.zero_le N
    | succ m =>
      dsimp only [u]
      split_ifs with hm
      · exact hh'.2.1 ⟨m, hm⟩
      · exact le_rfl
  have hu_mono : ∀ {m : ℕ}, m < K → u m ≤ u (m + 1) := by
    intro m hm
    cases m with
    | zero => exact Nat.zero_le _
    | succ m =>
      dsimp only [u]
      have hmPred : m < K := Nat.lt_of_succ_lt hm
      simp only [hmPred, hm, ↓reduceDIte]
      exact hh'.1 (Fin.le_def.mpr (Nat.le_succ m))
  have hterm :
      ∀ m ∈ Finset.range K,
        trellisAlpha N K d hHat m (u m) - trellisAlpha N K d hHat (m + 1) (u (m + 1)) ≤
          if hm : m < K then d (h' ⟨m, hm⟩ : ℝ) (hHat ⟨m, hm⟩) else 0 := by
    intro m hm
    have hmK : m < K := Finset.mem_range.mp hm
    have hu_succ : u (m + 1) = h' ⟨m, hmK⟩ := by
      dsimp only [u]
      simp only [hmK, ↓reduceDIte]
    split_ifs
    by_cases hLast : m = K - 1
    · have hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le m) hmK
      have hmLast : (⟨m, hmK⟩ : Fin K) = ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ := by
        ext; exact hLast
      have hh'_last : h' ⟨m, hmK⟩ = N := by
        rw [hmLast]
        exact hh'.2.2 hK
      have hm1 : m + 1 = K := by omega
      rw [trellisAlpha_last N K d hHat hmK hLast (hu_le_N m), hm1, trellisAlpha_stage_last,
        sub_zero, hh'_last]
    · have hmem : u (m + 1) ∈ Finset.Icc (u m) N :=
        Finset.mem_Icc.mpr ⟨hu_mono hmK, hu_le_N (m + 1)⟩
      have hbell := trellisAlpha_step N K d hHat hmK hLast (hu_le_N m)
      dsimp only at hbell
      have hmin := argMinIcc_le (hu_le_N m)
        (fun v' ↦ d (v' : ℝ) (hHat ⟨m, hmK⟩) + trellisAlpha N K d hHat (m + 1) v') hmem
      rw [← hbell] at hmin
      rw [hu_succ] at hmin ⊢
      linarith
  calc
    trellisAlpha N K d hHat 0 0
        = trellisAlpha N K d hHat 0 (u 0) - trellisAlpha N K d hHat K (u K) := by
          simp [u]
    _ = ∑ m ∈ Finset.range K,
          (trellisAlpha N K d hHat m (u m) - trellisAlpha N K d hHat (m + 1) (u (m + 1))) :=
        (Finset.sum_range_sub' (fun m ↦ trellisAlpha N K d hHat m (u m)) K).symm
    _ ≤ ∑ m ∈ Finset.range K,
          if hm : m < K then d (h' ⟨m, hm⟩ : ℝ) (hHat ⟨m, hm⟩) else 0 :=
        Finset.sum_le_sum hterm

end Optimality

/-! ### Measurability and Differential Privacy Post-Processing -/

section MeasurabilityAndPrivacy

private lemma measurable_eval_nat {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {H : α → ℕ → β} (hH : ∀ w : ℕ, Measurable (fun y ↦ H y w))
    {f : α → ℕ} (hf : Measurable f) :
    Measurable (fun y ↦ H y (f y)) := by
  intro s hs
  have hEq :
      (fun y ↦ H y (f y)) ⁻¹' s = ⋃ w : ℕ, ((f ⁻¹' {w}) ∩ ((fun y ↦ H y w) ⁻¹' s)) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun hy ↦ ⟨f y, rfl, hy⟩, fun ⟨w, hw, hy⟩ ↦ hw ▸ hy⟩
  rw [hEq]
  refine MeasurableSet.iUnion fun w ↦ ?_
  exact (hf (measurableSet_singleton w)).inter (hH w hs)

private lemma measurable_foldl_argMin {α : Type*} [MeasurableSpace α]
    {G : α → ℕ → ℝ} (hG : ∀ w : ℕ, Measurable (fun y ↦ G y w)) :
    ∀ (L : List ℕ) {init : α → ℕ}, Measurable init →
      Measurable (fun y ↦ L.foldl (fun best w ↦ if G y w < G y best then w else best) (init y))
  | [], _, hinit => hinit
  | w :: ws, init, hinit => by
    simp only [List.foldl_cons]
    refine measurable_foldl_argMin hG ws ?_
    have hGw : Measurable (fun y ↦ G y w) := hG w
    have hGinit : Measurable (fun y ↦ G y (init y)) := measurable_eval_nat hG hinit
    exact Measurable.ite (measurableSet_lt hGw hGinit) measurable_const hinit

/-- Parametric measurability of `argMinIcc`. -/
lemma measurable_argMinIcc {α : Type*} [MeasurableSpace α] (v N : ℕ)
    {G : α → ℕ → ℝ} (hG : ∀ w : ℕ, Measurable (fun y ↦ G y w)) :
    Measurable (fun y ↦ argMinIcc v N (G y)) :=
  measurable_foldl_argMin hG (List.range' (v + 1) (N - v)) measurable_const

private lemma measurable_trellisAlphaRem (N K : ℕ) {d : ℝ → ℝ → ℝ}
    (hd : Measurable (Function.uncurry d)) :
    ∀ (rem v : ℕ), Measurable (fun hHat : Fin K → ℝ ↦ trellisAlphaRem N K d hHat rem v)
  | 0, _ => measurable_const
  | rem + 1, v => by
    dsimp only [trellisAlphaRem]
    split_ifs with hi hv hLast
    · exact hd.comp
        (measurable_const.prodMk (measurable_pi_apply (⟨K - (rem + 1), hi⟩ : Fin K)))
    · have hG : ∀ v' : ℕ, Measurable (fun hHat : Fin K → ℝ ↦
          d (v' : ℝ) (hHat ⟨K - (rem + 1), hi⟩) + trellisAlphaRem N K d hHat rem v') :=
        fun v' ↦ (hd.comp (measurable_const.prodMk
          (measurable_pi_apply (⟨K - (rem + 1), hi⟩ : Fin K)))).add
          (measurable_trellisAlphaRem N K hd rem v')
      exact measurable_eval_nat hG (measurable_argMinIcc v N hG)
    · exact measurable_const
    · exact measurable_const

/-- Measurability of the backward value-to-go function `trellisAlpha N K d · i v` when $d$ is
jointly measurable. -/
lemma measurable_trellisAlpha (N K : ℕ) {d : ℝ → ℝ → ℝ} (hd : Measurable (Function.uncurry d))
    (i v : ℕ) :
    Measurable (fun hHat : Fin K → ℝ ↦ trellisAlpha N K d hHat i v) :=
  measurable_trellisAlphaRem N K hd (K - i) v

/-- Measurability of the trellis backpointer `trellisNext N K d · i v` when $d$ is jointly
measurable. -/
lemma measurable_trellisNext (N K : ℕ) {d : ℝ → ℝ → ℝ} (hd : Measurable (Function.uncurry d))
    (i v : ℕ) :
    Measurable (fun hHat : Fin K → ℝ ↦ trellisNext N K d hHat i v) := by
  dsimp only [trellisNext]
  split_ifs with hi hv hLast
  · exact measurable_const
  · refine measurable_argMinIcc v N fun v' ↦ ?_
    exact (hd.comp (measurable_const.prodMk (measurable_pi_apply (⟨i, hi⟩ : Fin K)))).add
      (measurable_trellisAlpha N K hd (i + 1) v')
  · exact measurable_const
  · exact measurable_const

private lemma measurable_trellisForward (N K : ℕ) {d : ℝ → ℝ → ℝ}
    (hd : Measurable (Function.uncurry d)) :
    ∀ j : ℕ, Measurable (fun hHat : Fin K → ℝ ↦ trellisForward N K d hHat j)
  | 0 => measurable_trellisNext N K hd 0 0
  | j + 1 =>
    measurable_eval_nat (fun v ↦ measurable_trellisNext N K hd (j + 1) v)
      (measurable_trellisForward N K hd j)

/-- Borel measurability of the reconstructed cumulative count map `trellisOptimalCumCount N K d`
when $d : \mathbb{R}^2 \to \mathbb{R}$ is jointly measurable. -/
theorem measurable_trellisOptimalCumCount (N K : ℕ) {d : ℝ → ℝ → ℝ}
    (hd : Measurable (Function.uncurry d)) :
    Measurable (trellisOptimalCumCount N K d) :=
  measurable_pi_iff.mpr fun j ↦ measurable_trellisForward N K hd j.1

/-- Borel measurability of the post-processed consistent CDF map `trellisOptimalCDF N K d`
when $d : \mathbb{R}^2 \to \mathbb{R}$ is jointly measurable. -/
theorem measurable_trellisOptimalCDF (N K : ℕ) {d : ℝ → ℝ → ℝ}
    (hd : Measurable (Function.uncurry d)) :
    Measurable (trellisOptimalCDF N K d) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  have hnat : Measurable (fun hHat : Fin K → ℝ ↦ (trellisOptimalCumCount N K d hHat j : ℝ)) :=
    (measurable_of_countable _).comp (measurable_trellisForward N K hd j.1)
  exact hnat.div_const (N : ℝ)

/-- Post-processing privacy guarantee: if $M : (\mathrm{Fin}\,N \to Z) \to \mathrm{Measure}\,
(\mathrm{Fin}\,K \to \mathbb{R})$ is $\varepsilon$-differentially private and $d : \mathbb{R}^2
\to \mathbb{R}$ is jointly measurable, then pushing $M(x)$ forward through `trellisOptimalCDF N K d`
remains $\varepsilon$-differentially private. -/
theorem trellisOptimalCDF_isDifferentiallyPrivate {Z : Type*} {N K : ℕ}
    {M : (Fin N → Z) → Measure (Fin K → ℝ)} {ε : ℝ} {d : ℝ → ℝ → ℝ}
    (hd : Measurable (Function.uncurry d)) (hM : IsDifferentiallyPrivate M ε 0) :
    IsDifferentiallyPrivate (fun x ↦ (M x).map (trellisOptimalCDF N K d)) ε 0 :=
  hM.map (measurable_trellisOptimalCDF N K hd)

/-- Joint Borel measurability of the coordinatewise $\ell_1$ loss $(x, y) \mapsto |x - y|$. -/
lemma measurable_uncurry_abs_sub :
    Measurable (Function.uncurry (fun x y : ℝ ↦ |x - y|)) :=
  (continuous_fst.sub continuous_snd).abs.measurable

/-- Joint Borel measurability of the coordinatewise squared $\ell_2$ loss
$(x, y) \mapsto (x - y)^2$. -/
lemma measurable_uncurry_sq_sub :
    Measurable (Function.uncurry (fun x y : ℝ ↦ (x - y) ^ 2)) :=
  ((continuous_fst.sub continuous_snd).pow 2).measurable

/-- Post-processing an $\varepsilon$-differentially private CDF mechanism with the optimal
$\ell_1$-consistent trellis solver preserves $\varepsilon$-differential privacy. -/
theorem trellisOptimalCDF_isDifferentiallyPrivate_l1 {Z : Type*} {N K : ℕ}
    {M : (Fin N → Z) → Measure (Fin K → ℝ)} {ε : ℝ}
    (hM : IsDifferentiallyPrivate M ε 0) :
    IsDifferentiallyPrivate
      (fun x ↦ (M x).map (trellisOptimalCDF N K (fun x y : ℝ ↦ |x - y|))) ε 0 :=
  trellisOptimalCDF_isDifferentiallyPrivate measurable_uncurry_abs_sub hM

/-- Post-processing an $\varepsilon$-differentially private CDF mechanism with the optimal
squared-$\ell_2$-consistent trellis solver preserves $\varepsilon$-differential privacy. -/
theorem trellisOptimalCDF_isDifferentiallyPrivate_sqL2 {Z : Type*} {N K : ℕ}
    {M : (Fin N → Z) → Measure (Fin K → ℝ)} {ε : ℝ}
    (hM : IsDifferentiallyPrivate M ε 0) :
    IsDifferentiallyPrivate
      (fun x ↦ (M x).map (trellisOptimalCDF N K (fun x y : ℝ ↦ (x - y) ^ 2))) ε 0 :=
  trellisOptimalCDF_isDifferentiallyPrivate measurable_uncurry_sq_sub hM

end MeasurabilityAndPrivacy

end Papers.arxiv_2409_18573
