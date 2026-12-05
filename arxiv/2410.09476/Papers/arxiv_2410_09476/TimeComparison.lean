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

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2410_09476.LollipopGraph
public import Papers.arxiv_2410_09476.PhaseBounds
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 6.2: Directed Lollipop Digraph and Non-Monotonicity of Classic Moran Time

Formalizes Section 6.2 (*Classic Moran time doesn't have to be monotone*) and the corresponding
non-monotonicity discussion of Lenka Kopfová and Josef Tkadlec, *"Colonization times in Moran
process on graphs"* (`arXiv:2410.09476v1`).

## Main declarations

* `Papers.arxiv_2410_09476.directedLollipopDigraph`, `directedLollipopInitSet`,
  `isLoopless_directedLollipopDigraph`, `isStartingState_directedLollipopDigraph_zero`,
  `isStartingState_directedLollipopInitSet`: directed lollipop digraph `L'_n` on `Fin n` and
  augmented initial mutant set `X = {0} ∪ {√n, ..., n - 1}`.
* `Papers.arxiv_2410_09476.classicHittingTimeFrom_directedLollipopDigraph_prefix`,
  `classicColonizationTime_directedLollipopDigraph_bounds`,
  `isTheta_classicColonizationTime_directedLollipopDigraph`: classic Moran colonization time
  `T_L(L'_n, 0) = Θ(n log n)`.
* `Papers.arxiv_2410_09476.classicColonizationTimeFrom_directedLollipopInitSet`,
  `classicColonizationTimeFrom_directedLollipopInitSet_eq`,
  `isTheta_classicColonizationTimeFrom_directedLollipopInitSet`: exact and asymptotic classic Moran
  colonization time `T_L(L'_n, X) = Θ(n √n)` from the augmented configuration `X`.
* `Papers.arxiv_2410_09476.exists_digraph_classicColonizationTime_not_monotone`: existence of
  loopless digraphs `D_n` and `{v_n} ⊆ X_n` where enlarging the initial mutant set asymptotically
  increases expected classic Moran colonization time from `Θ(n log n)` to `Θ(n √n)`.

## Source correspondence

* Discussion non-monotonicity summary — `arxiv.tex`, lines 457–492.
* Section 6.2, directed lollipop digraph `L'_n`, augmented mutant set
  `X`, and non-monotonicity theorem (`T_L(G_n, v) = Θ(n log n)` while `T_L(G_n, X) = Θ(n √n)`) —
  `arxiv.tex`, lines 1130–1161.

## Formalization Notes

* Section 6.2 proof (`arxiv.tex`, line 1156): evaluates
  `T_L(L'_n, X)` via `∑_{i=2}^{√n} (n - √n + i) = (n - √n)(√n - 1) + √n(√n + 1)/2 - 1`,
  shifting the mutant count by `+1` and exceeding the true sum
  `∑_{k=1}^{√n - 1} (n - √n + k) = (√n - 1)(n - √n) + √n(√n - 1)/2` by `√n - 1` for every square
  `n ≥ 4` (e.g., at `n = 16`, true `42` vs. `45`; witnessed in
  `errata_directedLollipopInitSet_ne_source_formula`). The exact formula is proved in
  `classicColonizationTimeFrom_directedLollipopInitSet_eq`.
-/

public section

namespace Papers.arxiv_2410_09476

open Asymptotics Filter

section LocalHelpers

private lemma two_le_sqrt {n : ℕ} (hn : 4 ≤ n) : 2 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)

private lemma sqrt_lt_self {n : ℕ} (hn : 2 ≤ n) : Nat.sqrt n < n := by
  by_contra! hle; nlinarith [Nat.sqrt_le n]

private lemma sqrt_real_bounds {n : ℕ} (hn : 4 ≤ n) :
    (1 / 2 : ℝ) * Real.sqrt (n : ℝ) ≤ (Nat.sqrt n : ℝ) ∧ (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
  set m := Nat.sqrt n; have hm2 := two_le_sqrt hn
  have hle : (m : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast (by simpa [sq] using Nat.sqrt_le n)
  have hlt : (n : ℝ) ≤ (2 * (m : ℝ)) ^ 2 := by
    exact_mod_cast (by simpa [sq] using (Nat.lt_succ_sqrt n).le.trans (by nlinarith))
  exact ⟨by linarith [Real.sqrt_le_iff.mpr ⟨by positivity, hlt⟩], Real.le_sqrt_of_sq_le hle⟩

private lemma harmonic_cast_nonneg (k : ℕ) : (0 : ℝ) ≤ (harmonic k : ℝ) := by
  exact_mod_cast Finset.sum_nonneg (s := Finset.range k) fun _ _ ↦ by positivity

private lemma isTheta_of_eventually_bounds {f g : ℕ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hfg : ∀ᶠ n in atTop, 0 ≤ g n ∧ c₁ * g n ≤ f n ∧ f n ≤ c₂ * g n) : f =Θ[atTop] g :=
  ⟨IsBigO.of_bound c₂ (hfg.mono fun _ ⟨hgn, hlo, hhi⟩ ↦ by
      rwa [Real.norm_of_nonneg ((mul_nonneg hc₁.le hgn).trans hlo), Real.norm_of_nonneg hgn]),
    IsBigO.of_bound c₁⁻¹ (hfg.mono fun _ ⟨hgn, hlo, _⟩ ↦ by
      rw [Real.norm_of_nonneg hgn, Real.norm_of_nonneg ((mul_nonneg hc₁.le hgn).trans hlo)]
      exact (le_inv_mul_iff₀ hc₁).mpr (by linarith))⟩

private lemma ncard_fin_lt {n k : ℕ} (hk : k ≤ n) : {w : Fin n | w.val < k}.ncard = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show {w : Fin n | w.val < k + 1} = insert ⟨k, hk⟩ {w : Fin n | w.val < k} by
      ext; simp [Fin.ext_iff]; omega,
      Set.ncard_insert_of_notMem (by simp) (Set.toFinite _), ih (by omega)]

private lemma ncard_fin_ge {n k : ℕ} (hk : k ≤ n) : {w : Fin n | k ≤ w.val}.ncard = n - k := by
  have hs := Set.ncard_add_ncard_compl {w : Fin n | w.val < k}
  rw [show ({w : Fin n | w.val < k}ᶜ : Set (Fin n)) = {w : Fin n | k ≤ w.val} by ext; simp,
    ncard_fin_lt hk, Nat.card_fin] at hs; omega

private lemma ncard_fin_ge_ne {n k : ℕ} {u : Fin n} (hku : k ≤ u.val) :
    {w : Fin n | k ≤ w.val ∧ w ≠ u}.ncard = n - k - 1 := by
  have hc := Set.ncard_insert_of_notMem (a := u) (s := {w : Fin n | k ≤ w.val ∧ w ≠ u})
    (by simp) (Set.toFinite _)
  rw [show insert u {w : Fin n | k ≤ w.val ∧ w ≠ u} = {w : Fin n | k ≤ w.val} by
    ext; simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]; grind,
    ncard_fin_ge (hku.trans u.isLt.le)] at hc; omega

private lemma sum_range_add_one (m : ℕ) :
    ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

end LocalHelpers

section DirectedLollipopDigraph

/-- Directed lollipop digraph `L'_n` on `Fin n`, obtained by orienting the path `{0, ..., √n}` from
`i` to `i + 1` (`i < √n`) while keeping all mutual arcs inside the clique `{√n, ..., n - 1}`. -/
def directedLollipopDigraph (n : ℕ) : Digraph (Fin n) where
  Adj i j := (i.val + 1 = j.val ∧ i.val < Nat.sqrt n) ∨
    (Nat.sqrt n ≤ i.val ∧ Nat.sqrt n ≤ j.val ∧ i ≠ j)

/-- Definitional formula for `directedLollipopDigraph`. -/
lemma directedLollipopDigraph_def (n : ℕ) : directedLollipopDigraph n =
    ⟨fun i j ↦ (i.val + 1 = j.val ∧ i.val < Nat.sqrt n) ∨
      (Nat.sqrt n ≤ i.val ∧ Nat.sqrt n ≤ j.val ∧ i ≠ j)⟩ := by rfl

/-- Adjacency characterization in `directedLollipopDigraph n`. -/
@[simp] theorem directedLollipopDigraph_adj {n : ℕ} {i j : Fin n} :
    (directedLollipopDigraph n).Adj i j ↔ (i.val + 1 = j.val ∧ i.val < Nat.sqrt n) ∨
      (Nat.sqrt n ≤ i.val ∧ Nat.sqrt n ≤ j.val ∧ i ≠ j) := by
  conv_lhs => rw [directedLollipopDigraph_def]

/-- Decidable adjacency instance for `directedLollipopDigraph n`. -/
instance instDecidableRelDirectedLollipopDigraphAdj (n : ℕ) :
    DecidableRel (directedLollipopDigraph n).Adj :=
  fun i j ↦ decidable_of_iff _ (directedLollipopDigraph_adj (i := i) (j := j)).symm

/-- `directedLollipopDigraph n` has no self-loops. -/
theorem isLoopless_directedLollipopDigraph (n : ℕ) : (directedLollipopDigraph n).IsLoopless :=
  fun _ hi ↦ by rcases directedLollipopDigraph_adj.mp hi with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega

/-- Augmented initial mutant configuration `X = {0} ∪ {√n, ..., n - 1}` on `directedLollipopDigraph
n`, consisting of endpoint `0` together with every clique vertex. -/
def directedLollipopInitSet (n : ℕ) : Set (Fin n) := {x : Fin n | x.val = 0 ∨ Nat.sqrt n ≤ x.val}

/-- Definitional formula for `directedLollipopInitSet`. -/
lemma directedLollipopInitSet_def (n : ℕ) :
    directedLollipopInitSet n = {x : Fin n | x.val = 0 ∨ Nat.sqrt n ≤ x.val} := by rfl

/-- Membership characterization for `directedLollipopInitSet n`. -/
@[simp] theorem mem_directedLollipopInitSet_iff {n : ℕ} {x : Fin n} :
    x ∈ directedLollipopInitSet n ↔ x.val = 0 ∨ Nat.sqrt n ≤ x.val := by
  rw [directedLollipopInitSet_def, Set.mem_ofPred_eq]

/-- `{0} ⊆ directedLollipopInitSet n` for `0 < n`. -/
theorem singleton_zero_subset_directedLollipopInitSet {n : ℕ} (hn : 0 < n) :
    ({⟨0, hn⟩} : Set (Fin n)) ⊆ directedLollipopInitSet n :=
  Set.singleton_subset_iff.mpr (mem_directedLollipopInitSet_iff.mpr (Or.inl rfl))

/-- `{0}` is a starting state on `directedLollipopDigraph n` (`0 < n`). -/
theorem isStartingState_directedLollipopDigraph_zero {n : ℕ} (hn : 0 < n) :
    IsStartingState (directedLollipopDigraph n) {⟨0, hn⟩} := by
  refine isStartingState_singleton_iff.mpr fun w ↦ ?_
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | hn2
  · subst h1; rw [Subsingleton.elim w ⟨0, hn⟩]
  · have hm_lt := sqrt_lt_self hn2
    have hpath : ∀ k (hk : k ≤ Nat.sqrt n),
        Relation.ReflTransGen (directedLollipopDigraph n).Adj ⟨0, hn⟩
          ⟨k, lt_of_le_of_lt hk hm_lt⟩ := fun k hk ↦ by
      induction k with
      | zero => exact Relation.ReflTransGen.refl
      | succ k ih =>
        exact (ih (by omega)).tail
          (directedLollipopDigraph_adj.mpr (Or.inl ⟨rfl, Nat.lt_of_succ_le hk⟩))
    exact if hwm : w.val ≤ Nat.sqrt n then hpath w.val hwm
      else (hpath (Nat.sqrt n) le_rfl).tail (directedLollipopDigraph_adj.mpr
        (Or.inr ⟨le_rfl, (not_le.mp hwm).le,
          fun h ↦ (not_le.mp hwm).ne (congrArg Fin.val h)⟩))

/-- `directedLollipopInitSet n` is a starting state on `directedLollipopDigraph n` (`0 < n`). -/
theorem isStartingState_directedLollipopInitSet {n : ℕ} (hn : 0 < n) :
    IsStartingState (directedLollipopDigraph n) (directedLollipopInitSet n) :=
  (isStartingState_directedLollipopDigraph_zero hn).mono
    (singleton_zero_subset_directedLollipopInitSet hn)

/-- In `directedLollipopDigraph n` (`2 ≤ n`), every path vertex `u < √n` has out-degree `1`. -/
theorem outDegree_directedLollipopDigraph_of_lt_sqrt {n : ℕ} (hn : 2 ≤ n) {u : Fin n}
    (hum : u.val < Nat.sqrt n) : (directedLollipopDigraph n).outDegree u = 1 := by
  have hm_lt := sqrt_lt_self hn
  rw [Digraph.outDegree_eq_ncard, show (directedLollipopDigraph n).outNeighborSet u =
    {⟨u.val + 1, by omega⟩} by ext; simp [Digraph.mem_outNeighborSet_iff, Fin.ext_iff]; omega,
    Set.ncard_singleton]

/-- In `directedLollipopDigraph n`, every clique vertex `u ≥ √n` has out-degree `n - √n - 1`. -/
theorem outDegree_directedLollipopDigraph_of_sqrt_le {n : ℕ} {u : Fin n}
    (hmu : Nat.sqrt n ≤ u.val) :
    (directedLollipopDigraph n).outDegree u = n - Nat.sqrt n - 1 := by
  have hnb : (directedLollipopDigraph n).outNeighborSet u =
      {w : Fin n | Nat.sqrt n ≤ w.val ∧ w ≠ u} := by
    ext w
    simp only [Digraph.mem_outNeighborSet_iff, directedLollipopDigraph_adj, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim (fun ⟨_, hlt⟩ ↦ (not_lt_of_ge hmu hlt).elim)
      fun ⟨_, hmw, hne⟩ ↦ ⟨hmw, hne.symm⟩, fun ⟨hmw, hne⟩ ↦ Or.inr ⟨hmu, hmw, hne.symm⟩⟩
  rw [Digraph.outDegree_eq_ncard, hnb, ncard_fin_ge_ne hmu]

end DirectedLollipopDigraph

section ClassicMoranNonMonotonicity

/-- Exact expected classic Moran time `(√n)(√n + 1) / 2` from `{0}` on `directedLollipopDigraph n`
(`4 ≤ n`) until `{0, ..., √n}` are colonized. -/
theorem classicHittingTimeFrom_directedLollipopDigraph_prefix {n : ℕ} (hn : 4 ≤ n) :
    classicHittingTimeFrom (directedLollipopDigraph n)
      {Y : Set (Fin n) | ∀ x : Fin n, x.val ≤ Nat.sqrt n → x ∈ Y} {⟨0, by omega⟩} =
      (Nat.sqrt n : ℝ) * ((Nat.sqrt n : ℝ) + 1) / 2 := by
  rw [classicHittingTimeFrom_prefix_eq_sum hn (directedLollipopDigraph n)
    (isStartingState_directedLollipopDigraph_zero (by omega))
    (fun _ hj ↦ directedLollipopDigraph_adj.mpr (Or.inl ⟨rfl, hj⟩))
    (fun u w hu _ hadj ↦ by
      rcases directedLollipopDigraph_adj.mp hadj with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)]
  have hc : ∀ j : Fin (Nat.sqrt n),
      ((directedLollipopDigraph n).outDegree
        ⟨j.val, lt_trans j.isLt (by nlinarith [Nat.sqrt_le n])⟩ : ℝ) = 1 := fun j ↦ by
    rw [outDegree_directedLollipopDigraph_of_lt_sqrt (u := ⟨j.val, _⟩) (by omega) j.isLt,
      Nat.cast_one]
  simp_rw [hc, mul_one, Fin.sum_univ_eq_sum_range (fun j ↦ ((j + 1 : ℕ) : ℝ)), sum_range_add_one]

/-- Two-sided bounds on expected classic Moran colonization time of `directedLollipopDigraph n`
starting from `0` (`4 ≤ n`). -/
theorem classicColonizationTime_directedLollipopDigraph_bounds {n : ℕ} (hn : 4 ≤ n) :
    ((n - Nat.sqrt n - 1 : ℕ) : ℝ) * (harmonic (n - Nat.sqrt n - 1) : ℝ) ≤
        classicColonizationTime (directedLollipopDigraph n) ⟨0, by omega⟩ ∧
      classicColonizationTime (directedLollipopDigraph n) ⟨0, by omega⟩ ≤
        (n : ℝ) + 2 * (n : ℝ) * (harmonic (n - Nat.sqrt n - 1) : ℝ) := by
  have hstart := isStartingState_directedLollipopDigraph_zero (n := n) (by omega)
  refine ⟨classicColonizationTime_ge_of_clique_part hn hstart
    (fun _ _ _ hadj ↦ by rcases directedLollipopDigraph_adj.mp hadj with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
    (fun _ hmu ↦ by rw [outDegree_directedLollipopDigraph_of_sqrt_le hmu]),
    (classicColonizationTime_le_classicHittingTimeFrom_prefix_add hn hstart
      (fun _ _ hmu hmw hne ↦ directedLollipopDigraph_adj.mpr (Or.inr ⟨hmu, hmw, hne⟩))
      (fun _ hmu ↦ by rw [outDegree_directedLollipopDigraph_of_sqrt_le hmu]; omega)).trans ?_⟩
  rw [classicHittingTimeFrom_directedLollipopDigraph_prefix hn]
  linarith [show (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) by exact_mod_cast Nat.sqrt_le n,
    show (Nat.sqrt n : ℝ) ≤ (n : ℝ) by exact_mod_cast (sqrt_lt_self (by omega)).le]

/-- Expected classic Moran colonization time from `{0}` on `directedLollipopDigraph (n + 4)` grows
as `Θ((n + 4) log(n + 4))`. -/
theorem isTheta_classicColonizationTime_directedLollipopDigraph :
    (fun n : ℕ ↦ classicColonizationTime (directedLollipopDigraph (n + 4)) ⟨0, by omega⟩) =Θ[atTop]
      (fun n : ℕ ↦ ((n + 4 : ℕ) : ℝ) * Real.log ((n + 4 : ℕ) : ℝ)) := by
  have hlo : (fun k : ℕ ↦ ((k + 4 - Nat.sqrt (k + 4) - 1 : ℕ) : ℝ) *
      (harmonic (k + 4 - Nat.sqrt (k + 4) - 1) : ℝ)) =O[atTop]
      (fun k : ℕ ↦ classicColonizationTime (directedLollipopDigraph (k + 4)) ⟨0, by omega⟩) :=
    IsBigO.of_bound 1 <| Filter.Eventually.of_forall fun k ↦ by
      have hbd := (classicColonizationTime_directedLollipopDigraph_bounds (n := k + 4) (by omega)).1
      have hnn : 0 ≤ ((k + 4 - Nat.sqrt (k + 4) - 1 : ℕ) : ℝ) *
          (harmonic (k + 4 - Nat.sqrt (k + 4) - 1) : ℝ) :=
        mul_nonneg (by positivity) (harmonic_cast_nonneg _)
      rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (hnn.trans hbd), one_mul]
      exact hbd
  have hhi : (fun k : ℕ ↦ classicColonizationTime (directedLollipopDigraph (k + 4))
      ⟨0, by omega⟩) =O[atTop]
      (fun k : ℕ ↦ 2 * ((k + 4 : ℕ) : ℝ) +
        2 * ((k + 4 : ℕ) : ℝ) * (harmonic (k + 4 - Nat.sqrt (k + 4) - 1) : ℝ)) :=
    IsBigO.of_bound 1 <| Filter.Eventually.of_forall fun k ↦ by
      obtain ⟨h1, h2⟩ :=
        classicColonizationTime_directedLollipopDigraph_bounds (n := k + 4) (by omega)
      have hnn : 0 ≤ classicColonizationTime (directedLollipopDigraph (k + 4)) ⟨0, by omega⟩ :=
        (mul_nonneg (by positivity) (harmonic_cast_nonneg _)).trans h1
      have h2' : classicColonizationTime (directedLollipopDigraph (k + 4)) ⟨0, by omega⟩ ≤
          2 * ((k + 4 : ℕ) : ℝ) +
            2 * ((k + 4 : ℕ) : ℝ) * (harmonic (k + 4 - Nat.sqrt (k + 4) - 1) : ℝ) := by
        linarith [show (0 : ℝ) ≤ ((k + 4 : ℕ) : ℝ) by positivity]
      rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (hnn.trans h2'), one_mul]
      exact h2'
  exact ⟨hhi.trans isBigO_lollipopCliqueUpper,
    isTheta_lollipopCliqueHarmonic.symm.isBigO.trans hlo⟩

/-- Exact expected classic Moran colonization time from `directedLollipopInitSet n` on
`directedLollipopDigraph n` (`4 ≤ n`) as the sum `∑_{k=1}^{√n - 1} (n - √n + k)`. -/
theorem classicColonizationTimeFrom_directedLollipopInitSet {n : ℕ} (hn : 4 ≤ n) :
    classicColonizationTimeFrom (directedLollipopDigraph n) (directedLollipopInitSet n) =
      ∑ k ∈ Finset.Ico 1 (Nat.sqrt n), ((n - Nat.sqrt n + k : ℕ) : ℝ) := by
  set m := Nat.sqrt n
  have hm2 : 2 ≤ m := two_le_sqrt hn
  have hm_lt : m < n := sqrt_lt_self (by omega)
  let D := directedLollipopDigraph n
  let H : Set (Fin n) → ℝ := classicHittingTimeFrom D {Set.univ}
  let Y : ℕ → Set (Fin n) := fun j ↦ {x : Fin n | x.val ≤ j ∨ m ≤ x.val}
  have hY0 : Y 0 = directedLollipopInitSet n := by ext; simp [Y, m]
  have hY_card : ∀ j < m - 1, (Y j).ncard = n - m + (1 + j) := fun j hj ↦ by
    have hdisj : Disjoint {x : Fin n | x.val < j + 1} {x : Fin n | m ≤ x.val} :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by simp at hx1 hx2; omega
    rw [show Y j = {x : Fin n | x.val < j + 1} ∪ {x : Fin n | m ≤ x.val} by ext; simp [Y],
      Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      ncard_fin_lt (by omega), ncard_fin_ge hm_lt.le]; omega
  let cost : ℕ → ℝ := fun j ↦ ((n - m + (1 + j) : ℕ) : ℝ)
  have hstep : ∀ j < m - 1, H (Y j) - H (Y (j + 1)) = cost j := fun j hj ↦ by
    let uj : Fin n := ⟨j, by omega⟩
    let wj : Fin n := ⟨j + 1, by omega⟩
    have huY : uj ∈ Y j := by simp [Y, uj]
    have hwY_not : wj ∉ Y j := by simp only [Y, wj, Set.mem_ofPred_eq]; omega
    have huw : D.Adj uj wj := directedLollipopDigraph_adj.mpr (Or.inl ⟨rfl, by dsimp [uj]; omega⟩)
    have huniq : ∀ u ∈ Y j, ∀ w ∉ Y j, D.Adj u w → u = uj ∧ w = wj := fun u hu w hw hadj ↦ by
      simp only [Y, Set.mem_ofPred_eq, not_or, not_le] at hu hw
      rcases directedLollipopDigraph_adj.mp hadj with ⟨_, _⟩ | ⟨_, _⟩
      · exact ⟨Fin.ext (by dsimp only [uj]; omega), Fin.ext (by dsimp only [wj]; omega)⟩
      · omega
    have hexp_other : ∀ w : Fin n, w ≠ wj → classicExpandProb D (Y j) w = 0 := fun w hne ↦ by
      by_cases hwY : w ∈ Y j
      · exact classicExpandProb_of_mem hwY
      · rw [classicExpandProb_of_notMem hwY, inMutantWeight_def, Finset.sum_eq_zero fun u _ ↦
          Set.indicator_of_notMem (fun h : u ∈ Y j ∧ D.Adj u w ↦ hne (huniq u h.1 w hwY h.2).2) _,
          mul_zero]
    have hin : inMutantWeight D (Y j) wj = 1 := by
      rw [inMutantWeight_def, Finset.sum_eq_single uj
        (fun u _ hne ↦ Set.indicator_of_notMem
          (fun h : u ∈ Y j ∧ D.Adj u wj ↦ hne (huniq u h.1 wj hwY_not h.2).1) _)
        fun h ↦ (h (Finset.mem_univ _)).elim,
        Set.indicator_of_mem (show uj ∈ {u | u ∈ Y j ∧ D.Adj u wj} from ⟨huY, huw⟩),
        outDegree_directedLollipopDigraph_of_lt_sqrt (by omega) (by dsimp only [uj]; omega)]
      norm_num
    have hc_pos : 0 < cost j := by dsimp only [cost]; positivity
    have hexp_wj : classicExpandProb D (Y j) wj = (cost j)⁻¹ := by
      rw [classicExpandProb_of_notMem hwY_not, hY_card j hj, hin, mul_one]
    have hjmp : classicGainProb D (Y j) * H (Y j) =
        1 + ∑ w : Fin n, classicExpandProb D (Y j) w * H (insert w (Y j)) :=
      classicHittingTimeFrom_jump_eq rfl
        ((isStartingState_directedLollipopDigraph_zero (by omega)).mono
          (Set.singleton_subset_iff.mpr (by simp [Y])))
        fun hYB ↦ hwY_not ((Set.mem_singleton_iff.mp hYB) ▸ trivial)
    have hins : insert wj (Y j) = Y (j + 1) := by
      ext; simp only [Y, wj, Set.mem_insert_iff, Set.mem_ofPred_eq, Fin.ext_iff]; omega
    rw [classicGainProb_def, Finset.sum_eq_single wj (fun w _ ↦ hexp_other w)
      (fun h ↦ (h (Finset.mem_univ _)).elim), Finset.sum_eq_single wj
      (fun w _ hne ↦ by simp [hexp_other w hne]) (fun h ↦ (h (Finset.mem_univ _)).elim),
      hins, hexp_wj] at hjmp
    exact mul_left_cancel₀ (inv_ne_zero hc_pos.ne')
      (by linarith [inv_mul_cancel₀ hc_pos.ne'])
  have htel : ∀ r ≤ m - 1, H (Y 0) - H (Y r) = ∑ j ∈ Finset.range r, cost j := fun r hr ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hr), ← hstep r (Nat.lt_of_succ_le hr)]
      ring
  have hzero : H (Y (m - 1)) = 0 := classicHittingTimeFrom_eq_zero_of_mem
    (Set.mem_singleton_iff.mpr
      (Set.eq_univ_of_forall fun x ↦ (le_or_gt x.val (m - 1)).imp_right fun _ ↦ by omega))
  have hK := htel (m - 1) le_rfl
  rw [classicColonizationTimeFrom_eq_classicHittingTimeFrom, ← hY0]
  rw [hzero, sub_zero] at hK
  exact hK.trans (Finset.sum_Ico_eq_sum_range (fun k ↦ ((n - m + k : ℕ) : ℝ)) 1 m).symm

/-- Closed-form polynomial evaluation of `classicColonizationTimeFrom (directedLollipopDigraph n)
(directedLollipopInitSet n)` (`4 ≤ n`). -/
theorem classicColonizationTimeFrom_directedLollipopInitSet_eq {n : ℕ} (hn : 4 ≤ n) :
    classicColonizationTimeFrom (directedLollipopDigraph n) (directedLollipopInitSet n) =
      ((Nat.sqrt n - 1 : ℕ) : ℝ) * ((n - Nat.sqrt n : ℕ) : ℝ) +
        (Nat.sqrt n : ℝ) * ((Nat.sqrt n : ℝ) - 1) / 2 := by
  set m := Nat.sqrt n; have hm2 := two_le_sqrt hn
  rw [classicColonizationTimeFrom_directedLollipopInitSet hn, Finset.sum_Ico_eq_sum_range]
  have hcast : ∑ j ∈ Finset.range (m - 1), ((n - m + (1 + j) : ℕ) : ℝ) =
      (∑ _j ∈ Finset.range (m - 1), ((n - m : ℕ) : ℝ)) +
        ∑ j ∈ Finset.range (m - 1), ((j + 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  rw [hcast, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_range_add_one (m - 1),
    Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring

/-- Expected classic Moran colonization time from `directedLollipopInitSet (n + 4)` on
`directedLollipopDigraph (n + 4)` grows as `Θ((n + 4) √(n + 4))`
(Theorem 12, `arxiv.tex:L1137-1139`). -/
theorem isTheta_classicColonizationTimeFrom_directedLollipopInitSet :
    (fun n : ℕ ↦ classicColonizationTimeFrom (directedLollipopDigraph (n + 4))
      (directedLollipopInitSet (n + 4))) =Θ[atTop]
      (fun n : ℕ ↦ ((n + 4 : ℕ) : ℝ) * Real.sqrt ((n + 4 : ℕ) : ℝ)) := by
  refine isTheta_of_eventually_bounds (c₁ := 9 / 32) (c₂ := 3 / 2) (by norm_num) ?_
  filter_upwards [eventually_ge_atTop 12] with k hk
  set N := k + 4; set m := Nat.sqrt N; set s := Real.sqrt (N : ℝ)
  have hN4 : 4 ≤ N := by omega
  have hs4 : 4 ≤ s := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast (by omega : 16 ≤ N))
  have hsq : s ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
  have hm4_nat : 4 ≤ m := Nat.le_sqrt.mpr (by omega)
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4_nat
  obtain ⟨hm_lo, hm_s⟩ := sqrt_real_bounds hN4
  rw [classicColonizationTimeFrom_directedLollipopInitSet_eq hN4,
    Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one,
    Nat.cast_sub (R := ℝ) (sqrt_lt_self (by omega)).le]
  have hm_le_N : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (sqrt_lt_self (by omega)).le
  exact ⟨by positivity, by nlinarith, by nlinarith⟩

/-- Loopless digraphs `D_n` (`n = k + 4`) with starting vertices `v_n` and supersets `{v_n} ⊆ X_n`
whose expected classic Moran colonization time grows as `Θ(n log n)` from `{v_n}` whereas it grows
as `Θ(n √n)` from the larger initial configuration `X_n` (Theorem 12, `arxiv.tex:L1137-1139`). -/
theorem exists_digraph_classicColonizationTime_not_monotone :
    ∃ (D : ∀ k : ℕ, Digraph (Fin (k + 4))) (v : ∀ k : ℕ, Fin (k + 4))
        (X : ∀ k : ℕ, Set (Fin (k + 4))),
      (∀ k : ℕ, (D k).IsLoopless ∧ IsStartingState (D k) {v k} ∧ {v k} ⊆ X k) ∧
        ((fun k : ℕ ↦ classicColonizationTime (D k) (v k)) =Θ[atTop]
          (fun k : ℕ ↦ ((k + 4 : ℕ) : ℝ) * Real.log ((k + 4 : ℕ) : ℝ))) ∧
        ((fun k : ℕ ↦ classicColonizationTimeFrom (D k) (X k)) =Θ[atTop]
          (fun k : ℕ ↦ ((k + 4 : ℕ) : ℝ) * Real.sqrt ((k + 4 : ℕ) : ℝ))) :=
  ⟨fun k ↦ directedLollipopDigraph (k + 4), fun _ ↦ ⟨0, by omega⟩,
    fun k ↦ directedLollipopInitSet (k + 4),
    fun _ ↦ ⟨isLoopless_directedLollipopDigraph _,
      isStartingState_directedLollipopDigraph_zero (by omega),
      singleton_zero_subset_directedLollipopInitSet (by omega)⟩,
    isTheta_classicColonizationTime_directedLollipopDigraph,
    isTheta_classicColonizationTimeFrom_directedLollipopInitSet⟩

/-- Witness on `L'_{16}` (`√16 = 4`) for `arxiv.tex:L1156` (proof of Theorem 12,
`arxiv.tex:L1137-1139`) that `T_L(L'_{16}, X) = 13 + 14 + 15 = 42`, strictly smaller than the
`+1`-shifted sum `∑_{i=2}^4 (12 + i) = 45` written in the source proof. -/
theorem errata_directedLollipopInitSet_ne_source_formula :
    let n : ℕ := 16
    classicColonizationTimeFrom (directedLollipopDigraph n) (directedLollipopInitSet n) = 42 ∧
      ((n : ℝ) - (Nat.sqrt n : ℝ)) * ((Nat.sqrt n : ℝ) - 1) +
        (Nat.sqrt n : ℝ) * ((Nat.sqrt n : ℝ) + 1) / 2 - 1 = 45 ∧
      classicColonizationTimeFrom (directedLollipopDigraph n) (directedLollipopInitSet n) ≠
        ((n : ℝ) - (Nat.sqrt n : ℝ)) * ((Nat.sqrt n : ℝ) - 1) +
          (Nat.sqrt n : ℝ) * ((Nat.sqrt n : ℝ) + 1) / 2 - 1 := by
  intro n
  have h16 := classicColonizationTimeFrom_directedLollipopInitSet_eq (n := 16) (by decide)
  have hsqrt : Nat.sqrt 16 = 4 := by
    have hlo : 4 ≤ Nat.sqrt 16 := Nat.le_sqrt.mpr (by decide)
    have hsq := Nat.sqrt_le 16
    nlinarith
  dsimp only [n]
  rw [hsqrt] at h16 ⊢
  norm_num at h16 ⊢
  exact ⟨h16, by linarith⟩

end ClassicMoranNonMonotonicity

end Papers.arxiv_2410_09476
