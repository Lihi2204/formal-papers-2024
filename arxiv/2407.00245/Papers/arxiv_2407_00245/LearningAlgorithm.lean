module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Piotrovskaya, Leo Lobski, Fabio
   Zanasi, "Learning Closed Signal Flow Graphs", arXiv:2407.00245,
   https://arxiv.org/abs/2407.00245. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2407_00245.CompanionCSFG

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The cSFG Learning Algorithm, Correctness, and Complexity

Formalizes Section 3 (`main.tex:136-260`) and Section 4 (`main.tex:261-280`) of *Learning Closed
Signal Flow Graphs* (`arXiv:2407.00245`): observation tables, row and last-row functions,
closedness, coefficient function `cs`, Algorithm 1,
correctness, termination and complexity bounds (`|S|, |E| ≤ n`,
`O(n)` membership and equivalence queries, `O(n⁴)` Gaussian-elimination work), and the
exponential-doubling refinement (Remark `\label{compimrp}`, `O(log n)` queries and
`O(n³ log n)` work).

## Main definitions

* `Papers.arxiv_2407_00245.ObservationTable`, `rowFn`, `lastRowFn`: observation table `(S, E)`,
  row function `row`, and last-row function `srow` (`main.tex:137-141`).
* `Papers.arxiv_2407_00245.ObservationTable.IsClosed` and `coeffFn`: closedness
  (`\label{closedness}`, `main.tex:143-146`) and coefficient function `cs` (`main.tex:150-152`).
* `Papers.arxiv_2407_00245.IsRegInitSol`: the `i × i` linear system for initial register values
  in Theorem `thm:correctness` (`main.tex:257`).
* `Papers.arxiv_2407_00245.CoeffSolver`, `RegInitSolver`, `LearnOutput`: oracle interfaces and
  operational trace output for Algorithm 1.
* `Papers.arxiv_2407_00245.learnCSFG` and `learnCSFGExp`: Algorithm 1 (`main.tex:197-221`) and
  its exponential-doubling variant (Remark `compimrp`, `main.tex:274-276`).

## Main results

* `algorithm_correctness`: Theorem (`\label{thm:correctness}`, `main.tex:228-230`): for every
  rational stream `σ` and any valid coefficient and register solvers, Algorithm 1 terminates and
  outputs a cSFG (and companion WSA) computing `σ`.
* `learnCSFG_complexity_bounds`: Section 4 (`main.tex:261-272`) bounds for any nonzero rational
  stream of order `n = rationalOrder σ`: `|S| = |E| = n`, `csCalls = n`, `eqQueries ≤ n`,
  `maxMemIdx = 2n - 1 < 2n`, and `gaussWork ≤ n⁴`.
* `zero_stream_table_size_gt_order`: boundary note for `σ = 0` (`rationalOrder 0 = 0 < 1 = |S|`).
* `algorithmExp_correctness` and `learnCSFGExp_complexity_bounds`: Remark (`\label{compimrp}`,
  `main.tex:274-276`): correctness and `O(log n)` query / `O(n³ log n)` work bounds for
  exponential doubling.
* `fibonacci_learning_witness` and `delayedImpulse_learning_witness`: concrete non-degenerate
  witnesses over `ℚ` exercising every branch of Algorithm 1.
-/

public section

namespace Papers.arxiv_2407_00245

universe u

section ObservationTables

/-- An observation table `(S, E)` consists of two finite subsets of `ℕ` (`main.tex:137`). -/
@[ext]
structure ObservationTable where
  /-- Prefix index set `S`. -/
  S : Finset ℕ
  /-- Suffix index set `E`. -/
  E : Finset ℕ

/-- The square prefix observation table `S = E = {0, ..., i - 1}` maintained by Algorithm 1
(`main.tex:156-158`). -/
def prefixTable (i : ℕ) : ObservationTable where
  S := Finset.range i
  E := Finset.range i

theorem prefixTable_S_card (i : ℕ) : (prefixTable i).S.card = i := by
  simp [prefixTable]

theorem prefixTable_E_card (i : ℕ) : (prefixTable i).E.card = i := by
  simp [prefixTable]

theorem prefixTable_nonempty {i : ℕ} (hi : 0 < i) : (prefixTable i).S.Nonempty := by
  refine ⟨0, ?_⟩
  simp [prefixTable, hi]

theorem prefixTable_max' {i : ℕ} (hi : 0 < i) :
    (prefixTable i).S.max' (prefixTable_nonempty hi) = i - 1 := by
  apply le_antisymm
  · rw [Finset.max'_le_iff]
    intro x hx
    simp only [prefixTable, Finset.mem_range] at hx
    omega
  · apply Finset.le_max'
    simp only [prefixTable, Finset.mem_range]
    omega

variable {k : Type u} [Field k]

/-- The row function `row : S → k^E`, `row v e = σ (v + e)` (`main.tex:139-141`). -/
def rowFn (σ : ℕ → k) (T : ObservationTable) (v : T.S) (e : T.E) : k :=
  σ (v.1 + e.1)

/-- The last-row function `srow : E → k`, `srow e = σ (max(S) + e + 1)` (`main.tex:139-141`). -/
def lastRowFn (σ : ℕ → k) (T : ObservationTable) (hS : T.S.Nonempty) (e : T.E) : k :=
  σ (T.S.max' hS + e.1 + 1)

/-- **Definition (`\label{closedness}`, `main.tex:143-146`)**: an observation table `(S, E)` is
closed if there exist constants `c : S → k` such that `srow = ∑ s ∈ S, c s • row s`. -/
def ObservationTable.IsClosed (σ : ℕ → k) (T : ObservationTable) (hS : T.S.Nonempty) : Prop :=
  ∃ c : T.S → k, ∀ e : T.E, lastRowFn σ T hS e = ∑ s : T.S, c s * rowFn σ T s e

/-- **Definition (Coefficient function, `main.tex:150-152`)**: returns `some c` solving
`srow = ∑ s, c s • row s` if `(S, E)` is closed, and `none` (`⊥`) otherwise. -/
noncomputable def coeffFn (σ : ℕ → k) (T : ObservationTable) (hS : T.S.Nonempty) :
    Option (T.S → k) := by
  classical
  exact if h : T.IsClosed σ hS then some h.choose else none

theorem coeffFn_eq_none_iff {σ : ℕ → k} {T : ObservationTable} {hS : T.S.Nonempty} :
    coeffFn σ T hS = none ↔ ¬ T.IsClosed σ hS := by
  classical
  unfold coeffFn
  split_ifs with h <;> simp [h]

theorem coeffFn_isSome_iff {σ : ℕ → k} {T : ObservationTable} {hS : T.S.Nonempty} :
    (coeffFn σ T hS).isSome ↔ T.IsClosed σ hS := by
  classical
  unfold coeffFn
  split_ifs with h <;> simp [h]

theorem coeffFn_spec {σ : ℕ → k} {T : ObservationTable} {hS : T.S.Nonempty} {c : T.S → k}
    (hc : coeffFn σ T hS = some c) :
    ∀ e : T.E, lastRowFn σ T hS e = ∑ s : T.S, c s * rowFn σ T s e := by
  classical
  unfold coeffFn at hc
  split_ifs at hc with h
  have hEq : h.choose = c := Option.some.inj hc
  subst hEq
  exact h.choose_spec

/-- Equivalence between `Fin i` and the subtype `(prefixTable i).S`. -/
@[expose]
def finEquivPrefixS (i : ℕ) : Fin i ≃ (prefixTable i).S where
  toFun s := ⟨s.1, by simp [prefixTable, s.2]⟩
  invFun s := ⟨s.1, by have hs := s.2; simp only [prefixTable, Finset.mem_range] at hs; exact hs⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Characterization of closedness for the square prefix table `(range i, range i)`. -/
theorem prefixTable_isClosed_iff {σ : ℕ → k} {i : ℕ} (hi : 0 < i) :
    (prefixTable i).IsClosed σ (prefixTable_nonempty hi) ↔
      ∃ c : Fin i → k, ∀ e : Fin i, σ (i + e.1) = ∑ s : Fin i, c s * σ (s.1 + e.1) := by
  have hmax : (prefixTable i).S.max' (prefixTable_nonempty hi) + 1 = i := by
    rw [prefixTable_max' hi]
    omega
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun s ↦ c (finEquivPrefixS i s), fun e ↦ ?_⟩
    have he := hc (finEquivPrefixS i e)
    simp only [lastRowFn, rowFn, finEquivPrefixS, Equiv.coe_fn_mk] at he
    have hidx : (prefixTable i).S.max' (prefixTable_nonempty hi) + e.1 + 1 = i + e.1 := by omega
    rw [hidx] at he
    rw [he]
    symm
    exact Fintype.sum_equiv (finEquivPrefixS i) _ _ fun _ ↦ rfl
  · rintro ⟨c, hc⟩
    refine ⟨fun s ↦ c ((finEquivPrefixS i).symm s), fun e ↦ ?_⟩
    have he := hc ((finEquivPrefixS i).symm e)
    simp only [lastRowFn, rowFn]
    have hidx : (prefixTable i).S.max' (prefixTable_nonempty hi) + e.1 + 1 =
        i + ((finEquivPrefixS i).symm e).1 := by
      change (prefixTable i).S.max' (prefixTable_nonempty hi) + e.1 + 1 = i + e.1
      omega
    rw [hidx, he]
    exact Fintype.sum_equiv (finEquivPrefixS i) _ _ fun s ↦ by
      simp [finEquivPrefixS]

/-- For every rational stream `σ`, the prefix table `(range i, range i)` is closed whenever
`i ≥ max (rationalOrder σ) 1`. -/
theorem prefixTable_isClosed_of_ge {σ : ℕ → k} (hσ : IsRationalStream σ) {i : ℕ}
    (hi : max (rationalOrder σ) 1 ≤ i) :
    (prefixTable i).IsClosed σ (prefixTable_nonempty (by omega)) := by
  have hpos : 0 < i := by omega
  have hni : rationalOrder σ ≤ i := le_trans (le_max_left _ _) hi
  rw [prefixTable_isClosed_iff hpos]
  rcases (rationalOrder_spec hσ).2.2 with ⟨c₀, hc₀, _⟩
  let c : Fin i → k := fun s ↦
    if hs : i - rationalOrder σ ≤ s.1 then c₀ ⟨s.1 - (i - rationalOrder σ), by omega⟩ else 0
  refine ⟨c, fun e ↦ ?_⟩
  have hval := congrFun hc₀ (i - rationalOrder σ + e.1)
  rw [Finset.sum_apply] at hval
  simp only [iterDeriv_apply, Pi.smul_apply, smul_eq_mul] at hval
  have hidx : rationalOrder σ + (i - rationalOrder σ + e.1) = i + e.1 := by omega
  rw [hidx] at hval
  rw [hval]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun s : Fin i ↦ i - rationalOrder σ ≤ s.1)]
  have hzero : ∑ s ∈ Finset.univ.filter (fun s : Fin i ↦ ¬ i - rationalOrder σ ≤ s.1),
      c s * σ (s.1 + e.1) = 0 :=
    Finset.sum_eq_zero fun s hs ↦ by
      rw [Finset.mem_filter] at hs
      simp only [c, hs.2, ↓reduceDIte, zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun s hs ↦ ⟨s.1 - (i - rationalOrder σ), by
      have h1 := (Finset.mem_filter.mp hs).2
      have h2 := s.2
      omega⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro s₁ hs₁ s₂ hs₂ h
    have h1 := (Finset.mem_filter.mp hs₁).2
    have h2 := (Finset.mem_filter.mp hs₂).2
    have hv := congrArg Fin.val h
    dsimp only at hv
    exact Fin.ext (by omega)
  · intro j _
    refine ⟨⟨i - rationalOrder σ + j.1, by have hj := j.2; omega⟩, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
    · ext
      dsimp only
      omega
  · intro s hs
    have h1 : i - rationalOrder σ ≤ s.1 := (Finset.mem_filter.mp hs).2
    simp only [c, h1, ↓reduceDIte]
    congr 2
    omega

/-- Uniqueness of the closedness coefficients at `i = rationalOrder σ` for any rational `σ`. -/
theorem prefixTable_coeff_unique_at_order {σ : ℕ → k} (hσ : IsRationalStream σ)
    {c₁ c₂ : Fin (rationalOrder σ) → k}
    (h1 : ∀ e : Fin (rationalOrder σ),
      σ (rationalOrder σ + e.1) = ∑ s : Fin (rationalOrder σ), c₁ s * σ (s.1 + e.1))
    (h2 : ∀ e : Fin (rationalOrder σ),
      σ (rationalOrder σ + e.1) = ∑ s : Fin (rationalOrder σ), c₂ s * σ (s.1 + e.1)) :
    c₁ = c₂ := by
  have hli := (rationalOrder_spec hσ).2.1
  rw [Fintype.linearIndependent_iff] at hli
  have hdiff : ∑ s : Fin (rationalOrder σ),
      (c₁ s - c₂ s) • (fun e : Fin (rationalOrder σ) ↦ σ (s.1 + e.1)) = 0 := by
    funext e
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib,
      ← h1 e, ← h2 e, sub_self]
  funext s
  exact sub_eq_zero.mp (hli (fun s ↦ c₁ s - c₂ s) hdiff s)

/-- The `i × i` linear system from Theorem `thm:correctness` (`main.tex:257`) determining initial
register values `r : Fin i → k` so that `∑ j, σ j * τʲ` agrees with `σ` on `{0, ..., i - 1}`. -/
def IsRegInitSol (σ : ℕ → k) (i : ℕ) (hi : 0 < i) (coeffs r : Fin i → k) : Prop :=
  ∀ e : Fin i, ∑ j : Fin i, σ j.1 * companionRegStream i hi coeffs r j e.1 = σ e.1

/-- Whenever `coeffs` closes `(range i, range i)`, the canonical vector `(1, 0, ..., 0)` always
solves the register linear system `IsRegInitSol`. -/
theorem isRegInitSol_canonical {σ : ℕ → k} {i : ℕ} (hi : 0 < i) (coeffs : Fin i → k) :
    IsRegInitSol σ i hi coeffs (canonicalRegInit i) := by
  intro e
  rw [companionRegStream_output_eq_wsa]
  have hterm : ∀ j : Fin i,
      canonicalRegInit (k := k) i j *
        (companionWSA i (fun s ↦ σ s.1) coeffs).stream j e.1 =
      if j = ⟨0, hi⟩ then (companionWSA i (fun s ↦ σ s.1) coeffs).stream j e.1 else 0 := by
    intro j
    by_cases hj : j = ⟨0, hi⟩
    · subst hj
      rw [canonicalRegInit_zero, one_mul]
      simp
    · have hne : j.1 ≠ 0 := fun hv ↦ hj (Fin.ext hv)
      rw [canonicalRegInit_ne_zero i hne, zero_mul]
      simp [hj]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  exact companionWSA_stream_lt (fun s : Fin i ↦ σ s.1) coeffs e

/-- At `i = rationalOrder σ` for nonzero rational `σ`, `canonicalRegInit i = (1, 0, ..., 0)` is the
unique solution to the register linear system `IsRegInitSol` (`main.tex:257`). -/
theorem isRegInitSol_unique_at_order {σ : ℕ → k} (hσ : IsRationalStream σ) (hne : σ ≠ 0)
    {coeffs r : Fin (rationalOrder σ) → k}
    (hclosed : ∀ e : Fin (rationalOrder σ),
      σ (rationalOrder σ + e.1) = ∑ s : Fin (rationalOrder σ), coeffs s * σ (s.1 + e.1))
    (hr : IsRegInitSol σ (rationalOrder σ) ((one_le_rationalOrder_iff hσ).mpr hne) coeffs r) :
    r = canonicalRegInit (rationalOrder σ) := by
  have hi : 0 < rationalOrder σ := (one_le_rationalOrder_iff hσ).mpr hne
  have hli := (rationalOrder_spec hσ).2.1
  rw [Fintype.linearIndependent_iff] at hli
  have hcan := isRegInitSol_canonical (σ := σ) hi coeffs
  have hdiff : ∑ j : Fin (rationalOrder σ),
      (r j - canonicalRegInit (rationalOrder σ) j) •
        (fun e : Fin (rationalOrder σ) ↦ σ (j.1 + e.1)) = 0 := by
    funext e
    have hre := hr e
    have hce := hcan e
    rw [companionRegStream_output_eq_wsa] at hre hce
    have hpref : ∀ j : Fin (rationalOrder σ),
        (companionWSA (rationalOrder σ) (fun s ↦ σ s.1) coeffs).stream j e.1 = σ (j.1 + e.1) :=
      fun j ↦ companionWSA_stream_prefix_of_closed hclosed e.1 e.2 j
    simp only [hpref] at hre hce
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib,
      hre, hce, sub_self]
  funext j
  exact sub_eq_zero.mp (hli (fun j ↦ r j - canonicalRegInit (rationalOrder σ) j) hdiff j)

/-- For any rational `σ` and any `i ≥ max (rationalOrder σ) 1`, every closed-table coefficient
vector `coeffs` and every solution `r` of `IsRegInitSol` yields a `companionWSA` and
`hypothesisCSFG` computing `σ` (`main.tex:232-259`). -/
theorem hypothesis_computes_stream_of_ge_order {σ : ℕ → k} (hσ : IsRationalStream σ) {i : ℕ}
    (hi : max (rationalOrder σ) 1 ≤ i) {coeffs r : Fin i → k}
    (hclosed : ∀ e : Fin i, σ (i + e.1) = ∑ s : Fin i, coeffs s * σ (s.1 + e.1))
    (hr : IsRegInitSol σ i (by omega) coeffs r) :
    (companionWSA i (fun s ↦ σ s.1) coeffs).stream ⟨0, by omega⟩ = σ ∧
    (hypothesisCSFG i (by omega) (fun s ↦ σ s.1) coeffs r).stream = σ := by
  have hpos : 0 < i := by omega
  have hni : rationalOrder σ ≤ i := le_trans (le_max_left _ _) hi
  have hrec : iterDeriv σ i = ∑ s : Fin i, coeffs s • iterDeriv σ s.1 :=
    iterDeriv_eq_of_prefix_match hσ hni hclosed
  have hwsa_all : ∀ (m : ℕ) (s : Fin i),
      (companionWSA i (fun j ↦ σ j.1) coeffs).stream s m = σ (s.1 + m) :=
    companionWSA_stream_eq_of_recurrence hrec
  refine ⟨?_, ?_⟩
  · funext m
    simpa using hwsa_all m ⟨0, hpos⟩
  · have hmatch : ∀ e : Fin i, ∑ j : Fin i, r j * σ (j.1 + e.1) = σ e.1 := by
      intro e
      have hre := hr e
      rw [companionRegStream_output_eq_wsa] at hre
      simpa [hwsa_all e.1] using hre
    have hsum_all := sum_smul_iterDeriv_eq_of_prefix_match hσ hni hmatch
    funext m
    rw [hypothesisCSFG_stream_eq_wsa]
    have hval := congrFun hsum_all m
    rw [Finset.sum_apply] at hval
    simp only [Pi.smul_apply, smul_eq_mul, iterDeriv_apply] at hval
    simpa [hwsa_all m] using hval

/-- Below `rationalOrder σ`, no `i`-register hypothesis cSFG and no `i`-state companion WSA can
compute `σ`. -/
theorem hypothesis_ne_stream_of_lt_order {σ : ℕ → k} {i : ℕ} (hi : 0 < i)
    (hlt : i < rationalOrder σ) (vals coeffs r : Fin i → k) :
    (hypothesisCSFG i hi vals coeffs r).stream ≠ σ ∧
    (companionWSA i vals coeffs).stream ⟨0, hi⟩ ≠ σ := by
  constructor
  · intro heq
    have hle := (hypothesisCSFG i hi vals coeffs r).rationalOrder_le_numRegisters
    rw [heq, hypothesisCSFG_numRegisters] at hle
    omega
  · intro heq
    have hle := rationalOrder_le_card_of_wsa (companionWSA i vals coeffs) ⟨0, hi⟩
    rw [heq, Fintype.card_fin] at hle
    omega

end ObservationTables

/-- Output and exact execution-cost telemetry of the cSFG learning algorithm (`main.tex:197-221`,
Section 4). -/
structure LearnOutput (k : Type u) where
  /-- Final table size `i = |S| = |E|` (and register count of the learned cSFG). -/
  finalSize : ℕ
  /-- Positivity of `finalSize`. -/
  finalSize_pos : 0 < finalSize
  /-- Learned feedback coefficients `c₀, ..., cᵢ₋₁`. -/
  coeffs : Fin finalSize → k
  /-- Learned initial register values `r₀, ..., rᵢ₋₁`. -/
  regInit : Fin finalSize → k
  /-- Corresponding `i`-state companion WSA (`main.tex:172-194`). -/
  wsa : WSA k (Fin finalSize)
  /-- Returned `i`-register closed signal flow graph (`main.tex:158-168, 218`). -/
  csfg : ClosedSFG k (HypCSFGV finalSize) (HypCSFGE finalSize)
  /-- Exact number of calls to the coefficient function `cs`. -/
  csCalls : ℕ
  /-- Exact number of equivalence queries `EQ(cSFG)` (main loop iterations). -/
  eqQueries : ℕ
  /-- Maximum stream index accessed in any observation table during execution. -/
  maxMemIdx : ℕ
  /-- Total cubic Gaussian-elimination work `∑ m³` across all `cs` calls (`main.tex:266`). -/
  gaussWork : ℕ

section LearningAlgorithm

variable {k : Type u} [Field k]

/-- Valid coefficient-function oracle for `σ` (`main.tex:150-152`): returns `some c` solving
closedness of `(range i, range i)` when closed, and `none` (`⊥`) otherwise. -/
structure CoeffSolver (σ : ℕ → k) where
  /-- Returns closedness coefficients for `prefixTable i`, or `none` if not closed. -/
  solve : (i : ℕ) → 0 < i → Option (Fin i → k)
  /-- Returns `none` iff the table is not closed. -/
  eq_none_iff : ∀ (i : ℕ) (hi : 0 < i),
    solve i hi = none ↔ ¬ (prefixTable i).IsClosed σ (prefixTable_nonempty hi)
  /-- Any returned coefficient vector satisfies the closedness equations. -/
  spec : ∀ (i : ℕ) (hi : 0 < i) (c : Fin i → k),
    solve i hi = some c → ∀ e : Fin i, σ (i + e.1) = ∑ s : Fin i, c s * σ (s.1 + e.1)

/-- Canonical `CoeffSolver` built directly from `coeffFn`. -/
noncomputable def canonicalCoeffSolver (σ : ℕ → k) : CoeffSolver σ where
  solve i hi := (coeffFn σ (prefixTable i) (prefixTable_nonempty hi)).map
    fun c s ↦ c (finEquivPrefixS i s)
  eq_none_iff i hi := by
    simp only [Option.map_eq_none_iff]
    exact coeffFn_eq_none_iff
  spec i hi c hc e := by
    rcases Option.map_eq_some_iff.mp hc with ⟨c', hc', rfl⟩
    have hspec := coeffFn_spec hc' (finEquivPrefixS i e)
    simp only [lastRowFn, rowFn, finEquivPrefixS, Equiv.coe_fn_mk] at hspec
    have hmax : (prefixTable i).S.max' (prefixTable_nonempty hi) + e.1 + 1 = i + e.1 := by
      rw [prefixTable_max' hi]
      omega
    rw [hmax] at hspec
    rw [hspec]
    symm
    exact Fintype.sum_equiv (finEquivPrefixS i) _ _ fun _ ↦ rfl

/-- Valid initial-register linear-system solver (`main.tex:257`): given closed table parameters,
produces any solution `r : Fin i → k` of `IsRegInitSol`. -/
structure RegInitSolver (σ : ℕ → k) where
  /-- Computes initial register values `r₀, ..., rᵢ₋₁` for the `i`-register hypothesis cSFG. -/
  solve : (i : ℕ) → (hi : 0 < i) → (coeffs : Fin i → k) →
    (∀ e : Fin i, σ (i + e.1) = ∑ s : Fin i, coeffs s * σ (s.1 + e.1)) → Fin i → k
  /-- The returned vector satisfies the register linear system `IsRegInitSol`. -/
  spec : ∀ (i : ℕ) (hi : 0 < i) (coeffs : Fin i → k)
    (hc : ∀ e : Fin i, σ (i + e.1) = ∑ s : Fin i, coeffs s * σ (s.1 + e.1)),
    IsRegInitSol σ i hi coeffs (solve i hi coeffs hc)

/-- Canonical `RegInitSolver` returning `(1, 0, ..., 0)` (which is always a solution and is the
unique solution at `i = rationalOrder σ` for nonzero rational `σ`). -/
def canonicalRegInitSolver (σ : ℕ → k) : RegInitSolver σ where
  solve i _ _ _ := canonicalRegInit i
  spec _ hi coeffs _ := isRegInitSol_canonical hi coeffs

/-- Step-by-step execution loop of Algorithm 1 (`main.tex:197-221`), incrementing `i` by `1` on
every non-closed table (`cs = ⊥`) and every rejected equivalence query (`EQ = no`). -/
noncomputable def learnLoopLinear (σ : ℕ → k) (hσ : IsRationalStream σ)
    (csSolver : CoeffSolver σ) (regSolver : RegInitSolver σ)
    (i : ℕ) (hi : 0 < i) (csCalls eqQueries maxMemIdx gaussWork : ℕ) : LearnOutput k :=
  match hcs : csSolver.solve i hi with
  | none =>
    have hlt : i < max (rationalOrder σ) 1 := by
      by_contra hge
      push Not at hge
      have hclosed := prefixTable_isClosed_of_ge hσ hge
      exact ((csSolver.eq_none_iff i hi).mp hcs) hclosed
    learnLoopLinear σ hσ csSolver regSolver (i + 1) (Nat.succ_pos i)
      (csCalls + 1) eqQueries (max maxMemIdx (2 * i - 1)) (gaussWork + i ^ 3)
  | some c =>
    let hc := csSolver.spec i hi c hcs
    let vals : Fin i → k := fun j ↦ σ j.1
    let r := regSolver.solve i hi c hc
    let W := companionWSA i vals c
    let G := hypothesisCSFG i hi vals c r
    @dite _ (G.stream = σ) (Classical.propDecidable _)
      (fun _ ↦
        { finalSize := i
          finalSize_pos := hi
          coeffs := c
          regInit := r
          wsa := W
          csfg := G
          csCalls := csCalls + 1
          eqQueries := eqQueries + 1
          maxMemIdx := max maxMemIdx (2 * i - 1)
          gaussWork := gaussWork + i ^ 3 })
      (fun hEQ ↦
        have hlt : i < max (rationalOrder σ) 1 := by
          by_contra hge
          push Not at hge
          have hok := hypothesis_computes_stream_of_ge_order hσ hge hc (regSolver.spec i hi c hc)
          exact hEQ hok.2
        learnLoopLinear σ hσ csSolver regSolver (i + 1) (Nat.succ_pos i)
          (csCalls + 1) (eqQueries + 1) (max maxMemIdx (2 * i - 1)) (gaussWork + i ^ 3))
termination_by max (rationalOrder σ) 1 - i

private theorem learnLoopLinear_of_none (σ : ℕ → k) (hσ : IsRationalStream σ)
    (csSolver : CoeffSolver σ) (regSolver : RegInitSolver σ)
    (i : ℕ) (hi : 0 < i) (csCalls eqQueries maxMemIdx gaussWork : ℕ)
    (hcs : csSolver.solve i hi = none) :
    learnLoopLinear σ hσ csSolver regSolver i hi csCalls eqQueries maxMemIdx gaussWork =
      learnLoopLinear σ hσ csSolver regSolver (i + 1) (Nat.succ_pos i)
        (csCalls + 1) eqQueries (max maxMemIdx (2 * i - 1)) (gaussWork + i ^ 3) := by
  rw [learnLoopLinear]
  split
  · rfl
  · rename_i c hc
    exact absurd (hc.symm.trans hcs) (Option.some_ne_none c)

private theorem learnLoopLinear_of_some_accept (σ : ℕ → k) (hσ : IsRationalStream σ)
    (csSolver : CoeffSolver σ) (regSolver : RegInitSolver σ)
    (i : ℕ) (hi : 0 < i) (csCalls eqQueries maxMemIdx gaussWork : ℕ)
    {c : Fin i → k} (hcs : csSolver.solve i hi = some c)
    (hEQ : (hypothesisCSFG i hi (fun j ↦ σ j.1) c
      (regSolver.solve i hi c (csSolver.spec i hi c hcs))).stream = σ) :
    learnLoopLinear σ hσ csSolver regSolver i hi csCalls eqQueries maxMemIdx gaussWork =
      { finalSize := i
        finalSize_pos := hi
        coeffs := c
        regInit := regSolver.solve i hi c (csSolver.spec i hi c hcs)
        wsa := companionWSA i (fun j ↦ σ j.1) c
        csfg := hypothesisCSFG i hi (fun j ↦ σ j.1) c
          (regSolver.solve i hi c (csSolver.spec i hi c hcs))
        csCalls := csCalls + 1
        eqQueries := eqQueries + 1
        maxMemIdx := max maxMemIdx (2 * i - 1)
        gaussWork := gaussWork + i ^ 3 } := by
  rw [learnLoopLinear]
  split
  · rename_i hnone
    exact absurd (hnone.symm.trans hcs) (Option.some_ne_none c).symm
  · rename_i c' hc'
    have hc_eq : c' = c := Option.some.inj (hc'.symm.trans hcs)
    subst hc_eq
    simp only [hEQ, ↓reduceDIte]

private theorem learnLoopLinear_of_some_reject (σ : ℕ → k) (hσ : IsRationalStream σ)
    (csSolver : CoeffSolver σ) (regSolver : RegInitSolver σ)
    (i : ℕ) (hi : 0 < i) (csCalls eqQueries maxMemIdx gaussWork : ℕ)
    {c : Fin i → k} (hcs : csSolver.solve i hi = some c)
    (hEQ : (hypothesisCSFG i hi (fun j ↦ σ j.1) c
      (regSolver.solve i hi c (csSolver.spec i hi c hcs))).stream ≠ σ) :
    learnLoopLinear σ hσ csSolver regSolver i hi csCalls eqQueries maxMemIdx gaussWork =
      learnLoopLinear σ hσ csSolver regSolver (i + 1) (Nat.succ_pos i)
        (csCalls + 1) (eqQueries + 1) (max maxMemIdx (2 * i - 1)) (gaussWork + i ^ 3) := by
  rw [learnLoopLinear]
  split
  · rename_i hnone
    exact absurd (hnone.symm.trans hcs) (Option.some_ne_none c).symm
  · rename_i c' hc'
    have hc_eq : c' = c := Option.some.inj (hc'.symm.trans hcs)
    subst hc_eq
    simp only [hEQ, ↓reduceDIte]

/-- **Algorithm 1 (`\label{alg:cap}`, `main.tex:197-221`)**: initializes `S = E = {0}` (`i = 1`)
and runs `learnLoopLinear` until the equivalence oracle accepts the hypothesis cSFG. -/
noncomputable def learnCSFG (σ : ℕ → k) (hσ : IsRationalStream σ)
    (csSolver : CoeffSolver σ) (regSolver : RegInitSolver σ) : LearnOutput k :=
  learnLoopLinear σ hσ csSolver regSolver 1 Nat.zero_lt_one 0 0 0 0

private theorem learnLoopLinear_spec (σ : ℕ → k) (hσ : IsRationalStream σ)
    (csSolver : CoeffSolver σ) (regSolver : RegInitSolver σ)
    (i : ℕ) (hi : 0 < i) (hle : i ≤ max (rationalOrder σ) 1)
    (csCalls eqQueries maxMemIdx gaussWork : ℕ) :
    let N := max (rationalOrder σ) 1
    let out := learnLoopLinear σ hσ csSolver regSolver i hi csCalls eqQueries maxMemIdx gaussWork
    out.finalSize = N ∧
    out.csfg.numRegisters = N ∧
    out.csfg.stream = σ ∧
    out.wsa.stream ⟨0, out.finalSize_pos⟩ = σ ∧
    out.csCalls = csCalls + (N + 1 - i) ∧
    out.eqQueries ≤ eqQueries + (N + 1 - i) ∧
    out.maxMemIdx = max maxMemIdx (2 * N - 1) ∧
    out.gaussWork = gaussWork + ∑ m ∈ Finset.Icc i N, m ^ 3 := by
  set N := max (rationalOrder σ) 1
  have hmeasure : ∀ d : ℕ, ∀ (i : ℕ) (hi : 0 < i) (_hle : i ≤ N)
      (csCalls eqQueries maxMemIdx gaussWork : ℕ), d = N - i →
      let out := learnLoopLinear σ hσ csSolver regSolver i hi csCalls eqQueries maxMemIdx gaussWork
      out.finalSize = N ∧
      out.csfg.numRegisters = N ∧
      out.csfg.stream = σ ∧
      out.wsa.stream ⟨0, out.finalSize_pos⟩ = σ ∧
      out.csCalls = csCalls + (N + 1 - i) ∧
      out.eqQueries ≤ eqQueries + (N + 1 - i) ∧
      out.maxMemIdx = max maxMemIdx (2 * N - 1) ∧
      out.gaussWork = gaussWork + ∑ m ∈ Finset.Icc i N, m ^ 3 := by
    intro d
    induction d with
    | zero =>
      intro i hi hle csCalls eqQueries maxMemIdx gaussWork hd
      have hiN : i = N := by omega
      have hge : max (rationalOrder σ) 1 ≤ i := by omega
      have hclosed := prefixTable_isClosed_of_ge hσ hge
      have hne_none : csSolver.solve i hi ≠ none := fun h ↦
        ((csSolver.eq_none_iff i hi).mp h) hclosed
      rcases Option.ne_none_iff_exists'.mp hne_none with ⟨c, hcs⟩
      have hc := csSolver.spec i hi c hcs
      have hok := hypothesis_computes_stream_of_ge_order hσ hge hc (regSolver.spec i hi c hc)
      have hout := learnLoopLinear_of_some_accept σ hσ csSolver regSolver
        i hi csCalls eqQueries maxMemIdx gaussWork hcs hok.2
      dsimp only
      rw [hout]
      dsimp only
      have hIcc : Finset.Icc i N = {i} := by
        rw [hiN, Finset.Icc_self]
      refine ⟨hiN, by rw [hypothesisCSFG_numRegisters, hiN], hok.2, hok.1, by omega, by omega,
        by rw [hiN], ?_⟩
      rw [hIcc, Finset.sum_singleton]
    | succ d ih =>
      intro i hi hle csCalls eqQueries maxMemIdx gaussWork hd
      have hlt : i < N := by omega
      have hlt_ord : i < rationalOrder σ := by
        by_contra hnot
        have hN1 : N = max (rationalOrder σ) 1 := rfl
        omega
      have hIcc : ∑ m ∈ Finset.Icc i N, m ^ 3 = i ^ 3 + ∑ m ∈ Finset.Icc (i + 1) N, m ^ 3 := by
        have hcons : Finset.Icc i N = insert i (Finset.Icc (i + 1) N) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hcons, Finset.sum_insert (by simp)]
      cases hcs : csSolver.solve i hi with
      | none =>
        have hout := learnLoopLinear_of_none σ hσ csSolver regSolver
          i hi csCalls eqQueries maxMemIdx gaussWork hcs
        have hstep := ih (i + 1) (Nat.succ_pos i) (by omega)
          (csCalls + 1) eqQueries (max maxMemIdx (2 * i - 1)) (gaussWork + i ^ 3) (by omega)
        dsimp only at hstep ⊢
        rw [hout]
        refine ⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, by omega, by omega, ?_, ?_⟩
        · rw [hstep.2.2.2.2.2.2.1, max_assoc, max_eq_right (by omega : 2 * i - 1 ≤ 2 * N - 1)]
        · rw [hstep.2.2.2.2.2.2.2, hIcc]
          omega
      | some c =>
        have hc := csSolver.spec i hi c hcs
        have hne_eq :
            (hypothesisCSFG i hi (fun j ↦ σ j.1) c (regSolver.solve i hi c hc)).stream ≠ σ :=
          (hypothesis_ne_stream_of_lt_order hi hlt_ord _ _ _).1
        have hout := learnLoopLinear_of_some_reject σ hσ csSolver regSolver
          i hi csCalls eqQueries maxMemIdx gaussWork hcs hne_eq
        have hstep := ih (i + 1) (Nat.succ_pos i) (by omega)
          (csCalls + 1) (eqQueries + 1) (max maxMemIdx (2 * i - 1)) (gaussWork + i ^ 3) (by omega)
        dsimp only at hstep ⊢
        rw [hout]
        refine ⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, by omega, by omega, ?_, ?_⟩
        · rw [hstep.2.2.2.2.2.2.1, max_assoc, max_eq_right (by omega : 2 * i - 1 ≤ 2 * N - 1)]
        · rw [hstep.2.2.2.2.2.2.2, hIcc]
          omega
  exact hmeasure (N - i) i hi hle csCalls eqQueries maxMemIdx gaussWork rfl

/-- **Theorem (`\label{thm:correctness}`, `main.tex:228-230`)**: for any rational stream `σ` and
any valid coefficient and register-value solvers, Algorithm 1 terminates and the returned cSFG
(together with the corresponding companion WSA) computes `σ`. -/
theorem algorithm_correctness {σ : ℕ → k} (hσ : IsRationalStream σ)
    (csSolver : CoeffSolver σ) (regSolver : RegInitSolver σ) :
    let out := learnCSFG σ hσ csSolver regSolver
    out.csfg.stream = σ ∧ out.wsa.stream ⟨0, out.finalSize_pos⟩ = σ := by
  have hspec := learnLoopLinear_spec σ hσ csSolver regSolver 1 Nat.zero_lt_one (le_max_right _ _)
    0 0 0 0
  exact ⟨hspec.2.2.1, hspec.2.2.2.1⟩

/-- **Section 4 complexity bounds (`main.tex:261-272`)** for every nonzero rational stream `σ ≠ 0`
with `n = rationalOrder σ`: Algorithm 1 terminates with `|S| = |E| = n` registers/states, makes
exact `n` calls to `cs`, at most `n` equivalence queries (main loop iterations), queries stream
indices at most `2n - 1 < 2n` (at most `2n` distinct membership queries), and incurs total cubic
Gaussian-elimination work `∑_{m=1}^n m³ ≤ n⁴`. -/
theorem learnCSFG_complexity_bounds {σ : ℕ → k} (hσ : IsRationalStream σ) (hne : σ ≠ 0)
    (csSolver : CoeffSolver σ) (regSolver : RegInitSolver σ) :
    let n := rationalOrder σ
    let out := learnCSFG σ hσ csSolver regSolver
    out.finalSize = n ∧
    (prefixTable out.finalSize).S.card = n ∧
    (prefixTable out.finalSize).E.card = n ∧
    out.csfg.numRegisters = n ∧
    out.csCalls = n ∧
    out.eqQueries ≤ n ∧
    out.maxMemIdx = 2 * n - 1 ∧
    out.gaussWork ≤ n ^ 4 := by
  have hpos : 1 ≤ rationalOrder σ := (one_le_rationalOrder_iff hσ).mpr hne
  have hmax : max (rationalOrder σ) 1 = rationalOrder σ := Nat.max_eq_left hpos
  have hspec := learnLoopLinear_spec σ hσ csSolver regSolver 1 Nat.zero_lt_one (le_max_right _ _)
    0 0 0 0
  dsimp only [learnCSFG]
  rw [hmax] at hspec
  refine ⟨hspec.1, by rw [hspec.1, prefixTable_S_card], by rw [hspec.1, prefixTable_E_card],
    hspec.2.1, by omega, by omega, by simpa using hspec.2.2.2.2.2.2.1, ?_⟩
  rw [hspec.2.2.2.2.2.2.2, zero_add]
  set n := rationalOrder σ
  have hcard : (Finset.Icc 1 n).card = n := by
    rw [Nat.card_Icc]
    omega
  calc
    ∑ m ∈ Finset.Icc 1 n, m ^ 3
        ≤ ∑ _m ∈ Finset.Icc 1 n, n ^ 3 := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      exact Nat.pow_le_pow_left hm.2 3
    _ = (Finset.Icc 1 n).card * n ^ 3 := by simp
    _ = n * n ^ 3 := by rw [hcard]
    _ = n ^ 4 := by ring

/-- **Boundary note for `σ = 0` (`main.tex:264`)**: for the zero stream, `rationalOrder 0 = 0`,
while Algorithm 1 initializes `S = E = {0}` and terminates in 1 iteration with `|S| = |E| = 1 > 0`
(still computing `0` correctly). -/
theorem zero_stream_table_size_gt_order
    (csSolver : CoeffSolver (0 : ℕ → k)) (regSolver : RegInitSolver (0 : ℕ → k)) :
    let out := learnCSFG (0 : ℕ → k) isRationalStream_zero csSolver regSolver
    out.csfg.stream = 0 ∧
    rationalOrder (0 : ℕ → k) = 0 ∧
    out.finalSize = 1 ∧
    (prefixTable out.finalSize).S.card = 1 ∧
    rationalOrder (0 : ℕ → k) < (prefixTable out.finalSize).S.card := by
  have hord : rationalOrder (0 : ℕ → k) = 0 :=
    (rationalOrder_eq_zero_iff isRationalStream_zero).mpr rfl
  have hspec := learnLoopLinear_spec (0 : ℕ → k) isRationalStream_zero csSolver regSolver
    1 Nat.zero_lt_one (le_max_right _ _) 0 0 0 0
  dsimp only [learnCSFG]
  rw [hord] at hspec
  have hfin : (learnCSFG (0 : ℕ → k) isRationalStream_zero csSolver regSolver).finalSize = 1 :=
    hspec.1
  have hcard : (prefixTable (learnCSFG (0 : ℕ → k) isRationalStream_zero csSolver
      regSolver).finalSize).S.card = 1 := by
    rw [hfin, prefixTable_S_card]
  refine ⟨hspec.2.2.1, hord, hfin, hcard, ?_⟩
  change rationalOrder (0 : ℕ → k) < (prefixTable (learnCSFG (0 : ℕ → k)
    isRationalStream_zero csSolver regSolver).finalSize).S.card
  rw [hord, hcard]
  omega

end LearningAlgorithm

section ExponentialDoubling

variable {k : Type u} [Field k]

/-- Step-by-step execution loop of the exponential-doubling refinement from Remark
(`\label{compimrp}`, `main.tex:274-276`): doubles `i ↦ 2 * i` whenever the table is not closed or
the equivalence query rejects. -/
noncomputable def learnLoopExp (σ : ℕ → k) (hσ : IsRationalStream σ)
    (csSolver : CoeffSolver σ) (regSolver : RegInitSolver σ)
    (i : ℕ) (hi : 0 < i) (csCalls eqQueries maxMemIdx gaussWork : ℕ) : LearnOutput k :=
  match hcs : csSolver.solve i hi with
  | none =>
    have hlt : i < max (rationalOrder σ) 1 := by
      by_contra hge
      push Not at hge
      have hclosed := prefixTable_isClosed_of_ge hσ hge
      exact ((csSolver.eq_none_iff i hi).mp hcs) hclosed
    learnLoopExp σ hσ csSolver regSolver (2 * i) (by omega)
      (csCalls + 1) eqQueries (max maxMemIdx (2 * i - 1)) (gaussWork + i ^ 3)
  | some c =>
    let hc := csSolver.spec i hi c hcs
    let vals : Fin i → k := fun j ↦ σ j.1
    let r := regSolver.solve i hi c hc
    let W := companionWSA i vals c
    let G := hypothesisCSFG i hi vals c r
    @dite _ (G.stream = σ) (Classical.propDecidable _)
      (fun _ ↦
        { finalSize := i
          finalSize_pos := hi
          coeffs := c
          regInit := r
          wsa := W
          csfg := G
          csCalls := csCalls + 1
          eqQueries := eqQueries + 1
          maxMemIdx := max maxMemIdx (2 * i - 1)
          gaussWork := gaussWork + i ^ 3 })
      (fun hEQ ↦
        have hlt : i < max (rationalOrder σ) 1 := by
          by_contra hge
          push Not at hge
          have hok := hypothesis_computes_stream_of_ge_order hσ hge hc (regSolver.spec i hi c hc)
          exact hEQ hok.2
        learnLoopExp σ hσ csSolver regSolver (2 * i) (by omega)
          (csCalls + 1) (eqQueries + 1) (max maxMemIdx (2 * i - 1)) (gaussWork + i ^ 3))
termination_by 2 * max (rationalOrder σ) 1 - i

private theorem learnLoopExp_of_none (σ : ℕ → k) (hσ : IsRationalStream σ)
    (csSolver : CoeffSolver σ) (regSolver : RegInitSolver σ)
    (i : ℕ) (hi : 0 < i) (csCalls eqQueries maxMemIdx gaussWork : ℕ)
    (hcs : csSolver.solve i hi = none) :
    learnLoopExp σ hσ csSolver regSolver i hi csCalls eqQueries maxMemIdx gaussWork =
      learnLoopExp σ hσ csSolver regSolver (2 * i) (by omega)
        (csCalls + 1) eqQueries (max maxMemIdx (2 * i - 1)) (gaussWork + i ^ 3) := by
  rw [learnLoopExp]
  split
  · rfl
  · rename_i c hc
    exact absurd (hc.symm.trans hcs) (Option.some_ne_none c)

private theorem learnLoopExp_of_some_accept (σ : ℕ → k) (hσ : IsRationalStream σ)
    (csSolver : CoeffSolver σ) (regSolver : RegInitSolver σ)
    (i : ℕ) (hi : 0 < i) (csCalls eqQueries maxMemIdx gaussWork : ℕ)
    {c : Fin i → k} (hcs : csSolver.solve i hi = some c)
    (hEQ : (hypothesisCSFG i hi (fun j ↦ σ j.1) c
      (regSolver.solve i hi c (csSolver.spec i hi c hcs))).stream = σ) :
    learnLoopExp σ hσ csSolver regSolver i hi csCalls eqQueries maxMemIdx gaussWork =
      { finalSize := i
        finalSize_pos := hi
        coeffs := c
        regInit := regSolver.solve i hi c (csSolver.spec i hi c hcs)
        wsa := companionWSA i (fun j ↦ σ j.1) c
        csfg := hypothesisCSFG i hi (fun j ↦ σ j.1) c
          (regSolver.solve i hi c (csSolver.spec i hi c hcs))
        csCalls := csCalls + 1
        eqQueries := eqQueries + 1
        maxMemIdx := max maxMemIdx (2 * i - 1)
        gaussWork := gaussWork + i ^ 3 } := by
  rw [learnLoopExp]
  split
  · rename_i hnone
    exact absurd (hnone.symm.trans hcs) (Option.some_ne_none c).symm
  · rename_i c' hc'
    have hc_eq : c' = c := Option.some.inj (hc'.symm.trans hcs)
    subst hc_eq
    simp only [hEQ, ↓reduceDIte]

private theorem learnLoopExp_of_some_reject (σ : ℕ → k) (hσ : IsRationalStream σ)
    (csSolver : CoeffSolver σ) (regSolver : RegInitSolver σ)
    (i : ℕ) (hi : 0 < i) (csCalls eqQueries maxMemIdx gaussWork : ℕ)
    {c : Fin i → k} (hcs : csSolver.solve i hi = some c)
    (hEQ : (hypothesisCSFG i hi (fun j ↦ σ j.1) c
      (regSolver.solve i hi c (csSolver.spec i hi c hcs))).stream ≠ σ) :
    learnLoopExp σ hσ csSolver regSolver i hi csCalls eqQueries maxMemIdx gaussWork =
      learnLoopExp σ hσ csSolver regSolver (2 * i) (by omega)
        (csCalls + 1) (eqQueries + 1) (max maxMemIdx (2 * i - 1)) (gaussWork + i ^ 3) := by
  rw [learnLoopExp]
  split
  · rename_i hnone
    exact absurd (hnone.symm.trans hcs) (Option.some_ne_none c).symm
  · rename_i c' hc'
    have hc_eq : c' = c := Option.some.inj (hc'.symm.trans hcs)
    subst hc_eq
    simp only [hEQ, ↓reduceDIte]

private theorem learnLoopExp_congr_i (σ : ℕ → k) (hσ : IsRationalStream σ)
    (csSolver : CoeffSolver σ) (regSolver : RegInitSolver σ)
    {i j : ℕ} (hij : i = j) (hi : 0 < i) (hj : 0 < j) (a b c d : ℕ) :
    learnLoopExp σ hσ csSolver regSolver i hi a b c d =
      learnLoopExp σ hσ csSolver regSolver j hj a b c d := by
  subst hij
  rfl

/-- Exponential-doubling learning algorithm from Remark (`\label{compimrp}`, `main.tex:274-276`),
starting at `i = 1` (`S = E = {0}`) and doubling `i` on each non-closed table or rejected
equivalence query. -/
noncomputable def learnCSFGExp (σ : ℕ → k) (hσ : IsRationalStream σ)
    (csSolver : CoeffSolver σ) (regSolver : RegInitSolver σ) : LearnOutput k :=
  learnLoopExp σ hσ csSolver regSolver 1 Nat.zero_lt_one 0 0 0 0

private theorem learnLoopExp_spec (σ : ℕ → k) (hσ : IsRationalStream σ)
    (csSolver : CoeffSolver σ) (regSolver : RegInitSolver σ)
    (t : ℕ) (ht : t ≤ Nat.clog 2 (max (rationalOrder σ) 1))
    (csCalls eqQueries maxMemIdx gaussWork : ℕ) :
    let N := max (rationalOrder σ) 1
    let K := Nat.clog 2 N
    let out := learnLoopExp σ hσ csSolver regSolver (2 ^ t) (Nat.two_pow_pos t)
      csCalls eqQueries maxMemIdx gaussWork
    out.finalSize = 2 ^ K ∧
    out.csfg.stream = σ ∧
    out.wsa.stream ⟨0, out.finalSize_pos⟩ = σ ∧
    out.csCalls = csCalls + (K + 1 - t) ∧
    out.eqQueries ≤ eqQueries + (K + 1 - t) ∧
    out.gaussWork = gaussWork + ∑ j ∈ Finset.Icc t K, (2 ^ j) ^ 3 := by
  set N := max (rationalOrder σ) 1
  set K := Nat.clog 2 N
  have hmeasure : ∀ d : ℕ, ∀ (t : ℕ) (_ht : t ≤ K)
      (csCalls eqQueries maxMemIdx gaussWork : ℕ), d = K - t →
      let out := learnLoopExp σ hσ csSolver regSolver (2 ^ t) (Nat.two_pow_pos t)
        csCalls eqQueries maxMemIdx gaussWork
      out.finalSize = 2 ^ K ∧
      out.csfg.stream = σ ∧
      out.wsa.stream ⟨0, out.finalSize_pos⟩ = σ ∧
      out.csCalls = csCalls + (K + 1 - t) ∧
      out.eqQueries ≤ eqQueries + (K + 1 - t) ∧
      out.gaussWork = gaussWork + ∑ j ∈ Finset.Icc t K, (2 ^ j) ^ 3 := by
    intro d
    induction d with
    | zero =>
      intro t ht csCalls eqQueries maxMemIdx gaussWork hd
      have htK : t = K := by omega
      have hge : N ≤ 2 ^ t := by
        rw [htK]
        exact Nat.le_pow_clog (by omega : 1 < 2) N
      have hclosed := prefixTable_isClosed_of_ge hσ hge
      have hne_none : csSolver.solve (2 ^ t) (Nat.two_pow_pos t) ≠ none := fun h ↦
        ((csSolver.eq_none_iff (2 ^ t) (Nat.two_pow_pos t)).mp h) hclosed
      rcases Option.ne_none_iff_exists'.mp hne_none with ⟨c, hcs⟩
      have hc := csSolver.spec (2 ^ t) (Nat.two_pow_pos t) c hcs
      have hok := hypothesis_computes_stream_of_ge_order hσ hge hc
        (regSolver.spec (2 ^ t) (Nat.two_pow_pos t) c hc)
      have hout := learnLoopExp_of_some_accept σ hσ csSolver regSolver
        (2 ^ t) (Nat.two_pow_pos t) csCalls eqQueries maxMemIdx gaussWork hcs hok.2
      dsimp only
      rw [hout]
      dsimp only
      have hIcc : Finset.Icc t K = {t} := by rw [htK, Finset.Icc_self]
      refine ⟨by rw [htK], hok.2, hok.1, by omega, by omega, ?_⟩
      rw [hIcc, Finset.sum_singleton]
    | succ d ih =>
      intro t ht csCalls eqQueries maxMemIdx gaussWork hd
      have htlt : t < K := by omega
      have hltN : 2 ^ t < N := by
        by_contra hge
        push Not at hge
        have hclog : K ≤ t := Nat.clog_le_of_le_pow hge
        omega
      have hlt_ord : 2 ^ t < rationalOrder σ := by
        by_contra hnot
        have hpos : 1 ≤ 2 ^ t := Nat.two_pow_pos t
        have hN1 : N = max (rationalOrder σ) 1 := rfl
        omega
      have hpow : 2 * 2 ^ t = 2 ^ (t + 1) := by ring
      have hIcc : ∑ j ∈ Finset.Icc t K, (2 ^ j) ^ 3 =
          (2 ^ t) ^ 3 + ∑ j ∈ Finset.Icc (t + 1) K, (2 ^ j) ^ 3 := by
        have hcons : Finset.Icc t K = insert t (Finset.Icc (t + 1) K) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hcons, Finset.sum_insert (by simp)]
      cases hcs : csSolver.solve (2 ^ t) (Nat.two_pow_pos t) with
      | none =>
        have hout := learnLoopExp_of_none σ hσ csSolver regSolver
          (2 ^ t) (Nat.two_pow_pos t) csCalls eqQueries maxMemIdx gaussWork hcs
        rw [learnLoopExp_congr_i σ hσ csSolver regSolver hpow _ (Nat.two_pow_pos (t + 1))] at hout
        have hstep := ih (t + 1) (by omega)
          (csCalls + 1) eqQueries (max maxMemIdx (2 * 2 ^ t - 1)) (gaussWork + (2 ^ t) ^ 3)
          (by omega)
        dsimp only at hstep ⊢
        rw [hout]
        refine ⟨hstep.1, hstep.2.1, hstep.2.2.1, by omega, by omega, ?_⟩
        rw [hstep.2.2.2.2.2, hIcc]
        omega
      | some c =>
        have hc := csSolver.spec (2 ^ t) (Nat.two_pow_pos t) c hcs
        have hne_eq :
            (hypothesisCSFG (2 ^ t) (Nat.two_pow_pos t) (fun j ↦ σ j.1) c
              (regSolver.solve (2 ^ t) (Nat.two_pow_pos t) c hc)).stream ≠ σ :=
          (hypothesis_ne_stream_of_lt_order (Nat.two_pow_pos t) hlt_ord _ _ _).1
        have hout := learnLoopExp_of_some_reject σ hσ csSolver regSolver
          (2 ^ t) (Nat.two_pow_pos t) csCalls eqQueries maxMemIdx gaussWork hcs hne_eq
        rw [learnLoopExp_congr_i σ hσ csSolver regSolver hpow _ (Nat.two_pow_pos (t + 1))] at hout
        have hstep := ih (t + 1) (by omega)
          (csCalls + 1) (eqQueries + 1) (max maxMemIdx (2 * 2 ^ t - 1)) (gaussWork + (2 ^ t) ^ 3)
          (by omega)
        dsimp only at hstep ⊢
        rw [hout]
        refine ⟨hstep.1, hstep.2.1, hstep.2.2.1, by omega, by omega, ?_⟩
        rw [hstep.2.2.2.2.2, hIcc]
        omega
  exact hmeasure (K - t) t ht csCalls eqQueries maxMemIdx gaussWork rfl

/-- **Remark (`\label{compimrp}`, `main.tex:274-276`) — correctness**: the exponential-doubling
variant terminates and returns a cSFG (and companion WSA) computing `σ`. -/
theorem algorithmExp_correctness {σ : ℕ → k} (hσ : IsRationalStream σ)
    (csSolver : CoeffSolver σ) (regSolver : RegInitSolver σ) :
    let out := learnCSFGExp σ hσ csSolver regSolver
    out.csfg.stream = σ ∧ out.wsa.stream ⟨0, out.finalSize_pos⟩ = σ := by
  have hspec := learnLoopExp_spec σ hσ csSolver regSolver 0 (Nat.zero_le _) 0 0 0 0
  exact ⟨hspec.2.1, hspec.2.2.1⟩

/-- **Remark (`\label{compimrp}`, `main.tex:274-276`) — complexity**: for any nonzero rational
stream `σ ≠ 0` of order `n = rationalOrder σ`, exponential doubling terminates at
`n ≤ finalSize < 2n`, makes `Nat.clog 2 n + 1` (`O(log n)`) calls to `cs` and at most
`Nat.clog 2 n + 1` equivalence queries, with total cubic Gaussian-elimination work bounded by
`(2n)³ · (Nat.clog 2 n + 1)` (and even `10 n³`). -/
theorem learnCSFGExp_complexity_bounds {σ : ℕ → k} (hσ : IsRationalStream σ) (hne : σ ≠ 0)
    (csSolver : CoeffSolver σ) (regSolver : RegInitSolver σ) :
    let n := rationalOrder σ
    let out := learnCSFGExp σ hσ csSolver regSolver
    n ≤ out.finalSize ∧
    out.finalSize < 2 * n ∧
    out.csCalls = Nat.clog 2 n + 1 ∧
    out.eqQueries ≤ Nat.clog 2 n + 1 ∧
    out.gaussWork ≤ (2 * n) ^ 3 * (Nat.clog 2 n + 1) ∧
    out.gaussWork ≤ 10 * n ^ 3 := by
  have hpos : 1 ≤ rationalOrder σ := (one_le_rationalOrder_iff hσ).mpr hne
  have hmax : max (rationalOrder σ) 1 = rationalOrder σ := Nat.max_eq_left hpos
  have hspec := learnLoopExp_spec σ hσ csSolver regSolver 0 (Nat.zero_le _) 0 0 0 0
  dsimp only [learnCSFGExp]
  rw [hmax] at hspec
  have hcongr := learnLoopExp_congr_i σ hσ csSolver regSolver (pow_zero 2)
    (Nat.two_pow_pos 0) Nat.zero_lt_one 0 0 0 0
  rw [hcongr] at hspec
  set n := rationalOrder σ
  set K := Nat.clog 2 n
  have hge : n ≤ 2 ^ K := Nat.le_pow_clog (by omega : 1 < 2) n
  have hlt2 : 2 ^ K < 2 * n := by
    by_cases hn1 : n = 1
    · rw [show K = 0 by simp [K, hn1], hn1]
      omega
    · have hKpos : 1 ≤ K := Nat.clog_pos (by omega : 1 < 2) (by omega : 1 < n)
      have hprev : 2 ^ (K - 1) < n := by
        by_contra hnot
        push Not at hnot
        have hle := Nat.clog_le_of_le_pow hnot
        omega
      have h2K : 2 ^ K = 2 * 2 ^ (K - 1) := by
        conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ']
      omega
  have haux : ∀ m : ℕ, 7 * ∑ j ∈ Finset.Icc 0 m, (2 ^ j) ^ 3 + 1 = 8 * (2 ^ m) ^ 3 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hcons : Finset.Icc 0 (m + 1) = insert (m + 1) (Finset.Icc 0 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hcons, Finset.sum_insert (by simp), mul_add]
      have hstep : (2 ^ (m + 1)) ^ 3 = 8 * (2 ^ m) ^ 3 := by ring
      omega
  have hsharp : ∑ j ∈ Finset.Icc 0 K, (2 ^ j) ^ 3 ≤ 10 * n ^ 3 := by
    have h7 := haux K
    have hcube : (2 ^ K) ^ 3 ≤ (2 * n) ^ 3 := Nat.pow_le_pow_left (Nat.le_of_lt hlt2) 3
    have h8 : 8 * (2 * n) ^ 3 = 64 * n ^ 3 := by ring
    omega
  have hfin : (learnLoopExp σ hσ csSolver regSolver 1 Nat.zero_lt_one 0 0 0 0).finalSize =
      2 ^ K := hspec.1
  have hcs : (learnLoopExp σ hσ csSolver regSolver 1 Nat.zero_lt_one 0 0 0 0).csCalls =
      K + 1 := by
    have h1 := hspec.2.2.2.1
    omega
  have heq : (learnLoopExp σ hσ csSolver regSolver 1 Nat.zero_lt_one 0 0 0 0).eqQueries ≤
      K + 1 := by
    have h1 := hspec.2.2.2.2.1
    omega
  have hgw : (learnLoopExp σ hσ csSolver regSolver 1 Nat.zero_lt_one 0 0 0 0).gaussWork =
      ∑ j ∈ Finset.Icc 0 K, (2 ^ j) ^ 3 := by
    simpa using hspec.2.2.2.2.2
  have hcard : (Finset.Icc 0 K).card = K + 1 := by
    rw [Nat.card_Icc]
    omega
  refine ⟨by rw [hfin]; exact hge, by rw [hfin]; exact hlt2, hcs, heq, ?_, ?_⟩
  · rw [hgw]
    calc
      ∑ j ∈ Finset.Icc 0 K, (2 ^ j) ^ 3
          ≤ ∑ _j ∈ Finset.Icc 0 K, (2 * n) ^ 3 := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have hjpow : 2 ^ j ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hj.2
        exact Nat.pow_le_pow_left (by omega) 3
      _ = (Finset.Icc 0 K).card * (2 * n) ^ 3 := by simp
      _ = (2 * n) ^ 3 * (K + 1) := by rw [hcard]; ring
  · rw [hgw]
    exact hsharp

end ExponentialDoubling

section ConcreteWitnesses

/-- Concrete non-degenerate witness 1: the Fibonacci stream over `ℚ` (`main.tex:53-57`) is a
nonzero rational stream of exact order `2`, and Algorithm 1 learns a 2-register cSFG computing it
with `csCalls = 2`, `eqQueries ≤ 2`, and `gaussWork ≤ 16`. -/
theorem fibonacci_learning_witness :
    ∃ (hσ : IsRationalStream (fibStream ℚ)),
      fibStream ℚ ≠ 0 ∧
      rationalOrder (fibStream ℚ) = 2 ∧
      let out := learnCSFG (fibStream ℚ) hσ (canonicalCoeffSolver _) (canonicalRegInitSolver _)
      out.csfg.stream = fibStream ℚ ∧
      out.finalSize = 2 ∧
      out.csCalls = 2 ∧
      out.eqQueries ≤ 2 ∧
      out.gaussWork ≤ 16 := by
  have hrec :
      ({ order := 2, coeffs := ![1, 1] } : LinearRecurrence ℚ).IsSolution (fibStream ℚ) := by
    intro n
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, Fin.val_zero, Fin.val_one,
      add_zero]
    exact fibStream_add_two ℚ n
  have hσ : IsRationalStream (fibStream ℚ) := isRationalStream_of_linearRecurrence hrec
  have hne : fibStream ℚ ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    rw [fibStream_zero] at h00
    exact one_ne_zero h00
  have hord_le : rationalOrder (fibStream ℚ) ≤ 2 := rationalOrder_le_of_isSolution hrec
  have hord_ge : 2 ≤ rationalOrder (fibStream ℚ) := by
    refine le_rationalOrder_of_linearIndependent hσ ?_
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    rw [Finset.sum_apply, Fin.sum_univ_two] at h0 h1
    simp only [Pi.smul_apply, smul_eq_mul, iterDeriv_apply, Fin.val_zero, Fin.val_one,
      Pi.zero_apply] at h0 h1
    have hf0 : fibStream ℚ (0 + 0) = 1 := fibStream_zero ℚ
    have hf1 : fibStream ℚ (1 + 0) = 1 := fibStream_one ℚ
    have hf01 : fibStream ℚ (0 + 1) = 1 := fibStream_one ℚ
    have hf11 : fibStream ℚ (1 + 1) = 2 := by
      change fibStream ℚ (0 + 2) = 2
      rw [fibStream_add_two, fibStream_zero, fibStream_one]
      norm_num
    rw [hf0, hf1] at h0
    rw [hf01, hf11] at h1
    intro i
    fin_cases i
    · change a 0 = 0; linarith
    · change a 1 = 0; linarith
  have hord : rationalOrder (fibStream ℚ) = 2 := by omega
  have hcomp := learnCSFG_complexity_bounds hσ hne
    (canonicalCoeffSolver _) (canonicalRegInitSolver _)
  have hcorr := algorithm_correctness hσ
    (canonicalCoeffSolver _) (canonicalRegInitSolver _)
  refine ⟨hσ, hne, hord, hcorr.1, ?_, ?_, ?_, ?_⟩
  · rw [hcomp.1, hord]
  · rw [hcomp.2.2.2.2.1, hord]
  · exact le_trans hcomp.2.2.2.2.2.1 (by omega)
  · exact le_trans hcomp.2.2.2.2.2.2.2 (by rw [hord]; norm_num)

/-- Delayed impulse stream `(0, 0, 1, 0, 0, ...)` over `ℚ`, exercising all three branches of
Algorithm 1 (closed table rejected by `EQ` at `i = 1`, non-closed table at `i = 2`, and closed
table accepted by `EQ` at `i = 3`). -/
def delayedImpulse : ℕ → ℚ :=
  fun n ↦ if n = 2 then 1 else 0

/-- Concrete non-degenerate witness 2: `delayedImpulse` is a nonzero rational stream of order `3`
whose prefix table is closed at `i = 1` (yet rejected by `EQ`), not closed at `i = 2`, and closed
and learned at `i = 3`. -/
theorem delayedImpulse_learning_witness :
    ∃ (hσ : IsRationalStream delayedImpulse),
      delayedImpulse ≠ 0 ∧
      rationalOrder delayedImpulse = 3 ∧
      (prefixTable 1).IsClosed delayedImpulse (prefixTable_nonempty (by omega)) ∧
      ¬ (prefixTable 2).IsClosed delayedImpulse (prefixTable_nonempty (by omega)) ∧
      (prefixTable 3).IsClosed delayedImpulse (prefixTable_nonempty (by omega)) ∧
      let out := learnCSFG delayedImpulse hσ (canonicalCoeffSolver _) (canonicalRegInitSolver _)
      out.csfg.stream = delayedImpulse ∧
      out.finalSize = 3 ∧
      out.csCalls = 3 ∧
      out.eqQueries ≤ 3 := by
  have hpoly : IsPolynomialStream delayedImpulse := by
    rw [isPolynomialStream_iff_eventually_zero]
    refine ⟨3, fun n hn ↦ ?_⟩
    unfold delayedImpulse
    split_ifs with h
    · omega
    · rfl
  have hσ : IsRationalStream delayedImpulse := isRationalStream_of_isPolynomialStream hpoly
  have hne : delayedImpulse ≠ 0 := by
    intro h0
    have h2 := congrFun h0 2
    simp [delayedImpulse] at h2
  have hrec : ({ order := 3, coeffs := 0 } : LinearRecurrence ℚ).IsSolution delayedImpulse := by
    intro n
    change delayedImpulse (n + 3) = ∑ i : Fin 3, (0 : ℚ) * delayedImpulse (n + i.1)
    simp only [zero_mul, Finset.sum_const_zero]
    unfold delayedImpulse
    split_ifs with h
    · omega
    · rfl
  have hord_le : rationalOrder delayedImpulse ≤ 3 := rationalOrder_le_of_isSolution hrec
  have hord_ge : 3 ≤ rationalOrder delayedImpulse := by
    refine le_rationalOrder_of_linearIndependent hσ ?_
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    have h2 := congrFun ha 2
    rw [Finset.sum_apply, Fin.sum_univ_three] at h0 h1 h2
    simp only [Pi.smul_apply, smul_eq_mul, iterDeriv_apply, Fin.val_zero, Fin.val_one,
      Fin.val_two, Pi.zero_apply, delayedImpulse] at h0 h1 h2
    norm_num at h0 h1 h2
    intro i
    fin_cases i
    · change a 0 = 0; linarith
    · change a 1 = 0; linarith
    · change a 2 = 0; linarith
  have hord : rationalOrder delayedImpulse = 3 := by omega
  have hcl1 : (prefixTable 1).IsClosed delayedImpulse (prefixTable_nonempty (by omega)) := by
    rw [prefixTable_isClosed_iff (by omega)]
    refine ⟨0, fun e ↦ ?_⟩
    fin_cases e
    simp [delayedImpulse]
  have hnotcl2 : ¬ (prefixTable 2).IsClosed delayedImpulse (prefixTable_nonempty (by omega)) := by
    rw [prefixTable_isClosed_iff (by omega)]
    rintro ⟨c, hc⟩
    have h0 := hc 0
    rw [Fin.sum_univ_two] at h0
    simp [delayedImpulse] at h0
  have hcl3 : (prefixTable 3).IsClosed delayedImpulse (prefixTable_nonempty (by omega)) :=
    prefixTable_isClosed_of_ge hσ (by omega)
  have hcomp := learnCSFG_complexity_bounds hσ hne
    (canonicalCoeffSolver _) (canonicalRegInitSolver _)
  have hcorr := algorithm_correctness hσ
    (canonicalCoeffSolver _) (canonicalRegInitSolver _)
  refine ⟨hσ, hne, hord, hcl1, hnotcl2, hcl3, hcorr.1, ?_, ?_, ?_⟩
  · rw [hcomp.1, hord]
  · rw [hcomp.2.2.2.2.1, hord]
  · exact le_trans hcomp.2.2.2.2.2.1 (by omega)

end ConcreteWitnesses

end Papers.arxiv_2407_00245
