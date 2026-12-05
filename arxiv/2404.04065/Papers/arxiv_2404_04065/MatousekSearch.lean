module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Tsuri Farhana, Matthew J.
   Katz, Indu Ramesh, "Discrete Fréchet Distance Oracles", arXiv:2404.04065v1,
   https://arxiv.org/abs/2404.04065v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matoušek's Randomized Interpolating Search (Sections 3 & 4.3)

Formalizes Matoušek's two-phase randomized interpolating search using
`Cslib.Algorithms.Lean.lowerBound` and `Cslib.Query.lowerBoundQ` from
`CslibFrontier.Algorithms.Lean.Query.BinarySearch`:
* `bracketFromSample` / `bracketFromSample_spec`: exact binary-search bracket `(R₁, R₂)` on a
  sorted list of real samples in `≤ Nat.log 2 |vals| + 1` decision oracle calls.
* `matousekSearch` / `matousekSearch_spec`: exact deterministic recovery of the optimal threshold
  `d*` for EVERY sample `σ` (with arbitrary ties permitted among candidate distances).
* `matousek_expected_candidates_le`: exact uniform expectation bound `≤ 2 * M / (s + 1)` on the
  number of candidate universe elements strictly inside the open bracket `(R₁(σ), R₂(σ))`.
-/

public section

namespace Papers.arxiv_2404_04065

/-- Sorted list of real numbers via `List.mergeSort`. -/
noncomputable def sortReals (L : List ℝ) : List ℝ :=
  L.mergeSort (fun x y ↦ @decide (x ≤ y) (Classical.propDecidable _))

lemma sortReals_perm (L : List ℝ) : (sortReals L).Perm L :=
  List.mergeSort_perm L _

lemma sortReals_length (L : List ℝ) : (sortReals L).length = L.length :=
  (sortReals_perm L).length_eq

lemma sortReals_pairwise (L : List ℝ) : (sortReals L).Pairwise (· ≤ ·) := by
  classical
  have h := List.pairwise_mergeSort (le := fun x y : ℝ ↦ decide (x ≤ y))
    (fun _ _ _ h1 h2 ↦ decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
    (fun a b ↦ by
      rcases le_total a b with hab | hba
      · simp [hab]
      · simp [hba])
    L
  exact h.imp fun hle ↦ of_decide_eq_true hle

/-- Binary-search bracket `(R₁, R₂)` on a list `vals : List ℝ` using a monotone decision oracle
`dec : ℝ → Bool` via `Cslib.Algorithms.Lean.lowerBound` (`Cslib.Query.lowerBoundQ`). -/
noncomputable def bracketFromSample (dec : ℝ → Bool) (vals : List ℝ) :
    Option ℝ × Option ℝ × ℕ :=
  let sorted := sortReals vals
  let t (m : ℕ) : Bool := if h : m < sorted.length then !(dec (sorted[m]'h)) else false
  let q := Cslib.Query.lowerBoundQ 0 sorted.length
  let oracle : {ι : Type} → Cslib.Query.ProbeQuery ι → ι := Cslib.Query.ProbeQuery.oracleOf t
  let p := q.eval oracle
  let R₁ := if h : 0 < p ∧ p - 1 < sorted.length then some (sorted[p - 1]'h.2) else none
  let R₂ := if h : p < sorted.length then some (sorted[p]'h) else none
  (R₁, R₂, q.countQueries oracle)

/-- Exact specification of `bracketFromSample`: `R₁` is the max sampled value strictly below `d*`
(or `none`), `R₂` is the min sampled value `≥ d*` (or `none`), using `≤ Nat.log 2 |vals| + 1`
decision calls. -/
theorem bracketFromSample_spec (dec : ℝ → Bool) (dStar : ℝ)
    (hdec : ∀ r : ℝ, dec r = true ↔ dStar ≤ r) (vals : List ℝ) :
    let (R₁, R₂, calls) := bracketFromSample dec vals
    (∀ r₁ ∈ R₁, r₁ < dStar ∧ r₁ ∈ vals) ∧
    (∀ x ∈ vals, x < dStar → ∃ r₁ ∈ R₁, x ≤ r₁) ∧
    (∀ r₂ ∈ R₂, dStar ≤ r₂ ∧ r₂ ∈ vals) ∧
    (∀ x ∈ vals, dStar ≤ x → ∃ r₂ ∈ R₂, r₂ ≤ x) ∧
    calls ≤ Nat.log 2 vals.length + 1 := by
  unfold bracketFromSample
  dsimp only
  set sorted := sortReals vals
  let t : ℕ → Bool := fun m ↦ if h : m < sorted.length then !(dec (sorted[m]'h)) else false
  have hpw : sorted.Pairwise (· ≤ ·) := sortReals_pairwise vals
  have hsorted_mono : ∀ {i j : ℕ} (hi : i < sorted.length) (hj : j < sorted.length),
      i ≤ j → sorted[i]'hi ≤ sorted[j]'hj := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hpw i j hi hj hlt
  have hmono : ∀ m m', 0 ≤ m → m ≤ m' → m' < sorted.length → t m' = true → t m = true := by
    intro m m' _ hmm' hm' ht'
    have hm : m < sorted.length := by omega
    simp only [t, hm, hm', ↓reduceDIte, Bool.not_eq_true'] at ht' ⊢
    have hlt : sorted[m']'hm' < dStar := by
      by_contra hge; push Not at hge; exact absurd ((hdec _).mpr hge) (by simp [ht'])
    have hltm : sorted[m]'hm < dStar := lt_of_le_of_lt (hsorted_mono hm hm' hmm') hlt
    exact Bool.eq_false_iff.mpr fun htr ↦ not_le.mpr hltm ((hdec _).mp htr)
  have hspec0 := Cslib.Algorithms.Lean.lowerBound_spec t hmono
  have hperm : sorted.Perm vals := sortReals_perm vals
  have haux : ∀ (p calls : ℕ),
      p = Cslib.Algorithms.Lean.lowerBound t 0 sorted.length →
      calls ≤ Nat.log 2 vals.length + 1 →
      (∀ r₁ ∈ (if h : 0 < p ∧ p - 1 < sorted.length then some (sorted[p - 1]'h.2) else none),
        r₁ < dStar ∧ r₁ ∈ vals) ∧
      (∀ x ∈ vals, x < dStar →
        ∃ r₁ ∈ (if h : 0 < p ∧ p - 1 < sorted.length then some (sorted[p - 1]'h.2) else none),
          x ≤ r₁) ∧
      (∀ r₂ ∈ (if h : p < sorted.length then some (sorted[p]'h) else none),
        dStar ≤ r₂ ∧ r₂ ∈ vals) ∧
      (∀ x ∈ vals, dStar ≤ x →
        ∃ r₂ ∈ (if h : p < sorted.length then some (sorted[p]'h) else none),
          r₂ ≤ x) ∧
      calls ≤ Nat.log 2 vals.length + 1 := by
    intro p calls hp hcalls
    have hspec : 0 ≤ p ∧ p ≤ max 0 sorted.length ∧
        (∀ m, 0 ≤ m → m < p → t m = true) ∧
        (∀ m, p ≤ m → m < sorted.length → t m = false) := hp ▸ hspec0
    have hplen : p ≤ sorted.length := by simpa using hspec.2.1
    refine ⟨?_, ?_, ?_, ?_, hcalls⟩
    · intro r₁ hr₁
      split_ifs at hr₁ with h
      · simp only [Option.mem_def, Option.some.injEq] at hr₁; subst hr₁
        have ht := hspec.2.2.1 (p - 1) (Nat.zero_le _) (by omega)
        simp only [t, h.2, ↓reduceDIte, Bool.not_eq_true'] at ht
        refine ⟨?_, hperm.subset (List.getElem_mem h.2)⟩
        by_contra hge; push Not at hge; exact absurd ((hdec _).mpr hge) (by simp [ht])
      · simp at hr₁
    · intro x hx hlt
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hperm.symm.subset hx)
      have hip : i < p := by
        by_contra hge; push Not at hge
        have htf := hspec.2.2.2 i hge hi
        simp only [t, hi, ↓reduceDIte, Bool.not_eq_false'] at htf
        linarith [(hdec _).mp htf]
      have hcond : 0 < p ∧ p - 1 < sorted.length := ⟨by omega, by omega⟩
      refine ⟨sorted[p - 1]'hcond.2, by simp [hcond], hsorted_mono hi hcond.2 (by omega)⟩
    · intro r₂ hr₂
      split_ifs at hr₂ with h
      · simp only [Option.mem_def, Option.some.injEq] at hr₂; subst hr₂
        have htf := hspec.2.2.2 p le_rfl h
        simp only [t, h, ↓reduceDIte, Bool.not_eq_false'] at htf
        exact ⟨(hdec _).mp htf, hperm.subset (List.getElem_mem h)⟩
      · simp at hr₂
    · intro x hx hge
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hperm.symm.subset hx)
      have hpi : p ≤ i := by
        by_contra hlt; push Not at hlt
        have htt := hspec.2.2.1 i (Nat.zero_le _) hlt
        simp only [t, hi, ↓reduceDIte, Bool.not_eq_true'] at htt
        exact absurd ((hdec _).mpr hge) (by simp [htt])
      have hcond : p < sorted.length := by omega
      refine ⟨sorted[p]'hcond, by simp [hcond], hsorted_mono hcond hi hpi⟩
  refine haux _ _ ?_ ?_
  · rw [Cslib.Query.eval_lowerBoundQ]; rfl
  · have hc := Cslib.Query.countQueries_lowerBoundQ_le
      (fun {_} ↦ Cslib.Query.ProbeQuery.oracleOf t) 0 sorted.length
    rw [Nat.sub_zero] at hc
    exact hc.trans (by rw [sortReals_length])

/-- Full two-phase Matoušek randomized interpolating search:
1. Binary search on the sample `S(σ)` via `bracketFromSample` to obtain `(R₁, R₂)`.
2. Extract all universe values strictly inside `(R₁, R₂)` (passed via `extractOpen R₁ R₂`), append
   `R₂`, and binary search again to recover `d*` exactly. -/
noncomputable def matousekSearch (dec : ℝ → Bool) (sampleVals : List ℝ)
    (extractOpen : Option ℝ → Option ℝ → List ℝ) : ℝ × ℕ :=
  let (R₁, R₂, c₁) := bracketFromSample dec sampleVals
  let openVals := extractOpen R₁ R₂
  let candVals := match R₂ with | some r₂ => r₂ :: openVals | none => openVals
  let (_, R₂', c₂) := bracketFromSample dec candVals
  (R₂'.getD 0, c₁ + c₂)

/-- Exact deterministic correctness and `O(log s + log(|open| + 1))` decision-call bound for
`matousekSearch` for EVERY sample `sampleVals` (no distinctness assumption on candidates!). -/
theorem matousekSearch_spec {M : ℕ} (cand : Fin M → ℝ) (dStar : ℝ)
    (hmem : ∃ j : Fin M, cand j = dStar) (dec : ℝ → Bool)
    (hdec : ∀ r : ℝ, dec r = true ↔ dStar ≤ r)
    (sampleVals : List ℝ)
    (extractOpen : Option ℝ → Option ℝ → List ℝ)
    (hextract : ∀ R₁ R₂ x, x ∈ extractOpen R₁ R₂ ↔
      (∃ j : Fin M, cand j = x) ∧ (∀ r₁ ∈ R₁, r₁ < x) ∧ (∀ r₂ ∈ R₂, x < r₂)) :
    let res := matousekSearch dec sampleVals extractOpen
    res.1 = dStar ∧
    let (R₁, R₂, _) := bracketFromSample dec sampleVals
    res.2 ≤ Nat.log 2 sampleVals.length + Nat.log 2 ((extractOpen R₁ R₂).length + 1) + 2 := by
  dsimp only [matousekSearch]
  have hb1 := bracketFromSample_spec dec dStar hdec sampleVals
  rcases h1 : bracketFromSample dec sampleVals with ⟨R₁, R₂, c₁⟩
  rw [h1] at hb1
  dsimp only at hb1 ⊢
  set openVals := extractOpen R₁ R₂
  set candVals := match R₂ with | some r₂ => r₂ :: openVals | none => openVals
  have hb2 := bracketFromSample_spec dec dStar hdec candVals
  rcases h2 : bracketFromSample dec candVals with ⟨R₁', R₂', c₂⟩
  rw [h2] at hb2
  dsimp only at hb2 ⊢
  have hdStar_in : dStar ∈ candVals := by
    cases hR₂ : R₂ with
    | none =>
      dsimp only [candVals, openVals]; rw [hR₂]
      exact (hextract R₁ none dStar).mpr ⟨hmem, fun r₁ hr₁ ↦ (hb1.1 r₁ hr₁).1, by simp⟩
    | some r₂ =>
      dsimp only [candVals, openVals]; rw [hR₂]
      have hr₂_ge : dStar ≤ r₂ := (hb1.2.2.1 r₂ (by simp [hR₂])).1
      rcases eq_or_lt_of_le hr₂_ge with rfl | hlt
      · exact List.mem_cons_self ..
      · refine List.mem_cons_of_mem r₂ ((hextract R₁ (some r₂) dStar).mpr
          ⟨hmem, fun r₁ hr₁ ↦ (hb1.1 r₁ hr₁).1, fun r hr ↦ by
            simp only [Option.mem_def, Option.some.injEq] at hr; exact hr ▸ hlt⟩)
  obtain ⟨r₂', hr₂'_mem, hr₂'_le⟩ := hb2.2.2.2.1 dStar hdStar_in le_rfl
  have hr₂'_ge : dStar ≤ r₂' := (hb2.2.2.1 r₂' hr₂'_mem).1
  have hr₂'_eq : r₂' = dStar := le_antisymm hr₂'_le hr₂'_ge
  have hR₂'_eq : R₂' = some dStar := by
    rw [Option.mem_def] at hr₂'_mem; rwa [hr₂'_eq] at hr₂'_mem
  have hcand_len : candVals.length ≤ openVals.length + 1 := by
    cases R₂ <;> simp [candVals]
  refine ⟨by simp [hR₂'_eq], ?_⟩
  have hlog_le : Nat.log 2 candVals.length ≤ Nat.log 2 (openVals.length + 1) :=
    Nat.log_mono_right hcand_len
  have hc1 := hb1.2.2.2.2
  have hc2 := hb2.2.2.2.2
  omega

/-- Elementary telescoping inequality `(s + 1) * u^s ≤ (u + 1)^(s + 1) - u^(s + 1)` in `ℕ`. -/
private lemma mul_pow_le_succ_pow_sub (s u : ℕ) :
    u ^ (s + 1) + (s + 1) * u ^ s ≤ (u + 1) ^ (s + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hmul : (u + 1) * (u ^ (s + 1) + (s + 1) * u ^ s) ≤ (u + 1) * (u + 1) ^ (s + 1) :=
      Nat.mul_le_mul_left (u + 1) ih
    have hlhs : (u + 1) * (u ^ (s + 1) + (s + 1) * u ^ s) =
        u ^ (s + 1 + 1) + (s + 1 + 1) * u ^ (s + 1) + (s + 1) * u ^ s := by ring
    have hrhs : (u + 1) * (u + 1) ^ (s + 1) = (u + 1) ^ (s + 1 + 1) := by ring
    omega

private lemma sum_pow_le_div (M s : ℕ) :
    (s + 1) * (∑ u ∈ Finset.range M, u ^ s) ≤ M ^ (s + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Nat.mul_add]
    have hstep := mul_pow_le_succ_pow_sub s M
    omega

/-- Open-bracket candidate indices for a sample `σ : Fin s → Fin M` around threshold `d*`:
every `j : Fin M` strictly above every infeasible sample and strictly below every feasible
sample. -/
noncomputable def matousekOpenSet {M s : ℕ} (cand : Fin M → ℝ) (dStar : ℝ)
    (σ : Fin s → Fin M) : Finset (Fin M) := by
  classical
  exact Finset.univ.filter fun j ↦
    (∀ i : Fin s, cand (σ i) < dStar → cand (σ i) < cand j) ∧
    (∀ i : Fin s, dStar ≤ cand (σ i) → cand j < cand (σ i))

/-- Every open-bracket value returned by `bracketFromSample` corresponds to an index in
`matousekOpenSet`. -/
lemma mem_matousekOpenSet_of_bracket {M s : ℕ} (cand : Fin M → ℝ) (dStar : ℝ)
    (dec : ℝ → Bool) (hdec : ∀ r : ℝ, dec r = true ↔ dStar ≤ r) (σ : Fin s → Fin M) :
    let (R₁, R₂, _) := bracketFromSample dec ((List.finRange s).map fun i ↦ cand (σ i))
    ∀ j : Fin M,
      ((∀ r₁ ∈ R₁, r₁ < cand j) ∧ (∀ r₂ ∈ R₂, cand j < r₂)) →
      j ∈ matousekOpenSet cand dStar σ := by
  classical
  have hb := bracketFromSample_spec dec dStar hdec ((List.finRange s).map fun i ↦ cand (σ i))
  rcases h1 : bracketFromSample dec ((List.finRange s).map fun i ↦ cand (σ i)) with ⟨R₁, R₂, c₁⟩
  rw [h1] at hb; dsimp only at hb ⊢
  rintro j ⟨hR₁, hR₂⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_, ?_⟩
  · intro i hi
    have hmem : cand (σ i) ∈ (List.finRange s).map fun t ↦ cand (σ t) :=
      List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    obtain ⟨r₁, hr₁, hle⟩ := hb.2.1 (cand (σ i)) hmem hi
    exact lt_of_le_of_lt hle (hR₁ r₁ hr₁)
  · intro i hi
    have hmem : cand (σ i) ∈ (List.finRange s).map fun t ↦ cand (σ t) :=
      List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    obtain ⟨r₂, hr₂, hle⟩ := hb.2.2.2.1 (cand (σ i)) hmem hi
    exact lt_of_lt_of_le (hR₂ r₂ hr₂) hle

/-- **Matoušek's Randomized Interpolating Search Expectation Bound** (arbitrary ties allowed):
over a uniform random sample `σ : Fin s → Fin M`, the expected number of universe elements strictly
inside the sampled bracket `(R₁(σ), R₂(σ))` is at most `2 * M / (s + 1)`. -/
theorem matousek_expected_candidates_le {M s : ℕ} (hM : 1 ≤ M) (cand : Fin M → ℝ) (dStar : ℝ) :
    (∑ σ : Fin s → Fin M, ((matousekOpenSet cand dStar σ).card : ℝ)) /
        ((Fintype.card (Fin s → Fin M) : ℕ) : ℝ) ≤
      2 * (M : ℝ) / ((s : ℝ) + 1) := by
  classical
  have hcard_fn : Fintype.card (Fin s → Fin M) = M ^ s := by
    simp [Fintype.card_pi, Fintype.card_fin]
  rw [hcard_fn]
  have hMs_pos : (0 : ℝ) < ((M ^ s : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < M) s
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ hMs_pos hs1_pos]
  suffices hnat : (s + 1) * (∑ σ : Fin s → Fin M, (matousekOpenSet cand dStar σ).card) ≤
      2 * M * M ^ s by
    have hcast : ((∑ σ : Fin s → Fin M, (matousekOpenSet cand dStar σ).card : ℕ) : ℝ) =
        ∑ σ : Fin s → Fin M, ((matousekOpenSet cand dStar σ).card : ℝ) := by
      induction (Finset.univ : Finset (Fin s → Fin M)) using Finset.induction with
      | empty => simp
      | insert a S ha ih => simp [Finset.sum_insert ha, ih]
    have hR : ((s + 1 : ℕ) : ℝ) *
        ((∑ σ : Fin s → Fin M, (matousekOpenSet cand dStar σ).card : ℕ) : ℝ) ≤
        ((2 * M * M ^ s : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [hcast] at hR
    push_cast at hR ⊢; linarith
  let Klo (σ : Fin s → Fin M) : Finset (Fin M) :=
    Finset.univ.filter fun j ↦ cand j < dStar ∧
      ∀ i : Fin s, cand (σ i) < dStar → cand (σ i) < cand j
  let Khi (σ : Fin s → Fin M) : Finset (Fin M) :=
    Finset.univ.filter fun j ↦ dStar ≤ cand j ∧
      ∀ i : Fin s, dStar ≤ cand (σ i) → cand j < cand (σ i)
  have hsplit : ∀ σ, (matousekOpenSet cand dStar σ).card ≤ (Klo σ).card + (Khi σ).card := by
    intro σ
    refine (Finset.card_le_card fun j hj ↦ ?_).trans (Finset.card_union_le _ _)
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hj
    rcases lt_or_ge (cand j) dStar with hlt | hge
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge, h2⟩)
  have hbound_side : ∀ (S : Finset (Fin M)) (A : Fin M → Finset (Fin M))
      (f_key : Fin M → ℝ),
      (∀ j ∈ S, ∀ k ∈ S, f_key j ≤ f_key k → k ∈ A j) →
      (s + 1) * ∑ σ : Fin s → Fin M,
        (S.filter fun j ↦ ∀ i : Fin s, σ i ∉ A j).card ≤ M * M ^ s := by
    intro S A f_key hA_mono
    have hswap : ∑ σ : Fin s → Fin M, (S.filter fun j ↦ ∀ i : Fin s, σ i ∉ A j).card =
        ∑ j ∈ S, (Finset.univ.filter fun σ : Fin s → Fin M ↦ ∀ i : Fin s, σ i ∉ A j).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hswap]
    have hfiber : ∀ j : Fin M,
        (Finset.univ.filter fun σ : Fin s → Fin M ↦ ∀ i : Fin s, σ i ∉ A j).card =
        (M - (A j).card) ^ s := by
      intro j
      let comp : Finset (Fin M) := Finset.univ \ A j
      have hcomp_card : comp.card = M - (A j).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have heq : (Finset.univ.filter fun σ : Fin s → Fin M ↦ ∀ i : Fin s, σ i ∉ A j) =
          Fintype.piFinset (fun _ : Fin s ↦ comp) := by
        ext σ; simp [comp, Fintype.mem_piFinset]
      rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        hcomp_card]
    simp_rw [hfiber]
    let L : List (Fin M) := S.toList.mergeSort (fun x y ↦ decide (f_key y ≤ f_key x))
    have hL_perm : L.Perm S.toList := List.mergeSort_perm S.toList _
    have hL_nodup : L.Nodup := hL_perm.nodup_iff.mpr S.nodup_toList
    have hL_len : L.length = S.card := hL_perm.length_eq.trans S.length_toList
    have hL_pw : L.Pairwise (fun x y ↦ f_key y ≤ f_key x) := by
      have h := List.pairwise_mergeSort (le := fun x y : Fin M ↦ decide (f_key y ≤ f_key x))
        (fun _ _ _ h1 h2 ↦ decide_eq_true ((of_decide_eq_true h2).trans (of_decide_eq_true h1)))
        (fun a b ↦ by
          rcases le_total (f_key b) (f_key a) with h1 | h2
          · simp [h1]
          · simp [h2])
        S.toList
      exact h.imp fun hle ↦ of_decide_eq_true hle
    have hsum_L : ∑ j ∈ S, (M - (A j).card) ^ s =
        ∑ r : Fin L.length, (M - (A (L[r.val]'r.isLt)).card) ^ s := by
      symm
      refine Finset.sum_bij (fun (r : Fin L.length) _ ↦ L[r.val]'r.isLt)
        (fun r _ ↦ Finset.mem_toList.mp (hL_perm.subset (List.getElem_mem r.isLt)))
        (fun r₁ _ r₂ _ heq ↦ Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp heq))
        (fun j hj ↦ by
          obtain ⟨i, hi, rfl⟩ :=
            List.mem_iff_getElem.mp (hL_perm.symm.subset (Finset.mem_toList.mpr hj))
          exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsum_L]
    have hcard_ge : ∀ r : Fin L.length, r.val + 1 ≤ (A (L[r.val]'r.isLt)).card := by
      intro r
      let pref : Finset (Fin M) := (Finset.range (r.val + 1)).attach.image
        fun t ↦ L[t.1]'(by have := Finset.mem_range.mp t.2; omega)
      have hpref_sub : pref ⊆ A (L[r.val]'r.isLt) := by
        intro k hk
        obtain ⟨⟨t, ht⟩, _, rfl⟩ := Finset.mem_image.mp hk
        have htr : t ≤ r.val := by have := Finset.mem_range.mp ht; omega
        have htS : L[t]'(by omega) ∈ S := Finset.mem_toList.mp (hL_perm.subset (List.getElem_mem _))
        have hrS : L[r.val]'r.isLt ∈ S :=
          Finset.mem_toList.mp (hL_perm.subset (List.getElem_mem _))
        have hkey : f_key (L[r.val]'r.isLt) ≤ f_key (L[t]'(by omega)) := by
          rcases eq_or_lt_of_le htr with h | h
          · simp [h]
          · exact List.pairwise_iff_getElem.mp hL_pw t r.val (by omega) r.isLt h
        exact hA_mono _ hrS _ htS hkey
      have hpref_card : pref.card = r.val + 1 := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro ⟨t₁, ht1⟩ ⟨t₂, ht2⟩ heq
          exact Subtype.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp heq)
      exact hpref_card ▸ Finset.card_le_card hpref_sub
    have hsum_le : ∑ r : Fin L.length, (M - (A (L[r.val]'r.isLt)).card) ^ s ≤
        ∑ u ∈ Finset.range M, u ^ s := by
      have hS_le_M : L.length ≤ M := hL_len ▸ (S.card_le_univ.trans (by simp))
      calc ∑ r : Fin L.length, (M - (A (L[r.val]'r.isLt)).card) ^ s
          ≤ ∑ r : Fin L.length, (M - 1 - r.val) ^ s :=
            Finset.sum_le_sum fun r _ ↦ Nat.pow_le_pow_left (by have := hcard_ge r; omega) s
        _ ≤ ∑ u ∈ Finset.range M, u ^ s := by
            have hinj : Function.Injective (fun r : Fin L.length ↦ M - 1 - r.val) := by
              intro r₁ r₂ heq; dsimp only at heq; exact Fin.ext (by omega)
            have hsub : (Finset.univ : Finset (Fin L.length)).image (fun r ↦ M - 1 - r.val) ⊆
                Finset.range M := by
              intro u hu
              obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hu
              exact Finset.mem_range.mpr (by omega)
            calc ∑ r : Fin L.length, (M - 1 - r.val) ^ s
                = ∑ u ∈ (Finset.univ : Finset (Fin L.length)).image (fun r ↦ M - 1 - r.val),
                    u ^ s := (Finset.sum_image (f := fun u ↦ u ^ s)
                      (fun r₁ _ r₂ _ h ↦ hinj h)).symm
              _ ≤ ∑ u ∈ Finset.range M, u ^ s :=
                  Finset.sum_le_sum_of_subset hsub
    calc (s + 1) * ∑ r : Fin L.length, (M - (A (L[r.val]'r.isLt)).card) ^ s
        ≤ (s + 1) * ∑ u ∈ Finset.range M, u ^ s := Nat.mul_le_mul_left _ hsum_le
      _ ≤ M ^ (s + 1) := sum_pow_le_div M s
      _ = M * M ^ s := by ring
  have hlo : (s + 1) * ∑ σ : Fin s → Fin M, (Klo σ).card ≤ M * M ^ s := by
    let Slo : Finset (Fin M) := Finset.univ.filter fun j ↦ cand j < dStar
    let Alo (j : Fin M) : Finset (Fin M) :=
      Finset.univ.filter fun k ↦ cand j ≤ cand k ∧ cand k < dStar
    have heq : ∀ σ, Klo σ = Slo.filter fun j ↦ ∀ i : Fin s, σ i ∉ Alo j := by
      intro σ; ext j; simp only [Klo, Slo, Alo, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hj, hall⟩
        refine ⟨hj, fun i hi ↦ ?_⟩
        exact not_le.mpr (hall i hi.2) hi.1
      · rintro ⟨hj, hall⟩
        refine ⟨hj, fun i hi ↦ ?_⟩
        by_contra hle; push Not at hle
        exact hall i ⟨hle, hi⟩
    simp_rw [heq]
    exact hbound_side Slo Alo cand fun j hj k hk hle ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hle, (Finset.mem_filter.mp hk).2⟩
  have hhi : (s + 1) * ∑ σ : Fin s → Fin M, (Khi σ).card ≤ M * M ^ s := by
    let Shi : Finset (Fin M) := Finset.univ.filter fun j ↦ dStar ≤ cand j
    let Ahi (j : Fin M) : Finset (Fin M) :=
      Finset.univ.filter fun k ↦ dStar ≤ cand k ∧ cand k ≤ cand j
    have heq : ∀ σ, Khi σ = Shi.filter fun j ↦ ∀ i : Fin s, σ i ∉ Ahi j := by
      intro σ; ext j; simp only [Khi, Shi, Ahi, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hj, hall⟩
        refine ⟨hj, fun i hi ↦ ?_⟩
        exact not_le.mpr (hall i hi.1) hi.2
      · rintro ⟨hj, hall⟩
        refine ⟨hj, fun i hi ↦ ?_⟩
        by_contra hle; push Not at hle
        exact hall i ⟨hi, hle⟩
    simp_rw [heq]
    exact hbound_side Shi Ahi (fun j ↦ -cand j) fun j hj k hk hle ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, (Finset.mem_filter.mp hk).2, by linarith⟩
  have hsum_split : ∑ σ : Fin s → Fin M, (matousekOpenSet cand dStar σ).card ≤
      (∑ σ : Fin s → Fin M, (Klo σ).card) + (∑ σ : Fin s → Fin M, (Khi σ).card) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun σ _ ↦ hsplit σ
  have hmul_le : (s + 1) * ∑ σ : Fin s → Fin M, (matousekOpenSet cand dStar σ).card ≤
      (s + 1) * ∑ σ : Fin s → Fin M, (Klo σ).card +
      (s + 1) * ∑ σ : Fin s → Fin M, (Khi σ).card := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hsum_split
  have h2M : 2 * M * M ^ s = M * M ^ s + M * M ^ s := by ring
  omega

end Papers.arxiv_2404_04065
