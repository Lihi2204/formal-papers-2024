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

public import Papers.arxiv_2405_18754.Defs
public import CslibFrontier.Algorithms.Lean.Query.Submodular.ValueQuery
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Data.List.EraseDups
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The GIST Algorithm and Approximation Guarantees

Formalizes Algorithm 1 (`alg:gist`), Lemma 3.2 (`lem:submod_k_centers_guarantee`),
Theorem 3.1 (`thm:submod_main_approx_theorem`, both the `1/2 - ε` approximation guarantee and
the `O(n k log_{1+ε}(1/ε))` submodular value-oracle complexity in `FreeM (ValueQuery α ℝ)`),
Lemma C.1 (`lem:k_centers_guarantee_linear`), and Theorem 3.3 (`thm:linear_approximation_ratio`,
the `2/3 - ε` approximation guarantee for linear utilities) of `arXiv:2405.18754`.

## Main definitions

* `Papers.arxiv_2405_18754.greedyIndependentSet`,
  `Papers.arxiv_2405_18754.greedyIndependentSetM`: pure and value-oracle monadic
  `GreedyIndependentSet` subroutine (Algorithm 1).
* `Papers.arxiv_2405_18754.gistThresholds`: the geometric distance-threshold grid `D`.
* `Papers.arxiv_2405_18754.gist`, `Papers.arxiv_2405_18754.gistM`: pure and value-oracle
  monadic `GIST` algorithm (Algorithm 1).

## Main results

* `Papers.arxiv_2405_18754.greedyIndependentSet_submod_guarantee` (Lemma 3.2):
  `g(T) ≥ g(S_d^*) / 2` for `d' ≤ d / 2` and monotone nonnegative submodular `g`.
* `Papers.arxiv_2405_18754.gist_submod_approx` & `Papers.arxiv_2405_18754.gistM_queryCount_bigO`
  (Theorem 3.1): `(1/2 - ε)`-approximation guarantee and `O(n k log_{1+ε}(1/ε))` value-oracle
  query complexity of `GIST`.
* `Papers.arxiv_2405_18754.greedyIndependentSet_linear_guarantee` (Lemma C.1):
  `w(T) ≥ w(S_d^*)` for `d' ≤ d / 2` and nonnegative linear `g(S) = ∑ v ∈ S, w(v)`.
* `Papers.arxiv_2405_18754.gist_linear_approx` (Theorem 3.3):
  `(2/3 - ε)`-approximation guarantee of `GIST` for linear utilities.
-/

public section

namespace Papers.arxiv_2405_18754

open Cslib Cslib.Algorithms.Lean.Submodular Cslib.Query

/-! ### `GreedyIndependentSet` subroutine (Algorithm 1) -/

section GreedyIndependentSet

variable {α : Type*} [PseudoMetricSpace α] [DecidableEq α]

/-- Distance-threshold candidate filter: elements `v ∈ u \ S` at distance at least `d` from
every point already in `S`. -/
noncomputable def indepCandidates (u : List α) (S : Finset α) (d : ℝ) : List α :=
  u.filter fun v ↦ decide (v ∉ S ∧ ∀ s ∈ S, d ≤ dist v s)

/-- Membership characterization for `indepCandidates`. -/
theorem mem_indepCandidates_iff {u : List α} {S : Finset α} {d : ℝ} {v : α} :
    v ∈ indepCandidates u S d ↔ v ∈ u ∧ v ∉ S ∧ ∀ s ∈ S, d ≤ dist v s := by
  simp [indepCandidates]

/-- One greedy selection step on the intersection graph `G_d(V)`: returns the candidate `t`
maximizing `g (insert t S)` (equivalently `marginalGain g S t`), or `none` if no candidate
remains. -/
noncomputable def greedyIndepStep (u : List α) (g : Finset α → ℝ) (d : ℝ)
    (S : Finset α) : Option α :=
  match indepCandidates u S d with
  | [] => none
  | c₀ :: cs => some (scanCandidates g S c₀ (g (insert c₀ S)) cs).1

/-- Selection-order trace loop for `GreedyIndependentSet`: appends at most `k` selected elements
to `acc`. -/
noncomputable def greedyIndepTraceLoop (u : List α) (g : Finset α → ℝ) (d : ℝ) :
    ℕ → List α → List α
  | 0, acc => acc
  | k + 1, acc =>
    match greedyIndepStep u g d acc.toFinset with
    | none => acc
    | some t => greedyIndepTraceLoop u g d k (acc ++ [t])

/-- The ordered list of points selected by `GreedyIndependentSet(V, g, d, k)`. -/
noncomputable def greedyIndepTrace (xs : List α) (g : Finset α → ℝ) (d : ℝ) (k : ℕ) : List α :=
  greedyIndepTraceLoop xs.eraseDups g d k []

/-- Algorithm 1 subroutine `GreedyIndependentSet(V, g, d, k)`. -/
noncomputable def greedyIndependentSet (xs : List α) (g : Finset α → ℝ) (d : ℝ) (k : ℕ) :
    Finset α :=
  (greedyIndepTrace xs g d k).toFinset

/-- Loop invariant for `greedyIndepTraceLoop`: tracks `Nodup`, membership in `u`, pairwise
distance `≥ d`, step-by-step greedy maximality, and termination maximality. -/
private structure TraceInv (u : List α) (g : Finset α → ℝ) (d : ℝ) (acc : List α) : Prop where
  nodup : acc.Nodup
  mem_u : ∀ x ∈ acc, x ∈ u
  indep : ∀ (i j : ℕ) (hi : i < acc.length) (hj : j < acc.length),
    i ≠ j → d ≤ dist acc[i] acc[j]
  greedy : ∀ (i : ℕ) (hi : i < acc.length) (v : α),
    v ∈ u → v ∉ (acc.take i).toFinset →
    (∀ s ∈ (acc.take i).toFinset, d ≤ dist v s) →
    g (insert v (acc.take i).toFinset) ≤ g (insert acc[i] (acc.take i).toFinset)

private theorem traceInv_nil (u : List α) (g : Finset α → ℝ) (d : ℝ) :
    TraceInv u g d [] where
  nodup := List.nodup_nil
  mem_u _ h := absurd h List.not_mem_nil
  indep _ _ hi _ _ := absurd hi (Nat.not_lt_zero _)
  greedy _ hi _ _ _ _ := absurd hi (Nat.not_lt_zero _)

private theorem greedyIndepStep_some {u : List α} {g : Finset α → ℝ} {d : ℝ}
    {S : Finset α} {t : α} (h : greedyIndepStep u g d S = some t) :
    t ∈ u ∧ t ∉ S ∧ (∀ s ∈ S, d ≤ dist t s) ∧
      ∀ v ∈ u, v ∉ S → (∀ s ∈ S, d ≤ dist v s) →
        g (insert v S) ≤ g (insert t S) := by
  unfold greedyIndepStep at h
  cases hcand : indepCandidates u S d with
  | nil => rw [hcand] at h; cases h
  | cons c₀ cs =>
    rw [hcand] at h
    injection h with ht
    have hfst := scanCandidates_fst_mem g S c₀ (g (insert c₀ S)) cs
    have hsnd := scanCandidates_snd_eq g S (best := c₀) rfl cs
    have hle0 := le_scanCandidates_snd g S c₀ (g (insert c₀ S)) cs
    have hle := forall_le_scanCandidates_snd g S c₀ (g (insert c₀ S)) cs
    have ht_mem : t ∈ indepCandidates u S d := by
      rw [hcand, ← ht]; exact hfst
    obtain ⟨htu, htS, htd⟩ := mem_indepCandidates_iff.1 ht_mem
    refine ⟨htu, htS, htd, fun v hvu hvS hvd ↦ ?_⟩
    have hv_cand : v ∈ c₀ :: cs := by
      rw [← hcand]; exact mem_indepCandidates_iff.2 ⟨hvu, hvS, hvd⟩
    rw [← ht, ← hsnd]
    rcases List.mem_cons.1 hv_cand with rfl | hv_cs
    · exact hle0
    · exact hle v hv_cs

private theorem greedyIndepStep_none {u : List α} {g : Finset α → ℝ} {d : ℝ}
    {S : Finset α} (h : greedyIndepStep u g d S = none) :
    ∀ v ∈ u, v ∈ S ∨ ∃ s ∈ S, dist v s < d := by
  unfold greedyIndepStep at h
  cases hcand : indepCandidates u S d with
  | cons c₀ cs => rw [hcand] at h; cases h
  | nil =>
    intro v hvu
    by_contra hnot
    push Not at hnot
    have hmem : v ∈ indepCandidates u S d := mem_indepCandidates_iff.2 ⟨hvu, hnot.1, hnot.2⟩
    rw [hcand] at hmem
    exact List.not_mem_nil hmem

private theorem traceInv_append {u : List α} {g : Finset α → ℝ} {d : ℝ} {acc : List α} {t : α}
    (hinv : TraceInv u g d acc) (hstep : greedyIndepStep u g d acc.toFinset = some t) :
    TraceInv u g d (acc ++ [t]) := by
  obtain ⟨htu, htS, htd, hmax⟩ := greedyIndepStep_some hstep
  have ht_not_mem : t ∉ acc := by simpa using htS
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact List.nodup_append.2 ⟨hinv.nodup, List.nodup_singleton t, fun x hx y hy ↦ by
      simp only [List.mem_singleton] at hy; subst hy; exact fun heq ↦ ht_not_mem (heq ▸ hx)⟩
  · intro x hx
    rcases List.mem_append.1 hx with hx' | hx'
    · exact hinv.mem_u x hx'
    · simp only [List.mem_singleton] at hx'; exact hx' ▸ htu
  · intro i j hi hj hij
    rw [List.length_append, List.length_singleton] at hi hj
    by_cases hi' : i < acc.length
    · by_cases hj' : j < acc.length
      · rw [List.getElem_append_left hi', List.getElem_append_left hj']
        exact hinv.indep i j hi' hj' hij
      · have hj_eq : j = acc.length := by omega
        subst hj_eq
        rw [List.getElem_append_left hi', List.getElem_append_right (le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        rw [dist_comm]
        exact htd acc[i] (List.mem_toFinset.2 (List.getElem_mem hi'))
    · have hi_eq : i = acc.length := by omega
      subst hi_eq
      have hj' : j < acc.length := by omega
      rw [List.getElem_append_right (le_refl _), List.getElem_append_left hj']
      simp only [Nat.sub_self, List.getElem_cons_zero]
      exact htd acc[j] (List.mem_toFinset.2 (List.getElem_mem hj'))
  · intro i hi v hvu hvS hvd
    rw [List.length_append, List.length_singleton] at hi
    by_cases hi' : i < acc.length
    · have htake : (acc ++ [t]).take i = acc.take i := List.take_append_of_le_length hi'.le
      rw [htake] at hvS hvd ⊢
      rw [List.getElem_append_left hi']
      exact hinv.greedy i hi' v hvu hvS hvd
    · have hi_eq : i = acc.length := by omega
      subst hi_eq
      have htake : (acc ++ [t]).take acc.length = acc := by simp
      rw [htake] at hvS hvd ⊢
      rw [List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      exact hmax v hvu hvS hvd

private theorem greedyIndepTraceLoop_spec (u : List α) (g : Finset α → ℝ) (d : ℝ) :
    ∀ (k : ℕ) (acc : List α), TraceInv u g d acc →
      let tr := greedyIndepTraceLoop u g d k acc
      TraceInv u g d tr ∧ tr.length ≤ acc.length + k ∧
        (tr.length < acc.length + k → ∀ v ∈ u, v ∈ tr.toFinset ∨ ∃ s ∈ tr.toFinset, dist v s < d)
  | 0, acc, hinv =>
      ⟨hinv, by simp [greedyIndepTraceLoop], fun h ↦ by simp [greedyIndepTraceLoop] at h⟩
  | k + 1, acc, hinv => by
    unfold greedyIndepTraceLoop
    cases hstep : greedyIndepStep u g d acc.toFinset with
    | none =>
      dsimp only
      refine ⟨hinv, by omega, fun _ ↦ greedyIndepStep_none hstep⟩
    | some t =>
      dsimp only
      have hinv' := traceInv_append hinv hstep
      have ih := greedyIndepTraceLoop_spec u g d k (acc ++ [t]) hinv'
      simp only [List.length_append, List.length_singleton] at ih
      refine ⟨ih.1, by omega, fun hlt ↦ ih.2.2 (by omega)⟩

/-- `greedyIndependentSet` outputs a subset of `xs.toFinset`. -/
theorem greedyIndependentSet_subset (xs : List α) (g : Finset α → ℝ) (d : ℝ) (k : ℕ) :
    greedyIndependentSet xs g d k ⊆ xs.toFinset := by
  intro x hx
  have hspec := greedyIndepTraceLoop_spec xs.eraseDups g d k [] (traceInv_nil _ _ _)
  have hmem := hspec.1.mem_u x (List.mem_toFinset.1 hx)
  exact List.mem_toFinset.2 (List.mem_eraseDups.1 hmem)

/-- `greedyIndependentSet` outputs a set of cardinality at most `k`. -/
theorem card_greedyIndependentSet_le (xs : List α) (g : Finset α → ℝ) (d : ℝ) (k : ℕ) :
    (greedyIndependentSet xs g d k).card ≤ k := by
  have hspec := greedyIndepTraceLoop_spec xs.eraseDups g d k [] (traceInv_nil _ _ _)
  calc (greedyIndependentSet xs g d k).card
      ≤ (greedyIndepTrace xs g d k).length := List.toFinset_card_le _
    _ ≤ 0 + k := hspec.2.1
    _ = k := Nat.zero_add k

/-- `greedyIndependentSet` outputs an independent set of the intersection graph `G_d(V)`. -/
theorem greedyIndependentSet_isIndepSet (xs : List α) (g : Finset α → ℝ) (d : ℝ) (k : ℕ) :
    (intersectionGraph xs.toFinset d).IsIndepSet (greedyIndependentSet xs g d k : Set α) := by
  rw [isIndepSet_intersectionGraph_iff (greedyIndependentSet_subset xs g d k)]
  have hspec := greedyIndepTraceLoop_spec xs.eraseDups g d k [] (traceInv_nil _ _ _)
  intro u hu v hv huv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 hu)
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 hv)
  have hij : i ≠ j := fun h ↦ huv (by subst h; rfl)
  exact hspec.1.indep i j hi hj hij

/-- Consequently, when `d ≤ diameter V`, `greedyIndependentSet` has diversity at least `d`. -/
theorem le_diversity_greedyIndependentSet (xs : List α) (g : Finset α → ℝ) {d : ℝ}
    (hd : d ≤ diameter xs.toFinset) (k : ℕ) :
    d ≤ diversity xs.toFinset (greedyIndependentSet xs g d k) :=
  le_diversity_of_isIndepSet (greedyIndependentSet_subset xs g d k)
    (greedyIndependentSet_isIndepSet xs g d k) (Or.inl hd)

/-- At distance threshold `d = 0`, `greedyIndependentSet` coincides with classic
`submodularGreedy` (Algorithm 1, Line 2). -/
private theorem greedyIndepTraceLoop_zero_toFinset (u : List α) (g : Finset α → ℝ) :
    ∀ (k : ℕ) (acc : List α),
      (greedyIndepTraceLoop u g 0 k acc).toFinset = submodularGreedyLoop g u k acc.toFinset
  | 0, acc => rfl
  | k + 1, acc => by
    have hfilt : indepCandidates u acc.toFinset 0 = u.filter (· ∉ acc.toFinset) := by
      unfold indepCandidates
      congr 1; funext v
      simp [dist_nonneg]
    unfold greedyIndepTraceLoop greedyIndepStep submodularGreedyLoop submodularGreedyStep
    rw [hfilt]
    cases hfl : u.filter (· ∉ acc.toFinset) with
    | nil =>
      clear hfilt
      induction k with
      | zero => rfl
      | succ m ih =>
        unfold submodularGreedyLoop submodularGreedyStep
        rw [hfl]
        exact ih
    | cons c₀ cs =>
      dsimp only
      rw [greedyIndepTraceLoop_zero_toFinset u g k (acc ++ [_])]
      simp

theorem greedyIndependentSet_zero_eq_submodularGreedy (xs : List α) (g : Finset α → ℝ) (k : ℕ) :
    greedyIndependentSet xs g 0 k = submodularGreedy g xs k := by
  unfold greedyIndependentSet greedyIndepTrace submodularGreedy
  simpa using greedyIndepTraceLoop_zero_toFinset xs.eraseDups g k []

/-! ### Shared charging injection and telescoping sum (for Lemmas 3.2 and C.1) -/

omit [PseudoMetricSpace α] in
/-- Telescoping sum of marginal gains along a duplicate-free list. -/
private theorem sum_marginalGain_trace (g : Finset α → ℝ) :
    ∀ (tr : List α), tr.Nodup →
      ∑ i : Fin tr.length, marginalGain g (tr.take i.1).toFinset tr[i.1] =
        g tr.toFinset - g ∅ := by
  intro tr
  refine List.reverseRecOn tr ?_ ?_
  · intro _; simp
  · intro l a ih hnodup
    have hnodup_l : l.Nodup := (List.nodup_append.1 hnodup).1
    have ha_not_l : a ∉ l := by
      intro ha
      exact (List.nodup_append.1 hnodup).2.2 a ha a (List.mem_singleton_self a) rfl
    have hlen : (l ++ [a]).length = l.length + 1 := by simp
    have hsum_split :
        ∑ i : Fin (l ++ [a]).length,
            marginalGain g ((l ++ [a]).take i.1).toFinset (l ++ [a])[i.1] =
          (∑ i : Fin l.length, marginalGain g (l.take i.1).toFinset l[i.1]) +
            marginalGain g l.toFinset a := by
      let e : Fin (l.length + 1) ≃ Fin (l ++ [a]).length := finCongr hlen.symm
      rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have htake : (l ++ [a]).take i.1 = l.take i.1 := List.take_append_of_le_length i.2.le
        have hget : (l ++ [a])[i.1]'(by simp) = l[i.1] := List.getElem_append_left i.2
        simp only [e, finCongr_apply, Fin.val_cast, Fin.val_castSucc, htake, hget]
      · have htake : (l ++ [a]).take l.length = l := by simp
        have hget : (l ++ [a])[l.length]'(by simp) = a := by simp
        simp only [e, finCongr_apply, Fin.val_cast, Fin.val_last, htake, hget]
    rw [hsum_split, ih hnodup_l]
    have hfin : (l ++ [a]).toFinset = insert a l.toFinset := by
      ext x; simp
    rw [hfin, marginalGain]
    ring

/-- Core injective charging map `h : S → Fin tr.length` shared by Lemma 3.2 and Lemma C.1.
Every `s ∈ S` is mapped injectively to a selection index `i = h(s)` such that `s` was an eligible
candidate immediately before `tr[i]` was selected. -/
private theorem exists_charging_injection {xs : List α} {g : Finset α → ℝ} {d d' : ℝ} {k : ℕ}
    {S : Finset α} (hSV : S ⊆ xs.toFinset) (hSk : S.card ≤ k)
    (hSdiv : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → d ≤ dist u v)
    (hdd' : d' ≤ d / 2) :
    let tr := greedyIndepTrace xs g d' k
    ∃ h : {s // s ∈ S} → Fin tr.length,
      Function.Injective h ∧
      ∀ s : {s // s ∈ S},
        s.1 ∉ (tr.take (h s).1).toFinset ∧
        (∀ x ∈ (tr.take (h s).1).toFinset, d' ≤ dist s.1 x) ∧
        marginalGain g (tr.take (h s).1).toFinset s.1 ≤
          marginalGain g (tr.take (h s).1).toFinset tr[(h s).1] := by
  classical
  set u := xs.eraseDups
  set tr := greedyIndepTrace xs g d' k
  have hspec := greedyIndepTraceLoop_spec u g d' k [] (traceInv_nil u g d')
  change TraceInv u g d' tr ∧ tr.length ≤ 0 + k ∧
    (tr.length < 0 + k → ∀ v ∈ u, v ∈ tr.toFinset ∨ ∃ s ∈ tr.toFinset, dist v s < d') at hspec
  -- Coverage predicate: index i covers s if s = tr[i] or dist tr[i] s < d'.
  let covers (i : Fin tr.length) (s : α) : Prop := s = tr[i.1] ∨ dist tr[i.1] s < d'
  -- Step 1: Each index i covers at most one element of S.
  have hcover_uniq : ∀ (i : Fin tr.length) {s₁ s₂ : α},
      s₁ ∈ S → s₂ ∈ S → covers i s₁ → covers i s₂ → s₁ = s₂ := by
    intro i s₁ s₂ hs₁ hs₂ hc₁ hc₂
    by_contra hne
    have hdist : d ≤ dist s₁ s₂ := hSdiv s₁ hs₁ s₂ hs₂ hne
    by_cases hd'pos : 0 < d'
    · have h1 : dist tr[i.1] s₁ < d' := by
        rcases hc₁ with rfl | hlt
        · simpa [dist_self] using hd'pos
        · exact hlt
      have h2 : dist tr[i.1] s₂ < d' := by
        rcases hc₂ with rfl | hlt
        · simpa [dist_self] using hd'pos
        · exact hlt
      have htri : dist s₁ s₂ ≤ dist s₁ tr[i.1] + dist tr[i.1] s₂ := dist_triangle s₁ tr[i.1] s₂
      rw [dist_comm s₁ tr[i.1]] at htri
      linarith
    · push Not at hd'pos
      have heq1 : s₁ = tr[i.1] := hc₁.resolve_right (not_lt.2 (hd'pos.trans dist_nonneg))
      have heq2 : s₂ = tr[i.1] := hc₂.resolve_right (not_lt.2 (hd'pos.trans dist_nonneg))
      exact hne (heq1.trans heq2.symm)
  -- Step 2: Partition S into covered and uncovered elements.
  let Scov : Finset α := S.filter fun s ↦ ∃ i : Fin tr.length, covers i s
  let Suncov : Finset α := S.filter fun s ↦ ¬ ∃ i : Fin tr.length, covers i s
  -- Minimum covering index for each s ∈ Scov.
  let minIdx (s : α) (hs : ∃ i : Fin tr.length, covers i s) : Fin tr.length :=
    have hex : ∃ n : ℕ, ∃ hn : n < tr.length, covers ⟨n, hn⟩ s := by
      obtain ⟨⟨n, hn⟩, hc⟩ := hs; exact ⟨n, hn, hc⟩
    ⟨Nat.find hex, (Nat.find_spec hex).1⟩
  have hmin_covers : ∀ s (hs : ∃ i : Fin tr.length, covers i s), covers (minIdx s hs) s := by
    intro s hs
    exact (Nat.find_spec (p := fun n ↦ ∃ hn : n < tr.length, covers ⟨n, hn⟩ s)
      (by obtain ⟨⟨n, hn⟩, hc⟩ := hs; exact ⟨n, hn, hc⟩)).2
  have hmin_least : ∀ s (hs : ∃ i : Fin tr.length, covers i s) (j : ℕ) (hj : j < (minIdx s hs).1),
      ¬ covers ⟨j, hj.trans (minIdx s hs).2⟩ s := by
    intro s hs j hj hc
    have hlt := Nat.find_min
      (H := (by obtain ⟨⟨n, hn⟩, hc'⟩ := hs; exact ⟨n, hn, hc'⟩ :
        ∃ n, ∃ hn : n < tr.length, covers ⟨n, hn⟩ s)) hj
    exact hlt ⟨hj.trans (minIdx s hs).2, hc⟩
  -- Injection on Scov.
  let fCov : {s // s ∈ Scov} → Fin tr.length :=
    fun s ↦ minIdx s.1 (Finset.mem_filter.1 s.2).2
  have hfCov_inj : Function.Injective fCov := by
    intro s₁ s₂ heq
    apply Subtype.ext
    have hs₁ := (Finset.mem_filter.1 s₁.2).1
    have hs₂ := (Finset.mem_filter.1 s₂.2).1
    have hc₁ : covers (fCov s₁) s₁.1 := hmin_covers s₁.1 (Finset.mem_filter.1 s₁.2).2
    have hc₂ : covers (fCov s₂) s₂.1 := hmin_covers s₂.1 (Finset.mem_filter.1 s₂.2).2
    rw [heq] at hc₁
    exact hcover_uniq (fCov s₂) hs₁ hs₂ hc₁ hc₂
  let used : Finset (Fin tr.length) := Finset.univ.image fCov
  let unused : Finset (Fin tr.length) := Finset.univ \ used
  have hcard_used : used.card = Scov.card := by
    rw [Finset.card_image_of_injective _ hfCov_inj, Finset.card_univ, Fintype.card_coe]
  have hcard_unused : unused.card = tr.length - Scov.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hcard_used]
  have hcard_split : Scov.card + Suncov.card = S.card :=
    Finset.card_filter_add_card_filter_not _
  -- Step 3: If Suncov is nonempty, then tr.length = k, so |Suncov| ≤ |unused|.
  have hcard_uncov : Suncov.card ≤ unused.card := by
    rcases Suncov.eq_empty_or_nonempty with hemp | ⟨s₀, hs₀⟩
    · simp [hemp]
    · obtain ⟨hs₀S, hs₀_not⟩ := Finset.mem_filter.1 hs₀
      have hlen_ge : k ≤ tr.length := by
        by_contra hlt
        push Not at hlt
        have hs₀u : s₀ ∈ u := List.mem_eraseDups.2 (List.mem_toFinset.1 (hSV hs₀S))
        rcases hspec.2.2 (by omega) s₀ hs₀u with hmem | ⟨x, hx, hdist⟩
        · obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 hmem)
          exact hs₀_not ⟨⟨i, hi⟩, Or.inl heq.symm⟩
        · obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 hx)
          exact hs₀_not ⟨⟨i, hi⟩, Or.inr (by rw [heq, dist_comm]; exact hdist)⟩
      omega
  -- Build an injection from Suncov into unused via Fin equivalences.
  let eUncov : {s // s ∈ Suncov} ≃ Fin Suncov.card := Finset.equivFin Suncov
  let eUnused : {i // i ∈ unused} ≃ Fin unused.card := Finset.equivFin unused
  let fUncov : {s // s ∈ Suncov} → Fin tr.length :=
    fun s ↦ (eUnused.symm ⟨(eUncov s).1, (eUncov s).2.trans_le hcard_uncov⟩).1
  have hfUncov_mem : ∀ s, fUncov s ∈ unused := fun s ↦ (eUnused.symm _).2
  have hfUncov_inj : Function.Injective fUncov := by
    intro s₁ s₂ heq
    have h1 := eUnused.symm.injective (Subtype.ext heq)
    have h2 : (eUncov s₁).1 = (eUncov s₂).1 := congrArg (fun x : Fin unused.card ↦ x.1) h1
    exact eUncov.injective (Fin.ext h2)
  -- Combine fCov and fUncov into h : {s // s ∈ S} → Fin tr.length.
  let h : {s // s ∈ S} → Fin tr.length := fun s ↦
    if hs : ∃ i : Fin tr.length, covers i s.1 then
      fCov ⟨s.1, Finset.mem_filter.2 ⟨s.2, hs⟩⟩
    else
      fUncov ⟨s.1, Finset.mem_filter.2 ⟨s.2, hs⟩⟩
  refine ⟨h, ?_, ?_⟩
  · intro s₁ s₂ heq
    dsimp only [h] at heq
    split_ifs at heq with h₁ h₂ h₂
    · have h' : s₁.1 = s₂.1 :=
        congrArg (fun x : {y // y ∈ Scov} ↦ x.1) (hfCov_inj heq)
      exact Subtype.ext h'
    · have hmem_used : fCov ⟨s₁.1, Finset.mem_filter.2 ⟨s₁.2, h₁⟩⟩ ∈ used :=
        Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hmem_unused : fUncov ⟨s₂.1, Finset.mem_filter.2 ⟨s₂.2, h₂⟩⟩ ∈ unused :=
        hfUncov_mem _
      rw [← heq] at hmem_unused
      exact absurd hmem_used (Finset.mem_sdiff.1 hmem_unused).2
    · have hmem_used : fCov ⟨s₂.1, Finset.mem_filter.2 ⟨s₂.2, h₂⟩⟩ ∈ used :=
        Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hmem_unused : fUncov ⟨s₁.1, Finset.mem_filter.2 ⟨s₁.2, h₁⟩⟩ ∈ unused :=
        hfUncov_mem _
      rw [heq] at hmem_unused
      exact absurd hmem_used (Finset.mem_sdiff.1 hmem_unused).2
    · have h' : s₁.1 = s₂.1 :=
        congrArg (fun x : {y // y ∈ Suncov} ↦ x.1) (hfUncov_inj heq)
      exact Subtype.ext h'
  · intro s
    have hnot_cov_before : ∀ (j : ℕ) (hj : j < (h s).1),
        ¬ covers ⟨j, hj.trans (h s).2⟩ s.1 := by
      intro j hj
      by_cases hs : ∃ i : Fin tr.length, covers i s.1
      · have hj' : j < (minIdx s.1 hs).1 := by
          simpa only [h, dite_eq_left hs, fCov] using hj
        exact hmin_least s.1 hs j hj'
      · exact fun hc ↦ hs ⟨⟨j, hj.trans (h s).2⟩, hc⟩
    have hnot_mem : s.1 ∉ (tr.take (h s).1).toFinset := by
      intro hmem
      obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 hmem)
      rw [List.length_take] at hj
      have hj_lt : j < (h s).1 := lt_of_lt_of_le hj (Nat.min_le_left _ _)
      rw [List.getElem_take] at heq
      exact hnot_cov_before j hj_lt (Or.inl heq.symm)
    have hdist_ge : ∀ x ∈ (tr.take (h s).1).toFinset, d' ≤ dist s.1 x := by
      intro x hx
      obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 hx)
      rw [List.length_take] at hj
      have hj_lt : j < (h s).1 := lt_of_lt_of_le hj (Nat.min_le_left _ _)
      rw [List.getElem_take] at heq
      have hnc := hnot_cov_before j hj_lt
      rw [← heq, dist_comm]
      exact not_lt.1 fun hlt ↦ hnc (Or.inr hlt)
    have hsu : s.1 ∈ u := List.mem_eraseDups.2 (List.mem_toFinset.1 (hSV s.2))
    have hgreedy := hspec.1.greedy (h s).1 (h s).2 s.1 hsu hnot_mem hdist_ge
    refine ⟨hnot_mem, hdist_ge, ?_⟩
    unfold marginalGain
    linarith

/-! ### Lemma 3.2 and Lemma C.1 -/

/-- **Lemma 3.2 (`lem:submod_k_centers_guarantee`)**: Let `S` be any subset of `V` of size at most
`k` with pairwise distances at least `d` (in particular any maximum-value `S_d^*` with
`div(S_d^*) ≥ d`). If `T = GreedyIndependentSet(V, g, d', k)` and `d' ≤ d / 2`, then
`g(T) ≥ g(S) / 2`. -/
theorem greedyIndependentSet_submod_guarantee {xs : List α} {g : Finset α → ℝ}
    (hsub : IsSubmodular g) (hmono : Monotone g) (hg0 : 0 ≤ g ∅)
    {d d' : ℝ} (hdd' : d' ≤ d / 2) {k : ℕ} {S : Finset α}
    (hSV : S ⊆ xs.toFinset) (hSk : S.card ≤ k)
    (hSdiv : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → d ≤ dist u v) :
    g S / 2 ≤ g (greedyIndependentSet xs g d' k) := by
  set tr := greedyIndepTrace xs g d' k
  set T := greedyIndependentSet xs g d' k
  have hspec := greedyIndepTraceLoop_spec xs.eraseDups g d' k [] (traceInv_nil _ _ _)
  obtain ⟨h, hinj, hdom⟩ := exists_charging_injection (g := g) hSV hSk hSdiv hdd'
  have hsub_sum : g S - g T ≤ ∑ s ∈ S, marginalGain g T s :=
    hsub.sub_le_sum_marginalGain_full_of_monotone hmono T S
  have hstep1 : ∑ s ∈ S, marginalGain g T s ≤
      ∑ s : {x // x ∈ S}, marginalGain g (tr.take (h s).1).toFinset tr[(h s).1] := by
    rw [← Finset.sum_coe_sort S (fun s ↦ marginalGain g T s)]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have htake_sub : (tr.take (h s).1).toFinset ⊆ T := by
      intro x hx
      exact List.mem_toFinset.2 (List.mem_of_mem_take (List.mem_toFinset.1 hx))
    have hsubm := hsub.marginalGain_le_of_monotone hmono s.1 htake_sub
    exact hsubm.trans (hdom s).2.2
  have hstep2 : ∑ s : {x // x ∈ S}, marginalGain g (tr.take (h s).1).toFinset tr[(h s).1] ≤
      ∑ i : Fin tr.length, marginalGain g (tr.take i.1).toFinset tr[i.1] := by
    rw [← Finset.sum_image (f := fun i : Fin tr.length ↦
        marginalGain g (tr.take i.1).toFinset tr[i.1]) (g := h) (fun _ _ _ _ h' ↦ hinj h')]
    exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ marginalGain_nonneg_of_monotone hmono _ _
  have htele : ∑ i : Fin tr.length, marginalGain g (tr.take i.1).toFinset tr[i.1] = g T - g ∅ :=
    sum_marginalGain_trace g tr hspec.1.nodup
  linarith

/-- Corollary of Lemma 3.2 directly in terms of `diversity V S ≥ d`. -/
theorem greedyIndependentSet_submod_guarantee_of_diversity {xs : List α} {g : Finset α → ℝ}
    (hsub : IsSubmodular g) (hmono : Monotone g) (hg0 : 0 ≤ g ∅)
    {d d' : ℝ} (hdd' : d' ≤ d / 2) {k : ℕ} {S : Finset α}
    (hSV : S ⊆ xs.toFinset) (hSk : S.card ≤ k) (hdiv : d ≤ diversity xs.toFinset S) :
    g S / 2 ≤ g (greedyIndependentSet xs g d' k) :=
  greedyIndependentSet_submod_guarantee hsub hmono hg0 hdd' hSV hSk
    (fun _ hu _ hv huv ↦ hdiv.trans (diversity_le_dist hu hv huv))

/-- **Lemma C.1 (`lem:k_centers_guarantee_linear`)**: Let `g(S) = ∑ v ∈ S, w(v)` with nonnegative
weights `w : α → ℝ`. For any independent set `S ⊆ V` of `G_d(V)` of size at most `k` and any
`d' ≤ d / 2`, `T = GreedyIndependentSet(V, g, d', k)` satisfies `g(T) ≥ g(S)`. -/
theorem greedyIndependentSet_linear_guarantee {xs : List α} {w : α → ℝ}
    (hw : ∀ v, 0 ≤ w v) {d d' : ℝ} (hdd' : d' ≤ d / 2) {k : ℕ} {S : Finset α}
    (hSV : S ⊆ xs.toFinset) (hSk : S.card ≤ k)
    (hSdiv : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → d ≤ dist u v) :
    (∑ v ∈ S, w v) ≤ ∑ v ∈ greedyIndependentSet xs (fun A ↦ ∑ x ∈ A, w x) d' k, w v := by
  let g : Finset α → ℝ := fun A ↦ ∑ x ∈ A, w x
  set tr := greedyIndepTrace xs g d' k
  set T := greedyIndependentSet xs g d' k
  have hspec := greedyIndepTraceLoop_spec xs.eraseDups g d' k [] (traceInv_nil _ _ _)
  obtain ⟨h, hinj, hdom⟩ := exists_charging_injection (g := g) hSV hSk hSdiv hdd'
  have hmg_eq : ∀ (A : Finset α) (x : α), x ∉ A → marginalGain g A x = w x := by
    intro A x hx
    simp [marginalGain, g, Finset.sum_insert hx]
  have htr_not_mem : ∀ (i : Fin tr.length), tr[i.1] ∉ (tr.take i.1).toFinset := by
    intro i hmem
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 hmem)
    rw [List.length_take] at hj
    have hj_lt : j < i.1 := lt_of_lt_of_le hj (Nat.min_le_left _ _)
    rw [List.getElem_take] at heq
    have hnodup := (List.nodup_iff_injective_getElem.1 hspec.1.nodup)
      (a₁ := ⟨j, hj_lt.trans i.2⟩) (a₂ := i) heq
    exact (Nat.ne_of_lt hj_lt) (congrArg Fin.val hnodup)
  have hw_le : ∀ s : {x // x ∈ S}, w s.1 ≤ w tr[(h s).1] := by
    intro s
    have hle := (hdom s).2.2
    rw [hmg_eq _ _ (hdom s).1, hmg_eq _ _ (htr_not_mem (h s))] at hle
    exact hle
  have hsum1 : ∑ v ∈ S, w v ≤ ∑ s : {x // x ∈ S}, w tr[(h s).1] := by
    rw [← Finset.sum_coe_sort S w]
    exact Finset.sum_le_sum fun s _ ↦ hw_le s
  have hsum2 : ∑ s : {x // x ∈ S}, w tr[(h s).1] ≤ ∑ i : Fin tr.length, w tr[i.1] := by
    rw [← Finset.sum_image (f := fun i : Fin tr.length ↦ w tr[i.1]) (g := h)
      (fun _ _ _ _ h' ↦ hinj h')]
    exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ hw _
  have hsum_tr : ∑ i : Fin tr.length, w tr[i.1] = ∑ v ∈ T, w v := by
    refine Finset.sum_nbij (fun i : Fin tr.length ↦ tr[i.1]) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i _; exact List.mem_toFinset.2 (List.getElem_mem i.2)
    · intro i _ j _ heq
      exact List.nodup_iff_injective_getElem.1 hspec.1.nodup heq
    · intro v hv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 hv)
      exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
  exact hsum1.trans (hsum2.trans_eq hsum_tr)

end GreedyIndependentSet

/-! ### The GIST algorithm and approximation theorems (Theorems 3.1 and 3.3) -/

section GIST

variable {α : Type*} [PseudoMetricSpace α] [DecidableEq α]

/-- Number of thresholds in `D = {(1+ε)^i · ε d_max / 2 : (1+ε)^i ≤ 2/ε, i ∈ ℕ}`. -/
noncomputable def gistThresholdCount (ε : ℝ) : ℕ :=
  if 0 < ε ∧ ε ≤ 2 then
    Nat.floor (Real.log (2 / ε) / Real.log (1 + ε)) + 1
  else
    0

/-- The geometric distance threshold grid `D` of Algorithm 1 (Line 7). -/
noncomputable def gistThresholds (dmax ε : ℝ) : List ℝ :=
  (List.range (gistThresholdCount ε)).map fun i ↦ (1 + ε) ^ i * (ε * dmax / 2)

/-- Length of `gistThresholds dmax ε` equals `gistThresholdCount ε`. -/
@[simp]
theorem length_gistThresholds (dmax ε : ℝ) :
    (gistThresholds dmax ε).length = gistThresholdCount ε := by
  simp [gistThresholds]

/-- Upper bound on the number of thresholds: for `0 < ε ≤ 2`,
`|D| ≤ 1 + log_{1+ε}(2/ε)`. -/
theorem gistThresholdCount_le (ε : ℝ) (hε0 : 0 < ε) (hε2 : ε ≤ 2) :
    (gistThresholdCount ε : ℝ) ≤ 1 + Real.log (2 / ε) / Real.log (1 + ε) := by
  unfold gistThresholdCount
  rw [ite_eq_left ⟨hε0, hε2⟩]
  have hnonneg : 0 ≤ Real.log (2 / ε) / Real.log (1 + ε) := by
    apply div_nonneg
    · exact Real.log_nonneg ((one_le_div hε0).2 (by linarith))
    · exact Real.log_nonneg (by linarith)
  push_cast
  linarith [Nat.floor_le hnonneg]

/-- Every index `i` with `(1 + ε)^i ≤ 2 / ε` is included in `List.range (gistThresholdCount ε)`. -/
theorem lt_gistThresholdCount_of_pow_le {ε : ℝ} (hε : 0 < ε) {i : ℕ}
    (hpow : (1 + ε) ^ i ≤ 2 / ε) : i < gistThresholdCount ε := by
  have hε2 : ε ≤ 2 := by
    have h1 : (1 : ℝ) ≤ (1 + ε) ^ i := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ 2 / ε := h1.trans hpow
    have h3 := (one_le_div hε).1 h2
    linarith
  unfold gistThresholdCount
  rw [ite_eq_left ⟨hε, hε2⟩]
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hle_log : (i : ℝ) * Real.log (1 + ε) ≤ Real.log (2 / ε) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpow
  have hle_div : (i : ℝ) ≤ Real.log (2 / ε) / Real.log (1 + ε) :=
    (le_div_iff₀ hlog_pos).2 hle_log
  exact Nat.lt_succ_of_le (Nat.le_floor hle_div)

/-- Key threshold existence lemma: if `0 ≤ dmax`, `ε * dmax < dstar ≤ dmax`, and `ε > 0`, then
`gistThresholds dmax ε` contains a threshold `d` with `dstar / (2 * (1 + ε)) ≤ d < dstar / 2`. -/
theorem exists_mem_gistThresholds_btwn {dmax dstar ε : ℝ} (hε : 0 < ε) (hdmax : 0 ≤ dmax)
    (hlt : ε * dmax < dstar) (hle : dstar ≤ dmax) :
    ∃ d ∈ gistThresholds dmax ε, dstar / (2 * (1 + ε)) ≤ d ∧ d < dstar / 2 := by
  have hdmax_pos : 0 < dmax := by
    by_contra h
    push Not at h
    have h0 : dmax = 0 := le_antisymm h hdmax
    rw [h0, mul_zero] at hlt
    rw [h0] at hle
    linarith
  have hdstar_pos : 0 < dstar := lt_of_le_of_lt (mul_nonneg hε.le hdmax) hlt
  have h1eps : 1 < 1 + ε := by linarith
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos h1eps
  -- Existence of an index m with (1 + ε)^m * (ε * dmax / 2) ≥ dstar / 2 via Bernoulli.
  have hex_ge : ∃ m : ℕ, dstar / 2 ≤ (1 + ε) ^ m * (ε * dmax / 2) := by
    obtain ⟨m, hm⟩ := exists_nat_gt (dstar / (ε ^ 2 * dmax))
    refine ⟨m, ?_⟩
    have hbern : 1 + (m : ℝ) * ε ≤ (1 + ε) ^ m := one_add_mul_le_pow (by linarith) m
    have hpos : 0 < ε ^ 2 * dmax := by positivity
    have h1 : dstar < (m : ℝ) * (ε ^ 2 * dmax) := (div_lt_iff₀ hpos).1 hm
    have h2 : (m : ℝ) * ε * (ε * dmax / 2) ≤ (1 + ε) ^ m * (ε * dmax / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  classical
  let m := Nat.find hex_ge
  have hm_ge : dstar / 2 ≤ (1 + ε) ^ m * (ε * dmax / 2) := Nat.find_spec hex_ge
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [hm_eq, pow_zero, one_mul] at hm_ge
    linarith
  let i := m - 1
  have hi_succ : i + 1 = m := Nat.sub_add_cancel hm_pos
  have hi_lt : (1 + ε) ^ i * (ε * dmax / 2) < dstar / 2 := by
    have hnot := Nat.find_min hex_ge (by omega : i < m)
    exact not_le.1 hnot
  have hpow_le : (1 + ε) ^ i ≤ 2 / ε := by
    have h1 : (1 + ε) ^ i * (ε * dmax / 2) < dmax / 2 := lt_of_lt_of_le hi_lt (by linarith)
    have h2 : (1 + ε) ^ i * ε < 1 := by
      nlinarith
    have h3 : (1 + ε) ^ i < 1 / ε := (lt_div_iff₀ hε).2 h2
    have h4 : 1 / ε ≤ 2 / ε := div_le_div_of_nonneg_right (by norm_num) hε.le
    exact h3.le.trans h4
  have hi_range : i < gistThresholdCount ε := lt_gistThresholdCount_of_pow_le hε hpow_le
  refine ⟨(1 + ε) ^ i * (ε * dmax / 2), ?_, ?_, hi_lt⟩
  · exact List.mem_map.2 ⟨i, List.mem_range.2 hi_range, rfl⟩
  · rw [div_le_iff₀ (by positivity)]
    have hstep : (1 + ε) ^ m * (ε * dmax / 2) = (1 + ε) * ((1 + ε) ^ i * (ε * dmax / 2)) := by
      rw [← hi_succ, pow_succ]; ring
    rw [hstep] at hm_ge
    linarith

/-- Threshold sweep fold in `GIST` (Algorithm 1, Lines 8–11). -/
noncomputable def gistSweep (xs : List α) (g : Finset α → ℝ) (lam : ℝ) (k : ℕ) :
    List ℝ → Finset α → Finset α
  | [], best => best
  | d :: ds, best =>
    let T := greedyIndependentSet xs g d k
    let best' := if mdmsObj xs.toFinset g lam best ≤ mdmsObj xs.toFinset g lam T then T else best
    gistSweep xs g lam k ds best'

/-- Algorithm 1 (`alg:gist`): `GIST(V, g, k, ε)`. -/
noncomputable def gist (xs : List α) (g : Finset α → ℝ) (lam ε : ℝ) (k : ℕ) : Finset α :=
  let s0 := greedyIndependentSet xs g 0 k
  let tDiam := diametricalPair xs
  let s1 :=
    if 2 ≤ k ∧ mdmsObj xs.toFinset g lam s0 < mdmsObj xs.toFinset g lam tDiam then tDiam else s0
  gistSweep xs g lam k (gistThresholds (diameter xs.toFinset) ε) s1

private theorem gistSweep_subset (xs : List α) (g : Finset α → ℝ) (lam : ℝ) (k : ℕ) :
    ∀ (ds : List ℝ) (best : Finset α), best ⊆ xs.toFinset →
      gistSweep xs g lam k ds best ⊆ xs.toFinset
  | [], _, h => h
  | d :: ds, best, h => by
    unfold gistSweep
    dsimp only
    split_ifs
    · exact gistSweep_subset xs g lam k ds _ (greedyIndependentSet_subset xs g d k)
    · exact gistSweep_subset xs g lam k ds best h

private theorem card_gistSweep_le (xs : List α) (g : Finset α → ℝ) (lam : ℝ) (k : ℕ) :
    ∀ (ds : List ℝ) (best : Finset α), best.card ≤ k →
      (gistSweep xs g lam k ds best).card ≤ k
  | [], _, h => h
  | d :: ds, best, h => by
    unfold gistSweep
    dsimp only
    split_ifs
    · exact card_gistSweep_le xs g lam k ds _ (card_greedyIndependentSet_le xs g d k)
    · exact card_gistSweep_le xs g lam k ds best h

private theorem le_mdmsObj_gistSweep (xs : List α) (g : Finset α → ℝ) (lam : ℝ) (k : ℕ) :
    ∀ (ds : List ℝ) (best : Finset α),
      mdmsObj xs.toFinset g lam best ≤ mdmsObj xs.toFinset g lam (gistSweep xs g lam k ds best) ∧
        ∀ d ∈ ds, mdmsObj xs.toFinset g lam (greedyIndependentSet xs g d k) ≤
          mdmsObj xs.toFinset g lam (gistSweep xs g lam k ds best)
  | [], best => ⟨le_rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
  | d :: ds, best => by
    unfold gistSweep
    dsimp only
    split_ifs with hle
    · obtain ⟨h1, h2⟩ := le_mdmsObj_gistSweep xs g lam k ds (greedyIndependentSet xs g d k)
      refine ⟨hle.trans h1, fun d' hd' ↦ ?_⟩
      rcases List.mem_cons.1 hd' with rfl | hmem
      · exact h1
      · exact h2 d' hmem
    · obtain ⟨h1, h2⟩ := le_mdmsObj_gistSweep xs g lam k ds best
      refine ⟨h1, fun d' hd' ↦ ?_⟩
      rcases List.mem_cons.1 hd' with rfl | hmem
      · exact (not_le.1 hle).le.trans h1
      · exact h2 d' hmem

/-- `gist` outputs a subset of `xs.toFinset`. -/
theorem gist_subset (xs : List α) (g : Finset α → ℝ) (lam ε : ℝ) (k : ℕ) :
    gist xs g lam ε k ⊆ xs.toFinset := by
  unfold gist
  dsimp only
  apply gistSweep_subset
  split_ifs
  · exact diametricalPair_subset xs
  · exact greedyIndependentSet_subset xs g 0 k

/-- `gist` outputs a set of cardinality at most `k`. -/
theorem card_gist_le (xs : List α) (g : Finset α → ℝ) (lam ε : ℝ) (k : ℕ) :
    (gist xs g lam ε k).card ≤ k := by
  unfold gist
  dsimp only
  apply card_gistSweep_le
  split_ifs with h
  · exact (card_diametricalPair_le xs).trans h.1
  · exact card_greedyIndependentSet_le xs g 0 k

private theorem le_mdmsObj_gist_init (xs : List α) (g : Finset α → ℝ) (lam ε : ℝ) (k : ℕ) :
    mdmsObj xs.toFinset g lam (greedyIndependentSet xs g 0 k) ≤
      mdmsObj xs.toFinset g lam (gist xs g lam ε k) := by
  unfold gist
  dsimp only
  set s1 := if 2 ≤ k ∧ mdmsObj xs.toFinset g lam (greedyIndependentSet xs g 0 k) <
      mdmsObj xs.toFinset g lam (diametricalPair xs) then
    diametricalPair xs else greedyIndependentSet xs g 0 k
  have hsw := (le_mdmsObj_gistSweep xs g lam k (gistThresholds (diameter xs.toFinset) ε) s1).1
  have hle : mdmsObj xs.toFinset g lam (greedyIndependentSet xs g 0 k) ≤
      mdmsObj xs.toFinset g lam s1 := by
    dsimp only [s1]
    split_ifs with h
    · exact h.2.le
    · exact le_rfl
  exact hle.trans hsw

private theorem le_mdmsObj_gist_diam (xs : List α) (g : Finset α → ℝ) (lam ε : ℝ) {k : ℕ}
    (hk : 2 ≤ k) :
    mdmsObj xs.toFinset g lam (diametricalPair xs) ≤
      mdmsObj xs.toFinset g lam (gist xs g lam ε k) := by
  unfold gist
  dsimp only
  set s1 := if 2 ≤ k ∧ mdmsObj xs.toFinset g lam (greedyIndependentSet xs g 0 k) <
      mdmsObj xs.toFinset g lam (diametricalPair xs) then
    diametricalPair xs else greedyIndependentSet xs g 0 k
  have hsw := (le_mdmsObj_gistSweep xs g lam k (gistThresholds (diameter xs.toFinset) ε) s1).1
  have hle : mdmsObj xs.toFinset g lam (diametricalPair xs) ≤
      mdmsObj xs.toFinset g lam s1 := by
    dsimp only [s1]
    split_ifs with h
    · exact le_rfl
    · push Not at h
      exact h hk
  exact hle.trans hsw

private theorem le_mdmsObj_gist_threshold (xs : List α) (g : Finset α → ℝ) (lam ε : ℝ) (k : ℕ)
    {d : ℝ} (hd : d ∈ gistThresholds (diameter xs.toFinset) ε) :
    mdmsObj xs.toFinset g lam (greedyIndependentSet xs g d k) ≤
      mdmsObj xs.toFinset g lam (gist xs g lam ε k) := by
  unfold gist
  dsimp only
  exact (le_mdmsObj_gistSweep xs g lam k (gistThresholds (diameter xs.toFinset) ε) _).2 d hd

/-- **Theorem 3.1 (`thm:submod_main_approx_theorem`, approximation guarantee)**: For any `ε > 0`,
nonnegative monotone submodular `g`, `λ ≥ 0`, and budget `k`, `GIST` outputs a feasible set
`S ⊆ V` with `|S| ≤ k` and `f(S) ≥ (1/2 - ε) · OPT`. -/
theorem gist_submod_approx (xs : List α) {g : Finset α → ℝ}
    (hsub : IsSubmodular g) (hmono : Monotone g) (hg0 : 0 ≤ g ∅)
    {lam ε : ℝ} (hlam : 0 ≤ lam) (hε : 0 < ε) (k : ℕ) :
    (1 / 2 - ε) * mdmsOpt xs.toFinset g lam k ≤
      mdmsObj xs.toFinset g lam (gist xs g lam ε k) := by
  set V := xs.toFinset
  set S_alg := gist xs g lam ε k
  obtain ⟨Sstar, hSstarV, hSstark, hopt⟩ := exists_mdmsOpt_eq V g lam k
  have hopt_nonneg := mdmsOpt_nonneg (V := V) (k := k) hg0 hlam
  -- Handle k ≤ 1: classic greedy at d = 0 is exact optimal.
  by_cases hk2 : 2 ≤ k
  · set dmax := diameter V
    set dstar := diversity V Sstar
    have hdmax_nonneg : 0 ≤ dmax := diameter_nonneg V
    have hdstar_le : dstar ≤ dmax := diversity_le_diameter hSstarV
    by_cases hcase : dstar ≤ ε * dmax
    · -- Case 1: d^* ≤ ε · d_max. Combine classic greedy (d = 0) and diametrical pair.
      have halg_ge_greedy : (1 - Real.exp (-1)) * g Sstar ≤ mdmsObj V g lam S_alg := by
        have h1 := one_sub_exp_neg_one_mul_le_submodularGreedy hsub hmono hg0 xs k hSstarV hSstark
        have h2 : g (submodularGreedy g xs k) ≤
            mdmsObj V g lam (greedyIndependentSet xs g 0 k) := by
          rw [greedyIndependentSet_zero_eq_submodularGreedy, mdmsObj_eq_add]
          have := mul_nonneg hlam (diversity_nonneg V (submodularGreedy g xs k))
          linarith
        exact h1.trans (h2.trans (le_mdmsObj_gist_init xs g lam ε k))
      have halg_ge_diam : lam * dmax ≤ mdmsObj V g lam S_alg := by
        have h1 : lam * dmax ≤ mdmsObj V g lam (diametricalPair xs) := by
          rw [mdmsObj_eq_add, diversity_diametricalPair]
          have := nonneg_of_empty_nonneg_of_monotone hg0 hmono (diametricalPair xs)
          linarith
        exact h1.trans (le_mdmsObj_gist_diam xs g lam ε hk2)
      have he_lb : (1 / 2 : ℝ) < 1 - Real.exp (-1) := by
        have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hinv : Real.exp (-1) < 1 / 2 := by
          rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
          linarith
        linarith
      have h1me_pos : 0 < 1 - Real.exp (-1) := by linarith
      have h1me_le : 1 - Real.exp (-1) ≤ 1 := by
        have := (Real.exp_pos (-1)).le; linarith
      have hg_opt : mdmsOpt V g lam k - lam * (ε * dmax) ≤ g Sstar := by
        rw [← hopt, mdmsObj_eq_add]
        have := mul_le_mul_of_nonneg_left hcase hlam
        linarith
      have hcomb : (1 - Real.exp (-1)) * mdmsOpt V g lam k ≤
          (1 + ε) * mdmsObj V g lam S_alg := by
        have hstep1 : (1 - Real.exp (-1)) * (mdmsOpt V g lam k - ε * mdmsObj V g lam S_alg) ≤
            mdmsObj V g lam S_alg := by
          have hsub' : mdmsOpt V g lam k - ε * mdmsObj V g lam S_alg ≤ g Sstar := by
            have := mul_le_mul_of_nonneg_left halg_ge_diam hε.le
            linarith
          exact (mul_le_mul_of_nonneg_left hsub' h1me_pos.le).trans halg_ge_greedy
        have halg_nonneg : 0 ≤ mdmsObj V g lam S_alg :=
          (mul_nonneg hlam hdmax_nonneg).trans halg_ge_diam
        have hprod : (1 - Real.exp (-1)) * (ε * mdmsObj V g lam S_alg) ≤
            ε * mdmsObj V g lam S_alg :=
          mul_le_of_le_one_left (mul_nonneg hε.le halg_nonneg) h1me_le
        linarith
      have hratio : (1 / 2 - ε) * (1 + ε) ≤ 1 - Real.exp (-1) := by nlinarith
      have hfinal : (1 / 2 - ε) * (1 + ε) * mdmsOpt V g lam k ≤
          (1 + ε) * mdmsObj V g lam S_alg :=
        (mul_le_mul_of_nonneg_right hratio hopt_nonneg).trans hcomb
      have h1eps_pos : 0 < 1 + ε := by linarith
      nlinarith
    · -- Case 2: d^* > ε · d_max. Use a threshold d ∈ D with d^*/(2(1+ε)) ≤ d < d^*/2.
      push Not at hcase
      obtain ⟨d, hd_mem, hd_ge, hd_lt⟩ :=
        exists_mem_gistThresholds_btwn hε hdmax_nonneg hcase hdstar_le
      set T := greedyIndependentSet xs g d k
      have hgT : g Sstar / 2 ≤ g T :=
        greedyIndependentSet_submod_guarantee_of_diversity hsub hmono hg0 hd_lt.le
          hSstarV hSstark le_rfl
      have hd_le_dmax : d ≤ dmax := by
        have hdstar_nonneg : 0 ≤ dstar := diversity_nonneg V Sstar
        linarith
      have hdivT : dstar / (2 * (1 + ε)) ≤ diversity V T :=
        hd_ge.trans (le_diversity_greedyIndependentSet xs g hd_le_dmax k)
      have h1eps_pos : 0 < 1 + ε := by linarith
      have hg_nonneg : 0 ≤ g Sstar := nonneg_of_empty_nonneg_of_monotone hg0 hmono Sstar
      have hcoef1 : 1 / (2 * (1 + ε)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hfT : 1 / (2 * (1 + ε)) * mdmsOpt V g lam k ≤ mdmsObj V g lam T := by
        rw [← hopt, mdmsObj_eq_add, mdmsObj_eq_add]
        have h1 : 1 / (2 * (1 + ε)) * g Sstar ≤ g T :=
          (mul_le_mul_of_nonneg_right hcoef1 hg_nonneg).trans (by linarith)
        have h2 : 1 / (2 * (1 + ε)) * (lam * dstar) ≤ lam * diversity V T := by
          have := mul_le_mul_of_nonneg_left hdivT hlam
          linarith [show 1 / (2 * (1 + ε)) * (lam * dstar) = lam * (dstar / (2 * (1 + ε))) by ring]
        linarith
      have hratio : 1 / 2 - ε ≤ 1 / (2 * (1 + ε)) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      exact (mul_le_mul_of_nonneg_right hratio hopt_nonneg).trans
        (hfT.trans (le_mdmsObj_gist_threshold xs g lam ε k hd_mem))
  · have hk1 : k ≤ 1 := by omega
    have hopt_le : mdmsOpt V g lam k ≤ mdmsObj V g lam (greedyIndependentSet xs g 0 k) := by
      rw [← hopt, greedyIndependentSet_zero_eq_submodularGreedy, mdmsObj_eq_add, mdmsObj_eq_add]
      have hg_ge := submodularGreedy_ge_of_card_le_one hmono hk1 hSstarV hSstark
      have hdiv1 : diversity V Sstar = diameter V :=
        diversity_eq_diameter_of_card_le_one (hSstark.trans hk1)
      have hdiv2 : diversity V (submodularGreedy g xs k) = diameter V :=
        diversity_eq_diameter_of_card_le_one ((card_submodularGreedy_le g xs k).trans hk1)
      rw [hdiv1, hdiv2]
      linarith
    have hratio : 1 / 2 - ε ≤ 1 := by linarith
    exact (mul_le_of_le_one_left hopt_nonneg hratio).trans
      (hopt_le.trans (le_mdmsObj_gist_init xs g lam ε k))

/-- **Theorem 3.3 (`thm:linear_approximation_ratio`)**: When `g(S) = ∑ v ∈ S, w(v)` is a linear
utility function with nonnegative weights `w : α → ℝ`, for any `ε > 0`, `GIST` returns a feasible
set `S ⊆ V` with `|S| ≤ k` and `f(S) ≥ (2/3 - ε) · OPT`. -/
theorem gist_linear_approx (xs : List α) {w : α → ℝ} (hw : ∀ v, 0 ≤ w v)
    {lam ε : ℝ} (hlam : 0 ≤ lam) (hε : 0 < ε) (k : ℕ) :
    let g : Finset α → ℝ := fun S ↦ ∑ v ∈ S, w v
    (2 / 3 - ε) * mdmsOpt xs.toFinset g lam k ≤
      mdmsObj xs.toFinset g lam (gist xs g lam ε k) := by
  intro g
  set V := xs.toFinset
  set S_alg := gist xs g lam ε k
  have hmono : Monotone g := fun A B hAB ↦
    Finset.sum_le_sum_of_subset_of_nonneg hAB fun x _ _ ↦ hw x
  have hg0 : 0 ≤ g ∅ := by simp [g]
  have hopt_nonneg := mdmsOpt_nonneg (V := V) (k := k) hg0 hlam
  obtain ⟨Sstar, hSstarV, hSstark, hopt⟩ := exists_mdmsOpt_eq V g lam k
  by_cases hk2 : 2 ≤ k
  · set dmax := diameter V
    set dstar := diversity V Sstar
    have hdmax_nonneg : 0 ≤ dmax := diameter_nonneg V
    have hdstar_le : dstar ≤ dmax := diversity_le_diameter hSstarV
    have halg_ge_diam : lam * dmax ≤ mdmsObj V g lam S_alg := by
      have h1 : lam * dmax ≤ mdmsObj V g lam (diametricalPair xs) := by
        rw [mdmsObj_eq_add, diversity_diametricalPair]
        have := nonneg_of_empty_nonneg_of_monotone hg0 hmono (diametricalPair xs)
        linarith
      exact h1.trans (le_mdmsObj_gist_diam xs g lam ε hk2)
    by_cases hcase : dstar ≤ ε * dmax
    · -- Case 1: d^* ≤ ε · d_max. Line 2 (d = 0) already achieves (1 - ε) · OPT.
      have hopt_ge_diam : lam * dmax ≤ mdmsOpt V g lam k := by
        have h1 : lam * dmax ≤ mdmsObj V g lam (diametricalPair xs) := by
          rw [mdmsObj_eq_add, diversity_diametricalPair]
          have := nonneg_of_empty_nonneg_of_monotone hg0 hmono (diametricalPair xs)
          linarith
        exact h1.trans (mdmsObj_le_mdmsOpt (diametricalPair_subset xs)
          ((card_diametricalPair_le xs).trans hk2))
      have hg_s0 : g Sstar ≤ g (greedyIndependentSet xs g 0 k) :=
        greedyIndependentSet_linear_guarantee hw (d := 0) (by norm_num) hSstarV hSstark
          (fun _ _ _ _ _ ↦ dist_nonneg)
      have halg_ge_g : g Sstar ≤ mdmsObj V g lam S_alg := by
        have h1 : g (greedyIndependentSet xs g 0 k) ≤
            mdmsObj V g lam (greedyIndependentSet xs g 0 k) := by
          rw [mdmsObj_eq_add]
          have := mul_nonneg hlam (diversity_nonneg V (greedyIndependentSet xs g 0 k))
          linarith
        exact hg_s0.trans (h1.trans (le_mdmsObj_gist_init xs g lam ε k))
      have hlam_dstar : lam * dstar ≤ ε * mdmsOpt V g lam k := by
        have h1 : lam * dstar ≤ ε * (lam * dmax) := by
          have := mul_le_mul_of_nonneg_left hcase hlam
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_left hopt_ge_diam hε.le)
      have hopt_eq : mdmsOpt V g lam k = g Sstar + lam * dstar := by
        rw [← hopt, mdmsObj_eq_add]
      have h1me : (1 - ε) * mdmsOpt V g lam k ≤ mdmsObj V g lam S_alg := by
        linarith
      have hratio : 2 / 3 - ε ≤ 1 - ε := by linarith
      exact (mul_le_mul_of_nonneg_right hratio hopt_nonneg).trans h1me
    · -- Case 2: d^* > ε · d_max. Convex combination (2/3, 1/3) of threshold T and diametrical pair.
      push Not at hcase
      obtain ⟨d, hd_mem, hd_ge, hd_lt⟩ :=
        exists_mem_gistThresholds_btwn hε hdmax_nonneg hcase hdstar_le
      set T := greedyIndependentSet xs g d k
      have hgT : g Sstar ≤ g T :=
        greedyIndependentSet_linear_guarantee hw hd_lt.le hSstarV hSstark
          (fun _ hu _ hv huv ↦ diversity_le_dist hu hv huv)
      have hd_le_dmax : d ≤ dmax := by
        have hdstar_nonneg : 0 ≤ dstar := diversity_nonneg V Sstar
        linarith
      have hdivT : dstar / (2 * (1 + ε)) ≤ diversity V T :=
        hd_ge.trans (le_diversity_greedyIndependentSet xs g hd_le_dmax k)
      have hlb1 : g Sstar + lam * (dstar / (2 * (1 + ε))) ≤ mdmsObj V g lam S_alg := by
        have h1 : g Sstar + lam * (dstar / (2 * (1 + ε))) ≤ mdmsObj V g lam T := by
          rw [mdmsObj_eq_add]
          have := mul_le_mul_of_nonneg_left hdivT hlam
          linarith
        exact h1.trans (le_mdmsObj_gist_threshold xs g lam ε k hd_mem)
      have hlb2 : lam * dstar ≤ mdmsObj V g lam S_alg :=
        (mul_le_mul_of_nonneg_left hdstar_le hlam).trans halg_ge_diam
      have h1eps_pos : 0 < 1 + ε := by linarith
      have hfrac_ge : 2 - ε ≤ 1 + 1 / (1 + ε) := by
        have h1 : (1 - ε) * (1 + ε) ≤ 1 := by nlinarith
        have h2 : 1 - ε ≤ 1 / (1 + ε) := (le_div_iff₀ h1eps_pos).2 h1
        linarith
      have hg_nonneg : 0 ≤ g Sstar := nonneg_of_empty_nonneg_of_monotone hg0 hmono Sstar
      have hld_nonneg : 0 ≤ lam * dstar := mul_nonneg hlam (diversity_nonneg V Sstar)
      have hcomb : (2 / 3) * g Sstar + (1 / 3) * (1 + 1 / (1 + ε)) * (lam * dstar) ≤
          mdmsObj V g lam S_alg := by
        have heq : (2 / 3) * (g Sstar + lam * (dstar / (2 * (1 + ε)))) + (1 / 3) * (lam * dstar) =
            (2 / 3) * g Sstar + (1 / 3) * (1 + 1 / (1 + ε)) * (lam * dstar) := by
          field_simp [h1eps_pos.ne']
          ring
        linarith
      rw [← hopt, mdmsObj_eq_add]
      have hterm1 : (2 / 3 - ε) * g Sstar ≤ (2 / 3) * g Sstar := by nlinarith
      have hterm2 : (2 / 3 - ε) * (lam * dstar) ≤
          (1 / 3) * (1 + 1 / (1 + ε)) * (lam * dstar) := by
        have hcoef : 2 / 3 - ε ≤ (1 / 3) * (1 + 1 / (1 + ε)) := by linarith
        exact mul_le_mul_of_nonneg_right hcoef hld_nonneg
      linarith
  · have hk1 : k ≤ 1 := by omega
    have hopt_le : mdmsOpt V g lam k ≤ mdmsObj V g lam (greedyIndependentSet xs g 0 k) := by
      rw [← hopt, greedyIndependentSet_zero_eq_submodularGreedy, mdmsObj_eq_add, mdmsObj_eq_add]
      have hg_ge := submodularGreedy_ge_of_card_le_one hmono hk1 hSstarV hSstark
      have hdiv1 : diversity V Sstar = diameter V :=
        diversity_eq_diameter_of_card_le_one (hSstark.trans hk1)
      have hdiv2 : diversity V (submodularGreedy g xs k) = diameter V :=
        diversity_eq_diameter_of_card_le_one ((card_submodularGreedy_le g xs k).trans hk1)
      rw [hdiv1, hdiv2]
      linarith
    have hratio : 2 / 3 - ε ≤ 1 := by linarith
    exact (mul_le_of_le_one_left hopt_nonneg hratio).trans
      (hopt_le.trans (le_mdmsObj_gist_init xs g lam ε k))

end GIST

/-! ### Value-Oracle Query Complexity of GIST (Theorem 3.1) -/

section OracleComplexity

variable {α : Type} [PseudoMetricSpace α] [DecidableEq α]

/-- Monadic `GreedyIndependentSet` step in `FreeM (ValueQuery α ℝ)`. -/
noncomputable def greedyIndepStepM (u : List α) (d : ℝ) (S : Finset α) :
    FreeM (ValueQuery α ℝ) (Option α) :=
  match indepCandidates u S d with
  | [] => pure none
  | c₀ :: cs => do
    let v₀ ← ValueQuery.ask (insert c₀ S)
    let best ← scanCandidatesM (fun T ↦ ValueQuery.ask T) S c₀ v₀ cs
    return some best.1

/-- Monadic trace loop for `GreedyIndependentSet` in `FreeM (ValueQuery α ℝ)`. -/
noncomputable def greedyIndepTraceLoopM (u : List α) (d : ℝ) :
    ℕ → List α → FreeM (ValueQuery α ℝ) (List α)
  | 0, acc => pure acc
  | k + 1, acc => do
    let step ← greedyIndepStepM u d acc.toFinset
    match step with
    | none => pure acc
    | some t => greedyIndepTraceLoopM u d k (acc ++ [t])

/-- Monadic `GreedyIndependentSet` in `FreeM (ValueQuery α ℝ)`. -/
noncomputable def greedyIndependentSetM (xs : List α) (d : ℝ) (k : ℕ) :
    FreeM (ValueQuery α ℝ) (Finset α) := do
  let tr ← greedyIndepTraceLoopM xs.eraseDups d k []
  return tr.toFinset

/-- Monadic threshold sweep for `GIST` in `FreeM (ValueQuery α ℝ)`, tracking `(best, f(best))`
so each candidate set's utility `g(T)` is queried at most once after selection. -/
noncomputable def gistSweepM (xs : List α) (lam : ℝ) (k : ℕ) :
    List ℝ → Finset α → ℝ → FreeM (ValueQuery α ℝ) (Finset α)
  | [], best, _ => pure best
  | d :: ds, best, bestVal => do
    let T ← greedyIndependentSetM xs d k
    let gT ← ValueQuery.ask T
    let fT := gT + lam * diversity xs.toFinset T
    if bestVal ≤ fT then
      gistSweepM xs lam k ds T fT
    else
      gistSweepM xs lam k ds best bestVal

/-- Monadic `GIST` algorithm in `FreeM (ValueQuery α ℝ)` (Algorithm 1). -/
noncomputable def gistM (xs : List α) (lam ε : ℝ) (k : ℕ) :
    FreeM (ValueQuery α ℝ) (Finset α) := do
  let s0 ← greedyIndependentSetM xs 0 k
  let g0 ← ValueQuery.ask s0
  let f0 := g0 + lam * diversity xs.toFinset s0
  let tDiam := diametricalPair xs
  let gDiam ← ValueQuery.ask tDiam
  let fDiam := gDiam + lam * diversity xs.toFinset tDiam
  let (s1, f1) := if 2 ≤ k ∧ f0 < fDiam then (tDiam, fDiam) else (s0, f0)
  gistSweepM xs lam k (gistThresholds (diameter xs.toFinset) ε) s1 f1

omit [PseudoMetricSpace α] in
private theorem eval_scanCandidatesM_ask (g : Finset α → ℝ) (S : Finset α)
    (best : α) (bestVal : ℝ) (cs : List α) :
    (scanCandidatesM (fun T ↦ ValueQuery.ask (β := ℝ) T) S best bestVal cs).eval
        (ValueQuery.oracleOf g) =
      scanCandidates g S best bestVal cs := by
  induction cs generalizing best bestVal with
  | nil => rfl
  | cons c cs ih =>
    dsimp only [scanCandidatesM, scanCandidates, ValueQuery.ask]
    rw [FreeM.eval_liftBind, ValueQuery.oracleOf_value]
    split_ifs <;> exact ih _ _

omit [PseudoMetricSpace α] in
private theorem countQueries_scanCandidatesM_ask (g : Finset α → ℝ) (S : Finset α)
    (best : α) (bestVal : ℝ) (cs : List α) :
    (scanCandidatesM (fun T ↦ ValueQuery.ask (β := ℝ) T) S best bestVal cs).countQueries
        (ValueQuery.oracleOf g) = cs.length := by
  induction cs generalizing best bestVal with
  | nil => simp [scanCandidatesM]
  | cons c cs ih =>
    dsimp only [scanCandidatesM, ValueQuery.ask]
    rw [FreeM.countQueries_liftBind, ValueQuery.oracleOf_value, List.length_cons]
    split_ifs <;> rw [ih] <;> omega

private theorem eval_greedyIndepStepM (u : List α) (g : Finset α → ℝ) (d : ℝ) (S : Finset α) :
    (greedyIndepStepM u d S).eval (ValueQuery.oracleOf g) = greedyIndepStep u g d S := by
  unfold greedyIndepStepM greedyIndepStep
  cases indepCandidates u S d with
  | nil => rfl
  | cons c₀ cs =>
    simp only [FreeM.eval_bind, FreeM.eval_pure, ValueQuery.eval_ask, ValueQuery.oracleOf_value,
      eval_scanCandidatesM_ask]

private theorem countQueries_greedyIndepStepM_le (u : List α) (g : Finset α → ℝ) (d : ℝ)
    (S : Finset α) :
    (greedyIndepStepM u d S).countQueries (ValueQuery.oracleOf g) ≤ u.length := by
  unfold greedyIndepStepM
  cases hcand : indepCandidates u S d with
  | nil => simp
  | cons c₀ cs =>
    simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, ValueQuery.countQueries_ask,
      ValueQuery.eval_ask, ValueQuery.oracleOf_value, countQueries_scanCandidatesM_ask]
    have hlen : (c₀ :: cs).length ≤ u.length := by
      rw [← hcand]; exact List.length_filter_le _ _
    simp only [List.length_cons] at hlen
    omega

private theorem eval_greedyIndepTraceLoopM (u : List α) (g : Finset α → ℝ) (d : ℝ) :
    ∀ (k : ℕ) (acc : List α),
      (greedyIndepTraceLoopM u d k acc).eval (ValueQuery.oracleOf g) =
        greedyIndepTraceLoop u g d k acc
  | 0, _ => rfl
  | k + 1, acc => by
    simp only [greedyIndepTraceLoopM, greedyIndepTraceLoop, FreeM.eval_bind, eval_greedyIndepStepM]
    cases greedyIndepStep u g d acc.toFinset with
    | none => rfl
    | some t => exact eval_greedyIndepTraceLoopM u g d k (acc ++ [t])

private theorem countQueries_greedyIndepTraceLoopM_le (u : List α) (g : Finset α → ℝ) (d : ℝ) :
    ∀ (k : ℕ) (acc : List α),
      (greedyIndepTraceLoopM u d k acc).countQueries (ValueQuery.oracleOf g) ≤ k * u.length
  | 0, _ => by simp [greedyIndepTraceLoopM]
  | k + 1, acc => by
    simp only [greedyIndepTraceLoopM, FreeM.countQueries_bind]
    have hstep := countQueries_greedyIndepStepM_le u g d acc.toFinset
    cases (greedyIndepStepM u d acc.toFinset).eval (ValueQuery.oracleOf g) with
    | none =>
      simp only [FreeM.countQueries_pure, add_zero]
      exact hstep.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
    | some t =>
      have ih := countQueries_greedyIndepTraceLoopM_le u g d k (acc ++ [t])
      calc (greedyIndepStepM u d acc.toFinset).countQueries (ValueQuery.oracleOf g) +
            (greedyIndepTraceLoopM u d k (acc ++ [t])).countQueries (ValueQuery.oracleOf g)
          ≤ u.length + k * u.length := Nat.add_le_add hstep ih
        _ = (k + 1) * u.length := by ring

/-- Exact equivalence between monadic `greedyIndependentSetM` and pure `greedyIndependentSet`. -/
theorem eval_greedyIndependentSetM (xs : List α) (g : Finset α → ℝ) (d : ℝ) (k : ℕ) :
    (greedyIndependentSetM xs d k).eval (ValueQuery.oracleOf g) =
      greedyIndependentSet xs g d k := by
  simp [greedyIndependentSetM, greedyIndependentSet, greedyIndepTrace, eval_greedyIndepTraceLoopM]

/-- Each call to `GreedyIndependentSet` makes at most `k · |V|` value-oracle queries. -/
theorem countQueries_greedyIndependentSetM_le (xs : List α) (g : Finset α → ℝ) (d : ℝ) (k : ℕ) :
    (greedyIndependentSetM xs d k).countQueries (ValueQuery.oracleOf g) ≤
      k * xs.toFinset.card := by
  simp only [greedyIndependentSetM, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
  have hle := countQueries_greedyIndepTraceLoopM_le xs.eraseDups g d k []
  rw [List.length_eraseDups] at hle
  exact hle

private theorem eval_gistSweepM (xs : List α) (g : Finset α → ℝ) (lam : ℝ) (k : ℕ) :
    ∀ (ds : List ℝ) (best : Finset α),
      (gistSweepM xs lam k ds best (mdmsObj xs.toFinset g lam best)).eval
          (ValueQuery.oracleOf g) =
        gistSweep xs g lam k ds best
  | [], _ => rfl
  | d :: ds, best => by
    simp only [gistSweepM, gistSweep, FreeM.eval_bind, eval_greedyIndependentSetM,
      ValueQuery.eval_ask, ValueQuery.oracleOf_value, ← mdmsObj_eq_add]
    split_ifs <;> exact eval_gistSweepM xs g lam k ds _

private theorem countQueries_gistSweepM_le (xs : List α) (g : Finset α → ℝ) (lam : ℝ) (k : ℕ) :
    ∀ (ds : List ℝ) (best : Finset α) (bestVal : ℝ),
      (gistSweepM xs lam k ds best bestVal).countQueries (ValueQuery.oracleOf g) ≤
        ds.length * (k * xs.toFinset.card + 1)
  | [], _, _ => by simp [gistSweepM]
  | d :: ds, best, bestVal => by
    simp only [gistSweepM, FreeM.countQueries_bind, ValueQuery.countQueries_ask,
      ValueQuery.eval_ask, ValueQuery.oracleOf_value, List.length_cons]
    have h1 := countQueries_greedyIndependentSetM_le xs g d k
    set T := (greedyIndependentSetM xs d k).eval (ValueQuery.oracleOf g)
    set fT := g T + lam * diversity xs.toFinset T
    have h2 : FreeM.countQueries (ValueQuery.oracleOf g)
        (if bestVal ≤ fT then gistSweepM xs lam k ds T fT
          else gistSweepM xs lam k ds best bestVal) ≤
        ds.length * (k * xs.toFinset.card + 1) := by
      split_ifs <;> exact countQueries_gistSweepM_le xs g lam k ds _ _
    calc (greedyIndependentSetM xs d k).countQueries (ValueQuery.oracleOf g) +
          (1 + FreeM.countQueries (ValueQuery.oracleOf g)
            (if bestVal ≤ fT then gistSweepM xs lam k ds T fT
              else gistSweepM xs lam k ds best bestVal))
        ≤ k * xs.toFinset.card + (1 + ds.length * (k * xs.toFinset.card + 1)) := by omega
      _ = (ds.length + 1) * (k * xs.toFinset.card + 1) := by ring

/-- Exact equivalence between monadic `gistM` and pure `gist`. -/
theorem eval_gistM (xs : List α) (g : Finset α → ℝ) (lam ε : ℝ) (k : ℕ) :
    (gistM xs lam ε k).eval (ValueQuery.oracleOf g) = gist xs g lam ε k := by
  unfold gistM gist
  simp only [FreeM.eval_bind, eval_greedyIndependentSetM, ValueQuery.eval_ask,
    ValueQuery.oracleOf_value, ← mdmsObj_eq_add]
  split_ifs <;> exact eval_gistSweepM xs g lam k _ _

/-- Explicit value-oracle query bound for `GIST`: at most
`(|D| + 1) · (k · |V| + 1) + 1` submodular value queries. -/
theorem countQueries_gistM_le (xs : List α) (g : Finset α → ℝ) (lam ε : ℝ) (k : ℕ) :
    (gistM xs lam ε k).countQueries (ValueQuery.oracleOf g) ≤
      (gistThresholdCount ε + 1) * (k * xs.toFinset.card + 1) + 1 := by
  unfold gistM
  simp only [FreeM.countQueries_bind, ValueQuery.countQueries_ask, ValueQuery.eval_ask,
    ValueQuery.oracleOf_value]
  have h1 := countQueries_greedyIndependentSetM_le xs g 0 k
  have h2 := countQueries_gistSweepM_le xs g lam k (gistThresholds (diameter xs.toFinset) ε)
  rw [length_gistThresholds] at h2
  calc (greedyIndependentSetM xs 0 k).countQueries (ValueQuery.oracleOf g) +
        (1 + (1 + _))
      ≤ k * xs.toFinset.card + (1 + (1 + gistThresholdCount ε * (k * xs.toFinset.card + 1))) :=
        Nat.add_le_add h1 (Nat.add_le_add_left (Nat.add_le_add_left (h2 _ _) 1) 1)
    _ = (gistThresholdCount ε + 1) * (k * xs.toFinset.card + 1) + 1 := by ring

/-- **Theorem 3.1 (`thm:submod_main_approx_theorem`, oracle complexity)**: For `0 < ε ≤ 1/2`,
`n = |V| ≥ 1`, and `k ≥ 1`, `GIST` uses at most `12 · n · k · log_{1+ε}(1/ε)` submodular value
oracle queries (`O(n k log_{1+ε}(1/ε))`). -/
theorem gistM_queryCount_bigO (xs : List α) (g : Finset α → ℝ) (lam : ℝ)
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) {k : ℕ} (hn : 1 ≤ xs.toFinset.card) (hk : 1 ≤ k) :
    ((gistM xs lam ε k).countQueries (ValueQuery.oracleOf g) : ℝ) ≤
      12 * (xs.toFinset.card : ℝ) * (k : ℝ) * (Real.log (1 / ε) / Real.log (1 + ε)) := by
  have hcnt : ((gistM xs lam ε k).countQueries (ValueQuery.oracleOf g) : ℝ) ≤
      ((gistThresholdCount ε : ℝ) + 1) * ((k : ℝ) * (xs.toFinset.card : ℝ) + 1) + 1 := by
    exact_mod_cast countQueries_gistM_le xs g lam ε k
  have hD := gistThresholdCount_le ε hε0 (by linarith)
  have hlog1eps : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hlog2_le : Real.log 2 ≤ Real.log (1 / ε) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hε0).2 (by linarith))
  have hlog1e_ge : Real.log (1 + ε) ≤ Real.log (1 / ε) :=
    Real.log_le_log (by linarith) ((le_div_iff₀ hε0).2 (by nlinarith))
  have hratio_ge_one : 1 ≤ Real.log (1 / ε) / Real.log (1 + ε) :=
    (one_le_div hlog1eps).2 hlog1e_ge
  have hlog2e : Real.log (2 / ε) = Real.log 2 + Real.log (1 / ε) := by
    rw [show 2 / ε = 2 * (1 / ε) by ring, Real.log_mul (by norm_num) (by positivity)]
  have hD_le : (gistThresholdCount ε : ℝ) + 1 ≤
      4 * (Real.log (1 / ε) / Real.log (1 + ε)) := by
    have hdiv_le : Real.log (2 / ε) / Real.log (1 + ε) ≤
        2 * (Real.log (1 / ε) / Real.log (1 + ε)) := by
      rw [hlog2e, add_div]
      have : Real.log 2 / Real.log (1 + ε) ≤ Real.log (1 / ε) / Real.log (1 + ε) :=
        div_le_div_of_nonneg_right hlog2_le hlog1eps.le
      linarith
    linarith
  have hnk : (1 : ℝ) ≤ (xs.toFinset.card : ℝ) * (k : ℝ) := by
    have h1 : (1 : ℝ) ≤ xs.toFinset.card := by exact_mod_cast hn
    have h2 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hkn1 : (k : ℝ) * (xs.toFinset.card : ℝ) + 1 ≤ 2 * ((xs.toFinset.card : ℝ) * (k : ℝ)) := by
    nlinarith
  have hD_pos : 0 ≤ (gistThresholdCount ε : ℝ) + 1 := by positivity
  calc ((gistM xs lam ε k).countQueries (ValueQuery.oracleOf g) : ℝ)
      ≤ ((gistThresholdCount ε : ℝ) + 1) * ((k : ℝ) * (xs.toFinset.card : ℝ) + 1) + 1 := hcnt
    _ ≤ (4 * (Real.log (1 / ε) / Real.log (1 + ε))) * (2 * ((xs.toFinset.card : ℝ) * (k : ℝ))) +
          1 := by nlinarith
    _ ≤ 8 * (xs.toFinset.card : ℝ) * (k : ℝ) * (Real.log (1 / ε) / Real.log (1 + ε)) +
          4 * (xs.toFinset.card : ℝ) * (k : ℝ) * (Real.log (1 / ε) / Real.log (1 + ε)) := by
        have : (1 : ℝ) ≤ (xs.toFinset.card : ℝ) * (k : ℝ) *
            (Real.log (1 / ε) / Real.log (1 + ε)) := by nlinarith
        nlinarith
    _ = 12 * (xs.toFinset.card : ℝ) * (k : ℝ) * (Real.log (1 / ε) / Real.log (1 + ε)) := by ring

end OracleComplexity

/-! ### Non-vacuity witness on a genuine metric space -/

/-- Non-degenerate intended-domain witness verifying that the hypotheses of Theorems 3.1 and 3.3
hold jointly on a 4-point subset of `ℝ` with positive linear weights `w(x) = |x| + 1`, `λ = 1`,
`ε = 1/4`, and `k = 2`. -/
theorem gist_hypotheses_nonvacuous :
    let xs : List ℝ := [0, 1, 3, 6]
    let w : ℝ → ℝ := fun x ↦ |x| + 1
    let g : Finset ℝ → ℝ := fun S ↦ ∑ v ∈ S, w v
    IsSubmodular g ∧ Monotone g ∧ 0 ≤ g ∅ ∧ (∀ v, 0 ≤ w v) ∧
      (1 / 2 - (1 / 4 : ℝ)) * mdmsOpt xs.toFinset g 1 2 ≤
        mdmsObj xs.toFinset g 1 (gist xs g 1 (1 / 4) 2) ∧
      (2 / 3 - (1 / 4 : ℝ)) * mdmsOpt xs.toFinset g 1 2 ≤
        mdmsObj xs.toFinset g 1 (gist xs g 1 (1 / 4) 2) := by
  intro xs w g
  have hw : ∀ v : ℝ, 0 ≤ w v := fun v ↦ by dsimp only [w]; positivity
  have hsub : IsSubmodular g := by
    intro A B
    have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := w)
    dsimp only [g]
    linarith
  have hmono : Monotone g := fun A B hAB ↦
    Finset.sum_le_sum_of_subset_of_nonneg hAB fun x _ _ ↦ hw x
  have hg0 : 0 ≤ g ∅ := by simp [g]
  refine ⟨hsub, hmono, hg0, hw, ?_, ?_⟩
  · exact gist_submod_approx xs hsub hmono hg0 zero_le_one (by norm_num) 2
  · exact gist_linear_approx xs hw zero_le_one (by norm_num) 2

end Papers.arxiv_2405_18754

