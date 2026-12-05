module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Pham, Hoang Ta, Hoa T. Vu,
   "Constructing Decision Trees from Data Streams", arXiv:2403.19867,
   https://arxiv.org/abs/2403.19867. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Communication.Disjointness
public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Streaming.Basic
public import CslibFrontier.Computability.Streaming.MultiPass
public import Papers.arxiv_2403_19867.Concentration
public import Papers.arxiv_2403_19867.Defs
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Categorical Classification Algorithms and Multi-Pass Space Lower Bound

This module formalizes Section 3.2 of "Constructing Decision Trees from Data Streams"
(`arXiv:2403.19867`, `main.tex` lines 216–233, 813–862):

- **Exact 1-pass algorithm for Theorem `thm:main-classification-categorical` (1)**
  (`main.tex:225–227`, `820–835`): Exact characterization
  `catClassOpt x y = (∑ c, min (catValCount x y false c) (catValCount x y true c)) / m`
  (`catClassOpt_eq_sum_min`), the 1-pass streaming algorithm `catClassExactAlg` achieving exact
  optimality (`catClassExactAlg_correct`) with `O(1)` update time, `O(N)` post-processing time,
  and formal bit-space `Cslib.Streaming.Algorithm.SpaceLE` in `2 N ⌈log₂(m + 1)⌉` bits
  (`catClassExactAlg_spaceLE`), establishing Theorem `thm:main-classification-categorical` (1)
  unconditionally with zero additive error (hence `≤ OPT + ε` for every `ε ≥ 0` in
  `Õ(N) ≤ Õ(N / ε)` space).
- **Repaired uniform-sampling proof for categorical classification**
  (`catClassSampling_highProb`): Uniform Bernoulli sampling with `p = min 1 (C N / (ε² m))`
  concentrates all `2 * 2 ^ N` subset-label counts simultaneously within `±(ε / 8) m` via
  `sampling_additive_chernoff`, giving `L(A, Aᶜ) ≤ OPT + ε` with probability at least `1 - 1 / N`.
- **Theorem `thm:disjoiness`** (`main.tex:845–848`): Public-coin and private-coin randomized
  `Ω(N)` communication complexity lower bounds for `Cslib.Communication.disjointness`
  (`disjointness_publicCoin_lower_bound`, `disjointness_privateCoin_lower_bound`), recalled from
  `CslibFrontier.Computability.Communication.Disjointness`.
- **Theorem `thm:main-classification-categorical` (2)** (`main.tex:230`, `852–860`): Exact
  streaming reduction from `disjointness` on `BitString N` (`catStreamA`, `catStreamB`,
  `catClassOpt_eq_zero_iff_disjoint`) and unconditional multi-pass randomized space lower bound
  `N ≤ 2 ^ 16 * ((2 * p - 1) * b + 1) + 2 ^ 12` (`categorical_multipass_space_lower_bound`) for
  any `p`-pass `b`-bit randomized streaming algorithm achieving any finite multiplicative
  approximation factor `α ≥ 1` to `catClassOpt` with error probability at most `1 / 3`.
-/

public section

namespace Papers.arxiv_2403_19867

open scoped unitInterval
open Finset
open Cslib.Probability.PMF
open Cslib (BitString)

/-! ### Exact 1-pass categorical classification (`thm:main-classification-categorical` (1)) -/

/-- Count of stream items with category `c : Fin N` and binary label `u : Bool`. -/
def catValCount {N m : ℕ} (x : Fin m → Fin N) (y : Fin m → Bool) (u : Bool) (c : Fin N) : ℕ :=
  #{i : Fin m | x i = c ∧ y i = u}

/-- Category-level decomposition of `catClassCount`: summing `catValCount` over `c ∈ S` equals
`catClassCount x y u S`. -/
theorem catClassCount_eq_sum_catValCount {N m : ℕ} (x : Fin m → Fin N) (y : Fin m → Bool)
    (u : Bool) (S : Finset (Fin N)) :
    catClassCount x y u S = ∑ c ∈ S, catValCount x y u c := by
  rw [catClassCount_eq_card]
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin N))
      (fun c => Finset.univ.filter fun i : Fin m => x i = c ∧ y i = u) := by
    intro c₁ _ c₂ _ hne
    exact Finset.disjoint_left.mpr fun i hi1 hi2 => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      exact hne (hi1.1.symm.trans hi2.1)
  have hunion : S.biUnion (fun c => Finset.univ.filter fun i : Fin m => x i = c ∧ y i = u) =
      Finset.univ.filter fun i : Fin m => x i ∈ S ∧ y i = u := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, hcS, rfl, hy⟩
      exact ⟨hcS, hy⟩
    · rintro ⟨hxS, hy⟩
      exact ⟨x i, hxS, rfl, hy⟩
  rw [← hunion, Finset.card_biUnion hdisj]
  rfl

/-- Exact closed-form optimal partition for binary categorical classification: placing each
category `c` into `A` iff `false` has at least as many occurrences as `true` minimizes
`catClassLoss`. -/
def catOptPartition {N m : ℕ} (x : Fin m → Fin N) (y : Fin m → Bool) : Finset (Fin N) :=
  Finset.univ.filter fun c => catValCount x y true c ≤ catValCount x y false c

/-- Every partition `(A, Aᶜ)` has categorical loss at least
`(∑ c, min (catValCount x y false c) (catValCount x y true c)) / m`. -/
theorem sum_min_catValCount_div_le_catClassLoss {N m : ℕ} (x : Fin m → Fin N) (y : Fin m → Bool)
    (A : Finset (Fin N)) :
    ((∑ c : Fin N, min (catValCount x y false c) (catValCount x y true c) : ℕ) : ℝ) / (m : ℝ) ≤
      catClassLoss x y A Aᶜ := by
  rw [catClassLoss_eq_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
  have hA : ∑ c ∈ A, min (catValCount x y false c) (catValCount x y true c) ≤
      min (catClassCount x y false A) (catClassCount x y true A) := by
    rw [catClassCount_eq_sum_catValCount, catClassCount_eq_sum_catValCount]
    exact le_min (Finset.sum_le_sum fun c _ => min_le_left _ _)
      (Finset.sum_le_sum fun c _ => min_le_right _ _)
  have hAc : ∑ c ∈ Aᶜ, min (catValCount x y false c) (catValCount x y true c) ≤
      min (catClassCount x y false Aᶜ) (catClassCount x y true Aᶜ) := by
    rw [catClassCount_eq_sum_catValCount, catClassCount_eq_sum_catValCount]
    exact le_min (Finset.sum_le_sum fun c _ => min_le_left _ _)
      (Finset.sum_le_sum fun c _ => min_le_right _ _)
  have hsum : ∑ c : Fin N, min (catValCount x y false c) (catValCount x y true c) =
      (∑ c ∈ A, min (catValCount x y false c) (catValCount x y true c)) +
        ∑ c ∈ Aᶜ, min (catValCount x y false c) (catValCount x y true c) := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  exact_mod_cast (hsum.le.trans (Nat.add_le_add hA hAc))

/-- `catOptPartition x y` attains exact loss
`(∑ c, min (catValCount x y false c) (catValCount x y true c)) / m`. -/
theorem catClassLoss_catOptPartition {N m : ℕ} (x : Fin m → Fin N) (y : Fin m → Bool) :
    catClassLoss x y (catOptPartition x y) (catOptPartition x y)ᶜ =
      ((∑ c : Fin N, min (catValCount x y false c) (catValCount x y true c) : ℕ) : ℝ) /
        (m : ℝ) := by
  set A := catOptPartition x y
  have hA_min : min (catClassCount x y false A) (catClassCount x y true A) =
      ∑ c ∈ A, min (catValCount x y false c) (catValCount x y true c) := by
    rw [catClassCount_eq_sum_catValCount, catClassCount_eq_sum_catValCount]
    have hle : ∑ c ∈ A, catValCount x y true c ≤ ∑ c ∈ A, catValCount x y false c :=
      Finset.sum_le_sum fun c hc => (Finset.mem_filter.mp hc).2
    rw [min_eq_right hle]
    refine Finset.sum_congr rfl fun c hc => ?_
    exact (min_eq_right (Finset.mem_filter.mp hc).2).symm
  have hAc_min : min (catClassCount x y false Aᶜ) (catClassCount x y true Aᶜ) =
      ∑ c ∈ Aᶜ, min (catValCount x y false c) (catValCount x y true c) := by
    rw [catClassCount_eq_sum_catValCount, catClassCount_eq_sum_catValCount]
    have hle : ∑ c ∈ Aᶜ, catValCount x y false c ≤ ∑ c ∈ Aᶜ, catValCount x y true c := by
      refine Finset.sum_le_sum fun c hc => ?_
      have hnot : ¬(catValCount x y true c ≤ catValCount x y false c) := by
        simpa [A, catOptPartition] using hc
      omega
    rw [min_eq_left hle]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hnot : ¬(catValCount x y true c ≤ catValCount x y false c) := by
      simpa [A, catOptPartition] using hc
    exact (min_eq_left (by omega)).symm
  have hsum : ∑ c : Fin N, min (catValCount x y false c) (catValCount x y true c) =
      (∑ c ∈ A, min (catValCount x y false c) (catValCount x y true c)) +
        ∑ c ∈ Aᶜ, min (catValCount x y false c) (catValCount x y true c) := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  rw [catClassLoss_eq_div, ← Nat.cast_min, ← Nat.cast_min, hA_min, hAc_min, hsum, Nat.cast_add]

/-- Exact formula for optimal binary categorical classification loss `catClassOpt x y`. -/
theorem catClassOpt_eq_sum_min {N m : ℕ} (x : Fin m → Fin N) (y : Fin m → Bool) :
    catClassOpt x y =
      ((∑ c : Fin N, min (catValCount x y false c) (catValCount x y true c) : ℕ) : ℝ) /
        (m : ℝ) := by
  refine le_antisymm ?_ ?_
  · rw [← catClassLoss_catOptPartition x y]
    exact catClassOpt_le x y (A := catOptPartition x y) (B := (catOptPartition x y)ᶜ)
      disjoint_compl_right (Finset.union_compl _)
  · obtain ⟨A, hA⟩ := exists_catClassLoss_eq_catClassOpt x y
    rw [← hA]
    exact sum_min_catValCount_div_le_catClassLoss x y A

/-- Exact 1-pass streaming algorithm for binary categorical classification: maintains two
integer counters `(cnt_false(c), cnt_true(c))` per category `c : Fin N` (`O(1)` update time,
`O(N log m)` bits of space) and outputs the optimal partition `{c | cnt_true(c) ≤ cnt_false(c)}`
in `O(N)` post-processing time. -/
def catClassExactAlg (N : ℕ) :
    Cslib.Streaming.Algorithm (Fin N → ℕ × ℕ) (Fin N × Bool) (Finset (Fin N)) where
  init := fun _ => (0, 0)
  update st item := fun c =>
    if c = item.1 then
      if item.2 then ((st c).1, (st c).2 + 1) else ((st c).1 + 1, (st c).2)
    else st c
  output st := Finset.univ.filter fun c => (st c).2 ≤ (st c).1

private theorem catClassExactAlg_state_spec (N : ℕ) (s : List (Fin N × Bool)) :
    ∀ c : Fin N,
      ((catClassExactAlg N).state s c).1 =
        catValCount (fun i : Fin s.length => (s[i]).1) (fun i => (s[i]).2) false c ∧
      ((catClassExactAlg N).state s c).2 =
        catValCount (fun i : Fin s.length => (s[i]).1) (fun i => (s[i]).2) true c := by
  induction s using List.reverseRecOn with
  | nil =>
    intro c
    simp [Cslib.Streaming.Algorithm.state, Cslib.Streaming.Algorithm.stateFrom_nil,
      catClassExactAlg, catValCount]
  | append_singleton s a ih =>
    intro c
    rw [Cslib.Streaming.Algorithm.state_append, Cslib.Streaming.Algorithm.stateFrom_cons,
      Cslib.Streaming.Algorithm.stateFrom_nil]
    set st := (catClassExactAlg N).state s
    obtain ⟨h0, h1⟩ := ih c
    set n := s.length
    have hlen : (s ++ [a]).length = n + 1 := by simp [n]
    have hcnt (u : Bool) :
        catValCount (fun i : Fin (s ++ [a]).length => (s ++ [a])[i].1)
          (fun i => (s ++ [a])[i].2) u c =
        catValCount (fun i : Fin n => s[i].1) (fun i => s[i].2) u c +
          if a.1 = c ∧ a.2 = u then 1 else 0 := by
      unfold catValCount
      have hcard_sum (l : List (Fin N × Bool)) :
          #{i : Fin l.length | l[i].1 = c ∧ l[i].2 = u} =
            ∑ i : Fin l.length, if l[i].1 = c ∧ l[i].2 = u then 1 else 0 := by
        simp only [Finset.card_filter]
      rw [hcard_sum (s ++ [a]), hcard_sum s]
      rw [← Equiv.sum_comp (finCongr hlen).symm, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp [finCongr, List.getElem_append_left i.2]
      · simp [finCongr, n]
    rw [hcnt false, hcnt true, ← h0, ← h1]
    change (if c = a.1 then
        if a.2 then ((st c).1, (st c).2 + 1) else ((st c).1 + 1, (st c).2)
      else st c).1 = _ ∧
      (if c = a.1 then
        if a.2 then ((st c).1, (st c).2 + 1) else ((st c).1 + 1, (st c).2)
      else st c).2 = _
    by_cases hca : c = a.1
    · subst hca
      cases ha2 : a.2 <;> simp
    · have hac : a.1 ≠ c := Ne.symm hca
      simp [hca, hac]

/-- **Theorem `thm:main-classification-categorical` (1) (exactness, `main.tex:225–227`)**:
`catClassExactAlg` runs in 1 pass over the stream `(x_i, y_i)` and outputs an exact optimal
partition `(A, Aᶜ)` achieving `catClassLoss x y A Aᶜ = catClassOpt x y` (hence `≤ OPT + ε`
for every `ε ≥ 0`). -/
theorem catClassExactAlg_correct {N m : ℕ} (x : Fin m → Fin N) (y : Fin m → Bool) :
    let A := (catClassExactAlg N).run (List.ofFn fun i : Fin m => (x i, y i))
    catClassLoss x y A Aᶜ = catClassOpt x y := by
  intro A
  set s := List.ofFn fun i : Fin m => (x i, y i)
  have hlen : s.length = m := by simp [s]
  have hspec := catClassExactAlg_state_spec N s
  have hval (u : Bool) (c : Fin N) :
      catValCount (fun i : Fin s.length => s[i].1) (fun i => s[i].2) u c =
        catValCount x y u c := by
    unfold catValCount
    refine Finset.card_bij (fun i _ => Fin.cast hlen i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, s, Fin.getElem_fin,
        List.getElem_ofFn] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h
      exact Fin.cast_injective hlen h
    · intro i hi
      refine ⟨Fin.cast hlen.symm i, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, s, Fin.getElem_fin,
        List.getElem_ofFn] at hi ⊢
      exact hi
  have hA : (catClassExactAlg N).run s = catOptPartition x y := by
    change Finset.univ.filter (fun c => ((catClassExactAlg N).state s c).2 ≤
      ((catClassExactAlg N).state s c).1) = catOptPartition x y
    ext c
    simp only [catOptPartition, Finset.mem_filter, Finset.mem_univ, true_and, (hspec c).1,
      (hspec c).2, hval]
  rw [show A = catOptPartition x y from hA, catClassLoss_catOptPartition, catClassOpt_eq_sum_min]

/-- **Theorem `thm:main-classification-categorical` (1) (bit-space bound, `main.tex:225–227`)**:
`catClassExactAlg N` uses at most `b` bits of memory on streams of length at most `m` whenever
`((m + 1) * (m + 1)) ^ N ≤ 2 ^ b` (i.e., `2 N ⌈log₂(m + 1)⌉ = O(N log m)` bits). -/
theorem catClassExactAlg_spaceLE {N m b : ℕ} (hb : ((m + 1) * (m + 1)) ^ N ≤ 2 ^ b) :
    (catClassExactAlg N).SpaceLE m b := by
  let enc : (Fin N → Fin (m + 1) × Fin (m + 1)) → (Fin N → ℕ × ℕ) :=
    fun f c => ((f c).1.val, (f c).2.val)
  refine Cslib.Streaming.Algorithm.spaceLE_of_subset_finset (T := Finset.univ.image enc) ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    have hspec := catClassExactAlg_state_spec N s
    have hle (u : Bool) (c : Fin N) :
        catValCount (fun i : Fin s.length => s[i].1) (fun i => s[i].2) u c ≤ m := by
      unfold catValCount
      exact ((Finset.card_filter_le (Finset.univ : Finset (Fin s.length)) _).trans_eq
        (by rw [Finset.card_univ, Fintype.card_fin])).trans hs
    let g : Fin N → Fin (m + 1) × Fin (m + 1) := fun c =>
      (⟨((catClassExactAlg N).state s c).1, Nat.lt_succ_of_le ((hspec c).1.le.trans (hle false c))⟩,
       ⟨((catClassExactAlg N).state s c).2, Nat.lt_succ_of_le ((hspec c).2.le.trans (hle true c))⟩)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩)
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hb

/-! ### Repaired uniform-sampling proof for categorical classification (`main.tex:820–835`) -/

/-- Sampled categorical subset count `k_{u, S}(ω)` under Bernoulli(`p`) sampling. -/
def catSampledCount {N m : ℕ} (x : Fin m → Fin N) (y : Fin m → Bool) (u : Bool)
    (S : Finset (Fin N)) (ω : Fin m → Bool) : ℕ :=
  sampleCount (Finset.univ.filter fun i : Fin m => x i ∈ S ∧ y i = u) ω

/-- Sampled categorical loss estimate `L̃(A, Aᶜ)` from rescaled counts `k_{u, S}(ω) / p`. -/
noncomputable def catSampledLoss {N m : ℕ} (x : Fin m → Fin N) (y : Fin m → Bool)
    (p : ℝ) (ω : Fin m → Bool) (A : Finset (Fin N)) : ℝ :=
  (min ((catSampledCount x y false A ω : ℝ) / p) ((catSampledCount x y true A ω : ℝ) / p) +
    min ((catSampledCount x y false Aᶜ ω : ℝ) / p) ((catSampledCount x y true Aᶜ ω : ℝ) / p)) /
    (m : ℝ)

/-- Output partition minimizing the sampled categorical loss `catSampledLoss x y p ω`. -/
noncomputable def selectMinCatSplit {N m : ℕ} (x : Fin m → Fin N) (y : Fin m → Bool)
    (p : ℝ) (ω : Fin m → Bool) : Finset (Fin N) :=
  Classical.choose (Finset.exists_min_image (Finset.univ : Finset (Finset (Fin N)))
    (catSampledLoss x y p ω) Finset.univ_nonempty)

private theorem abs_min_sub_min_le (a a' b b' δ : ℝ)
    (ha : |a - a'| ≤ δ) (hb : |b - b'| ≤ δ) :
    |min a b - min a' b'| ≤ δ := by
  rw [abs_le] at ha hb ⊢
  constructor
  · rcases min_cases a b with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin]; linarith [min_le_left a' b']
    · rw [hmin]; linarith [min_le_right a' b']
  · rcases min_cases a' b' with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin]; linarith [min_le_left a b]
    · rw [hmin]; linarith [min_le_right a b]

/-- Repaired uniform-sampling guarantee for categorical classification (`main.tex:820–835`):
sampling each observation independently with probability `p = min 1 (C * N / (ε² * m))`
(`C ≥ 408`, `N ≥ 2`, `ε ∈ (0, 1]`) concentrates all `2 * 2^N` subset-label counts within
`±(ε / 8) m` simultaneously, so minimizing `catSampledLoss` yields a partition `(A, Aᶜ)` with
`catClassLoss x y A Aᶜ ≤ catClassOpt x y + ε` with probability at least `1 - 1 / N`. -/
theorem catClassSampling_highProb {N m : ℕ} (hN : 2 ≤ N) (hm : 0 < m)
    (x : Fin m → Fin N) (y : Fin m → Bool) {ε C : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hC : 408 ≤ C)
    (p : I) (hp_eq : (p : ℝ) = min 1 (C * (N : ℝ) / (ε ^ 2 * (m : ℝ)))) :
    1 - 1 / (N : ℝ) ≤
      ((bernoulliSamplePMF m p).toOuterMeasure
        {ω | let A := selectMinCatSplit x y (p : ℝ) ω
             catClassLoss x y A Aᶜ ≤ catClassOpt x y + ε}).toReal := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hp0 : 0 < (p : ℝ) := by
    rw [hp_eq]
    exact lt_min zero_lt_one (by positivity)
  set Eout : Set (Fin m → Bool) :=
    {ω | let A := selectMinCatSplit x y (p : ℝ) ω
         catClassLoss x y A Aᶜ ≤ catClassOpt x y + ε}
  set Egood : Set (Fin m → Bool) :=
    {ω | ∀ (S : Finset (Fin N)) (u : Bool),
      |(catSampledCount x y u S ω : ℝ) / (p : ℝ) - (catClassCount x y u S : ℝ)| ≤
        (ε / 8) * (m : ℝ)}
  have hsub : Egood ⊆ Eout := by
    intro ω hω
    have hloss_err : ∀ A : Finset (Fin N),
        |catSampledLoss x y (p : ℝ) ω A - catClassLoss x y A Aᶜ| ≤ ε / 4 := by
      intro A
      rw [catSampledLoss, catClassLoss_eq_div, ← sub_div, abs_div, abs_of_pos hmR,
        div_le_iff₀ hmR]
      have h1 := abs_min_sub_min_le _ _ _ _ ((ε / 8) * (m : ℝ)) (hω A false) (hω A true)
      have h2 := abs_min_sub_min_le _ _ _ _ ((ε / 8) * (m : ℝ)) (hω Aᶜ false) (hω Aᶜ true)
      have htri : |min ((catSampledCount x y false A ω : ℝ) / (p : ℝ))
              ((catSampledCount x y true A ω : ℝ) / (p : ℝ)) +
            min ((catSampledCount x y false Aᶜ ω : ℝ) / (p : ℝ))
              ((catSampledCount x y true Aᶜ ω : ℝ) / (p : ℝ)) -
            ((min (catClassCount x y false A) (catClassCount x y true A) : ℝ) +
              (min (catClassCount x y false Aᶜ) (catClassCount x y true Aᶜ) : ℝ))| ≤
          |min ((catSampledCount x y false A ω : ℝ) / (p : ℝ))
              ((catSampledCount x y true A ω : ℝ) / (p : ℝ)) -
            (min (catClassCount x y false A) (catClassCount x y true A) : ℝ)| +
          |min ((catSampledCount x y false Aᶜ ω : ℝ) / (p : ℝ))
              ((catSampledCount x y true Aᶜ ω : ℝ) / (p : ℝ)) -
            (min (catClassCount x y false Aᶜ) (catClassCount x y true Aᶜ) : ℝ)| := by
        have hrew : ∀ u1 u2 v1 v2 : ℝ, (u1 + u2) - (v1 + v2) = (u1 - v1) + (u2 - v2) := by
          intros; ring
        rw [hrew]
        exact abs_add_le _ _
      linarith
    obtain ⟨AStar, hAStar⟩ := exists_catClassLoss_eq_catClassOpt x y
    set AOut := selectMinCatSplit x y (p : ℝ) ω
    have hmin : catSampledLoss x y (p : ℝ) ω AOut ≤ catSampledLoss x y (p : ℝ) ω AStar :=
      (Classical.choose_spec (Finset.exists_min_image (Finset.univ : Finset (Finset (Fin N)))
        (catSampledLoss x y (p : ℝ) ω) Finset.univ_nonempty)).2 AStar (Finset.mem_univ _)
    have he1 := (abs_le.mp (hloss_err AOut)).1
    have he2 := (abs_le.mp (hloss_err AStar)).2
    change catClassLoss x y AOut AOutᶜ ≤ catClassOpt x y + ε
    linarith
  by_cases hclamp : (1 : ℝ) ≤ C * (N : ℝ) / (ε ^ 2 * (m : ℝ))
  · have hp1 : (p : ℝ) = 1 := by rw [hp_eq, min_eq_left hclamp]
    have hp_val : p = 1 := Subtype.ext hp1
    have hpmf1 : bernoulliSamplePMF m p = PMF.pure (fun _ => true) :=
      hp_val ▸ bernoulliSamplePMF_one m
    have hall_true : (fun _ : Fin m => true) ∈ Egood := by
      intro S u
      have hcnt : catSampledCount x y u S (fun _ => true) = catClassCount x y u S := by
        rw [catSampledCount, sampleCount_const_true, catClassCount_eq_card]
      rw [hcnt, hp1, div_one, sub_self, abs_zero]
      positivity
    have hprob1 : ((bernoulliSamplePMF m p).toOuterMeasure Eout).toReal = 1 := by
      rw [hpmf1, PMF.toOuterMeasure_pure_apply, ite_eq_left (hsub hall_true)]
      simp
    rw [hprob1]
    have : 0 ≤ 1 / (N : ℝ) := by positivity
    linarith
  · push Not at hclamp
    have hp_val : (p : ℝ) = C * (N : ℝ) / (ε ^ 2 * (m : ℝ)) := by
      rw [hp_eq, min_eq_right hclamp.le]
    set Ipairs : Finset (Finset (Fin N) × Bool) := Finset.univ
    set Bad : Finset (Fin N) × Bool → Set (Fin m → Bool) := fun q =>
      {ω | (ε / 8) * (m : ℝ) ≤
        |(catSampledCount x y q.2 q.1 ω : ℝ) / (p : ℝ) - (catClassCount x y q.2 q.1 : ℝ)|}
    have hbad_sub : Egoodᶜ ⊆ ⋃ q ∈ Ipairs, Bad q := by
      intro ω hω
      simp only [Egood, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
      obtain ⟨S, u, hgt⟩ := hω
      exact Set.mem_biUnion (Finset.mem_univ (S, u)) hgt.le
    have hbad_prob : ((bernoulliSamplePMF m p).toOuterMeasure Egoodᶜ).toReal ≤ 1 / (N : ℝ) := by
      have h1 := ENNReal.toReal_mono (toOuterMeasure_ne_top (bernoulliSamplePMF m p) _)
        (MeasureTheory.measure_mono (μ := (bernoulliSamplePMF m p).toOuterMeasure) hbad_sub)
      have h2 := Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le
        (bernoulliSamplePMF m p) Ipairs Bad
      have hterm : ∀ q ∈ Ipairs,
          ((bernoulliSamplePMF m p).toOuterMeasure (Bad q)).toReal ≤
            2 * Real.exp (-(3 * (N : ℝ))) := by
        intro q _
        have hch := sampling_additive_chernoff hm
          (Finset.univ.filter fun i : Fin m => x i ∈ q.1 ∧ y i = q.2) p hp0 hε0 hε1
        have hEqBad : Bad q =
            {ω | (ε / 8) * (m : ℝ) ≤
              |(sampleCount (Finset.univ.filter fun i : Fin m => x i ∈ q.1 ∧ y i = q.2) ω : ℝ) /
                  (p : ℝ) -
                ((Finset.univ.filter fun i : Fin m => x i ∈ q.1 ∧ y i = q.2).card : ℝ)|} := by
          ext ω; simp [Bad, catSampledCount, catClassCount_eq_card]
        rw [hEqBad]
        refine hch.trans ?_
        gcongr
        have hexp : ε ^ 2 * (p : ℝ) * (m : ℝ) / 136 = C / 136 * (N : ℝ) := by
          rw [hp_val]; field_simp
        rw [hexp]
        nlinarith
      have hcard : (Ipairs.card : ℝ) = 2 * (2 : ℝ) ^ N := by
        simp only [Ipairs, Finset.card_univ, Fintype.card_prod, Fintype.card_finset,
          Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring
      have hsum_le : ∑ q ∈ Ipairs, ((bernoulliSamplePMF m p).toOuterMeasure (Bad q)).toReal ≤
          4 * (2 : ℝ) ^ N * Real.exp (-(3 * (N : ℝ))) := by
        calc ∑ q ∈ Ipairs, ((bernoulliSamplePMF m p).toOuterMeasure (Bad q)).toReal
            ≤ ∑ _q ∈ Ipairs, (2 * Real.exp (-(3 * (N : ℝ)))) := Finset.sum_le_sum hterm
          _ = (Ipairs.card : ℝ) * (2 * Real.exp (-(3 * (N : ℝ)))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = 4 * (2 : ℝ) ^ N * Real.exp (-(3 * (N : ℝ))) := by rw [hcard]; ring
      have h2_le_exp : (2 : ℝ) ^ N ≤ Real.exp (N : ℝ) := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (2 : ℝ) ^ N ≤ (Real.exp 1) ^ N := pow_le_pow_left₀ (by norm_num) h2e N
          _ = Real.exp ((N : ℝ) * 1) := (Real.exp_nat_mul 1 N).symm
          _ = Real.exp (N : ℝ) := by rw [mul_one]
      have hfinal : 4 * (2 : ℝ) ^ N * Real.exp (-(3 * (N : ℝ))) ≤ 1 / (N : ℝ) := by
        have hmul : 4 * (2 : ℝ) ^ N * Real.exp (-(3 * (N : ℝ))) ≤
            4 * Real.exp (-(2 * (N : ℝ))) := by
          have h1' : 4 * (2 : ℝ) ^ N * Real.exp (-(3 * (N : ℝ))) ≤
              4 * Real.exp (N : ℝ) * Real.exp (-(3 * (N : ℝ))) := by
            have hepos : 0 ≤ Real.exp (-(3 * (N : ℝ))) := (Real.exp_pos _).le
            nlinarith
          refine h1'.trans_eq ?_
          rw [mul_assoc, ← Real.exp_add]
          congr 2; ring
        have hinv : 4 * (N : ℝ) ≤ Real.exp (2 * (N : ℝ)) := by
          have hq : 1 + 2 * (N : ℝ) + (2 * (N : ℝ)) ^ 2 / 2 ≤ Real.exp (2 * (N : ℝ)) := by
            have h := Real.sum_le_exp_of_nonneg (x := 2 * (N : ℝ)) (by positivity) 3
            simpa [Finset.sum_range_succ, Nat.factorial] using h
          nlinarith
        have h4 : 4 * Real.exp (-(2 * (N : ℝ))) ≤ 1 / (N : ℝ) := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hNpos]
          linarith
        exact hmul.trans h4
      exact (h1.trans h2).trans (hsum_le.trans hfinal)
    have hEout_ge : ((bernoulliSamplePMF m p).toOuterMeasure Egood).toReal ≤
        ((bernoulliSamplePMF m p).toOuterMeasure Eout).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top (bernoulliSamplePMF m p) _)
        (MeasureTheory.measure_mono (μ := (bernoulliSamplePMF m p).toOuterMeasure) hsub)
    have hcomp := toOuterMeasure_toReal_add_compl (bernoulliSamplePMF m p) Egood
    linarith

/-! ### Theorem `thm:disjoiness` & Theorem `thm:main-classification-categorical` (2) -/

/-- **Theorem `thm:disjoiness` (public-coin communication lower bound, `main.tex:845–848`)**:
Any public-coin randomized two-party protocol solving `Cslib.Communication.disjointness` on
`BitString N` with error at most `1 / 3` requires `Ω(N)` bits of communication
(recalled directly from `CslibFrontier.Computability.Communication.Disjointness`). -/
theorem disjointness_publicCoin_lower_bound (N : ℕ) :
    (N : ℕ∞) ≤
      2 ^ 16 * Cslib.Communication.PublicCoin.ecomplexityFun (1 / 3)
        (Cslib.Communication.disjointness : BitString N → BitString N → Bool) + 2 ^ 12 :=
  Cslib.Communication.PublicCoin.le_mul_ecomplexityFun_disjointness_add N

/-- **Theorem `thm:disjoiness` (private-coin communication lower bound, `main.tex:845–848`)**:
Any private-coin randomized two-party protocol solving `Cslib.Communication.disjointness` on
`BitString N` with error at most `1 / 3` requires `Ω(N)` bits of communication
(recalled directly from `CslibFrontier.Computability.Communication.Disjointness`). -/
theorem disjointness_privateCoin_lower_bound (N : ℕ) :
    (N : ℕ∞) ≤
      2 ^ 16 * Cslib.Communication.PrivateCoin.ecomplexityFun (1 / 3)
        (Cslib.Communication.disjointness : BitString N → BitString N → Bool) + 2 ^ 12 :=
  Cslib.Communication.PrivateCoin.le_mul_ecomplexityFun_disjointness_add N

/-- Alice's stream segment in the Disjointness reduction (`main.tex:853–854`): emits `(c, true)`
for each `c : Fin N` with `a c = true`. -/
def catDisjointStreamA {N : ℕ} (a : BitString N) : List (Fin N × Bool) :=
  ((List.finRange N).filter fun c => a c).map fun c => (c, true)

/-- Bob's stream segment in the Disjointness reduction (`main.tex:854`): emits `(c, false)`
for each `c : Fin N` with `b c = true`. -/
def catDisjointStreamB {N : ℕ} (b : BitString N) : List (Fin N × Bool) :=
  ((List.finRange N).filter fun c => b c).map fun c => (c, false)

/-- Length of the combined reduction stream `catDisjointStreamA a ++ catDisjointStreamB b` is at
most `2 * N`. -/
theorem catDisjointStream_length_le {N : ℕ} (a b : BitString N) :
    (catDisjointStreamA a ++ catDisjointStreamB b).length ≤ 2 * N := by
  have hA : (catDisjointStreamA a).length ≤ N := by
    simp only [catDisjointStreamA, List.length_map]
    exact (List.length_filter_le _ _).trans_eq (List.length_finRange)
  have hB : (catDisjointStreamB b).length ≤ N := by
    simp only [catDisjointStreamB, List.length_map]
    exact (List.length_filter_le _ _).trans_eq (List.length_finRange)
  rw [List.length_append]
  omega

/-- Optimal categorical classification loss of an arbitrary stream `s : List (Fin N × Bool)`. -/
noncomputable def streamCatClassOpt {N : ℕ} (s : List (Fin N × Bool)) : ℝ :=
  catClassOpt (fun i : Fin s.length => (s[i]).1) (fun i => (s[i]).2)

private theorem count_mem_finRange_filter {N : ℕ} (p : Fin N → Bool) (c : Fin N) :
    ((List.finRange N).filter p).count c = if p c then 1 else 0 := by
  have hnd : ((List.finRange N).filter p).Nodup := (List.nodup_finRange N).filter p
  by_cases hpc : p c = true
  · rw [ite_eq_left hpc]
    have hmem : c ∈ (List.finRange N).filter p :=
      List.mem_filter.mpr ⟨List.mem_finRange c, hpc⟩
    simpa [hmem] using (List.Nodup.count hnd (a := c))
  · rw [ite_eq_right hpc]
    have hnotmem : c ∉ (List.finRange N).filter p := by
      simp [hpc]
    exact List.count_eq_zero.mpr hnotmem

/-- Exact equivalence in the Disjointness reduction (`main.tex:855–858`): on the combined stream
`catDisjointStreamA a ++ catDisjointStreamB b`, `streamCatClassOpt = 0` iff `a` and `b` are
disjoint (`Cslib.Communication.disjointness a b = true`). -/
theorem streamCatClassOpt_eq_zero_iff_disjoint {N : ℕ} (a b : BitString N) :
    streamCatClassOpt (catDisjointStreamA a ++ catDisjointStreamB b) = 0 ↔
      Cslib.Communication.disjointness a b = true := by
  set s := catDisjointStreamA a ++ catDisjointStreamB b
  have hcat_count (c : Fin N) (u : Bool) :
      catValCount (fun i : Fin s.length => s[i].1) (fun i => s[i].2) u c =
        s.count (c, u) := by
    unfold catValCount
    have hcard : #{i : Fin s.length | s[i].1 = c ∧ s[i].2 = u} =
        #{i : Fin s.length | s[i] = (c, u)} := by
      refine congrArg Finset.card ?_
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
    rw [hcard]
    have hlist : ∀ (l : List (Fin N × Bool)) (z : Fin N × Bool),
        #{i : Fin l.length | l[i] = z} = l.count z := by
      intro l z
      induction l with
      | nil => simp
      | cons hd tl ih =>
        rw [List.count_cons, ← ih]
        simp only [Finset.card_filter, List.length_cons, Fin.sum_univ_succ, beq_iff_eq]
        by_cases h : hd = z
        · subst h; simp [add_comm]
        · simp [h]
    exact hlist s (c, u)
  have hcount_true (c : Fin N) : s.count (c, true) = if a c then 1 else 0 := by
    rw [List.count_append]
    have hB0 : (catDisjointStreamB b).count (c, true) = 0 := by
      refine List.count_eq_zero.mpr ?_
      simp [catDisjointStreamB]
    have hA : (catDisjointStreamA a).count (c, true) = ((List.finRange N).filter a).count c := by
      unfold catDisjointStreamA
      exact List.count_map_of_injective _ (fun c => (c, true))
        (fun _ _ h => (Prod.mk.inj h).1) c
    rw [hB0, add_zero, hA, count_mem_finRange_filter]
  have hcount_false (c : Fin N) : s.count (c, false) = if b c then 1 else 0 := by
    rw [List.count_append]
    have hA0 : (catDisjointStreamA a).count (c, false) = 0 := by
      refine List.count_eq_zero.mpr ?_
      simp [catDisjointStreamA]
    have hB : (catDisjointStreamB b).count (c, false) = ((List.finRange N).filter b).count c := by
      unfold catDisjointStreamB
      exact List.count_map_of_injective _ (fun c => (c, false))
        (fun _ _ h => (Prod.mk.inj h).1) c
    rw [hA0, zero_add, hB, count_mem_finRange_filter]
  have hopt : streamCatClassOpt s =
      ((∑ c : Fin N, min (if b c then 1 else 0) (if a c then 1 else 0) : ℕ) : ℝ) /
        (s.length : ℝ) := by
    rw [streamCatClassOpt, catClassOpt_eq_sum_min]
    congr 2
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hcat_count c false, hcat_count c true, hcount_false c, hcount_true c]
  rw [hopt]
  simp only [Cslib.Communication.disjointness, decide_eq_true_eq]
  constructor
  · intro h0 c
    by_contra hboth
    have ha : a c = true := by cases ha' : a c <;> simp [ha'] at hboth ⊢
    have hb : b c = true := by cases hb' : b c <;> simp [ha, hb'] at hboth ⊢
    have hsum_pos : 1 ≤ ∑ c' : Fin N, min (if b c' then 1 else 0) (if a c' then 1 else 0) := by
      have hle := Finset.single_le_sum (f := fun c' : Fin N =>
          min (if b c' then 1 else 0) (if a c' then 1 else 0))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
      simpa [ha, hb] using hle
    have hs_pos : 0 < s.length := by
      have hmem : (c, true) ∈ s := by
        rw [List.mem_append]
        exact Or.inl (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨List.mem_finRange c, ha⟩, rfl⟩)
      exact List.length_pos_of_mem hmem
    have hdiv_pos :
        0 < ((∑ c' : Fin N, min (if b c' then 1 else 0) (if a c' then 1 else 0) : ℕ) : ℝ) /
          (s.length : ℝ) := by
      have h1 : (0 : ℝ) < ((∑ c' : Fin N,
          min (if b c' then 1 else 0) (if a c' then 1 else 0) : ℕ) : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hsum_pos)
      have h2 : (0 : ℝ) < (s.length : ℝ) := Nat.cast_pos.mpr hs_pos
      exact div_pos h1 h2
    linarith
  · intro hdisj
    have hsum0 : ∑ c : Fin N, min (if b c then 1 else 0) (if a c then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      have hc := hdisj c
      cases ha' : a c <;> cases hb' : b c <;> simp [ha', hb'] at hc ⊢
    rw [hsum0, Nat.cast_zero, zero_div]

/-- **Theorem `thm:main-classification-categorical` (2) (`main.tex:230`, `852–860`)**:
Any `p`-pass (`p ≥ 1`), `b`-bit randomized streaming algorithm `μ` over streams of length at most
`m` (`2 * N ≤ m`) that outputs a multiplicative `α`-approximation (for any `α : ℝ`, e.g.,
`α = 1 + ε`) to `streamCatClassOpt` with failure probability at most `1 / 3` satisfies
`N ≤ 2 ^ 16 * ((2 * p - 1) * b + 1) + 2 ^ 12`, i.e., `b = Ω(N / p)`. -/
theorem categorical_multipass_space_lower_bound {S : Type*} {N p m b : ℕ} {α : ℝ}
    (hp : 0 < p) (hm : 2 * N ≤ m)
    (μ : Cslib.Streaming.MultiPass.Randomized S (Fin N × Bool) ℝ)
    (hμ : μ.SpaceLE p m b)
    (happrox : ∀ s : List (Fin N × Bool), s.length ≤ m →
      (μ.toOuterMeasure
        {A | ¬(streamCatClassOpt s ≤ A.run p s ∧
               A.run p s ≤ α * streamCatClassOpt s)}).toReal ≤ 1 / 3) :
    N ≤ 2 ^ 16 * ((2 * p - 1) * b + 1) + 2 ^ 12 := by
  classical
  let d : ℝ → Bool := fun v => decide (v = 0)
  have hcomm := Cslib.Streaming.MultiPass.Randomized.ecomplexityFun_le_of_spaceLE μ hp hμ
    (catDisjointStreamA (N := N)) (catDisjointStreamB (N := N))
    (fun a b => (catDisjointStream_length_le a b).trans hm) d
    (Cslib.Communication.disjointness : BitString N → BitString N → Bool)
    (ε := 1 / 3) (fun a b => ?_)
  · have hlb := disjointness_publicCoin_lower_bound N
    have hcomm' : Cslib.Communication.PublicCoin.ecomplexityFun (1 / 3)
        (Cslib.Communication.disjointness : BitString N → BitString N → Bool) ≤
        (((2 * p - 1) * b + 1 : ℕ) : ℕ∞) := by
      have hcast : (((2 * p - 1) * b + 1 : ℕ) : ℕ∞) = (2 * (p : ℕ∞) - 1) * (b : ℕ∞) + 1 := by
        rw [Nat.cast_add, Nat.cast_mul, ENat.natCast_sub, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one]
      rw [hcast]
      exact hcomm
    have hcomb : (N : ℕ∞) ≤ 2 ^ 16 * (((2 * p - 1) * b + 1 : ℕ) : ℕ∞) + 2 ^ 12 :=
      hlb.trans (by gcongr)
    exact_mod_cast hcomb
  · set s := catDisjointStreamA a ++ catDisjointStreamB b
    have hs_len : s.length ≤ m := (catDisjointStream_length_le a b).trans hm
    have hsub : {A : Cslib.Streaming.MultiPass S (Fin N × Bool) ℝ |
          d (A.run p s) ≠ Cslib.Communication.disjointness a b} ⊆
        {A | ¬(streamCatClassOpt s ≤ A.run p s ∧ A.run p s ≤ α * streamCatClassOpt s)} := by
      intro A hne hok
      apply hne
      have hopt_nn : 0 ≤ streamCatClassOpt s := by
        rw [streamCatClassOpt, catClassOpt_eq_sum_min]
        positivity
      have hiff := streamCatClassOpt_eq_zero_iff_disjoint a b
      have hval_zero_iff : A.run p s = 0 ↔ streamCatClassOpt s = 0 := by
        constructor
        · intro hv
          have hle : streamCatClassOpt s ≤ 0 := hv ▸ hok.1
          exact le_antisymm hle hopt_nn
        · intro h0
          rw [h0, mul_zero] at hok
          exact le_antisymm hok.2 hok.1
      change decide (A.run p s = 0) = Cslib.Communication.disjointness a b
      cases hdisj : Cslib.Communication.disjointness a b
      · rw [decide_eq_false_iff_not, hval_zero_iff]
        intro h0
        rw [hiff.mp h0] at hdisj
        cases hdisj
      · rw [decide_eq_true_iff, hval_zero_iff]
        exact hiff.mpr hdisj
    exact (ENNReal.toReal_mono (toOuterMeasure_ne_top μ _)
      (MeasureTheory.measure_mono (μ := μ.toOuterMeasure) hsub)).trans (happrox s hs_len)

end Papers.arxiv_2403_19867
