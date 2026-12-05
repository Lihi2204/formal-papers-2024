module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Skachkov, Denis Ponomaryov, Yuri
   Dorn, Alexander Demin, "Learning-Augmented Online Caching: New Upper Bounds",
   arXiv:2410.01760, https://arxiv.org/abs/2410.01760. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01760.ChainEvictionGraph
public import Papers.arxiv_2410_01760.RandAlg
public import Cslib.Probability.PMF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `AlternatingOracle`, `Corrector`, and Miss-Indexed Rank-Tape Coupling

This module formalizes Algorithms 1 and 2 of Skachkov, Ponomaryov, Dorn, and Demin
(`main.tex:266–308`) and establishes the exact distributional coupling between the online
randomized execution of `AlternatingOracle` and its miss-indexed `ν`-sorted rank-tape realization:

* `EvictMode` (`blindOracle | randomAlg | corrector`) and cyclic alternation `EvictMode.next`.
* Algorithm 2 (`correctorChoice`): evicts a cached page with expired prediction `ω i < t`
  minimizing `ω i`, falling back to `blindOracleChoice` if no cached prediction is expired.
* Algorithm 1 (`alternatingOracleExpectedCost`): a genuine online randomized caching algorithm
  whose expected miss count averages uniformly over the current cache on `RandomAlg` evictions
  without inspecting future requests.
* Exact distributional coupling (`alternatingOracleExpectedCost_eq_tape` and
  `alternatingOracleExpectedRA_eq_tape`) to the miss-indexed `ν`-sorted rank-tape trace
  `alternatingOracleTrace hk σ ω q` under `Cslib.Probability.PMF.uniformOfFintype (Fin T → Fin k)`.
* Key structural properties for downstream bounds: choice inequalities for `BlindOracle` and
  `Corrector`, rank–length inequality `q + 1 ≤ ν(c) - t` for `RandomAlg` evictions, and cyclic
  mode alternation along triggered chain edges.

## Main definitions

* `Papers.arxiv_2410_01760.EvictMode`: the three eviction modes of `AlternatingOracle`.
* `Papers.arxiv_2410_01760.blindOracleChoice`, `Papers.arxiv_2410_01760.correctorChoice`:
  deterministic choice rules for `BlindOracle` and Algorithm 2 (`Corrector`).
* `Papers.arxiv_2410_01760.alternatingOracleExpectedCost`: exact online expected miss count of
  Algorithm 1 (`AlternatingOracle`).
* `Papers.arxiv_2410_01760.alternatingOracleTrace`, `Papers.arxiv_2410_01760.evictModeOf`,
  `Papers.arxiv_2410_01760.rankTapePMF`: miss-indexed `ν`-sorted rank-tape execution of
  `AlternatingOracle`.

## Main results

* `Papers.arxiv_2410_01760.alternatingOracleExpectedCost_eq_tape`: distributional equivalence
  between the online `AlternatingOracle` expectation and the rank-tape expectation.
* `Papers.arxiv_2410_01760.triggers_evictMode_next`: along any triggered pair in a chain, the
  eviction mode advances cyclically (`blindOracle → randomAlg → corrector → blindOracle`).
* `Papers.arxiv_2410_01760.randomAlg_rank_le_len`: rank-tape lower bound `q + 1 ≤ ν(c) - t` on
  central-link lengths of `RandomAlg` evictions.
-/

public section

namespace Papers.arxiv_2410_01760

/-! ### Eviction modes and Algorithms 1–2 choice rules -/

/-- The three eviction strategies alternated by `AlternatingOracle` (Algorithm 1). -/
inductive EvictMode where
  | blindOracle
  | randomAlg
  | corrector
  deriving DecidableEq, Repr

/-- Cyclic strategy successor along a chain
(`BlindOracle → RandomAlg → Corrector → BlindOracle`). -/
@[expose] def EvictMode.next : EvictMode → EvictMode
  | .blindOracle => .randomAlg
  | .randomAlg => .corrector
  | .corrector => .blindOracle

@[simp] theorem EvictMode.next_blindOracle : EvictMode.next .blindOracle = .randomAlg := rfl

@[simp] theorem EvictMode.next_randomAlg : EvictMode.next .randomAlg = .corrector := rfl

@[simp] theorem EvictMode.next_corrector : EvictMode.next .corrector = .blindOracle := rfl

/-- Mode selected on a cache eviction miss given the last eviction mode of the requested page
(Algorithm 1, lines 1–10). -/
@[expose] def EvictMode.ofLast : Option EvictMode → EvictMode
  | none => .blindOracle
  | some m => m.next

section Choices

variable {α : Type*} [DecidableEq α] {k T : ℕ}

/-- `BlindOracle` eviction choice: maximizes `ω` over the nonempty cached index set `I`, breaking
ties deterministically by smallest arrival index `i.val`. -/
noncomputable def blindOracleChoice (ω : Fin T → ℝ) (I : Finset (Fin T))
    (hne : I.Nonempty) : Fin T := by
  classical
  let M := I.filter fun j ↦ ∀ a ∈ I, ω a ≤ ω j
  have hM : M.Nonempty := by
    obtain ⟨j, hj, hmax⟩ := I.exists_max_image ω hne
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hmax⟩⟩
  exact M.min' hM

theorem blindOracleChoice_mem (ω : Fin T → ℝ) (I : Finset (Fin T)) (hne : I.Nonempty) :
    blindOracleChoice ω I hne ∈ I := by
  classical
  unfold blindOracleChoice
  dsimp only
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

theorem le_blindOracleChoice (ω : Fin T → ℝ) (I : Finset (Fin T)) (hne : I.Nonempty)
    {a : Fin T} (ha : a ∈ I) :
    ω a ≤ ω (blindOracleChoice ω I hne) := by
  classical
  unfold blindOracleChoice
  dsimp only
  have hmem := Finset.mem_filter.mp (Finset.min'_mem
    (I.filter fun j ↦ ∀ b ∈ I, ω b ≤ ω j)
    (by
      obtain ⟨j, hj, hmax⟩ := I.exists_max_image ω hne
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, hmax⟩⟩))
  exact hmem.2 a ha

theorem blindOracleChoice_le_of_max (ω : Fin T → ℝ) (I : Finset (Fin T)) (hne : I.Nonempty)
    {j : Fin T} (hj : j ∈ I) (hmax : ∀ a ∈ I, ω a ≤ ω j) :
    blindOracleChoice ω I hne ≤ j := by
  classical
  unfold blindOracleChoice
  dsimp only
  exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨hj, hmax⟩)

/-- **Algorithm 2 (`Corrector`, `main.tex:296–308`)**:
Let `W = {i ∈ I | ω i < t}`. If `W` is nonempty, evict `i ∈ W` minimizing `ω i` (breaking ties by
smallest arrival index); otherwise fall back to `blindOracleChoice`. -/
noncomputable def correctorChoice (ω : Fin T → ℝ) (t : Fin T) (I : Finset (Fin T))
    (hne : I.Nonempty) : Fin T := by
  classical
  let W := I.filter fun i ↦ ω i < (t.val : ℝ)
  exact if hW : W.Nonempty then
    let M := W.filter fun j ↦ ∀ a ∈ W, ω j ≤ ω a
    have hM : M.Nonempty := by
      obtain ⟨j, hj, hmin⟩ := W.exists_min_image ω hW
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, hmin⟩⟩
    M.min' hM
  else blindOracleChoice ω I hne

theorem correctorChoice_mem (ω : Fin T → ℝ) (t : Fin T) (I : Finset (Fin T)) (hne : I.Nonempty) :
    correctorChoice ω t I hne ∈ I := by
  classical
  unfold correctorChoice
  dsimp only
  split_ifs with hW
  · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.min'_mem _ _)).1).1
  · exact blindOracleChoice_mem ω I hne

/-- If some cached page `a ∈ I` has an expired prediction `ω a < t`, then `Corrector` selects an
index `j ∈ I` with `ω j ≤ ω a`. -/
theorem correctorChoice_le_of_lt (ω : Fin T → ℝ) (t : Fin T) (I : Finset (Fin T))
    (hne : I.Nonempty) {a : Fin T} (ha : a ∈ I) (hlt : ω a < (t.val : ℝ)) :
    ω (correctorChoice ω t I hne) ≤ ω a := by
  classical
  unfold correctorChoice
  dsimp only
  let W := I.filter fun i ↦ ω i < (t.val : ℝ)
  have haW : a ∈ W := Finset.mem_filter.mpr ⟨ha, hlt⟩
  have hW : W.Nonempty := ⟨a, haW⟩
  simp only [W, hW, ↓reduceDIte]
  have hmem := Finset.mem_filter.mp (Finset.min'_mem
    (W.filter fun j ↦ ∀ b ∈ W, ω j ≤ ω b)
    (by
      obtain ⟨j, hj, hmin⟩ := W.exists_min_image ω hW
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, hmin⟩⟩))
  exact hmem.2 a haW

theorem correctorChoice_lt_of_exists (ω : Fin T → ℝ) (t : Fin T) (I : Finset (Fin T))
    (hne : I.Nonempty) (hex : ∃ a ∈ I, ω a < (t.val : ℝ)) :
    ω (correctorChoice ω t I hne) < (t.val : ℝ) := by
  classical
  unfold correctorChoice
  dsimp only
  let W := I.filter fun i ↦ ω i < (t.val : ℝ)
  obtain ⟨a, ha, hlt⟩ := hex
  have hW : W.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, hlt⟩⟩
  simp only [W, hW, ↓reduceDIte]
  have hmem := Finset.mem_filter.mp (Finset.min'_mem
    (W.filter fun j ↦ ∀ b ∈ W, ω j ≤ ω b)
    (by
      obtain ⟨j, hj, hmin⟩ := W.exists_min_image ω hW
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, hmin⟩⟩))
  exact (Finset.mem_filter.mp hmem.1).2

theorem correctorChoice_le_of_min (ω : Fin T → ℝ) (t : Fin T) (I : Finset (Fin T))
    (hne : I.Nonempty) {j : Fin T} (hj : j ∈ I) (hlt : ω j < (t.val : ℝ))
    (hmin : ∀ a ∈ I, ω a < (t.val : ℝ) → ω j ≤ ω a) :
    correctorChoice ω t I hne ≤ j := by
  classical
  unfold correctorChoice
  dsimp only
  let W := I.filter fun i ↦ ω i < (t.val : ℝ)
  have hjW : j ∈ W := Finset.mem_filter.mpr ⟨hj, hlt⟩
  have hW : W.Nonempty := ⟨j, hjW⟩
  simp only [W, hW, ↓reduceDIte]
  exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨hjW, fun a ha ↦
    hmin a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2⟩)

theorem correctorChoice_eq_blindOracle_of_not_exists (ω : Fin T → ℝ) (t : Fin T)
    (I : Finset (Fin T)) (hne : I.Nonempty) (hno : ¬∃ a ∈ I, ω a < (t.val : ℝ)) :
    correctorChoice ω t I hne = blindOracleChoice ω I hne := by
  classical
  unfold correctorChoice
  dsimp only
  let W := I.filter fun i ↦ ω i < (t.val : ℝ)
  have hW : ¬W.Nonempty := by
    rintro ⟨a, ha⟩
    exact hno ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
  simp only [W, hW, ↓reduceDIte]

/-! ### `ν`-sorted rank choice for the `RandomAlg` coupling -/

/-- Strict total-order key sorting `Fin T` by `(nextReq σ i, i.val)`. -/
@[expose] def rankKey (σ : Fin T → α) (i : Fin T) : ℕ :=
  nextReq σ i * T + i.val

theorem rankKey_injective (σ : Fin T → α) : Function.Injective (rankKey σ) := by
  intro i j heq
  unfold rankKey at heq
  have hi := i.isLt
  have hj := j.isLt
  have hmod : i.val = j.val := by
    have h1 := congrArg (· % T) heq
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h1
    exact h1
  exact Fin.ext hmod

theorem nextReq_le_of_rankKey_le (σ : Fin T → α) {i j : Fin T}
    (hle : rankKey σ i ≤ rankKey σ j) : nextReq σ i ≤ nextReq σ j := by
  unfold rankKey at hle
  have hi := i.isLt
  have hj := j.isLt
  by_contra hgt
  push Not at hgt
  have h1 : (nextReq σ j + 1) * T ≤ nextReq σ i * T := Nat.mul_le_mul_right T hgt
  have h2 : nextReq σ j * T + T ≤ nextReq σ i * T := by linarith
  omega

/-- Pick the `q`-th element of a size-`k` cached index set `I` sorted by `rankKey σ`. -/
noncomputable def rankChoice (σ : Fin T → α) (I : Finset (Fin T)) (hcard : I.card = k)
    (q : Fin k) : Fin T := by
  classical
  let S := I.image (rankKey σ)
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injective _ (rankKey_injective σ), hcard]
  let e := S.orderEmbOfFin hScard
  have hmem : e q ∈ I.image (rankKey σ) := Finset.orderEmbOfFin_mem S hScard q
  exact Classical.choose (Finset.mem_image.mp hmem)

theorem rankChoice_mem (σ : Fin T → α) (I : Finset (Fin T)) (hcard : I.card = k) (q : Fin k) :
    rankChoice σ I hcard q ∈ I := by
  classical
  unfold rankChoice
  exact (Classical.choose_spec (Finset.mem_image.mp (Finset.orderEmbOfFin_mem _ _ q))).1

theorem rankKey_rankChoice (σ : Fin T → α) (I : Finset (Fin T)) (hcard : I.card = k) (q : Fin k) :
    rankKey σ (rankChoice σ I hcard q) =
      (I.image (rankKey σ)).orderEmbOfFin
        (by rw [Finset.card_image_of_injective _ (rankKey_injective σ), hcard]) q := by
  classical
  unfold rankChoice
  exact (Classical.choose_spec (Finset.mem_image.mp (Finset.orderEmbOfFin_mem _ _ q))).2

theorem rankChoice_injective (σ : Fin T → α) (I : Finset (Fin T)) (hcard : I.card = k) :
    Function.Injective (rankChoice σ I hcard) := by
  intro q₁ q₂ heq
  have h1 := congrArg (rankKey σ) heq
  rw [rankKey_rankChoice, rankKey_rankChoice] at h1
  exact (Finset.orderEmbOfFin _ _).injective h1

theorem rankChoice_surjOn (σ : Fin T → α) (I : Finset (Fin T)) (hcard : I.card = k) :
    ∀ j ∈ I, ∃ q : Fin k, rankChoice σ I hcard q = j := by
  classical
  intro j hj
  let S := I.image (rankKey σ)
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injective _ (rankKey_injective σ), hcard]
  have hmem : rankKey σ j ∈ S := Finset.mem_image.mpr ⟨j, hj, rfl⟩
  have hrange : Set.range (S.orderEmbOfFin hScard) = (S : Set ℕ) :=
    Finset.range_orderEmbOfFin S hScard
  have hmem' : rankKey σ j ∈ Set.range (S.orderEmbOfFin hScard) := hrange.symm ▸ hmem
  obtain ⟨q, hq⟩ := hmem'
  refine ⟨q, rankKey_injective σ ?_⟩
  rw [rankKey_rankChoice, hq]

/-- Summing any function over `q : Fin k` via `rankChoice σ I hcard` equals summing over `I`. -/
theorem sum_rankChoice (σ : Fin T → α) (I : Finset (Fin T)) (hcard : I.card = k) (f : Fin T → ℝ) :
    ∑ q : Fin k, f (rankChoice σ I hcard q) = ∑ j ∈ I, f j := by
  refine Finset.sum_nbij (rankChoice σ I hcard)
    (fun q _ ↦ rankChoice_mem σ I hcard q)
    (fun q₁ _ q₂ _ h ↦ rankChoice_injective σ I hcard h)
    (fun j hj ↦ ?_)
    (fun _ _ ↦ rfl)
  obtain ⟨q, rfl⟩ := rankChoice_surjOn σ I hcard j hj
  exact ⟨q, Finset.mem_univ _, rfl⟩

/-- Monotonicity of `nextReq` under `rankChoice`. -/
theorem nextReq_rankChoice_le {σ : Fin T → α} {I : Finset (Fin T)} (hcard : I.card = k)
    {q₁ q₂ : Fin k} (hle : q₁ ≤ q₂) :
    nextReq σ (rankChoice σ I hcard q₁) ≤ nextReq σ (rankChoice σ I hcard q₂) := by
  refine nextReq_le_of_rankKey_le σ ?_
  rw [rankKey_rankChoice, rankKey_rankChoice]
  exact (Finset.orderEmbOfFin _ _).monotone hle

/-- **Rank–length inequality (`main.tex:852–854`)**:
If at step `t` a trace `tr` evicts `j = rankChoice σ (tr.idxSet t.castSucc) hcard q` and
`nextReq σ j < T`, then `q.val + 1 ≤ nextReq σ j - t.val`. -/
theorem rankChoice_le_nextReq_sub {σ : Fin T → α} {tr : CacheTrace k σ} {t j : Fin T}
    (hev : tr.evicted t = some j) (hcard : (tr.idxSet t.castSucc).card = k) {q : Fin k}
    (hj_eq : j = rankChoice σ (tr.idxSet t.castSucc) hcard q) (hν_lt : nextReq σ j < T) :
    q.val + 1 ≤ nextReq σ j - t.val := by
  classical
  let Qle : Finset (Fin k) := Finset.univ.filter fun r : Fin k ↦ r.val ≤ q.val
  let A : Finset (Fin T) := Qle.image (rankChoice σ (tr.idxSet t.castSucc) hcard)
  have hQle_card : Qle.card = q.val + 1 := by
    have himg : Qle.image Fin.val = Finset.range (q.val + 1) := by
      ext v
      simp only [Qle, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      constructor
      · rintro ⟨r, hr, rfl⟩; omega
      · intro hv
        exact ⟨⟨v, by omega⟩, Nat.le_of_lt_succ hv, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
  have hA_card : A.card = q.val + 1 := by
    rw [Finset.card_image_of_injective _ (rankChoice_injective σ _ hcard), hQle_card]
  have hA_le : ∀ x ∈ A, x ∈ tr.idxSet t.castSucc ∧ nextReq σ x ≤ nextReq σ j := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    have hr_le : r ≤ q := Fin.le_iff_val_le_val.mpr (Finset.mem_filter.mp hr).2
    exact ⟨rankChoice_mem σ _ hcard r, hj_eq ▸ nextReq_rankChoice_le hcard hr_le⟩
  have hmiss : tr.isMiss t := (tr.evicted_eq_some_spec hev).1
  have hinj : Set.InjOn (nextReq σ) (A : Set (Fin T)) := fun x hx y hy heq ↦
    nextReq_injOn_lt σ (lt_of_le_of_lt (hA_le x hx).2 hν_lt)
      (lt_of_le_of_lt (hA_le y hy).2 hν_lt) heq
  have hsub : A.image (nextReq σ) ⊆ Finset.Ioc t.val (nextReq σ j) := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hx_mem, hx_le⟩ := hA_le x hx
    have hge : t.val ≤ nextReq σ x := tr.le_nextReq_of_mem_idxSet t.castSucc hx_mem
    have hne : nextReq σ x ≠ t.val := by
      intro heq
      have hlt_x : nextReq σ x < T := lt_of_le_of_lt hx_le hν_lt
      have hσx : σ ⟨nextReq σ x, hlt_x⟩ = σ x := sigma_nextReq hlt_x
      have hfin : (⟨nextReq σ x, hlt_x⟩ : Fin T) = t := Fin.ext heq
      rw [hfin] at hσx
      exact (tr.isMiss_iff t).mp hmiss x hx_mem hσx.symm
    exact Finset.mem_Ioc.mpr ⟨by omega, hx_le⟩
  calc q.val + 1 = A.card := hA_card.symm
    _ = (A.image (nextReq σ)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Ioc t.val (nextReq σ j)).card := Finset.card_le_card hsub
    _ = nextReq σ j - t.val := Nat.card_Ioc _ _

end Choices

/-! ### Online expected cost of `AlternatingOracle` (Algorithm 1) -/

section OnlineExpectation

variable {α : Type*} [DecidableEq α] {k T : ℕ}

/-- Inserting a step after erasing a cached element preserves cache capacity `≤ k`. -/
theorem card_insert_erase_le {T k : ℕ} {I : Finset (Fin T)} (hcard : I.card ≤ k)
    {t j : Fin T} (hj : j ∈ I) : (insert t (I.erase j)).card ≤ k := by
  have h1 := Finset.card_insert_le t (I.erase j)
  have h2 := Finset.card_erase_add_one hj
  omega

/-- Recursive online weighted expectation of `AlternatingOracle` from step `m` with `rem` remaining
steps (`m + rem = T`). Setting `(wCold, wBO, wRA, wCorr) = (1, 1, 1, 1)` yields the exact expected
miss count `E[OBJ_B]`; setting `(0, 0, 1, 0)` yields the expected number of `RandomAlg` evictions
`E[#RA]`. This definition is strictly online: it never inspects future requests or `nextReq`. -/
@[expose] noncomputable def alternatingOracleWeightExpFrom (hk : 0 < k) (σ : Fin T → α)
    (ω : Fin T → ℝ) (wCold wBO wRA wCorr : ℝ) :
    (rem m : ℕ) → m + rem = T →
    (idxSet : Finset (Fin T)) → idxSet.card ≤ k →
    (lastMode : α → Option EvictMode) → ℝ → ℝ
  | 0, _, _, _, _, _, acc => acc
  | rem + 1, m, hrem, idxSet, hcard, lastMode, acc => by
    classical
    let t : Fin T := ⟨m, by omega⟩
    exact if hhit : ∃ j ∈ idxSet, σ j = σ t then
      let j := Classical.choose hhit
      alternatingOracleWeightExpFrom hk σ ω wCold wBO wRA wCorr rem (m + 1) (by omega)
        (insert t (idxSet.erase j)) (card_insert_erase_le hcard (Classical.choose_spec hhit).1)
        lastMode acc
    else if hlt : idxSet.card < k then
      alternatingOracleWeightExpFrom hk σ ω wCold wBO wRA wCorr rem (m + 1) (by omega)
        (insert t idxSet) (by have := Finset.card_insert_le t idxSet; omega) lastMode (acc + wCold)
    else
      have hne : idxSet.Nonempty := Finset.card_pos.mp (by omega)
      match EvictMode.ofLast (lastMode (σ t)) with
      | .blindOracle =>
        let j := blindOracleChoice ω idxSet hne
        alternatingOracleWeightExpFrom hk σ ω wCold wBO wRA wCorr rem (m + 1) (by omega)
          (insert t (idxSet.erase j))
          (card_insert_erase_le hcard (blindOracleChoice_mem ω idxSet hne))
          (Function.update lastMode (σ j) (some .blindOracle)) (acc + wBO)
      | .corrector =>
        let j := correctorChoice ω t idxSet hne
        alternatingOracleWeightExpFrom hk σ ω wCold wBO wRA wCorr rem (m + 1) (by omega)
          (insert t (idxSet.erase j))
          (card_insert_erase_le hcard (correctorChoice_mem ω t idxSet hne))
          (Function.update lastMode (σ j) (some .corrector)) (acc + wCorr)
      | .randomAlg =>
        (1 / (idxSet.card : ℝ)) *
          ∑ j ∈ idxSet.attach,
            alternatingOracleWeightExpFrom hk σ ω wCold wBO wRA wCorr rem (m + 1) (by omega)
              (insert t (idxSet.erase j.1)) (card_insert_erase_le hcard j.2)
              (Function.update lastMode (σ j.1) (some .randomAlg)) (acc + wRA)

/-- **Exact online expected miss count `E[OBJ_B]` of `AlternatingOracle` (Algorithm 1)** on
request sequence `σ : Fin T → α` and predictions `ω : Fin T → ℝ`. -/
@[expose] noncomputable def alternatingOracleExpectedCost (hk : 0 < k) (σ : Fin T → α)
    (ω : Fin T → ℝ) : ℝ :=
  alternatingOracleWeightExpFrom hk σ ω 1 1 1 1 T 0 (Nat.zero_add T) ∅ (Nat.zero_le k)
    (fun _ ↦ none) 0

/-- Expected number of `RandomAlg` evictions `E[#RA]` performed by `AlternatingOracle`. -/
@[expose] noncomputable def alternatingOracleExpectedRA (hk : 0 < k) (σ : Fin T → α)
    (ω : Fin T → ℝ) : ℝ :=
  alternatingOracleWeightExpFrom hk σ ω 0 0 1 0 T 0 (Nat.zero_add T) ∅ (Nat.zero_le k)
    (fun _ ↦ none) 0

theorem alternatingOracleWeightExpFrom_zero (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ)
    (wCold wBO wRA wCorr : ℝ) (m : ℕ) (hrem : m + 0 = T) (idxSet : Finset (Fin T))
    (hcard : idxSet.card ≤ k) (lastMode : α → Option EvictMode) (acc : ℝ) :
    alternatingOracleWeightExpFrom hk σ ω wCold wBO wRA wCorr 0 m hrem idxSet hcard lastMode acc =
      acc := rfl

theorem alternatingOracleWeightExpFrom_succ (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ)
    (wCold wBO wRA wCorr : ℝ) (rem m : ℕ) (hrem : m + (rem + 1) = T)
    (idxSet : Finset (Fin T)) (hcard : idxSet.card ≤ k) (lastMode : α → Option EvictMode)
    (acc : ℝ) :
    alternatingOracleWeightExpFrom hk σ ω wCold wBO wRA wCorr (rem + 1) m hrem idxSet hcard
        lastMode acc =
      by
        classical
        let t : Fin T := ⟨m, by omega⟩
        exact if hhit : ∃ j ∈ idxSet, σ j = σ t then
          let j := Classical.choose hhit
          alternatingOracleWeightExpFrom hk σ ω wCold wBO wRA wCorr rem (m + 1) (by omega)
            (insert t (idxSet.erase j)) (card_insert_erase_le hcard (Classical.choose_spec hhit).1)
            lastMode acc
        else if hlt : idxSet.card < k then
          alternatingOracleWeightExpFrom hk σ ω wCold wBO wRA wCorr rem (m + 1) (by omega)
            (insert t idxSet) (by have := Finset.card_insert_le t idxSet; omega) lastMode
            (acc + wCold)
        else
          have hne : idxSet.Nonempty := Finset.card_pos.mp (by omega)
          match EvictMode.ofLast (lastMode (σ t)) with
          | .blindOracle =>
            let j := blindOracleChoice ω idxSet hne
            alternatingOracleWeightExpFrom hk σ ω wCold wBO wRA wCorr rem (m + 1) (by omega)
              (insert t (idxSet.erase j))
              (card_insert_erase_le hcard (blindOracleChoice_mem ω idxSet hne))
              (Function.update lastMode (σ j) (some .blindOracle)) (acc + wBO)
          | .corrector =>
            let j := correctorChoice ω t idxSet hne
            alternatingOracleWeightExpFrom hk σ ω wCold wBO wRA wCorr rem (m + 1) (by omega)
              (insert t (idxSet.erase j))
              (card_insert_erase_le hcard (correctorChoice_mem ω t idxSet hne))
              (Function.update lastMode (σ j) (some .corrector)) (acc + wCorr)
          | .randomAlg =>
            (1 / (idxSet.card : ℝ)) *
              ∑ j ∈ idxSet.attach,
                alternatingOracleWeightExpFrom hk σ ω wCold wBO wRA wCorr rem (m + 1) (by omega)
                  (insert t (idxSet.erase j.1)) (card_insert_erase_le hcard j.2)
                  (Function.update lastMode (σ j.1) (some .randomAlg)) (acc + wRA) := rfl

theorem alternatingOracleExpectedRA_eq_weightExp (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ) :
    alternatingOracleExpectedRA hk σ ω =
      alternatingOracleWeightExpFrom hk σ ω 0 0 1 0 T 0 (Nat.zero_add T) ∅ (Nat.zero_le k)
        (fun _ ↦ none) 0 := rfl

end OnlineExpectation

/-! ### Coupled miss-indexed `ν`-sorted rank-tape execution -/

section TapeExecution

variable {α : Type*} [DecidableEq α] {k T : ℕ}

/-- Internal state of the miss-indexed `ν`-sorted rank-tape execution of `AlternatingOracle` at
time `m : Fin (T + 1)`. -/
private structure AltTapeState (k : ℕ) (σ : Fin T → α) (m : Fin (T + 1)) where
  idxSet : Finset (Fin T)
  card_le : idxSet.card ≤ k
  lt_m : ∀ i ∈ idxSet, i.val < m.val
  inj : Set.InjOn σ (idxSet : Set (Fin T))
  lastMode : α → Option EvictMode
  misses : ℕ
  misses_le : misses ≤ m.val

private def altTapeInit (k : ℕ) (σ : Fin T → α) : AltTapeState k σ 0 where
  idxSet := ∅
  card_le := Nat.zero_le k
  lt_m _ h := absurd h (Finset.notMem_empty _)
  inj _ h := absurd h (Finset.notMem_empty _)
  lastMode _ := none
  misses := 0
  misses_le := le_rfl

/-- One step of the miss-indexed rank-tape execution, returning the updated state together with
`(evicted_idx, evict_mode)`. -/
private noncomputable def altTapeStepAux (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ)
    (q : Fin T → Fin k) (t : Fin T) (st : AltTapeState k σ t.castSucc) :
    AltTapeState k σ t.succ × Option (Fin T × EvictMode) := by
  classical
  exact if hhit : ∃ j ∈ st.idxSet, σ j = σ t then
    let j := Classical.choose hhit
    have hj_spec := Classical.choose_spec hhit
    have hj_mem : j ∈ st.idxSet := hj_spec.1
    have hσj : σ j = σ t := hj_spec.2
    let I' := insert t (st.idxSet.erase j)
    have hcard' : I'.card ≤ k := by
      dsimp only [I']
      have h1 := Finset.card_insert_le t (st.idxSet.erase j)
      have h2 := Finset.card_erase_add_one hj_mem
      have h3 := st.card_le; omega
    have hlt' : ∀ i ∈ I', i.val < t.succ.val := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · simp
      · exact lt_trans (st.lt_m i (Finset.mem_of_mem_erase hi')) (by simp)
    have hinj' : Set.InjOn σ (I' : Set (Fin T)) := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
      · rfl
      · have hne_j := Finset.ne_of_mem_erase hy'
        have hy_m := Finset.mem_of_mem_erase hy'
        exact absurd (st.inj hy_m hj_mem (hxy.symm.trans hσj.symm)) hne_j
      · have hne_j := Finset.ne_of_mem_erase hx'
        have hx_m := Finset.mem_of_mem_erase hx'
        exact absurd (st.inj hx_m hj_mem (hxy.trans hσj.symm)) hne_j
      · exact st.inj (Finset.mem_of_mem_erase hx') (Finset.mem_of_mem_erase hy') hxy
    (⟨I', hcard', hlt', hinj', st.lastMode, st.misses, by
        have hml := st.misses_le; rw [Fin.val_castSucc] at hml
        rw [Fin.val_succ]; omega⟩,
      none)
  else if hlt : st.idxSet.card < k then
    let I' := insert t st.idxSet
    have hcard' : I'.card ≤ k := by
      dsimp only [I']
      have h1 := Finset.card_insert_le t st.idxSet; omega
    have hlt' : ∀ i ∈ I', i.val < t.succ.val := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · simp
      · exact lt_trans (st.lt_m i hi') (by simp)
    have hinj' : Set.InjOn σ (I' : Set (Fin T)) := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
      · rfl
      · exact absurd ⟨y, hy', hxy.symm⟩ hhit
      · exact absurd ⟨x, hx', hxy⟩ hhit
      · exact st.inj hx' hy' hxy
    (⟨I', hcard', hlt', hinj', st.lastMode, st.misses + 1, by
        have hml := st.misses_le; rw [Fin.val_castSucc] at hml
        rw [Fin.val_succ]; omega⟩,
      none)
  else
    have hfull : st.idxSet.card = k := le_antisymm st.card_le (Nat.le_of_not_lt hlt)
    have hne : st.idxSet.Nonempty := Finset.card_pos.mp (by omega)
    let mode := EvictMode.ofLast (st.lastMode (σ t))
    let j : Fin T := match mode with
      | .blindOracle => blindOracleChoice ω st.idxSet hne
      | .corrector => correctorChoice ω t st.idxSet hne
      | .randomAlg =>
        have hmlt : st.misses < T := by
          have hml := st.misses_le; rw [Fin.val_castSucc] at hml
          have ht := t.isLt; omega
        rankChoice σ st.idxSet hfull (q ⟨st.misses, hmlt⟩)
    have hj_mem : j ∈ st.idxSet := by
      dsimp only [j]
      cases mode with
      | blindOracle => exact blindOracleChoice_mem ω st.idxSet hne
      | corrector => exact correctorChoice_mem ω t st.idxSet hne
      | randomAlg => exact rankChoice_mem σ st.idxSet hfull _
    let I' := insert t (st.idxSet.erase j)
    have hcard' : I'.card ≤ k := by
      dsimp only [I']
      have h1 := Finset.card_insert_le t (st.idxSet.erase j)
      have h2 := Finset.card_erase_add_one hj_mem; omega
    have hlt' : ∀ i ∈ I', i.val < t.succ.val := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · simp
      · exact lt_trans (st.lt_m i (Finset.mem_of_mem_erase hi')) (by simp)
    have hinj' : Set.InjOn σ (I' : Set (Fin T)) := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
      · rfl
      · exact absurd ⟨y, Finset.mem_of_mem_erase hy', hxy.symm⟩ hhit
      · exact absurd ⟨x, Finset.mem_of_mem_erase hx', hxy⟩ hhit
      · exact st.inj (Finset.mem_of_mem_erase hx') (Finset.mem_of_mem_erase hy') hxy
    (⟨I', hcard', hlt', hinj', Function.update st.lastMode (σ j) (some mode), st.misses + 1, by
        have hml := st.misses_le; rw [Fin.val_castSucc] at hml
        rw [Fin.val_succ]; omega⟩,
      some (j, mode))

private noncomputable def altTapeSeq (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ)
    (q : Fin T → Fin k) : (m : Fin (T + 1)) → AltTapeState k σ m :=
  Fin.induction (altTapeInit k σ) fun t st ↦ (altTapeStepAux hk σ ω q t st).1

private theorem altTapeSeq_succ (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ) (q : Fin T → Fin k)
    (t : Fin T) :
    altTapeSeq hk σ ω q t.succ =
      (altTapeStepAux hk σ ω q t (altTapeSeq hk σ ω q t.castSucc)).1 := by
  simp [altTapeSeq]

/-- Coupled rank-tape `CacheTrace` of `AlternatingOracle` for tape `q : Fin T → Fin k`. -/
noncomputable def alternatingOracleTrace (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ)
    (q : Fin T → Fin k) : CacheTrace k σ where
  idxSet m := (altTapeSeq hk σ ω q m).idxSet
  evicted t := ((altTapeStepAux hk σ ω q t (altTapeSeq hk σ ω q t.castSucc)).2).map Prod.fst
  idxSet_zero := rfl
  step_hit t j hj hσj := by
    classical
    have hhit : ∃ j' ∈ (altTapeSeq hk σ ω q t.castSucc).idxSet, σ j' = σ t := ⟨j, hj, hσj⟩
    have hj_eq : Classical.choose hhit = j :=
      (altTapeSeq hk σ ω q t.castSucc).inj (Classical.choose_spec hhit).1 hj
        ((Classical.choose_spec hhit).2.trans hσj.symm)
    rw [altTapeSeq_succ]
    unfold altTapeStepAux
    simp only [hhit, ↓reduceDIte, Option.map_none, hj_eq, and_self]
  step_insert t hhit hlt := by
    classical
    have hnhit : ¬ ∃ j ∈ (altTapeSeq hk σ ω q t.castSucc).idxSet, σ j = σ t := by
      rintro ⟨j, hj, hσj⟩; exact hhit j hj hσj
    rw [altTapeSeq_succ]
    unfold altTapeStepAux
    simp only [hnhit, ↓reduceDIte, hlt, Option.map_none, and_self]
  step_evict t hhit hge := by
    classical
    have hnhit : ¬ ∃ j ∈ (altTapeSeq hk σ ω q t.castSucc).idxSet, σ j = σ t := by
      rintro ⟨j, hj, hσj⟩; exact hhit j hj hσj
    have hnlt : ¬ (altTapeSeq hk σ ω q t.castSucc).idxSet.card < k := not_lt_of_ge hge
    have hfull : (altTapeSeq hk σ ω q t.castSucc).idxSet.card = k :=
      le_antisymm (altTapeSeq hk σ ω q t.castSucc).card_le hge
    have hne : (altTapeSeq hk σ ω q t.castSucc).idxSet.Nonempty := Finset.card_pos.mp (by omega)
    let st := altTapeSeq hk σ ω q t.castSucc
    let mode := EvictMode.ofLast (st.lastMode (σ t))
    let j : Fin T := match mode with
      | .blindOracle => blindOracleChoice ω st.idxSet hne
      | .corrector => correctorChoice ω t st.idxSet hne
      | .randomAlg =>
        rankChoice σ st.idxSet hfull (q ⟨st.misses, by
          have hml := st.misses_le; rw [Fin.val_castSucc] at hml
          have ht := t.isLt; omega⟩)
    have hj_mem : j ∈ st.idxSet := by
      dsimp only [j]
      cases mode with
      | blindOracle => exact blindOracleChoice_mem ω st.idxSet hne
      | corrector => exact correctorChoice_mem ω t st.idxSet hne
      | randomAlg => exact rankChoice_mem σ st.idxSet hfull _
    refine ⟨j, hj_mem, ?_, ?_⟩
    · unfold altTapeStepAux; simp [st, hnhit, hnlt, j, mode]
    · rw [altTapeSeq_succ]; unfold altTapeStepAux; simp [st, hnhit, hnlt, j, mode]

/-- Eviction mode used by `alternatingOracleTrace hk σ ω q` at step `t` (`none` if no eviction). -/
noncomputable def evictModeOf (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ) (q : Fin T → Fin k)
    (t : Fin T) : Option EvictMode :=
  ((altTapeStepAux hk σ ω q t (altTapeSeq hk σ ω q t.castSucc)).2).map Prod.snd

theorem evictModeOf_isSome_iff (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ) (q : Fin T → Fin k)
    (t : Fin T) :
    (evictModeOf hk σ ω q t).isSome ↔ ((alternatingOracleTrace hk σ ω q).evicted t).isSome := by
  unfold evictModeOf alternatingOracleTrace
  simp

private theorem altTapeSeq_misses_eq_objUpTo (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ)
    (q : Fin T → Fin k) (m : Fin (T + 1)) :
    (altTapeSeq hk σ ω q m).misses = (alternatingOracleTrace hk σ ω q).objUpTo m := by
  classical
  induction m using Fin.induction with
  | zero => simp [altTapeSeq, altTapeInit, CacheTrace.objUpTo_zero]
  | succ t ih =>
    rw [CacheTrace.objUpTo_succ, ← ih, altTapeSeq_succ]
    unfold altTapeStepAux
    dsimp only
    by_cases hhit : ∃ j ∈ (altTapeSeq hk σ ω q t.castSucc).idxSet, σ j = σ t
    · have hnot : ¬(alternatingOracleTrace hk σ ω q).isMiss t := by
        rw [CacheTrace.isMiss_iff]; push Not; exact hhit
      simp [hhit, hnot]
    · have hmiss : (alternatingOracleTrace hk σ ω q).isMiss t := by
        rw [CacheTrace.isMiss_iff]; intro j hj hσj; exact hhit ⟨j, hj, hσj⟩
      by_cases hlt : (altTapeSeq hk σ ω q t.castSucc).idxSet.card < k
      · simp [hhit, hlt, hmiss]
      · simp [hhit, hlt, hmiss]

/-- Choice optimality of `BlindOracle` steps in `alternatingOracleTrace`. -/
theorem blindOracle_evict_le (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ) (q : Fin T → Fin k)
    {t j : Fin T} (hev : (alternatingOracleTrace hk σ ω q).evicted t = some j)
    (hmode : evictModeOf hk σ ω q t = some .blindOracle)
    {a : Fin T} (ha : a ∈ (alternatingOracleTrace hk σ ω q).idxSet t.castSucc) :
    ω a ≤ ω j := by
  classical
  unfold alternatingOracleTrace at hev ha
  unfold evictModeOf at hmode
  dsimp only at hev ha hmode
  unfold altTapeStepAux at hev hmode
  dsimp only at hev hmode
  split_ifs at hev hmode with hhit hlt
  · simp at hmode
  · simp at hmode
  · simp only [Option.map_some, Option.some.injEq] at hev hmode
    rw [hmode] at hev
    rw [← hev]
    exact le_blindOracleChoice ω _ _ ha

/-- Choice property of `Corrector` steps in `alternatingOracleTrace`. -/
theorem corrector_evict_le_of_lt (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ) (q : Fin T → Fin k)
    {t j : Fin T} (hev : (alternatingOracleTrace hk σ ω q).evicted t = some j)
    (hmode : evictModeOf hk σ ω q t = some .corrector)
    {a : Fin T} (ha : a ∈ (alternatingOracleTrace hk σ ω q).idxSet t.castSucc)
    (hlt_a : ω a < (t.val : ℝ)) :
    ω j ≤ ω a := by
  classical
  unfold alternatingOracleTrace at hev ha
  unfold evictModeOf at hmode
  dsimp only at hev ha hmode
  unfold altTapeStepAux at hev hmode
  dsimp only at hev hmode
  split_ifs at hev hmode with hhit hlt
  · simp at hmode
  · simp at hmode
  · simp only [Option.map_some, Option.some.injEq] at hev hmode
    rw [hmode] at hev
    rw [← hev]
    exact correctorChoice_le_of_lt ω t _ _ ha hlt_a

/-- Rank-tape lower bound on `RandomAlg` eviction intervals: if step `t` evicts `j` using
`RandomAlg` and `nextReq σ j < T`, then letting `r := tr.objUpTo t.castSucc < tr.obj` (which is
`< T`), we have `(q ⟨r, _⟩).val + 1 ≤ nextReq σ j - t.val`. -/
theorem randomAlg_rank_le_len (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ) (q : Fin T → Fin k)
    {t j : Fin T} (hev : (alternatingOracleTrace hk σ ω q).evicted t = some j)
    (hmode : evictModeOf hk σ ω q t = some .randomAlg) (hν_lt : nextReq σ j < T) :
    ∃ hidx : (alternatingOracleTrace hk σ ω q).objUpTo t.castSucc < T,
      (alternatingOracleTrace hk σ ω q).objUpTo t.castSucc <
        (alternatingOracleTrace hk σ ω q).obj ∧
      (q ⟨(alternatingOracleTrace hk σ ω q).objUpTo t.castSucc, hidx⟩).val + 1 ≤
        nextReq σ j - t.val := by
  classical
  have hspec := (alternatingOracleTrace hk σ ω q).evicted_eq_some_spec hev
  have hmiss : (alternatingOracleTrace hk σ ω q).isMiss t := hspec.1
  have hcard : ((alternatingOracleTrace hk σ ω q).idxSet t.castSucc).card = k := hspec.2.2.1
  have hmisses_eq := altTapeSeq_misses_eq_objUpTo hk σ ω q t.castSucc
  have hmlt_T : (alternatingOracleTrace hk σ ω q).objUpTo t.castSucc < T := by
    rw [← hmisses_eq]
    have hml := (altTapeSeq hk σ ω q t.castSucc).misses_le
    rw [Fin.val_castSucc] at hml
    have ht := t.isLt; omega
  have hlt_obj : (alternatingOracleTrace hk σ ω q).objUpTo t.castSucc <
      (alternatingOracleTrace hk σ ω q).obj := by
    have hmono : ∀ (a b : Fin (T + 1)), a ≤ b →
        (alternatingOracleTrace hk σ ω q).objUpTo a ≤
          (alternatingOracleTrace hk σ ω q).objUpTo b := by
      intro a b hle
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hle)
      induction d generalizing b with
      | zero =>
        have : b = a := Fin.ext (by omega)
        rw [this]
      | succ d ih =>
        let s : Fin T := ⟨b.val - 1, by omega⟩
        have hb : b = s.succ := Fin.ext (by simp [s]; omega)
        have hle' : a ≤ s.castSucc := Fin.le_iff_val_le_val.mpr (by simp [s]; omega)
        rw [hb, CacheTrace.objUpTo_succ]
        exact (ih s.castSucc hle' (by simp [s]; omega)).trans (Nat.le_add_right _ _)
    have hle_last : (alternatingOracleTrace hk σ ω q).objUpTo t.succ ≤
        (alternatingOracleTrace hk σ ω q).obj := by
      rw [← (alternatingOracleTrace hk σ ω q).objUpTo_last]
      exact hmono t.succ (Fin.last T) (Fin.le_last t.succ)
    rw [(alternatingOracleTrace hk σ ω q).objUpTo_succ] at hle_last
    simp only [hmiss, ↓reduceIte] at hle_last
    omega
  refine ⟨hmlt_T, hlt_obj, ?_⟩
  have hj_eq : j = rankChoice σ ((alternatingOracleTrace hk σ ω q).idxSet t.castSucc) hcard
      (q ⟨(alternatingOracleTrace hk σ ω q).objUpTo t.castSucc, hmlt_T⟩) := by
    unfold alternatingOracleTrace at hev
    unfold evictModeOf at hmode
    dsimp only at hev hmode
    unfold altTapeStepAux at hev hmode
    dsimp only at hev hmode
    split_ifs at hev hmode with hhit hlt
    · simp at hmode
    · simp at hmode
    · simp only [Option.map_some, Option.some.injEq] at hev hmode
      rw [hmode] at hev
      dsimp only at hev
      rw [← hev]
      congr 2
      exact Fin.ext hmisses_eq
  exact rankChoice_le_nextReq_sub hev hcard hj_eq hν_lt

/-- Stepwise update formula for `(altTapeSeq m).lastMode`. -/
private theorem altTapeSeq_lastMode_succ (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ)
    (q : Fin T → Fin k) (t : Fin T) (p : α) :
    (altTapeSeq hk σ ω q t.succ).lastMode p =
      match (alternatingOracleTrace hk σ ω q).evicted t, evictModeOf hk σ ω q t with
      | some j, some m => if p = σ j then some m else (altTapeSeq hk σ ω q t.castSucc).lastMode p
      | _, _ => (altTapeSeq hk σ ω q t.castSucc).lastMode p := by
  classical
  rw [altTapeSeq_succ]
  unfold alternatingOracleTrace evictModeOf
  dsimp only
  unfold altTapeStepAux
  dsimp only
  split_ifs with hhit hlt
  · rfl
  · rfl
  · simp only [Option.map_some, Function.update_apply]

/-- Mode chosen at an eviction step `t` equals `EvictMode.ofLast (lastMode (σ t))`. -/
private theorem evictModeOf_eq_ofLast (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ)
    (q : Fin T → Fin k) {t j : Fin T}
    (hev : (alternatingOracleTrace hk σ ω q).evicted t = some j) :
    evictModeOf hk σ ω q t =
      some (EvictMode.ofLast ((altTapeSeq hk σ ω q t.castSucc).lastMode (σ t))) := by
  classical
  unfold alternatingOracleTrace at hev
  unfold evictModeOf
  dsimp only at hev ⊢
  unfold altTapeStepAux at hev ⊢
  dsimp only at hev ⊢
  split_ifs at hev ⊢ with hhit hlt
  · simp at hev
  · simp at hev
  · simp

/-- If page `p` is never evicted during `[m₁, m₂)`, then `lastMode p` does not change between
`m₁` and `m₂`. -/
private theorem altTapeSeq_lastMode_preserved (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ)
    (q : Fin T → Fin k) {m₁ m₂ : Fin (T + 1)} (hle : m₁ ≤ m₂) {p : α}
    (hno : ∀ s : Fin T, m₁.val ≤ s.val → s.val < m₂.val →
      ∀ j : Fin T, (alternatingOracleTrace hk σ ω q).evicted s = some j → σ j ≠ p) :
    (altTapeSeq hk σ ω q m₂).lastMode p = (altTapeSeq hk σ ω q m₁).lastMode p := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hle)
  induction d generalizing m₂ with
  | zero =>
    have heq : m₂ = m₁ := Fin.ext (by omega)
    rw [heq]
  | succ d ih =>
    let s : Fin T := ⟨m₂.val - 1, by omega⟩
    have hs_val : s.val = m₂.val - 1 := rfl
    have hm₂_eq : m₂ = s.succ := Fin.ext (by simp only [Fin.val_succ, hs_val]; omega)
    have hle' : m₁ ≤ s.castSucc :=
      Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_castSucc, hs_val]; omega)
    rw [hm₂_eq, altTapeSeq_lastMode_succ]
    have hstep : (match (alternatingOracleTrace hk σ ω q).evicted s, evictModeOf hk σ ω q s with
        | some j, some m =>
            if p = σ j then some m else (altTapeSeq hk σ ω q s.castSucc).lastMode p
        | _, _ => (altTapeSeq hk σ ω q s.castSucc).lastMode p) =
        (altTapeSeq hk σ ω q s.castSucc).lastMode p := by
      cases hevs : (alternatingOracleTrace hk σ ω q).evicted s with
      | none => rfl
      | some j =>
        have hne : p ≠ σ j := (hno s (by omega) (by omega) j hevs).symm
        cases evictModeOf hk σ ω q s with
        | none => rfl
        | some m => simp [hne]
    rw [hstep]
    exact ih hle' (fun u h1 h2 ↦ hno u h1 (by simp only [Fin.val_castSucc, hs_val] at h2; omega))
      (by simp only [Fin.val_castSucc, hs_val]; omega)

/-- **Chain alternation property (`main.tex:694–696`)**:
If `j₁` (evicted at `t₁` with mode `m₁`) triggers `j₂` (evicted at `t₂ = ν(j₁)`), then `j₂` is
evicted with mode `m₁.next`. -/
theorem triggers_evictMode_next (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ) (q : Fin T → Fin k)
    {t₁ t₂ j₁ j₂ : Fin T} {m₁ : EvictMode}
    (hev₁ : (alternatingOracleTrace hk σ ω q).evicted t₁ = some j₁)
    (hev₂ : (alternatingOracleTrace hk σ ω q).evicted t₂ = some j₂)
    (hν : nextReq σ j₁ = t₂.val) (hm₁ : evictModeOf hk σ ω q t₁ = some m₁) :
    evictModeOf hk σ ω q t₂ = some m₁.next := by
  let tr := alternatingOracleTrace hk σ ω q
  have ht₁_lt_t₂ : t₁.val < t₂.val := hν ▸ tr.lt_nextReq_of_evicted hev₁
  have hle : t₁.succ ≤ t₂.castSucc :=
    Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
  have hσ_eq : σ t₂ = σ j₁ := by
    have h := sigma_nextReq (σ := σ) (t := j₁) (hν.symm ▸ t₂.isLt)
    have hfin : (⟨nextReq σ j₁, hν.symm ▸ t₂.isLt⟩ : Fin T) = t₂ := Fin.ext hν
    exact hfin ▸ h
  have hno_ev : ∀ s : Fin T, t₁.succ.val ≤ s.val → s.val < t₂.castSucc.val →
      ∀ x : Fin T, tr.evicted s = some x → σ x ≠ σ j₁ := by
    intro s h1 h2 x hevx hσx
    have hx_mem : x ∈ tr.idxSet s.castSucc := (tr.evicted_eq_some_spec hevx).2.1
    have hx_lt_s : x.val < s.val := tr.lt_of_mem_idxSet s.castSucc hx_mem
    have hj₁_lt_t₁ : j₁.val < t₁.val :=
      tr.lt_of_mem_idxSet t₁.castSucc (tr.evicted_eq_some_spec hev₁).2.1
    simp only [Fin.val_succ, Fin.val_castSucc] at h1 h2
    rcases lt_trichotomy x.val j₁.val with hlt | heq | hgt
    · have hle_x : nextReq σ x ≤ j₁.val := nextReq_le_of_eq (Fin.lt_def.mpr hlt) hσx.symm
      have hge_x : s.val ≤ nextReq σ x := tr.le_nextReq_of_mem_idxSet s.castSucc hx_mem
      omega
    · have hxj : x = j₁ := Fin.ext heq
      subst hxj
      have hspec₁ := tr.evicted_eq_some_spec hev₁
      have hnot_t₁ : x ∉ tr.idxSet t₁.succ := by
        rw [hspec₁.2.2.2]
        simp [Finset.mem_insert, Finset.mem_erase, ne_of_lt (Fin.lt_def.mpr hj₁_lt_t₁)]
      exact hnot_t₁ (tr.mem_idxSet_of_le_of_mem (by simp; omega)
        (Fin.le_iff_val_le_val.mpr (by simp; omega)) hx_mem)
    · exact sigma_ne_of_lt_of_lt_nextReq (Fin.lt_def.mpr hgt) (by omega) hσx
  have hlm_t₁ : (altTapeSeq hk σ ω q t₁.succ).lastMode (σ j₁) = some m₁ := by
    rw [altTapeSeq_lastMode_succ, hev₁, hm₁]; simp
  have hlm_t₂ : (altTapeSeq hk σ ω q t₂.castSucc).lastMode (σ t₂) = some m₁ := by
    rw [hσ_eq, altTapeSeq_lastMode_preserved hk σ ω q hle hno_ev, hlm_t₁]
  rw [evictModeOf_eq_ofLast hk σ ω q hev₂, hlm_t₂]
  rfl

/-- If `lastMode p = some m`, then page `p` was previously requested before time `m_time`. -/
private theorem exists_lt_of_lastMode_isSome (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ)
    (q : Fin T → Fin k) (m : Fin (T + 1)) {p : α}
    (hsome : ((altTapeSeq hk σ ω q m).lastMode p).isSome) :
    ∃ j : Fin T, j.val < m.val ∧ σ j = p := by
  induction m using Fin.induction with
  | zero => simp [altTapeSeq, altTapeInit] at hsome
  | succ t ih =>
    rw [altTapeSeq_lastMode_succ] at hsome
    cases hev : (alternatingOracleTrace hk σ ω q).evicted t with
    | none =>
      rw [hev] at hsome
      obtain ⟨j, hj, hσj⟩ := ih hsome
      exact ⟨j, lt_trans hj (by simp), hσj⟩
    | some j =>
      cases hm : evictModeOf hk σ ω q t with
      | none =>
        rw [hev, hm] at hsome
        obtain ⟨j', hj', hσj'⟩ := ih hsome
        exact ⟨j', lt_trans hj' (by simp), hσj'⟩
      | some mode =>
        rw [hev, hm] at hsome
        dsimp only at hsome
        by_cases hp : p = σ j
        · have hj_lt : j.val < t.val :=
            (alternatingOracleTrace hk σ ω q).lt_of_mem_idxSet t.castSucc
              ((alternatingOracleTrace hk σ ω q).evicted_eq_some_spec hev).2.1
          exact ⟨j, by simp; omega, hp.symm⟩
        · simp only [hp, ↓reduceIte] at hsome
          obtain ⟨j', hj', hσj'⟩ := ih hsome
          exact ⟨j', lt_trans hj' (by simp), hσj'⟩

/-- Every eviction step `t` with mode `m` is either a `BlindOracle` eviction on a first-ever
request, or triggered by a unique earlier eviction `t' < t` whose mode `m'` satisfies
`m'.next = m`. -/
theorem prev_evictMode_of_evictMode (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ)
    (q : Fin T → Fin k) {t j : Fin T} {m : EvictMode}
    (hev : (alternatingOracleTrace hk σ ω q).evicted t = some j)
    (hmode : evictModeOf hk σ ω q t = some m) :
    (m = .blindOracle ∧ ∀ i : Fin T, i.val < t.val → σ i ≠ σ t) ∨
    ∃ (b' t' : Fin T) (m' : EvictMode), t'.val < t.val ∧
      (alternatingOracleTrace hk σ ω q).evicted t' = some b' ∧
      nextReq σ b' = t.val ∧ evictModeOf hk σ ω q t' = some m' ∧ m'.next = m := by
  let tr := alternatingOracleTrace hk σ ω q
  have hmiss : tr.isMiss t := (tr.evicted_eq_some_spec hev).1
  rcases prev_evicted_or_first_req tr hmiss with hfirst | ⟨b', t', _, ht'_lt, hev', hν'⟩
  · left
    have hnone : (altTapeSeq hk σ ω q t.castSucc).lastMode (σ t) = none := by
      by_contra hne
      obtain ⟨i, hi, hσi⟩ := exists_lt_of_lastMode_isSome hk σ ω q t.castSucc
        (Option.isSome_iff_ne_none.mpr hne)
      exact hfirst i hi hσi
    have hm_eq := evictModeOf_eq_ofLast hk σ ω q hev
    rw [hnone] at hm_eq
    exact ⟨Option.some.inj (hmode.symm.trans hm_eq), hfirst⟩
  · right
    have hev'_some : ((alternatingOracleTrace hk σ ω q).evicted t').isSome := by
      change (tr.evicted t').isSome; simp [hev']
    have hm'_some : (evictModeOf hk σ ω q t').isSome :=
      (evictModeOf_isSome_iff hk σ ω q t').mpr hev'_some
    obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.mp hm'_some
    have hnext := triggers_evictMode_next hk σ ω q hev' hev hν' hm'
    exact ⟨b', t', m', ht'_lt, hev', hν', hm', Option.some.inj (hnext.symm.trans hmode)⟩

/-! ### Exact coupling between online `alternatingOracleWeightExpFrom` and rank-tape expectation -/

/-- Recursive tape-driven weighted sum over a remaining rank tape `q_rem : Fin n → Fin k` (where
`rem ≤ n`). -/
private noncomputable def altTapeWeightFrom (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ)
    (wCold wBO wRA wCorr : ℝ) :
    (rem m n : ℕ) → m + rem = T → rem ≤ n →
    (idxSet : Finset (Fin T)) → idxSet.card ≤ k →
    (lastMode : α → Option EvictMode) → ℝ → (Fin n → Fin k) → ℝ
  | 0, _, _, _, _, _, _, _, acc, _ => acc
  | rem + 1, m, n, hrem, hle, idxSet, hcard, lastMode, acc, q_rem => by
    classical
    let t : Fin T := ⟨m, by omega⟩
    exact if hhit : ∃ j ∈ idxSet, σ j = σ t then
      let j := Classical.choose hhit
      have hj : j ∈ idxSet := (Classical.choose_spec hhit).1
      have hcard' : (insert t (idxSet.erase j)).card ≤ k := by
        have h1 := Finset.card_insert_le t (idxSet.erase j)
        have h2 := Finset.card_erase_add_one hj; omega
      altTapeWeightFrom hk σ ω wCold wBO wRA wCorr rem (m + 1) n (by omega) (by omega)
        (insert t (idxSet.erase j)) hcard' lastMode acc q_rem
    else
      have hn_pos : 0 < n := by omega
      let q_tail : Fin (n - 1) → Fin k := fun i ↦ q_rem ⟨i.val + 1, by omega⟩
      if hlt : idxSet.card < k then
        have hcard' : (insert t idxSet).card ≤ k := by
          have h1 := Finset.card_insert_le t idxSet; omega
        altTapeWeightFrom hk σ ω wCold wBO wRA wCorr rem (m + 1) (n - 1) (by omega) (by omega)
          (insert t idxSet) hcard' lastMode (acc + wCold) q_tail
      else
        have hfull : idxSet.card = k := le_antisymm hcard (Nat.le_of_not_lt hlt)
        have hne : idxSet.Nonempty := Finset.card_pos.mp (by omega)
        match EvictMode.ofLast (lastMode (σ t)) with
        | .blindOracle =>
          let j := blindOracleChoice ω idxSet hne
          have hj : j ∈ idxSet := blindOracleChoice_mem ω idxSet hne
          have hcard' : (insert t (idxSet.erase j)).card ≤ k := by
            have h1 := Finset.card_insert_le t (idxSet.erase j)
            have h2 := Finset.card_erase_add_one hj; omega
          altTapeWeightFrom hk σ ω wCold wBO wRA wCorr rem (m + 1) (n - 1) (by omega) (by omega)
            (insert t (idxSet.erase j)) hcard'
            (Function.update lastMode (σ j) (some .blindOracle)) (acc + wBO) q_tail
        | .corrector =>
          let j := correctorChoice ω t idxSet hne
          have hj : j ∈ idxSet := correctorChoice_mem ω t idxSet hne
          have hcard' : (insert t (idxSet.erase j)).card ≤ k := by
            have h1 := Finset.card_insert_le t (idxSet.erase j)
            have h2 := Finset.card_erase_add_one hj; omega
          altTapeWeightFrom hk σ ω wCold wBO wRA wCorr rem (m + 1) (n - 1) (by omega) (by omega)
            (insert t (idxSet.erase j)) hcard'
            (Function.update lastMode (σ j) (some .corrector)) (acc + wCorr) q_tail
        | .randomAlg =>
          let j := rankChoice σ idxSet hfull (q_rem ⟨0, hn_pos⟩)
          have hj : j ∈ idxSet := rankChoice_mem σ idxSet hfull _
          have hcard' : (insert t (idxSet.erase j)).card ≤ k := by
            have h1 := Finset.card_insert_le t (idxSet.erase j)
            have h2 := Finset.card_erase_add_one hj; omega
          altTapeWeightFrom hk σ ω wCold wBO wRA wCorr rem (m + 1) (n - 1) (by omega) (by omega)
            (insert t (idxSet.erase j)) hcard'
            (Function.update lastMode (σ j) (some .randomAlg)) (acc + wRA) q_tail

private theorem altTapeWeightFrom_congr (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ)
    (wCold wBO wRA wCorr : ℝ) {rem m n₁ n₂ : ℕ} (hn : n₁ = n₂) (hrem : m + rem = T)
    (hle₁ : rem ≤ n₁) (hle₂ : rem ≤ n₂)
    {idxSet₁ idxSet₂ : Finset (Fin T)} (hidx : idxSet₁ = idxSet₂)
    (hcard₁ : idxSet₁.card ≤ k) (hcard₂ : idxSet₂.card ≤ k)
    {lastMode₁ lastMode₂ : α → Option EvictMode} (hlm : lastMode₁ = lastMode₂)
    (acc : ℝ) (q₁ : Fin n₁ → Fin k) (q₂ : Fin n₂ → Fin k)
    (hq : ∀ (i : ℕ) (h₁ : i < n₁) (h₂ : i < n₂), q₁ ⟨i, h₁⟩ = q₂ ⟨i, h₂⟩) :
    altTapeWeightFrom hk σ ω wCold wBO wRA wCorr rem m n₁ hrem hle₁ idxSet₁ hcard₁ lastMode₁ acc
      q₁ =
    altTapeWeightFrom hk σ ω wCold wBO wRA wCorr rem m n₂ hrem hle₂ idxSet₂ hcard₂ lastMode₂ acc
      q₂ := by
  subst hn hidx hlm
  congr 1
  funext i
  exact hq i.val i.isLt i.isLt

/-- Splitting a uniform sum over `Fin n → Fin k` (`n > 0`) into head `Fin k` and tail
`Fin (n - 1) → Fin k`. -/
private theorem sum_fin_split {n : ℕ} (hn : 0 < n) (f : (Fin n → Fin k) → ℝ) :
    ∑ q : Fin n → Fin k, f q =
      ∑ q0 : Fin k, ∑ qt : Fin (n - 1) → Fin k,
        f (fun i : Fin n ↦ if h0 : i.val = 0 then q0 else qt ⟨i.val - 1, by omega⟩) := by
  let e : (Fin n → Fin k) ≃ Fin k × (Fin (n - 1) → Fin k) :=
    { toFun := fun q ↦ (q ⟨0, hn⟩, fun i ↦ q ⟨i.val + 1, by omega⟩)
      invFun := fun p i ↦ if h0 : i.val = 0 then p.1 else p.2 ⟨i.val - 1, by omega⟩
      left_inv := fun q ↦ by
        funext i; by_cases h0 : i.val = 0
        · simp only [h0, ↓reduceDIte]; congr 1; exact Fin.ext h0.symm
        · simp only [h0, ↓reduceDIte]; congr 1
          exact Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0))
      right_inv := fun ⟨q0, qt⟩ ↦ by
        ext
        · simp
        · rename_i i; simp }
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e f (fun p ↦ f (e.symm p)) fun q ↦ by rw [e.symm_apply_apply]

/-- Core coupling identity: averaging `altTapeWeightFrom` uniformly over `q_rem : Fin n → Fin k`
equals `alternatingOracleWeightExpFrom`. -/
private theorem alternatingOracleWeightExpFrom_eq_avg (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ)
    (wCold wBO wRA wCorr : ℝ) :
    ∀ (rem m n : ℕ) (hrem : m + rem = T) (hle : rem ≤ n)
      (idxSet : Finset (Fin T)) (hcard : idxSet.card ≤ k)
      (lastMode : α → Option EvictMode) (acc : ℝ),
      alternatingOracleWeightExpFrom hk σ ω wCold wBO wRA wCorr rem m hrem idxSet hcard lastMode
        acc =
      ((k : ℝ) ^ n)⁻¹ *
        ∑ q_rem : Fin n → Fin k,
          altTapeWeightFrom hk σ ω wCold wBO wRA wCorr rem m n hrem hle idxSet hcard lastMode
            acc q_rem := by
  intro rem
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  induction rem with
  | zero =>
    intro m n _ _ idxSet hcard lastMode acc
    unfold alternatingOracleWeightExpFrom altTapeWeightFrom
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    have hpow : (k : ℝ) ^ n ≠ 0 := pow_ne_zero n hkR.ne'
    field_simp [hpow]
  | succ rem ih =>
    intro m n hrem hle idxSet hcard lastMode acc
    have htail_eq : ∀ (hn : 0 < n) (q0 : Fin k) (qt : Fin (n - 1) → Fin k),
        (fun i : Fin (n - 1) ↦ if h0 : (⟨i.val + 1, by omega⟩ : Fin n).val = 0 then q0
          else qt ⟨(⟨i.val + 1, by omega⟩ : Fin n).val - 1, by omega⟩) = qt :=
      fun _ _ _ ↦ funext fun i ↦ by simp
    unfold alternatingOracleWeightExpFrom altTapeWeightFrom
    dsimp only
    split_ifs with hhit hlt
    · exact ih (m + 1) n (by omega) (by omega) _ _ _ _
    · have hn : 0 < n := by omega
      have hcard' : (insert (⟨m, by omega⟩ : Fin T) idxSet).card ≤ k := by
        have h1 := Finset.card_insert_le (⟨m, by omega⟩ : Fin T) idxSet; omega
      rw [ih (m + 1) (n - 1) (by omega) (by omega) _ hcard' _ _, sum_fin_split hn]
      simp_rw [htail_eq hn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hpow_eq : (k : ℝ) ^ n = (k : ℝ) * (k : ℝ) ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
      have hpow_ne : (k : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hkR.ne'
      rw [hpow_eq]; field_simp [hkR.ne', hpow_ne]
    · have hn : 0 < n := by omega
      have hfull : idxSet.card = k := le_antisymm hcard (Nat.le_of_not_lt hlt)
      have hne : idxSet.Nonempty := Finset.card_pos.mp (by omega)
      have hpow_eq : (k : ℝ) ^ n = (k : ℝ) * (k : ℝ) ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
      have hpow_ne : (k : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hkR.ne'
      cases EvictMode.ofLast (lastMode (σ ⟨m, by omega⟩)) with
      | blindOracle =>
        dsimp only
        have hcard' : (insert (⟨m, by omega⟩ : Fin T)
            (idxSet.erase (blindOracleChoice ω idxSet hne))).card ≤ k := by
          have h1 := Finset.card_insert_le (⟨m, by omega⟩ : Fin T)
            (idxSet.erase (blindOracleChoice ω idxSet hne))
          have h2 := Finset.card_erase_add_one (blindOracleChoice_mem ω idxSet hne); omega
        rw [ih (m + 1) (n - 1) (by omega) (by omega) _ hcard' _ _, sum_fin_split hn]
        simp_rw [htail_eq hn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hpow_eq]; field_simp [hkR.ne', hpow_ne]
      | corrector =>
        dsimp only
        have hcard' : (insert (⟨m, by omega⟩ : Fin T)
            (idxSet.erase (correctorChoice ω ⟨m, by omega⟩ idxSet hne))).card ≤ k := by
          have h1 := Finset.card_insert_le (⟨m, by omega⟩ : Fin T)
            (idxSet.erase (correctorChoice ω ⟨m, by omega⟩ idxSet hne))
          have h2 := Finset.card_erase_add_one (correctorChoice_mem ω ⟨m, by omega⟩ idxSet hne)
          omega
        rw [ih (m + 1) (n - 1) (by omega) (by omega) _ hcard' _ _, sum_fin_split hn]
        simp_rw [htail_eq hn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hpow_eq]; field_simp [hkR.ne', hpow_ne]
      | randomAlg =>
        dsimp only
        rw [sum_fin_split hn, hpow_eq, mul_inv, mul_assoc, hfull, one_div]
        congr 1
        let g : Fin T → ℝ := fun j ↦
          if hj : j ∈ idxSet then
            have hcard' : (insert (⟨m, by omega⟩ : Fin T) (idxSet.erase j)).card ≤ k := by
              have h1 := Finset.card_insert_le (⟨m, by omega⟩ : Fin T) (idxSet.erase j)
              have h2 := Finset.card_erase_add_one hj; omega
            alternatingOracleWeightExpFrom hk σ ω wCold wBO wRA wCorr rem (m + 1) (by omega)
              (insert ⟨m, by omega⟩ (idxSet.erase j)) hcard'
              (Function.update lastMode (σ j) (some .randomAlg)) (acc + wRA)
          else 0
        have hlhs : (∑ j ∈ idxSet.attach,
            alternatingOracleWeightExpFrom hk σ ω wCold wBO wRA wCorr rem (m + 1) (by omega)
              (insert ⟨m, by omega⟩ (idxSet.erase j.1))
              (by
                have h1 := Finset.card_insert_le (⟨m, by omega⟩ : Fin T) (idxSet.erase j.1)
                have h2 := Finset.card_erase_add_one j.2; omega)
              (Function.update lastMode (σ j.1) (some .randomAlg)) (acc + wRA)) =
            ∑ j ∈ idxSet, g j := by
          rw [← Finset.sum_attach idxSet g]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [g, j.2]
        rw [hlhs, ← sum_rankChoice σ idxSet hfull g, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q0 _ ↦ ?_
        have hmem := rankChoice_mem σ idxSet hfull q0
        simp only [g, hmem, ↓reduceDIte]
        rw [ih (m + 1) (n - 1) (by omega) (by omega) _ _ _ _]
        congr 1

/-- Step-weighted sum accumulated along `alternatingOracleTrace hk σ ω q` from step `m` onward. -/
private noncomputable def tapeWeightedSuffix (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ)
    (q : Fin T → Fin k) (wCold wBO wRA wCorr : ℝ) (m : ℕ) : ℝ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ m ≤ t.val),
    if (alternatingOracleTrace hk σ ω q).isMiss t then
      match evictModeOf hk σ ω q t with
      | none => wCold
      | some .blindOracle => wBO
      | some .randomAlg => wRA
      | some .corrector => wCorr
    else 0

/-- Agreement between `altTapeWeightFrom` and `tapeWeightedSuffix` on the tape execution
`altTapeSeq hk σ ω q`. -/
private theorem altTapeWeightFrom_eq_suffix (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ)
    (q : Fin T → Fin k) (wCold wBO wRA wCorr : ℝ) :
    ∀ (rem m : ℕ) (hrem : m + rem = T) (acc : ℝ),
      let st := altTapeSeq hk σ ω q ⟨m, by omega⟩
      altTapeWeightFrom hk σ ω wCold wBO wRA wCorr rem m (T - st.misses) hrem
        (by have := st.misses_le; dsimp only at this; omega)
        st.idxSet st.card_le st.lastMode acc
        (fun i ↦ q ⟨st.misses + i.val, by omega⟩) =
      acc + tapeWeightedSuffix hk σ ω q wCold wBO wRA wCorr m := by
  classical
  intro rem
  induction rem with
  | zero =>
    intro m hrem acc
    dsimp only
    unfold altTapeWeightFrom tapeWeightedSuffix
    have hempty : (Finset.univ.filter fun t : Fin T ↦ m ≤ t.val) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro t _; have := t.isLt; omega
    simp [hempty]
  | succ rem ih =>
    intro m hrem acc
    let t : Fin T := ⟨m, by omega⟩
    let st := altTapeSeq hk σ ω q t.castSucc
    let st' := altTapeSeq hk σ ω q t.succ
    have hst_m_le : st.misses ≤ m := by
      have h := st.misses_le; rw [Fin.val_castSucc] at h; exact h
    have hst'_m_le : st'.misses ≤ m + 1 := by
      have h := st'.misses_le; rw [Fin.val_succ] at h; exact h
    have hsplit : tapeWeightedSuffix hk σ ω q wCold wBO wRA wCorr m =
        (if (alternatingOracleTrace hk σ ω q).isMiss t then
          match evictModeOf hk σ ω q t with
          | none => wCold
          | some .blindOracle => wBO
          | some .randomAlg => wRA
          | some .corrector => wCorr
        else 0) + tapeWeightedSuffix hk σ ω q wCold wBO wRA wCorr (m + 1) := by
      unfold tapeWeightedSuffix
      have hset : (Finset.univ.filter fun s : Fin T ↦ m ≤ s.val) =
          insert t (Finset.univ.filter fun s : Fin T ↦ m + 1 ≤ s.val) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h; by_cases heq : s = t
          · exact Or.inl heq
          · have : s.val ≠ m := fun h' ↦ heq (Fin.ext h'); exact Or.inr (by omega)
        · rintro (rfl | h)
          · simp [t]
          · omega
      have hnot : t ∉ Finset.univ.filter fun s : Fin T ↦ m + 1 ≤ s.val := by simp [t]
      rw [hset, Finset.sum_insert hnot]
    rw [hsplit]
    change altTapeWeightFrom hk σ ω wCold wBO wRA wCorr (rem + 1) m (T - st.misses) hrem
        (by have hml := st.misses_le; rw [Fin.val_castSucc] at hml; simp [t] at hml; omega)
        st.idxSet st.card_le st.lastMode acc
        (fun i ↦ q ⟨st.misses + i.val, by omega⟩) = _
    unfold altTapeWeightFrom
    dsimp only
    by_cases hhit : ∃ j ∈ st.idxSet, σ j = σ t
    · have hhit_m : ∃ j ∈ st.idxSet, σ j = σ ⟨m, by omega⟩ := hhit
      simp only [hhit_m, ↓reduceDIte]
      have hnot_miss : ¬(alternatingOracleTrace hk σ ω q).isMiss t := by
        rw [CacheTrace.isMiss_iff]; push Not; exact hhit
      have hst'_idx : st'.idxSet = insert t (st.idxSet.erase (Classical.choose hhit)) := by
        change (altTapeSeq hk σ ω q t.succ).idxSet = _
        rw [altTapeSeq_succ]; unfold altTapeStepAux; simp [st, hhit]
      have hst'_lm : st'.lastMode = st.lastMode := by
        change (altTapeSeq hk σ ω q t.succ).lastMode = _
        rw [altTapeSeq_succ]; unfold altTapeStepAux; simp [st, hhit]
      have hst'_m : st'.misses = st.misses := by
        change (altTapeSeq hk σ ω q t.succ).misses = _
        rw [altTapeSeq_succ]; unfold altTapeStepAux; simp [st, hhit]
      have hih := ih (m + 1) (by omega) acc
      change altTapeWeightFrom hk σ ω wCold wBO wRA wCorr rem (m + 1) (T - st'.misses) (by omega)
          _ st'.idxSet st'.card_le st'.lastMode acc
          (fun i ↦ q ⟨st'.misses + i.val, by omega⟩) = _ at hih
      have hcongr := altTapeWeightFrom_congr hk σ ω wCold wBO wRA wCorr
        (rem := rem) (m := m + 1) (n₁ := T - st.misses) (n₂ := T - st'.misses)
        (by omega) (by omega) (by omega) (by omega)
        hst'_idx.symm (hst'_idx ▸ st'.card_le) st'.card_le hst'_lm.symm acc
        (fun i ↦ q ⟨st.misses + i.val, by omega⟩)
        (fun i ↦ q ⟨st'.misses + i.val, by omega⟩)
        (fun i _ _ ↦ by congr 1; apply Fin.ext; dsimp only; omega)
      rw [hcongr, hih]
      simp [hnot_miss]
    · have hhit_m : ¬∃ j ∈ st.idxSet, σ j = σ ⟨m, by omega⟩ := hhit
      simp only [hhit_m, ↓reduceDIte]
      have hmiss : (alternatingOracleTrace hk σ ω q).isMiss t := by
        rw [CacheTrace.isMiss_iff]; intro j hj hσj; exact hhit ⟨j, hj, hσj⟩
      by_cases hlt : st.idxSet.card < k
      · simp only [hlt, ↓reduceDIte]
        have hmode_none : evictModeOf hk σ ω q t = none := by
          unfold evictModeOf altTapeStepAux; simp [st, hhit, hlt]
        have hst'_idx : st'.idxSet = insert t st.idxSet := by
          change (altTapeSeq hk σ ω q t.succ).idxSet = _
          rw [altTapeSeq_succ]; unfold altTapeStepAux; simp [st, hhit, hlt]
        have hst'_lm : st'.lastMode = st.lastMode := by
          change (altTapeSeq hk σ ω q t.succ).lastMode = _
          rw [altTapeSeq_succ]; unfold altTapeStepAux; simp [st, hhit, hlt]
        have hst'_m : st'.misses = st.misses + 1 := by
          change (altTapeSeq hk σ ω q t.succ).misses = _
          rw [altTapeSeq_succ]; unfold altTapeStepAux; simp [st, hhit, hlt]
        have hih := ih (m + 1) (by omega) (acc + wCold)
        change altTapeWeightFrom hk σ ω wCold wBO wRA wCorr rem (m + 1) (T - st'.misses) (by omega)
            _ st'.idxSet st'.card_le st'.lastMode (acc + wCold)
            (fun i ↦ q ⟨st'.misses + i.val, by omega⟩) = _ at hih
        have hcongr := altTapeWeightFrom_congr hk σ ω wCold wBO wRA wCorr
          (rem := rem) (m := m + 1) (n₁ := T - st.misses - 1) (n₂ := T - st'.misses)
          (by omega) (by omega) (by omega) (by omega)
          hst'_idx.symm (hst'_idx ▸ st'.card_le) st'.card_le hst'_lm.symm (acc + wCold)
          (fun i ↦ q ⟨st.misses + (i.val + 1), by omega⟩)
          (fun i ↦ q ⟨st'.misses + i.val, by omega⟩)
          (fun i _ _ ↦ by congr 1; apply Fin.ext; dsimp only; omega)
        rw [hcongr, hih]
        simp [hmiss, hmode_none, add_assoc]
      · simp only [hlt, ↓reduceDIte]
        have hmode_eq : evictModeOf hk σ ω q t = some (EvictMode.ofLast (st.lastMode (σ t))) := by
          unfold evictModeOf altTapeStepAux; simp [st, hhit, hlt]
        have hfull : st.idxSet.card = k := le_antisymm st.card_le (Nat.le_of_not_lt hlt)
        have hne : st.idxSet.Nonempty := Finset.card_pos.mp (by omega)
        have hst'_m : st'.misses = st.misses + 1 := by
          change (altTapeSeq hk σ ω q t.succ).misses = _
          rw [altTapeSeq_succ]; unfold altTapeStepAux; simp [st, hhit, hlt]
        cases hm : EvictMode.ofLast (st.lastMode (σ t)) with
        | blindOracle =>
          have hst'_idx : st'.idxSet =
              insert t (st.idxSet.erase (blindOracleChoice ω st.idxSet hne)) := by
            change (altTapeSeq hk σ ω q t.succ).idxSet = _
            rw [altTapeSeq_succ]; unfold altTapeStepAux; simp [st, hhit, hlt, hm]
          have hst'_lm : st'.lastMode =
              Function.update st.lastMode (σ (blindOracleChoice ω st.idxSet hne))
                (some .blindOracle) := by
            change (altTapeSeq hk σ ω q t.succ).lastMode = _
            rw [altTapeSeq_succ]; unfold altTapeStepAux; simp [st, hhit, hlt, hm]
          have hih := ih (m + 1) (by omega) (acc + wBO)
          change altTapeWeightFrom hk σ ω wCold wBO wRA wCorr rem (m + 1) (T - st'.misses)
              (by omega) _ st'.idxSet st'.card_le st'.lastMode (acc + wBO)
              (fun i ↦ q ⟨st'.misses + i.val, by omega⟩) = _ at hih
          have hcongr := altTapeWeightFrom_congr hk σ ω wCold wBO wRA wCorr
            (rem := rem) (m := m + 1) (n₁ := T - st.misses - 1) (n₂ := T - st'.misses)
            (by omega) (by omega) (by omega) (by omega)
            hst'_idx.symm (hst'_idx ▸ st'.card_le) st'.card_le hst'_lm.symm (acc + wBO)
            (fun i ↦ q ⟨st.misses + (i.val + 1), by omega⟩)
            (fun i ↦ q ⟨st'.misses + i.val, by omega⟩)
            (fun i _ _ ↦ by congr 1; apply Fin.ext; dsimp only; omega)
          rw [hcongr, hih]
          simp [hmiss, hmode_eq, hm, add_assoc]
        | corrector =>
          have hst'_idx : st'.idxSet =
              insert t (st.idxSet.erase (correctorChoice ω t st.idxSet hne)) := by
            change (altTapeSeq hk σ ω q t.succ).idxSet = _
            rw [altTapeSeq_succ]; unfold altTapeStepAux; simp [st, hhit, hlt, hm]
          have hst'_lm : st'.lastMode =
              Function.update st.lastMode (σ (correctorChoice ω t st.idxSet hne))
                (some .corrector) := by
            change (altTapeSeq hk σ ω q t.succ).lastMode = _
            rw [altTapeSeq_succ]; unfold altTapeStepAux; simp [st, hhit, hlt, hm]
          have hih := ih (m + 1) (by omega) (acc + wCorr)
          change altTapeWeightFrom hk σ ω wCold wBO wRA wCorr rem (m + 1) (T - st'.misses)
              (by omega) _ st'.idxSet st'.card_le st'.lastMode (acc + wCorr)
              (fun i ↦ q ⟨st'.misses + i.val, by omega⟩) = _ at hih
          have hcongr := altTapeWeightFrom_congr hk σ ω wCold wBO wRA wCorr
            (rem := rem) (m := m + 1) (n₁ := T - st.misses - 1) (n₂ := T - st'.misses)
            (by omega) (by omega) (by omega) (by omega)
            hst'_idx.symm (hst'_idx ▸ st'.card_le) st'.card_le hst'_lm.symm (acc + wCorr)
            (fun i ↦ q ⟨st.misses + (i.val + 1), by omega⟩)
            (fun i ↦ q ⟨st'.misses + i.val, by omega⟩)
            (fun i _ _ ↦ by congr 1; apply Fin.ext; dsimp only; omega)
          rw [hcongr, hih]
          simp [hmiss, hmode_eq, hm, add_assoc]
        | randomAlg =>
          have hst'_idx : st'.idxSet =
              insert t (st.idxSet.erase (rankChoice σ st.idxSet hfull
                (q ⟨st.misses, by omega⟩))) := by
            change (altTapeSeq hk σ ω q t.succ).idxSet = _
            rw [altTapeSeq_succ]; unfold altTapeStepAux; simp [st, hhit, hlt, hm]
          have hst'_lm : st'.lastMode =
              Function.update st.lastMode
                (σ (rankChoice σ st.idxSet hfull (q ⟨st.misses, by omega⟩)))
                (some .randomAlg) := by
            change (altTapeSeq hk σ ω q t.succ).lastMode = _
            rw [altTapeSeq_succ]; unfold altTapeStepAux; simp [st, hhit, hlt, hm]
          have hih := ih (m + 1) (by omega) (acc + wRA)
          change altTapeWeightFrom hk σ ω wCold wBO wRA wCorr rem (m + 1) (T - st'.misses)
              (by omega) _ st'.idxSet st'.card_le st'.lastMode (acc + wRA)
              (fun i ↦ q ⟨st'.misses + i.val, by omega⟩) = _ at hih
          have hcongr := altTapeWeightFrom_congr hk σ ω wCold wBO wRA wCorr
            (rem := rem) (m := m + 1) (n₁ := T - st.misses - 1) (n₂ := T - st'.misses)
            (by omega) (by omega) (by omega) (by omega)
            hst'_idx.symm (hst'_idx ▸ st'.card_le) st'.card_le hst'_lm.symm (acc + wRA)
            (fun i ↦ q ⟨st.misses + (i.val + 1), by omega⟩)
            (fun i ↦ q ⟨st'.misses + i.val, by omega⟩)
            (fun i _ _ ↦ by congr 1; apply Fin.ext; dsimp only; omega)
          dsimp only
          refine hcongr.trans (hih.trans ?_)
          simp [hmiss, hmode_eq, hm, add_assoc]

/-- Uniform distribution on the rank-tape space `Fin T → Fin k`, defined via
`Cslib.Probability.PMF.uniformOfFintype`. -/
noncomputable def rankTapePMF (hk : 0 < k) (T : ℕ) : PMF (Fin T → Fin k) :=
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  Cslib.Probability.PMF.uniformOfFintype (Fin T → Fin k)

theorem rankTapePMF_apply_toReal (hk : 0 < k) (T : ℕ) (q : Fin T → Fin k) :
    ((rankTapePMF hk T) q).toReal = ((k : ℝ) ^ T)⁻¹ := by
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  unfold rankTapePMF
  rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow]

/-- Unified coupling theorem: for any step weights `(wCold, wBO, wRA, wCorr)`, the online
expectation equals the expectation under `rankTapePMF hk T`. -/
private theorem alternatingOracleWeightExpFrom_eq_tape (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ)
    (wCold wBO wRA wCorr : ℝ) :
    alternatingOracleWeightExpFrom hk σ ω wCold wBO wRA wCorr T 0 (Nat.zero_add T) ∅
      (Nat.zero_le k) (fun _ ↦ none) 0 =
    expectedReal (rankTapePMF hk T)
      (fun q ↦ tapeWeightedSuffix hk σ ω q wCold wBO wRA wCorr 0) := by
  rw [alternatingOracleWeightExpFrom_eq_avg hk σ ω wCold wBO wRA wCorr T 0 T (Nat.zero_add T)
    le_rfl ∅ (Nat.zero_le k) (fun _ ↦ none) 0, expectedReal_eq_sum]
  simp_rw [rankTapePMF_apply_toReal hk T, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have h0 := altTapeWeightFrom_eq_suffix hk σ ω q wCold wBO wRA wCorr T 0 (Nat.zero_add T) 0
  dsimp only at h0
  have hcongr := altTapeWeightFrom_congr hk σ ω wCold wBO wRA wCorr
    (n₁ := T) (n₂ := T - (altTapeSeq hk σ ω q ⟨0, Nat.zero_lt_succ T⟩).misses)
    (idxSet₁ := ∅) (idxSet₂ := (altTapeSeq hk σ ω q ⟨0, Nat.zero_lt_succ T⟩).idxSet)
    (lastMode₁ := fun _ ↦ none)
    (lastMode₂ := (altTapeSeq hk σ ω q ⟨0, Nat.zero_lt_succ T⟩).lastMode)
    rfl (Nat.zero_add T) le_rfl
    (by have := (altTapeSeq hk σ ω q ⟨0, Nat.zero_lt_succ T⟩).misses_le; dsimp only at this; omega)
    rfl (Nat.zero_le k) (altTapeSeq hk σ ω q ⟨0, Nat.zero_lt_succ T⟩).card_le rfl
    0 q (fun i ↦ q ⟨(altTapeSeq hk σ ω q ⟨0, Nat.zero_lt_succ T⟩).misses + i.val, by omega⟩)
    (fun i _ _ ↦ by congr 1; exact Fin.ext (by change i = 0 + i; omega))
  exact hcongr.trans (h0.trans (zero_add _))

/-- **Distributional equivalence (`AlternatingOracle` online vs. rank-tape)**:
`alternatingOracleExpectedCost hk σ ω` equals the expectation over `q ~ rankTapePMF hk T` of
`(alternatingOracleTrace hk σ ω q).obj`. -/
theorem alternatingOracleExpectedCost_eq_tape (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ) :
    alternatingOracleExpectedCost hk σ ω =
      expectedReal (rankTapePMF hk T)
        (fun q ↦ ((alternatingOracleTrace hk σ ω q).obj : ℝ)) := by
  unfold alternatingOracleExpectedCost
  rw [alternatingOracleWeightExpFrom_eq_tape, expectedReal_eq_sum, expectedReal_eq_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  congr 1
  rw [CacheTrace.obj_eq_card_filter]
  unfold tapeWeightedSuffix
  have hfilt : (Finset.univ.filter fun t : Fin T ↦ 0 ≤ t.val) = Finset.univ := by
    ext t; simp
  rw [hfilt, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases h : (alternatingOracleTrace hk σ ω q).isMiss t
  · cases evictModeOf hk σ ω q t with
    | none => simp [h]
    | some m => cases m <;> simp [h]
  · simp [h]

/-- Number of `RandomAlg` eviction steps in `alternatingOracleTrace hk σ ω q`. -/
@[expose] noncomputable def raEvictCount (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ)
    (q : Fin T → Fin k) : ℕ :=
  (Finset.univ.filter fun t : Fin T ↦ evictModeOf hk σ ω q t = some .randomAlg).card

/-- `alternatingOracleExpectedRA` equals the expectation of `raEvictCount` under `rankTapePMF`. -/
theorem alternatingOracleExpectedRA_eq_tape (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ) :
    alternatingOracleExpectedRA hk σ ω =
      expectedReal (rankTapePMF hk T) (fun q ↦ (raEvictCount hk σ ω q : ℝ)) := by
  unfold alternatingOracleExpectedRA
  rw [alternatingOracleWeightExpFrom_eq_tape, expectedReal_eq_sum, expectedReal_eq_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  congr 1
  unfold tapeWeightedSuffix raEvictCount
  have hfilt : (Finset.univ.filter fun t : Fin T ↦ 0 ≤ t.val) = Finset.univ := by
    ext t; simp
  rw [hfilt, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  cases hm : evictModeOf hk σ ω q t with
  | none => simp
  | some mode =>
    have hmiss : (alternatingOracleTrace hk σ ω q).isMiss t := by
      have hev_some : ((alternatingOracleTrace hk σ ω q).evicted t).isSome :=
        (evictModeOf_isSome_iff hk σ ω q t).mp (by simp [hm])
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hev_some
      exact ((alternatingOracleTrace hk σ ω q).evicted_eq_some_spec hj).1
    cases mode <;> simp [hmiss]

end TapeExecution

end Papers.arxiv_2410_01760
