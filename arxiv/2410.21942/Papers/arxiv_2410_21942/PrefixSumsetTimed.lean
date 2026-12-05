module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Nick Fischer, Vasileios
   Nakos, "Beating Bellman's Algorithm for Subset Sum", arXiv:2410.21942,
   https://arxiv.org/abs/2410.21942. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21942.Defs
public import Papers.arxiv_2410_21942.RangeTree
public import Papers.arxiv_2410_21942.CoordPartition
public import Papers.arxiv_2410_21942.PrefixSumsetCore
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-Dimensional Prefix-Restricted Sumsets (`thm:prefix-sumset-high-dim`)

Formalizes Theorem 4.1 (`thm:prefix-sumset-high-dim`, `main.tex:498-551`): given
$A, B \subseteq [0 \dots t]^d$, computes $C = (A + B) \cap [0 \dots t]^d$ (more generally,
$(A + B) \cap ([0 \dots t]^k \times [0 \dots \infty)^{d - k})$ for $0 \le k \le d$) in:

- deterministic time
  $O((|A| + |B| + 1 + (|A||B|)^{1 - 1/(d+1)} |C|^{1/(d+1)}) \cdot (\log(t + 2))^{O(d)})$, and
- Las Vegas time
  $O((|A| + |B| + 1 + (|A||B|)^{1 - 1/(d+1)} |C|^{1/(d+1)}) \cdot (\log(|A||B| + 2))^{O(d)})$,

in the `Cslib.FreeM (SumsetOp d)` query-cost model using Lemma 2.2 (`detConvCost` / `lvConvCost`)
at the $k = 0$ base case and genuine exponential-doubling guesses (`s = 0, 1, 2, 4, ...`) with
budget interruption (without ever reading `|C|` a priori).

In dimension $k \ge 2$, the `main.tex:508` preprocessing step (disproved by
`range_search_not_le_card_C_counterexample` in `RangeTree.lean`) is repaired unconditionally via
capped orthogonal range reporting (`rangeReportCapped`) when $|A|^k \ge |B| s^k$ (WLOG
$|B| \le |A|$) and the paper's coordinate-partitioning recursion when $|A|^k < |B| s^k$.
-/

public section

namespace Papers.arxiv_2410_21942

open scoped Pointwise

/-! ### Budget-passing prefix-restricted sumset algorithm (`thm:prefix-sumset-high-dim`) -/

/-- One block-pair step in the coordinate-partitioning branch of Theorem 4.1. -/
private noncomputable def branch2PairStep {d : ℕ}
    (w : {ι : Type} → SumsetOp d ι → ℝ)
    (recCall : Finset (Fin d → ℕ) → Finset (Fin d → ℕ) → ℝ →
      Option (Finset (Fin d → ℕ)) × ℝ)
    (k : ℕ) (hk : k < d) (t : ℕ)
    (blocksA blocksB : List (Finset (Fin d → ℕ)))
    (acc : Finset (Fin d → ℕ)) (ij : Fin blocksA.length × Fin blocksB.length)
    (rem : ℝ) : Option (Finset (Fin d → ℕ)) × ℝ :=
  let Ai := blocksA[ij.1.val]'ij.1.isLt
  let Bj := blocksB[ij.2.val]'ij.2.isLt
  budgetBind rem (fun b ↦ runWithBudget w b (chargeSteps (d := d) 1)) fun _ rem' ↦
    if blockMinCoord ⟨k, hk⟩ Ai + blockMinCoord ⟨k, hk⟩ Bj > t then
      (some acc, 0)
    else if blockMaxCoord ⟨k, hk⟩ Ai + blockMaxCoord ⟨k, hk⟩ Bj ≤ t then
      budgetBind rem' (recCall Ai Bj) fun Cij rem'' ↦
        runWithBudget w rem'' (do
          let _ ← chargeSteps (d := d) (Cij.card + 1)
          pure (acc ∪ Cij))
    else
      runWithBudget w rem' (do
        let _ ← chargeSteps (d := d) (Ai.card * Bj.card + 1)
        pure (acc ∪ prefixRestrict d (k + 1) t (Ai + Bj)))

/-- Branch 2 single-guess worker at dimension `k + 1`: either brute-forces small products
`A.card * B.card ≤ 2^(k+2) * s`, or builds a coordinate-`k` partition with
`g = ⌊(a * b / s)^(1/(k+2))⌋₊`, recurses to dimension `k` on totally relevant pairs, and
brute-forces boundary pairs. -/
private noncomputable def branch2Attempt {d : ℕ}
    (w : {ι : Type} → SumsetOp d ι → ℝ)
    (recCall : Finset (Fin d → ℕ) → Finset (Fin d → ℕ) → ℝ →
      Option (Finset (Fin d → ℕ)) × ℝ)
    (k : ℕ) (hk : k < d) (A B : Finset (Fin d → ℕ)) (t s : ℕ) (budget : ℝ) :
    Option (Finset (Fin d → ℕ)) × ℝ :=
  if A.card * B.card ≤ 2 ^ (k + 2) * s then
    runWithBudget w budget (do
      let _ ← chargeSteps (d := d) (A.card * B.card + 1)
      pure (prefixRestrict d (k + 1) t (A + B)))
  else
    let g := max 1 ⌊((A.card : ℝ) * (B.card : ℝ) / (s : ℝ)) ^
      (1 / (((k + 1 : ℕ) : ℝ) + 1))⌋₊
    budgetBind budget (fun b ↦ runWithBudget w b (buildCoordPartition d k hk A B t g))
      fun ⟨blocksA, blocksB⟩ rem1 ↦
      budgetBind rem1 (fun b ↦ runWithBudget w b (chargeSteps (d := d) (A.card + B.card + 1)))
        fun _ rem2 ↦
        let pairs := (List.finRange blocksA.length).flatMap fun i ↦
          (List.finRange blocksB.length).map fun j ↦ (i, j)
        budgetFold (branch2PairStep w recCall k hk t blocksA blocksB) pairs ∅ rem2

/-- Budget-passing `k`-dimensional prefix-restricted sumset algorithm (`thm:prefix-sumset-high-dim`,
`main.tex:498-551`). Never reads `|C|` a priori; uses `sumsetQuery` at `k = 0`, linear filtering
at `k = 1`, `rangeReportCapped` + coordinate partitioning at `k ≥ 2`, and exponential-doubling
guesses `s = 0, 1, 2, 4, ...` with budget interruption. -/
noncomputable def prefixSumsetTimed (d : ℕ)
    (w : {ι : Type} → SumsetOp d ι → ℝ) (M L : ℝ) :
    (k : ℕ) → k ≤ d → Finset (Fin d → ℕ) → Finset (Fin d → ℕ) → ℕ → ℝ →
    Option (Finset (Fin d → ℕ)) × ℝ
  | 0, _, A, B, t, budget =>
      runWithBudget w budget (sumsetQuery A B t)
  | 1, hk, A, B, t, budget =>
      if A.card = 0 ∨ B.card = 0 then
        runWithBudget w budget (do
          let _ ← chargeSteps (d := d) 1
          pure (∅ : Finset (Fin d → ℕ)))
      else
        budgetBind budget (fun b ↦ runWithBudget w b
            (chargeSteps (d := d) (2 * (A.card + B.card + 1)))) fun _ rem ↦
          let minA := blockMinCoord ⟨0, hk⟩ A
          let minB := blockMinCoord ⟨0, hk⟩ B
          let A' := A.filter (fun a ↦ a ⟨0, hk⟩ + minB ≤ t)
          let B' := B.filter (fun b ↦ minA + b ⟨0, hk⟩ ≤ t)
          if A'.card = 0 ∨ B'.card = 0 then
            (some ∅, 0)
          else
            let maxIdx := Nat.clog 2 (A'.card * B'.card) + 2
            doublingLoop
              (fun s b ↦
                if s < A'.card ∨ s < B'.card then (none, 0)
                else branch2Attempt w
                  (fun X Y r ↦ prefixSumsetTimed d w M L 0 (Nat.zero_le d) X Y t r)
                  0 hk A' B' t s b)
              (fun s ↦ guessBudget 0 A'.card B'.card M L s)
              maxIdx 0 rem
  | k + 2, hk, A, B, t, budget =>
      if A.card = 0 ∨ B.card = 0 then
        runWithBudget w budget (do
          let _ ← chargeSteps (d := d) 1
          pure (∅ : Finset (Fin d → ℕ)))
      else
        let A₀ := if B.card ≤ A.card then A else B
        let B₀ := if B.card ≤ A.card then B else A
        let maxIdx := Nat.clog 2 (A₀.card * B₀.card) + 2
        doublingLoop
          (fun s b ↦
            if B₀.card * s ^ (k + 2) ≤ A₀.card ^ (k + 2) then
              let r := runWithBudget w b (rangeReportCapped d (k + 2) hk A₀ B₀ t (B₀.card * s))
              (r.1.join, r.2)
            else
              branch2Attempt w
                (fun X Y r ↦ prefixSumsetTimed d w M L (k + 1) (Nat.le_of_succ_le hk) X Y t r)
                (k + 1) hk A₀ B₀ t s b)
          (fun s ↦ guessBudget (k + 1) A₀.card B₀.card M L s)
          maxIdx 0 budget

/-! ### Correctness and cost analysis of `prefixSumsetTimed` -/

private theorem branch2Attempt_cost_le {d : ℕ}
    {w : {ι : Type} → SumsetOp d ι → ℝ} (hw : ∀ {ι : Type} (op : SumsetOp d ι), 0 ≤ w op)
    {recCall : Finset (Fin d → ℕ) → Finset (Fin d → ℕ) → ℝ →
      Option (Finset (Fin d → ℕ)) × ℝ}
    (hrec : ∀ X Y b, 0 ≤ b → 0 ≤ (recCall X Y b).2 ∧ (recCall X Y b).2 ≤ b)
    (k : ℕ) (hk : k < d) (A B : Finset (Fin d → ℕ)) (t s : ℕ) {budget : ℝ} (hb : 0 ≤ budget) :
    0 ≤ (branch2Attempt w recCall k hk A B t s budget).2 ∧
      (branch2Attempt w recCall k hk A B t s budget).2 ≤ budget := by
  unfold branch2Attempt
  split_ifs
  · exact runWithBudget_snd_le hw _ hb
  · refine budgetBind_cost_le hb (fun b hb' ↦ runWithBudget_snd_le hw _ hb') fun ⟨bA, bB⟩ b hb' ↦ ?_
    refine budgetBind_cost_le hb' (fun b₁ hb₁ ↦ runWithBudget_snd_le hw _ hb₁) fun _ b₂ hb₂ ↦ ?_
    refine budgetFold_cost_le _ (fun acc ij b₃ hb₃ ↦ ?_) _ _ hb₂
    refine budgetBind_cost_le hb₃ (fun b₄ hb₄ ↦ runWithBudget_snd_le hw _ hb₄) fun _ b₅ hb₅ ↦ ?_
    split_ifs
    · exact ⟨le_rfl, hb₅⟩
    · exact budgetBind_cost_le hb₅ (fun b₆ hb₆ ↦ hrec _ _ b₆ hb₆)
        (fun _ b₇ hb₇ ↦ runWithBudget_snd_le hw _ hb₇)
    · exact runWithBudget_snd_le hw _ hb₅

/-- Budget safety of `prefixSumsetTimed`: spent cost always lies in `[0, budget]`. -/
theorem prefixSumsetTimed_cost_le_budget (d : ℕ)
    {w : {ι : Type} → SumsetOp d ι → ℝ} (hw : ∀ {ι : Type} (op : SumsetOp d ι), 0 ≤ w op)
    {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) :
    ∀ (k : ℕ) (hk : k ≤ d) (A B : Finset (Fin d → ℕ)) (t : ℕ) {budget : ℝ},
    0 ≤ budget →
    0 ≤ (prefixSumsetTimed d w M L k hk A B t budget).2 ∧
      (prefixSumsetTimed d w M L k hk A B t budget).2 ≤ budget := by
  intro k
  induction k with
  | zero =>
    intro hk A B t budget hb
    exact runWithBudget_snd_le hw _ hb
  | succ k ih =>
    cases k with
    | zero =>
      intro hk A B t budget hb
      simp only [prefixSumsetTimed]
      by_cases hemp : A.card = 0 ∨ B.card = 0
      · simp only [hemp, ↓reduceIte]
        exact runWithBudget_snd_le hw _ hb
      · simp only [hemp, ↓reduceIte]
        refine budgetBind_cost_le hb (fun b hb' ↦ runWithBudget_snd_le hw _ hb') fun _ b hb' ↦ ?_
        split_ifs
        · exact ⟨le_rfl, hb'⟩
        · refine doublingLoop_cost_le _ _ (fun s ↦ guessBudget_nonneg hM hL s)
            (fun s b₁ hb₁ ↦ ?_) _ _ hb'
          · split_ifs
            · exact ⟨le_rfl, hb₁⟩
            · exact branch2Attempt_cost_le hw (fun X Y b₂ hb₂ ↦ ih (Nat.zero_le d) X Y t hb₂)
                0 hk _ _ t s hb₁
    | succ k =>
      intro hk A B t budget hb
      simp only [prefixSumsetTimed]
      by_cases hemp : A.card = 0 ∨ B.card = 0
      · simp only [hemp, ↓reduceIte]
        exact runWithBudget_snd_le hw _ hb
      · simp only [hemp, ↓reduceIte]
        set A₀ := if B.card ≤ A.card then A else B
        set B₀ := if B.card ≤ A.card then B else A
        refine doublingLoop_cost_le _ _ (fun s ↦ guessBudget_nonneg hM hL s)
          (fun s b₁ hb₁ ↦ ?_) _ _ hb
        · by_cases hbr : B₀.card * s ^ (k + 2) ≤ A₀.card ^ (k + 2)
          · simp only [hbr, ↓reduceIte]
            exact runWithBudget_snd_le hw _ hb₁
          · simp only [hbr, ↓reduceIte]
            exact branch2Attempt_cost_le hw
              (fun X Y b₂ hb₂ ↦ ih (Nat.le_of_succ_le hk) X Y t hb₂)
              (k + 1) hk A₀ B₀ t s hb₁


private theorem branch2Attempt_sound {d : ℕ}
    {w : {ι : Type} → SumsetOp d ι → ℝ}
    {recCall : Finset (Fin d → ℕ) → Finset (Fin d → ℕ) → ℝ →
      Option (Finset (Fin d → ℕ)) × ℝ}
    {k : ℕ} (hk : k < d) (A B : Finset (Fin d → ℕ)) (t s : ℕ)
    (hrec : ∀ X Y b C', (recCall X Y b).1 = some C' → C' = prefixRestrict d k t (X + Y))
    {budget : ℝ} {C' : Finset (Fin d → ℕ)}
    (h : (branch2Attempt w recCall k hk A B t s budget).1 = some C') :
    C' = prefixRestrict d (k + 1) t (A + B) := by
  unfold branch2Attempt at h
  split_ifs at h with hsm
  · have := runWithBudget_eq_some_imp h
    simpa [evalProg_bind, evalProg_pure] using this
  · obtain ⟨⟨bA, bB⟩, hpart, hrest1⟩ := budgetBind_eq_some h
    have hpeq := runWithBudget_eq_some_imp hpart
    obtain ⟨P, hP⟩ := buildCoordPartition_valid d k hk A B t
      (max 1 ⌊((A.card : ℝ) * (B.card : ℝ) / (s : ℝ)) ^ (1 / (((k + 1 : ℕ) : ℝ) + 1))⌋₊)
      (le_max_left 1 _)
    rw [hP] at hpeq
    obtain ⟨rfl, rfl⟩ : bA = P.blocksA ∧ bB = P.blocksB := Prod.mk.inj hpeq
    obtain ⟨_, _, hrest2⟩ := budgetBind_eq_some hrest1
    have hfold := budgetFold_sound _ (fun acc (ij : Fin P.blocksA.length × Fin P.blocksB.length) ↦
      let Ai := P.blocksA[ij.1.val]'ij.1.isLt
      let Bj := P.blocksB[ij.2.val]'ij.2.isLt
      if blockMinCoord ⟨k, hk⟩ Ai + blockMinCoord ⟨k, hk⟩ Bj > t then acc
      else if blockMaxCoord ⟨k, hk⟩ Ai + blockMaxCoord ⟨k, hk⟩ Bj ≤ t then
        acc ∪ prefixRestrict d k t (Ai + Bj)
      else
        acc ∪ prefixRestrict d (k + 1) t (Ai + Bj))
      (fun acc ij b acc' hstep ↦ by
        obtain ⟨_, _, hst'⟩ := budgetBind_eq_some hstep
        dsimp only at hst' ⊢
        by_cases hgt : blockMinCoord ⟨k, hk⟩ (P.blocksA[ij.1.val]'ij.1.isLt) +
            blockMinCoord ⟨k, hk⟩ (P.blocksB[ij.2.val]'ij.2.isLt) > t
        · simp only [hgt, ↓reduceIte] at hst' ⊢
          exact (Option.some.inj hst').symm
        · simp only [hgt, ↓reduceIte] at hst' ⊢
          by_cases htot : blockMaxCoord ⟨k, hk⟩ (P.blocksA[ij.1.val]'ij.1.isLt) +
              blockMaxCoord ⟨k, hk⟩ (P.blocksB[ij.2.val]'ij.2.isLt) ≤ t
          · simp only [htot, ↓reduceIte] at hst' ⊢
            obtain ⟨Cij, hCij, hfin⟩ := budgetBind_eq_some hst'
            have hCeq := hrec _ _ _ _ hCij
            have hfeq := runWithBudget_eq_some_imp hfin
            simp only [evalProg_bind, evalProg_pure] at hfeq
            rw [hfeq, hCeq]
          · simp only [htot, ↓reduceIte] at hst' ⊢
            have hfeq := runWithBudget_eq_some_imp hst'
            simpa [evalProg_bind, evalProg_pure] using hfeq) _ ∅ hrest2
    exact hfold.trans (foldl_union_pairs_eq P)

/-- Exact soundness of `prefixSumsetTimed`: whenever it returns `some C'`,
`C' = prefixRestrict d k t (A + B)`. -/
theorem prefixSumsetTimed_sound (d : ℕ)
    (w : {ι : Type} → SumsetOp d ι → ℝ) (M L : ℝ) :
    ∀ (k : ℕ) (hk : k ≤ d) (A B : Finset (Fin d → ℕ)) (t : ℕ) {budget : ℝ}
      {C' : Finset (Fin d → ℕ)},
    (prefixSumsetTimed d w M L k hk A B t budget).1 = some C' →
    C' = prefixRestrict d k t (A + B) := by
  intro k
  induction k with
  | zero =>
    intro hk A B t budget C' h
    have h1 := runWithBudget_eq_some_imp h
    simp only [evalProg_sumsetQuery] at h1
    rw [h1, prefixRestrict_zero]
  | succ k ih =>
    cases k with
    | zero =>
      intro hk A B t budget C' h
      simp only [prefixSumsetTimed] at h
      by_cases hemp : A.card = 0 ∨ B.card = 0
      · simp only [hemp, ↓reduceIte] at h
        have h1 := runWithBudget_eq_some_imp h
        simp only [evalProg_bind, evalProg_pure] at h1
        rw [h1]
        rcases hemp with hA | hB
        · have hA0 : A = ∅ := Finset.card_eq_zero.1 hA
          subst hA0; ext x; simp [mem_prefixRestrict_iff]
        · have hB0 : B = ∅ := Finset.card_eq_zero.1 hB
          subst hB0; ext x; simp [mem_prefixRestrict_iff]
      · simp only [hemp, ↓reduceIte] at h
        push Not at hemp
        have hAne : A.Nonempty := Finset.card_pos.1 (Nat.pos_of_ne_zero hemp.1)
        have hBne : B.Nonempty := Finset.card_pos.1 (Nat.pos_of_ne_zero hemp.2)
        obtain ⟨_, _, hrest⟩ := budgetBind_eq_some h
        set minA := blockMinCoord ⟨0, hk⟩ A
        set minB := blockMinCoord ⟨0, hk⟩ B
        set A' := A.filter (fun a ↦ a ⟨0, hk⟩ + minB ≤ t)
        set B' := B.filter (fun b ↦ minA + b ⟨0, hk⟩ ≤ t)
        have hfilt_eq : prefixRestrict d 1 t (A' + B') = prefixRestrict d 1 t (A + B) := by
          ext z
          simp only [mem_prefixRestrict_iff, Finset.mem_add]
          constructor
          · rintro ⟨⟨a, ha, b, hb, rfl⟩, hle⟩
            exact ⟨⟨a, (Finset.mem_filter.1 ha).1, b, (Finset.mem_filter.1 hb).1, rfl⟩, hle⟩
          · rintro ⟨⟨a, ha, b, hb, rfl⟩, hle⟩
            have h0 : a ⟨0, hk⟩ + b ⟨0, hk⟩ ≤ t := hle ⟨0, hk⟩ (by simp)
            have ha' : a ∈ A' := Finset.mem_filter.2 ⟨ha, by
              have := blockMinCoord_le ⟨0, hk⟩ hb; omega⟩
            have hb' : b ∈ B' := Finset.mem_filter.2 ⟨hb, by
              have := blockMinCoord_le ⟨0, hk⟩ ha; omega⟩
            exact ⟨⟨a, ha', b, hb', rfl⟩, hle⟩
        by_cases hemp' : A'.card = 0 ∨ B'.card = 0
        · simp only [hemp', ↓reduceIte] at hrest
          have hC0 : C' = ∅ := (Option.some.inj hrest).symm
          rw [hC0, ← hfilt_eq]
          rcases hemp' with hA' | hB'
          · have : A' = ∅ := Finset.card_eq_zero.1 hA'
            rw [this]; ext x; simp [mem_prefixRestrict_iff]
          · have : B' = ∅ := Finset.card_eq_zero.1 hB'
            rw [this]; ext x; simp [mem_prefixRestrict_iff]
        · simp only [hemp', ↓reduceIte] at hrest
          have hd := doublingLoop_sound _ _ (prefixRestrict d 1 t (A' + B'))
            (fun s b a ha ↦ by
              by_cases hlt : s < A'.card ∨ s < B'.card
              · simp only [hlt, ↓reduceIte] at ha; cases ha
              · simp only [hlt, ↓reduceIte] at ha
                exact branch2Attempt_sound hk A' B' t s
                  (fun X Y b' C'' h'' ↦ ih (Nat.zero_le d) X Y t h'') ha)
            _ 0 hrest
          exact hd.trans hfilt_eq
    | succ k =>
      intro hk A B t budget C' h
      simp only [prefixSumsetTimed] at h
      by_cases hemp : A.card = 0 ∨ B.card = 0
      · simp only [hemp, ↓reduceIte] at h
        have h1 := runWithBudget_eq_some_imp h
        simp only [evalProg_bind, evalProg_pure] at h1
        rw [h1]
        rcases hemp with hA | hB
        · have hA0 : A = ∅ := Finset.card_eq_zero.1 hA
          subst hA0; ext x; simp [mem_prefixRestrict_iff]
        · have hB0 : B = ∅ := Finset.card_eq_zero.1 hB
          subst hB0; ext x; simp [mem_prefixRestrict_iff]
      · simp only [hemp, ↓reduceIte] at h
        set A₀ := if B.card ≤ A.card then A else B
        set B₀ := if B.card ≤ A.card then B else A
        have hadd_eq : A₀ + B₀ = A + B := by
          dsimp only [A₀, B₀]
          split_ifs
          · rfl
          · exact add_comm B A
        have hd := doublingLoop_sound _ _ (prefixRestrict d (k + 2) t (A₀ + B₀))
          (fun s b a ha ↦ by
            split_ifs at ha with hbr
            · cases hrun : (runWithBudget w b
                (rangeReportCapped d (k + 2) hk A₀ B₀ t (B₀.card * s))).1 with
              | none => rw [hrun] at ha; cases ha
              | some opt =>
                rw [hrun] at ha
                have heq : opt = some a := ha
                have hprog := runWithBudget_eq_some_imp hrun
                rw [heq] at hprog
                exact (rangeReportCapped_spec d (k + 2) hk A₀ B₀ t (B₀.card * s)).1 a hprog.symm
            · exact branch2Attempt_sound hk A₀ B₀ t s
                (fun X Y b' C'' h'' ↦ ih (Nat.le_of_succ_le hk) X Y t h'') ha)
          _ 0 h
        rwa [hadd_eq] at hd


/-! ### Main inductive completeness and cost theorem -/

private theorem branch2_budget_algebra {k a b s g₀ : ℕ} {M L : ℝ}
    (hM : 1 ≤ M) (hL : 2 ≤ L) (ha : 1 ≤ a) (hg2 : 2 ≤ g₀) (hga : g₀ ≤ a)
    (hab_g : (a : ℝ) * (b : ℝ) / (g₀ : ℝ) ≤
      2 * (((a : ℝ) * (b : ℝ)) ^ (1 - 1 / (((k + 1 : ℕ) : ℝ) + 1)) *
        (s : ℝ) ^ (1 / (((k + 1 : ℕ) : ℝ) + 1))))
    (hhold_g : (g₀ : ℝ) ^ (1 / ((k : ℝ) + 1)) *
      ((a : ℝ) * (b : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) * (s : ℝ) ^ (1 / ((k : ℝ) + 1)) ≤
      ((a : ℝ) * (b : ℝ)) ^ (1 - 1 / (((k + 1 : ℕ) : ℝ) + 1)) *
        (s : ℝ) ^ (1 / (((k + 1 : ℕ) : ℝ) + 1)))
    (hgaR : (g₀ : ℝ) * (a : ℝ) ≤
      ((a : ℝ) * (b : ℝ)) ^ (1 - 1 / (((k + 1 : ℕ) : ℝ) + 1)) *
        (s : ℝ) ^ (1 / (((k + 1 : ℕ) : ℝ) + 1)))
    (hgbR : (g₀ : ℝ) * (b : ℝ) ≤
      ((a : ℝ) * (b : ℝ)) ^ (1 - 1 / (((k + 1 : ℕ) : ℝ) + 1)) *
        (s : ℝ) ^ (1 / (((k + 1 : ℕ) : ℝ) + 1))) :
    let K := prefixConst k * M * L ^ (2 * k)
    ((a + b + 1 : ℕ) : ℝ) * L + (g₀ : ℝ) + ((a + b + 1 : ℕ) : ℝ) +
      ((g₀ : ℝ) * (g₀ : ℝ) +
      2 * (g₀ : ℝ) * (84 * ((a : ℝ) * (b : ℝ)) / ((g₀ : ℝ) * (g₀ : ℝ)) +
        14 * (a : ℝ) / (g₀ : ℝ) + 1) +
      (K + 2) * (2 * (g₀ : ℝ)) * (2 * (a : ℝ) + (b : ℝ) +
        7 * ((a : ℝ) * (b : ℝ) / (g₀ : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) *
          (s : ℝ) ^ (1 / ((k : ℝ) + 1)))) ≤
      guessBudget k a b M L s := by
  dsimp only
  set R : ℝ := ((a : ℝ) * (b : ℝ)) ^ (1 - 1 / (((k + 1 : ℕ) : ℝ) + 1)) *
    (s : ℝ) ^ (1 / (((k + 1 : ℕ) : ℝ) + 1))
  set K : ℝ := prefixConst k * M * L ^ (2 * k)
  have hL1 : 1 ≤ L := by linarith
  have hLpow1 : 1 ≤ L ^ (2 * k + 1) := one_le_pow₀ hL1
  have hL2k_le : L ^ (2 * k) ≤ L ^ (2 * k + 1) := by
    rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hL1
  have hL1_le : L ≤ L ^ (2 * k + 1) :=
    (pow_one L).symm.le.trans (pow_le_pow_right₀ hL1 (by omega))
  have hgf : 20 * (prefixConst k + 2) + 420 ≤ guessFactor k := guessFactor_ge_branch2 k
  have hRnn : 0 ≤ R := by dsimp only [R]; positivity
  have hR_le_phi : R ≤ prefixPhi (k + 1) a b s := rpow_term_le_prefixPhi (k + 1) a b s
  have hAB1_le_phi : ((a + b + 1 : ℕ) : ℝ) ≤ prefixPhi (k + 1) a b s :=
    add_add_one_le_prefixPhi (k + 1) a b s
  have hA_le_phi : (a : ℝ) ≤ prefixPhi (k + 1) a b s := left_le_prefixPhi (k + 1) a b s
  have hg_le_R : (g₀ : ℝ) ≤ R := by
    have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    nlinarith [Nat.cast_nonneg (α := ℝ) g₀]
  have hg2_le_R : (g₀ : ℝ) * (g₀ : ℝ) ≤ R := by
    have : (g₀ : ℝ) ≤ (a : ℝ) := Nat.cast_le.2 hga
    nlinarith [Nat.cast_nonneg (α := ℝ) g₀]
  have hgpos : (0 : ℝ) < (g₀ : ℝ) := Nat.cast_pos.2 (by omega)
  have hbnd_simp : 2 * (g₀ : ℝ) * (84 * ((a : ℝ) * (b : ℝ)) /
        ((g₀ : ℝ) * (g₀ : ℝ)) + 14 * (a : ℝ) / (g₀ : ℝ) + 1) ≤
      336 * R + 28 * (a : ℝ) + 2 * R := by
    have hrew : 2 * (g₀ : ℝ) * (84 * ((a : ℝ) * (b : ℝ)) /
        ((g₀ : ℝ) * (g₀ : ℝ)) + 14 * (a : ℝ) / (g₀ : ℝ) + 1) =
        168 * ((a : ℝ) * (b : ℝ) / (g₀ : ℝ)) + 28 * (a : ℝ) + 2 * (g₀ : ℝ) := by
      field_simp [hgpos.ne']; ring
    rw [hrew]; linarith
  have hhold_simp : 2 * (g₀ : ℝ) * (2 * (a : ℝ) + (b : ℝ) +
      7 * ((a : ℝ) * (b : ℝ) / (g₀ : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) *
        (s : ℝ) ^ (1 / ((k : ℝ) + 1))) ≤ 20 * R := by
    have hterm3 : (g₀ : ℝ) * (((a : ℝ) * (b : ℝ) / (g₀ : ℝ)) ^
          (1 - 1 / ((k : ℝ) + 1)) * (s : ℝ) ^ (1 / ((k : ℝ) + 1))) =
        (g₀ : ℝ) ^ (1 / ((k : ℝ) + 1)) * ((a : ℝ) * (b : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) *
            (s : ℝ) ^ (1 / ((k : ℝ) + 1)) := by
      rw [Real.div_rpow (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hgpos.le]
      have hgp : (g₀ : ℝ) / (g₀ : ℝ) ^ (1 - 1 / ((k : ℝ) + 1)) =
          (g₀ : ℝ) ^ (1 / ((k : ℝ) + 1)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (g₀ : ℝ)]
        rw [← Real.rpow_sub hgpos]; congr 1; ring
      calc
        _ = ((g₀ : ℝ) / (g₀ : ℝ) ^ (1 - 1 / ((k : ℝ) + 1))) *
            ((a : ℝ) * (b : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) * (s : ℝ) ^ (1 / ((k : ℝ) + 1)) := by ring
        _ = _ := by rw [hgp]
    have hrew : 2 * (g₀ : ℝ) * (2 * (a : ℝ) + (b : ℝ) +
        7 * ((a : ℝ) * (b : ℝ) / (g₀ : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) *
          (s : ℝ) ^ (1 / ((k : ℝ) + 1))) =
        4 * ((g₀ : ℝ) * (a : ℝ)) + 2 * ((g₀ : ℝ) * (b : ℝ)) +
          14 * ((g₀ : ℝ) * (((a : ℝ) * (b : ℝ) / (g₀ : ℝ)) ^
            (1 - 1 / ((k : ℝ) + 1)) * (s : ℝ) ^ (1 / ((k : ℝ) + 1)))) := by ring
    rw [hrew, hterm3]; linarith
  have hK2 : K + 2 ≤ (prefixConst k + 2) * M * L ^ (2 * k + 1) := by
    have h1 : prefixConst k * M * L ^ (2 * k) ≤ prefixConst k * M * L ^ (2 * k + 1) :=
      mul_le_mul_of_nonneg_left hL2k_le
        (mul_nonneg (by linarith [prefixConst_ge_one k]) (by linarith))
    have h2 : (2 : ℝ) ≤ 2 * M * L ^ (2 * k + 1) := by nlinarith
    dsimp only [K]; linarith
  have hKnn : 0 ≤ K + 2 := by
    have := prefixConst_ge_one k; dsimp only [K]; positivity
  have hK2_le : (K + 2) * (2 * (g₀ : ℝ)) * (2 * (a : ℝ) + (b : ℝ) +
      7 * ((a : ℝ) * (b : ℝ) / (g₀ : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) *
        (s : ℝ) ^ (1 / ((k : ℝ) + 1))) ≤
      (20 * (prefixConst k + 2)) * M * L ^ (2 * k + 1) * prefixPhi (k + 1) a b s := by
    calc
      _ = (K + 2) * (2 * (g₀ : ℝ) * (2 * (a : ℝ) + (b : ℝ) +
          7 * ((a : ℝ) * (b : ℝ) / (g₀ : ℝ)) ^ (1 - 1 / ((k : ℝ) + 1)) *
            (s : ℝ) ^ (1 / ((k : ℝ) + 1)))) := by ring
      _ ≤ (K + 2) * (20 * R) := mul_le_mul_of_nonneg_left hhold_simp hKnn
      _ ≤ ((prefixConst k + 2) * M * L ^ (2 * k + 1)) * (20 * R) :=
          mul_le_mul_of_nonneg_right hK2 (by positivity)
      _ = (20 * (prefixConst k + 2)) * M * L ^ (2 * k + 1) * R := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hR_le_phi
          (by have := prefixConst_ge_one k; positivity)
  have hPhi_ge1 := prefixPhi_ge_one (k + 1) a b s
  have hML_ge_L : L ≤ M * L ^ (2 * k + 1) := by nlinarith
  have hML_ge1 : 1 ≤ M * L ^ (2 * k + 1) := by linarith
  have hBp : ((a + b + 1 : ℕ) : ℝ) * L ≤
      prefixPhi (k + 1) a b s * (M * L ^ (2 * k + 1)) :=
    mul_le_mul hAB1_le_phi hML_ge_L (by linarith) (by linarith)
  have hrest_le : ((a + b + 1 : ℕ) : ℝ) * L + (g₀ : ℝ) + ((a + b + 1 : ℕ) : ℝ) +
      (g₀ : ℝ) * (g₀ : ℝ) + (336 * R + 28 * (a : ℝ) + 2 * R) ≤
      420 * M * L ^ (2 * k + 1) * prefixPhi (k + 1) a b s := by
    have hsum1 : ((a + b + 1 : ℕ) : ℝ) * L + (g₀ : ℝ) + ((a + b + 1 : ℕ) : ℝ) +
        (g₀ : ℝ) * (g₀ : ℝ) + (336 * R + 28 * (a : ℝ) + 2 * R) ≤
        (M * L ^ (2 * k + 1) + 370) * prefixPhi (k + 1) a b s := by linarith
    have h370 : M * L ^ (2 * k + 1) + 370 ≤ 420 * M * L ^ (2 * k + 1) := by linarith
    calc
      _ ≤ (M * L ^ (2 * k + 1) + 370) * prefixPhi (k + 1) a b s := hsum1
      _ ≤ (420 * M * L ^ (2 * k + 1)) * prefixPhi (k + 1) a b s :=
          mul_le_mul_of_nonneg_right h370 (by linarith)
      _ = _ := by ring
  have hgf_mul : (20 * (prefixConst k + 2) + 420) * M * L ^ (2 * k + 1) * prefixPhi (k + 1) a b s ≤
      guessBudget k a b M L s := mul_le_guessBudget hgf (by linarith) (by linarith)
  linarith

private theorem branch2Attempt_complete {d k : ℕ} (hk : k < d)
    {convCost : Finset (Fin d → ℕ) → Finset (Fin d → ℕ) → ℕ → ℝ}
    (hconv_nn : ∀ X Y u, 0 ≤ convCost X Y u)
    {M L : ℝ} (hM : 1 ≤ M) (hL : 2 ≤ L)
    (A B : Finset (Fin d → ℕ)) (t s : ℕ)
    (hL_log : ((Nat.log 2 (A.card + B.card + 2) + 2 : ℕ) : ℝ) ≤ L)
    (ha : 1 ≤ A.card) (hb : 1 ≤ B.card) (hs : 1 ≤ s)
    (hCs : (prefixRestrict d (k + 1) t (A + B)).card ≤ s)
    (hbal : (k = 0 ∧ A.card ≤ s ∧ B.card ≤ s) ∨
      (1 ≤ k ∧ B.card ≤ A.card ∧ A.card ^ (k + 1) < B.card * s ^ (k + 1)))
    {recCall : Finset (Fin d → ℕ) → Finset (Fin d → ℕ) → ℝ →
      Option (Finset (Fin d → ℕ)) × ℝ}
    (hrec : ∀ X Y b, X ⊆ A → Y ⊆ B →
      prefixConst k * M * L ^ (2 * k) *
        prefixPhi k X.card Y.card (prefixRestrict d k t (X + Y)).card ≤ b →
      (recCall X Y b).1 = some (prefixRestrict d k t (X + Y)) ∧
      (recCall X Y b).2 ≤ prefixConst k * M * L ^ (2 * k) *
        prefixPhi k X.card Y.card (prefixRestrict d k t (X + Y)).card)
    {budget : ℝ} (hbud : guessBudget k A.card B.card M L s ≤ budget) :
    (branch2Attempt (sumsetWeightOf convCost) recCall k hk A B t s budget).1 =
      some (prefixRestrict d (k + 1) t (A + B)) ∧
    (branch2Attempt (sumsetWeightOf convCost) recCall k hk A B t s budget).2 ≤
      guessBudget k A.card B.card M L s := by
  have hw : ∀ {ι : Type} (op : SumsetOp d ι), 0 ≤ sumsetWeightOf convCost op :=
    fun op ↦ sumsetWeightOf_nonneg hconv_nn op
  have hL1 : 1 ≤ L := by linarith
  have hLpow1 : 1 ≤ L ^ (2 * k + 1) := one_le_pow₀ hL1
  have hL2k_le : L ^ (2 * k) ≤ L ^ (2 * k + 1) := by
    rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hL1
  have hL1_le : L ≤ L ^ (2 * k + 1) := by
    calc
      L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ (2 * k + 1) := pow_le_pow_right₀ hL1 (by omega)
  have hgf : 20 * (prefixConst k + 2) + 420 ≤ guessFactor k := guessFactor_ge_branch2 k
  have hPhi_ge1 := prefixPhi_ge_one (k + 1) A.card B.card s
  unfold branch2Attempt
  by_cases hsm : A.card * B.card ≤ 2 ^ (k + 2) * s
  · simp only [hsm, ↓reduceIte]
    have hcost : costProg (sumsetWeightOf convCost) (do
        let _ ← chargeSteps (d := d) (A.card * B.card + 1)
        pure (prefixRestrict d (k + 1) t (A + B))) ≤
        guessBudget k A.card B.card M L s := by
      simp only [costProg_bind, costProg_chargeSteps, costProg_pure, add_zero]
      have hsp := small_prod_le (k := k) hsm
      have hrp := rpow_term_le_prefixPhi (k + 1) A.card B.card s
      have hphi_le : ((A.card * B.card + 1 : ℕ) : ℝ) ≤ 3 * prefixPhi (k + 1) A.card B.card s := by
        push_cast at hsp hrp ⊢
        linarith
      exact hphi_le.trans (three_mul_prefixPhi_le_guessBudget hM hL)
    have hrun := runWithBudget_of_cost_le hw _ (hcost.trans hbud)
    rw [hrun]
    exact ⟨by simp, hcost⟩
  · simp only [hsm, ↓reduceIte]
    have hbig : 2 ^ (k + 2) * s < A.card * B.card := Nat.lt_of_not_ge hsm
    have hg_all := branch2_g_bounds (k := k) ha hb hs hbig hbal
    dsimp only at hg_all
    set g₀ := ⌊((A.card : ℝ) * (B.card : ℝ) / (s : ℝ)) ^
      (1 / (((k + 1 : ℕ) : ℝ) + 1))⌋₊
    set R := ((A.card : ℝ) * (B.card : ℝ)) ^ (1 - 1 / (((k + 1 : ℕ) : ℝ) + 1)) *
      (s : ℝ) ^ (1 / (((k + 1 : ℕ) : ℝ) + 1))
    obtain ⟨hg2, hga, hab_g, hhold_g, hgaR, hgbR⟩ := hg_all
    have hg_eq : max 1 g₀ = g₀ := max_eq_right (by omega)
    rw [hg_eq]
    obtain ⟨P, hP⟩ := buildCoordPartition_valid d k hk A B t g₀ (by omega)
    set B_part : ℝ := ((A.card + B.card + 1 : ℕ) : ℝ) * L + (g₀ : ℝ)
    set B_mm : ℝ := ((A.card + B.card + 1 : ℕ) : ℝ)
    set K : ℝ := prefixConst k * M * L ^ (2 * k)
    have hK1 : 1 ≤ K := by
      have hc := prefixConst_ge_one k
      have hl := one_le_pow₀ hL1 (n := 2 * k)
      have h1 : 1 ≤ prefixConst k * M := by nlinarith
      nlinarith
    set pairs := (List.finRange P.blocksA.length).flatMap fun i ↦
      (List.finRange P.blocksB.length).map fun j ↦ (i, j)
    set stepB : Fin P.blocksA.length × Fin P.blocksB.length → ℝ := fun ij ↦
      let Ai := P.blocksA[ij.1.val]'ij.1.isLt
      let Bj := P.blocksB[ij.2.val]'ij.2.isLt
      1 + if blockMinCoord ⟨k, hk⟩ Ai + blockMinCoord ⟨k, hk⟩ Bj > t then 0
          else if blockMaxCoord ⟨k, hk⟩ Ai + blockMaxCoord ⟨k, hk⟩ Bj ≤ t then
            K * prefixPhi k Ai.card Bj.card (prefixRestrict d k t (Ai + Bj)).card +
              (((prefixRestrict d k t (Ai + Bj)).card + 1 : ℕ) : ℝ)
          else
            ((Ai.card * Bj.card + 1 : ℕ) : ℝ)
    have hstepB_nn : ∀ ij, 0 ≤ stepB ij := fun ij ↦ by
      dsimp only [stepB]
      split_ifs
      · positivity
      · have := prefixPhi_nonneg k (P.blocksA[ij.1.val]'ij.1.isLt).card
          (P.blocksB[ij.2.val]'ij.2.isLt).card
          (prefixRestrict d k t
            ((P.blocksA[ij.1.val]'ij.1.isLt) + (P.blocksB[ij.2.val]'ij.2.isLt))).card
        positivity
      · positivity
    have hchain := chain_sum_bound P (by omega) hga hCs K hK1
    have htotal_le : B_part + B_mm + (pairs.map stepB).sum ≤
        guessBudget k A.card B.card M L s := by
      have halg := branch2_budget_algebra hM hL ha hg2 hga hab_g hhold_g hgaR hgbR
      dsimp only [B_part, B_mm, K] at halg ⊢
      linarith
    -- Assemble via `budgetBind_complete` and `budgetFold_complete`
    have hfold_nn : 0 ≤ (pairs.map stepB).sum := List.sum_nonneg fun r hr ↦ by
      obtain ⟨ij, _, rfl⟩ := List.mem_map.1 hr; exact hstepB_nn ij
    have hpart_complete : ∀ b, B_part ≤ b →
        (runWithBudget (sumsetWeightOf convCost) b (buildCoordPartition d k hk A B t g₀)).1 =
          some (P.blocksA, P.blocksB) ∧
        (runWithBudget (sumsetWeightOf convCost) b (buildCoordPartition d k hk A B t g₀)).2 ≤
          B_part := by
      intro b hb'
      have hc := buildCoordPartition_cost_le d k hk convCost A B t g₀
      have hc' : costProg (sumsetWeightOf convCost) (buildCoordPartition d k hk A B t g₀) ≤
          B_part := by
        refine hc.trans ?_
        dsimp only [B_part]
        exact add_le_add (mul_le_mul_of_nonneg_left hL_log (Nat.cast_nonneg _)) le_rfl
      rw [runWithBudget_of_cost_le hw _ (hc'.trans hb'), hP]
      exact ⟨rfl, hc'⟩
    have hmm_complete : ∀ b, B_mm ≤ b →
        (runWithBudget (sumsetWeightOf convCost) b
          (chargeSteps (d := d) (A.card + B.card + 1))).1 = some PUnit.unit ∧
        (runWithBudget (sumsetWeightOf convCost) b
          (chargeSteps (d := d) (A.card + B.card + 1))).2 ≤ B_mm := by
      intro b hb'
      have hc : costProg (sumsetWeightOf convCost)
          (chargeSteps (d := d) (A.card + B.card + 1)) ≤ B_mm := by
        simp [B_mm]
      rw [runWithBudget_of_cost_le hw _ (hc.trans hb')]
      exact ⟨by simp, hc⟩
    have hfold_complete : ∀ b, (pairs.map stepB).sum ≤ b →
        (budgetFold (branch2PairStep (sumsetWeightOf convCost) recCall k hk t P.blocksA P.blocksB)
          pairs ∅ b).1 = some (prefixRestrict d (k + 1) t (A + B)) ∧
        (budgetFold (branch2PairStep (sumsetWeightOf convCost) recCall k hk t P.blocksA P.blocksB)
          pairs ∅ b).2 ≤ (pairs.map stepB).sum := by
      intro b hb'
      have hres := budgetFold_complete
        (branch2PairStep (sumsetWeightOf convCost) recCall k hk t P.blocksA P.blocksB)
        (fun acc (ij : Fin P.blocksA.length × Fin P.blocksB.length) ↦
          let Ai := P.blocksA[ij.1.val]'ij.1.isLt
          let Bj := P.blocksB[ij.2.val]'ij.2.isLt
          if blockMinCoord ⟨k, hk⟩ Ai + blockMinCoord ⟨k, hk⟩ Bj > t then acc
          else if blockMaxCoord ⟨k, hk⟩ Ai + blockMaxCoord ⟨k, hk⟩ Bj ≤ t then
            acc ∪ prefixRestrict d k t (Ai + Bj)
          else
            acc ∪ prefixRestrict d (k + 1) t (Ai + Bj))
        stepB hstepB_nn
        (fun acc ij b₁ hb₁ ↦ by
          dsimp only [branch2PairStep, stepB] at hb₁ ⊢
          set Ai := P.blocksA[ij.1.val]'ij.1.isLt
          set Bj := P.blocksB[ij.2.val]'ij.2.isLt
          have hc1 : ∀ r, (1 : ℝ) ≤ r →
              (runWithBudget (sumsetWeightOf convCost) r (chargeSteps (d := d) 1)).1 =
                some PUnit.unit ∧
              (runWithBudget (sumsetWeightOf convCost) r (chargeSteps (d := d) 1)).2 ≤ 1 := by
            intro r hr
            have hc : costProg (sumsetWeightOf convCost) (chargeSteps (d := d) 1) ≤ 1 := by simp
            rw [runWithBudget_of_cost_le hw _ (hc.trans hr)]
            exact ⟨by simp, hc⟩
          by_cases hgt : blockMinCoord ⟨k, hk⟩ Ai + blockMinCoord ⟨k, hk⟩ Bj > t
          · simp only [hgt, ↓reduceIte] at hb₁ ⊢
            exact budgetBind_complete hb₁ hc1 (fun _ _ ↦ ⟨rfl, le_rfl⟩) le_rfl
          · by_cases htot : blockMaxCoord ⟨k, hk⟩ Ai + blockMaxCoord ⟨k, hk⟩ Bj ≤ t
            · simp only [hgt, htot, ↓reduceIte] at hb₁ ⊢
              refine budgetBind_complete hb₁ hc1 (fun rem' hrem' ↦ ?_) (by
                have := prefixPhi_nonneg k Ai.card Bj.card (prefixRestrict d k t (Ai + Bj)).card
                positivity)
              refine budgetBind_complete hrem'
                (fun r hr ↦ hrec Ai Bj r (P.blockA_subset ij.1.isLt) (P.blockB_subset ij.2.isLt) hr)
                (fun r hr ↦ ?_) (Nat.cast_nonneg _)
              have hc : costProg (sumsetWeightOf convCost) (do
                  let _ ← chargeSteps (d := d) ((prefixRestrict d k t (Ai + Bj)).card + 1)
                  pure (acc ∪ prefixRestrict d k t (Ai + Bj))) ≤
                  (((prefixRestrict d k t (Ai + Bj)).card + 1 : ℕ) : ℝ) := by
                simp
              rw [runWithBudget_of_cost_le hw _ (hc.trans hr)]
              exact ⟨by simp, hc⟩
            · simp only [hgt, htot, ↓reduceIte] at hb₁ ⊢
              refine budgetBind_complete hb₁ hc1 (fun rem' hrem' ↦ ?_) (Nat.cast_nonneg _)
              have hc : costProg (sumsetWeightOf convCost) (do
                  let _ ← chargeSteps (d := d) (Ai.card * Bj.card + 1)
                  pure (acc ∪ prefixRestrict d (k + 1) t (Ai + Bj))) ≤
                  ((Ai.card * Bj.card + 1 : ℕ) : ℝ) := by
                simp
              rw [runWithBudget_of_cost_le hw _ (hc.trans hrem')]
              exact ⟨by simp, hc⟩)
        pairs ∅ hb'
      rwa [foldl_union_pairs_eq P] at hres
    have hinner : ∀ b, B_mm + (pairs.map stepB).sum ≤ b →
        (budgetBind b
          (fun b₁ ↦ runWithBudget (sumsetWeightOf convCost) b₁
            (chargeSteps (d := d) (A.card + B.card + 1)))
          (fun _ rem2 ↦
            budgetFold (branch2PairStep (sumsetWeightOf convCost) recCall k hk t
              P.blocksA P.blocksB) pairs ∅ rem2)).1 = some (prefixRestrict d (k + 1) t (A + B)) ∧
        (budgetBind b
          (fun b₁ ↦ runWithBudget (sumsetWeightOf convCost) b₁
            (chargeSteps (d := d) (A.card + B.card + 1)))
          (fun _ rem2 ↦
            budgetFold (branch2PairStep (sumsetWeightOf convCost) recCall k hk t
              P.blocksA P.blocksB) pairs ∅ rem2)).2 ≤ B_mm + (pairs.map stepB).sum :=
      fun b hb' ↦ budgetBind_complete hb' hmm_complete hfold_complete hfold_nn
    have houter := budgetBind_complete
      (f := fun ⟨blocksA, blocksB⟩ rem1 ↦
        budgetBind rem1 (fun b ↦ runWithBudget (sumsetWeightOf convCost) b
            (chargeSteps (d := d) (A.card + B.card + 1)))
          fun _ rem2 ↦
            let pairs' := (List.finRange blocksA.length).flatMap fun i ↦
              (List.finRange blocksB.length).map fun j ↦ (i, j)
            budgetFold (branch2PairStep (sumsetWeightOf convCost) recCall k hk t blocksA blocksB)
              pairs' ∅ rem2)
      (by linarith : B_part + (B_mm + (pairs.map stepB).sum) ≤ budget)
      hpart_complete hinner (add_nonneg (Nat.cast_nonneg _) hfold_nn)
    exact ⟨houter.1, houter.2.trans (by linarith)⟩

private theorem branch1_budget_algebra {k a b s : ℕ} {M L : ℝ}
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hlogA : ((Nat.log 2 (a + 2) + 2 : ℕ) : ℝ) ≤ L)
    (hbr : b * s ^ (k + 2) ≤ a ^ (k + 2)) :
    6 * (((k + 2 : ℕ) : ℝ) + 2) * (2 : ℝ) ^ (k + 2) *
      (((a : ℝ) + (b : ℝ) + 1) * ((Nat.log 2 (a + 2) + 2 : ℕ) : ℝ) ^ (k + 2) +
        ((b * s : ℕ) : ℝ)) ≤
      guessBudget (k + 1) a b M L s := by
  have hLk : ((Nat.log 2 (a + 2) + 2 : ℕ) : ℝ) ^ (k + 2) ≤ L ^ (2 * (k + 1) + 1) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hlogA _).trans (pow_le_pow_right₀ hL (by omega))
  have hbs := branch1_bs_le (k := k + 1) hbr
  have hinner : ((a : ℝ) + (b : ℝ) + 1) * ((Nat.log 2 (a + 2) + 2 : ℕ) : ℝ) ^ (k + 2) +
        ((b * s : ℕ) : ℝ) ≤
      L ^ (2 * (k + 1) + 1) * prefixPhi (k + 2) a b s := by
    have h1 : ((a : ℝ) + (b : ℝ) + 1) * ((Nat.log 2 (a + 2) + 2 : ℕ) : ℝ) ^ (k + 2) ≤
        ((a : ℝ) + (b : ℝ) + 1) * L ^ (2 * (k + 1) + 1) :=
      mul_le_mul_of_nonneg_left hLk (by positivity)
    have h2 : ((b * s : ℕ) : ℝ) ≤ L ^ (2 * (k + 1) + 1) *
        (((a : ℝ) * (b : ℝ)) ^ (1 - 1 / (((k + 2 : ℕ) : ℝ) + 1)) *
          (s : ℝ) ^ (1 / (((k + 2 : ℕ) : ℝ) + 1))) := by
      rw [Nat.cast_mul]
      exact hbs.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hL))
    have heq := mul_add_rpow_eq_mul_prefixPhi (k + 2) a b s (L ^ (2 * (k + 1) + 1))
    push_cast at h1 h2 heq ⊢
    linarith
  have hcoef : 6 * (((k + 2 : ℕ) : ℝ) + 2) * (2 : ℝ) ^ (k + 2) ≤ guessFactor (k + 1) * M := by
    have h1 := guessFactor_ge_range k
    have hgf := guessFactor_pos (k + 1)
    exact h1.trans (le_mul_of_one_le_right (by linarith) hM)
  exact mul_le_guessBudget_of_factor (by positivity) (by positivity) hcoef hinner

/-- Main inductive completeness and cost theorem for `prefixSumsetTimed`
(`thm:prefix-sumset-high-dim`, `main.tex:498-551`): for every `0 ≤ k ≤ d`, whenever `budget` is at
least `prefixConst k * M * L^(2k) * prefixPhi k |A| |B| |C|`, the algorithm computes
`prefixRestrict d k t (A + B)` exactly within that cost bound without knowing `|C|` a priori. -/
theorem prefixSumsetTimed_complete (d : ℕ)
    {convCost : Finset (Fin d → ℕ) → Finset (Fin d → ℕ) → ℕ → ℝ}
    (hconv_nn : ∀ X Y u, 0 ≤ convCost X Y u)
    {M L : ℝ} (hM : 1 ≤ M) (hL : 2 ≤ L)
    (A_root B_root : Finset (Fin d → ℕ)) (t : ℕ)
    (hconv_le : ∀ X Y, (X ⊆ A_root ∧ Y ⊆ B_root ∨ X ⊆ B_root ∧ Y ⊆ A_root) →
      convCost X Y t ≤ M * (((X + Y).card + 1 : ℕ) : ℝ))
    (hL_log : ((Nat.log 2 (A_root.card + B_root.card + 2) + 2 : ℕ) : ℝ) ≤ L) :
    ∀ (k : ℕ) (hk : k ≤ d) (A B : Finset (Fin d → ℕ)),
      (A ⊆ A_root ∧ B ⊆ B_root ∨ A ⊆ B_root ∧ B ⊆ A_root) →
      ∀ {budget : ℝ},
      prefixConst k * M * L ^ (2 * k) *
        prefixPhi k A.card B.card (prefixRestrict d k t (A + B)).card ≤ budget →
      (prefixSumsetTimed d (sumsetWeightOf convCost) M L k hk A B t budget).1 =
        some (prefixRestrict d k t (A + B)) ∧
      (prefixSumsetTimed d (sumsetWeightOf convCost) M L k hk A B t budget).2 ≤
        prefixConst k * M * L ^ (2 * k) *
          prefixPhi k A.card B.card (prefixRestrict d k t (A + B)).card := by
  have hw : ∀ {ι : Type} (op : SumsetOp d ι), 0 ≤ sumsetWeightOf convCost op :=
    fun op ↦ sumsetWeightOf_nonneg hconv_nn op
  have hL1 : 1 ≤ L := by linarith
  have hlog_sub : ∀ A B : Finset (Fin d → ℕ),
      (A ⊆ A_root ∧ B ⊆ B_root ∨ A ⊆ B_root ∧ B ⊆ A_root) →
      ((Nat.log 2 (A.card + B.card + 2) + 2 : ℕ) : ℝ) ≤ L := by
    intro A B hsub
    have hcard : A.card + B.card ≤ A_root.card + B_root.card := by
      rcases hsub with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Nat.add_le_add (Finset.card_le_card h1) (Finset.card_le_card h2)
      · have := Nat.add_le_add (Finset.card_le_card h1) (Finset.card_le_card h2); omega
    have hmono : Nat.log 2 (A.card + B.card + 2) + 2 ≤
        Nat.log 2 (A_root.card + B_root.card + 2) + 2 :=
      Nat.add_le_add_right (Nat.log_mono_right (by omega)) 2
    exact (Nat.cast_le.2 hmono).trans hL_log
  intro k
  induction k with
  | zero =>
    intro hk A B hsub budget hbud
    simp only [prefixSumsetTimed, prefixConst_zero, mul_zero, pow_zero, one_mul, mul_one] at hbud ⊢
    have hcost : costProg (sumsetWeightOf convCost) (sumsetQuery A B t) ≤
        M * prefixPhi 0 A.card B.card (prefixRestrict d 0 t (A + B)).card := by
      simp only [costProg_sumsetQuery, prefixRestrict_zero]
      exact (hconv_le A B hsub).trans
        (mul_le_mul_of_nonneg_left (add_one_le_prefixPhi_zero A.card B.card (A + B).card)
          (by linarith))
    rw [runWithBudget_of_cost_le hw _ (hcost.trans hbud)]
    exact ⟨by simp [prefixRestrict_zero], hcost⟩
  | succ k ih =>
    cases k with
    | zero =>
      intro hk A B hsub budget hbud
      simp only [prefixSumsetTimed]
      have hpc1 : prefixConst 1 = 5 * guessFactor 0 := rfl
      have hgf0 := guessFactor_pos 0
      have hPhi_ge1 := prefixPhi_ge_one 1 A.card B.card (prefixRestrict d 1 t (A + B)).card
      by_cases hemp : A.card = 0 ∨ B.card = 0
      · simp only [hemp, ↓reduceIte]
        have hC0 : prefixRestrict d 1 t (A + B) = ∅ := by
          rcases hemp with hA | hB
          · have : A = ∅ := Finset.card_eq_zero.1 hA
            subst this; ext x; simp [mem_prefixRestrict_iff]
          · have : B = ∅ := Finset.card_eq_zero.1 hB
            subst this; ext x; simp [mem_prefixRestrict_iff]
        have hcost : costProg (sumsetWeightOf convCost) (do
            let _ ← chargeSteps (d := d) 1
            pure (∅ : Finset (Fin d → ℕ))) ≤
            prefixConst 1 * M * L ^ (2 * 1) *
              prefixPhi 1 A.card B.card (prefixRestrict d 1 t (A + B)).card := by
          simp only [costProg_bind, costProg_chargeSteps, costProg_pure, add_zero, Nat.cast_one]
          have h1 : 1 ≤ prefixConst 1 * M * L ^ (2 * 1) := by
            have := prefixConst_ge_one 1
            have := one_le_pow₀ hL1 (n := 2 * 1)
            have : 1 ≤ prefixConst 1 * M := by nlinarith
            nlinarith
          nlinarith
        rw [runWithBudget_of_cost_le hw _ (hcost.trans hbud)]
        exact ⟨by simp [hC0], hcost⟩
      · simp only [hemp, ↓reduceIte]
        push Not at hemp
        have hAne : A.Nonempty := Finset.card_pos.1 (Nat.pos_of_ne_zero hemp.1)
        have hBne : B.Nonempty := Finset.card_pos.1 (Nat.pos_of_ne_zero hemp.2)
        set minA := blockMinCoord ⟨0, hk⟩ A
        set minB := blockMinCoord ⟨0, hk⟩ B
        set A' := A.filter (fun a ↦ a ⟨0, hk⟩ + minB ≤ t)
        set B' := B.filter (fun b ↦ minA + b ⟨0, hk⟩ ≤ t)
        have hA'_sub : A' ⊆ A := Finset.filter_subset _ A
        have hB'_sub : B' ⊆ B := Finset.filter_subset _ B
        have hfilt_eq : prefixRestrict d 1 t (A' + B') = prefixRestrict d 1 t (A + B) := by
          ext z
          simp only [mem_prefixRestrict_iff, Finset.mem_add]
          constructor
          · rintro ⟨⟨a, ha, b, hb, rfl⟩, hle⟩
            exact ⟨⟨a, hA'_sub ha, b, hB'_sub hb, rfl⟩, hle⟩
          · rintro ⟨⟨a, ha, b, hb, rfl⟩, hle⟩
            have h0 : a ⟨0, hk⟩ + b ⟨0, hk⟩ ≤ t := hle ⟨0, hk⟩ (by simp)
            have ha' : a ∈ A' := Finset.mem_filter.2 ⟨ha, by
              have := blockMinCoord_le ⟨0, hk⟩ hb; omega⟩
            have hb' : b ∈ B' := Finset.mem_filter.2 ⟨hb, by
              have := blockMinCoord_le ⟨0, hk⟩ ha; omega⟩
            exact ⟨⟨a, ha', b, hb', rfl⟩, hle⟩
        have hB1 : ((2 * (A.card + B.card + 1) : ℕ) : ℝ) ≤
            guessFactor 0 * M * L ^ 2 *
              prefixPhi 1 A.card B.card (prefixRestrict d 1 t (A + B)).card := by
          have h1 : ((2 * (A.card + B.card + 1) : ℕ) : ℝ) ≤
              2 * prefixPhi 1 A.card B.card (prefixRestrict d 1 t (A + B)).card := by
            have hle := add_add_one_le_prefixPhi 1 A.card B.card (prefixRestrict d 1 t (A + B)).card
            rw [Nat.cast_mul, Nat.cast_ofNat]
            linarith
          have hgf2 : (2 : ℝ) ≤ guessFactor 0 * M * L ^ 2 := by
            have h2 : (2 : ℝ) ≤ L ^ 2 := by nlinarith
            have h3 : (1 : ℝ) ≤ guessFactor 0 * M := by nlinarith
            nlinarith
          nlinarith
        have hfilt_step : ∀ b, ((2 * (A.card + B.card + 1) : ℕ) : ℝ) ≤ b →
            (runWithBudget (sumsetWeightOf convCost) b
              (chargeSteps (d := d) (2 * (A.card + B.card + 1)))).1 = some PUnit.unit ∧
            (runWithBudget (sumsetWeightOf convCost) b
              (chargeSteps (d := d) (2 * (A.card + B.card + 1)))).2 ≤
              ((2 * (A.card + B.card + 1) : ℕ) : ℝ) := by
          intro b hb'
          have hc : costProg (sumsetWeightOf convCost)
              (chargeSteps (d := d) (2 * (A.card + B.card + 1))) ≤
              ((2 * (A.card + B.card + 1) : ℕ) : ℝ) := by simp
          rw [runWithBudget_of_cost_le hw _ (hc.trans hb')]
          exact ⟨by simp, hc⟩
        by_cases hemp' : A'.card = 0 ∨ B'.card = 0
        · have hC0 : prefixRestrict d 1 t (A + B) = ∅ := by
            rw [← hfilt_eq]
            rcases hemp' with hA' | hB'
            · have : A' = ∅ := Finset.card_eq_zero.1 hA'
              rw [this]; ext x; simp [mem_prefixRestrict_iff]
            · have : B' = ∅ := Finset.card_eq_zero.1 hB'
              rw [this]; ext x; simp [mem_prefixRestrict_iff]
          have hbound : ((2 * (A.card + B.card + 1) : ℕ) : ℝ) + 0 ≤
              prefixConst 1 * M * L ^ (2 * 1) *
                prefixPhi 1 A.card B.card (prefixRestrict d 1 t (A + B)).card := by
            rw [hpc1, mul_one]
            have : 0 ≤ guessFactor 0 * M * L ^ 2 *
              prefixPhi 1 A.card B.card (prefixRestrict d 1 t (A + B)).card := by positivity
            linarith
          simp only [hemp', ↓reduceIte]
          have hres := budgetBind_complete (f := fun _ _ ↦ (some (∅ : Finset (Fin d → ℕ)), (0 : ℝ)))
            (hbound.trans hbud) hfilt_step (fun _ _ ↦ ⟨rfl, le_rfl⟩) le_rfl
          exact ⟨by rw [hC0]; exact hres.1, hres.2.trans hbound⟩
        · push Not at hemp'
          have hA'pos : 1 ≤ A'.card := Nat.pos_of_ne_zero hemp'.1
          have hB'pos : 1 ≤ B'.card := Nat.pos_of_ne_zero hemp'.2
          have hA'_le_C : A'.card ≤ (prefixRestrict d 1 t (A + B)).card := by
            obtain ⟨b₀, hb₀, hb₀_eq⟩ := exists_eq_blockMinCoord ⟨0, hk⟩ hBne
            have himg : A'.image (· + b₀) ⊆ prefixRestrict d 1 t (A + B) := by
              intro z hz
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
              obtain ⟨haA, hale⟩ := Finset.mem_filter.1 ha
              refine mem_prefixRestrict_iff.2 ⟨Finset.add_mem_add haA hb₀, fun r hr ↦ ?_⟩
              have hr0 : r = ⟨0, hk⟩ := Fin.ext (by simp; omega)
              rw [hr0]; simp only [Pi.add_apply]; dsimp only [minB] at hale; omega
            calc
              A'.card = (A'.image (· + b₀)).card :=
                (Finset.card_image_of_injective _ fun _ _ h ↦ add_right_cancel h).symm
              _ ≤ (prefixRestrict d 1 t (A + B)).card := Finset.card_le_card himg
          have hB'_le_C : B'.card ≤ (prefixRestrict d 1 t (A + B)).card := by
            obtain ⟨a₀, ha₀, ha₀_eq⟩ := exists_eq_blockMinCoord ⟨0, hk⟩ hAne
            have himg : B'.image (a₀ + ·) ⊆ prefixRestrict d 1 t (A + B) := by
              intro z hz
              obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hz
              obtain ⟨hbB, hble⟩ := Finset.mem_filter.1 hb
              refine mem_prefixRestrict_iff.2 ⟨Finset.add_mem_add ha₀ hbB, fun r hr ↦ ?_⟩
              have hr0 : r = ⟨0, hk⟩ := Fin.ext (by simp; omega)
              rw [hr0]; simp only [Pi.add_apply]; dsimp only [minA] at hble; omega
            calc
              B'.card = (B'.image (a₀ + ·)).card :=
                (Finset.card_image_of_injective _ fun _ _ h ↦ add_left_cancel h).symm
              _ ≤ (prefixRestrict d 1 t (A + B)).card := Finset.card_le_card himg
          set Ccard := (prefixRestrict d 1 t (A + B)).card
          have hCpos : 1 ≤ Ccard := hA'pos.trans hA'_le_C
          set ℓstar := Nat.clog 2 Ccard + 1
          have hC_le_prod : Ccard ≤ A'.card * B'.card := by
            rw [show Ccard = (prefixRestrict d 1 t (A' + B')).card from
              congrArg Finset.card hfilt_eq.symm]
            exact (Finset.card_le_card (prefixRestrict_subset d 1 t _)).trans Finset.card_add_le
          have hfuel : ℓstar - 0 < Nat.clog 2 (A'.card * B'.card) + 2 := by
            have := Nat.clog_mono_right 2 hC_le_prod; omega
          have htg := doublingGuess_target Ccard
          have hCne0 : Ccard ≠ 0 := by omega
          simp only [hCne0, ↓reduceIte] at htg
          have hsub' : A' ⊆ A_root ∧ B' ⊆ B_root ∨ A' ⊆ B_root ∧ B' ⊆ A_root := by
            rcases hsub with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨hA'_sub.trans h1, hB'_sub.trans h2⟩
            · exact Or.inr ⟨hA'_sub.trans h1, hB'_sub.trans h2⟩
          have hsum_le : ∑ i ∈ Finset.Icc 0 ℓstar,
              guessBudget 0 A'.card B'.card M L (doublingGuess i) ≤
              4 * guessFactor 0 * M * L ^ 2 * prefixPhi 1 A.card B.card Ccard := by
            have hterm : ∀ i ∈ Finset.Icc 0 ℓstar,
                guessBudget 0 A'.card B'.card M L (doublingGuess i) ≤
                  2 * guessFactor 0 * M * L * prefixPhi 1 A.card B.card Ccard := by
              intro i hi
              have hi_le : doublingGuess i ≤ 2 * Ccard :=
                (doublingGuess_mono (Finset.mem_Icc.1 hi).2).trans htg.2
              have hphi : prefixPhi 1 A'.card B'.card (doublingGuess i) ≤
                  2 * prefixPhi 1 A.card B.card Ccard :=
                (prefixPhi_mono (Finset.card_le_card hA'_sub) (Finset.card_le_card hB'_sub)
                  hi_le).trans (prefixPhi_mul_two_le 1 A.card B.card Ccard)
              have hgb := guessBudget_le_mul_of_phi (k := 0) (M := M) (L := L) (by linarith)
                (by linarith) hphi
              simp only [mul_zero, zero_add, pow_one] at hgb
              linarith
            have hcard_Icc : ((Finset.Icc 0 ℓstar).card : ℝ) ≤ 2 * L := by
              have h1 : (Finset.Icc 0 ℓstar).card = ℓstar + 1 := by simp
              rw [h1]
              have h2 : ℓstar + 1 ≤ Nat.clog 2 (A'.card * B'.card) + 2 := by
                have := Nat.clog_mono_right 2 hC_le_prod; omega
              have h3 := clog_prod_add_two_le A'.card B'.card
              have h4 : ((Nat.log 2 (A'.card + B'.card + 2) + 2 : ℕ) : ℝ) ≤ L :=
                hlog_sub A' B' hsub'
              have h5 : ((ℓstar + 1 : ℕ) : ℝ) ≤
                  2 * ((Nat.log 2 (A'.card + B'.card + 2) + 2 : ℕ) : ℝ) := by
                exact_mod_cast (h2.trans h3)
              linarith
            calc
              ∑ i ∈ Finset.Icc 0 ℓstar, guessBudget 0 A'.card B'.card M L (doublingGuess i)
                ≤ ∑ _ ∈ Finset.Icc 0 ℓstar,
                    (2 * guessFactor 0 * M * L * prefixPhi 1 A.card B.card Ccard) :=
                  Finset.sum_le_sum hterm
              _ = ((Finset.Icc 0 ℓstar).card : ℝ) *
                    (2 * guessFactor 0 * M * L * prefixPhi 1 A.card B.card Ccard) := by simp
              _ ≤ (2 * L) * (2 * guessFactor 0 * M * L * prefixPhi 1 A.card B.card Ccard) :=
                  mul_le_mul_of_nonneg_right hcard_Icc (by positivity)
              _ = 4 * guessFactor 0 * M * L ^ 2 * prefixPhi 1 A.card B.card Ccard := by ring
          have htot_le : ((2 * (A.card + B.card + 1) : ℕ) : ℝ) +
              ∑ i ∈ Finset.Icc 0 ℓstar, guessBudget 0 A'.card B'.card M L (doublingGuess i) ≤
              prefixConst 1 * M * L ^ (2 * 1) * prefixPhi 1 A.card B.card Ccard := by
            rw [hpc1, mul_one]; linarith
          have hnotemp : ¬(A'.card = 0 ∨ B'.card = 0) := by omega
          simp only [hnotemp, ↓reduceIte]
          set stepFn1 : ℕ → ℝ → Option (Finset (Fin d → ℕ)) × ℝ :=
            fun s b₁ ↦ if s < A'.card ∨ s < B'.card then (none, 0)
              else branch2Attempt (sumsetWeightOf convCost)
                (fun X Y r ↦ prefixSumsetTimed d (sumsetWeightOf convCost) M L 0
                  (Nat.zero_le d) X Y t r) 0 hk A' B' t s b₁
          have hloop : ∀ b, (∑ i ∈ Finset.Icc 0 ℓstar,
              guessBudget 0 A'.card B'.card M L (doublingGuess i)) ≤ b →
              (doublingLoop stepFn1 (fun s ↦ guessBudget 0 A'.card B'.card M L s)
                (Nat.clog 2 (A'.card * B'.card) + 2) 0 b).1 = some (prefixRestrict d 1 t (A + B)) ∧
              (doublingLoop stepFn1 (fun s ↦ guessBudget 0 A'.card B'.card M L s)
                (Nat.clog 2 (A'.card * B'.card) + 2) 0 b).2 ≤
                ∑ i ∈ Finset.Icc 0 ℓstar, guessBudget 0 A'.card B'.card M L (doublingGuess i) := by
            intro b hb'
            rw [← hfilt_eq]
            refine doublingLoop_complete stepFn1 _ (prefixRestrict d 1 t (A' + B'))
              (fun s ↦ guessBudget_nonneg (by linarith) (by linarith) s)
              (fun s b₁ hb₁ ↦ by
                dsimp only [stepFn1]
                by_cases hlt : s < A'.card ∨ s < B'.card
                · simp only [hlt, ↓reduceIte]; exact ⟨le_rfl, hb₁⟩
                · simp only [hlt, ↓reduceIte]
                  exact branch2Attempt_cost_le hw
                    (fun X Y r hr ↦ prefixSumsetTimed_cost_le_budget d hw (by linarith)
                      (by linarith) 0 (Nat.zero_le d) X Y t hr) 0 hk A' B' t s hb₁)
              (fun s b₁ a ha ↦ by
                dsimp only [stepFn1] at ha
                by_cases hlt : s < A'.card ∨ s < B'.card
                · simp only [hlt, ↓reduceIte] at ha; cases ha
                · simp only [hlt, ↓reduceIte] at ha
                  exact branch2Attempt_sound hk A' B' t s
                    (fun X Y r C'' h'' ↦ prefixSumsetTimed_sound d (sumsetWeightOf convCost) M L
                      0 (Nat.zero_le d) X Y t h'') ha)
              (Nat.clog 2 (A'.card * B'.card) + 2) 0 ℓstar (Nat.zero_le _) hfuel
              (fun b₁ hb₁ ↦ by
                have hgeA : A'.card ≤ doublingGuess ℓstar := hA'_le_C.trans htg.1
                have hgeB : B'.card ≤ doublingGuess ℓstar := hB'_le_C.trans htg.1
                have hnotlt : ¬(doublingGuess ℓstar < A'.card ∨ doublingGuess ℓstar < B'.card) := by
                  omega
                dsimp only [stepFn1]
                simp only [hnotlt, ↓reduceIte]
                exact branch2Attempt_complete hk hconv_nn hM hL A' B' t (doublingGuess ℓstar)
                  (hlog_sub A' B' hsub') hA'pos hB'pos (hA'pos.trans hgeA)
                  (by rw [hfilt_eq]; exact htg.1) (Or.inl ⟨rfl, hgeA, hgeB⟩)
                  (fun X Y r hXA hYB hr ↦ ih (Nat.zero_le d) X Y
                    (by rcases hsub' with ⟨h1, h2⟩ | ⟨h1, h2⟩
                        · exact Or.inl ⟨hXA.trans h1, hYB.trans h2⟩
                        · exact Or.inr ⟨hXA.trans h1, hYB.trans h2⟩) hr)
                  hb₁)
              hb'
          have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 0 ℓstar,
              guessBudget 0 A'.card B'.card M L (doublingGuess i) :=
            Finset.sum_nonneg fun i _ ↦ guessBudget_nonneg (by linarith) (by linarith) _
          have hres := budgetBind_complete
            (f := fun _ rem ↦ doublingLoop stepFn1 (fun s ↦ guessBudget 0 A'.card B'.card M L s)
              (Nat.clog 2 (A'.card * B'.card) + 2) 0 rem)
            (htot_le.trans hbud) hfilt_step hloop hsum_nn
          exact ⟨hres.1, hres.2.trans htot_le⟩
    | succ k =>
      intro hk A B hsub budget hbud
      simp only [prefixSumsetTimed]
      have hpc : prefixConst (k + 2) = 5 * guessFactor (k + 1) := rfl
      have hgf := guessFactor_pos (k + 1)
      have hPhi_ge1 := prefixPhi_ge_one (k + 2) A.card B.card
        (prefixRestrict d (k + 2) t (A + B)).card
      by_cases hemp : A.card = 0 ∨ B.card = 0
      · simp only [hemp, ↓reduceIte]
        have hC0 : prefixRestrict d (k + 2) t (A + B) = ∅ := by
          rcases hemp with hA | hB
          · have : A = ∅ := Finset.card_eq_zero.1 hA
            subst this; ext x; simp [mem_prefixRestrict_iff]
          · have : B = ∅ := Finset.card_eq_zero.1 hB
            subst this; ext x; simp [mem_prefixRestrict_iff]
        have hcost : costProg (sumsetWeightOf convCost) (do
            let _ ← chargeSteps (d := d) 1
            pure (∅ : Finset (Fin d → ℕ))) ≤
            prefixConst (k + 2) * M * L ^ (2 * (k + 2)) *
              prefixPhi (k + 2) A.card B.card (prefixRestrict d (k + 2) t (A + B)).card := by
          simp only [costProg_bind, costProg_chargeSteps, costProg_pure, add_zero, Nat.cast_one]
          have h1 : 1 ≤ prefixConst (k + 2) * M * L ^ (2 * (k + 2)) := by
            have := prefixConst_ge_one (k + 2)
            have := one_le_pow₀ hL1 (n := 2 * (k + 2))
            have : 1 ≤ prefixConst (k + 2) * M := by nlinarith
            nlinarith
          nlinarith
        rw [runWithBudget_of_cost_le hw _ (hcost.trans hbud)]
        exact ⟨by simp [hC0], hcost⟩
      · simp only [hemp, ↓reduceIte]
        push Not at hemp
        set A₀ := if B.card ≤ A.card then A else B
        set B₀ := if B.card ≤ A.card then B else A
        have hB₀_le_A₀ : B₀.card ≤ A₀.card := by
          dsimp only [A₀, B₀]; split_ifs <;> omega
        have hA₀_pos : 1 ≤ A₀.card := by
          dsimp only [A₀]; split_ifs <;> exact Nat.pos_of_ne_zero (by tauto)
        have hB₀_pos : 1 ≤ B₀.card := by
          dsimp only [B₀]; split_ifs <;> exact Nat.pos_of_ne_zero (by tauto)
        have hadd_eq : A₀ + B₀ = A + B := by
          dsimp only [A₀, B₀]; split_ifs
          · rfl
          · exact add_comm B A
        have hphi_eq : ∀ s, prefixPhi (k + 2) A₀.card B₀.card s =
            prefixPhi (k + 2) A.card B.card s := by
          intro s; dsimp only [A₀, B₀]; split_ifs
          · rfl
          · exact prefixPhi_comm (k + 2) B.card A.card s
        have hsub₀ : A₀ ⊆ A_root ∧ B₀ ⊆ B_root ∨ A₀ ⊆ B_root ∧ B₀ ⊆ A_root := by
          dsimp only [A₀, B₀]; split_ifs
          · exact hsub
          · exact hsub.symm.imp And.symm And.symm
        set Ccard := (prefixRestrict d (k + 2) t (A + B)).card
        set ℓstar := if Ccard = 0 then 0 else Nat.clog 2 Ccard + 1
        have hC_le_prod : Ccard ≤ A₀.card * B₀.card := by
          dsimp only [Ccard]
          rw [← hadd_eq]
          exact (Finset.card_le_card (prefixRestrict_subset d (k + 2) t _)).trans Finset.card_add_le
        have hfuel : ℓstar - 0 < Nat.clog 2 (A₀.card * B₀.card) + 2 := by
          dsimp only [ℓstar]
          split_ifs
          · omega
          · have := Nat.clog_mono_right 2 hC_le_prod; omega
        have htg := doublingGuess_target Ccard
        have hsum_le : ∑ i ∈ Finset.Icc 0 ℓstar,
            guessBudget (k + 1) A₀.card B₀.card M L (doublingGuess i) ≤
            prefixConst (k + 2) * M * L ^ (2 * (k + 2)) *
              prefixPhi (k + 2) A.card B.card Ccard := by
          have hterm : ∀ i ∈ Finset.Icc 0 ℓstar,
              guessBudget (k + 1) A₀.card B₀.card M L (doublingGuess i) ≤
                2 * guessFactor (k + 1) * M * L ^ (2 * (k + 1) + 1) *
                  prefixPhi (k + 2) A.card B.card Ccard := by
            intro i hi
            have hi_le : doublingGuess i ≤ 2 * Ccard :=
              (doublingGuess_mono (Finset.mem_Icc.1 hi).2).trans htg.2
            have hphi : prefixPhi (k + 2) A₀.card B₀.card (doublingGuess i) ≤
                2 * prefixPhi (k + 2) A.card B.card Ccard := by
              rw [hphi_eq]
              exact (prefixPhi_mono le_rfl le_rfl hi_le).trans
                (prefixPhi_mul_two_le (k + 2) A.card B.card Ccard)
            have hgb := guessBudget_le_mul_of_phi (k := k + 1) (M := M) (L := L) (by linarith)
              (by linarith) hphi
            linarith
          have hcard_Icc : ((Finset.Icc 0 ℓstar).card : ℝ) ≤ 2 * L := by
            have h1 : (Finset.Icc 0 ℓstar).card = ℓstar + 1 := by simp
            rw [h1]
            have h2 : ℓstar + 1 ≤ Nat.clog 2 (A₀.card * B₀.card) + 2 := by omega
            have h3 := clog_prod_add_two_le A₀.card B₀.card
            have h4 : ((Nat.log 2 (A₀.card + B₀.card + 2) + 2 : ℕ) : ℝ) ≤ L := hlog_sub A₀ B₀ hsub₀
            have h5 : ((ℓstar + 1 : ℕ) : ℝ) ≤
                2 * ((Nat.log 2 (A₀.card + B₀.card + 2) + 2 : ℕ) : ℝ) := by
              exact_mod_cast (h2.trans h3)
            linarith
          calc
            ∑ i ∈ Finset.Icc 0 ℓstar, guessBudget (k + 1) A₀.card B₀.card M L (doublingGuess i)
              ≤ ∑ _ ∈ Finset.Icc 0 ℓstar,
                  (2 * guessFactor (k + 1) * M * L ^ (2 * (k + 1) + 1) *
                    prefixPhi (k + 2) A.card B.card Ccard) := Finset.sum_le_sum hterm
            _ = ((Finset.Icc 0 ℓstar).card : ℝ) *
                  (2 * guessFactor (k + 1) * M * L ^ (2 * (k + 1) + 1) *
                    prefixPhi (k + 2) A.card B.card Ccard) := by simp
            _ ≤ (2 * L) * (2 * guessFactor (k + 1) * M * L ^ (2 * (k + 1) + 1) *
                  prefixPhi (k + 2) A.card B.card Ccard) :=
                mul_le_mul_of_nonneg_right hcard_Icc (by positivity)
            _ = 4 * guessFactor (k + 1) * M * L ^ (2 * (k + 2)) *
                  prefixPhi (k + 2) A.card B.card Ccard := by
                have hpow : L * L ^ (2 * (k + 1) + 1) = L ^ (2 * (k + 2)) := by
                  rw [← pow_succ']; congr 1
                calc
                  (2 * L) * (2 * guessFactor (k + 1) * M * L ^ (2 * (k + 1) + 1) *
                      prefixPhi (k + 2) A.card B.card Ccard)
                    = 4 * guessFactor (k + 1) * M * (L * L ^ (2 * (k + 1) + 1)) *
                      prefixPhi (k + 2) A.card B.card Ccard := by ring
                  _ = _ := by rw [hpow]
            _ ≤ prefixConst (k + 2) * M * L ^ (2 * (k + 2)) *
                  prefixPhi (k + 2) A.card B.card Ccard := by
                rw [hpc]
                have hnn : 0 ≤ guessFactor (k + 1) * M * L ^ (2 * (k + 2)) *
                    prefixPhi (k + 2) A.card B.card Ccard := by positivity
                linarith
        set stepFn2 : ℕ → ℝ → Option (Finset (Fin d → ℕ)) × ℝ :=
          fun s b₁ ↦
            if B₀.card * s ^ (k + 2) ≤ A₀.card ^ (k + 2) then
              let r := runWithBudget (sumsetWeightOf convCost) b₁
                (rangeReportCapped d (k + 2) hk A₀ B₀ t (B₀.card * s))
              (r.1.join, r.2)
            else
              branch2Attempt (sumsetWeightOf convCost)
                (fun X Y r ↦ prefixSumsetTimed d (sumsetWeightOf convCost) M L (k + 1)
                  (Nat.le_of_succ_le hk) X Y t r)
                (k + 1) hk A₀ B₀ t s b₁
        have hres := doublingLoop_complete stepFn2
          (fun s ↦ guessBudget (k + 1) A₀.card B₀.card M L s)
          (prefixRestrict d (k + 2) t (A₀ + B₀))
          (fun s ↦ guessBudget_nonneg (by linarith) (by linarith) s)
          (fun s b₁ hb₁ ↦ by
            dsimp only [stepFn2]
            by_cases hbr : B₀.card * s ^ (k + 2) ≤ A₀.card ^ (k + 2)
            · simp only [hbr, ↓reduceIte]
              exact runWithBudget_snd_le hw _ hb₁
            · simp only [hbr, ↓reduceIte]
              exact branch2Attempt_cost_le hw
                (fun X Y r hr ↦ prefixSumsetTimed_cost_le_budget d hw (by linarith) (by linarith)
                  (k + 1) (Nat.le_of_succ_le hk) X Y t hr) (k + 1) hk A₀ B₀ t s hb₁)
          (fun s b₁ a ha ↦ by
            dsimp only [stepFn2] at ha
            by_cases hbr : B₀.card * s ^ (k + 2) ≤ A₀.card ^ (k + 2)
            · simp only [hbr, ↓reduceIte] at ha
              cases hrun : (runWithBudget (sumsetWeightOf convCost) b₁
                (rangeReportCapped d (k + 2) hk A₀ B₀ t (B₀.card * s))).1 with
              | none => rw [hrun] at ha; cases ha
              | some opt =>
                rw [hrun] at ha
                have heq : opt = some a := ha
                have hprog := runWithBudget_eq_some_imp hrun
                rw [heq] at hprog
                exact (rangeReportCapped_spec d (k + 2) hk A₀ B₀ t (B₀.card * s)).1 a hprog.symm
            · simp only [hbr, ↓reduceIte] at ha
              exact branch2Attempt_sound hk A₀ B₀ t s
                (fun X Y r C'' h'' ↦ prefixSumsetTimed_sound d (sumsetWeightOf convCost) M L
                  (k + 1) (Nat.le_of_succ_le hk) X Y t h'') ha)
          (Nat.clog 2 (A₀.card * B₀.card) + 2) 0 ℓstar (Nat.zero_le _) hfuel
          (fun b₁ hb₁ ↦ by
            set sstar := doublingGuess ℓstar
            have hCs : (prefixRestrict d (k + 2) t (A₀ + B₀)).card ≤ sstar := by
              rw [hadd_eq]; exact htg.1
            dsimp only [stepFn2]
            by_cases hbr : B₀.card * sstar ^ (k + 2) ≤ A₀.card ^ (k + 2)
            · simp only [hbr, ↓reduceIte]
              have hrc_cost := rangeReportCapped_cost_le d (k + 2) hk convCost A₀ B₀ t
                (B₀.card * sstar)
              have hlogA : ((Nat.log 2 (A₀.card + 2) + 2 : ℕ) : ℝ) ≤ L := by
                have h1 : Nat.log 2 (A₀.card + 2) + 2 ≤ Nat.log 2 (A₀.card + B₀.card + 2) + 2 :=
                  Nat.add_le_add_right (Nat.log_mono_right (by omega)) 2
                exact (Nat.cast_le.2 h1).trans (hlog_sub A₀ B₀ hsub₀)
              have hrc_le : costProg (sumsetWeightOf convCost)
                  (rangeReportCapped d (k + 2) hk A₀ B₀ t (B₀.card * sstar)) ≤
                  guessBudget (k + 1) A₀.card B₀.card M L sstar :=
                hrc_cost.trans (branch1_budget_algebra hM hL1 hlogA hbr)
              rw [runWithBudget_of_cost_le hw _ (hrc_le.trans hb₁)]
              have hspec := (rangeReportCapped_spec d (k + 2) hk A₀ B₀ t (B₀.card * sstar)).2
                (Nat.mul_le_mul_left B₀.card hCs)
              rw [hspec]
              exact ⟨rfl, hrc_le⟩
            · simp only [hbr, ↓reduceIte]
              have hlt : A₀.card ^ (k + 2) < B₀.card * sstar ^ (k + 2) := Nat.lt_of_not_ge hbr
              have hsstar_pos : 1 ≤ sstar := by
                by_contra h0
                have hs0 : sstar = 0 := by omega
                rw [hs0, zero_pow (by omega), mul_zero] at hlt
                omega
              exact branch2Attempt_complete hk hconv_nn hM hL A₀ B₀ t sstar
                (hlog_sub A₀ B₀ hsub₀) hA₀_pos hB₀_pos hsstar_pos hCs
                (Or.inr ⟨by omega, hB₀_le_A₀, hlt⟩)
                (fun X Y r hXA hYB hr ↦ ih (Nat.le_of_succ_le hk) X Y
                  (by rcases hsub₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
                      · exact Or.inl ⟨hXA.trans h1, hYB.trans h2⟩
                      · exact Or.inr ⟨hXA.trans h1, hYB.trans h2⟩) hr)
                hb₁)
          (hsum_le.trans hbud)
        rw [hadd_eq] at hres
        exact ⟨hres.1, hres.2.trans hsum_le⟩

/-- Base case `k = 0` of `prefixSumsetTimed`. -/
theorem prefixSumsetTimed_zero (d : ℕ) (w : {ι : Type} → SumsetOp d ι → ℝ) (M L : ℝ)
    (A B : Finset (Fin d → ℕ)) (t : ℕ) (budget : ℝ) :
    prefixSumsetTimed d w M L 0 (Nat.zero_le d) A B t budget =
      runWithBudget w budget (sumsetQuery A B t) := by
  simp only [prefixSumsetTimed]

/-- Empty-input short circuit of `prefixSumsetTimed` for `k ≥ 1`. -/
theorem prefixSumsetTimed_empty (d : ℕ) (w : {ι : Type} → SumsetOp d ι → ℝ) (M L : ℝ)
    (k : ℕ) (hk : k + 1 ≤ d) (A B : Finset (Fin d → ℕ)) (t : ℕ) (budget : ℝ)
    (hemp : A.card = 0 ∨ B.card = 0) :
    prefixSumsetTimed d w M L (k + 1) hk A B t budget =
      runWithBudget w budget (do
        let _ ← chargeSteps (d := d) 1
        pure (∅ : Finset (Fin d → ℕ))) := by
  cases k <;> simp only [prefixSumsetTimed, hemp, ↓reduceIte]

end Papers.arxiv_2410_21942
