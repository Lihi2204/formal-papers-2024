module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyla Biabani, Ami Paz, "$k$-Center
   Clustering in Distributed Models", arXiv:2407.18031v1, https://arxiv.org/abs/2407.18031v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18031.Defs
public import CslibFrontier.Algorithms.Lean.KCenter.Gonzalez
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6: `$k$`-Center Approximation in the `CLIQUE` Model (`arXiv:2407.18031`)

This module formalizes Section 6 of Leyla Biabani and Ami Paz, *"$k$-Center Clustering in
Distributed Models"* (`arXiv:2407.18031`):

* **Lemma 4 (`lem:greedy:2+eps`, `main.tex:732–746`)**: running greedy farthest-first selection
  (Algorithm 3, `alg:clique`) on any one-sided multiplicative `α`-approximation (`α ≥ 1`) of
  all-pairs shortest paths produces a `(2 * α)`-approximate `$k$`-center solution on arbitrary
  weighted or unweighted metric spaces.
* **Algorithm 3 (`alg:clique`, `main.tex:710–722`)**: explicit `k`-round `O(log M + log Dmax)`-bit
  deterministic `CLIQUE` protocol `cliqueGreedyProtocol` executing Phase 2 of Algorithm 3.
* **Theorem 5 (`thm:clique:alg`, `main.tex:753–775`)**: deterministic and randomized `CLIQUE`
  composition theorems reducing `(2 * α)`-approximate `$k$`-center in `T + k` rounds to any
  `T`-round `α`-approximate APSP `CLIQUE` protocol (instantiated across all regimes of Theorem 5:
  `2`, `2 + ε`, `4 + ε`, `6 + ε`, and randomized `O(log n)`), together with an unconditional
  deterministic `(n + k)`-round exact-APSP + `2`-approximation `CLIQUE` protocol on connected
  weighted graphs via Floyd–Warshall.

## Main definitions

* `Papers.«arxiv-2407.18031».IsOneSidedApspApprox`: one-sided multiplicative `α`-approximation of
  a distance function (`d u v ≤ d̃ u v ≤ α * d u v`).
* `Papers.«arxiv-2407.18031».cliqueGreedyProtocol`: Phase 2 of Algorithm 3 in `CliqueProtocol`.
* `Papers.«arxiv-2407.18031».weightedGraphDist`: exact weighted shortest-path distance via
  Floyd–Warshall (`fwDist`).
* `Papers.«arxiv-2407.18031».exactWeightedApspCliqueProtocol`: unconditional deterministic `n`-round
  `CLIQUE` exact weighted APSP protocol.

## Main results

* `Papers.«arxiv-2407.18031».lemma_greedy_two_alpha_approx`: Lemma 4 (`lem:greedy:2+eps`).
* `Papers.«arxiv-2407.18031».cliqueGreedyProtocol_correct`: `k`-round `(2 * α)`-approximation
  correctness of Phase 2 of Algorithm 3.
* `Papers.«arxiv-2407.18031».theorem_clique_reduction_det` and
  `Papers.«arxiv-2407.18031».theorem_clique_reduction_rand`: `T + k` round deterministic and
  randomized `CLIQUE` reductions from `α`-APSP to `(2 * α)`-approximate `$k$`-center.
* `Papers.«arxiv-2407.18031».theorem_clique_alg`: Theorem 5 (`thm:clique:alg`) across all
  approximation regimes (`2`, `2 + ε`, `4 + ε`, `6 + ε`, and randomized `O(log n)`).
* `Papers.«arxiv-2407.18031».theorem_clique_weighted_two_approx_unconditional`: unconditional
  deterministic `(n + k)`-round `2`-approximation in `CLIQUE` on connected weighted graphs.
-/

public section

namespace Papers.arxiv_2407_18031

open Cslib Cslib.Algorithms.Lean.KCenter

section Lemma4

/-! ### Part 1: Lemma 4 (`lem:greedy:2+eps`, `main.tex:732–746`) -/

/-- A one-sided multiplicative `α`-approximation `dApprox` of a distance function `d`:
`1 ≤ α` and `d u v ≤ dApprox u v ≤ α * d u v` for all `u, v`. -/
def IsOneSidedApspApprox {V : Type*} (α : ℝ) (d dApprox : V → V → ℝ) : Prop :=
  1 ≤ α ∧ ∀ u v : V, d u v ≤ dApprox u v ∧ dApprox u v ≤ α * d u v

/-- **Lemma 4 (`lem:greedy:2+eps`, `main.tex:732–746`)**:
For any `α ≥ 1`, any symmetric nonnegative distance `d : V → V → ℝ` satisfying the triangle
inequality on a finite nonempty type `V`, any one-sided `α`-approximation `dApprox` of `d`, and
any farthest-first traversal `L` of length `k ≥ 1` with respect to `dApprox`, the center set
`L.toFinset` is a `(2 * α)`-approximate `$k$`-center solution for `d`. -/
theorem lemma_greedy_two_alpha_approx {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {d dApprox : V → V → ℝ} {α : ℝ}
    (hsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hnonneg : ∀ x y, 0 ≤ d x y)
    (happrox : IsOneSidedApspApprox α d dApprox)
    {P : List V} (hP : ∀ v : V, v ∈ P)
    {k : ℕ} (hk : 1 ≤ k) {L : List V}
    (hff : IsFarthestFirst dApprox P L) (hLlen : L.length = k) :
    IsKCenterSolution d k 1 (2 * α) L.toFinset := by
  have hα : 1 ≤ α := happrox.1
  have hα_pos : 0 < α := by linarith
  have hcard : (L.toFinset.card : ℝ) ≤ 1 * (k : ℝ) := by
    rw [one_mul]
    have hle : L.toFinset.card ≤ k := hLlen ▸ List.toFinset_card_le L
    exact_mod_cast hle
  have hne : L.toFinset.Nonempty := by
    have hLne : L ≠ [] := by intro h; rw [h] at hLlen; simp at hLlen; omega
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L hLne
    exact ⟨x, List.mem_toFinset.mpr hx⟩
  refine isKCenterSolution_of_radius_le hcard hne fun rOpt hrOpt => ?_
  -- First note `0 ≤ rOpt` because `d` is nonnegative.
  have hrOpt_nonneg : 0 ≤ rOpt := by
    obtain ⟨C, _, hC⟩ := exists_radius_eq_optRadius d k
    rw [hrOpt] at hC
    obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨c, _, hvc⟩ := centerDist_le_coe_iff.mp (hC ▸ centerDist_le_radius (d := d) (S := C) v₀)
    exact (hnonneg v₀ c).trans hvc
  -- Proof by contradiction via packing (`lt_optRadius_of_pairwise_lt`):
  by_contra hnot
  rw [radius_le_iff] at hnot
  push Not at hnot
  obtain ⟨v, hv⟩ := hnot
  have hv_d : ∀ c ∈ L.toFinset, 2 * α * rOpt < d v c := coe_lt_centerDist_iff.mp hv
  have hv_approx : ((2 * α * rOpt : ℝ) : WithTop ℝ) < centerDist dApprox L.toFinset v := by
    rw [coe_lt_centerDist_iff]
    intro c hc
    exact (hv_d c hc).trans_le (happrox.2 v c).1
  -- Show every prefix of `L` is pairwise separated by `> 2 * rOpt` in true distance `d`!
  have hsep : ∀ {M : List V}, IsFarthestFirst dApprox P M →
      ((2 * α * rOpt : ℝ) : WithTop ℝ) < centerDist dApprox M.toFinset v →
      M.Pairwise fun a b => 2 * rOpt < d a b := by
    intro M hM
    induction hM with
    | nil => intro _; exact List.Pairwise.nil
    | @snoc M' x hM' _ hmax ih =>
      intro hlt
      have hsub : M'.toFinset ⊆ (M' ++ [x]).toFinset := by
        intro z hz; exact List.mem_toFinset.mpr (List.mem_append_left [x] (List.mem_toFinset.mp hz))
      have hlt_prev : ((2 * α * rOpt : ℝ) : WithTop ℝ) < centerDist dApprox M'.toFinset v :=
        hlt.trans_le (centerDist_anti hsub v)
      have hlt_x : ((2 * α * rOpt : ℝ) : WithTop ℝ) < centerDist dApprox M'.toFinset x :=
        hlt_prev.trans_le (hmax v (hP v))
      have hx_sep : ∀ a ∈ M', 2 * rOpt < d a x := by
        intro a ha
        have h1 : 2 * α * rOpt < dApprox x a :=
          coe_lt_centerDist_iff.mp hlt_x a (List.mem_toFinset.mpr ha)
        have h2 : dApprox x a ≤ α * d x a := (happrox.2 x a).2
        have h3 : α * (2 * rOpt) < α * d x a := by linarith
        have h4 : 2 * rOpt < d x a := lt_of_mul_lt_mul_left h3 hα_pos.le
        rwa [hsymm] at h4
      rw [List.pairwise_append]
      exact ⟨ih hlt_prev, List.pairwise_singleton _ _, fun a ha b hb => by
        rw [List.mem_singleton.mp hb]; exact hx_sep a ha⟩
  have hL_pair : L.Pairwise fun a b => 2 * rOpt < d a b := hsep hff hv_approx
  have hLv_pair : (L ++ [v]).Pairwise fun a b => 2 * rOpt < d a b := by
    rw [List.pairwise_append]
    refine ⟨hL_pair, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    rw [List.mem_singleton.mp hb]
    have h1 : 2 * α * rOpt < d v a := hv_d a (List.mem_toFinset.mpr ha)
    have h2 : 2 * rOpt ≤ 2 * α * rOpt := by nlinarith
    rw [hsymm]
    exact lt_of_le_of_lt h2 h1
  have hlt_opt := lt_optRadius_of_pairwise_lt (k := k) hsymm htri hLv_pair (by simp [hLlen])
  rw [hrOpt] at hlt_opt
  exact lt_irrefl _ hlt_opt

end Lemma4

section CliqueCodecAndGreedy

/-! ### Part 2: `O(log M + log Dmax)`-bit codec and Phase 2 of Algorithm 3 in `CLIQUE` -/

private def natToBits : (w : ℕ) → ℕ → BitString w
  | 0, _ => Fin.elim0
  | w + 1, n => Fin.cons (decide (n % 2 = 1)) (natToBits w (n / 2))

private def bitsToNat : (w : ℕ) → BitString w → ℕ
  | 0, _ => 0
  | w + 1, bs => (if bs 0 then 1 else 0) + 2 * bitsToNat w (Fin.tail bs)

private theorem bitsToNat_natToBits (w n : ℕ) (hn : n < 2 ^ w) :
    bitsToNat w (natToBits w n) = n := by
  induction w generalizing n with
  | zero => simp [bitsToNat] at hn ⊢; omega
  | succ w ih =>
    simp only [bitsToNat, natToBits, Fin.cons_zero, Fin.tail_cons]
    have hdiv : n / 2 < 2 ^ w := by
      have : 2 ^ (w + 1) = 2 * 2 ^ w := by ring
      omega
    rw [ih (n / 2) hdiv]
    by_cases hodd : n % 2 = 1 <;> simp [hodd] <;> omega

/-- Message width in bits for Phase 2 of Algorithm 3 in `CLIQUE`:
`⌈log₂(Dmax + 2)⌉ + ⌈log₂(M + 2)⌉` (`O(log n)` bits whenever `M, Dmax ≤ poly(n)`). -/
@[expose] def cliqueMsgWidth (M Dmax : ℕ) : ℕ :=
  Nat.clog 2 (Dmax + 2) + Nat.clog 2 (M + 2)

/-- Encode a `(dist, id)` pair into `cliqueMsgWidth M Dmax` bits. -/
private def encodeCliquePair (M Dmax d idVal : ℕ) : BitString (cliqueMsgWidth M Dmax) :=
  let w1 := Nat.clog 2 (Dmax + 2)
  let w2 := Nat.clog 2 (M + 2)
  let b1 := natToBits w1 d
  let b2 := natToBits w2 idVal
  fun i => if h : i.val < w1 then b1 ⟨i.val, h⟩
    else b2 ⟨i.val - w1, by have hi := i.isLt; simp only [cliqueMsgWidth] at hi; omega⟩

/-- Decode a `(dist, id)` pair from `cliqueMsgWidth M Dmax` bits. -/
private def decodeCliquePair (M Dmax : ℕ) (bs : BitString (cliqueMsgWidth M Dmax)) : ℕ × ℕ :=
  let w1 := Nat.clog 2 (Dmax + 2)
  let w2 := Nat.clog 2 (M + 2)
  let b1 : BitString w1 := fun i => bs ⟨i.val, by simp only [cliqueMsgWidth]; omega⟩
  let b2 : BitString w2 := fun i => bs ⟨w1 + i.val, by simp only [cliqueMsgWidth]; omega⟩
  (bitsToNat w1 b1, bitsToNat w2 b2)

private theorem decodeCliquePair_encodeCliquePair {M Dmax d idVal : ℕ}
    (hd : d ≤ Dmax) (hid : idVal ≤ M) :
    decodeCliquePair M Dmax (encodeCliquePair M Dmax d idVal) = (d, idVal) := by
  let w1 := Nat.clog 2 (Dmax + 2)
  let w2 := Nat.clog 2 (M + 2)
  have h1 : d < 2 ^ w1 := lt_of_lt_of_le (by omega) (Nat.le_pow_clog (by omega) (Dmax + 2))
  have h2 : idVal < 2 ^ w2 := lt_of_lt_of_le (by omega) (Nat.le_pow_clog (by omega) (M + 2))
  unfold decodeCliquePair encodeCliquePair
  dsimp only
  have hb1 : (fun i : Fin w1 =>
      if h : i.val < w1 then natToBits w1 d ⟨i.val, h⟩
      else natToBits w2 idVal ⟨i.val - w1, by omega⟩) = natToBits w1 d := by
    funext i; simp [i.isLt]
  have hb2 : (fun i : Fin w2 =>
      if h : w1 + i.val < w1 then natToBits w1 d ⟨w1 + i.val, h⟩
      else natToBits w2 idVal ⟨w1 + i.val - w1, by omega⟩) = natToBits w2 idVal := by
    funext i
    have hnot : ¬ w1 + i.val < w1 := by omega
    simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
  rw [hb1, hb2, bitsToNat_natToBits w1 d h1, bitsToNat_natToBits w2 idVal h2]

/-- Preference order on `(dist, id)` pairs: larger distance first, smaller ID breaks ties. -/
private def cliqueBestLe (a b : ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ b.2 ≤ a.2)

private theorem cliqueBestLe_refl (a : ℕ × ℕ) : cliqueBestLe a a :=
  Or.inr ⟨rfl, le_rfl⟩

private theorem cliqueBestLe_trans {a b c : ℕ × ℕ}
    (hab : cliqueBestLe a b) (hbc : cliqueBestLe b c) : cliqueBestLe a c := by
  rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
  · exact Or.inl (lt_trans h1 h3)
  · exact Or.inl (h3 ▸ h1)
  · exact Or.inl (h1 ▸ h3)
  · exact Or.inr ⟨h1.trans h3, le_trans h4 h2⟩

private theorem cliqueBestLe_antisymm {a b : ℕ × ℕ}
    (hab : cliqueBestLe a b) (hba : cliqueBestLe b a) : a = b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hba with h3 | ⟨h3, h4⟩ <;> simp_all <;> omega

/-- Deterministic choice of the best vertex `v : Fin n` under `cliqueBestLe` (max distance, ties
broken by min ID), computed identically by every node from the received `Fin n`-indexed scores. -/
private def cliqueChooseBest {n : ℕ} (score : Fin n → ℕ × ℕ) (u₀ : Fin n) : Fin n :=
  (List.finRange n).foldl
    (fun acc v =>
      if (score acc).1 < (score v).1 ∨ ((score acc).1 = (score v).1 ∧ (score v).2 < (score acc).2)
      then v else acc)
    u₀

private theorem cliqueChooseBest_ge {n : ℕ} (score : Fin n → ℕ × ℕ) (u₀ : Fin n) :
    ∀ v : Fin n, cliqueBestLe (score v) (score (cliqueChooseBest score u₀)) := by
  suffices h : ∀ (l : List (Fin n)) (init : Fin n),
      cliqueBestLe (score init) (score (l.foldl
        (fun acc v =>
          if (score acc).1 < (score v).1 ∨
            ((score acc).1 = (score v).1 ∧ (score v).2 < (score acc).2)
          then v else acc) init)) ∧
      ∀ v ∈ l, cliqueBestLe (score v) (score (l.foldl
        (fun acc v =>
          if (score acc).1 < (score v).1 ∨
            ((score acc).1 = (score v).1 ∧ (score v).2 < (score acc).2)
          then v else acc) init)) by
    intro v
    exact (h (List.finRange n) u₀).2 v (List.mem_finRange v)
  intro l
  induction l with
  | nil =>
    intro init
    exact ⟨cliqueBestLe_refl _, fun _ h => absurd h (List.not_mem_nil)⟩
  | cons x xs ih =>
    intro init
    simp only [List.foldl_cons]
    let step := if (score init).1 < (score x).1 ∨
        ((score init).1 = (score x).1 ∧ (score x).2 < (score init).2) then x else init
    have hinit_le : cliqueBestLe (score init) (score step) := by
      dsimp only [step]
      split_ifs with h
      · rcases h with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, h2.le⟩
      · exact cliqueBestLe_refl _
    have hx_le : cliqueBestLe (score x) (score step) := by
      dsimp only [step]
      split_ifs with h
      · exact cliqueBestLe_refl _
      · push Not at h
        rcases lt_or_eq_of_le h.1 with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, h.2 heq.symm⟩
    obtain ⟨h1, h2⟩ := ih step
    refine ⟨cliqueBestLe_trans hinit_le h1, fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | hxs
    · exact cliqueBestLe_trans hx_le h1
    · exact h2 v hxs

private theorem cliqueChooseBest_eq_of_inj {n : ℕ} {score : Fin n → ℕ × ℕ}
    (hinj : Function.Injective fun v => (score v).2) (u₀ u₁ : Fin n) :
    cliqueChooseBest score u₀ = cliqueChooseBest score u₁ := by
  have h1 := cliqueChooseBest_ge score u₀ (cliqueChooseBest score u₁)
  have h2 := cliqueChooseBest_ge score u₁ (cliqueChooseBest score u₀)
  have heq := cliqueBestLe_antisymm h1 h2
  exact (hinj (congrArg Prod.snd heq)).symm

/-- Local state of a node running Phase 2 of Algorithm 3 (`alg:clique`) in `CLIQUE`. -/
structure CliqueGreedyState (n : ℕ) where
  /-- Node's unique identifier. -/
  myId : ℕ
  /-- Node's row of approximate distances (from Phase 1). -/
  distRow : Fin n → ℕ
  /-- Current center set `S` (kept identical across all nodes). -/
  centers : Finset (Fin n)
  /-- Current approximate distance `min_{c ∈ S} distRow c` from this node to `S`. -/
  myDist : ℕ

/-- **Algorithm 3, Phase 2 (`alg:clique`, `main.tex:699–722`)** as a deterministic
`cliqueMsgWidth M Dmax`-bit `CLIQUE` protocol:
* Round `0`: every node broadcasts its ID and initializes `S = {v_min}` and
  `myDist = distRow v_min`.
* Rounds `1, ..., k - 1`: every node broadcasts `(myDist, myId)` to all nodes, elects the global
  farthest node `vStar` (breaking ties by minimum ID), updates `S := insert vStar S`, and updates
  `myDist := min myDist (distRow vStar)`.
* Output after `k` rounds: `decide (u ∈ S)`. -/
def cliqueGreedyProtocol (n M Dmax : ℕ) :
    CliqueProtocol n (ℕ × (Fin n → ℕ)) (CliqueGreedyState n) (cliqueMsgWidth M Dmax) Bool where
  init _ inp :=
    { myId := inp.1
      distRow := inp.2
      centers := ∅
      myDist := Dmax }
  send r _ s _ :=
    if r = 0 then encodeCliquePair M Dmax 0 s.myId
    else encodeCliquePair M Dmax s.myDist s.myId
  recv r u s msgs :=
    if r = 0 then
      let vMin := cliqueChooseBest (fun v => (0, (decodeCliquePair M Dmax (msgs v)).2)) u
      { s with centers := {vMin}, myDist := s.distRow vMin }
    else
      let vStar := cliqueChooseBest (fun v => decodeCliquePair M Dmax (msgs v)) u
      { s with centers := insert vStar s.centers, myDist := min s.myDist (s.distRow vStar) }
  output u s := decide (u ∈ s.centers)

/-- Correctness of Phase 2 of Algorithm 3 (`cliqueGreedyProtocol`):
given unique IDs in `{1, ..., M}` and any quantized distance table `distRow : Fin n → Fin n → ℕ`
bounded by `Dmax` whose rescaling `(distRow u v : ℝ) / Q` (`Q ≥ 1`) is a one-sided
`α`-approximation of a symmetric nonnegative triangle-inequality metric `d`, running
`cliqueGreedyProtocol n M Dmax` for `k ≥ 1` rounds outputs a `(2 * α)`-approximate `$k$`-center
solution for `d`. -/
theorem cliqueGreedyProtocol_correct {n k M Dmax Q : ℕ} {α : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hQ : 1 ≤ Q)
    {d : Fin n → Fin n → ℝ}
    (hsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hnonneg : ∀ x y, 0 ≤ d x y)
    {id : Fin n → ℕ} (hid : UniqueIdBound M id)
    {distRow : Fin n → Fin n → ℕ} (hbd : ∀ u v, distRow u v ≤ Dmax)
    (happrox : IsOneSidedApspApprox α d fun u v => (distRow u v : ℝ) / (Q : ℝ)) :
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    IsKCenterSolution d k 1 (2 * α)
      (centerSet ((cliqueGreedyProtocol n M Dmax).run (fun u => (id u, distRow u)) k)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let P := cliqueGreedyProtocol n M Dmax
  let inp : Fin n → ℕ × (Fin n → ℕ) := fun u => (id u, distRow u)
  let dApprox : Fin n → Fin n → ℝ := fun u v => (distRow u v : ℝ) / (Q : ℝ)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hbase : ∀ r u,
      (P.state inp r u).myId = id u ∧ (P.state inp r u).distRow = distRow u := by
    intro r
    induction r with
    | zero => intro u; exact ⟨rfl, rfl⟩
    | succ r ih =>
      intro u
      rw [CliqueProtocol.state_succ]
      dsimp only [P, cliqueGreedyProtocol]
      split_ifs <;> exact ih u
  -- Induction on `r ≥ 1`: after `r` rounds, there is a farthest-first list `L` of length `r` w.r.t.
  -- `dApprox` such that every node holds `centers = L.toFinset` and exact `myDist = centerDist`.
  have hinv : ∀ r : ℕ, 1 ≤ r →
      ∃ L : List (Fin n),
        L.length = r ∧
        IsFarthestFirst dApprox (List.finRange n) L ∧
        ∀ u : Fin n,
          (P.state inp r u).centers = L.toFinset ∧
          (P.state inp r u).myDist ≤ Dmax ∧
          (((P.state inp r u).myDist : ℝ) / (Q : ℝ) : WithTop ℝ) =
            centerDist dApprox L.toFinset u := by
    intro r hr
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    induction m with
    | zero =>
      -- Round `0 → 1`: every node decodes `(0, id v)` from every `v` and picks the same `vMin`.
      let u₀ : Fin n := ⟨0, hn⟩
      let vMin := cliqueChooseBest (fun v : Fin n => (0, id v)) u₀
      have hff : IsFarthestFirst dApprox (List.finRange n) [vMin] :=
        IsFarthestFirst.nil.snoc (List.mem_finRange vMin) fun y _ => by simp [centerDist]
      refine ⟨[vMin], rfl, hff, fun u => ?_⟩
      have hmsg : (fun v : Fin n => (0, (decodeCliquePair M Dmax
          (P.send 0 v (P.state inp 0 v) u)).2)) = fun v => (0, id v) := by
        funext v
        dsimp only [P, cliqueGreedyProtocol, CliqueProtocol.state_zero, inp]
        simp only [↓reduceIte,
          decodeCliquePair_encodeCliquePair (Nat.zero_le Dmax) (hid.bounds v).2]
      have hv_eq : cliqueChooseBest (fun v : Fin n => (0, id v)) u = vMin :=
        cliqueChooseBest_eq_of_inj hid.injective u u₀
      have hstep : P.state inp 1 u =
          { P.state inp 0 u with centers := {vMin}, myDist := distRow u vMin } := by
        rw [CliqueProtocol.state_succ]
        change { P.state inp 0 u with
          centers := Singleton.singleton (cliqueChooseBest
            (fun v => (0, (decodeCliquePair M Dmax (P.send 0 v (P.state inp 0 v) u)).2)) u),
          myDist := (P.state inp 0 u).distRow (cliqueChooseBest
            (fun v => (0, (decodeCliquePair M Dmax (P.send 0 v (P.state inp 0 v) u)).2)) u) } = _
        rw [hmsg, hv_eq]
        rfl
      rw [hstep]
      refine ⟨by simp, hbd u vMin, ?_⟩
      simp [centerDist, dApprox]
    | succ m ih =>
      obtain ⟨L, hLlen, hLff, hLst⟩ := ih (Nat.succ_pos m)
      let u₀ : Fin n := ⟨0, hn⟩
      let score : Fin n → ℕ × ℕ := fun v => ((P.state inp (m + 1) v).myDist, id v)
      let vStar := cliqueChooseBest score u₀
      have hdec_all : ∀ u v : Fin n,
          decodeCliquePair M Dmax (P.send (m + 1) v (P.state inp (m + 1) v) u) = score v := by
        intro u v
        have hne0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
        change decodeCliquePair M Dmax
          (if m + 1 = 0 then encodeCliquePair M Dmax 0 (P.state inp (m + 1) v).myId
           else encodeCliquePair M Dmax
             (P.state inp (m + 1) v).myDist (P.state inp (m + 1) v).myId) = score v
        simp only [hne0, ↓reduceIte, (hbase (m + 1) v).1]
        exact decodeCliquePair_encodeCliquePair (hLst v).2.1 (hid.bounds v).2
      have hff_next : IsFarthestFirst dApprox (List.finRange n) (L ++ [vStar]) := by
        refine hLff.snoc (List.mem_finRange vStar) fun y _ => ?_
        rw [← (hLst y).2.2, ← (hLst vStar).2.2, WithTop.coe_le_coe]
        have hge := cliqueChooseBest_ge score u₀ y
        have hle_nat : (P.state inp (m + 1) y).myDist ≤ (P.state inp (m + 1) vStar).myDist := by
          change (score y).1 ≤ (score vStar).1
          dsimp only [vStar]
          rcases hge with h | ⟨h, _⟩ <;> omega
        exact div_le_div_of_nonneg_right (by exact_mod_cast hle_nat) hQ_pos.le
      refine ⟨L ++ [vStar], by simp [hLlen], hff_next, fun u => ?_⟩
      have hmsg : (fun v : Fin n =>
          decodeCliquePair M Dmax (P.send (m + 1) v (P.state inp (m + 1) v) u)) = score := by
        funext v; exact hdec_all u v
      have hv_eq : cliqueChooseBest score u = vStar :=
        cliqueChooseBest_eq_of_inj hid.injective u u₀
      have hstep : P.state inp (m + 1 + 1) u =
          { P.state inp (m + 1) u with
            centers := insert vStar (P.state inp (m + 1) u).centers
            myDist := min (P.state inp (m + 1) u).myDist
              ((P.state inp (m + 1) u).distRow vStar) } := by
        rw [CliqueProtocol.state_succ]
        change { P.state inp (m + 1) u with
            centers := insert (cliqueChooseBest (fun v => decodeCliquePair M Dmax
              (P.send (m + 1) v (P.state inp (m + 1) v) u)) u) (P.state inp (m + 1) u).centers
            myDist := min (P.state inp (m + 1) u).myDist
              ((P.state inp (m + 1) u).distRow (cliqueChooseBest (fun v => decodeCliquePair M Dmax
                (P.send (m + 1) v (P.state inp (m + 1) v) u)) u)) } = _
        simp only [hmsg, hv_eq]
      rw [hstep]
      dsimp only
      rw [(hLst u).1, (hbase (m + 1) u).2]
      have htoF : (L ++ [vStar]).toFinset = insert vStar L.toFinset := by
        ext z; simp [or_comm]
      refine ⟨htoF.symm, (Nat.min_le_right _ _).trans (hbd u vStar), ?_⟩
      rw [htoF, centerDist, Finset.inf_insert]
      change (((min (P.state inp (m + 1) u).myDist (distRow u vStar) : ℕ) : ℝ) / (Q : ℝ)
        : WithTop ℝ) = min (dApprox u vStar : WithTop ℝ) (centerDist dApprox L.toFinset u)
      rw [← (hLst u).2.2, ← WithTop.coe_min, WithTop.coe_eq_coe, min_comm]
      dsimp only [dApprox]
      rw [Nat.cast_min, min_div_div_right hQ_pos.le]
  obtain ⟨L, hLlen, hLff, hLst⟩ := hinv k hk
  have hcenters : centerSet (P.run inp k) = L.toFinset := by
    ext u
    simp only [mem_centerSet, CliqueProtocol.run_eq_output, P, cliqueGreedyProtocol]
    change decide (u ∈ (P.state inp k u).centers) = true ↔ u ∈ L.toFinset
    rw [(hLst u).1, decide_eq_true_iff]
  rw [hcenters]
  exact lemma_greedy_two_alpha_approx hsymm htri hnonneg happrox List.mem_finRange hk hLff hLlen

end CliqueCodecAndGreedy

section CliqueTheorem5

/-! ### Part 3: `CLIQUE` APSP-to-`$k$`-Center Reductions and Theorem 5 (`thm:clique:alg`) -/

/-- **Deterministic `CLIQUE` reduction (Algorithm 3)**:
Given any deterministic `T`-round `B₁`-bit `CLIQUE` protocol `apsp` that on input `x` computes a
quantized one-sided `α`-approximation of all-pairs shortest paths (`distRow ≤ Dmax`, scale `Q ≥ 1`)
preserving unique node IDs in `{1, ..., M}`, sequential composition with `cliqueGreedyProtocol`
yields a deterministic `(T + k)`-round `(max B₁ (cliqueMsgWidth M Dmax))`-bit `CLIQUE` protocol
computing a `(2 * α)`-approximate `$k$`-center solution. -/
theorem theorem_clique_reduction_det {n k T B₁ M Dmax Q : ℕ} {I S₁ : Type*} {α : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hQ : 1 ≤ Q)
    (apsp : CliqueProtocol n I S₁ B₁ (ℕ × (Fin n → ℕ))) :
    let B := max B₁ (cliqueMsgWidth M Dmax)
    let P : CliqueProtocol n I (S₁ × CliqueGreedyState n) B Bool :=
      (apsp.widenBits (le_max_left B₁ _)).seq T
        ((cliqueGreedyProtocol n M Dmax).widenBits (le_max_right _ _))
    ∀ {d : Fin n → Fin n → ℝ},
      (∀ x y, d x y = d y x) →
      (∀ x y z, d x z ≤ d x y + d y z) →
      (∀ x y, 0 ≤ d x y) →
      ∀ (x : Fin n → I),
        UniqueIdBound M (fun u => (apsp.run x T u).1) →
        (∀ u v, (apsp.run x T u).2 v ≤ Dmax) →
        IsOneSidedApspApprox α d (fun u v => ((apsp.run x T u).2 v : ℝ) / (Q : ℝ)) →
        have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        IsKCenterSolution d k 1 (2 * α) (centerSet (P.run x (T + k))) := by
  intro B P d hsymm htri hnonneg x hid hbd happrox
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hrun : P.run x (T + k) =
      (cliqueGreedyProtocol n M Dmax).run
        (fun u => ((apsp.run x T u).1, (apsp.run x T u).2)) k := by
    funext u
    dsimp only [P]
    rw [CliqueProtocol.seq_run, CliqueProtocol.widenBits_run]
    have h1 : (apsp.widenBits (le_max_left B₁ (cliqueMsgWidth M Dmax))).run x T =
        fun v => ((apsp.run x T v).1, (apsp.run x T v).2) := by
      funext v
      rw [CliqueProtocol.widenBits_run]
    rw [h1]
  rw [hrun]
  exact cliqueGreedyProtocol_correct hn hk hQ hsymm htri hnonneg hid hbd happrox

/-- **Randomized `CLIQUE` reduction (Algorithm 3)**:
Given any public-coin randomized `T`-round `B₁`-bit `CLIQUE` protocol `μApsp` that with error
probability at most `δ` outputs a quantized one-sided `α`-approximation of all-pairs shortest paths
(`distRow ≤ Dmax`, scale `Q ≥ 1`, preserving unique IDs in `{1, ..., M}`), composing `μApsp` with
deterministic Phase 2 (`cliqueGreedyProtocol`) via `RandCliqueProtocol.seqDet` yields a randomized
`(T + k)`-round `(max B₁ (cliqueMsgWidth M Dmax))`-bit `CLIQUE` protocol achieving a
`(2 * α)`-approximate `$k$`-center solution with error probability at most `δ`. -/
theorem theorem_clique_reduction_rand {n k T B₁ M Dmax Q : ℕ} {I S₁ : Type*} {α : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hQ : 1 ≤ Q)
    (μApsp : RandCliqueProtocol n I S₁ B₁ (ℕ × (Fin n → ℕ))) :
    let B := max B₁ (cliqueMsgWidth M Dmax)
    let μP : RandCliqueProtocol n I (S₁ × CliqueGreedyState n) B Bool :=
      RandCliqueProtocol.seqDet (μApsp.map (CliqueProtocol.widenBits (le_max_left B₁ _))) T
        ((cliqueGreedyProtocol n M Dmax).widenBits (le_max_right _ _))
    ∀ {d : Fin n → Fin n → ℝ},
      (∀ x y, d x y = d y x) →
      (∀ x y z, d x z ≤ d x y + d y z) →
      (∀ x y, 0 ≤ d x y) →
      ∀ (x : Fin n → I) (δ : ℝ),
        RandCliqueProtocol.errorProb μApsp x T (fun out =>
          UniqueIdBound M (fun u => (out u).1) ∧
          (∀ u v, (out u).2 v ≤ Dmax) ∧
          IsOneSidedApspApprox α d (fun u v => ((out u).2 v : ℝ) / (Q : ℝ))) ≤ δ →
        have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        RandCliqueProtocol.errorProb μP x (T + k)
          (fun out => IsKCenterSolution d k 1 (2 * α) (centerSet out)) ≤ δ := by
  intro B μP d hsymm htri hnonneg x δ herr
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let Good₁ : (Fin n → ℕ × (Fin n → ℕ)) → Prop := fun out =>
    UniqueIdBound M (fun u => (out u).1) ∧
    (∀ u v, (out u).2 v ≤ Dmax) ∧
    IsOneSidedApspApprox α d (fun u v => ((out u).2 v : ℝ) / (Q : ℝ))
  let Good₂ : (Fin n → Bool) → Prop := fun out =>
    IsKCenterSolution d k 1 (2 * α) (centerSet out)
  have h1 := RandCliqueProtocol.errorProb_seqDet_le
    (μApsp.map (CliqueProtocol.widenBits (le_max_left B₁ _))) T k
    ((cliqueGreedyProtocol n M Dmax).widenBits (le_max_right _ _)) x
    (Good₁ := Good₁) (Good₂ := Good₂)
    (fun out₁ ⟨hid, hbd, happrox⟩ => by
      dsimp only [Good₂]
      have hrun : ((cliqueGreedyProtocol n M Dmax).widenBits (le_max_right B₁ _)).run out₁ k =
          (cliqueGreedyProtocol n M Dmax).run (fun u => ((out₁ u).1, (out₁ u).2)) k := by
        funext u
        rw [CliqueProtocol.widenBits_run]
      rw [hrun]
      exact cliqueGreedyProtocol_correct hn hk hQ hsymm htri hnonneg hid hbd happrox)
  refine h1.trans ?_
  rw [RandCliqueProtocol.errorProb_map_widenBits]
  exact herr

/-- **Theorem 5 (`thm:clique:alg`, `main.tex:753–775`)**:
Unified `CLIQUE` approximation reduction across all five approximation regimes of Theorem 5:
1. Exact APSP (`α = 1`) in `T` rounds → deterministic `2`-approx `$k$`-center in `T + k` rounds
   (giving `O(n^{1/3} + k)` weighted and `O(n^{0.158} + k)` unweighted via `[Censor-HillelKK19]`).
2. `(1 + ε / 2)`-APSP in `T` rounds → deterministic `(2 + ε)`-approx in `T + k` rounds
   (`O(n^{0.158} + k)` unweighted).
3. `(2 + ε / 2)`-APSP in `T` rounds → deterministic `(4 + ε)`-approx in `T + k` rounds
   (`O(log^4 log n + k)` unweighted via `[DoryP22]`).
4. `(3 + ε / 2)`-APSP in `T` rounds → deterministic `(6 + ε)`-approx in `T + k` rounds
   (`O(log^2 n + k)` weighted via `[Censor-HillelDK21]`).
5. Randomized `α`-APSP in `T` rounds with error `≤ δ` → randomized `(2 * α)`-approx in `T + k`
   rounds with error `≤ δ` (`O(log n)`-approx in `O(k)` rounds via `[ChechikZ22]`). -/
theorem theorem_clique_alg {n k T B₁ M Dmax Q : ℕ} {I S₁ : Type*}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hQ : 1 ≤ Q)
    (d : Fin n → Fin n → ℝ)
    (hsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hnonneg : ∀ x y, 0 ≤ d x y)
    (x : Fin n → I) :
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    -- (1) Deterministic 2-approximation from exact APSP:
    (∀ apsp : CliqueProtocol n I S₁ B₁ (ℕ × (Fin n → ℕ)),
      UniqueIdBound M (fun u => (apsp.run x T u).1) →
      (∀ u v, (apsp.run x T u).2 v ≤ Dmax) →
      (∀ u v, ((apsp.run x T u).2 v : ℝ) / (Q : ℝ) = d u v) →
      IsKCenterSolution d k 1 2 (centerSet (((apsp.widenBits (le_max_left B₁ _)).seq T
        ((cliqueGreedyProtocol n M Dmax).widenBits (le_max_right _ _))).run x (T + k)))) ∧
    -- (2) Deterministic (2 + ε)-approximation from (1 + ε / 2)-APSP:
    (∀ (ε : ℝ) (apsp : CliqueProtocol n I S₁ B₁ (ℕ × (Fin n → ℕ))),
      UniqueIdBound M (fun u => (apsp.run x T u).1) →
      (∀ u v, (apsp.run x T u).2 v ≤ Dmax) →
      IsOneSidedApspApprox (1 + ε / 2) d (fun u v => ((apsp.run x T u).2 v : ℝ) / (Q : ℝ)) →
      IsKCenterSolution d k 1 (2 + ε) (centerSet (((apsp.widenBits (le_max_left B₁ _)).seq T
        ((cliqueGreedyProtocol n M Dmax).widenBits (le_max_right _ _))).run x (T + k)))) ∧
    -- (3) Deterministic (4 + ε)-approximation from (2 + ε / 2)-APSP:
    (∀ (ε : ℝ) (apsp : CliqueProtocol n I S₁ B₁ (ℕ × (Fin n → ℕ))),
      UniqueIdBound M (fun u => (apsp.run x T u).1) →
      (∀ u v, (apsp.run x T u).2 v ≤ Dmax) →
      IsOneSidedApspApprox (2 + ε / 2) d (fun u v => ((apsp.run x T u).2 v : ℝ) / (Q : ℝ)) →
      IsKCenterSolution d k 1 (4 + ε) (centerSet (((apsp.widenBits (le_max_left B₁ _)).seq T
        ((cliqueGreedyProtocol n M Dmax).widenBits (le_max_right _ _))).run x (T + k)))) ∧
    -- (4) Deterministic (6 + ε)-approximation from (3 + ε / 2)-APSP:
    (∀ (ε : ℝ) (apsp : CliqueProtocol n I S₁ B₁ (ℕ × (Fin n → ℕ))),
      UniqueIdBound M (fun u => (apsp.run x T u).1) →
      (∀ u v, (apsp.run x T u).2 v ≤ Dmax) →
      IsOneSidedApspApprox (3 + ε / 2) d (fun u v => ((apsp.run x T u).2 v : ℝ) / (Q : ℝ)) →
      IsKCenterSolution d k 1 (6 + ε) (centerSet (((apsp.widenBits (le_max_left B₁ _)).seq T
        ((cliqueGreedyProtocol n M Dmax).widenBits (le_max_right _ _))).run x (T + k)))) ∧
    -- (5) Randomized (2 * α)-approximation from randomized α-APSP (e.g. `O(log n)`-approx):
    (∀ (α δ : ℝ) (μApsp : RandCliqueProtocol n I S₁ B₁ (ℕ × (Fin n → ℕ))),
      RandCliqueProtocol.errorProb μApsp x T (fun out =>
        UniqueIdBound M (fun u => (out u).1) ∧
        (∀ u v, (out u).2 v ≤ Dmax) ∧
        IsOneSidedApspApprox α d (fun u v => ((out u).2 v : ℝ) / (Q : ℝ))) ≤ δ →
      RandCliqueProtocol.errorProb
        (RandCliqueProtocol.seqDet (μApsp.map (CliqueProtocol.widenBits (le_max_left B₁ _))) T
          ((cliqueGreedyProtocol n M Dmax).widenBits (le_max_right _ _))) x (T + k)
        (fun out => IsKCenterSolution d k 1 (2 * α) (centerSet out)) ≤ δ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro apsp hid hbd hexact
    have h1 := theorem_clique_reduction_det (k := k) (M := M) (Dmax := Dmax) (α := 1)
      hn hk hQ apsp hsymm htri hnonneg x hid hbd
      ⟨le_rfl, fun u v => by dsimp only; rw [hexact u v, one_mul]; exact ⟨le_rfl, le_rfl⟩⟩
    simpa only [mul_one] using h1
  · intro ε apsp hid hbd happrox
    have h1 := theorem_clique_reduction_det (k := k) (M := M) (Dmax := Dmax) (α := 1 + ε / 2)
      hn hk hQ apsp hsymm htri hnonneg x hid hbd happrox
    have heq : 2 * (1 + ε / 2) = 2 + ε := by ring
    rwa [heq] at h1
  · intro ε apsp hid hbd happrox
    have h1 := theorem_clique_reduction_det (k := k) (M := M) (Dmax := Dmax) (α := 2 + ε / 2)
      hn hk hQ apsp hsymm htri hnonneg x hid hbd happrox
    have heq : 2 * (2 + ε / 2) = 4 + ε := by ring
    rwa [heq] at h1
  · intro ε apsp hid hbd happrox
    have h1 := theorem_clique_reduction_det (k := k) (M := M) (Dmax := Dmax) (α := 3 + ε / 2)
      hn hk hQ apsp hsymm htri hnonneg x hid hbd happrox
    have heq : 2 * (3 + ε / 2) = 6 + ε := by ring
    rwa [heq] at h1
  · intro α δ μApsp herr
    exact theorem_clique_reduction_rand hn hk hQ μApsp hsymm htri hnonneg x δ herr

end CliqueTheorem5

section UnconditionalWeightedClique

/-! ### Part 4: Unconditional Weighted APSP + `2`-Approximation in `CLIQUE` & Witnesses -/

/-- A weighted adjacency matrix on `Fin n`: `some c` denotes an edge of weight `c : ℕ`, `none`
denotes absence of an edge. -/
abbrev WeightedAdj (n : ℕ) : Type := Fin n → Fin n → Option ℕ

/-- Validity of a symmetric undirected weighted graph with edge weights in `{0, ..., Wmax}`. -/
def IsValidWeightedGraph {n : ℕ} (Wmax : ℕ) (w : WeightedAdj n) : Prop :=
  (∀ u, w u u = some 0) ∧ (∀ u v, w u v = w v u) ∧ (∀ u v c, w u v = some c → c ≤ Wmax)

/-- One relaxation step of Floyd–Warshall through intermediate vertex `z`. -/
@[expose] def fwStep {n : ℕ} (d : Fin n → Fin n → WithTop ℕ) (z u v : Fin n) : WithTop ℕ :=
  min (d u v) (d u z + d z v)

/-- Floyd–Warshall DP `fwDist w m u v`: shortest-path weight from `u` to `v` using only
intermediate vertices with index `< m`. -/
@[expose] def fwDist {n : ℕ} (w : WeightedAdj n) : ℕ → Fin n → Fin n → WithTop ℕ
  | 0, u, v =>
      if u = v then (0 : ℕ)
      else match w u v with
        | none => ⊤
        | some c => (c : WithTop ℕ)
  | m + 1, u, v =>
      if hm : m < n then fwStep (fwDist w m) ⟨m, hm⟩ u v else fwDist w m u v

private theorem fwDist_self {n : ℕ} (w : WeightedAdj n) (m : ℕ) (u : Fin n) :
    fwDist w m u u = (0 : ℕ) := by
  induction m with
  | zero => simp [fwDist]
  | succ m ih =>
    unfold fwDist
    split_ifs
    · simp [fwStep, ih]
    · exact ih

private theorem fwDist_symm {n : ℕ} {w : WeightedAdj n} (hsym : ∀ u v, w u v = w v u)
    (m : ℕ) (u v : Fin n) : fwDist w m u v = fwDist w m v u := by
  induction m generalizing u v with
  | zero =>
    unfold fwDist
    by_cases h : u = v
    · subst h; simp
    · have h' : v ≠ u := Ne.symm h
      simp [h, h', hsym u v]
  | succ m ih =>
    unfold fwDist
    split_ifs with hm
    · simp only [fwStep, ih u v, ih u ⟨m, hm⟩, ih ⟨m, hm⟩ v, add_comm]
    · exact ih u v

private theorem fwDist_mono {n : ℕ} (w : WeightedAdj n) (m : ℕ) (u v : Fin n) :
    fwDist w (m + 1) u v ≤ fwDist w m u v := by
  rw [fwDist]
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

private theorem fwDist_le_edge {n : ℕ} (w : WeightedAdj n) (m : ℕ) {u v : Fin n} {c : ℕ}
    (he : w u v = some c) : fwDist w m u v ≤ (c : WithTop ℕ) := by
  induction m with
  | zero =>
    unfold fwDist
    split_ifs
    · exact_mod_cast Nat.zero_le c
    · simp [he]
  | succ m ih => exact (fwDist_mono w m u v).trans ih

private theorem fwDist_step_pivot_left {n : ℕ} (w : WeightedAdj n) {m : ℕ} (hm : m < n)
    (u : Fin n) : fwDist w (m + 1) u ⟨m, hm⟩ = fwDist w m u ⟨m, hm⟩ := by
  simp [fwDist, hm, fwStep, fwDist_self]

private theorem fwDist_step_pivot_right {n : ℕ} (w : WeightedAdj n) {m : ℕ} (hm : m < n)
    (v : Fin n) : fwDist w (m + 1) ⟨m, hm⟩ v = fwDist w m ⟨m, hm⟩ v := by
  simp [fwDist, hm, fwStep, fwDist_self]

private theorem fwDist_triangle_lt {n : ℕ} (w : WeightedAdj n) :
    ∀ (m : ℕ) (u v z : Fin n), z.val < m →
      fwDist w m u v ≤ fwDist w m u z + fwDist w m z v := by
  intro m
  induction m with
  | zero => intro _ _ z hz; omega
  | succ m ih =>
    intro u v z hz
    by_cases hm : m < n
    · let p : Fin n := ⟨m, hm⟩
      by_cases hzp : z = p
      · subst hzp
        rw [fwDist_step_pivot_left w hm u, fwDist_step_pivot_right w hm v]
        simp only [fwDist, hm, ↓reduceDIte, fwStep]
        exact min_le_right _ _
      · have hzm : z.val < m := by
          have : z.val ≠ m := fun h => hzp (Fin.ext h)
          omega
        -- Expand `fwDist w (m + 1) u z` and `fwDist w (m + 1) z v` as `min`:
        have hstep_le : ∀ a b, fwDist w (m + 1) a b ≤ fwDist w m a b := fwDist_mono w m
        have hstep_p : fwDist w (m + 1) u v ≤ fwDist w m u p + fwDist w m p v := by
          simp only [fwDist, hm, ↓reduceDIte, fwStep]; exact min_le_right _ _
        simp only [fwDist, hm, ↓reduceDIte, fwStep]
        rcases min_cases (fwDist w m u z) (fwDist w m u p + fwDist w m p z) with
          ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases min_cases (fwDist w m z v) (fwDist w m z p + fwDist w m p v) with ⟨h2, _⟩ | ⟨h2, _⟩
        · rw [h1, h2]
          exact (min_le_left _ _).trans (ih u v z hzm)
        · rw [h1, h2]
          have htri1 := ih u p z hzm
          exact (min_le_right _ _).trans (by rw [← add_assoc]; gcongr)
        · rw [h1, h2]
          have htri2 := ih p v z hzm
          exact (min_le_right _ _).trans (by rw [add_assoc]; gcongr)
        · rw [h1, h2]
          have h0 : (0 : WithTop ℕ) ≤ fwDist w m p z + fwDist w m z p := by
            have := ih p p z hzm
            rw [fwDist_self] at this
            exact this
          have hrearr :
              (fwDist w m u p + fwDist w m p z) + (fwDist w m z p + fwDist w m p v) =
              (fwDist w m u p + fwDist w m p v) + (fwDist w m p z + fwDist w m z p) := by
            ac_rfl
          rw [hrearr]
          refine (min_le_right _ _).trans ?_
          have hle := add_le_add_left h0 (fwDist w m u p + fwDist w m p v)
          rw [zero_add, add_comm (fwDist w m p z + fwDist w m z p)] at hle
          exact hle
    · have hzm : z.val < m := by have := z.isLt; omega
      simp only [fwDist, hm, ↓reduceDIte]
      exact ih u v z hzm

/-- Full triangle inequality for `fwDist w n`. -/
theorem fwDist_triangle {n : ℕ} (w : WeightedAdj n) (u z v : Fin n) :
    fwDist w n u v ≤ fwDist w n u z + fwDist w n z v :=
  fwDist_triangle_lt w n u v z z.isLt

/-- Connectivity predicate for a weighted graph: all shortest-path distances are finite and at
most `n * Wmax`. -/
def IsConnectedWeightedGraph {n : ℕ} (Wmax : ℕ) (w : WeightedAdj n) : Prop :=
  IsValidWeightedGraph Wmax w ∧ ∀ u v : Fin n, fwDist w n u v ≤ ((n * Wmax : ℕ) : WithTop ℕ)

/-- Real-valued exact shortest-path distance on a connected weighted graph `w`. -/
@[expose] def weightedGraphDist {n : ℕ} (Wmax : ℕ) (w : WeightedAdj n) (u v : Fin n) : ℝ :=
  (((fwDist w n u v).untopD (n * Wmax) : ℕ) : ℝ)

theorem weightedGraphDist_symm {n : ℕ} {Wmax : ℕ} {w : WeightedAdj n}
    (hvalid : IsValidWeightedGraph Wmax w) (u v : Fin n) :
    weightedGraphDist Wmax w u v = weightedGraphDist Wmax w v u := by
  simp only [weightedGraphDist, fwDist_symm hvalid.2.1 n u v]

theorem weightedGraphDist_nonneg {n : ℕ} (Wmax : ℕ) (w : WeightedAdj n) (u v : Fin n) :
    0 ≤ weightedGraphDist Wmax w u v :=
  Nat.cast_nonneg _

theorem weightedGraphDist_triangle {n : ℕ} {Wmax : ℕ} {w : WeightedAdj n}
    (hconn : IsConnectedWeightedGraph Wmax w) (u z v : Fin n) :
    weightedGraphDist Wmax w u v ≤
      weightedGraphDist Wmax w u z + weightedGraphDist Wmax w z v := by
  have h1 := hconn.2 u v
  have h2 := hconn.2 u z
  have h3 := hconn.2 z v
  cases huv : fwDist w n u v with
  | top => rw [huv] at h1; exact absurd h1 (not_le_of_gt (WithTop.coe_lt_top _))
  | coe a =>
    cases huz : fwDist w n u z with
    | top => rw [huz] at h2; exact absurd h2 (not_le_of_gt (WithTop.coe_lt_top _))
    | coe b =>
      cases hzv : fwDist w n z v with
      | top => rw [hzv] at h3; exact absurd h3 (not_le_of_gt (WithTop.coe_lt_top _))
      | coe c =>
        have htri := fwDist_triangle w u z v
        rw [huv, huz, hzv, ← WithTop.coe_add, WithTop.coe_le_coe] at htri
        simp only [weightedGraphDist, huv, huz, hzv, WithTop.untopD_coe]
        exact_mod_cast htri

/-- Message width in bits for `exactWeightedApspCliqueProtocol`:
`⌈log₂(Wmax + 2)⌉ + 1` (`O(log Wmax)` bits). -/
@[expose] def apspMsgWidth (Wmax : ℕ) : ℕ :=
  Nat.clog 2 (Wmax + 2) + 1

private def encodeOptWeight (Wmax : ℕ) (o : Option ℕ) : BitString (apspMsgWidth Wmax) :=
  match o with
  | none => Fin.cons false (fun _ => false)
  | some c => Fin.cons true (natToBits (Nat.clog 2 (Wmax + 2)) c)

private def decodeOptWeight (Wmax : ℕ) (bs : BitString (apspMsgWidth Wmax)) : Option ℕ :=
  if bs ⟨0, Nat.succ_pos _⟩ then
    some (bitsToNat (Nat.clog 2 (Wmax + 2)) (Fin.tail bs))
  else none

private theorem decodeOptWeight_encodeOptWeight {Wmax : ℕ} {o : Option ℕ}
    (ho : ∀ c, o = some c → c ≤ Wmax) :
    decodeOptWeight Wmax (encodeOptWeight Wmax o) = o := by
  cases o with
  | none => rfl
  | some c =>
    have hc : c < 2 ^ Nat.clog 2 (Wmax + 2) :=
      lt_of_lt_of_le (by have := ho c rfl; omega) (Nat.le_pow_clog (by omega) (Wmax + 2))
    let f : BitString (apspMsgWidth Wmax) :=
      Fin.cons (α := fun _ => Bool) true (natToBits (Nat.clog 2 (Wmax + 2)) c)
    change (if f ⟨0, Nat.succ_pos _⟩ then
      some (bitsToNat (Nat.clog 2 (Wmax + 2)) (Fin.tail f)) else none) = some c
    have hf0 : f ⟨0, Nat.succ_pos _⟩ = true := rfl
    have hft : Fin.tail f = natToBits (Nat.clog 2 (Wmax + 2)) c := Fin.tail_cons _ _
    rw [hf0, hft]
    simp [bitsToNat_natToBits _ _ hc]

/-- Local state of the unconditional deterministic `n`-round `CLIQUE` exact weighted APSP protocol.
-/
structure ExactApspState (n : ℕ) where
  /-- Node's unique identifier. -/
  myId : ℕ
  /-- Node's own incident edge-weight row. -/
  ownRow : Fin n → Option ℕ
  /-- Accumulated full weighted adjacency matrix (column `r` filled in round `r`). -/
  knownMat : WeightedAdj n

/-- Unconditional deterministic `n`-round `O(log Wmax)`-bit `CLIQUE` protocol computing exact
weighted APSP: in round `r < n`, each node `u` broadcasts `ownRow u r` to every node `v`; after
`n` rounds, every node knows the entire weighted adjacency matrix and locally computes
`fwDist knownMat n u`. -/
def exactWeightedApspCliqueProtocol (n Wmax : ℕ) :
    CliqueProtocol n (ℕ × (Fin n → Option ℕ)) (ExactApspState n) (apspMsgWidth Wmax)
      (ℕ × (Fin n → ℕ)) where
  init _ inp :=
    { myId := inp.1
      ownRow := inp.2
      knownMat := fun _ _ => none }
  send r _ s _ :=
    if hr : r < n then encodeOptWeight Wmax (s.ownRow ⟨r, hr⟩)
    else encodeOptWeight Wmax none
  recv r _ s msgs :=
    if r < n then
      { s with
        knownMat := fun a b =>
          if b.val = r then decodeOptWeight Wmax (msgs a) else s.knownMat a b }
    else s
  output u s :=
    (s.myId, fun v => (fwDist s.knownMat n u v).untopD (n * Wmax))

theorem exactWeightedApspCliqueProtocol_correct {n Wmax : ℕ}
    {id : Fin n → ℕ} {w : WeightedAdj n} (hconn : IsConnectedWeightedGraph Wmax w) (u : Fin n) :
    (exactWeightedApspCliqueProtocol n Wmax).run (fun v => (id v, w v)) n u =
      (id u, fun v => (fwDist w n u v).untopD (n * Wmax)) := by
  let P := exactWeightedApspCliqueProtocol n Wmax
  let inp : Fin n → ℕ × (Fin n → Option ℕ) := fun v => (id v, w v)
  have hinv : ∀ t : ℕ, t ≤ n → ∀ v : Fin n,
      (P.state inp t v).myId = id v ∧
      (P.state inp t v).ownRow = w v ∧
      ∀ a b : Fin n, b.val < t → (P.state inp t v).knownMat a b = w a b := by
    intro t
    induction t with
    | zero => intro _ v; exact ⟨rfl, rfl, fun _ _ hb => by omega⟩
    | succ t ih =>
      intro ht v
      have htn : t < n := by omega
      obtain ⟨hidv, hrowv, hmatv⟩ := ih (by omega) v
      have hstep : P.state inp (t + 1) v =
          { P.state inp t v with
            knownMat := fun a b =>
              if b.val = t then decodeOptWeight Wmax (P.send t a (P.state inp t a) v)
              else (P.state inp t v).knownMat a b } := by
        rw [CliqueProtocol.state_succ]
        change (if t < n then _ else P.state inp t v) = _
        simp only [htn, ↓reduceIte]
      rw [hstep]
      refine ⟨hidv, hrowv, fun a b hb => ?_⟩
      by_cases hbt : b.val = t
      · simp only [hbt, ↓reduceIte]
        have hba : b = ⟨t, htn⟩ := Fin.ext hbt
        have hsend : P.send t a (P.state inp t a) v = encodeOptWeight Wmax (w a ⟨t, htn⟩) := by
          change (if hr : t < n then encodeOptWeight Wmax ((P.state inp t a).ownRow ⟨t, hr⟩)
            else encodeOptWeight Wmax none) = _
          simp only [htn, ↓reduceDIte, (ih (by omega) a).2.1]
        rw [hsend, decodeOptWeight_encodeOptWeight (fun c hc => hconn.1.2.2 a ⟨t, htn⟩ c hc), hba]
      · simp only [hbt, ↓reduceIte]
        exact hmatv a b (by omega)
  obtain ⟨hidu, _, hmatu⟩ := hinv n le_rfl u
  have hmat_eq : (P.state inp n u).knownMat = w := by
    funext a b
    exact hmatu a b b.isLt
  change ((P.state inp n u).myId,
    fun v => (fwDist (P.state inp n u).knownMat n u v).untopD (n * Wmax)) = _
  rw [hidu, hmat_eq]

/-- **Unconditional deterministic `2`-approximation for weighted `$k$`-center in `CLIQUE`**:
Composing `exactWeightedApspCliqueProtocol` (`n` rounds) with `cliqueGreedyProtocol` (`k` rounds)
produces a deterministic `(n + k)`-round `O(log M + log (n * Wmax))`-bit `CLIQUE` protocol
computing a `2`-approximate `$k$`-center solution on EVERY connected weighted graph with unique
IDs in `{1, ..., M}` and edge weights in `{0, ..., Wmax}`. -/
theorem theorem_clique_weighted_two_approx_unconditional {n k M Wmax : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) :
    let B := max (apspMsgWidth Wmax) (cliqueMsgWidth M (n * Wmax))
    let P : CliqueProtocol n (ℕ × (Fin n → Option ℕ))
        (ExactApspState n × CliqueGreedyState n) B Bool :=
      ((exactWeightedApspCliqueProtocol n Wmax).widenBits (le_max_left _ _)).seq n
        ((cliqueGreedyProtocol n M (n * Wmax)).widenBits (le_max_right _ _))
    ∀ {id : Fin n → ℕ} {w : WeightedAdj n},
      UniqueIdBound M id →
      IsConnectedWeightedGraph Wmax w →
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      IsKCenterSolution (weightedGraphDist Wmax w) k 1 2
        (centerSet (P.run (fun u => (id u, w u)) (n + k))) := by
  intro B P id w hid hconn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h1 := (theorem_clique_alg (k := k) (T := n) (M := M) (Dmax := n * Wmax) (Q := 1)
    hn hk le_rfl (weightedGraphDist Wmax w)
    (weightedGraphDist_symm hconn.1)
    (weightedGraphDist_triangle hconn)
    (weightedGraphDist_nonneg Wmax w)
    (fun u => (id u, w u))).1 (exactWeightedApspCliqueProtocol n Wmax)
    (by
      have hrun : (fun u => ((exactWeightedApspCliqueProtocol n Wmax).run
          (fun v => (id v, w v)) n u).1) = id := by
        funext u; rw [exactWeightedApspCliqueProtocol_correct hconn u]
      rwa [hrun])
    (fun u v => by
      rw [exactWeightedApspCliqueProtocol_correct hconn u]
      dsimp only
      have hle := hconn.2 u v
      cases hfv : fwDist w n u v with
      | top => simp
      | coe c =>
        rw [hfv] at hle
        exact WithTop.coe_le_coe.mp hle)
    (fun u v => by
      rw [exactWeightedApspCliqueProtocol_correct hconn u]
      simp [weightedGraphDist])
  exact h1

/-- Joint non-vacuity witness for `theorem_clique_weighted_two_approx_unconditional`: on a concrete
non-degenerate `4`-vertex weighted cycle (`0 -1- 1 -2- 2 -1- 3 -2- 0`, `k = 2`), all hypotheses of
the unconditional `CLIQUE` `2`-approximation theorem hold simultaneously! -/
theorem clique_weighted_nonvacuity_witness :
    let w : WeightedAdj 4 := fun u v =>
      if u = v then some 0
      else if (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val then
        if (u.val + v.val) % 2 = 1 then some 1 else some 2
      else none
    UniqueIdBound 4 (fun u : Fin 4 => u.val + 1) ∧
    IsConnectedWeightedGraph 2 w ∧
    IsKCenterSolution (weightedGraphDist 2 w) 2 1 2
      (centerSet
        ((((exactWeightedApspCliqueProtocol 4 2).widenBits (le_max_left _ _)).seq 4
          ((cliqueGreedyProtocol 4 4 (4 * 2)).widenBits (le_max_right _ _))).run
          (fun u => (u.val + 1, w u)) (4 + 2))) := by
  intro w
  have hid : UniqueIdBound 4 (fun u : Fin 4 => u.val + 1) :=
    UniqueIdBound.mk (fun a b h => Fin.ext (by omega)) (fun u => by omega)
  have hvalid : IsValidWeightedGraph 2 w := by
    refine ⟨fun u => by simp [w], fun u v => ?_, fun u v c hc => ?_⟩
    · dsimp only [w]
      by_cases h : u = v
      · subst h; simp
      · have h' : v ≠ u := Ne.symm h
        simp only [h, h', ↓reduceIte, or_comm, add_comm]
    · dsimp only [w] at hc
      split_ifs at hc <;> cases hc <;> omega
  have hadj : ∀ u : Fin 4,
      fwDist w 4 u ⟨(u.val + 1) % 4, Nat.mod_lt _ (by omega)⟩ ≤ (2 : WithTop ℕ) := by
    intro u
    have hne : u ≠ ⟨(u.val + 1) % 4, Nat.mod_lt _ (by omega)⟩ := by
      intro h
      have hval := congrArg Fin.val h
      dsimp only at hval
      have hu4 := u.isLt
      omega
    by_cases hp : (u.val + (u.val + 1) % 4) % 2 = 1
    · have he : w u ⟨(u.val + 1) % 4, Nat.mod_lt _ (by omega)⟩ = some 1 := by
        simp [w, hne, hp]
      exact (fwDist_le_edge w 4 he).trans (by exact_mod_cast (show 1 ≤ 2 by omega))
    · have he : w u ⟨(u.val + 1) % 4, Nat.mod_lt _ (by omega)⟩ = some 2 := by
        simp [w, hne, hp]
      exact fwDist_le_edge w 4 he
  have hconn : IsConnectedWeightedGraph 2 w := by
    refine ⟨hvalid, fun u v => ?_⟩
    have hstep : ∀ d : ℕ, d ≤ 4 →
        fwDist w 4 u ⟨(u.val + d) % 4, Nat.mod_lt _ (by omega)⟩ ≤ ((2 * d : ℕ) : WithTop ℕ) := by
      intro d
      induction d with
      | zero =>
        intro _
        have hmod : (⟨(u.val + 0) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = u :=
          Fin.ext (by simp [Nat.mod_eq_of_lt u.isLt])
        rw [hmod, fwDist_self]
      | succ d ih =>
        intro hd
        let mid : Fin 4 := ⟨(u.val + d) % 4, Nat.mod_lt _ (by omega)⟩
        let nxt : Fin 4 := ⟨(u.val + (d + 1)) % 4, Nat.mod_lt _ (by omega)⟩
        have hnxt : nxt = ⟨(mid.val + 1) % 4, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp [mid, nxt]; omega
        have h1 := ih (by omega)
        have h2 := hadj mid
        rw [← hnxt] at h2
        calc fwDist w 4 u nxt
            ≤ fwDist w 4 u mid + fwDist w 4 mid nxt := fwDist_triangle w u mid nxt
          _ ≤ ((2 * d : ℕ) : WithTop ℕ) + ((2 : ℕ) : WithTop ℕ) := add_le_add h1 h2
          _ = ((2 * (d + 1) : ℕ) : WithTop ℕ) :=
              (WithTop.coe_add (2 * d) 2).symm.trans
                (congrArg ((↑) : ℕ → WithTop ℕ) (show 2 * d + 2 = 2 * (d + 1) by omega))
    let d : ℕ := (v.val + 4 - u.val) % 4
    have hv_eq : v = ⟨(u.val + d) % 4, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp [d]; omega
    rw [hv_eq]
    exact (hstep d (by omega)).trans (by exact_mod_cast (show 2 * d ≤ 4 * 2 by omega))
  exact ⟨hid, hconn,
    theorem_clique_weighted_two_approx_unconditional (n := 4) (k := 2) (M := 4) (Wmax := 2)
      (by omega) (by omega) hid hconn⟩

end UnconditionalWeightedClique

end Papers.arxiv_2407_18031
