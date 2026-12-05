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
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Sort
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 (Lower Bound): Theorem 1 in `LOCAL` and Case-1 Witnesses (`arXiv:2407.18031`)

Formalization of Theorem 1 (`thm:lower:bound:local`, `main.tex:343–426`) of Leyla Biabani and
Ami Paz, *"$k$-Center Clustering in Distributed Models"* (`arXiv:2407.18031`):

* Exact cycle metric and `k`-center optimal radius bound on `SimpleGraph.cycleGraph (m + 3)`.
* Cycle locality (`portProtocol_cycle_local_eq`) and the rearrangement lower bound
  (`local_cycle_rearrangement_bound`) for arbitrary deterministic `t`-round `PortProtocol`s.
* **Sharp Repaired Theorem 1 (`theorem_local_lower_bound`, `theorem_local_lower_bound_broadcast`)**:
  `α ≥ k - (k^2 + k * (β * k - 1) * (2 * t + 1)) / (n + k - 1)` for all `t : ℕ`, `k ≥ 1`, `β ≥ 1`,
  `α ≥ 0`, `n ≥ 3` with `n > 2 * β * k * t`.
* **Exact Literal Formula under Even Gap Parity (`theorem_local_lower_bound_even`)**: recovers
  denominator `n + k` whenever `2 ∣ (n - (⌊β * k⌋₊ - 1) * (2 * t + 1))`.
* **Case-1 Counterexamples (`theorem_local_lb_cycle_counterexample`,
  `theorem_local_lb_all_graphs_counterexample`)**: concrete 0-round protocols demonstrating why
  omitting `⌊L / 2⌋` for odd arc lengths in `main.tex:406` makes denominator `n + k` false by `1`.

## Main definitions

* `Papers.«arxiv-2407.18031».cycleDist`: exact shortest-path distance on `C_n`.
* `Papers.«arxiv-2407.18031».zeroRoundThresholdProtocol`: 0-round threshold `LOCAL` protocol
  witnessing the odd-length floor counterexamples and joint non-vacuity of Theorem 1.

## Main results

* `Papers.«arxiv-2407.18031».cycleGraph_dist_eq`: `(cycleGraph (m + 3)).dist = cycleDist`.
* `Papers.«arxiv-2407.18031».optRadius_cycleGraph_le`: tight upper bound on `optRadius` for `C_n`.
* `Papers.«arxiv-2407.18031».portProtocol_cycle_local_eq`: `t`-hop locality on `C_n`.
* `Papers.«arxiv-2407.18031».local_cycle_rearrangement_bound`: core cycle rearrangement lower bound.
* `Papers.«arxiv-2407.18031».theorem_local_lower_bound`: sharp repaired Theorem 1.
* `Papers.«arxiv-2407.18031».theorem_local_lower_bound_broadcast`: broadcast corollary.
* `Papers.«arxiv-2407.18031».theorem_local_lower_bound_even`: exact original formula under even
  gap parity.
* `Papers.«arxiv-2407.18031».theorem_local_lb_cycle_counterexample`,
  `Papers.«arxiv-2407.18031».theorem_local_lb_all_graphs_counterexample`: compiling witnesses for
  `## Formalization Notes`.

## References

* L. Biabani and A. Paz, *$k$-Center Clustering in Distributed Models*, `arXiv:2407.18031`, 2024.
-/

public section

namespace Papers.arxiv_2407_18031

open Cslib Cslib.Algorithms.Lean.KCenter Cslib.Distributed.LocalGraph

section LocalLower

private theorem fin_ofNat_zero {m : ℕ} : Fin.ofNat (m + 3) 0 = 0 := rfl

private theorem fin_ofNat_one {m : ℕ} : Fin.ofNat (m + 3) 1 = 1 := rfl

private theorem fin_ofNat_succ {m d : ℕ} :
    Fin.ofNat (m + 3) (d + 1) = Fin.ofNat (m + 3) d + 1 := by
  apply Fin.ext
  change (d + 1) % (m + 3) = (d % (m + 3) + 1 % (m + 3)) % (m + 3)
  simp [Nat.add_mod]

private theorem fin_ofNat_val_eq {m : ℕ} (x : Fin (m + 3)) :
    Fin.ofNat (m + 3) x.val = x := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt x.isLt

/-- Shortest distance on the cycle graph `C_n`. -/
@[expose] def cycleDist {n : ℕ} (u v : Fin n) : ℕ :=
  min (u - v).val (v - u).val

private theorem fin_sub_val_eq {n : ℕ} (x y : Fin n) :
    (x - y).val = if y.val ≤ x.val then x.val - y.val else n + x.val - y.val := by
  rw [Fin.sub_def]
  dsimp only
  split_ifs with hle
  · have : n - y.val + x.val = (x.val - y.val) + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have : n - y.val + x.val = n + x.val - y.val := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]

private theorem cycleDist_self {n : ℕ} (u : Fin n) : cycleDist u u = 0 := by
  have h : (u - u).val = 0 := by rw [fin_sub_val_eq]; simp
  simp [cycleDist, h]

private theorem cycleDist_comm {n : ℕ} (u v : Fin n) : cycleDist u v = cycleDist v u := by
  simp [cycleDist, min_comm]

private theorem cycleDist_le_of_adj {m : ℕ} {w u v : Fin (m + 3)}
    (hadj : (SimpleGraph.cycleGraph (m + 3)).Adj u v) :
    cycleDist w v ≤ cycleDist w u + 1 := by
  have hstep : ∀ x : Fin (m + 3),
      min (x + 1).val (-(x + 1)).val ≤ min x.val (-x).val + 1 ∧
      min (x - 1).val (-(x - 1)).val ≤ min x.val (-x).val + 1 := by
    intro x
    have hx : x.val < m + 3 := x.isLt
    have hneg : ∀ y : Fin (m + 3), (-y).val = if y.val = 0 then 0 else m + 3 - y.val := by
      intro y
      have h0 : (-y : Fin (m + 3)) = (0 : Fin (m + 3)) - y := by abel
      rw [h0, fin_sub_val_eq]
      simp only [Fin.val_zero, Nat.le_zero, Nat.zero_sub, add_zero]
    have hadd : (x + 1).val = if x.val + 1 = m + 3 then 0 else x.val + 1 := by
      change (x.val + 1 % (m + 3)) % (m + 3) = _
      rw [Nat.mod_eq_of_lt (by omega : 1 < m + 3)]
      split_ifs with h
      · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    have hsub : (x - 1).val = if x.val = 0 then m + 2 else x.val - 1 := by
      rw [fin_sub_val_eq]
      have h1 : (1 : Fin (m + 3)).val = 1 := by
        change 1 % (m + 3) = 1
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1]
      split_ifs <;> omega
    constructor
    · rw [hneg (x + 1), hneg x, hadd]
      split_ifs <;> omega
    · rw [hneg (x - 1), hneg x, hsub]
      split_ifs <;> omega
  rcases SimpleGraph.cycleGraph_adj.mp hadj with huv | hvu
  · have hvu' : v = u - 1 := by
      have := congrArg (fun z => z + v - 1) huv
      simpa [sub_eq_add_neg, add_assoc] using this.symm
    have h1 : w - v = (w - u) + 1 := by rw [hvu']; abel
    have h2 : v - w = -((w - u) + 1) := by rw [hvu']; abel
    have h3 : u - w = -(w - u) := by abel
    rw [cycleDist, cycleDist, h1, h2, h3]
    exact (hstep (w - u)).1
  · have hvu' : v = u + 1 := by
      have := congrArg (fun z => z + u) hvu
      simpa [sub_eq_add_neg, add_assoc, add_comm] using this
    have h1 : w - v = (w - u) - 1 := by rw [hvu']; abel
    have h2 : v - w = -((w - u) - 1) := by rw [hvu']; abel
    have h3 : u - w = -(w - u) := by abel
    rw [cycleDist, cycleDist, h1, h2, h3]
    exact (hstep (w - u)).2

private def cycleWalkAdd {m : ℕ} :
    ∀ (u : Fin (m + 3)) (d : ℕ),
      (SimpleGraph.cycleGraph (m + 3)).Walk u (u + Fin.ofNat (m + 3) d)
  | u, 0 => (SimpleGraph.Walk.nil).copy rfl (by rw [fin_ofNat_zero, add_zero])
  | u, d + 1 =>
    have hadj : (SimpleGraph.cycleGraph (m + 3)).Adj u (u + 1) :=
      SimpleGraph.cycleGraph_adj.mpr (Or.inr (add_sub_cancel_left u 1))
    (SimpleGraph.Walk.cons hadj (cycleWalkAdd (u + 1) d)).copy rfl
      (by rw [fin_ofNat_succ]; abel)

private theorem cycleWalkAdd_length {m : ℕ} (u : Fin (m + 3)) (d : ℕ) :
    (cycleWalkAdd u d).length = d := by
  induction d generalizing u with
  | zero => simp [cycleWalkAdd]
  | succ d ih =>
    simp [cycleWalkAdd, ih]

private def cycleWalkSub {m : ℕ} :
    ∀ (u : Fin (m + 3)) (d : ℕ),
      (SimpleGraph.cycleGraph (m + 3)).Walk u (u - Fin.ofNat (m + 3) d)
  | u, 0 => (SimpleGraph.Walk.nil).copy rfl (by rw [fin_ofNat_zero, sub_zero])
  | u, d + 1 =>
    have hadj : (SimpleGraph.cycleGraph (m + 3)).Adj u (u - 1) :=
      SimpleGraph.cycleGraph_adj.mpr (Or.inl (sub_sub_cancel u 1))
    (SimpleGraph.Walk.cons hadj (cycleWalkSub (u - 1) d)).copy rfl
      (by rw [fin_ofNat_succ]; abel)

private theorem cycleWalkSub_length {m : ℕ} (u : Fin (m + 3)) (d : ℕ) :
    (cycleWalkSub u d).length = d := by
  induction d generalizing u with
  | zero => simp [cycleWalkSub]
  | succ d ih =>
    simp [cycleWalkSub, ih]

/-- Exact shortest-path distance formula on the cycle graph `C_{m+3}`. -/
theorem cycleGraph_dist_eq {m : ℕ} (u v : Fin (m + 3)) :
    (SimpleGraph.cycleGraph (m + 3)).dist u v = cycleDist u v := by
  have hconn : (SimpleGraph.cycleGraph (m + 3)).Connected :=
    SimpleGraph.connected_cycleGraph_add_one
  apply le_antisymm
  · rw [cycleDist, le_min_iff]
    constructor
    · let hw : (SimpleGraph.cycleGraph (m + 3)).Walk u v :=
        (cycleWalkSub u (u - v).val).copy rfl (by rw [fin_ofNat_val_eq]; abel)
      have hle := (SimpleGraph.cycleGraph (m + 3)).dist_le hw
      simpa [hw, cycleWalkSub_length] using hle
    · let hw : (SimpleGraph.cycleGraph (m + 3)).Walk u v :=
        (cycleWalkAdd u (v - u).val).copy rfl (by rw [fin_ofNat_val_eq]; abel)
      have hle := (SimpleGraph.cycleGraph (m + 3)).dist_le hw
      simpa [hw, cycleWalkAdd_length] using hle
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
    rw [← hp]
    suffices h : ∀ {a b : Fin (m + 3)} (q : (SimpleGraph.cycleGraph (m + 3)).Walk a b),
        cycleDist a b ≤ q.length from h p
    intro a b q
    induction q with
    | nil => simp [cycleDist_self]
    | @cons x y z hxy q ih =>
      have h1 := cycleDist_le_of_adj (w := z) hxy.symm
      rw [cycleDist_comm z x, cycleDist_comm z y] at h1
      simp only [SimpleGraph.Walk.length_cons]
      omega

/-- Optimal `k`-center radius upper bound on the cycle graph `C_{m+3}` (`main.tex:408–412`):
`optRadius (cycleGraph (m + 3)).dist k ≤ (m + 3 + k - 1) / (2 * k)` for all `k ≥ 1`. -/
theorem optRadius_cycleGraph_le {m k : ℕ} (hk : 1 ≤ k) :
    optRadius (SimpleGraph.cycleGraph (m + 3)).dist k ≤
      (((m + 3 + k - 1) / (2 * k) : ℕ) : WithTop ℕ) := by
  let r := (m + 3 + k - 1) / (2 * k)
  have hcover_len : m + 3 ≤ k * (2 * r + 1) := by
    have hdiv := Nat.div_add_mod (m + 3 + k - 1) (2 * k)
    have hmod : (m + 3 + k - 1) % (2 * k) < 2 * k := Nat.mod_lt _ (by omega)
    have hmul : k * (2 * r + 1) = (2 * k) * r + k := by ring
    dsimp only [r] at hmul ⊢
    omega
  let c : Fin k → Fin (m + 3) := fun i =>
    ⟨min (i.val * (2 * r + 1) + r) (m + 2), by omega⟩
  let S : Finset (Fin (m + 3)) := Finset.univ.image c
  have hScard : S.card ≤ k := by
    calc S.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := Fintype.card_fin k
  refine optRadius_le_iff.mpr ⟨S, hScard, radius_le_coe_iff.mpr fun v => ?_⟩
  have hpos : 0 < 2 * r + 1 := by omega
  let q := v.val / (2 * r + 1)
  have hq_lt : q < k := by
    have hmul : q * (2 * r + 1) ≤ v.val := Nat.div_mul_le_self v.val (2 * r + 1)
    by_contra hge
    push Not at hge
    have : k * (2 * r + 1) ≤ q * (2 * r + 1) := Nat.mul_le_mul_right _ hge
    omega
  refine ⟨c ⟨q, hq_lt⟩, Finset.mem_image_of_mem c (Finset.mem_univ _), ?_⟩
  rw [cycleGraph_dist_eq]
  have hv_lo : q * (2 * r + 1) ≤ v.val := Nat.div_mul_le_self v.val (2 * r + 1)
  have hv_hi : v.val < q * (2 * r + 1) + (2 * r + 1) := Nat.lt_div_mul_add hpos
  have hdiff_le : v.val - (c ⟨q, hq_lt⟩).val ≤ r ∧ (c ⟨q, hq_lt⟩).val - v.val ≤ r := by
    dsimp [c]
    by_cases hle : q * (2 * r + 1) + r ≤ m + 2
    · rw [min_eq_left hle]; omega
    · rw [min_eq_right (by omega)]; have := v.isLt; omega
  have hcycle_le_abs : ∀ a b : Fin (m + 3),
      cycleDist a b ≤ max (a.val - b.val) (b.val - a.val) := by
    intro a b
    rw [cycleDist]
    by_cases h : a.val ≤ b.val
    · have hba : (b - a).val = b.val - a.val := by rw [fin_sub_val_eq]; simp only [h, ↓reduceIte]
      exact (Nat.min_le_right _ _).trans (by omega)
    · have hab : (a - b).val = a.val - b.val := by
        rw [fin_sub_val_eq]; simp only [show b.val ≤ a.val by omega, ↓reduceIte]
      exact (Nat.min_le_left _ _).trans (by omega)
  exact (hcycle_le_abs v (c ⟨q, hq_lt⟩)).trans (max_le hdiff_le.1 hdiff_le.2)

/-- Port-0 and port-1 neighbors under `cycleGraphPortNumbering m`. -/
private theorem cyclePort_symm_zero {m : ℕ} (u : Fin (m + 3))
    (h0 : 0 < (SimpleGraph.cycleGraph (m + 3)).degree u) :
    (((cycleGraphPortNumbering m).port u).symm ⟨0, h0⟩).1 = u + 1 := by
  simp [cycleGraphPortNumbering]

private theorem cyclePort_symm_one {m : ℕ} (u : Fin (m + 3))
    (h1 : 1 < (SimpleGraph.cycleGraph (m + 3)).degree u) :
    (((cycleGraphPortNumbering m).port u).symm ⟨1, h1⟩).1 = u - 1 := by
  simp [cycleGraphPortNumbering]

private theorem cyclePort_add_one_back {m : ℕ} (u : Fin (m + 3))
    (h : (SimpleGraph.cycleGraph (m + 3)).Adj (u + 1) u) :
    (((cycleGraphPortNumbering m).port (u + 1)) ⟨u, h⟩).val = 1 := by
  dsimp [cycleGraphPortNumbering]
  have hne : u ≠ (u + 1) + 1 := by
    intro heq
    have h2 : ((1 : Fin (m + 3)) + 1) = 0 := by
      have := congrArg (fun z => z - u) heq
      have hsub : (u + 1) + 1 - u = (1 : Fin (m + 3)) + 1 := by abel
      rw [sub_self, hsub] at this
      exact this.symm
    have hval := congrArg Fin.val h2
    change (1 % (m + 3) + 1 % (m + 3)) % (m + 3) = 0 at hval
    rw [Nat.mod_eq_of_lt (by omega : 1 < m + 3), Nat.mod_eq_of_lt (by omega : 1 + 1 < m + 3)]
      at hval
    omega
  simp [hne]

private theorem cyclePort_sub_one_back {m : ℕ} (u : Fin (m + 3))
    (h : (SimpleGraph.cycleGraph (m + 3)).Adj (u - 1) u) :
    (((cycleGraphPortNumbering m).port (u - 1)) ⟨u, h⟩).val = 0 := by
  dsimp [cycleGraphPortNumbering]
  simp

/-- Locality lemma on `cycleGraph (m + 3)`: any deterministic `PortProtocol` running for `t`
rounds produces the exact same state at `u₁` (on input `x₁`) and `u₂` (on input `x₂`) whenever
the distance-`t` windows around `u₁` and `u₂` agree. -/
theorem portProtocol_cycle_local_eq {m : ℕ} {I S M O : Type*}
    (P : PortProtocol I S M O) (x₁ x₂ : Fin (m + 3) → I) :
    ∀ (t : ℕ) (u₁ u₂ : Fin (m + 3)),
      (∀ d : ℕ, d ≤ t →
        x₁ (u₁ + Fin.ofNat (m + 3) d) = x₂ (u₂ + Fin.ofNat (m + 3) d) ∧
        x₁ (u₁ - Fin.ofNat (m + 3) d) = x₂ (u₂ - Fin.ofNat (m + 3) d)) →
      P.state (cycleGraphPortNumbering m) x₁ t u₁ =
        P.state (cycleGraphPortNumbering m) x₂ t u₂ := by
  intro t
  induction t with
  | zero =>
    intro u₁ u₂ hwin
    have h0 := (hwin 0 le_rfl).1
    rw [fin_ofNat_zero, add_zero, add_zero] at h0
    simp only [PortProtocol.state_zero, SimpleGraph.cycleGraph_degree_three_le, h0]
  | succ t ih =>
    intro u₁ u₂ hwin
    rw [PortProtocol.state_succ, PortProtocol.state_succ]
    have hdeg1 : (SimpleGraph.cycleGraph (m + 3)).degree u₁ = 2 :=
      SimpleGraph.cycleGraph_degree_three_le
    have hdeg2 : (SimpleGraph.cycleGraph (m + 3)).degree u₂ = 2 :=
      SimpleGraph.cycleGraph_degree_three_le
    have hself : P.state (cycleGraphPortNumbering m) x₁ t u₁ =
        P.state (cycleGraphPortNumbering m) x₂ t u₂ :=
      ih u₁ u₂ fun d hd => hwin d (by omega)
    have hsucc : P.state (cycleGraphPortNumbering m) x₁ t (u₁ + 1) =
        P.state (cycleGraphPortNumbering m) x₂ t (u₂ + 1) := by
      refine ih (u₁ + 1) (u₂ + 1) fun d hd => ⟨?_, ?_⟩
      · have h := (hwin (d + 1) (by omega)).1
        have hl : u₁ + 1 + Fin.ofNat (m + 3) d = u₁ + Fin.ofNat (m + 3) (d + 1) := by
          rw [fin_ofNat_succ]; abel
        have hr : u₂ + 1 + Fin.ofNat (m + 3) d = u₂ + Fin.ofNat (m + 3) (d + 1) := by
          rw [fin_ofNat_succ]; abel
        rw [hl, hr]; exact h
      · cases d with
        | zero =>
          have h := (hwin 1 (by omega)).1
          rw [fin_ofNat_one] at h
          rw [fin_ofNat_zero, sub_zero, sub_zero]
          exact h
        | succ d =>
          have h := (hwin d (by omega)).2
          have hl : u₁ + 1 - Fin.ofNat (m + 3) (d + 1) = u₁ - Fin.ofNat (m + 3) d := by
            rw [fin_ofNat_succ]; abel
          have hr : u₂ + 1 - Fin.ofNat (m + 3) (d + 1) = u₂ - Fin.ofNat (m + 3) d := by
            rw [fin_ofNat_succ]; abel
          rw [hl, hr]; exact h
    have hpred : P.state (cycleGraphPortNumbering m) x₁ t (u₁ - 1) =
        P.state (cycleGraphPortNumbering m) x₂ t (u₂ - 1) := by
      refine ih (u₁ - 1) (u₂ - 1) fun d hd => ⟨?_, ?_⟩
      · cases d with
        | zero =>
          have h := (hwin 1 (by omega)).2
          rw [fin_ofNat_one] at h
          rw [fin_ofNat_zero, add_zero, add_zero]
          exact h
        | succ d =>
          have h := (hwin d (by omega)).1
          have hl : u₁ - 1 + Fin.ofNat (m + 3) (d + 1) = u₁ + Fin.ofNat (m + 3) d := by
            rw [fin_ofNat_succ]; abel
          have hr : u₂ - 1 + Fin.ofNat (m + 3) (d + 1) = u₂ + Fin.ofNat (m + 3) d := by
            rw [fin_ofNat_succ]; abel
          rw [hl, hr]; exact h
      · have h := (hwin (d + 1) (by omega)).2
        have hl : u₁ - 1 - Fin.ofNat (m + 3) d = u₁ - Fin.ofNat (m + 3) (d + 1) := by
          rw [fin_ofNat_succ]; abel
        have hr : u₂ - 1 - Fin.ofNat (m + 3) d = u₂ - Fin.ofNat (m + 3) (d + 1) := by
          rw [fin_ofNat_succ]; abel
        rw [hl, hr]; exact h
    have hrec : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) {s₁ s₂ : S} (hs : s₁ = s₂)
        {f₁ : Fin d₁ → M} {f₂ : Fin d₂ → M}
        (hf : ∀ (i₁ : Fin d₁) (i₂ : Fin d₂), i₁.val = i₂.val → f₁ i₁ = f₂ i₂),
        P.recv t d₁ s₁ f₁ = P.recv t d₂ s₂ f₂ := by
      intro d₁ d₂ hd s₁ s₂ hs f₁ f₂ hf
      subst hd hs
      exact congrArg _ (funext fun i => hf i i rfl)
    have hsend : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) {s₁ s₂ : S} (hs : s₁ = s₂)
        {j₁ : Fin d₁} {j₂ : Fin d₂} (hj : j₁.val = j₂.val),
        P.send t d₁ s₁ j₁ = P.send t d₂ s₂ j₂ := by
      intro d₁ d₂ hd s₁ s₂ hs j₁ j₂ hj
      subst hd hs
      cases Fin.ext hj
      rfl
    refine hrec (hdeg1.trans hdeg2.symm) hself fun i₁ i₂ hi => ?_
    have hi1 : i₁.val < 2 := hdeg1 ▸ i₁.isLt
    have hcases : i₁.val = 0 ∨ i₁.val = 1 := by omega
    rcases hcases with hi10 | hi11
    · have hi20 : i₂.val = 0 := hi.symm.trans hi10
      have hw1 : (((cycleGraphPortNumbering m).port u₁).symm i₁).1 = u₁ + 1 := by
        have : i₁ = ⟨0, by omega⟩ := Fin.ext hi10
        rw [this]; exact cyclePort_symm_zero u₁ _
      have hw2 : (((cycleGraphPortNumbering m).port u₂).symm i₂).1 = u₂ + 1 := by
        have : i₂ = ⟨0, by omega⟩ := Fin.ext hi20
        rw [this]; exact cyclePort_symm_zero u₂ _
      refine hsend (by rw [SimpleGraph.cycleGraph_degree_three_le,
          SimpleGraph.cycleGraph_degree_three_le]) (by rw [hw1, hw2, hsucc]) ?_
      have hb1 : (((cycleGraphPortNumbering m).port
          (((cycleGraphPortNumbering m).port u₁).symm i₁).1)
          ⟨u₁, SimpleGraph.Adj.symm
            (show (SimpleGraph.cycleGraph (m + 3)).Adj u₁ _ from
              (((cycleGraphPortNumbering m).port u₁).symm i₁).2)⟩).val = 1 := by
        have hport_eq : ∀ {w : Fin (m + 3)} (hw : w = u₁ + 1)
            (ha : u₁ ∈ (SimpleGraph.cycleGraph (m + 3)).neighborSet w),
            (((cycleGraphPortNumbering m).port w) ⟨u₁, ha⟩).val = 1 := by
          intro w hw ha; subst hw
          exact cyclePort_add_one_back u₁ ha
        exact hport_eq hw1 _
      have hb2 : (((cycleGraphPortNumbering m).port
          (((cycleGraphPortNumbering m).port u₂).symm i₂).1)
          ⟨u₂, SimpleGraph.Adj.symm
            (show (SimpleGraph.cycleGraph (m + 3)).Adj u₂ _ from
              (((cycleGraphPortNumbering m).port u₂).symm i₂).2)⟩).val = 1 := by
        have hport_eq : ∀ {w : Fin (m + 3)} (hw : w = u₂ + 1)
            (ha : u₂ ∈ (SimpleGraph.cycleGraph (m + 3)).neighborSet w),
            (((cycleGraphPortNumbering m).port w) ⟨u₂, ha⟩).val = 1 := by
          intro w hw ha; subst hw
          exact cyclePort_add_one_back u₂ ha
        exact hport_eq hw2 _
      rw [hb1, hb2]
    · have hi21 : i₂.val = 1 := hi.symm.trans hi11
      have hw1 : (((cycleGraphPortNumbering m).port u₁).symm i₁).1 = u₁ - 1 := by
        have : i₁ = ⟨1, by omega⟩ := Fin.ext hi11
        rw [this]; exact cyclePort_symm_one u₁ _
      have hw2 : (((cycleGraphPortNumbering m).port u₂).symm i₂).1 = u₂ - 1 := by
        have : i₂ = ⟨1, by omega⟩ := Fin.ext hi21
        rw [this]; exact cyclePort_symm_one u₂ _
      refine hsend (by rw [SimpleGraph.cycleGraph_degree_three_le,
          SimpleGraph.cycleGraph_degree_three_le]) (by rw [hw1, hw2, hpred]) ?_
      have hb1 : (((cycleGraphPortNumbering m).port
          (((cycleGraphPortNumbering m).port u₁).symm i₁).1)
          ⟨u₁, SimpleGraph.Adj.symm
            (show (SimpleGraph.cycleGraph (m + 3)).Adj u₁ _ from
              (((cycleGraphPortNumbering m).port u₁).symm i₁).2)⟩).val = 0 := by
        have hport_eq : ∀ {w : Fin (m + 3)} (hw : w = u₁ - 1)
            (ha : u₁ ∈ (SimpleGraph.cycleGraph (m + 3)).neighborSet w),
            (((cycleGraphPortNumbering m).port w) ⟨u₁, ha⟩).val = 0 := by
          intro w hw ha; subst hw
          exact cyclePort_sub_one_back u₁ ha
        exact hport_eq hw1 _
      have hb2 : (((cycleGraphPortNumbering m).port
          (((cycleGraphPortNumbering m).port u₂).symm i₂).1)
          ⟨u₂, SimpleGraph.Adj.symm
            (show (SimpleGraph.cycleGraph (m + 3)).Adj u₂ _ from
              (((cycleGraphPortNumbering m).port u₂).symm i₂).2)⟩).val = 0 := by
        have hport_eq : ∀ {w : Fin (m + 3)} (hw : w = u₂ - 1)
            (ha : u₂ ∈ (SimpleGraph.cycleGraph (m + 3)).neighborSet w),
            (((cycleGraphPortNumbering m).port w) ⟨u₂, ha⟩).val = 0 := by
          intro w hw ha; subst hw
          exact cyclePort_sub_one_back u₂ ha
        exact hport_eq hw2 _
      rw [hb1, hb2]

/-- Shift invariance on `cycleGraph (m + 3)`. -/
private theorem portProtocol_cycle_shift {m : ℕ} {I S M O : Type*}
    (P : PortProtocol I S M O) (x : Fin (m + 3) → I) (s : Fin (m + 3)) (t : ℕ)
    (u : Fin (m + 3)) :
    P.run (cycleGraphPortNumbering m) (fun i => x (i + s)) t u =
      P.run (cycleGraphPortNumbering m) x t (u + s) := by
  refine congrArg P.output (portProtocol_cycle_local_eq P _ x t u (u + s) fun d _ => ⟨?_, ?_⟩)
  · congr 1; abel
  · congr 1; abel

/-- Midpoint distance lower bound on a cycle arc with no centers in its interior. -/
private theorem exists_far_from_interval_cycle {m a b : ℕ} (hab : a ≤ b) (hb : b < m + 3) :
    let L := m + 3 - (b - a)
    ∃ v : Fin (m + 3), ∀ p : Fin (m + 3), a ≤ p.val → p.val ≤ b → L / 2 ≤ cycleDist v p := by
  intro L
  let q := L / 2
  have h2q : 2 * q ≤ L := Nat.mul_div_le L 2
  refine ⟨⟨(b + q) % (m + 3), Nat.mod_lt _ (by omega)⟩, fun p hpa hpb => ?_⟩
  rw [cycleDist, le_min_iff]
  by_cases hwrap : b + q < m + 3
  · have hv : ((⟨(b + q) % (m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (m + 3))).val = b + q :=
      Nat.mod_eq_of_lt hwrap
    rw [fin_sub_val_eq, fin_sub_val_eq, hv]
    split_ifs <;> omega
  · have hv : ((⟨(b + q) % (m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (m + 3))).val =
        b + q - (m + 3) := by
      change (b + q) % (m + 3) = b + q - (m + 3)
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [fin_sub_val_eq, fin_sub_val_eq, hv]
    split_ifs <;> omega

/-- Existence of a cyclic gap of length at least `2 * t + 1` among `k'` centers when
`2 * k' * t < n`. -/
private theorem exists_large_cyclic_gap {m t : ℕ} {C : Finset (Fin (m + 3))} (hC : C.Nonempty)
    (hn : 2 * C.card * t < m + 3) :
    ∃ s : Fin (m + 3), ∀ c ∈ C, t ≤ (c - s).val ∧ (c - s).val + t < m + 3 := by
  let n := m + 3
  let k' := C.card
  have hk'_pos : 0 < k' := Finset.card_pos.mpr hC
  let e := C.orderEmbOfFin rfl
  let gap : Fin k' → ℕ := fun i =>
    if h : i.val + 1 < k' then
      (e ⟨i.val + 1, h⟩).val - (e i).val
    else
      n + (e ⟨0, hk'_pos⟩).val - (e i).val
  have hsum : ∑ i : Fin k', gap i = n := by
    have htele : ∀ j : ℕ, (hj : j < k') →
        ∑ i ∈ Finset.univ.filter (fun x : Fin k' => x.val < j), gap i =
          (e ⟨j, hj⟩).val - (e ⟨0, hk'_pos⟩).val := by
      intro j
      induction j with
      | zero =>
        intro hj
        simp
      | succ j ih =>
        intro hj
        have hflt : Finset.univ.filter (fun x : Fin k' => x.val < j + 1) =
            insert ⟨j, by omega⟩ (Finset.univ.filter (fun x : Fin k' => x.val < j)) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hflt, Finset.sum_insert (by simp), ih (by omega)]
        have hgapj : gap ⟨j, by omega⟩ = (e ⟨j + 1, hj⟩).val - (e ⟨j, by omega⟩).val := by
          simp [gap, hj]
        rw [hgapj]
        have h0j : (e ⟨0, hk'_pos⟩).val ≤ (e ⟨j, by omega⟩).val :=
          e.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j))
        have hjj : (e ⟨j, by omega⟩).val ≤ (e ⟨j + 1, hj⟩).val :=
          e.monotone (Fin.mk_le_mk.mpr (Nat.le_succ j))
        omega
    have hsplit : (Finset.univ : Finset (Fin k')) =
        insert ⟨k' - 1, by omega⟩
          (Finset.univ.filter (fun x : Fin k' => x.val < k' - 1)) := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
        Fin.ext_iff, true_iff]; omega
    rw [hsplit, Finset.sum_insert (by simp), htele (k' - 1) (by omega)]
    have hlast : gap ⟨k' - 1, by omega⟩ =
        n + (e ⟨0, hk'_pos⟩).val - (e ⟨k' - 1, by omega⟩).val := by
      have hnot : ¬((k' - 1) + 1 < k') := by omega
      simp [gap, hnot]
    rw [hlast]
    have h0last : (e ⟨0, hk'_pos⟩).val ≤ (e ⟨k' - 1, by omega⟩).val :=
      e.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hlt : (e ⟨k' - 1, by omega⟩).val < n := (e ⟨k' - 1, by omega⟩).isLt
    omega
  have hex : ∃ i : Fin k', 2 * t + 1 ≤ gap i := by
    by_contra hall
    push Not at hall
    have hle : ∑ i : Fin k', gap i ≤ ∑ _i : Fin k', (2 * t) :=
      Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (hall i)
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    have : k' * (2 * t) = 2 * C.card * t := by ring
    omega
  obtain ⟨i, hi⟩ := hex
  let nextIdx : Fin k' := if h : i.val + 1 < k' then ⟨i.val + 1, h⟩ else ⟨0, hk'_pos⟩
  let cNext : Fin (m + 3) := e nextIdx
  let s : Fin (m + 3) := cNext - Fin.ofNat (m + 3) t
  refine ⟨s, fun c hc => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j : Fin k', e j = c := by
    have hmem : c ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hc
    exact hmem
  have ht_lt_n : t < m + 3 := by
    have : 1 ≤ C.card := hk'_pos
    nlinarith
  have hdist_from_cNext : (e j - cNext).val + gap i ≤ m + 3 := by
    by_cases hlt : i.val + 1 < k'
    · have hnext : nextIdx = ⟨i.val + 1, hlt⟩ := dite_eq_left_of_eq_true (eq_true hlt)
      have hgap : gap i = cNext.val - (e i).val := by simp [gap, hlt, cNext, hnext]
      rw [fin_sub_val_eq, hgap]
      by_cases hj : j.val ≤ i.val
      · have hej : (e j).val ≤ (e i).val := e.monotone (Fin.mk_le_mk.mpr hj)
        have hei_lt : (e i).val < cNext.val := by
          rw [show cNext = e ⟨i.val + 1, hlt⟩ by simp [cNext, hnext]]
          exact e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
        have hnot : ¬cNext.val ≤ (e j).val := by omega
        simp only [hnot, ↓reduceIte]
        omega
      · have hnext_le : cNext.val ≤ (e j).val := by
          rw [show cNext = e ⟨i.val + 1, hlt⟩ by simp [cNext, hnext]]
          exact e.monotone (Fin.mk_le_mk.mpr (by omega))
        simp only [hnext_le, ↓reduceIte]
        have hej_lt := (e j).isLt
        omega
    · have hnext : nextIdx = ⟨0, hk'_pos⟩ := dite_eq_right_of_eq_false (eq_false hlt)
      have hgap : gap i = m + 3 + cNext.val - (e i).val := by simp [gap, hlt, cNext, hnext, n]
      have hnext_le : cNext.val ≤ (e j).val := by
        rw [show cNext = e ⟨0, hk'_pos⟩ by simp [cNext, hnext]]
        exact e.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
      have hej_le : (e j).val ≤ (e i).val := by
        have : j.val ≤ i.val := by omega
        exact e.monotone (Fin.mk_le_mk.mpr this)
      rw [fin_sub_val_eq, hgap]
      simp only [hnext_le, ↓reduceIte]
      omega
  have hshift_eq : e j - s = (e j - cNext) + Fin.ofNat (m + 3) t := by dsimp [s]; abel
  have hadd_val : ((e j - cNext) + Fin.ofNat (m + 3) t).val = (e j - cNext).val + t := by
    change ((e j - cNext).val + t % (m + 3)) % (m + 3) = _
    rw [Nat.mod_eq_of_lt ht_lt_n, Nat.mod_eq_of_lt (by omega)]
  rw [hshift_eq, hadd_val]
  omega

/-- Strict order embeddings preserve contiguous intervals verbatim. -/
private theorem orderEmb_contiguous_interval {n k : ℕ} (e : Fin k ↪o Fin n)
    {a b : ℕ} (hab : a ≤ b)
    (hmem : ∀ z : ℕ, a ≤ z → z ≤ b → ∃ j : Fin k, (e j).val = z) :
    ∃ j₀ : Fin k, j₀.val + (b - a) < k ∧
      ∀ d : ℕ, (hd : d ≤ b - a) →
        ∃ hj : j₀.val + d < k, (e ⟨j₀.val + d, hj⟩).val = a + d := by
  obtain ⟨j₀, hj₀⟩ := hmem a le_rfl hab
  obtain ⟨j₁, hj₁⟩ := hmem b hab le_rfl
  have hstep_ge : ∀ x y : Fin k, x.val ≤ y.val → y.val - x.val ≤ (e y).val - (e x).val := by
    intro x y hxy
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hxy
    induction d generalizing y with
    | zero => omega
    | succ d ih =>
      have hy' : x.val + d < k := by omega
      have hprev := ih ⟨x.val + d, hy'⟩ (by dsimp only; omega) (by dsimp only)
      dsimp only at hprev
      have hle0 : (e x).val ≤ (e ⟨x.val + d, hy'⟩).val :=
        e.monotone (Fin.mk_le_mk.mpr (by omega))
      have hlt : (e ⟨x.val + d, hy'⟩).val < (e y).val :=
        e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      omega
  have hge_idx : ∀ d : ℕ, d ≤ b - a → ∃ j : Fin k, j₀.val + d ≤ j.val ∧ (e j).val = a + d := by
    intro d
    induction d with
    | zero => intro _; exact ⟨j₀, le_rfl, by simpa using hj₀⟩
    | succ d ih =>
      intro hd
      obtain ⟨jp, hjp_ge, hjp_eq⟩ := ih (by omega)
      obtain ⟨jn, hjn_eq⟩ := hmem (a + d + 1) (by omega) (by omega)
      have hlt : jp < jn := by
        by_contra hle
        push Not at hle
        have := e.monotone hle
        change (e jn).val ≤ (e jp).val at this
        omega
      exact ⟨jn, by omega, hjn_eq⟩
  obtain ⟨j₁', hj₁'_ge, hj₁'_eq⟩ := hge_idx (b - a) le_rfl
  have hj₁_eq : j₁' = j₁ := e.injective (Fin.ext (by omega))
  have hj₀_le : j₀.val ≤ j₁.val := by omega
  have hdiff_le := hstep_ge j₀ j₁ hj₀_le
  have hdiff_eq : j₁.val - j₀.val = b - a := by omega
  have hj₁_lt : j₁.val < k := j₁.isLt
  refine ⟨j₀, by omega, fun d hd => ⟨by omega, ?_⟩⟩
  have hlo := hstep_ge j₀ ⟨j₀.val + d, by omega⟩ (by dsimp only; omega)
  have hhi := hstep_ge ⟨j₀.val + d, by omega⟩ j₁ (by dsimp only; omega)
  have hle1 : (e j₀).val ≤ (e ⟨j₀.val + d, by omega⟩).val :=
    e.monotone (Fin.mk_le_mk.mpr (by omega))
  have hle2 : (e ⟨j₀.val + d, by omega⟩).val ≤ (e j₁).val :=
    e.monotone (Fin.mk_le_mk.mpr (by omega))
  dsimp only at hlo hhi
  omega

/-- Core cycle lower-bound construction (rearrangement argument of Theorem 1, `main.tex:356–407`):
for any deterministic `t`-round `PortProtocol` on `C_n` (`n ≥ 3`) returning at most `K` centers on
every unique-ID labeling in `{1, ..., n}` with `2 * K * t < n`, there exists a unique-ID labeling
`id` such that either `P` returns `0` centers on `id` (radius `⊤`) or its returned center set `S`
has `1 ≤ S.card ≤ K` and
`radius (cycleGraph n).dist S ≥ ⌊(n - (S.card - 1) * (2 * t + 1)) / 2⌋`. -/
theorem local_cycle_rearrangement_bound {m t K : ℕ} {S_st M : Type*}
    (P : PortProtocol ℕ S_st M Bool)
    (hK : ∀ id : Fin (m + 3) → ℕ, UniqueIdIn (m + 3) id →
      (portCenters P (cycleGraphPortNumbering m) id t).card ≤ K)
    (hn : 2 * K * t < m + 3) :
    ∃ id : Fin (m + 3) → ℕ, UniqueIdIn (m + 3) id ∧
      (portCenters P (cycleGraphPortNumbering m) id t = ∅ ∨
        ∃ v : Fin (m + 3),
          (((m + 3 - ((portCenters P (cycleGraphPortNumbering m) id t).card - 1) * (2 * t + 1)) /
              2 : ℕ) : WithTop ℕ) ≤
            centerDist (SimpleGraph.cycleGraph (m + 3)).dist
              (portCenters P (cycleGraphPortNumbering m) id t) v) := by
  classical
  let N := cycleGraphPortNumbering m
  let valid : Set (Fin (m + 3) → ℕ) := {id | UniqueIdIn (m + 3) id}
  let idStd : Fin (m + 3) → ℕ := fun i => i.val + 1
  have hidStd : idStd ∈ valid :=
    UniqueIdIn.mk (fun a b h => Fin.ext (by dsimp only [idStd] at h; omega))
      (fun i => by dsimp [idStd]; exact ⟨by omega, by omega⟩)
  let sizes : Set ℕ := (fun id => (portCenters P N id t).card) '' valid
  have hsizes_ne : sizes.Nonempty := ⟨_, idStd, hidStd, rfl⟩
  have hsizes_bdd : BddAbove sizes := ⟨K, by rintro _ ⟨id, hid, rfl⟩; exact hK id hid⟩
  have hmem_max : sSup sizes ∈ sizes := Nat.sSup_mem hsizes_ne hsizes_bdd
  obtain ⟨id₀, hid₀, hk'_eq⟩ := hmem_max
  let k' := (portCenters P N id₀ t).card
  have hk'_max : ∀ id, UniqueIdIn (m + 3) id → (portCenters P N id t).card ≤ k' := by
    intro id hid
    have hle : (portCenters P N id t).card ≤ sSup sizes := le_csSup hsizes_bdd ⟨id, hid, rfl⟩
    dsimp only [k']
    dsimp only at hk'_eq
    rw [hk'_eq]
    exact hle
  by_cases hk'0 : k' = 0
  · refine ⟨id₀, hid₀, Or.inl (Finset.card_eq_zero.mp hk'0)⟩
  · have hC₀_ne : (portCenters P N id₀ t).Nonempty := Finset.card_pos.mp (by omega)
    have hk'_le_K : k' ≤ K := hK id₀ hid₀
    have hn' : 2 * (portCenters P N id₀ t).card * t < m + 3 := by
      have : 2 * (portCenters P N id₀ t).card * t ≤ 2 * K * t :=
        Nat.mul_le_mul_right t (Nat.mul_le_mul_left 2 hk'_le_K)
      omega
    obtain ⟨s, hs⟩ := exists_large_cyclic_gap hC₀_ne hn'
    let id₁ : Fin (m + 3) → ℕ := fun i => id₀ (i + s)
    have hid₁ : UniqueIdIn (m + 3) id₁ :=
      UniqueIdIn.mk (fun a b h => add_right_cancel (hid₀.injective h))
        (fun i => hid₀.bounds (i + s))
    let C₁ := portCenters P N id₁ t
    have hC₁_mem : ∀ i : Fin (m + 3), i ∈ C₁ ↔ i + s ∈ portCenters P N id₀ t := by
      intro i
      simp only [C₁, mem_portCenters]
      rw [portProtocol_cycle_shift P id₀ s t i]
    have hC₁_card : C₁.card = k' := by
      refine Finset.card_bij (fun i _ => i + s) (fun i hi => (hC₁_mem i).mp hi)
        (fun a _ b _ h => add_right_cancel h) fun c hc => ⟨c - s, ?_, by simp⟩
      rw [hC₁_mem, sub_add_cancel]
      exact hc
    have hC₁_bounds : ∀ c ∈ C₁, t ≤ c.val ∧ c.val + t < m + 3 := by
      intro c hc
      have h0 := hs (c + s) ((hC₁_mem c).mp hc)
      simpa using h0
    let U : Finset (Fin (m + 3)) :=
      Finset.univ.filter fun i => ∃ c ∈ C₁, c.val - t ≤ i.val ∧ i.val ≤ c.val + t
    have hU_card_le : U.card ≤ k' * (2 * t + 1) := by
      have hsub : U ⊆ C₁.biUnion fun c =>
          Finset.univ.filter fun i : Fin (m + 3) => c.val - t ≤ i.val ∧ i.val ≤ c.val + t := by
        intro i hi
        rcases (Finset.mem_filter.mp hi).2 with ⟨c, hc, h1, h2⟩
        exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1, h2⟩⟩
      calc U.card
          ≤ (C₁.biUnion fun c => Finset.univ.filter fun i : Fin (m + 3) =>
              c.val - t ≤ i.val ∧ i.val ≤ c.val + t).card := Finset.card_le_card hsub
        _ ≤ ∑ c ∈ C₁, (Finset.univ.filter fun i : Fin (m + 3) =>
              c.val - t ≤ i.val ∧ i.val ≤ c.val + t).card := Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ C₁, (2 * t + 1) := by
            refine Finset.sum_le_sum fun c hc => ?_
            have hcb := hC₁_bounds c hc
            let S_c := Finset.univ.filter fun i : Fin (m + 3) =>
              c.val - t ≤ i.val ∧ i.val ≤ c.val + t
            have himg : S_c.image Fin.val ⊆ Finset.Icc (c.val - t) (c.val + t) := by
              intro x hx
              rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
              exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hi).2
            calc S_c.card = (S_c.image Fin.val).card :=
                  (Finset.card_image_of_injective _ Fin.val_injective).symm
              _ ≤ (Finset.Icc (c.val - t) (c.val + t)).card := Finset.card_le_card himg
              _ = 2 * t + 1 := by rw [Nat.card_Icc]; omega
        _ = C₁.card * (2 * t + 1) := by simp
        _ = k' * (2 * t + 1) := by rw [hC₁_card]
    let eU := U.orderEmbOfFin rfl
    let eC := Uᶜ.orderEmbOfFin rfl
    have hUc_card : U.card + Uᶜ.card = m + 3 := by
      rw [Finset.card_compl, Fintype.card_fin]
      have : U.card ≤ m + 3 := (Finset.card_le_univ U).trans_eq (Fintype.card_fin _)
      omega
    let πfun : Fin (m + 3) → Fin (m + 3) := fun i =>
      if h : i.val < U.card then eU ⟨i.val, h⟩ else eC ⟨i.val - U.card, by omega⟩
    have hπ_inj : Function.Injective πfun := by
      intro i j hij
      dsimp [πfun] at hij
      split_ifs at hij with hi hj hj
      · exact Fin.ext (by simpa using congrArg Fin.val (eU.injective hij))
      · exfalso
        have h1 : eU ⟨i.val, hi⟩ ∈ U := Finset.orderEmbOfFin_mem U rfl ⟨i.val, hi⟩
        have h2 : eC ⟨j.val - U.card, by omega⟩ ∈ Uᶜ :=
          Finset.orderEmbOfFin_mem Uᶜ rfl ⟨j.val - U.card, by omega⟩
        rw [hij] at h1
        exact (Finset.mem_compl.mp h2) h1
      · exfalso
        have h1 : eU ⟨j.val, hj⟩ ∈ U := Finset.orderEmbOfFin_mem U rfl ⟨j.val, hj⟩
        have h2 : eC ⟨i.val - U.card, by omega⟩ ∈ Uᶜ :=
          Finset.orderEmbOfFin_mem Uᶜ rfl ⟨i.val - U.card, by omega⟩
        rw [← hij] at h1
        exact (Finset.mem_compl.mp h2) h1
      · have heq := congrArg Fin.val (eC.injective hij)
        dsimp at heq
        exact Fin.ext (by omega)
    let id₂ : Fin (m + 3) → ℕ := fun i => id₁ (πfun i)
    have hid₂ : UniqueIdIn (m + 3) id₂ :=
      UniqueIdIn.mk (hid₁.injective.comp hπ_inj) (fun i => hid₁.bounds (πfun i))
    have hcenters_preserved : ∀ c ∈ C₁,
        ∃ p : Fin (m + 3), p.val < U.card ∧ πfun p = c ∧
          t ≤ p.val ∧ p.val + t < U.card ∧ p ∈ portCenters P N id₂ t := by
      intro c hc
      have hcb := hC₁_bounds c hc
      have hmem_int : ∀ z : ℕ, c.val - t ≤ z → z ≤ c.val + t →
          ∃ j : Fin U.card, (eU j).val = z := by
        intro z hz1 hz2
        have hz_lt : z < m + 3 := by omega
        have hzU : (⟨z, hz_lt⟩ : Fin (m + 3)) ∈ U :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hc, hz1, hz2⟩
        have hrange : (⟨z, hz_lt⟩ : Fin (m + 3)) ∈ Set.range eU := by
          rw [Finset.range_orderEmbOfFin]; exact hzU
        rcases hrange with ⟨j, hj⟩
        exact ⟨j, congrArg Fin.val hj⟩
      obtain ⟨j₀, hj₀_lt, hj₀_eq⟩ := orderEmb_contiguous_interval eU
        (a := c.val - t) (b := c.val + t) (by omega) hmem_int
      have hspan : c.val + t - (c.val - t) = 2 * t := by omega
      have hp_lt_U : j₀.val + t < U.card := by omega
      have hU_le_n : U.card ≤ m + 3 := (Finset.card_le_univ U).trans_eq (Fintype.card_fin _)
      let p : Fin (m + 3) := ⟨j₀.val + t, by omega⟩
      have hπp : πfun p = c := by
        simp only [πfun, p, hp_lt_U, ↓reduceDIte]
        apply Fin.ext
        obtain ⟨_, h⟩ := hj₀_eq t (by omega)
        omega
      have hwin : ∀ d : ℕ, d ≤ t →
          id₂ (p + Fin.ofNat (m + 3) d) = id₁ (c + Fin.ofNat (m + 3) d) ∧
          id₂ (p - Fin.ofNat (m + 3) d) = id₁ (c - Fin.ofNat (m + 3) d) := by
        intro d hd
        have hd_lt : d < m + 3 := by omega
        have hd_val : (Fin.ofNat (m + 3) d).val = d := Nat.mod_eq_of_lt hd_lt
        have hp_add_val : (p + Fin.ofNat (m + 3) d).val = j₀.val + t + d := by
          change ((j₀.val + t) + d % (m + 3)) % (m + 3) = _
          rw [Nat.mod_eq_of_lt hd_lt, Nat.mod_eq_of_lt (by omega)]
        have hc_add_val : (c + Fin.ofNat (m + 3) d).val = c.val + d := by
          change (c.val + d % (m + 3)) % (m + 3) = _
          rw [Nat.mod_eq_of_lt hd_lt, Nat.mod_eq_of_lt (by omega)]
        have hp_sub_val : (p - Fin.ofNat (m + 3) d).val = j₀.val + t - d := by
          rw [fin_sub_val_eq, hd_val]
          dsimp [p]
          simp only [show d ≤ j₀.val + t by omega, ↓reduceIte]
        have hc_sub_val : (c - Fin.ofNat (m + 3) d).val = c.val - d := by
          rw [fin_sub_val_eq, hd_val]
          simp only [show d ≤ c.val by omega, ↓reduceIte]
        constructor
        · apply congrArg id₁
          have hltU : (p + Fin.ofNat (m + 3) d).val < U.card := by omega
          simp only [πfun, hltU, ↓reduceDIte]
          apply Fin.ext
          obtain ⟨hjd, heq⟩ := hj₀_eq (t + d) (by omega)
          have hidx : (⟨(p + Fin.ofNat (m + 3) d).val, hltU⟩ : Fin U.card) =
              ⟨j₀.val + (t + d), hjd⟩ := Fin.ext (by dsimp only; rw [hp_add_val]; omega)
          rw [hidx, heq, hc_add_val]
          omega
        · apply congrArg id₁
          have hltU : (p - Fin.ofNat (m + 3) d).val < U.card := by omega
          simp only [πfun, hltU, ↓reduceDIte]
          apply Fin.ext
          obtain ⟨hjd, heq⟩ := hj₀_eq (t - d) (by omega)
          have hidx : (⟨(p - Fin.ofNat (m + 3) d).val, hltU⟩ : Fin U.card) =
              ⟨j₀.val + (t - d), hjd⟩ := Fin.ext (by dsimp only; rw [hp_sub_val]; omega)
          rw [hidx, heq, hc_sub_val]
          omega
      have hp_center : p ∈ portCenters P N id₂ t := by
        simp only [mem_portCenters, PortProtocol.run]
        rw [portProtocol_cycle_local_eq P id₂ id₁ t p c hwin]
        exact (mem_centerSet (out := P.run N id₁ t)).mp hc
      exact ⟨p, hp_lt_U, hπp, by dsimp [p]; omega, by dsimp [p]; omega, hp_center⟩
    let C₂_sub : Finset (Fin (m + 3)) :=
      Finset.univ.filter fun p => p.val < U.card ∧ πfun p ∈ C₁
    have hC₂_sub_le : C₂_sub ⊆ portCenters P N id₂ t := by
      intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨_, hπc⟩
      obtain ⟨p', _, hπp', _, _, hp'c⟩ := hcenters_preserved (πfun p) hπc
      have : p' = p := hπ_inj hπp'
      exact this ▸ hp'c
    have hC₂_sub_card : C₂_sub.card = k' := by
      rw [← hC₁_card]
      refine Finset.card_bij (fun p _ => πfun p) (fun p hp => (Finset.mem_filter.mp hp).2.2)
        (fun a _ b _ h => hπ_inj h) fun c hc => ?_
      obtain ⟨p, hpU, hπp, _, _, _⟩ := hcenters_preserved c hc
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpU, hπp.symm ▸ hc⟩, hπp⟩
    have hC₂_eq : portCenters P N id₂ t = C₂_sub :=
      (Finset.eq_of_subset_of_card_le hC₂_sub_le
        (by rw [hC₂_sub_card]; exact hk'_max id₂ hid₂)).symm
    have hC₂_card : (portCenters P N id₂ t).card = k' := hC₂_eq ▸ hC₂_sub_card
    have hC₁_ne : C₁.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨c₀, hc₀⟩ := hC₁_ne
    obtain ⟨p₀, hp₀U, _, hp₀_lo, hp₀_hi, _⟩ := hcenters_preserved c₀ hc₀
    have hU_ge : 2 * t + 1 ≤ U.card := by omega
    have hU_le : U.card ≤ m + 3 := (Finset.card_le_univ U).trans_eq (Fintype.card_fin _)
    let a := t
    let b := U.card - 1 - t
    have hab : a ≤ b := by omega
    have hb : b < m + 3 := by omega
    obtain ⟨v, hv⟩ := exists_far_from_interval_cycle (m := m) hab hb
    refine ⟨id₂, hid₂, Or.inr ⟨v, ?_⟩⟩
    rw [hC₂_card]
    have hL_ge : m + 3 - (k' - 1) * (2 * t + 1) ≤ m + 3 - (b - a) := by
      have hmul : k' * (2 * t + 1) = (k' - 1) * (2 * t + 1) + (2 * t + 1) := by
        cases hkk : k' with
        | zero => omega
        | succ k'' => simp [Nat.succ_mul]
      dsimp only [a, b]
      omega
    have hdiv_le : (m + 3 - (k' - 1) * (2 * t + 1)) / 2 ≤ (m + 3 - (b - a)) / 2 :=
      Nat.div_le_div_right hL_ge
    refine le_trans (WithTop.coe_le_coe.mpr hdiv_le) ?_
    rw [centerDist, Finset.le_inf_iff]
    intro p hp
    rw [hC₂_eq] at hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨_, hπc⟩
    obtain ⟨p', _, hπp', hp'_lo, hp'_hi, _⟩ := hcenters_preserved (πfun p) hπc
    have hpp : p' = p := hπ_inj hπp'
    subst hpp
    rw [WithTop.coe_le_coe, cycleGraph_dist_eq]
    exact hv p' hp'_lo (by omega)

/-- **Sharp Repaired Theorem 1 (`thm:lower:bound:local`, `main.tex:343–426`)**:
Let `t : ℕ`, `k ≥ 1`, `β ≥ 1`, `α ≥ 0`, and `n ≥ 3` with `n > 2 * β * k * t`. Any `t`-round
bi-criteria deterministic `LOCAL` (`PortProtocol`) algorithm solving `k`-center with at most
`β * k` centers on every unique-ID cycle `C_n` has approximation ratio
`α ≥ k - (k^2 + k * (β * k - 1) * (2 * t + 1)) / (n + k - 1)`. -/
theorem theorem_local_lower_bound {m t k : ℕ} {β α : ℝ} {S_st M : Type*}
    (hk : 1 ≤ k) (hβ : 1 ≤ β) (hα : 0 ≤ α) (hn : 2 * β * (k : ℝ) * (t : ℝ) < (m + 3 : ℝ))
    (P : PortProtocol ℕ S_st M Bool)
    (hsol : ∀ id : Fin (m + 3) → ℕ, UniqueIdIn (m + 3) id →
      IsKCenterSolution (graphDistReal (SimpleGraph.cycleGraph (m + 3))) k β α
        (portCenters P (cycleGraphPortNumbering m) id t)) :
    (k : ℝ) - ((k : ℝ) ^ 2 + (k : ℝ) * (β * (k : ℝ) - 1) * (2 * (t : ℝ) + 1)) /
        ((m + 3 : ℝ) + (k : ℝ) - 1) ≤ α := by
  let K := Nat.floor (β * (k : ℝ))
  have hK_le : (K : ℝ) ≤ β * (k : ℝ) := Nat.floor_le (by positivity)
  have hK_bound : ∀ id : Fin (m + 3) → ℕ, UniqueIdIn (m + 3) id →
      (portCenters P (cycleGraphPortNumbering m) id t).card ≤ K :=
    fun id hid => Nat.le_floor (hsol id hid).card_le
  have hn_nat : 2 * K * t < m + 3 := by
    have h1 : (2 * K * t : ℝ) ≤ 2 * β * (k : ℝ) * (t : ℝ) := by
      have : (0 : ℝ) ≤ 2 * (t : ℝ) := by positivity
      nlinarith
    have h2 : ((2 * K * t : ℕ) : ℝ) < ((m + 3 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  obtain ⟨id, hid, hres⟩ := local_cycle_rearrangement_bound P hK_bound hn_nat
  have hS := hsol id hid
  rcases hres with hempty | ⟨v, hv⟩
  · exfalso
    have hne := isKCenterSolution_nonempty hS
    rw [hempty] at hne
    exact Finset.not_nonempty_empty hne
  · rcases hS.exists_radius with ⟨r, hr_eq, hr_bound⟩
    have hopt_lt : optRadius (SimpleGraph.cycleGraph (m + 3)).dist k < ⊤ :=
      optRadius_lt_top (by omega)
    let rOptNat := (optRadius (SimpleGraph.cycleGraph (m + 3)).dist k).untop hopt_lt.ne
    have hrOpt_eq : optRadius (graphDistReal (SimpleGraph.cycleGraph (m + 3))) k =
        ((rOptNat : ℝ) : WithTop ℝ) := by
      rw [optRadius_graphDistReal, ← WithTop.coe_untop _ hopt_lt.ne]; rfl
    have hralpha : r ≤ α * (rOptNat : ℝ) := hr_bound (rOptNat : ℝ) hrOpt_eq
    have hrOpt_le : rOptNat ≤ (m + 3 + k - 1) / (2 * k) := by
      have hle := optRadius_cycleGraph_le (m := m) (k := k) hk
      rw [← WithTop.coe_untop _ hopt_lt.ne] at hle
      exact WithTop.coe_le_coe.mp hle
    have hrOpt_real_le : (rOptNat : ℝ) ≤ ((m + 3 : ℝ) + (k : ℝ) - 1) / (2 * (k : ℝ)) := by
      have h1 : (rOptNat : ℝ) ≤ (((m + 3 + k - 1) / (2 * k) : ℕ) : ℝ) := by exact_mod_cast hrOpt_le
      have h2 : (((m + 3 + k - 1) / (2 * k) : ℕ) : ℝ) ≤
          ((m + 3 + k - 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self (m + 3 + k - 1) (2 * k)
      have h3 : ((m + 3 + k - 1 : ℕ) : ℝ) = (m + 3 : ℝ) + (k : ℝ) - 1 := by
        have : 1 ≤ m + 3 + k := by omega
        rw [Nat.cast_sub this]; push_cast; ring
      have h4 : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
      rw [h3, h4] at h2
      exact h1.trans h2
    let k' := (portCenters P (cycleGraphPortNumbering m) id t).card
    have hk'_pos : 1 ≤ k' := Finset.card_pos.mpr (isKCenterSolution_nonempty hS)
    have hk'_le : (k' : ℝ) ≤ β * (k : ℝ) := hS.card_le
    have hrad_ge :
        (((m + 3 - (k' - 1) * (2 * t + 1)) / 2 : ℕ) : ℝ) ≤ r := by
      have hle : centerDist (SimpleGraph.cycleGraph (m + 3)).dist
          (portCenters P (cycleGraphPortNumbering m) id t) v ≤
          radius (SimpleGraph.cycleGraph (m + 3)).dist
            (portCenters P (cycleGraphPortNumbering m) id t) := centerDist_le_radius v
      have h1 := hv.trans hle
      have hr_nat : radius (SimpleGraph.cycleGraph (m + 3)).dist
          (portCenters P (cycleGraphPortNumbering m) id t) < ⊤ :=
        radius_lt_top (isKCenterSolution_nonempty hS)
      let rNat := (radius (SimpleGraph.cycleGraph (m + 3)).dist
          (portCenters P (cycleGraphPortNumbering m) id t)).untop hr_nat.ne
      have hr_cast : (rNat : ℝ) = r := by
        rw [radius_graphDistReal, ← WithTop.coe_untop _ hr_nat.ne] at hr_eq
        exact WithTop.coe_injective hr_eq
      rw [← hr_cast]
      rw [← WithTop.coe_untop _ hr_nat.ne] at h1
      exact_mod_cast WithTop.coe_le_coe.mp h1
    have hdenom_pos : (0 : ℝ) < (m + 3 : ℝ) + (k : ℝ) - 1 := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hnum_le : ((m + 3 : ℝ) - (β * (k : ℝ) - 1) * (2 * (t : ℝ) + 1) - 1) / 2 ≤ r := by
      by_cases hsub : (k' - 1) * (2 * t + 1) ≤ m + 3
      · have hdiv : ((m + 3 - (k' - 1) * (2 * t + 1) : ℕ) : ℝ) - 1 ≤
            2 * (((m + 3 - (k' - 1) * (2 * t + 1)) / 2 : ℕ) : ℝ) := by
          have h1 : m + 3 - (k' - 1) * (2 * t + 1) ≤
              2 * ((m + 3 - (k' - 1) * (2 * t + 1)) / 2) + 1 := by omega
          have h2 : ((m + 3 - (k' - 1) * (2 * t + 1) : ℕ) : ℝ) ≤
              2 * (((m + 3 - (k' - 1) * (2 * t + 1)) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
          linarith
        have hcast : ((m + 3 - (k' - 1) * (2 * t + 1) : ℕ) : ℝ) =
            (m + 3 : ℝ) - ((k' : ℝ) - 1) * (2 * (t : ℝ) + 1) := by
          rw [Nat.cast_sub hsub, Nat.cast_mul, Nat.cast_sub hk'_pos]
          push_cast; ring
        have hmono : ((k' : ℝ) - 1) * (2 * (t : ℝ) + 1) ≤
            (β * (k : ℝ) - 1) * (2 * (t : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      · have hr_nonneg : 0 ≤ r := (Nat.cast_nonneg _).trans hrad_ge
        have hcast : (m + 3 : ℝ) < ((k' : ℝ) - 1) * (2 * (t : ℝ) + 1) := by
          have h1 : m + 3 < (k' - 1) * (2 * t + 1) := by omega
          have h2 : ((m + 3 : ℕ) : ℝ) < (((k' - 1) * (2 * t + 1) : ℕ) : ℝ) := by exact_mod_cast h1
          rw [Nat.cast_mul, Nat.cast_sub hk'_pos] at h2
          push_cast at h2; linarith
        have hmono : ((k' : ℝ) - 1) * (2 * (t : ℝ) + 1) ≤
            (β * (k : ℝ) - 1) * (2 * (t : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
    have htarget_eq :
        (k : ℝ) - ((k : ℝ) ^ 2 + (k : ℝ) * (β * (k : ℝ) - 1) * (2 * (t : ℝ) + 1)) /
            ((m + 3 : ℝ) + (k : ℝ) - 1) =
          (k : ℝ) * ((m + 3 : ℝ) - (β * (k : ℝ) - 1) * (2 * (t : ℝ) + 1) - 1) /
            ((m + 3 : ℝ) + (k : ℝ) - 1) := by
      field_simp; ring
    rw [htarget_eq]
    by_cases hnum_neg : (m + 3 : ℝ) - (β * (k : ℝ) - 1) * (2 * (t : ℝ) + 1) - 1 ≤ 0
    · have hlhs : (k : ℝ) * ((m + 3 : ℝ) - (β * (k : ℝ) - 1) * (2 * (t : ℝ) + 1) - 1) /
          ((m + 3 : ℝ) + (k : ℝ) - 1) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hnum_neg) hdenom_pos.le
      exact hlhs.trans hα
    · push Not at hnum_neg
      have hr_pos : 0 < r := by linarith
      have hrOpt_pos : (0 : ℝ) < rOptNat := by
        by_contra hle
        push Not at hle
        have h0 : (rOptNat : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
        rw [h0, mul_zero] at hralpha
        linarith
      have hα_ge : r / (rOptNat : ℝ) ≤ α := by rwa [div_le_iff₀ hrOpt_pos]
      have hfrac :
          (k : ℝ) * ((m + 3 : ℝ) - (β * (k : ℝ) - 1) * (2 * (t : ℝ) + 1) - 1) /
              ((m + 3 : ℝ) + (k : ℝ) - 1) ≤ r / (rOptNat : ℝ) := by
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
        rw [div_le_div_iff₀ hdenom_pos hrOpt_pos]
        have hmul : (rOptNat : ℝ) * (2 * (k : ℝ)) ≤ (m + 3 : ℝ) + (k : ℝ) - 1 := by
          rwa [le_div_iff₀ (by positivity)] at hrOpt_real_le
        have h1 : (k : ℝ) * ((m + 3 : ℝ) - (β * (k : ℝ) - 1) * (2 * (t : ℝ) + 1) - 1) *
            (rOptNat : ℝ) ≤ (2 * r) * (k : ℝ) * (rOptNat : ℝ) := by
          have : ((m + 3 : ℝ) - (β * (k : ℝ) - 1) * (2 * (t : ℝ) + 1) - 1) ≤ 2 * r := by linarith
          have hkr : 0 < (k : ℝ) * (rOptNat : ℝ) := mul_pos hk_pos hrOpt_pos
          nlinarith
        nlinarith
      exact hfrac.trans hα_ge

/-- Corollary of Theorem 1 for broadcast `LOCAL` protocols (`BroadcastProtocol`). -/
theorem theorem_local_lower_bound_broadcast {m t k : ℕ} {β α : ℝ} {S_st M : Type*}
    (hk : 1 ≤ k) (hβ : 1 ≤ β) (hα : 0 ≤ α) (hn : 2 * β * (k : ℝ) * (t : ℝ) < (m + 3 : ℝ))
    (P : BroadcastProtocol ℕ S_st M Bool)
    (hsol : ∀ id : Fin (m + 3) → ℕ, UniqueIdIn (m + 3) id →
      IsKCenterSolution (graphDistReal (SimpleGraph.cycleGraph (m + 3))) k β α
        (broadcastCenters P (SimpleGraph.cycleGraph (m + 3)) id t)) :
    (k : ℝ) - ((k : ℝ) ^ 2 + (k : ℝ) * (β * (k : ℝ) - 1) * (2 * (t : ℝ) + 1)) /
        ((m + 3 : ℝ) + (k : ℝ) - 1) ≤ α :=
  theorem_local_lower_bound hk hβ hα hn P.toPortProtocol fun id hid => by
    rw [← broadcastCenters_eq_portCenters]
    exact hsol id hid

/-- Exact original Theorem 1 formula (`main.tex:346`) under the even gap parity condition
`2 ∣ (n - (⌊β * k⌋₊ - 1) * (2 * t + 1))` (where `⌊L / 2⌋ = L / 2` holds without parity loss). -/
theorem theorem_local_lower_bound_even {m t k : ℕ} {β α : ℝ} {S_st M : Type*}
    (hk : 1 ≤ k) (hβ : 1 ≤ β) (hα : 0 ≤ α) (hn : 2 * β * (k : ℝ) * (t : ℝ) < (m + 3 : ℝ))
    (heven : 2 ∣ (m + 3 - (Nat.floor (β * (k : ℝ)) - 1) * (2 * t + 1)))
    (P : PortProtocol ℕ S_st M Bool)
    (hsol : ∀ id : Fin (m + 3) → ℕ, UniqueIdIn (m + 3) id →
      IsKCenterSolution (graphDistReal (SimpleGraph.cycleGraph (m + 3))) k β α
        (portCenters P (cycleGraphPortNumbering m) id t)) :
    (k : ℝ) - ((k : ℝ) ^ 2 + (k : ℝ) * (β * (k : ℝ) - 1) * (2 * (t : ℝ) + 1)) /
        ((m + 3 : ℝ) + (k : ℝ)) ≤ α := by
  let K := Nat.floor (β * (k : ℝ))
  have hK_le : (K : ℝ) ≤ β * (k : ℝ) := Nat.floor_le (by positivity)
  have hK_bound : ∀ id : Fin (m + 3) → ℕ, UniqueIdIn (m + 3) id →
      (portCenters P (cycleGraphPortNumbering m) id t).card ≤ K :=
    fun id hid => Nat.le_floor (hsol id hid).card_le
  have hn_nat : 2 * K * t < m + 3 := by
    have h1 : (2 * K * t : ℝ) ≤ 2 * β * (k : ℝ) * (t : ℝ) := by
      have : (0 : ℝ) ≤ 2 * (t : ℝ) := by positivity
      nlinarith
    have h2 : ((2 * K * t : ℕ) : ℝ) < ((m + 3 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  obtain ⟨id, hid, hres⟩ := local_cycle_rearrangement_bound P hK_bound hn_nat
  have hS := hsol id hid
  rcases hres with hempty | ⟨v, hv⟩
  · exfalso
    have hne := isKCenterSolution_nonempty hS
    rw [hempty] at hne
    exact Finset.not_nonempty_empty hne
  · rcases hS.exists_radius with ⟨r, hr_eq, hr_bound⟩
    have hopt_lt : optRadius (SimpleGraph.cycleGraph (m + 3)).dist k < ⊤ :=
      optRadius_lt_top (by omega)
    let rOptNat := (optRadius (SimpleGraph.cycleGraph (m + 3)).dist k).untop hopt_lt.ne
    have hrOpt_eq : optRadius (graphDistReal (SimpleGraph.cycleGraph (m + 3))) k =
        ((rOptNat : ℝ) : WithTop ℝ) := by
      rw [optRadius_graphDistReal, ← WithTop.coe_untop _ hopt_lt.ne]; rfl
    have hralpha : r ≤ α * (rOptNat : ℝ) := hr_bound (rOptNat : ℝ) hrOpt_eq
    have hrOpt_real_le : (rOptNat : ℝ) ≤ ((m + 3 : ℝ) + (k : ℝ)) / (2 * (k : ℝ)) := by
      have hle := optRadius_cycleGraph_le (m := m) (k := k) hk
      rw [← WithTop.coe_untop _ hopt_lt.ne] at hle
      have hle' : rOptNat ≤ (m + 3 + k - 1) / (2 * k) := WithTop.coe_le_coe.mp hle
      have h1 : (rOptNat : ℝ) ≤ (((m + 3 + k - 1) / (2 * k) : ℕ) : ℝ) := by exact_mod_cast hle'
      have h2 : (((m + 3 + k - 1) / (2 * k) : ℕ) : ℝ) ≤
          ((m + 3 + k : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        have : (m + 3 + k - 1) / (2 * k) * (2 * k) ≤ m + 3 + k :=
          (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
        exact_mod_cast this
      have h3 : ((m + 3 + k : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) =
          ((m + 3 : ℝ) + (k : ℝ)) / (2 * (k : ℝ)) := by push_cast; ring
      exact h1.trans (h3 ▸ h2)
    let k' := (portCenters P (cycleGraphPortNumbering m) id t).card
    have hk'_pos : 1 ≤ k' := Finset.card_pos.mpr (isKCenterSolution_nonempty hS)
    have hk'_le_K : k' ≤ K := hK_bound id hid
    have hrad_ge :
        (((m + 3 - (k' - 1) * (2 * t + 1)) / 2 : ℕ) : ℝ) ≤ r := by
      have hle : centerDist (SimpleGraph.cycleGraph (m + 3)).dist
          (portCenters P (cycleGraphPortNumbering m) id t) v ≤
          radius (SimpleGraph.cycleGraph (m + 3)).dist
            (portCenters P (cycleGraphPortNumbering m) id t) := centerDist_le_radius v
      have h1 := hv.trans hle
      have hr_nat : radius (SimpleGraph.cycleGraph (m + 3)).dist
          (portCenters P (cycleGraphPortNumbering m) id t) < ⊤ :=
        radius_lt_top (isKCenterSolution_nonempty hS)
      let rNat := (radius (SimpleGraph.cycleGraph (m + 3)).dist
          (portCenters P (cycleGraphPortNumbering m) id t)).untop hr_nat.ne
      have hr_cast : (rNat : ℝ) = r := by
        rw [radius_graphDistReal, ← WithTop.coe_untop _ hr_nat.ne] at hr_eq
        exact WithTop.coe_injective hr_eq
      rw [← hr_cast]
      rw [← WithTop.coe_untop _ hr_nat.ne] at h1
      exact_mod_cast WithTop.coe_le_coe.mp h1
    have hnum_le : ((m + 3 : ℝ) - (β * (k : ℝ) - 1) * (2 * (t : ℝ) + 1)) / 2 ≤ r := by
      by_cases hsub : (K - 1) * (2 * t + 1) ≤ m + 3
      · have hdiv_exact : m + 3 - (K - 1) * (2 * t + 1) ≤
            2 * ((m + 3 - (k' - 1) * (2 * t + 1)) / 2) := by
          rcases Nat.lt_or_eq_of_le hk'_le_K with hlt | heqk'
          · have hstep : m + 3 - (K - 1) * (2 * t + 1) + 1 ≤
                m + 3 - (k' - 1) * (2 * t + 1) := by
              have hmul : (k' - 1) * (2 * t + 1) + (2 * t + 1) ≤ (K - 1) * (2 * t + 1) := by
                have : (k' - 1) + 1 ≤ K - 1 := by omega
                calc (k' - 1) * (2 * t + 1) + (2 * t + 1)
                    = ((k' - 1) + 1) * (2 * t + 1) := by ring
                  _ ≤ (K - 1) * (2 * t + 1) := Nat.mul_le_mul_right _ this
              omega
            omega
          · rw [heqk']
            rcases heven with ⟨q, hq⟩
            dsimp only [K] at hq ⊢
            omega
        have hcast : ((m + 3 - (K - 1) * (2 * t + 1) : ℕ) : ℝ) =
            (m + 3 : ℝ) - ((K : ℝ) - 1) * (2 * (t : ℝ) + 1) := by
          have hK1 : 1 ≤ K := hk'_pos.trans hk'_le_K
          rw [Nat.cast_sub hsub, Nat.cast_mul, Nat.cast_sub hK1]
          push_cast; ring
        have h1 : ((m + 3 - (K - 1) * (2 * t + 1) : ℕ) : ℝ) ≤
            2 * (((m + 3 - (k' - 1) * (2 * t + 1)) / 2 : ℕ) : ℝ) := by exact_mod_cast hdiv_exact
        have hmono : ((K : ℝ) - 1) * (2 * (t : ℝ) + 1) ≤
            (β * (k : ℝ) - 1) * (2 * (t : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      · have hr_nonneg : 0 ≤ r := (Nat.cast_nonneg _).trans hrad_ge
        have hK1 : 1 ≤ K := hk'_pos.trans hk'_le_K
        have hcast : (m + 3 : ℝ) < ((K : ℝ) - 1) * (2 * (t : ℝ) + 1) := by
          have h1 : m + 3 < (K - 1) * (2 * t + 1) := by omega
          have h2 : ((m + 3 : ℕ) : ℝ) < (((K - 1) * (2 * t + 1) : ℕ) : ℝ) := by exact_mod_cast h1
          rw [Nat.cast_mul, Nat.cast_sub hK1] at h2
          push_cast at h2; linarith
        have hmono : ((K : ℝ) - 1) * (2 * (t : ℝ) + 1) ≤
            (β * (k : ℝ) - 1) * (2 * (t : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
    have hdenom_pos : (0 : ℝ) < (m + 3 : ℝ) + (k : ℝ) := by positivity
    have htarget_eq :
        (k : ℝ) - ((k : ℝ) ^ 2 + (k : ℝ) * (β * (k : ℝ) - 1) * (2 * (t : ℝ) + 1)) /
            ((m + 3 : ℝ) + (k : ℝ)) =
          (k : ℝ) * ((m + 3 : ℝ) - (β * (k : ℝ) - 1) * (2 * (t : ℝ) + 1)) /
            ((m + 3 : ℝ) + (k : ℝ)) := by
      field_simp; ring
    rw [htarget_eq]
    by_cases hnum_neg : (m + 3 : ℝ) - (β * (k : ℝ) - 1) * (2 * (t : ℝ) + 1) ≤ 0
    · exact (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hnum_neg) hdenom_pos.le).trans hα
    · push Not at hnum_neg
      have hr_pos : 0 < r := by linarith
      have hrOpt_pos : (0 : ℝ) < rOptNat := by
        by_contra hle
        push Not at hle
        have h0 : (rOptNat : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
        rw [h0, mul_zero] at hralpha
        linarith
      have hα_ge : r / (rOptNat : ℝ) ≤ α := by rwa [div_le_iff₀ hrOpt_pos]
      have hfrac :
          (k : ℝ) * ((m + 3 : ℝ) - (β * (k : ℝ) - 1) * (2 * (t : ℝ) + 1)) /
              ((m + 3 : ℝ) + (k : ℝ)) ≤ r / (rOptNat : ℝ) := by
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
        rw [div_le_div_iff₀ hdenom_pos hrOpt_pos]
        have hmul : (rOptNat : ℝ) * (2 * (k : ℝ)) ≤ (m + 3 : ℝ) + (k : ℝ) := by
          rwa [le_div_iff₀ (by positivity)] at hrOpt_real_le
        have h1 : (k : ℝ) * ((m + 3 : ℝ) - (β * (k : ℝ) - 1) * (2 * (t : ℝ) + 1)) *
            (rOptNat : ℝ) ≤ (2 * r) * (k : ℝ) * (rOptNat : ℝ) := by
          have : (m + 3 : ℝ) - (β * (k : ℝ) - 1) * (2 * (t : ℝ) + 1) ≤ 2 * r := by linarith
          have hkr : 0 < (k : ℝ) * (rOptNat : ℝ) := mul_pos hk_pos hrOpt_pos
          nlinarith
        nlinarith
      exact hfrac.trans hα_ge

/-! ### Case-1 Counterexamples for Theorem 1 (`## Formalization Notes`) -/

/-- Zero-round deterministic broadcast `LOCAL` protocol that marks every vertex with `id ≤ K` as
a center. -/
@[expose] def zeroRoundThresholdProtocol (K : ℕ) : BroadcastProtocol ℕ ℕ Unit Bool where
  init id := id
  send _ _ := ()
  recv _ s _ := s
  output s := decide (s ≤ K)

/-- **Case-1 Counterexample A (`main.tex:343–426`, cycle bound)**:
At `t = 0, k = 3, β = 1, n = 5` (satisfying `n = 5 > 2 * β * k * t = 0`), the 0-round
deterministic `LOCAL` protocol `zeroRoundThresholdProtocol 3` returns `3 ≤ 1 * 3` centers and
achieves exact `1`-approximation (`α = 1 ≥ 1`) on every unique-ID labeling of the 5-cycle `C_5`,
strictly beating the literal Theorem 1 formula `3 - (3^2 + 3 * (1 * 3 - 1) * 1) / (5 + 3) = 9/8`.
This witnesses the odd-length floor omission (`⌊L / 2⌋` vs `L / 2`) in `main.tex:406`. -/
theorem theorem_local_lb_cycle_counterexample :
    (2 * (1 : ℝ) * (3 : ℕ) * (0 : ℕ) < (5 : ℝ)) ∧
    (∀ id : Fin 5 → ℕ, UniqueIdIn 5 id →
      IsKCenterSolution (graphDistReal (SimpleGraph.cycleGraph 5)) 3 1 1
        (broadcastCenters (zeroRoundThresholdProtocol 3) (SimpleGraph.cycleGraph 5) id 0)) ∧
    (1 : ℝ) < (3 : ℝ) - ((3 : ℝ) ^ 2 + (3 : ℝ) * (1 * (3 : ℝ) - 1) * (2 * (0 : ℝ) + 1)) /
      ((5 : ℝ) + (3 : ℝ)) := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  intro id hid
  let S := broadcastCenters (zeroRoundThresholdProtocol 3) (SimpleGraph.cycleGraph 5) id 0
  have hS_eq : S = Finset.univ.filter fun v : Fin 5 => id v ≤ 3 := by
    ext v
    simp only [S, mem_broadcastCenters, BroadcastProtocol.run,
      BroadcastProtocol.state_zero, zeroRoundThresholdProtocol, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact decide_eq_true_iff
  have hS_card : S.card = 3 := by
    have himg : S.image id = Finset.Icc 1 3 := by
      ext x
      simp only [Finset.mem_image, hS_eq, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Icc]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact ⟨(hid.bounds v).1, hv⟩
      · rintro ⟨hx1, hx3⟩
        have hsub : Finset.univ.image id ⊆ Finset.Icc 1 5 := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
          exact Finset.mem_Icc.mpr (hid.bounds v)
        have hcards : (Finset.univ.image id).card = (Finset.Icc 1 5).card := by
          rw [Finset.card_image_of_injective _ hid.injective, Finset.card_univ, Fintype.card_fin]
          decide
        have heq : Finset.univ.image id = Finset.Icc 1 5 :=
          Finset.eq_of_subset_of_card_le hsub hcards.ge
        have hxmem : x ∈ Finset.univ.image id :=
          heq ▸ Finset.mem_Icc.mpr ⟨hx1, by omega⟩
        rcases Finset.mem_image.mp hxmem with ⟨v, _, rfl⟩
        exact ⟨v, hx3, rfl⟩
    have h1 := Finset.card_image_of_injective S hid.injective
    rw [himg] at h1
    rw [← h1]
    decide
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hrad_le_one :
      radius (graphDistReal (SimpleGraph.cycleGraph 5)) S ≤ ((1 : ℝ) : WithTop ℝ) := by
    rw [radius_le_coe_iff]
    intro v
    by_cases hv : v ∈ S
    · exact ⟨v, hv, by simp [graphDistReal_self]⟩
    · by_contra hnone
      push Not at hnone
      have hnot1 : v + 1 ∉ S := by
        intro h1
        have hdist : graphDistReal (SimpleGraph.cycleGraph 5) v (v + 1) = 1 := by
          rw [graphDistReal_eq_cast, SimpleGraph.dist_eq_one_iff_adj.mpr
            (SimpleGraph.cycleGraph_adj.mpr (Or.inr (add_sub_cancel_left v 1)))]
          norm_num
        linarith [hnone (v + 1) h1]
      have hnot2 : v - 1 ∉ S := by
        intro h2
        have hdist : graphDistReal (SimpleGraph.cycleGraph 5) v (v - 1) = 1 := by
          rw [graphDistReal_eq_cast, SimpleGraph.dist_eq_one_iff_adj.mpr
            (SimpleGraph.cycleGraph_adj.mpr (Or.inl (sub_sub_cancel v 1)))]
          norm_num
        linarith [hnone (v - 1) h2]
      have hdisj : Disjoint S ({v, v + 1, v - 1} : Finset (Fin 5)) := by
        rw [Finset.disjoint_right]
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hcard3 : ({v, v + 1, v - 1} : Finset (Fin 5)).card = 3 := by
        clear * -
        revert v
        decide
      have hle := Finset.card_le_univ (S ∪ {v, v + 1, v - 1})
      rw [Finset.card_union_of_disjoint hdisj, hS_card, hcard3, Fintype.card_fin] at hle
      omega
  refine isKCenterSolution_of_radius_le (by rw [hS_card]; norm_num) hS_ne fun rOpt hrOpt => ?_
  have hrOpt_ge_one : (1 : ℝ) ≤ rOpt := by
    obtain ⟨C, hCcard, hCrad⟩ :=
      exists_radius_eq_optRadius (graphDistReal (SimpleGraph.cycleGraph 5)) 3
    rw [hrOpt] at hCrad
    have hnotall : ∃ w : Fin 5, w ∉ C := by
      by_contra hall
      push Not at hall
      have huniv : (Finset.univ : Finset (Fin 5)) ⊆ C := fun w _ => hall w
      have := Finset.card_le_card huniv
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨w, hw⟩ := hnotall
    have hle : centerDist (graphDistReal (SimpleGraph.cycleGraph 5)) C w ≤ (rOpt : WithTop ℝ) :=
      hCrad ▸ centerDist_le_radius w
    obtain ⟨c, hc, hwc⟩ := centerDist_le_coe_iff.mp hle
    have hne : w ≠ c := fun h => hw (h ▸ hc)
    have hpos : 1 ≤ (SimpleGraph.cycleGraph 5).dist w c :=
      SimpleGraph.connected_cycleGraph_add_one.pos_dist_of_ne hne
    have hwc' : (1 : ℝ) ≤ graphDistReal (SimpleGraph.cycleGraph 5) w c := by
      rw [graphDistReal_eq_cast]; exact_mod_cast hpos
    linarith
  exact hrad_le_one.trans (WithTop.coe_le_coe.mpr (by linarith))

/-- **Case-1 Counterexample B (`main.tex:343–347`, all connected 4-vertex graphs)**:
At `t = 0, k = 2, β = 2, n = 4` (satisfying `n = 4 > 2 * β * k * t = 0`), the 0-round
deterministic `LOCAL` protocol `zeroRoundThresholdProtocol 4` marks all `4 = β * k` vertices as
centers on EVERY connected 4-vertex graph `G`, achieving radius `0` (ratio `α = 0`), strictly
below the literal Theorem 1 formula `2 - (2^2 + 2 * (2 * 2 - 1) * 1) / (4 + 2) = 1/3`. -/
theorem theorem_local_lb_all_graphs_counterexample :
    (2 * (2 : ℝ) * (2 : ℕ) * (0 : ℕ) < (4 : ℝ)) ∧
    (∀ (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj], G.Connected →
        ∀ (id : Fin 4 → ℕ), UniqueIdIn 4 id →
      IsKCenterSolution (graphDistReal G) 2 2 0
        (broadcastCenters (zeroRoundThresholdProtocol 4) G id 0)) ∧
    (0 : ℝ) < (2 : ℝ) - ((2 : ℝ) ^ 2 + (2 : ℝ) * (2 * (2 : ℝ) - 1) * (2 * (0 : ℝ) + 1)) /
      ((4 : ℝ) + (2 : ℝ)) := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  intro G _ _ id hid
  let S := broadcastCenters (zeroRoundThresholdProtocol 4) G id 0
  have hS_univ : S = Finset.univ := by
    ext v
    simp only [S, mem_broadcastCenters, BroadcastProtocol.run,
      zeroRoundThresholdProtocol, decide_eq_true_eq, Finset.mem_univ, iff_true]
    exact (hid.bounds v).2
  change IsKCenterSolution (graphDistReal G) 2 2 0 S
  rw [hS_univ]
  refine isKCenterSolution_of_radius_le
    (by rw [Finset.card_univ, Fintype.card_fin]; norm_num)
    Finset.univ_nonempty fun rOpt _ => ?_
  rw [zero_mul, radius_le_coe_iff]
  intro v
  exact ⟨v, Finset.mem_univ v, by simp [graphDistReal_self]⟩

end LocalLower

end Papers.arxiv_2407_18031
