module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David C. Kutner, Iain A. Stewart,
   "Reconfigurable routing in data center networks", arXiv:2401.13359,
   https://arxiv.org/abs/2401.13359, DOI: https://doi.org/10.1016/j.tcs.2025.115154. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13359.NP
public import PaperLib.Computability.Complexity.MaxWeightMatching
import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Foundations.Data.Rat.Basic
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Tractability Results (Theorem 7, Theorem 11, Corollary 1)

This module formalizes the polynomial-time tractability results of Kutner and Stewart,
*Reconfigurable routing in data center networks* (`arXiv:2401.13359`, `IAIN-SAND-Jan-18.tex`):

* **Theorem 7** (`thm:seven`, citing `[FPS19, Theorem 3.1]`): `RRP(σ = 0, δ = 1)` with a single
  switch is in `P`, proved via polynomial-time Floyd–Warshall static shortest paths and a
  polynomial-time reduction to `PaperLib.Complexity.MaxWeightSimpleBMatching` (which is in `P`
  via Tutte's gadget and Edmonds' maximum-weight matching theorem).
* **Theorem 11** (`thm:sigma0_poly`): `RRP(Δ_S = 1, σ = 0)` with a single switch is in `P`.
* **Corollary 1** (`cor:cliqueP`): `RRP(Δ_S = 1)` with a single switch to which every node is
  connected once is in `P` when the static network is a complete graph with equal edge weights.

## Main results

* `Papers.arxiv_2401_13359.theorem_seven`: `RRPSigmaZeroDeltaOne ∈ P encRRPInstance`.
* `Papers.arxiv_2401_13359.theorem_sigma0_poly`: `RRPSigmaZeroOneSwitch ∈ P encRRPInstance`.
* `Papers.arxiv_2401_13359.corollary_cliqueP`: `RRPClique σ ∈ P encRRPInstance`.
-/

public section

namespace Papers.arxiv_2401_13359

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PaperLib.Complexity

attribute [local fun_prop] encStaticLink_u_polyTime encStaticLink_v_polyTime
  encStaticLink_weight_polyTime encStaticLink_mk_polyTime
  encHybridNetwork_numNodes_polyTime encHybridNetwork_staticLinks_polyTime
  encHybridNetwork_numSwitches_polyTime encHybridNetwork_switchLinks_polyTime
  encHybridNetwork_mk_polyTime encDemand_u_polyTime encDemand_v_polyTime
  encDemand_amount_polyTime encDemand_mk_polyTime encRRPInstance_network_polyTime
  encRRPInstance_mu_polyTime encRRPInstance_demands_polyTime encRRPInstance_kappa_polyTime
  encRRPInstance_mk_polyTime encAugmentedStep_next_polyTime encAugmentedStep_isDynamic_polyTime
  encAugmentedStep_mk_polyTime

/-! ### Floyd–Warshall all-pairs static shortest paths -/

/-- Pointwise addition on `Option ℚ` treating `none` as `+∞`. -/
@[expose]
def optAddRat (a b : Option ℚ) : Option ℚ :=
  match a, b with
  | some x, some y => some (x + y)
  | _, _ => none

/-- Pointwise minimum on `Option ℚ` treating `none` as `+∞`. -/
@[expose]
def optMinRat (a b : Option ℚ) : Option ℚ :=
  match a, b with
  | some x, some y => some (if x ≤ y then x else y)
  | some x, none => some x
  | none, some y => some y
  | none, none => none

/-- Initial Floyd–Warshall distance matrix (direct static link weights and `0` on the diagonal). -/
@[expose]
def fwInit (G : HybridNetwork) : List (Option ℚ) :=
  let n := G.numNodes
  (List.range (n * n)).map fun idx =>
    let u := idx / n
    let v := idx % n
    if u == v then some 0 else G.staticLinkWeight? u v

/-- One relaxation step of Floyd–Warshall allowing intermediate vertex `k`. -/
@[expose]
def fwStep (n : ℕ) (tbl : List (Option ℚ)) (k : ℕ) : List (Option ℚ) :=
  (List.range (n * n)).map fun idx =>
    let u := idx / n
    let v := idx % n
    optMinRat (tbl.getD (u * n + v) none)
      (optAddRat (tbl.getD (u * n + k) none) (tbl.getD (k * n + v) none))

/-- Flat `n × n` all-pairs shortest static path table computed by Floyd–Warshall. -/
@[expose]
def fwAllPairs (G : HybridNetwork) : List (Option ℚ) :=
  (List.range G.numNodes).foldl (fwStep G.numNodes) (fwInit G)

/-- Shortest static path distance from `u` to `v` in `G` (`none` if disconnected). -/
@[expose]
def fwDist (G : HybridNetwork) (u v : ℕ) : Option ℚ :=
  (fwAllPairs G).getD (u * G.numNodes + v) none

/-- A pure-static walk in `G` from `u` to `v` (stored as list of target vertices). -/
@[expose]
def IsStaticWalk (G : HybridNetwork) : ℕ → ℕ → List ℕ → Prop
  | u, v, [] => u = v
  | u, v, w :: rest => (∃ wt, G.HasStaticLink u w wt) ∧ IsStaticWalk G w v rest

/-- Total static weight of a static walk starting at `u`. -/
@[expose]
noncomputable def staticWalkWeight (G : HybridNetwork) : ℕ → List ℕ → ℚ
  | _, [] => 0
  | u, w :: rest => (G.staticLinkWeight? u w).getD 0 + staticWalkWeight G w rest

@[simp] theorem staticWalkWeight_nil (G : HybridNetwork) (u : ℕ) :
    staticWalkWeight G u [] = 0 := rfl

@[simp] theorem staticWalkWeight_cons (G : HybridNetwork) (u w : ℕ) (rest : List ℕ) :
    staticWalkWeight G u (w :: rest) =
      (G.staticLinkWeight? u w).getD 0 + staticWalkWeight G w rest := rfl

theorem staticLinkWeight?_eq_some_iff {G : HybridNetwork} (hG : G.IsWellFormed)
    {a b : ℕ} {w : ℚ} :
    G.staticLinkWeight? a b = some w ↔ G.HasStaticLink a b w := by
  simp only [HybridNetwork.staticLinkWeight?_eq, HybridNetwork.hasStaticLink_iff]
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨e, he, rfl⟩
    have hmem := List.mem_of_find?_eq_some he
    have hpred := List.find?_some he
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpred
    exact ⟨e, hmem, hpred, rfl⟩
  · rintro ⟨e, he, hab, rfl⟩
    have hpred : ((e.u == a && e.v == b) || (e.u == b && e.v == a)) = true := by
      simp [hab]
    have hfind : (G.staticLinks.find? fun e =>
        (e.u == a && e.v == b) || (e.u == b && e.v == a)).isSome = true :=
      List.find?_isSome.mpr ⟨e, he, hpred⟩
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hfind
    refine ⟨e', he', ?_⟩
    have hmem' := List.mem_of_find?_eq_some he'
    have hpred' := List.find?_some he'
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpred'
    have hkey : e'.pairKey = e.pairKey := by
      simp only [StaticLink.pairKey_eq]
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hpred' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [h1, h2, min_comm, max_comm]
    have hnd := hG.2.1
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem'
    have hij : j = i :=
      congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
        (a₁ := ⟨j, by simpa using hj⟩) (a₂ := ⟨i, by simpa using hi⟩) (by simpa using hkey))
    subst hij; rfl

private theorem fwStep_getD {n : ℕ} {tbl : List (Option ℚ)} {k u v : ℕ}
    (hu : u < n) (hv : v < n) :
    (fwStep n tbl k).getD (u * n + v) none =
      optMinRat (tbl.getD (u * n + v) none)
        (optAddRat (tbl.getD (u * n + k) none) (tbl.getD (k * n + v) none)) := by
  have hlt : u * n + v < n * n := by
    have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hu); nlinarith
  have hdiv : (u * n + v) / n = u := by
    rw [Nat.mul_comm u n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv]; omega
  have hmod : (u * n + v) % n = v := by
    rw [Nat.mul_comm u n, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  rw [List.getD_eq_getElem _ _ (by simpa [fwStep] using hlt)]
  simp [fwStep, hdiv, hmod]

private theorem fwInit_getD {G : HybridNetwork} {u v : ℕ}
    (hu : u < G.numNodes) (hv : v < G.numNodes) :
    (fwInit G).getD (u * G.numNodes + v) none =
      if u = v then some 0 else G.staticLinkWeight? u v := by
  have hlt : u * G.numNodes + v < G.numNodes * G.numNodes := by
    have := Nat.mul_le_mul_right G.numNodes (Nat.succ_le_of_lt hu); nlinarith
  have hdiv : (u * G.numNodes + v) / G.numNodes = u := by
    rw [Nat.mul_comm u G.numNodes, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv]; omega
  have hmod : (u * G.numNodes + v) % G.numNodes = v := by
    rw [Nat.mul_comm u G.numNodes, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  rw [List.getD_eq_getElem _ _ (by simpa [fwInit] using hlt)]
  simp [fwInit, hdiv, hmod]

private theorem optMinRat_le_left (a b : Option ℚ) (q : ℚ) (h : optMinRat a b = some q) :
    (∀ x, a = some x → q ≤ x) ∧ (∀ y, b = some y → q ≤ y) ∧
    (∃ x, a = some x ∧ q = x ∨ b = some x ∧ q = x) := by
  cases a <;> cases b <;> simp only [optMinRat] at h
  · cases h
  · obtain ⟨rfl⟩ := h
    refine ⟨(fun _ hc => by cases hc), (fun _ hc => by cases hc; exact le_rfl),
      ⟨_, Or.inr ⟨rfl, rfl⟩⟩⟩
  · obtain ⟨rfl⟩ := h
    refine ⟨(fun _ hc => by cases hc; exact le_rfl), (fun _ hc => by cases hc),
      ⟨_, Or.inl ⟨rfl, rfl⟩⟩⟩
  · obtain ⟨rfl⟩ := h
    split_ifs with hle
    · refine ⟨(fun _ hc => by cases hc; exact le_rfl), (fun _ hc => by cases hc; exact hle),
        ⟨_, Or.inl ⟨rfl, rfl⟩⟩⟩
    · refine ⟨(fun _ hc => by cases hc; exact le_of_not_ge hle),
        (fun _ hc => by cases hc; exact le_rfl), ⟨_, Or.inr ⟨rfl, rfl⟩⟩⟩

private theorem optMinRat_some_of_left {a b : Option ℚ} {x : ℚ} (ha : a = some x) :
    ∃ q, optMinRat a b = some q ∧ q ≤ x := by
  subst ha
  cases b with
  | none => exact ⟨x, rfl, le_rfl⟩
  | some y =>
    simp only [optMinRat]
    split_ifs with hle
    · exact ⟨x, rfl, le_rfl⟩
    · exact ⟨y, rfl, le_of_not_ge hle⟩

private theorem optMinRat_some_of_right {a b : Option ℚ} {y : ℚ} (hb : b = some y) :
    ∃ q, optMinRat a b = some q ∧ q ≤ y := by
  subst hb
  cases a with
  | none => exact ⟨y, rfl, le_rfl⟩
  | some x =>
    simp only [optMinRat]
    split_ifs with hle
    · exact ⟨x, rfl, hle⟩
    · exact ⟨y, rfl, le_rfl⟩

/-- Exact specification of Floyd–Warshall: `fwDist G u v = some q` iff `u` and `v` are connected
by a static walk, and `q` is the minimum weight of all static walks from `u` to `v`. -/
theorem fwDist_spec {G : HybridNetwork} (hG : G.IsWellFormed) {u v : ℕ}
    (hu : u < G.numNodes) (hv : v < G.numNodes) :
    (∀ q, fwDist G u v = some q →
      (∃ w, IsStaticWalk G u v w ∧ staticWalkWeight G u w = q) ∧
      (∀ w, IsStaticWalk G u v w → q ≤ staticWalkWeight G u w)) ∧
    (∀ w, IsStaticWalk G u v w → ∃ q, fwDist G u v = some q ∧ q ≤ staticWalkWeight G u w) := by
  have hwalk_append : ∀ a b c w1 w2, IsStaticWalk G a b w1 → IsStaticWalk G b c w2 →
      IsStaticWalk G a c (w1 ++ w2) ∧
        staticWalkWeight G a (w1 ++ w2) = staticWalkWeight G a w1 + staticWalkWeight G b w2 := by
    intro a b c w1 w2 h1 h2
    induction w1 generalizing a with
    | nil =>
      simp only [IsStaticWalk] at h1; subst h1
      simp [staticWalkWeight, h2]
    | cons x xs ih =>
      obtain ⟨hx, hxs⟩ := h1
      obtain ⟨hw, hwt⟩ := ih x hxs
      refine ⟨⟨hx, hw⟩, ?_⟩
      simp [staticWalkWeight, hwt, add_assoc]
  -- Prefix invariant at stage `k ≤ G.numNodes`
  let internalLt (k : ℕ) (w : List ℕ) : Prop := ∀ x ∈ w.dropLast, x < k
  have hstage : ∀ k ≤ G.numNodes,
      let tbl := ((List.range G.numNodes).take k).foldl (fwStep G.numNodes) (fwInit G)
      (∀ a < G.numNodes, ∀ b < G.numNodes, ∀ q, tbl.getD (a * G.numNodes + b) none = some q →
        ∃ w, IsStaticWalk G a b w ∧ staticWalkWeight G a w = q) ∧
      (∀ a < G.numNodes, ∀ b < G.numNodes, ∀ w, IsStaticWalk G a b w → internalLt k w →
        ∃ q, tbl.getD (a * G.numNodes + b) none = some q ∧ q ≤ staticWalkWeight G a w) := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.take_zero, List.foldl_nil]
      refine ⟨fun a ha b hb q hq => ?_, fun a ha b hb w hw hint => ?_⟩
      · rw [fwInit_getD ha hb] at hq
        split_ifs at hq with hab
        · obtain ⟨rfl⟩ := hq; subst hab; exact ⟨[], rfl, rfl⟩
        · have hhas := (staticLinkWeight?_eq_some_iff hG).mp hq
          exact ⟨[b], ⟨⟨q, hhas⟩, rfl⟩, by simp [staticWalkWeight, hq]⟩
      · cases w with
        | nil =>
          simp only [IsStaticWalk] at hw; subst hw
          rw [fwInit_getD ha hb]; exact ⟨0, by simp, le_rfl⟩
        | cons x rest =>
          cases rest with
          | nil =>
            obtain ⟨⟨wt, hhas⟩, rfl⟩ := hw
            rw [fwInit_getD ha hb]
            split_ifs with hab
            · subst hab
              obtain ⟨e, he, hcases, _⟩ := hhas
              have hne := (hG.1 e he).2.2.1
              rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact absurd (h1.trans h2.symm) hne
            · have hsw := (staticLinkWeight?_eq_some_iff hG).mpr hhas
              exact ⟨wt, hsw, by simp [staticWalkWeight, hsw]⟩
          | cons y rest' =>
            have hx := hint x (by simp)
            omega
    | succ k ih =>
      obtain ⟨ih_sound, ih_opt⟩ := ih (Nat.le_of_succ_le hk)
      have htake : (List.range G.numNodes).take (k + 1) =
          (List.range G.numNodes).take k ++ [k] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega), List.getElem_range]
      simp only [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set tbl := ((List.range G.numNodes).take k).foldl (fwStep G.numNodes) (fwInit G)
      refine ⟨fun a ha b hb q hq => ?_, fun a ha b hb w hw hint => ?_⟩
      · rw [fwStep_getD ha hb] at hq
        obtain ⟨_, _, ⟨x, hx | hx⟩⟩ := optMinRat_le_left _ _ q hq
        · exact ih_sound a ha b hb q (hx.2 ▸ hx.1)
        · cases h1 : tbl.getD (a * G.numNodes + k) none <;>
            cases h2 : tbl.getD (k * G.numNodes + b) none <;>
            simp only [optAddRat, h1, h2] at hx
          · cases hx.1
          · cases hx.1
          · cases hx.1
          · obtain ⟨rfl⟩ := hx.1; obtain ⟨rfl⟩ := hx.2
            obtain ⟨w1, hw1, hwt1⟩ := ih_sound a ha k (by omega) _ h1
            obtain ⟨w2, hw2, hwt2⟩ := ih_sound k (by omega) b hb _ h2
            obtain ⟨hw12, hwt12⟩ := hwalk_append a k b w1 w2 hw1 hw2
            exact ⟨w1 ++ w2, hw12, by rw [hwt12, hwt1, hwt2]⟩
      · -- Optimality: induct on occurrences of `k` in `w.dropLast` (or split at first & last `k`)
        have hrec : ∀ m (w : List ℕ), w.length = m → ∀ a < G.numNodes, ∀ b < G.numNodes,
            IsStaticWalk G a b w → internalLt (k + 1) w →
            ∃ q, (fwStep G.numNodes tbl k).getD (a * G.numNodes + b) none = some q ∧
              q ≤ staticWalkWeight G a w := by
          intro m
          induction m using Nat.strong_induction_on with
          | ind m ihm =>
            intro w hwlen a ha b hb hw hint
            by_cases hkmem : k ∈ w.dropLast
            · -- Split `w` at the first occurrence of `k` in `w.dropLast`
              have hsplit : ∃ w1 w2, w = w1 ++ k :: w2 ∧ w1.length < w.length ∧
                  k ∉ w1 ∧ IsStaticWalk G a k (w1 ++ [k]) ∧ IsStaticWalk G k b w2 ∧
                  staticWalkWeight G a w =
                    staticWalkWeight G a (w1 ++ [k]) + staticWalkWeight G k w2 := by
                -- Induct on `w` to find first `k` in `w.dropLast`
                clear ihm hwlen ha hb hint
                induction w generalizing a with
                | nil => simp at hkmem
                | cons x rest ihw =>
                  cases rest with
                  | nil => simp at hkmem
                  | cons y rest' =>
                    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil y rest'),
                      List.mem_cons] at hkmem
                    by_cases hxk : x = k
                    · subst hxk
                      exact ⟨[], y :: rest', rfl, by simp, by simp,
                        ⟨hw.1, rfl⟩, hw.2, by simp [staticWalkWeight]⟩
                    · have hkrest : k ∈ (y :: rest').dropLast := hkmem.resolve_left (Ne.symm hxk)
                      obtain ⟨w1, w2, heq, hlt, hnot, hw1, hw2, hwt⟩ := ihw x hw.2 hkrest
                      refine ⟨x :: w1, w2, by simp [heq],
                        by simp only [List.length_cons] at hlt ⊢; omega,
                        by simp [Ne.symm hxk, hnot],
                        ⟨hw.1, hw1⟩, hw2, ?_⟩
                      rw [List.cons_append, staticWalkWeight, hwt, staticWalkWeight, add_assoc]
              obtain ⟨w1, w2, rfl, _, hnot1, hw1, hw2, hwt⟩ := hsplit
              have hint1 : internalLt k (w1 ++ [k]) := by
                intro x hx
                rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)] at hx
                simp only [List.dropLast_singleton, List.append_nil] at hx
                have hlt : x < k + 1 := hint x (by
                  have hsub : w1 ⊆ (w1 ++ k :: w2).dropLast := fun z hz => by
                    rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
                    exact List.mem_append_left _ hz
                  exact hsub hx)
                have hne : x ≠ k := fun h => hnot1 (h ▸ hx)
                omega
              obtain ⟨q1, hq1, hle1⟩ := ih_opt a ha k (by omega) (w1 ++ [k]) hw1 hint1
              -- Recursively bound `w2` (shorter than `w1 ++ k :: w2`)
              have hint2 : internalLt (k + 1) w2 := fun x hx => hint x (by
                rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
                exact List.mem_append_right _ (by
                  cases w2 with
                  | nil => simp at hx
                  | cons z zs =>
                    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
                    exact List.mem_cons_of_mem _ hx))
              have hlen2 : w2.length < m := by rw [← hwlen]; simp; omega
              obtain ⟨q2, hq2, hle2⟩ := ihm w2.length hlen2 w2 rfl k (by omega) b hb hw2 hint2
              -- Actually, `w2` might also visit `k`! Even better: split `w` at LAST `k`?
              -- Wait: from `hq2 : (fwStep n tbl k)[k, b] = some q2`, we know `tbl[k, b]` ALREADY?
              -- Check `fwStep n tbl k` at `(k, b)`: `optMinRat tbl[k, b] (optAddRat tbl[k, k]
              -- tbl[k, b])`!
              -- Since all static weights ≥ 0, `tbl[k, k] ≥ 0`, so `optMinRat` = `tbl[k, b]`!!
              have hq2_tbl : ∃ q2', tbl.getD (k * G.numNodes + b) none = some q2' ∧ q2' ≤ q2 := by
                have hnonneg : ∀ a' < G.numNodes, ∀ b' < G.numNodes, ∀ q',
                    tbl.getD (a' * G.numNodes + b') none = some q' → 0 ≤ q' := by
                  intro a' ha' b' hb' q' hq'
                  obtain ⟨w', hw', rfl⟩ := ih_sound a' ha' b' hb' q' hq'
                  clear hq' hw' ha' hb'
                  induction w' generalizing a' with
                  | nil => simp [staticWalkWeight]
                  | cons x xs ihw' =>
                    simp only [staticWalkWeight]
                    have h0 : 0 ≤ (G.staticLinkWeight? a' x).getD 0 := by
                      cases hs : G.staticLinkWeight? a' x with
                      | none => simp
                      | some wt =>
                        obtain ⟨e, he, _, rfl⟩ := (staticLinkWeight?_eq_some_iff hG).mp hs
                        exact (hG.1 e he).2.2.2
                    exact add_nonneg h0 (ihw' x)
                rw [fwStep_getD (by omega) hb] at hq2
                obtain ⟨_, _, ⟨x, hx | hx⟩⟩ := optMinRat_le_left _ _ q2 hq2
                · exact ⟨q2, hx.2 ▸ hx.1, le_rfl⟩
                · cases hkk : tbl.getD (k * G.numNodes + k) none <;>
                    cases hkb : tbl.getD (k * G.numNodes + b) none <;>
                    simp only [optAddRat, hkk, hkb] at hx
                  · cases hx.1
                  · cases hx.1
                  · cases hx.1
                  · obtain ⟨rfl⟩ := hx.1; obtain ⟨rfl⟩ := hx.2
                    have h0 := hnonneg k (by omega) k (by omega) _ hkk
                    exact ⟨_, rfl, by linarith⟩
              obtain ⟨q2', hq2', hle2'⟩ := hq2_tbl
              rw [fwStep_getD ha hb]
              obtain ⟨q, hq, hqle⟩ := optMinRat_some_of_right (a :=
                tbl.getD (a * G.numNodes + b) none)
                (show optAddRat (tbl.getD (a * G.numNodes + k) none) (tbl.getD (k * G.numNodes +
                  b) none) =
                  some (q1 + q2') by rw [hq1, hq2']; rfl)
              exact ⟨q, hq, by linarith⟩
            · -- `k ∉ w.dropLast` → `internalLt k w` directly!
              have hintk : internalLt k w := fun x hx => by
                have := hint x hx; have : x ≠ k := fun h => hkmem (h ▸ hx); omega
              obtain ⟨q0, hq0, hle0⟩ := ih_opt a ha b hb w hw hintk
              rw [fwStep_getD ha hb]
              obtain ⟨q, hq, hqle⟩ := optMinRat_some_of_left hq0
              exact ⟨q, hq, hqle.trans hle0⟩
        exact hrec w.length w rfl a ha b hb hw hint
  obtain ⟨hsound, hopt⟩ := hstage G.numNodes le_rfl
  have htake_all : (List.range G.numNodes).take G.numNodes = List.range G.numNodes := by
    rw [List.take_of_length_le (by simp)]
  simp only [htake_all] at hsound hopt
  refine ⟨fun q hq => ⟨hsound u hu v hv q hq, fun w hw => ?_⟩, fun w hw => ?_⟩
  · obtain ⟨q', hq', hle'⟩ := hopt u hu v hv w hw (fun x hx => by
      -- Every vertex in a static walk of a well-formed network is `< numNodes`
      have hmem_v : ∀ a b p, IsStaticWalk G a b p → ∀ x ∈ p.dropLast, x < G.numNodes := by
        intro a b p hp
        induction p generalizing a with
        | nil => simp
        | cons z zs ihp =>
          cases zs with
          | nil => simp
          | cons z' zs' =>
            intro x hx
            simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil z' zs'), List.mem_cons] at hx
            rcases hx with rfl | hx'
            · obtain ⟨⟨_, e, he, hcases, _⟩, _⟩ := hp
              rcases hcases with ⟨_, rfl⟩ | ⟨rfl, _⟩
              · exact (hG.1 e he).2.1
              · exact (hG.1 e he).1
            · exact ihp z hp.2 x hx'
      exact hmem_v u v w hw x hx)
    have : q = q' := Option.some.inj (hq.symm.trans hq')
    subst this; exact hle'
  · exact hopt u hu v hv w hw (fun x hx => by
      have hmem_v : ∀ a b p, IsStaticWalk G a b p → ∀ x ∈ p.dropLast, x < G.numNodes := by
        intro a b p hp
        induction p generalizing a with
        | nil => simp
        | cons z zs ihp =>
          cases zs with
          | nil => simp
          | cons z' zs' =>
            intro x hx
            simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil z' zs'), List.mem_cons] at hx
            rcases hx with rfl | hx'
            · obtain ⟨⟨_, e, he, hcases, _⟩, _⟩ := hp
              rcases hcases with ⟨_, rfl⟩ | ⟨rfl, _⟩
              · exact (hG.1 e he).2.1
              · exact (hG.1 e he).1
            · exact ihp z hp.2 x hx'
      exact hmem_v u v w hw x hx)

attribute [local irreducible] encHybridNetwork encStaticLink encNat encUnary encRat in
private theorem computableInPolyTime_fwInit :
    ComputableInPolyTime fwInit encHybridNetwork (encList (encOption encRat)) := by
  unfold fwInit
  have hnodes : ComputableInPolyTime HybridNetwork.numNodes encHybridNetwork encUnary :=
    encHybridNetwork_numNodes_polyTime id'
  have hnn : ComputableInPolyTime (fun G : HybridNetwork => G.numNodes * G.numNodes)
      encHybridNetwork encUnary := unary_mul' hnodes hnodes
  refine mapWithInput (encA := encUnary) (encB := encOption encRat) (range.comp' hnn) ?_
  have hG : ComputableInPolyTime (fun p : HybridNetwork × ℕ => p.1)
      (encPair encHybridNetwork encUnary) encHybridNetwork := fst' id'
  have hn : ComputableInPolyTime (fun p : HybridNetwork × ℕ => p.1.numNodes)
      (encPair encHybridNetwork encUnary) encUnary := hnodes.comp' hG
  have hidx : ComputableInPolyTime (fun p : HybridNetwork × ℕ => p.2)
      (encPair encHybridNetwork encUnary) encUnary := snd' id'
  have hu : ComputableInPolyTime (fun p : HybridNetwork × ℕ => p.2 / p.1.numNodes)
      (encPair encHybridNetwork encUnary) encUnary := unary_div' hidx hn
  have hv : ComputableInPolyTime (fun p : HybridNetwork × ℕ => p.2 % p.1.numNodes)
      (encPair encHybridNetwork encUnary) encUnary := unary_mod' hidx hn
  have hsw : ComputableInPolyTime
      (fun p : HybridNetwork × ℕ => p.1.staticLinkWeight? (p.2 / p.1.numNodes) (p.2 % p.1.numNodes))
      (encPair encHybridNetwork encUnary) (encOption encRat) := by
    simp only [HybridNetwork.staticLinkWeight?_eq]
    have hfind : ComputableInPolyTime
        (fun p : HybridNetwork × ℕ => p.1.staticLinks.find? fun e =>
          (e.u == p.2 / p.1.numNodes && e.v == p.2 % p.1.numNodes) ||
          (e.u == p.2 % p.1.numNodes && e.v == p.2 / p.1.numNodes))
        (encPair encHybridNetwork encUnary) (encOption encStaticLink) := by
      refine findWithInput (encA := encStaticLink)
        (encHybridNetwork_staticLinks_polyTime hG) ?_
      have heu : ComputableInPolyTime (fun s : (HybridNetwork × ℕ) × StaticLink => s.2.u)
          (encPair (encPair encHybridNetwork encUnary) encStaticLink) encNat :=
        encStaticLink_u_polyTime (snd' id')
      have hev : ComputableInPolyTime (fun s : (HybridNetwork × ℕ) × StaticLink => s.2.v)
          (encPair (encPair encHybridNetwork encUnary) encStaticLink) encNat :=
        encStaticLink_v_polyTime (snd' id')
      have hub : ComputableInPolyTime
          (fun s : (HybridNetwork × ℕ) × StaticLink => s.1.2 / s.1.1.numNodes)
          (encPair (encPair encHybridNetwork encUnary) encStaticLink) encNat :=
        unary_to_binary.comp' (hu.comp' (fst' id'))
      have hvb : ComputableInPolyTime
          (fun s : (HybridNetwork × ℕ) × StaticLink => s.1.2 % s.1.1.numNodes)
          (encPair (encPair encHybridNetwork encUnary) encStaticLink) encNat :=
        unary_to_binary.comp' (hv.comp' (fst' id'))
      have eqB {f g : ((HybridNetwork × ℕ) × StaticLink) → ℕ}
          (hf : ComputableInPolyTime f (encPair (encPair encHybridNetwork encUnary) encStaticLink)
            encNat)
          (hg : ComputableInPolyTime g (encPair (encPair encHybridNetwork encUnary) encStaticLink)
            encNat) :
          ComputableInPolyTime (fun s => f s == g s)
            (encPair (encPair encHybridNetwork encUnary) encStaticLink) encBool :=
        (funext fun s => by by_cases h : f s = g s <;> simp [h] :
          (fun s => !decide (f s ≠ g s)) = fun s => f s == g s) ▸
          (bool_not.comp' (decide_ne hf hg))
      exact bool_or' (bool_and' (eqB heu hub) (eqB hev hvb)) (bool_and' (eqB heu hvb) (eqB hev hub))
    exact optionMapWithInput hfind (encStaticLink_weight_polyTime (snd' id'))
  exact ite (unary_beq hu hv) (const (some (0 : ℚ))) hsw

attribute [local irreducible] encNat encUnary encRat in
private theorem computableInPolyTime_fwStep :
    ComputableInPolyTime
      (fun q : (ℕ × List (Option ℚ)) × ℕ => fwStep q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary (encList (encOption encRat))) encUnary)
      (encList (encOption encRat)) := by
  have hoptAdd : ComputableInPolyTime (fun p : Option ℚ × Option ℚ => optAddRat p.1 p.2)
      (encPair (encOption encRat) (encOption encRat)) (encOption encRat) := by
    have h := optionElimWithInput (encA := encPair (encOption encRat) (encOption encRat))
      (encB := encRat) (encC := encOption encRat)
      (body := fun (p : Option ℚ × Option ℚ) (x : ℚ) => p.2.elim none (fun y => some (x + y)))
      (fst' id') (const none)
      (optionElimWithInput (encA := encPair (encPair (encOption encRat) (encOption encRat)) encRat)
        (encB := encRat) (encC := encOption encRat)
        (body := fun (s : (Option ℚ × Option ℚ) × ℚ) (y : ℚ) => some (s.2 + y))
        (snd' (fst' id')) (const none)
        ((optionSome encRat).comp' (rat_add' (snd' (fst' id')) (snd' id'))))
    convert h using 1
    funext p; cases p.1 <;> cases p.2 <;> rfl
  have hoptMin : ComputableInPolyTime (fun p : Option ℚ × Option ℚ => optMinRat p.1 p.2)
      (encPair (encOption encRat) (encOption encRat)) (encOption encRat) := by
    have h := optionElimWithInput (encA := encPair (encOption encRat) (encOption encRat))
      (encB := encRat) (encC := encOption encRat)
      (body := fun (p : Option ℚ × Option ℚ) (x : ℚ) =>
        p.2.elim (some x) (fun y => some (if decide (x ≤ y) = true then x else y)))
      (fst' id') (snd' id')
      (optionElimWithInput (encA := encPair (encPair (encOption encRat) (encOption encRat)) encRat)
        (encB := encRat) (encC := encOption encRat)
        (body := fun (s : (Option ℚ × Option ℚ) × ℚ) (y : ℚ) =>
          some (if decide (s.2 ≤ y) = true then s.2 else y))
        (snd' (fst' id')) ((optionSome encRat).comp' (snd' id'))
        ((optionSome encRat).comp'
          (ite (rat_le' (snd' (fst' id')) (snd' id')) (snd' (fst' id')) (snd' id'))))
    convert h using 1
    funext p; cases p.1 <;> cases p.2 <;> simp [optMinRat]
  unfold fwStep
  let encQ := encPair (encPair encUnary (encList (encOption encRat))) encUnary
  let encQIdx := encPair encQ encUnary
  have hnn : ComputableInPolyTime (fun q : (ℕ × List (Option ℚ)) × ℕ => q.1.1 * q.1.1)
      encQ encUnary := unary_mul' (fst' (fst' id')) (fst' (fst' id'))
  refine mapWithInput (encA := encUnary) (encB := encOption encRat) (range.comp' hnn) ?_
  have hn : ComputableInPolyTime (fun s : ((ℕ × List (Option ℚ)) × ℕ) × ℕ => s.1.1.1)
      encQIdx encUnary := fst' (fst' (fst' id'))
  have htbl : ComputableInPolyTime (fun s : ((ℕ × List (Option ℚ)) × ℕ) × ℕ => s.1.1.2)
      encQIdx (encList (encOption encRat)) := snd' (fst' (fst' id'))
  have hk : ComputableInPolyTime (fun s : ((ℕ × List (Option ℚ)) × ℕ) × ℕ => s.1.2)
      encQIdx encUnary := snd' (fst' id')
  have hidx : ComputableInPolyTime (fun s : ((ℕ × List (Option ℚ)) × ℕ) × ℕ => s.2)
      encQIdx encUnary := snd' id'
  have hu : ComputableInPolyTime (fun s : ((ℕ × List (Option ℚ)) × ℕ) × ℕ => s.2 / s.1.1.1)
      encQIdx encUnary := unary_div' hidx hn
  have hv : ComputableInPolyTime (fun s : ((ℕ × List (Option ℚ)) × ℕ) × ℕ => s.2 % s.1.1.1)
      encQIdx encUnary := unary_mod' hidx hn
  have hget (f : (((ℕ × List (Option ℚ)) × ℕ) × ℕ) → ℕ)
      (hf : ComputableInPolyTime f encQIdx encUnary) :
      ComputableInPolyTime (fun s => s.1.1.2.getD (f s) none) encQIdx (encOption encRat) :=
    listGetDWithInput (encA := encOption encRat) (fallback := none) htbl hf
  exact hoptMin.comp'
    ((hget _ (unary_add' (unary_mul' hu hn) hv)).prod
      (hoptAdd.comp' ((hget _ (unary_add' (unary_mul' hu hn) hk)).prod
        (hget _ (unary_add' (unary_mul' hk hn) hv)))))

/-- `fwAllPairs` is computable in polynomial time using the `z / D` denominator-sharing
invariant. -/
theorem computableInPolyTime_fwAllPairs :
    ComputableInPolyTime fwAllPairs encHybridNetwork (encList (encOption encRat)) := by
  have hinit := computableInPolyTime_fwInit
  have hstep := computableInPolyTime_fwStep
  -- Size bound via common denominator `D = ∏ e ∈ staticLinks, e.weight.den`
  let D (G : HybridNetwork) : ℕ := (G.staticLinks.map fun e => e.weight.den).prod
  let Mmax (G : HybridNetwork) : ℕ := (G.staticLinks.map fun e => e.weight.num.natAbs).sum + 1
  have hD_pos : ∀ G, 0 < D G := fun G => by
    dsimp [D]
    exact List.prod_pos fun d hd => by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hd; exact e.weight.den_pos
  have hD_dvd : ∀ G, ∀ e ∈ G.staticLinks, e.weight.den ∣ D G := fun G e he =>
    List.dvd_prod (List.mem_map.mpr ⟨e, he, rfl⟩)
  -- Every `some q` in stage-`k` table has `q = z / D G` with `z ≤ 2^k * Mmax G * D G`
  let inv (G : HybridNetwork) (consumed : List ℕ) (tbl : List (Option ℚ)) : Prop :=
    tbl.length = G.numNodes * G.numNodes ∧
    ∀ q, some q ∈ tbl →
      ∃ z : ℕ, (q = (z : ℚ) / (D G : ℚ) ∨ q = -((z : ℚ) / (D G : ℚ))) ∧
        z ≤ 2 ^ consumed.length * Mmax G * D G
  have hbase : ∀ G, inv G [] (fwInit G) := by
    intro G
    refine ⟨by simp [fwInit], fun q hq => ?_⟩
    obtain ⟨idx, _, hval⟩ := List.mem_map.mp hq
    dsimp only at hval
    split_ifs at hval with h
    · obtain ⟨rfl⟩ := hval; exact ⟨0, Or.inl (by simp), by simp⟩
    · simp only [HybridNetwork.staticLinkWeight?_eq] at hval; rw [Option.map_eq_some_iff] at hval
      obtain ⟨e, he, rfl⟩ := hval
      have hmem := List.mem_of_find?_eq_some he
      have hdvd := hD_dvd G e hmem
      have hDpos := hD_pos G
      have hle_M : e.weight.num.natAbs ≤ Mmax G := by
        have : e.weight.num.natAbs ≤ (G.staticLinks.map fun e => e.weight.num.natAbs).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨e, hmem, rfl⟩)
        dsimp [Mmax]; omega
      let z := e.weight.num.natAbs * (D G / e.weight.den)
      have hz_le : z ≤ 2 ^ 0 * Mmax G * D G := by
        have hdiv_le : D G / e.weight.den ≤ D G := Nat.div_le_self _ _
        dsimp [z]; simp only [one_mul]
        exact Nat.mul_le_mul hle_M hdiv_le
      have heq_abs : (z : ℚ) / (D G : ℚ) = (e.weight.num.natAbs : ℚ) / (e.weight.den : ℚ) := by
        have hDne : (D G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hDpos)
        have hdne : (e.weight.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt e.weight.den_pos)
        have hmul : (D G / e.weight.den : ℕ) * e.weight.den = D G := Nat.div_mul_cancel hdvd
        rw [div_eq_div_iff hDne hdne]
        push_cast [z]
        have hmul' : ((D G / e.weight.den : ℕ) : ℚ) * (e.weight.den : ℚ) = (D G : ℚ) := by
          exact_mod_cast hmul
        linear_combination (e.weight.num.natAbs : ℚ) * hmul'
      refine ⟨z, ?_, hz_le⟩
      by_cases hneg : 0 ≤ e.weight.num
      · left; rw [heq_abs]
        have hnum : (e.weight.num.natAbs : ℚ) = (e.weight.num : ℚ) := by
          rw [← Int.cast_natCast, Int.natAbs_of_nonneg hneg]
        rw [hnum, Rat.num_div_den]
      · right; rw [heq_abs]
        have hnum : -((e.weight.num.natAbs : ℚ)) = (e.weight.num : ℚ) := by
          have : -(e.weight.num.natAbs : ℤ) = e.weight.num := by omega
          exact_mod_cast this
        rw [← neg_div, hnum, Rat.num_div_den]
  have hpres : ∀ G consumed tbl k, consumed ++ [k] <+: List.range G.numNodes →
      inv G consumed tbl → inv G (consumed ++ [k]) (fwStep G.numNodes tbl k) := by
    intro G consumed tbl k _ ⟨htlen, hinv⟩
    refine ⟨by simp [fwStep], fun q hq => ?_⟩
    obtain ⟨idx, _, hval⟩ := List.mem_map.mp hq
    dsimp only at hval
    have hmem_getD : ∀ i, ∀ r, tbl.getD i none = some r → some r ∈ tbl := fun i r hr => by
      by_cases hi : i < tbl.length
      · rw [List.getD_eq_getElem _ _ hi] at hr; rw [← hr]; exact List.getElem_mem hi
      · rw [List.getD_eq_default _ _ (by omega)] at hr; cases hr
    obtain ⟨_, _, ⟨x, hx | hx⟩⟩ := optMinRat_le_left _ _ q hval
    · obtain ⟨z, hz, hzle⟩ := hinv q (hmem_getD _ _ (hx.2 ▸ hx.1))
      refine ⟨z, hz, ?_⟩
      simp only [List.length_append, List.length_singleton, pow_succ]
      nlinarith
    · cases h1 : tbl.getD ((idx / G.numNodes) * G.numNodes + k) none <;>
        cases h2 : tbl.getD (k * G.numNodes + idx % G.numNodes) none <;>
        simp only [optAddRat, h1, h2] at hx
      · cases hx.1
      · cases hx.1
      · cases hx.1
      · obtain ⟨rfl⟩ := hx.1; obtain ⟨rfl⟩ := hx.2
        obtain ⟨z1, hz1, hle1⟩ := hinv _ (hmem_getD _ _ h1)
        obtain ⟨z2, hz2, hle2⟩ := hinv _ (hmem_getD _ _ h2)
        have hsum_le : z1 + z2 ≤ 2 ^ (consumed ++ [k]).length * Mmax G * D G := by
          simp only [List.length_append, List.length_singleton, pow_succ]
          nlinarith
        have hdiff_le : (if z1 ≤ z2 then z2 - z1 else z1 - z2) ≤
            2 ^ (consumed ++ [k]).length * Mmax G * D G := by
          split_ifs <;> omega
        rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
        · exact ⟨z1 + z2, Or.inl (by push_cast; ring), hsum_le⟩
        · by_cases hle : z2 ≤ z1
          · refine ⟨z1 - z2, Or.inl ?_, by split_ifs at hdiff_le <;> omega⟩
            have : ((z1 - z2 : ℕ) : ℚ) = (z1 : ℚ) - (z2 : ℚ) := Nat.cast_sub hle
            rw [this]; ring
          · refine ⟨z2 - z1, Or.inr ?_, by split_ifs at hdiff_le <;> omega⟩
            have : ((z2 - z1 : ℕ) : ℚ) = (z2 : ℚ) - (z1 : ℚ) := Nat.cast_sub (by omega)
            rw [this]; ring
        · by_cases hle : z1 ≤ z2
          · refine ⟨z2 - z1, Or.inl ?_, by split_ifs at hdiff_le; omega⟩
            have : ((z2 - z1 : ℕ) : ℚ) = (z2 : ℚ) - (z1 : ℚ) := Nat.cast_sub hle
            rw [this]; ring
          · refine ⟨z1 - z2, Or.inr ?_, by split_ifs at hdiff_le; omega⟩
            have : ((z1 - z2 : ℕ) : ℚ) = (z1 : ℚ) - (z2 : ℚ) := Nat.cast_sub (by omega)
            rw [this]; ring
        · exact ⟨z1 + z2, Or.inr (by push_cast; ring), hsum_le⟩
  -- Size bound `B G` polynomial in `L = (encHybridNetwork G).length`
  let B (G : HybridNetwork) : ℕ :=
    let L := (encHybridNetwork G).length
    (L * L) * (2 * (9 * (L * L) + 30) + 1)
  have hB : PolyBounded (fun G => (encHybridNetwork G).length) B := by
    dsimp [B]
    have hL : PolyBounded (fun G => (encHybridNetwork G).length)
        (fun G => (encHybridNetwork G).length) := PolyBounded.self
    have hL2 := hL.mul hL
    have hinner := ((PolyBounded.const 9).mul hL2).add (.const 30)
    exact hL2.mul (((PolyBounded.const 2).mul hinner).add (.const 1))
  have hbound : ∀ G consumed tbl, consumed <+: List.range G.numNodes → inv G consumed tbl →
      (encList (encOption encRat) tbl).length ≤ B G := by
    intro G consumed tbl hpref ⟨htlen, hinv⟩
    set L := (encHybridNetwork G).length
    have hlen_n : G.numNodes ≤ L := by
      have := encHybridNetwork_numNodes_length_le G
      rw [encUnary_apply, List.length_replicate] at this
      exact this
    have hlen_s : G.staticLinks.length ≤ L :=
      (SizedListEncoding.length_le (encA := encStaticLink) G.staticLinks).trans
        (encHybridNetwork_staticLinks_length_le G)
    have hcons_le : consumed.length ≤ G.numNodes := by
      have := hpref.length_le; simpa using this
    -- Bound bit-lengths of `D G` and `Mmax G` by `L` and `L * L`
    have hD_pow : D G ≤ 2 ^ (L * L) := by
      have he_den : ∀ e ∈ G.staticLinks, e.weight.den ≤ 2 ^ L := fun e he => by
        have h1 : (encRat e.weight).length ≤ L := by
          have ha := SizedListEncoding.length_elem_le (encA := encStaticLink)
            (encL := encList encStaticLink) G.staticLinks e he
          have hb := encHybridNetwork_staticLinks_length_le G
          have hc := encStaticLink_weight_length_le e
          exact (hc.trans ha).trans hb
        exact le_of_lt (lt_of_lt_of_le (den_lt_two_pow_length_encRat e.weight)
          (Nat.pow_le_pow_right (by omega) h1))
      have hprod_le : ∀ (ls : List StaticLink), (∀ e ∈ ls, e.weight.den ≤ 2 ^ L) →
          (ls.map fun e => e.weight.den).prod ≤ 2 ^ (ls.length * L) := by
        intro ls hls
        induction ls with
        | nil => simp
        | cons e es ihes =>
          simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.add_mul, one_mul,
            Nat.pow_add]
          have h1 := hls e List.mem_cons_self
          have h2 := ihes fun x hx => hls x (List.mem_cons_of_mem _ hx)
          calc
            e.weight.den * (es.map fun e => e.weight.den).prod
                ≤ 2 ^ L * 2 ^ (es.length * L) := Nat.mul_le_mul h1 h2
            _ = 2 ^ (es.length * L) * 2 ^ L := mul_comm _ _
      exact (hprod_le G.staticLinks he_den).trans
        (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right L hlen_s))
    have hM_pow2 : Mmax G < 2 ^ (L + L + 2) := by
      have he_num : ∀ e ∈ G.staticLinks, e.weight.num.natAbs < 2 ^ L := fun e he => by
        have h1 : (encRat e.weight).length ≤ L := by
          have ha := SizedListEncoding.length_elem_le (encA := encStaticLink)
            (encL := encList encStaticLink) G.staticLinks e he
          have hb := encHybridNetwork_staticLinks_length_le G
          have hc := encStaticLink_weight_length_le e
          exact (hc.trans ha).trans hb
        exact lt_of_lt_of_le (natAbs_num_lt_two_pow_length_encRat e.weight)
          (Nat.pow_le_pow_right (by omega) h1)
      have hsum_le : (G.staticLinks.map fun e => e.weight.num.natAbs).sum ≤
        G.staticLinks.length * 2 ^ L := by
        have : ∀ (ls : List StaticLink), (∀ e ∈ ls, e.weight.num.natAbs < 2 ^ L) →
            (ls.map fun e => e.weight.num.natAbs).sum ≤ ls.length * 2 ^ L := by
          intro ls hls
          induction ls with
          | nil => simp
          | cons e es ihes =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
            have h1 := le_of_lt (hls e List.mem_cons_self)
            have h2 := ihes fun x hx => hls x (List.mem_cons_of_mem _ hx)
            omega
        exact this G.staticLinks he_num
      have hlen_lt : G.staticLinks.length < 2 ^ L := lt_of_le_of_lt hlen_s Nat.lt_two_pow_self
      have hmul : G.staticLinks.length * 2 ^ L < 2 ^ L * 2 ^ L :=
        Nat.mul_lt_mul_of_pos_right hlen_lt (Nat.two_pow_pos L)
      rw [← Nat.pow_add] at hmul
      have hpow2 : 2 ^ (L + L) + 1 < 2 ^ (L + L + 2) := by
        have : 1 ≤ 2 ^ (L + L) := Nat.one_le_two_pow
        rw [Nat.pow_succ, Nat.pow_succ]; omega
      dsimp [Mmax]; omega
    refine (length_encList_le _ tbl (b := 9 * (L * L) + 30) fun o ho => ?_).trans ?_
    · cases o with
      | none => simp [encOption_none]
      | some q =>
        obtain ⟨z, hz, hzle⟩ := hinv q ho
        have hDne : (D G : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt (hD_pos G))
        have hdiv : q = Rat.divInt (z : ℤ) (D G : ℤ) ∨ q = Rat.divInt (-(z : ℤ)) (D G : ℤ) := by
          rcases hz with rfl | rfl
          · left; rw [Rat.divInt_eq_div]; simp
          · right; rw [Rat.divInt_eq_div]; push_cast; rw [neg_div]
        have hq_num : q.num.natAbs ≤ z := by
          rcases hdiv with h | h <;> rw [h]
          · simpa using Rat.natAbs_num_divInt_le (z : ℤ) (D G : ℤ) hDne
          · simpa using Rat.natAbs_num_divInt_le (-(z : ℤ)) (D G : ℤ) hDne
        have hq_den : q.den ≤ D G := by
          rcases hdiv with h | h <;> rw [h]
          · simpa using Rat.den_divInt_le (z : ℤ) (D G : ℤ) hDne
          · simpa using Rat.den_divInt_le (-(z : ℤ)) (D G : ℤ) hDne
        have hz_pow : z < 2 ^ (3 * (L * L) + 8) := by
          have h1 : 2 ^ consumed.length ≤ 2 ^ L :=
            Nat.pow_le_pow_right (by omega) (hcons_le.trans hlen_n)
          have h2 : z < 2 ^ L * 2 ^ (L + L + 2) * 2 ^ (L * L) := by
            calc
              z ≤ 2 ^ consumed.length * Mmax G * D G := hzle
              _ ≤ 2 ^ L * Mmax G * D G := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
              _ < 2 ^ L * 2 ^ (L + L + 2) * D G := by
                have := Nat.mul_lt_mul_of_pos_left hM_pow2 (Nat.two_pow_pos L)
                exact Nat.mul_lt_mul_of_pos_right this (hD_pos G)
              _ ≤ 2 ^ L * 2 ^ (L + L + 2) * 2 ^ (L * L) :=
                Nat.mul_le_mul_left _ hD_pow
          rw [← Nat.pow_add, ← Nat.pow_add] at h2
          refine lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) ?_)
          nlinarith
        have hnum_sz : z.size ≤ 3 * (L * L) + 8 := Nat.size_le.mpr hz_pow
        have hden_sz : (D G).size ≤ 3 * (L * L) + 8 :=
          Nat.size_le.mpr (lt_of_le_of_lt hD_pow (Nat.pow_lt_pow_right (by omega) (by nlinarith)))
        have hrat_len := length_encRat_le q hq_num hq_den
        simp only [encOption_some, List.length_cons]
        omega
    · refine Nat.mul_le_mul_right _ ?_
      rw [htlen]
      exact Nat.mul_le_mul hlen_n hlen_n
  exact (ComputableInPolyTime.foldlWith_spec
    (par := HybridNetwork.numNodes) (list := fun G => List.range G.numNodes) (init := fwInit)
    (step := fwStep) (by fun_prop) (by fun_prop) hinit hstep inv hbase hpres hB hbound).1

/-! ### Reduction from `RRP(σ = 0, δ = 1)` (1 switch) to `MaxWeightSimpleBMatching` -/

/-- Polynomial-time reduction from 1-switch `RRP(σ = 0, δ = 1)` to `MaxWeightSimpleBMatching`. -/
@[expose]
def rrpToSB (inst : RRPInstance) : SimpleBMatchingInstance :=
  if !(checkWellFormed ⊤ inst && (inst.network.numSwitches == 1)) then
    ⟨0, [], [], 1⟩
  else
    let G := inst.network
    let n := G.numNodes
    let dist := fwAllPairs G
    let cap := (List.range n).map fun v => min (G.extPortDegree v) n
    let someSum : ℚ := ((inst.demands.filter fun d =>
      (dist.getD (d.u * n + d.v) none).isSome).map fun d =>
        d.amount * (dist.getD (d.u * n + d.v) none).getD 0).sum
    let noneSum : ℚ := ((inst.demands.filter fun d =>
      !(dist.getD (d.u * n + d.v) none).isSome).map fun d => d.amount * inst.mu).sum
    let kNone : ℕ := (inst.demands.filter fun d =>
      !(dist.getD (d.u * n + d.v) none).isSome).length
    let Mbig : ℚ := someSum + inst.kappa + 1
    let Btot : ℚ := someSum + noneSum + (kNone : ℚ) * Mbig
    if kNone == 0 && decide (someSum ≤ inst.kappa) then
      ⟨0, [], [], 0⟩
    else
      let edges : List WeightedEdge := (List.range n).flatMap fun u =>
        ((List.range n).filter fun v => decide (u < v)).map fun v =>
          let sav (a b : ℕ) : ℚ :=
            match inst.demands.find? (fun d => d.u == a && d.v == b) with
            | none => 0
            | some d =>
              match dist.getD (a * n + b) none with
              | none => Mbig
              | some s => if inst.mu ≤ s then d.amount * (s - inst.mu) else 0
          ⟨u, v, sav u v + sav v u⟩
      ⟨n, cap, edges, Btot - inst.kappa⟩

theorem rrpToSB_eq (inst : RRPInstance) :
    rrpToSB inst =
      if !(checkWellFormed ⊤ inst && (inst.network.numSwitches == 1)) then
        ⟨0, [], [], 1⟩
      else
        let G := inst.network
        let n := G.numNodes
        let dist := fwAllPairs G
        let cap := (List.range n).map fun v => min (G.extPortDegree v) n
        let someSum : ℚ := ((inst.demands.filter fun d =>
          (dist.getD (d.u * n + d.v) none).isSome).map fun d =>
            d.amount * (dist.getD (d.u * n + d.v) none).getD 0).sum
        let noneSum : ℚ := ((inst.demands.filter fun d =>
          !(dist.getD (d.u * n + d.v) none).isSome).map fun d => d.amount * inst.mu).sum
        let kNone : ℕ := (inst.demands.filter fun d =>
          !(dist.getD (d.u * n + d.v) none).isSome).length
        let Mbig : ℚ := someSum + inst.kappa + 1
        let Btot : ℚ := someSum + noneSum + (kNone : ℚ) * Mbig
        if kNone == 0 && decide (someSum ≤ inst.kappa) then
          ⟨0, [], [], 0⟩
        else
          let edges : List WeightedEdge := (List.range n).flatMap fun u =>
            ((List.range n).filter fun v => decide (u < v)).map fun v =>
              let sav (a b : ℕ) : ℚ :=
                match inst.demands.find? (fun d => d.u == a && d.v == b) with
                | none => 0
                | some d =>
                  match dist.getD (a * n + b) none with
                  | none => Mbig
                  | some s => if inst.mu ≤ s then d.amount * (s - inst.mu) else 0
              ⟨u, v, sav u v + sav v u⟩
          ⟨n, cap, edges, Btot - inst.kappa⟩ := rfl

end Papers.arxiv_2401_13359
