module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kahlil Dozier, Justin Beltran, Kylie Berg,
   Hugo Matousek, Loqman Salamatian, Ethan Katz-Bassett, Dan Rubenstein, "Technical Report:
   Toward Applying Quantum Computing to Network Verification", arXiv:2410.17184,
   https://arxiv.org/abs/2410.17184, DOI: https://doi.org/10.1145/3696348.3696891. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17184.AmplifiedGrover
public import Papers.arxiv_2410_17184.Defs
public import Papers.arxiv_2410_17184.GroverSearch
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod

/-!
# Data Plane and Control Plane Network Verification Theorems and Concrete Witnesses

Formalization of Sections 4.1, 4.2, and 5.2 of `arXiv:2410.17184` (*Technical Report: Toward
Applying Quantum Computing to Network Verification*, `main.tex:240-268, 336-358`):

- **Section 4.1 Data Plane Verification** (`main.tex:240-252`):
  - Loop-bound dichotomy explaining why header modification complicates verification
    (`main.tex:242`): with static headers, any reachable destination is reached in `< |V|` hops
    (`DataPlaneNetwork.static_headers_reach_lt_card`); with `n`-bit header modification, the sharp
    state-space bound is `< |V| * 2^n` (`DataPlaneNetwork.general_reach_lt_card_mul_two_pow`),
    and cycles can be traversed and subsequently exited (`witnessDataPlane_cycle_exit`).
  - Grover speedup for bounded-hop verification (`DataPlaneNetwork.grover_verification_success`,
    specialized to `maxHops = 100` in `witnessDataPlane_grover_nonvacuity`).
- **Section 4.2 Control Plane Verification** (`main.tex:255-268`):
  - Grover and Brassard–Høyer Amplified Grover verification for `maxFailures`-bounded link-failure
    waypoint avoidance (`ControlPlaneNetwork.grover_verification_success`,
    `ControlPlaneNetwork.amplifiedGrover_verification_success`).
  - Concrete non-degenerate 5-router, 5-edge control plane network with a walk-sound preference
    routing protocol (`witnessControlPlaneNetwork`, `witnessRoutingProtocol`) witnessing both
    standard Grover (`maxFailures = 10`) and strict Amplified Grover speedup (`p = 1 / 5` vs.
    `p = 1 / 2`) on single-link failures (`witnessControlPlane_amplifiedGrover_speedup`).
- **Section 5.2 3-Node Outage Connectivity** (`main.tex:336-358`):
  - On the 3-node, 3-edge triangle topology (`K₃`), exact characterization and count (`3` of `8`
    outage combinations) of link-failure patterns disconnecting `C` from `A`
    (`triangle_unreachable_iff`, `triangle_unreachable_count`).

## Main results

- `Papers.arxiv_2410_17184.DataPlaneNetwork.static_headers_reach_lt_card`
- `Papers.arxiv_2410_17184.DataPlaneNetwork.general_reach_lt_card_mul_two_pow`
- `Papers.arxiv_2410_17184.DataPlaneNetwork.grover_verification_success`
- `Papers.arxiv_2410_17184.ControlPlaneNetwork.grover_verification_success`
- `Papers.arxiv_2410_17184.ControlPlaneNetwork.amplifiedGrover_verification_success`
- `Papers.arxiv_2410_17184.witnessDataPlane_cycle_exit`
- `Papers.arxiv_2410_17184.witnessDataPlane_grover_nonvacuity`
- `Papers.arxiv_2410_17184.witnessControlPlane_amplifiedGrover_speedup`
- `Papers.arxiv_2410_17184.triangle_unreachable_count`
-/

public section

namespace Papers.arxiv_2410_17184

open Cslib.BitString Cslib.Quantum Finset

/-! ### Section 4.1: Data Plane Reachability Bounds and Grover Verification -/

namespace DataPlaneNetwork

variable {V : Type*} {n : ℕ}

private theorem rawTrace_add (net : DataPlaneNetwork V n) (h : Cslib.BitString n) (a b : ℕ)
    (heq : net.rawTrace h a = net.rawTrace h b) (k : ℕ) :
    net.rawTrace h (a + k) = net.rawTrace h (b + k) := by
  induction k with
  | zero => simpa using heq
  | succ k ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, rawTrace_succ, rawTrace_succ, ih]

/-- **General finite-state Pigeonhole bound for Data Plane verification** (Section 4.1,
`main.tex:242`): in any finite router network with `n`-bit header modification, if a packet
reaches `net.dst` at some hop `t`, then it reaches `net.dst` in strictly fewer than
`Fintype.card V * 2 ^ n` hops. -/
theorem general_reach_lt_card_mul_two_pow [Fintype V] (net : DataPlaneNetwork V n)
    (h : Cslib.BitString n) {t : ℕ} (ht : (net.rawTrace h t).1 = net.dst) :
    ∃ t₀ < Fintype.card V * 2 ^ n, (net.rawTrace h t₀).1 = net.dst := by
  classical
  have hEx : ∃ s, (net.rawTrace h s).1 = net.dst := ⟨t, ht⟩
  let t₀ := Nat.find hEx
  have ht₀ : (net.rawTrace h t₀).1 = net.dst := Nat.find_spec hEx
  refine ⟨t₀, ?_, ht₀⟩
  by_contra hge
  push Not at hge
  have hcard : Fintype.card (V × Cslib.BitString n) < Fintype.card (Fin (t₀ + 1)) := by
    rw [Fintype.card_prod, Cslib.BitString.card, Fintype.card_fin]
    omega
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (t₀ + 1) => net.rawTrace h k.1) hcard
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this j i hij.symm heq.symm (by omega)
  have hjt₀ : j.1 ≤ t₀ := Nat.lt_succ_iff.mp j.2
  have hdiff_lt : i.1 + (t₀ - j.1) < t₀ := by omega
  have hstep := rawTrace_add net h i.1 j.1 heq (t₀ - j.1)
  rw [Nat.add_sub_of_le hjt₀] at hstep
  have hreach : (net.rawTrace h (i.1 + (t₀ - j.1))).1 = net.dst := by
    rw [hstep, ht₀]
  exact Nat.find_min hEx hdiff_lt hreach

/-- **Static-header Pigeonhole bound** (Section 4.1, `main.tex:242`): when forwarding rules never
modify packet headers, cycles can never be exited, so any packet reaching `net.dst` reaches it in
strictly fewer than `Fintype.card V` hops. -/
theorem static_headers_reach_lt_card [Fintype V] (net : DataPlaneNetwork V n)
    (hstat : ∀ v h, (net.forward v h).2 = h) (h : Cslib.BitString n) {t : ℕ}
    (ht : (net.rawTrace h t).1 = net.dst) :
    ∃ t₀ < Fintype.card V, (net.rawTrace h t₀).1 = net.dst := by
  classical
  have hsnd : ∀ k, (net.rawTrace h k).2 = h := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [rawTrace_succ, hstat, ih]
  have hEx : ∃ s, (net.rawTrace h s).1 = net.dst := ⟨t, ht⟩
  let t₀ := Nat.find hEx
  have ht₀ : (net.rawTrace h t₀).1 = net.dst := Nat.find_spec hEx
  refine ⟨t₀, ?_, ht₀⟩
  by_contra hge
  push Not at hge
  have hcard : Fintype.card V < Fintype.card (Fin (t₀ + 1)) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨i, j, hij, hfst⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (t₀ + 1) => (net.rawTrace h k.1).1) hcard
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this j i hij.symm hfst.symm (by omega)
  have heq : net.rawTrace h i.1 = net.rawTrace h j.1 :=
    Prod.ext hfst ((hsnd i.1).trans (hsnd j.1).symm)
  have hjt₀ : j.1 ≤ t₀ := Nat.lt_succ_iff.mp j.2
  have hdiff_lt : i.1 + (t₀ - j.1) < t₀ := by omega
  have hstep := rawTrace_add net h i.1 j.1 heq (t₀ - j.1)
  rw [Nat.add_sub_of_le hjt₀] at hstep
  have hreach : (net.rawTrace h (i.1 + (t₀ - j.1))).1 = net.dst := by
    rw [hstep, ht₀]
  exact Nat.find_min hEx hdiff_lt hreach

/-- **Grover Data Plane verification theorem** (Section 4.1, `main.tex:242-252`):
if a data plane network has `k ≥ 1` `n`-bit headers traversing more than `maxHops` hops
(e.g., `maxHops = 100`), Grover's algorithm on `net.toNWVInstance maxHops` finds a violating
header with probability at least `1 - k / 2^n` using at most `(π / 4) √(2^n / k)` oracle
evaluations. -/
theorem grover_verification_success [DecidableEq V] (net : DataPlaneNetwork V n) (maxHops : ℕ)
    (hk : 1 ≤ (net.toNWVInstance maxHops).solutionCount) :
    1 - ((net.toNWVInstance maxHops).solutionCount : ℝ) / (2 ^ n : ℝ) ≤
        (net.toNWVInstance maxHops).groverSuccessProb
          (net.toNWVInstance maxHops).optimalGroverIterates ∧
      ((net.toNWVInstance maxHops).optimalGroverIterates : ℝ) ≤
        Real.pi / 4 *
          Real.sqrt ((2 ^ n : ℝ) / ((net.toNWVInstance maxHops).solutionCount : ℝ)) :=
  (net.toNWVInstance maxHops).grover_multi_solution_success hk

end DataPlaneNetwork

/-! ### Concrete Non-Degenerate Data Plane Witness (Section 4.1) -/

/-- Concrete 3-router, 2-bit-header data plane network witnessing both:
1. a header (`00`) that traverses a router cycle `0 → 1 → 0 → 1 → 0` and then exits to `dst = 2`
   on hop `5 > |V| = 3` via deterministic header modification (`main.tex:242`), and
2. a violating header (`11`) that loops forever (`exceedsHops 100 = true`). -/
def witnessDataPlaneNetwork : DataPlaneNetwork (Fin 3) 2 where
  src := 0
  dst := 2
  forward v h :=
    match v.1, h 0, h 1 with
    | 0, false, false => (1, fun _ => false)
    | 1, false, false => (0, fun i => decide (i.1 = 0))
    | 0, true, false => (1, fun i => decide (i.1 = 0))
    | 1, true, false => (0, fun i => decide (i.1 = 1))
    | 0, false, true => (2, fun i => decide (i.1 = 1))
    | 0, true, true => (1, fun _ => true)
    | 1, true, true => (0, fun _ => true)
    | _, _, _ => (v, h)

/-- Helper: concrete 2-bit header `01` (`h 0 = true, h 1 = false`). -/
private def hdr01 : Cslib.BitString 2 := fun i => decide (i.1 = 0)

/-- Helper: concrete 2-bit header `10` (`h 0 = false, h 1 = true`). -/
private def hdr10 : Cslib.BitString 2 := fun i => decide (i.1 = 1)

/-- **Permissible cycle exited via header modification** (`main.tex:242`):
in `witnessDataPlaneNetwork`, header `00` (`fun _ => false`) revisits router `0` at hops `0`, `2`,
and `4`, does not reach `dst = 2` within `|V| = 3` hops, and then exits the cycle to reach
`dst = 2` at hop `5` (hence passes the 100-hop bound). -/
theorem witnessDataPlane_cycle_exit :
    (witnessDataPlaneNetwork.rawTrace (fun _ => false) 0).1 = 0 ∧
      (witnessDataPlaneNetwork.rawTrace (fun _ => false) 2).1 = 0 ∧
      (witnessDataPlaneNetwork.rawTrace (fun _ => false) 4).1 = 0 ∧
      (∀ t ≤ 4, (witnessDataPlaneNetwork.rawTrace (fun _ => false) t).1 ≠ 2) ∧
      (witnessDataPlaneNetwork.rawTrace (fun _ => false) 5).1 = 2 ∧
      witnessDataPlaneNetwork.exceedsHops 100 (fun _ => false) = false := by
  have h0 : witnessDataPlaneNetwork.rawTrace (fun _ => false) 0 = (0, fun _ => false) := by
    simp [witnessDataPlaneNetwork]
  have h1 : witnessDataPlaneNetwork.rawTrace (fun _ => false) 1 = (1, fun _ => false) := by
    rw [DataPlaneNetwork.rawTrace_succ, h0]; rfl
  have h2 : witnessDataPlaneNetwork.rawTrace (fun _ => false) 2 = (0, hdr01) := by
    rw [DataPlaneNetwork.rawTrace_succ, h1]; rfl
  have h3 : witnessDataPlaneNetwork.rawTrace (fun _ => false) 3 = (1, hdr01) := by
    rw [DataPlaneNetwork.rawTrace_succ, h2]; rfl
  have h4 : witnessDataPlaneNetwork.rawTrace (fun _ => false) 4 = (0, hdr10) := by
    rw [DataPlaneNetwork.rawTrace_succ, h3]; rfl
  have h5 : witnessDataPlaneNetwork.rawTrace (fun _ => false) 5 = (2, hdr10) := by
    rw [DataPlaneNetwork.rawTrace_succ, h4]; rfl
  refine ⟨by rw [h0], by rw [h2], by rw [h4], ?_, by rw [h5], ?_⟩
  · intro t ht
    interval_cases t
    · rw [h0]; decide
    · rw [h1]; decide
    · rw [h2]; decide
    · rw [h3]; decide
    · rw [h4]; decide
  · cases hval : witnessDataPlaneNetwork.exceedsHops 100 (fun _ => false)
    · rfl
    · exfalso
      have hall := (witnessDataPlaneNetwork.exceedsHops_eq_true_iff 100 (fun _ => false)).mp hval
      exact hall 5 (by norm_num) (by rw [h5]; rfl)

private theorem witnessDataPlane_hdr11_loop (t : ℕ) :
    witnessDataPlaneNetwork.rawTrace (fun _ => true) t =
      if t % 2 = 0 then (0, fun _ => true) else (1, fun _ => true) := by
  induction t with
  | zero => simp [witnessDataPlaneNetwork]
  | succ k ih =>
    rw [DataPlaneNetwork.rawTrace_succ, ih]
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      simp [hk, hk1, witnessDataPlaneNetwork]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp [hk, hk1, witnessDataPlaneNetwork]

/-- **Unconditional non-degenerate Data Plane witness at `maxHops = 100`**:
in `witnessDataPlaneNetwork`, header `11` (`fun _ => true`) is the unique 2-bit header traversing
more than 100 hops (`solutionCount = 1`), and Grover's algorithm finds it with exact probability
`1` (`100%`) in `1` iterate. -/
theorem witnessDataPlane_grover_nonvacuity :
    witnessDataPlaneNetwork.exceedsHops 100 (fun _ => true) = true ∧
      (witnessDataPlaneNetwork.toNWVInstance 100).solutionCount = 1 ∧
      (witnessDataPlaneNetwork.toNWVInstance 100).groverSuccessProb 1 = 1 := by
  have h11 : witnessDataPlaneNetwork.exceedsHops 100 (fun _ => true) = true := by
    rw [DataPlaneNetwork.exceedsHops_eq_true_iff]
    intro t _
    rw [witnessDataPlane_hdr11_loop]
    split_ifs <;> decide
  have h00 : witnessDataPlaneNetwork.exceedsHops 100 (fun _ => false) = false :=
    witnessDataPlane_cycle_exit.2.2.2.2.2
  have h01_reach : (witnessDataPlaneNetwork.rawTrace hdr01 3).1 = witnessDataPlaneNetwork.dst := by
    have s0 : witnessDataPlaneNetwork.rawTrace hdr01 0 = (0, hdr01) := by
      simp [witnessDataPlaneNetwork]
    have s1 : witnessDataPlaneNetwork.rawTrace hdr01 1 = (1, hdr01) := by
      rw [DataPlaneNetwork.rawTrace_succ, s0]; rfl
    have s2 : witnessDataPlaneNetwork.rawTrace hdr01 2 = (0, hdr10) := by
      rw [DataPlaneNetwork.rawTrace_succ, s1]; rfl
    have s3 : witnessDataPlaneNetwork.rawTrace hdr01 3 = (2, hdr10) := by
      rw [DataPlaneNetwork.rawTrace_succ, s2]; rfl
    rw [s3]; rfl
  have h01 : witnessDataPlaneNetwork.exceedsHops 100 hdr01 = false := by
    cases hval : witnessDataPlaneNetwork.exceedsHops 100 hdr01
    · rfl
    · exfalso
      have hall := (witnessDataPlaneNetwork.exceedsHops_eq_true_iff 100 hdr01).mp hval
      exact hall 3 (by norm_num) h01_reach
  have h10_reach : (witnessDataPlaneNetwork.rawTrace hdr10 1).1 = witnessDataPlaneNetwork.dst := by
    have s0 : witnessDataPlaneNetwork.rawTrace hdr10 0 = (0, hdr10) := by
      simp [witnessDataPlaneNetwork]
    have s1 : witnessDataPlaneNetwork.rawTrace hdr10 1 = (2, hdr10) := by
      rw [DataPlaneNetwork.rawTrace_succ, s0]; rfl
    rw [s1]; rfl
  have h10 : witnessDataPlaneNetwork.exceedsHops 100 hdr10 = false := by
    cases hval : witnessDataPlaneNetwork.exceedsHops 100 hdr10
    · rfl
    · exfalso
      have hall := (witnessDataPlaneNetwork.exceedsHops_eq_true_iff 100 hdr10).mp hval
      exact hall 1 (by norm_num) h10_reach
  have huniq : ∀ h : Cslib.BitString 2,
      witnessDataPlaneNetwork.exceedsHops 100 h = true ↔ h = (fun _ => true) := by
    intro h
    constructor
    · intro hh
      cases hb0 : h 0 <;> cases hb1 : h 1
      · have heq : h = (fun _ => false) := by
          funext i; fin_cases i <;> simp [hb0, hb1]
        rw [heq, h00] at hh; exact absurd hh (by decide)
      · have heq : h = hdr10 := by
          funext i; fin_cases i <;> simp [hdr10, hb0, hb1]
        rw [heq, h10] at hh; exact absurd hh (by decide)
      · have heq : h = hdr01 := by
          funext i; fin_cases i <;> simp [hdr01, hb0, hb1]
        rw [heq, h01] at hh; exact absurd hh (by decide)
      · funext i; fin_cases i <;> simp [hb0, hb1]
    · rintro rfl; exact h11
  have hcount : (witnessDataPlaneNetwork.toNWVInstance 100).solutionCount = 1 := by
    rw [NWVInstance.solutionCount_eq_card_filter]
    have hfilt : Finset.univ.filter (fun h : Cslib.BitString 2 =>
        (witnessDataPlaneNetwork.toNWVInstance 100).oracle h = true) = {fun _ => true} := by
      ext h
      simp [huniq]
    rw [hfilt, Finset.card_singleton]
  exact ⟨h11, hcount, grover_four_one_successProb_one _ hcount⟩

/-! ### Section 4.2: Control Plane Verification Theorems -/

namespace ControlPlaneNetwork

variable {V : Type*} {n : ℕ}

/-- **Grover Control Plane verification theorem** (Section 4.2, `main.tex:255-264`):
if a control plane network with `n = |E|` links has `k ≥ 1` failure patterns of weight at most
`maxFailures` (`maxFailures = 10` in Section 4.2) causing `proto` to route `src` to `dst`
without passing through `waypoint`, Grover's algorithm finds one with probability at least
`1 - k / 2^n` in at most `(π / 4) √(2^n / k)` oracle evaluations. -/
theorem grover_verification_success [DecidableEq V] (net : ControlPlaneNetwork V n)
    (proto : RoutingProtocol V) (maxFailures : ℕ)
    (hk : 1 ≤ (net.toNWVInstance proto maxFailures).solutionCount) :
    1 - ((net.toNWVInstance proto maxFailures).solutionCount : ℝ) / (2 ^ n : ℝ) ≤
        (net.toNWVInstance proto maxFailures).groverSuccessProb
          (net.toNWVInstance proto maxFailures).optimalGroverIterates ∧
      ((net.toNWVInstance proto maxFailures).optimalGroverIterates : ℝ) ≤
        Real.pi / 4 *
          Real.sqrt ((2 ^ n : ℝ) / ((net.toNWVInstance proto maxFailures).solutionCount : ℝ)) :=
  (net.toNWVInstance proto maxFailures).grover_multi_solution_success hk

/-- **Amplified Grover Control Plane verification theorem** (Section 4.2, `main.tex:267`):
initializing the `n` link qubits in `biasedState n p` (`p ∈ [0, 1]`), whenever the initial
violation probability `a = goodProb (net.avoidsWaypoint proto maxFailures) (biasedState n p)`
is positive, Brassard–Høyer amplitude amplification succeeds with probability at least `1 - a`
in at most `π / (4 √a)` iterations. -/
theorem amplifiedGrover_verification_success [DecidableEq V] (net : ControlPlaneNetwork V n)
    (proto : RoutingProtocol V) (maxFailures : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hpos : 0 < goodProb (net.avoidsWaypoint proto maxFailures) (biasedState n p)) :
    let f := net.avoidsWaypoint proto maxFailures
    let ψ₀ := biasedState n p
    1 - goodProb f ψ₀ ≤ goodProb f (ampAmpIter ψ₀ f ⌊Real.pi / (4 * ampAmpAngle ψ₀ f)⌋₊) ∧
      (⌊Real.pi / (4 * ampAmpAngle ψ₀ f)⌋₊ : ℝ) ≤
        Real.pi / (4 * Real.sqrt (goodProb f ψ₀)) :=
  ampAmp_optimal_success (norm_biasedState hp0 hp1) (net.avoidsWaypoint proto maxFailures) hpos

end ControlPlaneNetwork

/-! ### Concrete Non-Degenerate Control Plane Witness (Section 4.2) -/

/-- Underlying 5-router, 5-edge graph on `Fin 5`:
primary path `0 — 1 — 3` through waypoint `E = 1`, plus backup path `0 — 2 — 4 — 3` avoiding `1`. -/
def witnessControlPlaneGraph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromEdgeSet
    ({s((0 : Fin 5), (1 : Fin 5)), s(1, 3), s(0, 2), s(2, 4), s(4, 3)} : Set (Sym2 (Fin 5)))

/-- Bijective link labeling of the 5 edges of `witnessControlPlaneGraph`. -/
def witnessControlPlaneLink : Fin 5 ↪ Sym2 (Fin 5) where
  toFun
    | ⟨0, _⟩ => s(0, 1)
    | ⟨1, _⟩ => s(1, 3)
    | ⟨2, _⟩ => s(0, 2)
    | ⟨3, _⟩ => s(2, 4)
    | ⟨4, _⟩ => s(4, 3)
  inj' := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp at h ⊢

/-- Concrete 5-router, 5-edge control plane network (`C = 0`, `D = 3`, `E = 1`). -/
def witnessControlPlaneNetwork : ControlPlaneNetwork (Fin 5) 5 where
  graph := witnessControlPlaneGraph
  link := witnessControlPlaneLink
  link_mem := by
    intro i
    fin_cases i
    · change s((0 : Fin 5), (1 : Fin 5)) ∈ witnessControlPlaneGraph.edgeSet
      simp [witnessControlPlaneGraph]
    · change s((1 : Fin 5), (3 : Fin 5)) ∈ witnessControlPlaneGraph.edgeSet
      simp [witnessControlPlaneGraph]
    · change s((0 : Fin 5), (2 : Fin 5)) ∈ witnessControlPlaneGraph.edgeSet
      simp [witnessControlPlaneGraph]
    · change s((2 : Fin 5), (4 : Fin 5)) ∈ witnessControlPlaneGraph.edgeSet
      simp [witnessControlPlaneGraph]
    · change s((4 : Fin 5), (3 : Fin 5)) ∈ witnessControlPlaneGraph.edgeSet
      simp [witnessControlPlaneGraph]
  link_surj := by
    intro e he
    simp only [witnessControlPlaneGraph, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
      Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he.1 with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
  src := 0
  dst := 3
  waypoint := 1

/-- Concrete walk-sound BGP/IGP preference routing protocol on `Fin 5`:
routes `0 → 3` via the preferred primary path `[0, 1, 3]` through waypoint `1` whenever both
primary links are up, and reroutes onto the backup path `[0, 2, 4, 3]` (bypassing `1`) when the
primary path fails while all backup links survive. -/
noncomputable def witnessRoutingProtocol : RoutingProtocol (Fin 5) where
  route H u v := by
    classical
    exact if u = 0 ∧ v = 3 then
      if H.Adj 0 1 ∧ H.Adj 1 3 then some [0, 1, 3]
      else if H.Adj 0 2 ∧ H.Adj 2 4 ∧ H.Adj 4 3 then some [0, 2, 4, 3]
      else none
    else none
  route_valid := by
    classical
    intro H u v p hp
    split_ifs at hp with huv hprim hback
    · rcases huv with ⟨rfl, rfl⟩
      rcases hprim with ⟨h01, h13⟩
      injection hp with hp
      subst hp
      exact ⟨SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h13 SimpleGraph.Walk.nil), rfl⟩
    · rcases huv with ⟨rfl, rfl⟩
      rcases hback with ⟨h02, h24, h43⟩
      injection hp with hp
      subst hp
      exact ⟨SimpleGraph.Walk.cons h02
        (SimpleGraph.Walk.cons h24 (SimpleGraph.Walk.cons h43 SimpleGraph.Walk.nil)), rfl⟩

private theorem witnessControlPlane_adj_iff (x : Cslib.BitString 5) :
    ((witnessControlPlaneNetwork.survivingGraph x).Adj 0 1 ↔ x 0 = false) ∧
      ((witnessControlPlaneNetwork.survivingGraph x).Adj 1 3 ↔ x 1 = false) ∧
      ((witnessControlPlaneNetwork.survivingGraph x).Adj 0 2 ↔ x 2 = false) ∧
      ((witnessControlPlaneNetwork.survivingGraph x).Adj 2 4 ↔ x 3 = false) ∧
      ((witnessControlPlaneNetwork.survivingGraph x).Adj 4 3 ↔ x 4 = false) :=
  ⟨witnessControlPlaneNetwork.survivingGraph_adj_of_link x (i := 0) rfl,
    witnessControlPlaneNetwork.survivingGraph_adj_of_link x (i := 1) rfl,
    witnessControlPlaneNetwork.survivingGraph_adj_of_link x (i := 2) rfl,
    witnessControlPlaneNetwork.survivingGraph_adj_of_link x (i := 3) rfl,
    witnessControlPlaneNetwork.survivingGraph_adj_of_link x (i := 4) rfl⟩

private theorem witnessControlPlane_avoids_iff (maxFailures : ℕ) (x : Cslib.BitString 5) :
    witnessControlPlaneNetwork.avoidsWaypoint witnessRoutingProtocol maxFailures x = true ↔
      Cslib.BitString.weight x ≤ maxFailures ∧
        (x 0 = true ∨ x 1 = true) ∧ x 2 = false ∧ x 3 = false ∧ x 4 = false := by
  classical
  rw [ControlPlaneNetwork.avoidsWaypoint_eq_true_iff]
  obtain ⟨h01, h13, h02, h24, h43⟩ := witnessControlPlane_adj_iff x
  have hroute : witnessRoutingProtocol.route (witnessControlPlaneNetwork.survivingGraph x)
      witnessControlPlaneNetwork.src witnessControlPlaneNetwork.dst =
      if x 0 = false ∧ x 1 = false then some [(0 : Fin 5), 1, 3]
      else if x 2 = false ∧ x 3 = false ∧ x 4 = false then some [0, 2, 4, 3]
      else none := by
    have hsrc : witnessControlPlaneNetwork.src = 0 := rfl
    have hdst : witnessControlPlaneNetwork.dst = 3 := rfl
    rw [hsrc, hdst]
    dsimp only [witnessRoutingProtocol]
    simp only [true_and, ↓reduceIte, h01, h13, h02, h24, h43]
  constructor
  · rintro ⟨hwt, p, hp, hnot⟩
    rw [hroute] at hp
    by_cases hprim : x 0 = false ∧ x 1 = false
    · simp only [hprim, and_self, ↓reduceIte, Option.some.injEq] at hp
      subst hp
      simp [witnessControlPlaneNetwork] at hnot
    · simp only [hprim, ↓reduceIte] at hp
      by_cases hback : x 2 = false ∧ x 3 = false ∧ x 4 = false
      · refine ⟨hwt, ?_, hback⟩
        cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp_all
      · simp [hback] at hp
  · rintro ⟨hwt, hfail, hx2, hx3, hx4⟩
    refine ⟨hwt, [0, 2, 4, 3], ?_, by simp [witnessControlPlaneNetwork]⟩
    rw [hroute]
    have hnotprim : ¬(x 0 = false ∧ x 1 = false) := by
      rcases hfail with h0 | h1
      · simp [h0]
      · simp [h1]
    simp only [hnotprim, ↓reduceIte, hx2, hx3, hx4, and_self]

/-- **Unconditional non-degenerate Control Plane and Amplified Grover witness** (Section 4.2,
`main.tex:255-267`):
on `witnessControlPlaneNetwork` with `witnessRoutingProtocol`:
1. With zero link failures, `0 → 3` routes through waypoint `1` (no violation).
2. With single-link failure cutoff (`maxFailures = 1`), the violating patterns are precisely the
   two weight-1 failures `{e₀}` and `{e₁}`, so Amplified Grover initialized at `p = 1 / 5`
   strictly increases the initial violation probability over uniform Grover (`p = 1 / 2`) and
   strictly lowers the `π / (4 √a)` iteration bound.
3. Under Section 4.2's `maxFailures = 10` cutoff, at least one violation exists, witnessing
   `ControlPlaneNetwork.grover_verification_success`. -/
theorem witnessControlPlane_amplifiedGrover_speedup :
    witnessControlPlaneNetwork.avoidsWaypoint witnessRoutingProtocol 10 (fun _ => false) = false ∧
      goodProb (witnessControlPlaneNetwork.avoidsWaypoint witnessRoutingProtocol 1)
          (biasedState 5 (1 / 2)) <
        goodProb (witnessControlPlaneNetwork.avoidsWaypoint witnessRoutingProtocol 1)
          (biasedState 5 (1 / 5)) ∧
      Real.pi / (4 * Real.sqrt
          (goodProb (witnessControlPlaneNetwork.avoidsWaypoint witnessRoutingProtocol 1)
            (biasedState 5 (1 / 5)))) <
        Real.pi / (4 * Real.sqrt
          (goodProb (witnessControlPlaneNetwork.avoidsWaypoint witnessRoutingProtocol 1)
            (biasedState 5 (1 / 2)))) ∧
      1 ≤ (witnessControlPlaneNetwork.toNWVInstance witnessRoutingProtocol 10).solutionCount := by
  let x₀ : Cslib.BitString 5 := fun i => decide (i.1 = 0)
  have hx₀_wt : Cslib.BitString.weight x₀ = 1 := by
    rw [Cslib.BitString.weight_eq_sum_toNat]
    decide
  have hx₀_ok1 : witnessControlPlaneNetwork.avoidsWaypoint witnessRoutingProtocol 1 x₀ = true := by
    rw [witnessControlPlane_avoids_iff]
    refine ⟨by omega, Or.inl (by decide), by decide, by decide, by decide⟩
  have hx₀_ok10 :
      witnessControlPlaneNetwork.avoidsWaypoint witnessRoutingProtocol 10 x₀ = true := by
    rw [witnessControlPlane_avoids_iff]
    refine ⟨by omega, Or.inl (by decide), by decide, by decide, by decide⟩
  have hzero :
      witnessControlPlaneNetwork.avoidsWaypoint witnessRoutingProtocol 10 (fun _ => false) =
        false := by
    cases hval : witnessControlPlaneNetwork.avoidsWaypoint witnessRoutingProtocol 10
        (fun _ => false)
    · rfl
    · exfalso
      have h := (witnessControlPlane_avoids_iff 10 (fun _ => false)).mp hval
      rcases h.2.1 with h0 | h1
      · simp at h0
      · simp at h1
  have hwt1 : ∀ x : Cslib.BitString 5,
      witnessControlPlaneNetwork.avoidsWaypoint witnessRoutingProtocol 1 x = true →
        Cslib.BitString.weight x = 1 := by
    intro x hx
    obtain ⟨hle, hfail, _, _, _⟩ := (witnessControlPlane_avoids_iff 1 x).mp hx
    have hpos : 1 ≤ Cslib.BitString.weight x := by
      rcases hfail with h0 | h1
      · exact Finset.card_pos.mpr ⟨0, by simp [h0]⟩
      · exact Finset.card_pos.mpr ⟨1, by simp [h1]⟩
    omega
  have hamp := amplifiedGrover_speedup_for_fixed_weight (n := 5) (w := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (witnessControlPlaneNetwork.avoidsWaypoint witnessRoutingProtocol 1)
    ⟨x₀, hx₀_ok1⟩ hwt1
  have hratio : ((1 : ℕ) : ℝ) / (5 : ℕ) = (1 / 5 : ℝ) := by norm_num
  rw [hratio] at hamp
  have hcount10 :
      1 ≤ (witnessControlPlaneNetwork.toNWVInstance witnessRoutingProtocol 10).solutionCount :=
    Nat.succ_le_of_lt ((NWVInstance.solutionCount_pos_iff _).mpr ⟨x₀, by simpa using hx₀_ok10⟩)
  exact ⟨hzero, hamp.1, hamp.2, hcount10⟩

/-! ### Section 5.2: 3-Node Triangle Link-Outage Analysis -/

/-- The 3-node, 3-edge complete triangle topology `K₃` on `Fin 3` (`A = 0, B = 1, C = 2`) with
indexed links `e₀ = s(0, 1)`, `e₁ = s(1, 2)`, `e₂ = s(0, 2)` (Section 5.2, `main.tex:336-358`). -/
def triangleLink : Fin 3 ↪ Sym2 (Fin 3) where
  toFun
    | ⟨0, _⟩ => s(0, 1)
    | ⟨1, _⟩ => s(1, 2)
    | ⟨2, _⟩ => s(0, 2)
  inj' := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp at h ⊢

/-- 3-node triangle `ControlPlaneNetwork` (`A = 0`, `C = 2`, `B = 1`). -/
def triangleNetwork : ControlPlaneNetwork (Fin 3) 3 where
  graph := ⊤
  link := triangleLink
  link_mem := by
    intro i
    fin_cases i
    · change s((0 : Fin 3), (1 : Fin 3)) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet
      simp
    · change s((1 : Fin 3), (2 : Fin 3)) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet
      simp
    · change s((0 : Fin 3), (2 : Fin 3)) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet
      simp
  link_surj := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa using he
      fin_cases u <;> fin_cases v
      · exact absurd rfl huv
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨0, Sym2.eq_swap⟩
      · exact absurd rfl huv
      · exact ⟨1, rfl⟩
      · exact ⟨2, Sym2.eq_swap⟩
      · exact ⟨1, Sym2.eq_swap⟩
      · exact absurd rfl huv
  src := 0
  dst := 2
  waypoint := 1

/-- Boolean unreachability predicate on `triangleNetwork` (Section 5.2, `main.tex:357`):
returns `true` iff destination `C = 2` is unreachable from source `A = 0` under outage vector `x`
(`x i = true` denotes link `e_i` failed). -/
def triangleUnreachable (x : Cslib.BitString 3) : Bool :=
  x 2 && (x 0 || x 1)

/-- **Exact graph-connectivity characterization for the 3-node triangle** (Section 5.2,
`main.tex:357`): in `triangleNetwork.survivingGraph x`, `2` is unreachable from `0` iff
`triangleUnreachable x = true` (i.e., direct link `e₂ = s(0, 2)` fails and at least one of
`e₀ = s(0, 1)`, `e₁ = s(1, 2)` fails). -/
theorem triangle_unreachable_iff (x : Cslib.BitString 3) :
    ¬ (triangleNetwork.survivingGraph x).Reachable 0 2 ↔ triangleUnreachable x = true := by
  have hadj01 : (triangleNetwork.survivingGraph x).Adj 0 1 ↔ x 0 = false :=
    triangleNetwork.survivingGraph_adj_of_link x (i := 0) rfl
  have hadj12 : (triangleNetwork.survivingGraph x).Adj 1 2 ↔ x 1 = false :=
    triangleNetwork.survivingGraph_adj_of_link x (i := 1) rfl
  have hadj02 : (triangleNetwork.survivingGraph x).Adj 0 2 ↔ x 2 = false :=
    triangleNetwork.survivingGraph_adj_of_link x (i := 2) rfl
  constructor
  · intro hnot
    unfold triangleUnreachable
    cases hx2 : x 2
    · exfalso
      exact hnot (SimpleGraph.Adj.reachable (hadj02.mpr hx2))
    · cases hx0 : x 0
      · cases hx1 : x 1
        · exfalso
          exact hnot ((SimpleGraph.Adj.reachable (hadj01.mpr hx0)).trans
            (SimpleGraph.Adj.reachable (hadj12.mpr hx1)))
        · rfl
      · rfl
  · intro htr hreach
    obtain ⟨w⟩ := hreach
    have hsplit : x 2 = true ∧ (x 0 = true ∨ x 1 = true) := by
      unfold triangleUnreachable at htr
      cases hx2 : x 2 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp_all
    rcases hsplit with ⟨hx2, hx01⟩
    have hno02 : ¬ (triangleNetwork.survivingGraph x).Adj 0 2 := by
      rw [hadj02, hx2]; decide
    rcases hx01 with hx0 | hx1
    · have hno01 : ¬ (triangleNetwork.survivingGraph x).Adj 0 1 := by
        rw [hadj01, hx0]; decide
      have hfirst : ∃ u : Fin 3, (triangleNetwork.survivingGraph x).Adj 0 u := by
        cases w with
        | cons hstep _ => exact ⟨_, hstep⟩
      obtain ⟨u, hstep⟩ := hfirst
      fin_cases u
      · exact (triangleNetwork.survivingGraph x).irrefl hstep
      · exact hno01 hstep
      · exact hno02 hstep
    · have hno12 : ¬ (triangleNetwork.survivingGraph x).Adj 1 2 := by
        rw [hadj12, hx1]; decide
      have hlast : ∃ u : Fin 3, (triangleNetwork.survivingGraph x).Adj 2 u := by
        cases w.reverse with
        | cons hstep _ => exact ⟨_, hstep⟩
      obtain ⟨u, hstep⟩ := hlast
      fin_cases u
      · exact hno02 hstep.symm
      · exact hno12 hstep.symm
      · exact (triangleNetwork.survivingGraph x).irrefl hstep

/-- **Exact failure-scenario count for Section 5.2** (`main.tex:339, 357`):
among all `2^3 = 8` link-outage combinations on `triangleNetwork`, exactly `3` disconnect `C`
from `A`. -/
theorem triangle_unreachable_count :
    Cslib.BitString.weight triangleUnreachable = 3 := by
  rw [Cslib.BitString.weight_eq_sum_toNat]
  decide

end Papers.arxiv_2410_17184
