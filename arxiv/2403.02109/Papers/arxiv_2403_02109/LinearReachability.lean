module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Tułowiecki, Łukasz Czerwiński, Konrad
   Deka, Jan Gwinner, Witold Jarnicki, Adam Szady, "Diagonal operator decomposition on
   restricted topologies via enumeration of quantum state subsets", arXiv:2403.02109v1,
   https://arxiv.org/abs/2403.02109v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2403_02109.FullyConnected
public import Papers.arxiv_2403_02109.LinearGray

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Topology Reachability and Linear NPA Asymptotics

This module formalizes Section 4.3 of arXiv:2403.02109 (`main.tex:615-697`):

- **Theorem `thm:reachability-upper-bound` (`main.tex:617-685`)**: topologically-restricted
  two-phase Gaussian elimination on `linearGraph n` reaches any basis of `𝔽₂ⁿ` from the standard
  basis (and, more generally, transforms any basis into any other basis) in at most `2 n² = O(n²)`
  `CX` gates.
- **Theorem (`main.tex:687-697`)**: combining `linearSPACircuit` with linear reachability yields
  a linear-topology NPA solution of length `Θ(2ⁿ)`, establishing `minNPA (linearGraph n) = Θ(2ⁿ)`.
-/

public section

namespace Papers.arxiv_2403_02109

open Matrix

/-! ### General Circuit-Reversal and Linear-Independence Helpers -/

/-- Reversing a `CX` circuit preserves topology validity on any simple graph. -/
theorem respectsTopology_reverse {n : ℕ} {G : SimpleGraph (Fin n)} {Q : CXCircuit n}
    (hQ : RespectsTopology G Q) :
    RespectsTopology G Q.reverse := by
  rw [respectsTopology_iff] at hQ ⊢
  intro g hg
  exact hQ g (List.mem_reverse.mp hg)

/-- Applying any `CX` circuit preserves linear independence of the `n` wire signatures. -/
theorem linearIndependent_applyCXCircuitFinal {n : ℕ} {x : Fin n → Fin n → ZMod 2}
    (hx : LinearIndependent (ZMod 2) x) (Q : CXCircuit n) :
    LinearIndependent (ZMod 2) (applyCXCircuitFinal x Q) := by
  rw [Fintype.linearIndependent_iff] at hx ⊢
  intro c hc
  have hmul : c ᵥ* (cxCircuitMatrix Q * Matrix.of x) = 0 := by
    ext j
    have hj := congrFun hc j
    have hmat : ∀ i, applyCXCircuitFinal x Q i j = (cxCircuitMatrix Q * Matrix.of x) i j :=
      fun i => congrFun (congrFun (applyCXCircuitFinal_eq_mul x Q) i) j
    simpa [Matrix.vecMul, dotProduct, hmat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
  have hcx : c ᵥ* cxCircuitMatrix Q = 0 := by
    rw [← Matrix.vecMul_vecMul] at hmul
    have hxcomb : ∑ i : Fin n, (c ᵥ* cxCircuitMatrix Q) i • x i = 0 := by
      funext j
      have hj := congrFun hmul j
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
    funext i
    exact hx (c ᵥ* cxCircuitMatrix Q) hxcomb i
  have hc0 : c = 0 := by
    calc c = c ᵥ* (1 : Matrix (Fin n) (Fin n) (ZMod 2)) := by simp
      _ = c ᵥ* (cxCircuitMatrix Q * cxCircuitMatrix Q.reverse) := by
            rw [cxCircuitMatrix_mul_reverse]
      _ = (c ᵥ* cxCircuitMatrix Q) ᵥ* cxCircuitMatrix Q.reverse := by
            rw [Matrix.vecMul_vecMul]
      _ = 0 := by rw [hcx, Matrix.zero_vecMul]
  intro i
  exact congrFun hc0 i

private theorem applyCXCircuitFinal_eq_of_not_targ {n : ℕ} {state : Fin n → Fin n → ZMod 2}
    {Q : CXCircuit n} {k : Fin n} (h : ∀ g ∈ Q, g.targ ≠ k) :
    applyCXCircuitFinal state Q k = state k := by
  induction Q generalizing state with
  | nil => simp only [applyCXCircuitFinal_nil]
  | cons g rest ih =>
    rw [applyCXCircuitFinal_cons, ih (fun g' hg' => h g' (List.mem_cons_of_mem g hg'))]
    exact applyCXGate_of_ne g state (Ne.symm (h g (List.mem_cons_self ..)))

private theorem applyCXCircuitFinal_preserves_zero_sub {n : ℕ} {state : Fin n → Fin n → ZMod 2}
    {Q : CXCircuit n} {col : Fin n} {P : Fin n → Prop}
    (hQ : ∀ g ∈ Q, P g.targ → P g.ctrl)
    (h0 : ∀ i : Fin n, P i → state i col = 0) :
    ∀ i : Fin n, P i → applyCXCircuitFinal state Q i col = 0 := by
  induction Q generalizing state with
  | nil =>
    intro i hi
    rw [applyCXCircuitFinal_nil]
    exact h0 i hi
  | cons g rest ih =>
    rw [applyCXCircuitFinal_cons]
    refine ih (fun g' hg' => hQ g' (List.mem_cons_of_mem g hg')) fun i hi => ?_
    by_cases hgt : i = g.targ
    · subst hgt
      rw [applyCXGate_targ, Pi.add_apply, h0 g.targ hi,
        h0 g.ctrl (hQ g (List.mem_cons_self ..) hi), add_zero]
    · rw [applyCXGate_of_ne g state hgt]
      exact h0 i hi

/-! ### Linear-Topology Gaussian Elimination Primitives -/

/-- Phase 1a (`main.tex:642-646`): propagate a `1` in column `col` upward from wire `b` to wire `a`
across wires `[a, b)` that all have `0` in column `col`. Uses `b - a` upward adjacent `CX` gates. -/
private theorem exists_chainUp {n : ℕ} (state : Fin n → Fin n → ZMod 2) (col : Fin n)
    (a d : ℕ) (hb : a + d < n)
    (hb1 : state ⟨a + d, hb⟩ col = 1)
    (hzero : ∀ j : Fin n, a ≤ j.1 → j.1 < a + d → state j col = 0) :
    ∃ Q : CXCircuit n,
      RespectsTopology (linearGraph n) Q ∧
      Q.length = d ∧
      (∀ g ∈ Q, a ≤ g.targ.1 ∧ g.ctrl.1 = g.targ.1 + 1 ∧ g.ctrl.1 ≤ a + d) ∧
      (∀ j : Fin n, a ≤ j.1 → j.1 ≤ a + d → applyCXCircuitFinal state Q j col = 1) := by
  induction d generalizing state with
  | zero =>
    refine ⟨[], RespectsTopology.nil, rfl, (fun _ h => nomatch h), fun j h1 h2 => ?_⟩
    have hj : j = ⟨a + 0, hb⟩ := Fin.ext (by dsimp only; omega)
    rw [applyCXCircuitFinal_nil, hj, hb1]
  | succ d ih =>
    let g : CXGate n :=
      ⟨⟨a + d + 1, hb⟩, ⟨a + d, by omega⟩, by intro h; simp only [Fin.ext_iff] at h; omega⟩
    have hadj : (linearGraph n).Adj g.ctrl g.targ := by
      rw [linearGraph_adj_iff]; right; rfl
    let state₁ := applyCXGate g state
    have h1d : state₁ ⟨a + d, by omega⟩ col = 1 := by
      dsimp only [state₁]
      have htg : (⟨a + d, by omega⟩ : Fin n) = g.targ := rfl
      rw [htg, applyCXGate_targ, Pi.add_apply]
      have hz := hzero ⟨a + d, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      have hc : state g.ctrl col = 1 := hb1
      change state ⟨a + d, by omega⟩ col + state g.ctrl col = 1
      rw [hz, hc, zero_add]
    have h1z : ∀ j : Fin n, a ≤ j.1 → j.1 < a + d → state₁ j col = 0 := by
      intro j h1 h2
      have hne : j ≠ g.targ := by intro h; simp only [Fin.ext_iff, g] at h; omega
      dsimp only [state₁]; rw [applyCXGate_of_ne g state hne]
      exact hzero j h1 (by omega)
    rcases ih state₁ (by omega) h1d h1z with ⟨Q', hLin', hLen', hGates', hOnes'⟩
    refine ⟨g :: Q', RespectsTopology.cons hadj hLin', by simp [hLen'], fun g' hg' => ?_,
      fun j h1 h2 => ?_⟩
    · rcases List.mem_cons.mp hg' with rfl | hg'
      · dsimp only [g]; omega
      · have := hGates' g' hg'; omega
    · rw [applyCXCircuitFinal_cons]
      by_cases htop : j.1 = a + d + 1
      · have hno : ∀ g' ∈ Q', g'.targ ≠ j := fun g' hg' heq => by
          have := hGates' g' hg'; rw [heq] at this; omega
        rw [applyCXCircuitFinal_eq_of_not_targ hno]
        have hne : j ≠ g.targ := by intro h; simp only [Fin.ext_iff, g] at h; omega
        rw [applyCXGate_of_ne g state hne]
        have hj : j = ⟨a + (d + 1), hb⟩ := Fin.ext (by dsimp only; omega)
        rw [hj, hb1]
      · exact hOnes' j h1 (by omega)

/-- Phase 1b (`main.tex:650-651`): fill gaps downward in `[a, a + d]` in column `col`, starting
from `state a col = 1`. Uses at most `d` downward adjacent `CX` gates. -/
private theorem exists_fillDown {n : ℕ} (state : Fin n → Fin n → ZMod 2) (col : Fin n)
    (a d : ℕ) (hb : a + d < n) (ha1 : state ⟨a, by omega⟩ col = 1) :
    ∃ Q : CXCircuit n,
      RespectsTopology (linearGraph n) Q ∧
      Q.length ≤ d ∧
      (∀ g ∈ Q, a ≤ g.ctrl.1 ∧ g.targ.1 = g.ctrl.1 + 1 ∧ g.targ.1 ≤ a + d) ∧
      (∀ j : Fin n, a ≤ j.1 → j.1 ≤ a + d → applyCXCircuitFinal state Q j col = 1) := by
  induction d with
  | zero =>
    refine ⟨[], RespectsTopology.nil, le_rfl, (fun _ h => nomatch h), fun j h1 h2 => ?_⟩
    have hj : j = ⟨a, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [applyCXCircuitFinal_nil, hj, ha1]
  | succ d ih =>
    rcases ih (by omega) ha1 with ⟨Q₁, hLin₁, hLen₁, hGates₁, hOnes₁⟩
    let state₁ := applyCXCircuitFinal state Q₁
    by_cases htop : state₁ ⟨a + d + 1, hb⟩ col = 1
    · refine ⟨Q₁, hLin₁, by omega, fun g hg => by have := hGates₁ g hg; omega, fun j h1 h2 => ?_⟩
      by_cases hjeq : j.1 = a + d + 1
      · have hj : j = ⟨a + d + 1, hb⟩ := Fin.ext hjeq
        rw [hj]; exact htop
      · exact hOnes₁ j h1 (by omega)
    · have htop0 : state₁ ⟨a + d + 1, hb⟩ col = 0 := by
        rcases zmod2_eq_zero_or_one (state₁ ⟨a + d + 1, hb⟩ col) with h0 | h1
        · exact h0
        · exact absurd h1 htop
      let g : CXGate n :=
        ⟨⟨a + d, by omega⟩, ⟨a + d + 1, hb⟩, by
          intro h; simp only [Fin.ext_iff] at h; omega⟩
      have hadj : (linearGraph n).Adj g.ctrl g.targ := by
        rw [linearGraph_adj_iff]; left; rfl
      refine ⟨Q₁ ++ [g], hLin₁.append (RespectsTopology.cons hadj RespectsTopology.nil),
        by simp; omega, fun g' hg' => ?_, fun j h1 h2 => ?_⟩
      · rcases List.mem_append.mp hg' with hg' | hg'
        · have := hGates₁ g' hg'; omega
        · rw [List.mem_singleton.mp hg']; dsimp only [g]; omega
      · rw [applyCXCircuitFinal_append, applyCXCircuitFinal_cons, applyCXCircuitFinal_nil]
        by_cases hjeq : j.1 = a + d + 1
        · have hj : j = g.targ := Fin.ext hjeq
          rw [hj, applyCXGate_targ, Pi.add_apply]
          have h1 : state₁ ⟨a + d, by omega⟩ col = 1 :=
            hOnes₁ ⟨a + d, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
          change state₁ ⟨a + d + 1, hb⟩ col + state₁ ⟨a + d, by omega⟩ col = 1
          rw [htop0, h1, zero_add]
        · have hne : j ≠ g.targ := by intro h; simp only [Fin.ext_iff, g] at h; omega
          rw [applyCXGate_of_ne g _ hne]
          exact hOnes₁ j h1 (by omega)

/-- Phase 1c (`main.tex:653-654`): clear column `col` on `(a, a + d]` downward from bottom to top,
starting from all `1`s on `[a, a + d]`. Uses `d` downward adjacent `CX` gates. -/
private theorem exists_clearDown {n : ℕ} (state : Fin n → Fin n → ZMod 2) (col : Fin n)
    (a d : ℕ) (hb : a + d < n)
    (hall : ∀ j : Fin n, a ≤ j.1 → j.1 ≤ a + d → state j col = 1) :
    ∃ Q : CXCircuit n,
      RespectsTopology (linearGraph n) Q ∧
      Q.length = d ∧
      (∀ g ∈ Q, a ≤ g.ctrl.1 ∧ g.targ.1 = g.ctrl.1 + 1 ∧ g.targ.1 ≤ a + d) ∧
      applyCXCircuitFinal state Q ⟨a, by omega⟩ col = 1 ∧
      (∀ j : Fin n, a < j.1 → j.1 ≤ a + d → applyCXCircuitFinal state Q j col = 0) := by
  induction d generalizing state with
  | zero =>
    refine ⟨[], RespectsTopology.nil, rfl, (fun _ h => nomatch h), ?_, fun j h1 h2 => by omega⟩
    rw [applyCXCircuitFinal_nil]
    exact hall ⟨a, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
  | succ d ih =>
    let g : CXGate n :=
      ⟨⟨a + d, by omega⟩, ⟨a + d + 1, hb⟩, by
        intro h; simp only [Fin.ext_iff] at h; omega⟩
    have hadj : (linearGraph n).Adj g.ctrl g.targ := by
      rw [linearGraph_adj_iff]; left; rfl
    let state₁ := applyCXGate g state
    have hall₁ : ∀ j : Fin n, a ≤ j.1 → j.1 ≤ a + d → state₁ j col = 1 := by
      intro j h1 h2
      have hne : j ≠ g.targ := by intro h; simp only [Fin.ext_iff, g] at h; omega
      dsimp only [state₁]; rw [applyCXGate_of_ne g state hne]
      exact hall j h1 (by omega)
    rcases ih state₁ (by omega) hall₁ with ⟨Q', hLin', hLen', hGates', ha1', hZero'⟩
    refine ⟨g :: Q', RespectsTopology.cons hadj hLin', by simp [hLen'], fun g' hg' => ?_,
      by rw [applyCXCircuitFinal_cons]; exact ha1', fun j h1 h2 => ?_⟩
    · rcases List.mem_cons.mp hg' with rfl | hg'
      · dsimp only [g]; omega
      · have := hGates' g' hg'; omega
    · rw [applyCXCircuitFinal_cons]
      by_cases hjeq : j.1 = a + d + 1
      · have hno : ∀ g' ∈ Q', g'.targ ≠ j := fun g' hg' heq => by
          have := hGates' g' hg'; rw [heq] at this; omega
        rw [applyCXCircuitFinal_eq_of_not_targ hno]
        have hj : j = g.targ := Fin.ext hjeq
        rw [hj, applyCXGate_targ, Pi.add_apply]
        have h1 := hall g.targ (by dsimp [g]; omega) (by dsimp [g]; omega)
        have h2 := hall g.ctrl (by dsimp [g]; omega) (by dsimp [g]; omega)
        rw [h1, h2]; exact zmod2_add_self 1
      · exact hZero' j h1 (by omega)

/-- Phase 2a (`main.tex:670-671`): fill gaps upward in `[a, a + d]` in column `col`, starting
from `state (a + d) col = 1`. Uses at most `d` upward adjacent `CX` gates. -/
private theorem exists_fillUp {n : ℕ} (state : Fin n → Fin n → ZMod 2) (col : Fin n)
    (a d : ℕ) (hb : a + d < n) (hb1 : state ⟨a + d, hb⟩ col = 1) :
    ∃ Q : CXCircuit n,
      RespectsTopology (linearGraph n) Q ∧
      Q.length ≤ d ∧
      (∀ g ∈ Q, a ≤ g.targ.1 ∧ g.ctrl.1 = g.targ.1 + 1 ∧ g.ctrl.1 ≤ a + d) ∧
      (∀ j : Fin n, a ≤ j.1 → j.1 ≤ a + d → applyCXCircuitFinal state Q j col = 1) := by
  induction d generalizing a with
  | zero =>
    refine ⟨[], RespectsTopology.nil, le_rfl, (fun _ h => nomatch h), fun j h1 h2 => ?_⟩
    have hj : j = ⟨a + 0, hb⟩ := Fin.ext (by dsimp only; omega)
    rw [applyCXCircuitFinal_nil, hj, hb1]
  | succ d ih =>
    have hb' : (a + 1) + d < n := by omega
    have hb1' : state ⟨(a + 1) + d, hb'⟩ col = 1 := by
      have : (⟨(a + 1) + d, hb'⟩ : Fin n) = ⟨a + (d + 1), hb⟩ := Fin.ext (by dsimp only; omega)
      rw [this]; exact hb1
    rcases ih (a + 1) hb' hb1' with ⟨Q₁, hLin₁, hLen₁, hGates₁, hOnes₁⟩
    let state₁ := applyCXCircuitFinal state Q₁
    by_cases hbot : state₁ ⟨a, by omega⟩ col = 1
    · refine ⟨Q₁, hLin₁, by omega, fun g hg => by have := hGates₁ g hg; omega, fun j h1 h2 => ?_⟩
      by_cases hjeq : j.1 = a
      · have hj : j = ⟨a, by omega⟩ := Fin.ext hjeq
        rw [hj]; exact hbot
      · exact hOnes₁ j (by omega) (by omega)
    · have hbot0 : state₁ ⟨a, by omega⟩ col = 0 := by
        rcases zmod2_eq_zero_or_one (state₁ ⟨a, by omega⟩ col) with h0 | h1
        · exact h0
        · exact absurd h1 hbot
      let g : CXGate n :=
        ⟨⟨a + 1, by omega⟩, ⟨a, by omega⟩, by
          intro h; simp only [Fin.ext_iff] at h; omega⟩
      have hadj : (linearGraph n).Adj g.ctrl g.targ := by
        rw [linearGraph_adj_iff]; right; rfl
      refine ⟨Q₁ ++ [g], hLin₁.append (RespectsTopology.cons hadj RespectsTopology.nil),
        by simp; omega, fun g' hg' => ?_, fun j h1 h2 => ?_⟩
      · rcases List.mem_append.mp hg' with hg' | hg'
        · have := hGates₁ g' hg'; omega
        · rw [List.mem_singleton.mp hg']; dsimp only [g]; omega
      · rw [applyCXCircuitFinal_append, applyCXCircuitFinal_cons, applyCXCircuitFinal_nil]
        by_cases hjeq : j.1 = a
        · have hj : j = g.targ := Fin.ext hjeq
          rw [hj, applyCXGate_targ, Pi.add_apply]
          have h1 : state₁ ⟨a + 1, by omega⟩ col = 1 :=
            hOnes₁ ⟨a + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
          change state₁ ⟨a, by omega⟩ col + state₁ ⟨a + 1, by omega⟩ col = 1
          rw [hbot0, h1, zero_add]
        · have hne : j ≠ g.targ := by intro h; simp only [Fin.ext_iff, g] at h; omega
          rw [applyCXGate_of_ne g _ hne]
          exact hOnes₁ j (by omega) (by omega)

/-- Phase 2b (`main.tex:672-673`): clear column `col` on `[a, a + d)` upward from top to bottom,
starting from all `1`s on `[a, a + d]`. Uses `d` upward adjacent `CX` gates. -/
private theorem exists_clearUp {n : ℕ} (state : Fin n → Fin n → ZMod 2) (col : Fin n)
    (a d : ℕ) (hb : a + d < n)
    (hall : ∀ j : Fin n, a ≤ j.1 → j.1 ≤ a + d → state j col = 1) :
    ∃ Q : CXCircuit n,
      RespectsTopology (linearGraph n) Q ∧
      Q.length = d ∧
      (∀ g ∈ Q, a ≤ g.targ.1 ∧ g.ctrl.1 = g.targ.1 + 1 ∧ g.ctrl.1 ≤ a + d) ∧
      applyCXCircuitFinal state Q ⟨a + d, hb⟩ col = 1 ∧
      (∀ j : Fin n, a ≤ j.1 → j.1 < a + d → applyCXCircuitFinal state Q j col = 0) := by
  induction d generalizing a state with
  | zero =>
    refine ⟨[], RespectsTopology.nil, rfl, (fun _ h => nomatch h), ?_, fun j h1 h2 => by omega⟩
    rw [applyCXCircuitFinal_nil]
    exact hall ⟨a + 0, hb⟩ (by dsimp only; omega) (by dsimp only; omega)
  | succ d ih =>
    let g : CXGate n :=
      ⟨⟨a + 1, by omega⟩, ⟨a, by omega⟩, by
        intro h; simp only [Fin.ext_iff] at h; omega⟩
    have hadj : (linearGraph n).Adj g.ctrl g.targ := by
      rw [linearGraph_adj_iff]; right; rfl
    let state₁ := applyCXGate g state
    have hall₁ : ∀ j : Fin n, a + 1 ≤ j.1 → j.1 ≤ (a + 1) + d → state₁ j col = 1 := by
      intro j h1 h2
      have hne : j ≠ g.targ := by intro h; simp only [Fin.ext_iff, g] at h; omega
      dsimp only [state₁]; rw [applyCXGate_of_ne g state hne]
      exact hall j (by omega) (by omega)
    rcases ih state₁ (a + 1) (by omega) hall₁ with ⟨Q', hLin', hLen', hGates', hb1', hZero'⟩
    refine ⟨g :: Q', RespectsTopology.cons hadj hLin', by simp [hLen'], fun g' hg' => ?_, ?_,
      fun j h1 h2 => ?_⟩
    · rcases List.mem_cons.mp hg' with rfl | hg'
      · dsimp only [g]; omega
      · have := hGates' g' hg'; omega
    · rw [applyCXCircuitFinal_cons]
      have hEq : (⟨a + (d + 1), hb⟩ : Fin n) = ⟨(a + 1) + d, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hEq]; exact hb1'
    · rw [applyCXCircuitFinal_cons]
      by_cases hjeq : j.1 = a
      · have hno : ∀ g' ∈ Q', g'.targ ≠ j := fun g' hg' heq => by
          have := hGates' g' hg'; rw [heq] at this; omega
        rw [applyCXCircuitFinal_eq_of_not_targ hno]
        have hj : j = g.targ := Fin.ext hjeq
        rw [hj, applyCXGate_targ, Pi.add_apply]
        have h1 := hall g.targ (by dsimp [g]; omega) (by dsimp [g]; omega)
        have h2 := hall g.ctrl (by dsimp [g]; omega) (by dsimp [g]; omega)
        rw [h1, h2]; exact zmod2_add_self 1
      · exact hZero' j (by omega) (by omega)

/-! ### Phase 1 (Upper Triangularization) and Phase 2 (Diagonalization) -/

/-- Pivot existence in Phase 1 (`main.tex:634-637`): if rows `j ≥ k` all vanish in columns `< k`
and the `n` rows are linearly independent, some row `j ≥ k` has entry `1` in column `k`. -/
private theorem exists_pivot_ge {n : ℕ} {state : Fin n → Fin n → ZMod 2}
    (hli : LinearIndependent (ZMod 2) state) (k : Fin n)
    (hBelow : ∀ i c : Fin n, c.1 < k.1 → c.1 < i.1 → state i c = 0) :
    ∃ j : Fin n, k.1 ≤ j.1 ∧ state j k = 1 := by
  by_contra hno
  push Not at hno
  have hzero : ∀ j : Fin n, k.1 ≤ j.1 → state j k = 0 := fun j hj => by
    rcases zmod2_eq_zero_or_one (state j k) with h0 | h1
    · exact h0
    · exact absurd h1 (hno j hj)
  -- Map `({j : Fin n // k ≤ j} → ZMod 2) → ({c : Fin n // k < c} → ZMod 2)` is injective,
  -- contradicting `2^(n - k) > 2^(n - k - 1)`.
  let A := {j : Fin n // k.1 ≤ j.1}
  let B := {c : Fin n // k.1 < c.1}
  let f : (A → ZMod 2) → (B → ZMod 2) := fun coeffs c => ∑ j : A, coeffs j * state j.1 c.1
  have hInj : Function.Injective f := by
    intro c₁ c₂ hEq
    let d : Fin n → ZMod 2 := fun j => if hj : k.1 ≤ j.1 then c₁ ⟨j, hj⟩ + c₂ ⟨j, hj⟩ else 0
    have hsum : ∑ j : Fin n, d j • state j = 0 := by
      funext col
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      by_cases hcol : k.1 < col.1
      · have hfc := congrFun hEq ⟨col, hcol⟩
        have hdiff : ∑ j : A, (c₁ j + c₂ j) * state j.1 col = 0 := by
          simp_rw [add_mul, Finset.sum_add_distrib]
          change f c₁ ⟨col, hcol⟩ + f c₂ ⟨col, hcol⟩ = 0
          rw [hfc]; exact zmod2_add_self _
        rw [← hdiff]
        have hsub : ∑ j : Fin n, d j * state j col =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => k.1 ≤ j.1), d j * state j col := by
          rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin n => k.1 ≤ j.1) Finset.univ)]
          intro j _ hnot
          have hlt : ¬k.1 ≤ j.1 := by simpa using hnot
          simp only [d, hlt, ↓reduceDIte, zero_mul]
        rw [hsub]
        refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ h; exact congrArg Subtype.val h
        · intro b _; exact ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩
        · intro j hj
          have hge : k.1 ≤ j.1 := (Finset.mem_filter.mp hj).2
          simp only [d, hge, ↓reduceDIte]
      · apply Finset.sum_eq_zero; intro j _
        by_cases hj : k.1 ≤ j.1
        · by_cases hck : col = k
          · subst hck; rw [hzero j hj, mul_zero]
          · have hlt : col.1 < k.1 := by
              have : col.1 ≠ k.1 := fun h => hck (Fin.ext h)
              omega
            rw [hBelow j col hlt (by omega), mul_zero]
        · simp only [d, hj, ↓reduceDIte, zero_mul]
    have hd0 := Fintype.linearIndependent_iff.mp hli d hsum
    funext j
    have h0 := hd0 j.1
    simp only [d, j.2, ↓reduceDIte] at h0
    rcases zmod2_eq_zero_or_one (c₁ j) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (c₂ j) with h2 | h2 <;> simp_all
  have hle := Fintype.card_le_of_injective f hInj
  have hcardA : Fintype.card A = n - k.1 := by
    let e : Fin (n - k.1) ≃ A :=
      { toFun := fun i => ⟨⟨k.1 + i.1, by omega⟩, by dsimp; omega⟩
        invFun := fun j => ⟨j.1.1 - k.1, by have := j.2; omega⟩
        left_inv := fun i => Fin.ext (by dsimp; omega)
        right_inv := fun j => Subtype.ext (Fin.ext (by have := j.2; dsimp; omega)) }
    rw [← Fintype.card_congr e, Fintype.card_fin]
  have hcardB : Fintype.card B = n - k.1 - 1 := by
    let e : Fin (n - k.1 - 1) ≃ B :=
      { toFun := fun i => ⟨⟨k.1 + 1 + i.1, by omega⟩, by dsimp; omega⟩
        invFun := fun c => ⟨c.1.1 - k.1 - 1, by have := c.2; omega⟩
        left_inv := fun i => Fin.ext (by dsimp; omega)
        right_inv := fun c => Subtype.ext (Fin.ext (by have := c.2; dsimp; omega)) }
    rw [← Fintype.card_congr e, Fintype.card_fin]
  simp only [Fintype.card_fun, ZMod.card, hcardA, hcardB] at hle
  have hlt : 2 ^ (n - k.1 - 1) < 2 ^ (n - k.1) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  omega

/-- Phase 1 (`main.tex:628, 632-664`): upper-triangularize the first `m` columns of any basis
in at most `2 * m * n` (in fact `≤ m * (2 * n - m - 1)`) linear-topology `CX` gates. -/
private theorem linear_phase1 {n : ℕ} (x : Fin n → Fin n → ZMod 2)
    (hx : LinearIndependent (ZMod 2) x) (m : ℕ) (hm : m ≤ n) :
    ∃ Q : CXCircuit n,
      RespectsTopology (linearGraph n) Q ∧
      Q.length ≤ m * (2 * n - m - 1) ∧
      (∀ i c : Fin n, c.1 < m → c.1 < i.1 → applyCXCircuitFinal x Q i c = 0) ∧
      (∀ c : Fin n, c.1 < m → applyCXCircuitFinal x Q c c = 1) := by
  induction m with
  | zero =>
    exact ⟨[], RespectsTopology.nil, by simp, fun _ _ h => by omega, fun _ h => by omega⟩
  | succ m ih =>
    rcases ih (by omega) with ⟨Q₀, hLin₀, hLen₀, hBelow₀, hDiag₀⟩
    let s₀ := applyCXCircuitFinal x Q₀
    have hli₀ : LinearIndependent (ZMod 2) s₀ := linearIndependent_applyCXCircuitFinal hx Q₀
    let k : Fin n := ⟨m, by omega⟩
    have hex1 : ∃ j : Fin n, m ≤ j.1 ∧ s₀ j k = 1 :=
      exists_pivot_ge hli₀ k hBelow₀
    classical
    let S₁ : Finset (Fin n) := Finset.univ.filter fun j => m ≤ j.1 ∧ s₀ j k = 1
    have hS₁ne : S₁.Nonempty := by
      rcases hex1 with ⟨j, hj1, hj2⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1, hj2⟩⟩
    let i₁ : Fin n := S₁.min' hS₁ne
    have hi₁Mem := Finset.mem_filter.mp (S₁.min'_mem hS₁ne)
    have hi₁Ge : m ≤ i₁.1 := hi₁Mem.2.1
    have hi₁One : s₀ i₁ k = 1 := hi₁Mem.2.2
    have hi₁Min : ∀ j : Fin n, m ≤ j.1 → j.1 < i₁.1 → s₀ j k = 0 := by
      intro j hj1 hj2
      rcases zmod2_eq_zero_or_one (s₀ j k) with h0 | h1
      · exact h0
      · exfalso
        have hle := Finset.min'_le S₁ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1, h1⟩)
        have : i₁.1 ≤ j.1 := Fin.le_iff_val_le_val.mp hle
        omega
    -- Step 1a: propagate `1` upward from `i₁` to `k = m`.
    have hi₁Eq : m + (i₁.1 - m) = i₁.1 := by omega
    have hi₁Lt : m + (i₁.1 - m) < n := by omega
    have hi₁One' : s₀ ⟨m + (i₁.1 - m), hi₁Lt⟩ k = 1 := by
      have : (⟨m + (i₁.1 - m), hi₁Lt⟩ : Fin n) = i₁ := Fin.ext hi₁Eq
      rw [this]; exact hi₁One
    rcases exists_chainUp s₀ k m (i₁.1 - m) hi₁Lt hi₁One'
        (fun j h1 h2 => hi₁Min j h1 (by omega)) with ⟨Q₁, hLin₁, hLen₁, hGates₁, hOnes₁⟩
    let s₁ := applyCXCircuitFinal s₀ Q₁
    -- Step 1b: pick maximal `i₂ ≥ i₁` with `s₁ i₂ k = 1`, fill gaps `[i₁, i₂]`.
    let S₂ : Finset (Fin n) := Finset.univ.filter fun j => i₁.1 ≤ j.1 ∧ s₁ j k = 1
    have hS₂ne : S₂.Nonempty :=
      ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, le_rfl, hOnes₁ i₁ hi₁Ge (by omega)⟩⟩
    let i₂ : Fin n := S₂.max' hS₂ne
    have hi₂Mem := Finset.mem_filter.mp (S₂.max'_mem hS₂ne)
    have hi₂Ge : i₁.1 ≤ i₂.1 := hi₂Mem.2.1
    have hi₂Max : ∀ j : Fin n, i₂.1 < j.1 → s₁ j k = 0 := by
      intro j hj
      rcases zmod2_eq_zero_or_one (s₁ j k) with h0 | h1
      · exact h0
      · exfalso
        have hle := Finset.le_max' S₂ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega, h1⟩)
        have : j.1 ≤ i₂.1 := Fin.le_iff_val_le_val.mp hle
        omega
    have hi₁One₁ : s₁ ⟨i₁.1, i₁.2⟩ k = 1 := hOnes₁ i₁ hi₁Ge (by omega)
    rcases exists_fillDown s₁ k i₁.1 (i₂.1 - i₁.1) (by omega) hi₁One₁ with
      ⟨Q₂, hLin₂, hLen₂, hGates₂, hOnes₂⟩
    let s₂ := applyCXCircuitFinal s₁ Q₂
    have hall₂ : ∀ j : Fin n, m ≤ j.1 → j.1 ≤ m + (i₂.1 - m) → s₂ j k = 1 := by
      intro j h1 h2
      by_cases hji₁ : i₁.1 ≤ j.1
      · exact hOnes₂ j hji₁ (by omega)
      · have hno : ∀ g ∈ Q₂, g.targ ≠ j := fun g hg heq => by
          have := hGates₂ g hg; rw [heq] at this; omega
        dsimp only [s₂]
        rw [applyCXCircuitFinal_eq_of_not_targ hno]
        exact hOnes₁ j h1 (by omega)
    -- Step 1c: clear column `k` on `(m, i₂]`.
    rcases exists_clearDown s₂ k m (i₂.1 - m) (by omega) hall₂ with
      ⟨Q₃, hLin₃, hLen₃, hGates₃, hk1, hClear₃⟩
    let Qstep := Q₁ ++ Q₂ ++ Q₃
    have hGatesStep : ∀ g ∈ Qstep, m ≤ g.ctrl.1 ∧ m ≤ g.targ.1 ∧ g.targ.1 ≤ i₂.1 := by
      intro g hg
      simp only [Qstep, List.mem_append] at hg
      rcases hg with (hg | hg) | hg
      · have := hGates₁ g hg; omega
      · have := hGates₂ g hg; omega
      · have := hGates₃ g hg; omega
    refine ⟨Q₀ ++ Qstep,
      hLin₀.append ((hLin₁.append hLin₂).append hLin₃), ?_, ?_, ?_⟩
    · simp only [List.length_append, Qstep]
      have hstep : Q₁.length + Q₂.length + Q₃.length ≤ 2 * (n - 1 - m) := by omega
      have hmul : (m + 1) * (2 * n - (m + 1) - 1) =
          m * (2 * n - m - 1) + 2 * (n - 1 - m) := by
        rw [Nat.sub_sub, Nat.sub_sub, Nat.sub_sub]
        zify [show m + 1 + 1 ≤ 2 * n by omega, show m + 1 ≤ 2 * n by omega,
          show 1 + m ≤ n by omega]
        ring
      omega
    · intro i c hc hci
      rw [applyCXCircuitFinal_append]
      by_cases hcm : c.1 < m
      · exact applyCXCircuitFinal_preserves_zero_sub (P := fun r : Fin n => c.1 < r.1)
          (fun g hg _ => by have := hGatesStep g hg; omega)
          (fun r hr => hBelow₀ r c hcm hr) i hci
      · have hceq : c = k := Fin.ext (by dsimp [k]; omega)
        rw [hceq]
        by_cases hle : i.1 ≤ i₂.1
        · simp only [Qstep, applyCXCircuitFinal_append]
          exact hClear₃ i (by omega) (by omega)
        · have hno : ∀ g ∈ Q₂ ++ Q₃, g.targ ≠ i := fun g hg heq => by
            rcases List.mem_append.mp hg with hg | hg
            · have := hGates₂ g hg; rw [heq] at this; omega
            · have := hGates₃ g hg; rw [heq] at this; omega
          have hrew : applyCXCircuitFinal s₀ Qstep =
              applyCXCircuitFinal s₁ (Q₂ ++ Q₃) := by
            simp [Qstep, s₁]
          rw [hrew, applyCXCircuitFinal_eq_of_not_targ hno]
          exact hi₂Max i (by omega)
    · intro c hc
      rw [applyCXCircuitFinal_append]
      by_cases hcm : c.1 < m
      · have hno : ∀ g ∈ Qstep, g.targ ≠ c := fun g hg heq => by
          have := hGatesStep g hg; rw [heq] at this; omega
        rw [applyCXCircuitFinal_eq_of_not_targ hno]
        exact hDiag₀ c hcm
      · have hceq : c = k := Fin.ext (by dsimp [k]; omega)
        rw [hceq]
        simp only [Qstep, applyCXCircuitFinal_append]
        exact hk1

/-- Phase 2 (`main.tex:629, 666-682`): given an upper-triangular state (zero below diagonal,
one on diagonal), clear the top `r` columns from bottom (`n - 1`) upward (`n - r`) in at most
`r * (2 * n - r - 1)` linear-topology `CX` gates. -/
private theorem linear_phase2 {n : ℕ} (s : Fin n → Fin n → ZMod 2)
    (hBelow : ∀ i c : Fin n, c.1 < i.1 → s i c = 0)
    (hDiag : ∀ c : Fin n, s c c = 1) (r : ℕ) (hr : r ≤ n) :
    ∃ Q : CXCircuit n,
      RespectsTopology (linearGraph n) Q ∧
      Q.length ≤ r * (2 * n - r - 1) ∧
      (∀ i c : Fin n, c.1 < i.1 → applyCXCircuitFinal s Q i c = 0) ∧
      (∀ c : Fin n, applyCXCircuitFinal s Q c c = 1) ∧
      (∀ i c : Fin n, n - r ≤ c.1 → i.1 < c.1 → applyCXCircuitFinal s Q i c = 0) := by
  induction r with
  | zero =>
    refine ⟨[], RespectsTopology.nil, by simp, ?_, ?_, fun _ _ h _ => by omega⟩
    · intro i c hic; rw [applyCXCircuitFinal_nil]; exact hBelow i c hic
    · intro c; rw [applyCXCircuitFinal_nil]; exact hDiag c
  | succ r ih =>
    rcases ih (by omega) with ⟨Q₀, hLin₀, hLen₀, hBelow₀, hDiag₀, hAbove₀⟩
    let s₀ := applyCXCircuitFinal s Q₀
    let k : Fin n := ⟨n - (r + 1), by omega⟩
    classical
    let S₃ : Finset (Fin n) := Finset.univ.filter fun j => j.1 < k.1 ∧ s₀ j k = 1
    by_cases hEmpty : S₃ = ∅
    · refine ⟨Q₀, hLin₀, ?_, hBelow₀, hDiag₀, fun i c hc hic => ?_⟩
      · have hle : r * (2 * n - r - 1) ≤ (r + 1) * (2 * n - (r + 1) - 1) := by
          rw [Nat.sub_sub, Nat.sub_sub]
          zify [show r + 1 ≤ 2 * n by omega, show r + 1 + 1 ≤ 2 * n by omega]
          nlinarith [show (r : ℤ) + 1 ≤ n by exact_mod_cast hr]
        omega
      · by_cases hck : c = k
        · rcases hck with rfl
          rcases zmod2_eq_zero_or_one (s₀ i k) with h0 | h1
          · exact h0
          · exfalso
            have hmem : i ∈ S₃ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hic, h1⟩
            rw [hEmpty] at hmem; exact Finset.notMem_empty i hmem
        · exact hAbove₀ i c
            (by have : c.1 ≠ k.1 := fun h => hck (Fin.ext h); dsimp [k] at this; omega) hic
    · have hS₃ne : S₃.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
      let i₃ : Fin n := S₃.min' hS₃ne
      have hi₃Mem := Finset.mem_filter.mp (S₃.min'_mem hS₃ne)
      have hi₃Lt : i₃.1 < k.1 := hi₃Mem.2.1
      have hi₃Min : ∀ j : Fin n, j.1 < i₃.1 → s₀ j k = 0 := by
        intro j hj
        rcases zmod2_eq_zero_or_one (s₀ j k) with h0 | h1
        · exact h0
        · exfalso
          have hle := Finset.min'_le S₃ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega, h1⟩)
          have : i₃.1 ≤ j.1 := Fin.le_iff_val_le_val.mp hle
          omega
      have hk1 : s₀ ⟨i₃.1 + (k.1 - i₃.1), by omega⟩ k = 1 := by
        have : (⟨i₃.1 + (k.1 - i₃.1), by omega⟩ : Fin n) = k :=
          Fin.ext (by dsimp only; omega)
        rw [this]; exact hDiag₀ k
      rcases exists_fillUp s₀ k i₃.1 (k.1 - i₃.1) (by omega) hk1 with
        ⟨Q₁, hLin₁, hLen₁, hGates₁, hOnes₁⟩
      let s₁ := applyCXCircuitFinal s₀ Q₁
      rcases exists_clearUp s₁ k i₃.1 (k.1 - i₃.1) (by omega) hOnes₁ with
        ⟨Q₂, hLin₂, hLen₂, hGates₂, hk1', hClear₂⟩
      let Qstep := Q₁ ++ Q₂
      have hGatesStep : ∀ g ∈ Qstep,
          i₃.1 ≤ g.targ.1 ∧ g.ctrl.1 = g.targ.1 + 1 ∧ g.ctrl.1 ≤ k.1 := by
        intro g hg
        rcases List.mem_append.mp hg with hg | hg
        · have := hGates₁ g hg; omega
        · have := hGates₂ g hg; omega
      have hBelowStep : ∀ i c : Fin n, c.1 < i.1 → applyCXCircuitFinal s₀ Qstep i c = 0 := by
        intro i c hic
        exact applyCXCircuitFinal_preserves_zero_sub (P := fun j : Fin n => c.1 < j.1)
          (fun g hg h => by have := hGatesStep g hg; omega)
          (fun j hj => hBelow₀ j c hj) i hic
      have hDiagStep : ∀ c : Fin n, applyCXCircuitFinal s₀ Qstep c c = 1 := by
        intro c
        -- Every gate modifying row `c` has `ctrl = c + 1 > c`, where entry in col `c` stays `0`.
        have hpres : ∀ (L : CXCircuit n) (st : Fin n → Fin n → ZMod 2),
            (∀ g ∈ L, g.ctrl.1 = g.targ.1 + 1) →
            (∀ i, c.1 < i.1 → st i c = 0) →
            applyCXCircuitFinal st L c c = st c c := by
          intro L
          induction L with
          | nil => intro _ _ _; rw [applyCXCircuitFinal_nil]
          | cons g rest ihL =>
            intro st hG hZ
            have hct : g.ctrl.1 = g.targ.1 + 1 := hG g (List.mem_cons_self ..)
            have hZ' : ∀ i, c.1 < i.1 → applyCXGate g st i c = 0 := by
              intro i hi
              by_cases hgt : i = g.targ
              · subst hgt
                rw [applyCXGate_targ, Pi.add_apply, hZ g.targ hi, hZ g.ctrl (by omega), add_zero]
              · rw [applyCXGate_of_ne g st hgt]; exact hZ i hi
            rw [applyCXCircuitFinal_cons,
              ihL (applyCXGate g st) (fun g' hg' => hG g' (List.mem_cons_of_mem g hg')) hZ']
            by_cases hgt : c = g.targ
            · subst hgt
              rw [applyCXGate_targ, Pi.add_apply, hZ g.ctrl (by omega), add_zero]
            · rw [applyCXGate_of_ne g st hgt]
        rw [hpres Qstep s₀ (fun g hg => (hGatesStep g hg).2.1) (fun i hi => hBelow₀ i c hi)]
        exact hDiag₀ c
      refine ⟨Q₀ ++ Qstep, hLin₀.append (hLin₁.append hLin₂), ?_, ?_, ?_, ?_⟩
      · simp only [List.length_append, Qstep]
        have hstep : Q₁.length + Q₂.length ≤ 2 * (n - 1 - r) := by dsimp [k] at *; omega
        have hmul : (r + 1) * (2 * n - (r + 1) - 1) =
            r * (2 * n - r - 1) + 2 * (n - 1 - r) := by
          rw [Nat.sub_sub, Nat.sub_sub, Nat.sub_sub]
          zify [show r + 1 + 1 ≤ 2 * n by omega, show r + 1 ≤ 2 * n by omega,
            show 1 + r ≤ n by omega]
          ring
        omega
      · intro i c hic; rw [applyCXCircuitFinal_append]; exact hBelowStep i c hic
      · intro c; rw [applyCXCircuitFinal_append]; exact hDiagStep c
      · intro i c hc hic
        rw [applyCXCircuitFinal_append]
        by_cases hck : c = k
        · subst hck
          by_cases hi : i₃.1 ≤ i.1
          · simp only [Qstep, applyCXCircuitFinal_append]
            exact hClear₂ i hi (by omega)
          · have hno : ∀ g ∈ Qstep, g.targ ≠ i := fun g hg heq => by
              have := hGatesStep g hg; rw [heq] at this; omega
            rw [applyCXCircuitFinal_eq_of_not_targ hno]
            exact hi₃Min i (by omega)
        · have hcGt : k.1 < c.1 := by
            have : c.1 ≠ k.1 := fun h => hck (Fin.ext h)
            dsimp [k] at this ⊢; omega
          exact applyCXCircuitFinal_preserves_zero_sub (P := fun j : Fin n => j.1 < c.1)
            (fun g hg _ => by have := hGatesStep g hg; omega)
            (fun j hj => hAbove₀ j c (by dsimp [k] at hcGt; omega) hj) i hic

/-! ### Theorem `thm:reachability-upper-bound` (`main.tex:617-685`) -/

/-- Backward reduction on the linear topology: any basis `x` of `𝔽₂ⁿ` can be reduced to the
standard basis in at most `2 n²` linear-topology `CX` gates. -/
theorem linear_reachability_to_std {n : ℕ} {x : Fin n → Fin n → ZMod 2}
    (hx : LinearIndependent (ZMod 2) x) :
    ∃ Q : CXCircuit n,
      RespectsTopology (linearGraph n) Q ∧
      Q.length ≤ 2 * n ^ 2 ∧
      applyCXCircuitFinal x Q = stdBasis n := by
  rcases linear_phase1 x hx n le_rfl with ⟨Q₁, hLin₁, hLen₁, hBelow₁, hDiag₁⟩
  rcases linear_phase2 (applyCXCircuitFinal x Q₁)
      (fun i c h => hBelow₁ i c c.2 h) (fun c => hDiag₁ c c.2) n le_rfl with
    ⟨Q₂, hLin₂, hLen₂, hBelow₂, hDiag₂, hAbove₂⟩
  refine ⟨Q₁ ++ Q₂, hLin₁.append hLin₂, ?_, ?_⟩
  · simp only [List.length_append]
    have h1 : n * (2 * n - n - 1) ≤ n ^ 2 := by
      calc n * (2 * n - n - 1) ≤ n * n := Nat.mul_le_mul_left n (by omega)
        _ = n ^ 2 := (sq n).symm
    omega
  · funext i c
    rw [applyCXCircuitFinal_append, stdBasis_apply]
    by_cases hic : c = i
    · subst hic; simp [hDiag₂ c]
    · simp only [hic, ↓reduceIte]
      by_cases hlt : c.1 < i.1
      · exact hBelow₂ i c hlt
      · have hgt : i.1 < c.1 := by
          have : c.1 ≠ i.1 := fun h => hic (Fin.ext h)
          omega
        exact hAbove₂ i c (by omega) hgt

/-- **Theorem `thm:reachability-upper-bound` (`main.tex:617-685`)**:
On the linear topology on `n` wires, any valid wire-signature basis `x` of `𝔽₂ⁿ` can be reached
from the standard basis in at most `2 n² = O(n²)` `CX` gates. -/
theorem linear_reachability_upper_bound {n : ℕ} {x : Fin n → Fin n → ZMod 2}
    (hx : LinearIndependent (ZMod 2) x) :
    ∃ Q : CXCircuit n,
      RespectsTopology (linearGraph n) Q ∧
      Q.length ≤ 2 * n ^ 2 ∧
      wireSignature Q Q.length = x := by
  rcases linear_reachability_to_std hx with ⟨R, hLin, hLen, hEnd⟩
  refine ⟨R.reverse, respectsTopology_reverse hLin, by simpa using hLen, ?_⟩
  rw [wireSignature_eq_applyCXCircuit, applyCXCircuit_length, ← hEnd,
    applyCXCircuitFinal_reverse_cancel]

/-- Basis-to-basis reachability on the linear topology: any basis `x` of `𝔽₂ⁿ` can be transformed
into any other basis `y` of `𝔽₂ⁿ` in at most `2 n²` linear-topology `CX` gates. -/
theorem linear_reachability_basis_to_basis {n : ℕ} {x y : Fin n → Fin n → ZMod 2}
    (hx : LinearIndependent (ZMod 2) x) (hy : LinearIndependent (ZMod 2) y) :
    ∃ Q : CXCircuit n,
      RespectsTopology (linearGraph n) Q ∧
      Q.length ≤ 2 * n ^ 2 ∧
      applyCXCircuitFinal x Q = y := by
  rcases linear_reachability_to_std hx with ⟨Rx, _, _, hRx⟩
  -- Let `Z = Matrix.of y * cxCircuitMatrix Rx`. Its rows are linearly independent.
  let Z : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of y * cxCircuitMatrix Rx
  have hRxInv : cxCircuitMatrix Rx * Matrix.of x = 1 := by
    rw [← applyCXCircuitFinal_eq_mul, hRx, stdBasis_eq_one_matrix]
  have hZli : LinearIndependent (ZMod 2) (fun i j => Z i j) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : c ᵥ* Z = 0 := by
      ext j
      have hj := congrFun hc j
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
    have hy0 : c ᵥ* Matrix.of y = 0 := by
      calc c ᵥ* Matrix.of y
          = (c ᵥ* Matrix.of y) ᵥ* (1 : Matrix (Fin n) (Fin n) (ZMod 2)) := by simp
        _ = (c ᵥ* Matrix.of y) ᵥ* (cxCircuitMatrix Rx * cxCircuitMatrix Rx.reverse) := by
              rw [cxCircuitMatrix_mul_reverse]
        _ = (c ᵥ* Z) ᵥ* cxCircuitMatrix Rx.reverse := by
              simp only [Z, Matrix.vecMul_vecMul, Matrix.mul_assoc]
        _ = 0 := by rw [hmul, Matrix.zero_vecMul]
    have hycomb : ∑ i : Fin n, c i • y i = 0 := by
      funext j
      have hj := congrFun hy0 j
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
    exact Fintype.linearIndependent_iff.mp hy c hycomb
  rcases linear_reachability_upper_bound hZli with ⟨Q, hLinQ, hLenQ, hEndQ⟩
  refine ⟨Q, hLinQ, hLenQ, ?_⟩
  have hmat : Matrix.of (applyCXCircuitFinal x Q) = Matrix.of y := by
    have hQmat : cxCircuitMatrix Q = Z := by
      have h := wireSignature_eq_cxCircuitMatrix Q Q.length
      rw [List.take_length, hEndQ] at h
      exact h.symm
    rw [applyCXCircuitFinal_eq_mul, hQmat]
    dsimp only [Z]
    rw [Matrix.mul_assoc, hRxInv, mul_one]
  exact congrArg (fun M : Matrix (Fin n) (Fin n) (ZMod 2) => (M : Fin n → Fin n → ZMod 2)) hmat

/-! ### Theorem (`main.tex:687-697`): Linear NPA is `Θ(2ⁿ)` -/

/-- Explicit linear-topology NPA upper bound (`main.tex:691-697`): extending `linearSPACircuit n`
by a linear reachability circuit back to the standard basis solves NPA in at most
`len(SPA_n) + 2 n²` `CX` gates. -/
theorem linear_npa_upper_bound (n : ℕ) (hn : 1 ≤ n) :
    ∃ Q : CXCircuit n,
      IsNPASolution (linearGraph n) Q ∧
      Q.length ≤ (linearSPACircuit n hn).length + 2 * n ^ 2 := by
  let S := linearSPACircuit n hn
  have hS := isSPASolution_iff.mp (linearSPACircuit_isSPASolution n hn)
  have hli := wireSignature_linearIndependent S S.length
  rcases linear_reachability_to_std hli with ⟨T, hLinT, hLenT, hEndT⟩
  refine ⟨S ++ T, ?_, by simp only [List.length_append, S]; omega⟩
  rw [isNPASolution_iff, isSPASolution_iff, enumeratesNonzero_iff]
  refine ⟨⟨hS.1.append hLinT, fun v hv => ?_⟩, fun k => ?_⟩
  · rcases mem_achievedSignatures_iff.mp (enumeratesNonzero_iff.mp hS.2 v hv) with
      ⟨t, ht, w, hw⟩
    refine mem_achievedSignatures_iff.mpr
      ⟨t, by simp only [List.length_append, S]; omega, w, ?_⟩
    rw [congrFun (wireSignature_append_left S T ht) w, hw]
  · rw [List.length_append, congrFun (wireSignature_append_right S T T.length) k,
      applyCXCircuit_length, hEndT]

/-- **Theorem (`main.tex:687-697`)**:
The shortest solution to the NPA problem on the linear topology has `Θ(2ⁿ)` `CX` gates:
for all `n ≥ 1`, `2ⁿ - n - 1 ≤ minNPA (linearGraph n) ≤ (5/3) · 2ⁿ + 3 n²`, and asymptotically
`minNPA (linearGraph n) = Θ(2ⁿ)`. -/
theorem linear_npa_isTheta :
    Asymptotics.IsTheta Filter.atTop
      (fun n : ℕ => (minNPA (linearGraph n) : ℝ))
      (fun n : ℕ => (2 : ℝ) ^ n) := by
  have hUpper : ∀ n : ℕ, 1 ≤ n →
      (minNPA (linearGraph n) : ℝ) ≤ (5 / 3 : ℝ) * (2 : ℝ) ^ n + 3 * (n : ℝ) ^ 2 := by
    intro n hn
    rcases linear_npa_upper_bound n hn with ⟨Q, hQ, hLen⟩
    have hmin : minNPA (linearGraph n) ≤ Q.length := minNPA_le_of_isNPASolution hQ
    have hminR : (minNPA (linearGraph n) : ℝ) ≤
        ((linearSPACircuit n hn).length : ℝ) + 2 * (n : ℝ) ^ 2 := by
      exact_mod_cast le_trans hmin hLen
    have hspa := congrArg (fun z : ℤ => (z : ℝ)) (linearSPACircuit_length_int n hn)
    push_cast at hspa
    have hneg1 : -1 ≤ (-1 : ℝ) ^ n := (abs_le.mp (le_of_eq (by simp : |(-1 : ℝ) ^ n| = 1))).1
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hLower : ∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ n - 2 ≤ (minNPA (linearGraph n) : ℝ) := by
    intro n hn
    have hex : ∃ Q : CXCircuit n, IsNPASolution (linearGraph n) Q := by
      rcases linear_npa_upper_bound n hn with ⟨Q, hQ, _⟩; exact ⟨Q, hQ⟩
    have hNPA := Nat.sInf_mem
      (s := {m | ∃ Q : CXCircuit n, IsNPASolution (linearGraph n) Q ∧ Q.length = m})
      (by rcases hex with ⟨Q, hQ⟩; exact ⟨Q.length, Q, hQ, rfl⟩)
    rw [← minNPA_eq_sInf] at hNPA
    rcases hNPA with ⟨Q, hQ, hlen⟩
    have hge : 2 ^ n - 2 ≤ Q.length := by
      have hwpa : IsWPASolution (linearGraph n) Q := by
        rw [isWPASolution_iff]
        exact ⟨(isNPASolution_iff.mp hQ).1, Equiv.refl _, (isNPASolution_iff.mp hQ).2⟩
      exact wpa_length_ge hn hwpa
    rw [hlen] at hge
    have h2le : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    have hgeR : ((2 ^ n - 2 : ℕ) : ℝ) ≤ (minNPA (linearGraph n) : ℝ) := by exact_mod_cast hge
    have hcast : ((2 ^ n - 2 : ℕ) : ℝ) = (2 : ℝ) ^ n - 2 := by
      rw [Nat.cast_sub h2le]
      push_cast
      rfl
    linarith
  have hSqLePow : ∀ n : ℕ, 4 ≤ n → (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
      rw [Nat.cast_succ, pow_succ (2 : ℝ) k]
      nlinarith
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨5, Filter.eventually_atTop.mpr ⟨4, fun n hn => ?_⟩⟩
    have hU := hUpper n (by omega)
    have hSq := hSqLePow n hn
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    have hminPos : (0 : ℝ) ≤ (minNPA (linearGraph n) : ℝ) := Nat.cast_nonneg _
    rw [Real.norm_of_nonneg hminPos, Real.norm_of_nonneg hpos]
    nlinarith
  · rw [Asymptotics.isBigO_iff]
    refine ⟨4, Filter.eventually_atTop.mpr ⟨4, fun n hn => ?_⟩⟩
    have hL := hLower n (by omega)
    have hSq := hSqLePow n hn
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    have hminPos : (0 : ℝ) ≤ (minNPA (linearGraph n) : ℝ) := Nat.cast_nonneg _
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Real.norm_of_nonneg hpos, Real.norm_of_nonneg hminPos]
    nlinarith

end Papers.arxiv_2403_02109
