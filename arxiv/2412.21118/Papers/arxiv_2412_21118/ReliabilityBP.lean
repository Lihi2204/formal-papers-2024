module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Feng Kung, Kao-Yueh Kuo, Ching-Yi
   Lai, "Efficient Approximate Degenerate Ordered Statistics Decoding for Quantum Codes via
   Reliable Subset Reduction", arXiv:2412.21118 (v4), https://arxiv.org/abs/2412.21118v4. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith

/-!
# Quaternary Belief Propagation and Reliability Orders

This module formalizes the quaternary Pauli representation, belief distributions,
hard-decision and soft reliability measures, online reliability tracking and maximum-a-posteriori
hard decisions in quaternary belief propagation ($\mathrm{BP}_4$), binary and Pauli-basis
reliability orderings, and highly reliable error coordinates from `arXiv:2412.21118v4`
(Kung, Kuo, and Lai).

## Main declarations

* `PauliSymbol`, `pauliSymbolX`, `pauliSymbolZ`, `pauliVecToBinary`,
  `pauliVecToBinary_comp_equiv`: single-qubit Pauli symbols, their binary representation
  $\varphi$ into $\mathbb{F}_2^{\iota \oplus \iota}$, and compatibility with qubit permutations.
* `QuatBelief`, `IsQuatProbDist`, `depolarizingInit`: quaternary belief distributions
  and depolarizing-channel initialization.
* `lastRunLen`, `hardDecisionReliability`: length of the final constant run in a
  hard-decision history.
* `softReliabilityX`, `softReliabilityZ`, `softReliability`: binary marginal soft
  reliability functions $\phi^X, \phi^Z$ and sharp bounds in $[1/2, 1]$.
* `bp4UpdateQubit`, `bp4TrackHistory`, `BP4Result`, `bp4Loop`, `bp4Run`: online hard-decision
  tracking and $\mathrm{BP}_4$ decoding loop, with exact identities relating the online
  counter $\eta_i$ to `lastRunLen` and syndrome validity on success.
* `MoreReliable`, `MoreReliableMarginal`, `exists_reliability_sort`,
  `exists_marginal_sort`: lexicographic hard-plus-soft and marginal soft reliability preorders
  on binary coordinates and existence of ascending sorting permutations.
* `quatEntropy`, `quatMax`, `quatHardDecision`: quaternary entropy $H_4(q)$, maximum-probability
  metric $\max(q)$, and maximum-a-posteriori hard-decision rule with bounds
  $0 \le H_4(q) \le \ln 4$ and $1/4 \le \max(q) \le \phi^{X,Z}(q) \le 1$.
* `MoreReliableEntropy`, `MoreReliableMax`, `exists_entropy_qubit_sort`,
  `exists_max_qubit_sort`: qubit-level entropy and maximum-belief reliability preorders and
  ascending Pauli-basis sorting bijections.
* `IsHighlyReliable`, `isHighlyReliable_of_bp4TrackHistory_iff`: highly reliable error
  coordinates and their characterization as constant hard-decision trajectories above threshold.

## Source correspondence

Source: `arXiv:2412.21118v4` (`BPOSD_TIT_v4.4.tex`).

*  (Section II.B, L537–560): quaternary belief distributions, depolarizing
  prior `depolarizingInit`, and iterative syndrome-checked decoding.
*  (Section III.B, L739–878):
  *  (L756–759): `lastRunLen`, `hardDecisionReliability`, and
    `lastRunLen_example_XYZZZ`.
  * Soft reliability functions $\phi^X, \phi^Z$ (L774–782): `softReliabilityX`,
    `softReliabilityZ`, `softReliability`, `half_le_softReliabilityX`, `softReliabilityX_le_one`,
    `half_le_softReliabilityZ`, and `softReliabilityZ_le_one`.
  *  (L790–799): `IsHighlyReliable` and
    `isHighlyReliable_of_bp4TrackHistory_iff`.
  *  (L815–825): `MoreReliable`, `exists_reliability_sort`,
    `MoreReliableMarginal`, and `exists_marginal_sort`.
  * Entropy and Max alternative reliability metrics (L835): `quatEntropy`, `quatMax`,
    `MoreReliableEntropy`, `MoreReliableMax`, `exists_entropy_qubit_sort`,
    `exists_max_qubit_sort`, and `pauliVecToBinary_comp_equiv`.
  *  (L843–878): `bp4UpdateQubit`, `bp4TrackHistory`, `BP4Result`, `bp4Loop`,
    `bp4Run`, `bp4Run_success_syndrome`, `bp4Run_failure_eta_eq_track`, and `quatHardDecision`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2412_21118

/-! ### 1. Single-Qubit Pauli Symbols and Binary Representation -/

/-- Single-qubit Pauli symbols $\{I, X, Y, Z\}$ without global phase. -/
inductive PauliSymbol : Type
  | I | X | Y | Z
  deriving DecidableEq, Repr

/-- Explicit equivalence between `PauliSymbol` and `Fin 4`. -/
def pauliSymbolEquivFin4 : PauliSymbol ≃ Fin 4 where
  toFun
    | .I => 0 | .X => 1 | .Y => 2 | .Z => 3
  invFun
    | ⟨0, _⟩ => .I | ⟨1, _⟩ => .X | ⟨2, _⟩ => .Y | ⟨3, _⟩ => .Z
  left_inv p := by cases p <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `Fintype` instance on `PauliSymbol` induced by `pauliSymbolEquivFin4`. -/
scoped instance instFintypePauliSymbol : Fintype PauliSymbol :=
  Fintype.ofEquiv (Fin 4) pauliSymbolEquivFin4.symm

/-- Binary $X$-indicator $\varphi^X$ of a single-qubit Pauli symbol:
$I, Z \mapsto 0$ and $X, Y \mapsto 1$. -/
def pauliSymbolX : PauliSymbol → ZMod 2
  | .I => 0 | .X => 1 | .Y => 1 | .Z => 0

/-- Binary $Z$-indicator $\varphi^Z$ of a single-qubit Pauli symbol:
$I, X \mapsto 0$ and $Z, Y \mapsto 1$. -/
def pauliSymbolZ : PauliSymbol → ZMod 2
  | .I => 0 | .X => 0 | .Y => 1 | .Z => 1

@[simp] theorem pauliSymbolX_I : pauliSymbolX .I = 0 := by rfl
@[simp] theorem pauliSymbolX_X : pauliSymbolX .X = 1 := by rfl
@[simp] theorem pauliSymbolX_Y : pauliSymbolX .Y = 1 := by rfl
@[simp] theorem pauliSymbolX_Z : pauliSymbolX .Z = 0 := by rfl

@[simp] theorem pauliSymbolZ_I : pauliSymbolZ .I = 0 := by rfl
@[simp] theorem pauliSymbolZ_X : pauliSymbolZ .X = 0 := by rfl
@[simp] theorem pauliSymbolZ_Y : pauliSymbolZ .Y = 1 := by rfl
@[simp] theorem pauliSymbolZ_Z : pauliSymbolZ .Z = 1 := by rfl

/-- Two single-qubit Pauli symbols are equal iff their $X$- and $Z$-components agree. -/
theorem pauliSymbol_ext_iff {p q : PauliSymbol} :
    p = q ↔ pauliSymbolX p = pauliSymbolX q ∧ pauliSymbolZ p = pauliSymbolZ q := by
  cases p <;> cases q <;> decide

/-- Binary representation $\varphi(h) = [h^X \mid h^Z] \in \mathbb{F}_2^{\iota \oplus \iota}$
of a multi-qubit Pauli symbol vector. -/
def pauliVecToBinary {ι : Type*} (h : ι → PauliSymbol) : ι ⊕ ι → ZMod 2 :=
  Sum.elim (fun i ↦ pauliSymbolX (h i)) (fun i ↦ pauliSymbolZ (h i))

theorem pauliVecToBinary_def {ι : Type*} (h : ι → PauliSymbol) :
    pauliVecToBinary h =
      Sum.elim (fun i ↦ pauliSymbolX (h i)) (fun i ↦ pauliSymbolZ (h i)) := by rfl

@[simp] theorem pauliVecToBinary_inl {ι : Type*} (h : ι → PauliSymbol) (i : ι) :
    pauliVecToBinary h (Sum.inl i) = pauliSymbolX (h i) := by rfl

@[simp] theorem pauliVecToBinary_inr {ι : Type*} (h : ι → PauliSymbol) (i : ι) :
    pauliVecToBinary h (Sum.inr i) = pauliSymbolZ (h i) := by rfl

/-- The binary representation $\varphi$ on Pauli symbol vectors is injective. -/
theorem pauliVecToBinary_injective {ι : Type*} :
    Function.Injective (pauliVecToBinary (ι := ι)) := by
  intro h₁ h₂ heq; funext i
  rw [pauliSymbol_ext_iff]
  exact ⟨congrFun heq (Sum.inl i), congrFun heq (Sum.inr i)⟩

/-- Quaternary belief vector $(q^I, q^X, q^Y, q^Z) \in \mathbb{R}^4$ for a single qubit. -/
abbrev QuatBelief : Type := PauliSymbol → ℝ

/-- A quaternary belief vector is a probability distribution if all entries are nonnegative
and sum to $1$. -/
def IsQuatProbDist (q : QuatBelief) : Prop :=
  (∀ p, 0 ≤ q p) ∧ q .I + q .X + q .Y + q .Z = 1

theorem isQuatProbDist_iff (q : QuatBelief) :
    IsQuatProbDist q ↔ (∀ p, 0 ≤ q p) ∧ q .I + q .X + q .Y + q .Z = 1 := by rfl

/-- Every entry of a quaternary probability distribution is at most $1$. -/
theorem IsQuatProbDist.apply_le_one {q : QuatBelief} (hq : IsQuatProbDist q) (p : PauliSymbol) :
    q p ≤ 1 := by
  rcases hq with ⟨hnn, hsum⟩
  have hI := hnn .I; have hX := hnn .X; have hY := hnn .Y; have hZ := hnn .Z
  cases p <;> linarith

/-- Depolarizing-channel prior distribution $(1 - \varepsilon, \varepsilon/3,
\varepsilon/3, \varepsilon/3)$ for error rate $\varepsilon$. -/
noncomputable def depolarizingInit (ε : ℝ) : QuatBelief
  | .I => 1 - ε | .X => ε / 3 | .Y => ε / 3 | .Z => ε / 3

@[simp] theorem depolarizingInit_I (ε : ℝ) : depolarizingInit ε .I = 1 - ε := by rfl
@[simp] theorem depolarizingInit_X (ε : ℝ) : depolarizingInit ε .X = ε / 3 := by rfl
@[simp] theorem depolarizingInit_Y (ε : ℝ) : depolarizingInit ε .Y = ε / 3 := by rfl
@[simp] theorem depolarizingInit_Z (ε : ℝ) : depolarizingInit ε .Z = ε / 3 := by rfl

/-- For $0 \le \varepsilon \le 1$, `depolarizingInit ε` is a valid quaternary probability
distribution. -/
theorem isQuatProbDist_depolarizingInit {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    IsQuatProbDist (depolarizingInit ε) := by
  rw [isQuatProbDist_iff]
  refine ⟨fun p ↦ ?_, by simp; linarith⟩
  cases p <;> simp <;> linarith

/-! ### 2. Hard-Decision Reliability Vector -/

/-- Auxiliary accumulator for `lastRunLen`, tracking the current symbol `cur` and
current consecutive run count `cnt`. -/
def lastRunLenAux {α : Type*} [DecidableEq α] (cur : α) (cnt : ℕ) : List α → ℕ
  | [] => cnt
  | a :: rest => if a = cur then lastRunLenAux cur (cnt + 1) rest else lastRunLenAux a 1 rest

@[simp] theorem lastRunLenAux_nil {α : Type*} [DecidableEq α] (cur : α) (cnt : ℕ) :
    lastRunLenAux cur cnt [] = cnt := by rfl

@[simp] theorem lastRunLenAux_cons {α : Type*} [DecidableEq α] (cur : α) (cnt : ℕ) (a : α)
    (rest : List α) :
    lastRunLenAux cur cnt (a :: rest) =
      if a = cur then lastRunLenAux cur (cnt + 1) rest else lastRunLenAux a 1 rest := by rfl

/-- Length of the maximal trailing constant run in a list (returns `0` on `[]`). -/
def lastRunLen {α : Type*} [DecidableEq α] : List α → ℕ
  | [] => 0
  | a :: rest => lastRunLenAux a 1 rest

@[simp] theorem lastRunLen_nil {α : Type*} [DecidableEq α] :
    lastRunLen ([] : List α) = 0 := by rfl

theorem lastRunLen_cons {α : Type*} [DecidableEq α] (a : α) (rest : List α) :
    lastRunLen (a :: rest) = lastRunLenAux a 1 rest := by rfl

@[simp] theorem lastRunLen_singleton {α : Type*} [DecidableEq α] (a : α) :
    lastRunLen [a] = 1 := by rfl

private theorem lastRunLenAux_append_singleton {α : Type*} [DecidableEq α]
    (cur : α) (cnt : ℕ) (l : List α) (b : α) :
    lastRunLenAux cur cnt (l ++ [b]) =
      if (cur :: l).getLast (List.cons_ne_nil cur l) = b then
        lastRunLenAux cur cnt l + 1
      else 1 := by
  induction l generalizing cur cnt with
  | nil => simp [eq_comm]
  | cons a rest ih =>
    simp only [List.cons_append, lastRunLenAux_cons,
      List.getLast_cons (List.cons_ne_nil a rest)]
    by_cases h : a = cur
    · subst h; simp only [↓reduceIte]; exact ih a (cnt + 1)
    · simp only [h, ↓reduceIte]; exact ih a 1

/-- Appending a symbol increments `lastRunLen` if it matches the previous last symbol,
and otherwise resets it to `1`. -/
theorem lastRunLen_append_singleton_eq {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    lastRunLen (l ++ [a]) =
      if l.getLast? = some a then lastRunLen l + 1 else 1 := by
  cases l with
  | nil => simp
  | cons x rest =>
    simp only [List.cons_append, lastRunLen_cons,
      List.getLast?_eq_some_getLast (List.cons_ne_nil x rest), Option.some.injEq]
    exact lastRunLenAux_append_singleton x 1 rest a

private theorem lastRunLenAux_le {α : Type*} [DecidableEq α]
    (cur : α) (cnt : ℕ) (l : List α) : lastRunLenAux cur cnt l ≤ cnt + l.length := by
  induction l generalizing cur cnt with
  | nil => simp
  | cons a rest ih =>
    simp only [lastRunLenAux_cons, List.length_cons]
    split_ifs
    · have := ih cur (cnt + 1); omega
    · have := ih a 1; omega

private theorem lastRunLenAux_pos {α : Type*} [DecidableEq α]
    (cur : α) (cnt : ℕ) (hcnt : 0 < cnt) (l : List α) : 0 < lastRunLenAux cur cnt l := by
  induction l generalizing cur cnt with
  | nil => exact hcnt
  | cons a rest ih =>
    simp only [lastRunLenAux_cons]
    split_ifs
    · exact ih cur (cnt + 1) (by omega)
    · exact ih a 1 (by omega)

/-- The trailing run length never exceeds the length of the list. -/
theorem lastRunLen_le_length {α : Type*} [DecidableEq α] (l : List α) :
    lastRunLen l ≤ l.length := by
  cases l with
  | nil => simp
  | cons a rest =>
    have := lastRunLenAux_le a 1 rest
    simp only [lastRunLen_cons, List.length_cons]; omega

/-- Any nonempty list has strictly positive trailing run length. -/
theorem lastRunLen_pos_of_ne_nil {α : Type*} [DecidableEq α] {l : List α} (hne : l ≠ []) :
    0 < lastRunLen l := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a rest => exact lastRunLenAux_pos a 1 (by omega) rest

private theorem lastRunLenAux_eq_add_length_iff {α : Type*} [DecidableEq α]
    (cur : α) (cnt : ℕ) (hcnt : 0 < cnt) (l : List α) :
    lastRunLenAux cur cnt l = cnt + l.length ↔ ∀ x ∈ l, x = cur := by
  induction l generalizing cur cnt with
  | nil => simp
  | cons a rest ih =>
    simp only [lastRunLenAux_cons, List.length_cons, List.mem_cons, forall_eq_or_imp]
    by_cases h : a = cur
    · subst h
      simp only [↓reduceIte, true_and]
      have h1 : cnt + (rest.length + 1) = (cnt + 1) + rest.length := by omega
      rw [h1]; exact ih a (cnt + 1) (by omega)
    · simp only [h, ↓reduceIte]
      exact ⟨fun _ ↦ by have := lastRunLenAux_le a 1 rest; omega,
        fun ⟨hfalse, _⟩ ↦ False.elim hfalse⟩

/-- A nonempty list has trailing run length equal to its full length iff all its elements
are equal. -/
theorem lastRunLen_eq_length_iff {α : Type*} [DecidableEq α] {l : List α} (hne : l ≠ []) :
    lastRunLen l = l.length ↔ ∃ a, ∀ x ∈ l, x = a := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a rest =>
    rw [lastRunLen_cons, List.length_cons, Nat.add_comm rest.length 1,
      lastRunLenAux_eq_add_length_iff a 1 (by omega) rest]
    refine ⟨fun hall ↦ ⟨a, fun x hx ↦ ?_⟩, fun ⟨b, hall⟩ x hx ↦ ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · rfl
      · exact hall x hx'
    · rw [hall a List.mem_cons_self]
      exact hall x (List.mem_cons_of_mem a hx)

/-- The trailing run length of a constant replicated list of length `T` is `T`. -/
@[simp] theorem lastRunLen_replicate {α : Type*} [DecidableEq α] (T : ℕ) (a : α) :
    lastRunLen (List.replicate T a) = T := by
  cases T with
  | zero => exact lastRunLen_nil
  | succ k =>
    have hne : List.replicate (k + 1) a ≠ [] := by simp
    have hEq := (lastRunLen_eq_length_iff hne).mpr ⟨a, fun _ hx ↦ List.eq_of_mem_replicate hx⟩
    simpa [List.length_replicate] using hEq

/-- Hard-decision reliability vector $\eta_i \in \mathbb{Z}$ given per-qubit hard-decision
histories. -/
def hardDecisionReliability {ι : Type*} (hist : ι → List PauliSymbol) (i : ι) : ℤ :=
  (lastRunLen (hist i) : ℤ)

theorem hardDecisionReliability_def {ι : Type*} (hist : ι → List PauliSymbol) :
    hardDecisionReliability hist = fun i ↦ (lastRunLen (hist i) : ℤ) := by rfl

@[simp] theorem hardDecisionReliability_apply {ι : Type*} (hist : ι → List PauliSymbol) (i : ι) :
    hardDecisionReliability hist i = (lastRunLen (hist i) : ℤ) := by rfl

/-- Concrete example: the trajectory `X, Y, Z, Z, Z` has trailing run length `3`. -/
theorem lastRunLen_example_XYZZZ :
    lastRunLen ([.X, .Y, .Z, .Z, .Z] : List PauliSymbol) = 3 := by rfl

/-! ### 3. Soft Reliability Functions -/

/-- Binary marginal $X$-error soft reliability $\phi^X(q) = \max(q^X + q^Y, q^I + q^Z)$. -/
def softReliabilityX (q : QuatBelief) : ℝ :=
  max (q .X + q .Y) (q .I + q .Z)

/-- Binary marginal $Z$-error soft reliability $\phi^Z(q) = \max(q^Z + q^Y, q^I + q^X)$. -/
def softReliabilityZ (q : QuatBelief) : ℝ :=
  max (q .Z + q .Y) (q .I + q .X)

theorem softReliabilityX_def (q : QuatBelief) :
    softReliabilityX q = max (q .X + q .Y) (q .I + q .Z) := by rfl

theorem softReliabilityZ_def (q : QuatBelief) :
    softReliabilityZ q = max (q .Z + q .Y) (q .I + q .X) := by rfl

/-- Combined soft reliability vector on binary coordinates $\iota \oplus \iota$, assigning
$\phi^X(q_i)$ to $X$-bit `Sum.inl i` and $\phi^Z(q_i)$ to $Z$-bit `Sum.inr i`. -/
def softReliability {ι : Type*} (q : ι → QuatBelief) : ι ⊕ ι → ℝ :=
  Sum.elim (fun i ↦ softReliabilityX (q i)) (fun i ↦ softReliabilityZ (q i))

theorem softReliability_def {ι : Type*} (q : ι → QuatBelief) :
    softReliability q =
      Sum.elim (fun i ↦ softReliabilityX (q i)) (fun i ↦ softReliabilityZ (q i)) := by rfl

@[simp] theorem softReliability_inl {ι : Type*} (q : ι → QuatBelief) (i : ι) :
    softReliability q (Sum.inl i) = softReliabilityX (q i) := by rfl

@[simp] theorem softReliability_inr {ι : Type*} (q : ι → QuatBelief) (i : ι) :
    softReliability q (Sum.inr i) = softReliabilityZ (q i) := by rfl

private theorem binary_marginal_bounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (1 : ℝ) / 2 ≤ max a b ∧ max a b ≤ 1 := by
  refine ⟨?_, max_le (by linarith) (by linarith)⟩
  rw [le_max_iff]
  by_cases h : (1 : ℝ) / 2 ≤ a
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- Any quaternary probability distribution has $X$-soft reliability at least $1/2$. -/
theorem half_le_softReliabilityX {q : QuatBelief} (hq : IsQuatProbDist q) :
    (1 : ℝ) / 2 ≤ softReliabilityX q := by
  rw [softReliabilityX_def]
  exact (binary_marginal_bounds (add_nonneg (hq.1 .X) (hq.1 .Y))
    (add_nonneg (hq.1 .I) (hq.1 .Z)) (by linarith [hq.2])).1

/-- Any quaternary probability distribution has $X$-soft reliability at most $1$. -/
theorem softReliabilityX_le_one {q : QuatBelief} (hq : IsQuatProbDist q) :
    softReliabilityX q ≤ 1 := by
  rw [softReliabilityX_def]
  exact (binary_marginal_bounds (add_nonneg (hq.1 .X) (hq.1 .Y))
    (add_nonneg (hq.1 .I) (hq.1 .Z)) (by linarith [hq.2])).2

/-- Any quaternary probability distribution has $Z$-soft reliability at least $1/2$. -/
theorem half_le_softReliabilityZ {q : QuatBelief} (hq : IsQuatProbDist q) :
    (1 : ℝ) / 2 ≤ softReliabilityZ q := by
  rw [softReliabilityZ_def]
  exact (binary_marginal_bounds (add_nonneg (hq.1 .Z) (hq.1 .Y))
    (add_nonneg (hq.1 .I) (hq.1 .X)) (by linarith [hq.2])).1

/-- Any quaternary probability distribution has $Z$-soft reliability at most $1$. -/
theorem softReliabilityZ_le_one {q : QuatBelief} (hq : IsQuatProbDist q) :
    softReliabilityZ q ≤ 1 := by
  rw [softReliabilityZ_def]
  exact (binary_marginal_bounds (add_nonneg (hq.1 .Z) (hq.1 .Y))
    (add_nonneg (hq.1 .I) (hq.1 .X)) (by linarith [hq.2])).2

/-! ### 4. Online Reliability Tracking and Quaternary BP Execution -/

/-- Single-qubit online hard-decision reliability update step in $\mathrm{BP}_4$:
increment $\eta_i$ if the hard decision matches the previous symbol, else reset to `1`. -/
def bp4UpdateQubit (state : PauliSymbol × ℤ) (hd : PauliSymbol) : PauliSymbol × ℤ :=
  if state.1 = hd then (state.1, state.2 + 1) else (hd, 1)

theorem bp4UpdateQubit_def (state : PauliSymbol × ℤ) (hd : PauliSymbol) :
    bp4UpdateQubit state hd =
      if state.1 = hd then (state.1, state.2 + 1) else (hd, 1) := by rfl

@[simp] theorem bp4UpdateQubit_same (p : PauliSymbol) (n : ℤ) :
    bp4UpdateQubit (p, n) p = (p, n + 1) := by simp [bp4UpdateQubit_def]

theorem bp4UpdateQubit_ne {p q : PauliSymbol} (n : ℤ) (h : p ≠ q) :
    bp4UpdateQubit (p, n) q = (q, 1) := by simp [bp4UpdateQubit_def, h]

/-- Online tracking of a qubit's hard-decision history starting from `(I, 1)` as in
quaternary BP. -/
def bp4TrackHistory (hist : List PauliSymbol) : PauliSymbol × ℤ :=
  hist.foldl bp4UpdateQubit (.I, 1)

theorem bp4TrackHistory_def (hist : List PauliSymbol) :
    bp4TrackHistory hist = hist.foldl bp4UpdateQubit (.I, 1) := by rfl

@[simp] theorem bp4TrackHistory_nil : bp4TrackHistory [] = (.I, 1) := by rfl

@[simp] theorem bp4TrackHistory_append_singleton (hist : List PauliSymbol) (hd : PauliSymbol) :
    bp4TrackHistory (hist ++ [hd]) = bp4UpdateQubit (bp4TrackHistory hist) hd := by
  simp [bp4TrackHistory_def, List.foldl_append]

private theorem foldl_bp4UpdateQubit_snd (cur : PauliSymbol) (cnt : ℕ)
    (hist : List PauliSymbol) :
    (hist.foldl bp4UpdateQubit (cur, (cnt : ℤ))).2 =
      (lastRunLenAux cur cnt hist : ℤ) := by
  induction hist generalizing cur cnt with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, bp4UpdateQubit_def, lastRunLenAux_cons]
    by_cases h : cur = a
    · subst h
      simp only [↓reduceIte]
      have hcast : ((cnt : ℤ) + 1) = ((cnt + 1 : ℕ) : ℤ) := by omega
      rw [hcast]; exact ih cur (cnt + 1)
    · have h' : a ≠ cur := fun heq ↦ h heq.symm
      simp only [h, h', ↓reduceIte]; exact ih a 1

/-- The tracked reliability counter equals the trailing run length of the history
prefixed by the initial identity symbol `I`. -/
theorem bp4TrackHistory_snd_eq_lastRunLen_cons_I (hist : List PauliSymbol) :
    (bp4TrackHistory hist).2 = (lastRunLen (.I :: hist) : ℤ) := by
  rw [bp4TrackHistory_def, lastRunLen_cons]
  exact foldl_bp4UpdateQubit_snd .I 1 hist

/-- The tracked reliability counter always satisfies $1 \le \eta_i \le T + 1$. -/
theorem bp4TrackHistory_bounds (hist : List PauliSymbol) :
    1 ≤ (bp4TrackHistory hist).2 ∧ (bp4TrackHistory hist).2 ≤ (hist.length : ℤ) + 1 := by
  rw [bp4TrackHistory_snd_eq_lastRunLen_cons_I]
  have hpos := lastRunLen_pos_of_ne_nil (List.cons_ne_nil .I hist)
  have hle := lastRunLen_le_length (.I :: hist)
  simp only [List.length_cons] at hle; omega

/-- The online counter reaches $T + 1$ iff every hard decision in the history is `I`. -/
theorem bp4TrackHistory_snd_eq_succ_iff (hist : List PauliSymbol) :
    (bp4TrackHistory hist).2 = (hist.length : ℤ) + 1 ↔ ∀ p ∈ hist, p = .I := by
  rw [bp4TrackHistory_snd_eq_lastRunLen_cons_I]
  have hnat : ((lastRunLen (.I :: hist) : ℤ) = (hist.length : ℤ) + 1) ↔
      lastRunLen (.I :: hist) = (.I :: hist).length := by
    simp only [List.length_cons]; omega
  rw [hnat, lastRunLen_eq_length_iff (List.cons_ne_nil .I hist)]
  refine ⟨fun ⟨a, hall⟩ p hp ↦ ?_, fun hall ↦ ⟨.I, fun x hx ↦ ?_⟩⟩
  · rw [hall .I List.mem_cons_self]
    exact hall p (List.mem_cons_of_mem .I hp)
  · rcases List.mem_cons.mp hx with rfl | hx'
    · rfl
    · exact hall x hx'

private theorem lastRunLenAux_eq_of_ne_first {α : Type*} [DecidableEq α]
    (cur : α) (cnt : ℕ) (l : List α) (hne : ∃ x ∈ l, x ≠ cur) :
    lastRunLenAux cur cnt l = lastRunLen l := by
  induction l generalizing cur cnt with
  | nil => rcases hne with ⟨_, hx, _⟩; cases hx
  | cons a rest ih =>
    by_cases h : a = cur
    · subst h
      have hrest : ∃ x ∈ rest, x ≠ a := by
        rcases hne with ⟨x, hx, hxne⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd rfl hxne
        · exact ⟨x, hx', hxne⟩
      simp only [lastRunLenAux_cons, ↓reduceIte, lastRunLen_cons]
      rw [ih a (cnt + 1) hrest, ih a 1 hrest]
    · simp only [lastRunLenAux_cons, h, ↓reduceIte, lastRunLen_cons]

/-- Whenever at least one hard decision in the history is non-identity, the online
counter coincides exactly with `lastRunLen hist`. -/
theorem bp4TrackHistory_snd_eq_lastRunLen_of_not_all_I {hist : List PauliSymbol}
    (h : ∃ p ∈ hist, p ≠ .I) :
    (bp4TrackHistory hist).2 = (lastRunLen hist : ℤ) := by
  rw [bp4TrackHistory_snd_eq_lastRunLen_cons_I, lastRunLen_cons]
  exact_mod_cast lastRunLenAux_eq_of_ne_first .I 1 hist h

/-- For a nonempty history of length $T$, the online counter equals $T$ iff all $T$
hard decisions agree on a common non-identity Pauli symbol. -/
theorem bp4TrackHistory_snd_eq_length_iff (hist : List PauliSymbol) (hne : hist ≠ []) :
    (bp4TrackHistory hist).2 = (hist.length : ℤ) ↔
      ∃ p, p ≠ .I ∧ ∀ x ∈ hist, x = p := by
  constructor
  · intro heq
    have hnotall : ∃ q ∈ hist, q ≠ .I := by
      by_contra hall; push Not at hall
      have := (bp4TrackHistory_snd_eq_succ_iff hist).mpr hall; omega
    rw [bp4TrackHistory_snd_eq_lastRunLen_of_not_all_I hnotall] at heq
    rcases (lastRunLen_eq_length_iff hne).mp (by omega) with ⟨p, hp⟩
    rcases hnotall with ⟨q, hq, hqne⟩
    exact ⟨p, hp q hq ▸ hqne, hp⟩
  · rintro ⟨p, hpne, hall⟩
    have hmem : ∃ q ∈ hist, q ≠ .I := by
      cases hist with
      | nil => exact absurd rfl hne
      | cons a rest =>
        exact ⟨a, List.mem_cons_self, by rw [hall a List.mem_cons_self]; exact hpne⟩
    rw [bp4TrackHistory_snd_eq_lastRunLen_of_not_all_I hmem]
    exact_mod_cast (lastRunLen_eq_length_iff hne).mpr ⟨p, hall⟩

/-- Result type of quaternary belief propagation. -/
inductive BP4Result (ι : Type*)
  | success (eHat : ι ⊕ ι → ZMod 2)
  | failure (q : ι → QuatBelief) (η : ι → ℤ) (h : ι → PauliSymbol)

/-- Recursive iteration helper for $\mathrm{BP}_4$, executing `rem` remaining iterations
from belief state `q` and per-qubit reliability state `st`. -/
def bp4Loop {ι ρ : Type*} [DecidableEq (ρ → ZMod 2)]
    (syn : (ι ⊕ ι → ZMod 2) → (ρ → ZMod 2)) (s : ρ → ZMod 2)
    (update : (ι → QuatBelief) → (ι → QuatBelief)) (hardDec : QuatBelief → PauliSymbol) :
    ℕ → (ι → QuatBelief) → (ι → PauliSymbol × ℤ) → BP4Result ι
  | 0, q, st => .failure q (fun i ↦ (st i).2) (fun i ↦ (st i).1)
  | rem + 1, q, st =>
    let q' := update q
    let st' := fun i ↦ bp4UpdateQubit (st i) (hardDec (q' i))
    let eHat := pauliVecToBinary (fun i ↦ (st' i).1)
    if syn eHat = s then .success eHat else bp4Loop syn s update hardDec rem q' st'

@[simp] theorem bp4Loop_zero {ι ρ : Type*} [DecidableEq (ρ → ZMod 2)]
    (syn : (ι ⊕ ι → ZMod 2) → (ρ → ZMod 2)) (s : ρ → ZMod 2)
    (update : (ι → QuatBelief) → (ι → QuatBelief)) (hardDec : QuatBelief → PauliSymbol)
    (q : ι → QuatBelief) (st : ι → PauliSymbol × ℤ) :
    bp4Loop syn s update hardDec 0 q st =
      .failure q (fun i ↦ (st i).2) (fun i ↦ (st i).1) := by rfl

theorem bp4Loop_succ {ι ρ : Type*} [DecidableEq (ρ → ZMod 2)]
    (syn : (ι ⊕ ι → ZMod 2) → (ρ → ZMod 2)) (s : ρ → ZMod 2)
    (update : (ι → QuatBelief) → (ι → QuatBelief)) (hardDec : QuatBelief → PauliSymbol)
    (rem : ℕ) (q : ι → QuatBelief) (st : ι → PauliSymbol × ℤ) :
    bp4Loop syn s update hardDec (rem + 1) q st =
      let q' := update q
      let st' := fun i ↦ bp4UpdateQubit (st i) (hardDec (q' i))
      let eHat := pauliVecToBinary (fun i ↦ (st' i).1)
      if syn eHat = s then .success eHat else bp4Loop syn s update hardDec rem q' st' := by rfl

/-- Full quaternary BP loop: initialize `q = 0`, `h = I`, `η = 1`, and run up to `T`
belief-update and hard-decision steps checking `syn eHat = s`. -/
def bp4Run {ι ρ : Type*} [DecidableEq (ρ → ZMod 2)]
    (syn : (ι ⊕ ι → ZMod 2) → (ρ → ZMod 2)) (s : ρ → ZMod 2) (T : ℕ)
    (update : (ι → QuatBelief) → (ι → QuatBelief)) (hardDec : QuatBelief → PauliSymbol) :
    BP4Result ι :=
  bp4Loop syn s update hardDec T (fun _ _ ↦ 0) (fun _ ↦ (.I, 1))

theorem bp4Run_def {ι ρ : Type*} [DecidableEq (ρ → ZMod 2)]
    (syn : (ι ⊕ ι → ZMod 2) → (ρ → ZMod 2)) (s : ρ → ZMod 2) (T : ℕ)
    (update : (ι → QuatBelief) → (ι → QuatBelief)) (hardDec : QuatBelief → PauliSymbol) :
    bp4Run syn s T update hardDec =
      bp4Loop syn s update hardDec T (fun _ _ ↦ 0) (fun _ ↦ (.I, 1)) := by rfl

/-- Hard-decision history of length `T` generated by iterating `update` from belief
state `q₀`. -/
def bp4RecordedHistory {ι : Type*}
    (update : (ι → QuatBelief) → (ι → QuatBelief)) (hardDec : QuatBelief → PauliSymbol)
    (q₀ : ι → QuatBelief) : ℕ → ι → List PauliSymbol
  | 0, _ => []
  | rem + 1, i =>
    let q' := update q₀
    hardDec (q' i) :: bp4RecordedHistory update hardDec q' rem i

@[simp] theorem bp4RecordedHistory_zero {ι : Type*}
    (update : (ι → QuatBelief) → (ι → QuatBelief)) (hardDec : QuatBelief → PauliSymbol)
    (q₀ : ι → QuatBelief) (i : ι) :
    bp4RecordedHistory update hardDec q₀ 0 i = [] := by rfl

@[simp] theorem bp4RecordedHistory_succ {ι : Type*}
    (update : (ι → QuatBelief) → (ι → QuatBelief)) (hardDec : QuatBelief → PauliSymbol)
    (q₀ : ι → QuatBelief) (rem : ℕ) (i : ι) :
    bp4RecordedHistory update hardDec q₀ (rem + 1) i =
      hardDec (update q₀ i) :: bp4RecordedHistory update hardDec (update q₀) rem i := by rfl

/-- The recorded hard-decision history over `T` steps has length `T` at every qubit. -/
theorem bp4RecordedHistory_length {ι : Type*}
    (update : (ι → QuatBelief) → (ι → QuatBelief)) (hardDec : QuatBelief → PauliSymbol)
    (q₀ : ι → QuatBelief) (T : ℕ) (i : ι) :
    (bp4RecordedHistory update hardDec q₀ T i).length = T := by
  induction T generalizing q₀ with
  | zero => rfl
  | succ rem ih => simp [ih]

private theorem bp4Loop_success_syndrome {ι ρ : Type*} [DecidableEq (ρ → ZMod 2)]
    (syn : (ι ⊕ ι → ZMod 2) → (ρ → ZMod 2)) (s : ρ → ZMod 2)
    (update : (ι → QuatBelief) → (ι → QuatBelief)) (hardDec : QuatBelief → PauliSymbol) :
    ∀ (rem : ℕ) (q : ι → QuatBelief) (st : ι → PauliSymbol × ℤ) (eHat : ι ⊕ ι → ZMod 2),
      bp4Loop syn s update hardDec rem q st = .success eHat → syn eHat = s
  | 0, _, _, _, hres => by cases hres
  | rem + 1, _, _, eHat, hres => by
    simp only [bp4Loop] at hres
    split_ifs at hres with hsyn
    · cases hres; exact hsyn
    · exact bp4Loop_success_syndrome syn s update hardDec rem _ _ eHat hres

/-- Whenever `bp4Run` succeeds with estimate `eHat`, `eHat` matches the syndrome `s`. -/
theorem bp4Run_success_syndrome {ι ρ : Type*} [DecidableEq (ρ → ZMod 2)]
    (syn : (ι ⊕ ι → ZMod 2) → (ρ → ZMod 2)) (s : ρ → ZMod 2) (T : ℕ)
    (update : (ι → QuatBelief) → (ι → QuatBelief)) (hardDec : QuatBelief → PauliSymbol)
    {eHat : ι ⊕ ι → ZMod 2} (hres : bp4Run syn s T update hardDec = .success eHat) :
    syn eHat = s :=
  bp4Loop_success_syndrome syn s update hardDec T _ _ eHat hres

private theorem bp4Loop_failure_foldl {ι ρ : Type*} [DecidableEq (ρ → ZMod 2)]
    (syn : (ι ⊕ ι → ZMod 2) → (ρ → ZMod 2)) (s : ρ → ZMod 2)
    (update : (ι → QuatBelief) → (ι → QuatBelief)) (hardDec : QuatBelief → PauliSymbol) :
    ∀ (rem : ℕ) (q₀ : ι → QuatBelief) (st₀ : ι → PauliSymbol × ℤ)
      (q : ι → QuatBelief) (η : ι → ℤ) (h : ι → PauliSymbol),
      bp4Loop syn s update hardDec rem q₀ st₀ = .failure q η h →
      ∀ i, (h i, η i) =
        (bp4RecordedHistory update hardDec q₀ rem i).foldl bp4UpdateQubit (st₀ i)
  | 0, _, _, _, _, _, hres, _ => by cases hres; rfl
  | rem + 1, q₀, st₀, q, η, h, hres, i => by
    simp only [bp4Loop] at hres
    by_cases hsyn :
        syn (pauliVecToBinary
          (fun j ↦ (bp4UpdateQubit (st₀ j) (hardDec (update q₀ j))).1)) = s
    · simp only [hsyn, ↓reduceIte] at hres; cases hres
    · simp only [hsyn, ↓reduceIte] at hres
      simpa [bp4RecordedHistory, List.foldl_cons] using
        bp4Loop_failure_foldl syn s update hardDec rem (update q₀)
          (fun j ↦ bp4UpdateQubit (st₀ j) (hardDec (update q₀ j))) q η h hres i

/-- Whenever `bp4Run` terminates with failure, every qubit's returned `(h i, η i)` pair
equals `bp4TrackHistory` applied to its length-`T` recorded hard-decision history. -/
theorem bp4Run_failure_eta_eq_track {ι ρ : Type*} [DecidableEq (ρ → ZMod 2)]
    (syn : (ι ⊕ ι → ZMod 2) → (ρ → ZMod 2)) (s : ρ → ZMod 2) (T : ℕ)
    (update : (ι → QuatBelief) → (ι → QuatBelief)) (hardDec : QuatBelief → PauliSymbol)
    {q : ι → QuatBelief} {η : ι → ℤ} {h : ι → PauliSymbol}
    (hres : bp4Run syn s T update hardDec = .failure q η h) (i : ι) :
    (h i, η i) =
      bp4TrackHistory (bp4RecordedHistory update hardDec (fun _ _ ↦ 0) T i) :=
  bp4Loop_failure_foldl syn s update hardDec T (fun _ _ ↦ 0) (fun _ ↦ (.I, 1))
    q η h hres i

/-! ### 5. Reliability Orders and Alternative Belief Metrics -/

/-- Qubit index underlying a binary error coordinate in $\iota \oplus \iota$. -/
def coordQubit {ι : Type*} : ι ⊕ ι → ι := Sum.elim id id

theorem coordQubit_def {ι : Type*} : (coordQubit : ι ⊕ ι → ι) = Sum.elim id id := by rfl
@[simp] theorem coordQubit_inl {ι : Type*} (i : ι) : coordQubit (Sum.inl i) = i := by rfl
@[simp] theorem coordQubit_inr {ι : Type*} (i : ι) : coordQubit (Sum.inr i) = i := by rfl

/-- Reliability order: coordinate `c₁` is at least as reliable as `c₂` iff
$\eta(c_1) > \eta(c_2)$, or $\eta(c_1) = \eta(c_2)$ and $\phi(c_1) \ge \phi(c_2)$. -/
def MoreReliable {ι : Type*} (η : ι → ℤ) (q : ι → QuatBelief) (c₁ c₂ : ι ⊕ ι) : Prop :=
  η (coordQubit c₂) < η (coordQubit c₁) ∨
    (η (coordQubit c₁) = η (coordQubit c₂) ∧ softReliability q c₂ ≤ softReliability q c₁)

theorem moreReliable_iff {ι : Type*} (η : ι → ℤ) (q : ι → QuatBelief) (c₁ c₂ : ι ⊕ ι) :
    MoreReliable η q c₁ c₂ ↔
      η (coordQubit c₂) < η (coordQubit c₁) ∨
        (η (coordQubit c₁) = η (coordQubit c₂) ∧
          softReliability q c₂ ≤ softReliability q c₁) := by rfl

/-- `MoreReliable` is reflexive. -/
theorem moreReliable_refl {ι : Type*} (η : ι → ℤ) (q : ι → QuatBelief) (c : ι ⊕ ι) :
    MoreReliable η q c c := Or.inr ⟨rfl, le_rfl⟩

/-- `MoreReliable` is transitive. -/
theorem moreReliable_trans {ι : Type*} (η : ι → ℤ) (q : ι → QuatBelief) {c₁ c₂ c₃ : ι ⊕ ι}
    (h₁₂ : MoreReliable η q c₁ c₂) (h₂₃ : MoreReliable η q c₂ c₃) :
    MoreReliable η q c₁ c₃ := by
  rcases h₁₂ with hlt₁ | ⟨heq₁, hle₁⟩
  · rcases h₂₃ with hlt₂ | ⟨heq₂, _⟩
    · exact Or.inl (lt_trans hlt₂ hlt₁)
    · exact Or.inl (heq₂ ▸ hlt₁)
  · rcases h₂₃ with hlt₂ | ⟨heq₂, hle₂⟩
    · exact Or.inl (heq₁.symm ▸ hlt₂)
    · exact Or.inr ⟨heq₁.trans heq₂, le_trans hle₂ hle₁⟩

/-- `MoreReliable` is total on binary error coordinates. -/
theorem moreReliable_total {ι : Type*} (η : ι → ℤ) (q : ι → QuatBelief) (c₁ c₂ : ι ⊕ ι) :
    MoreReliable η q c₁ c₂ ∨ MoreReliable η q c₂ c₁ := by
  rcases lt_trichotomy (η (coordQubit c₁)) (η (coordQubit c₂)) with hlt | heq | hgt
  · exact Or.inr (Or.inl hlt)
  · rcases le_total (softReliability q c₂) (softReliability q c₁) with hle | hle
    · exact Or.inl (Or.inr ⟨heq, hle⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hle⟩)
  · exact Or.inl (Or.inl hgt)

/-- Existence of an ascending reliability sorting bijection
$\pi : \mathrm{Fin}(2|\iota|) \simeq \iota \oplus \iota$ (least reliable first, most
reliable last). -/
theorem exists_reliability_sort {ι : Type*} [Fintype ι] (η : ι → ℤ) (q : ι → QuatBelief) :
    ∃ π : Fin (Fintype.card (ι ⊕ ι)) ≃ ι ⊕ ι,
      ∀ a b : Fin (Fintype.card (ι ⊕ ι)), a ≤ b → MoreReliable η q (π b) (π a) := by
  classical
  let e : Fin (Fintype.card (ι ⊕ ι)) ≃ ι ⊕ ι := (Fintype.equivFin (ι ⊕ ι)).symm
  let key : Fin (Fintype.card (ι ⊕ ι)) → ℤ ×ₗ ℝ :=
    fun k ↦ toLex (η (coordQubit (e k)), softReliability q (e k))
  let σ : Equiv.Perm (Fin (Fintype.card (ι ⊕ ι))) := Tuple.sort key
  refine ⟨σ.trans e, fun a b hab ↦ ?_⟩
  have hmono : key (σ a) ≤ key (σ b) := Tuple.monotone_sort key hab
  rw [Prod.Lex.le_iff] at hmono
  simpa [MoreReliable, key, Equiv.trans_apply] using
    hmono.imp id (fun ⟨heq, hle⟩ ↦ ⟨heq.symm, hle⟩)

/-- Marginal reliability order: coordinate `c₁` is at least as reliable as `c₂` in the
marginal distribution iff $\phi(c_1) \ge \phi(c_2)$. -/
def MoreReliableMarginal {ι : Type*} (q : ι → QuatBelief) (c₁ c₂ : ι ⊕ ι) : Prop :=
  softReliability q c₂ ≤ softReliability q c₁

theorem moreReliableMarginal_iff {ι : Type*} (q : ι → QuatBelief) (c₁ c₂ : ι ⊕ ι) :
    MoreReliableMarginal q c₁ c₂ ↔ softReliability q c₂ ≤ softReliability q c₁ := by rfl

/-- `MoreReliableMarginal` is reflexive. -/
theorem moreReliableMarginal_refl {ι : Type*} (q : ι → QuatBelief) (c : ι ⊕ ι) :
    MoreReliableMarginal q c c := le_rfl

/-- `MoreReliableMarginal` is transitive. -/
theorem moreReliableMarginal_trans {ι : Type*} (q : ι → QuatBelief) {c₁ c₂ c₃ : ι ⊕ ι}
    (h₁₂ : MoreReliableMarginal q c₁ c₂) (h₂₃ : MoreReliableMarginal q c₂ c₃) :
    MoreReliableMarginal q c₁ c₃ := le_trans h₂₃ h₁₂

/-- `MoreReliableMarginal` is total on binary error coordinates. -/
theorem moreReliableMarginal_total {ι : Type*} (q : ι → QuatBelief) (c₁ c₂ : ι ⊕ ι) :
    MoreReliableMarginal q c₁ c₂ ∨ MoreReliableMarginal q c₂ c₁ :=
  le_total (softReliability q c₂) (softReliability q c₁)

/-- Existence of an ascending marginal-reliability sorting bijection
$\pi : \mathrm{Fin}(2|\iota|) \simeq \iota \oplus \iota$. -/
theorem exists_marginal_sort {ι : Type*} [Fintype ι] (q : ι → QuatBelief) :
    ∃ π : Fin (Fintype.card (ι ⊕ ι)) ≃ ι ⊕ ι,
      ∀ a b : Fin (Fintype.card (ι ⊕ ι)), a ≤ b → MoreReliableMarginal q (π b) (π a) := by
  classical
  let e : Fin (Fintype.card (ι ⊕ ι)) ≃ ι ⊕ ι := (Fintype.equivFin (ι ⊕ ι)).symm
  let key : Fin (Fintype.card (ι ⊕ ι)) → ℝ := fun k ↦ softReliability q (e k)
  let σ : Equiv.Perm (Fin (Fintype.card (ι ⊕ ι))) := Tuple.sort key
  exact ⟨σ.trans e, fun _ _ hab ↦ Tuple.monotone_sort key hab⟩

/-- Quaternary entropy $H_4(q) = -\sum_{M \in \{I, X, Y, Z\}} q^M \ln(q^M)$
(using Lean's natural logarithm with $0 \ln 0 = 0$). -/
noncomputable def quatEntropy (q : QuatBelief) : ℝ :=
  -(q .I * Real.log (q .I) + q .X * Real.log (q .X) +
    q .Y * Real.log (q .Y) + q .Z * Real.log (q .Z))

theorem quatEntropy_def (q : QuatBelief) :
    quatEntropy q =
      -(q .I * Real.log (q .I) + q .X * Real.log (q .X) +
        q .Y * Real.log (q .Y) + q .Z * Real.log (q .Z)) := by rfl

private theorem mul_log_nonpos_of_mem_unit {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    x * Real.log x ≤ 0 := by
  rcases eq_or_lt_of_le h0 with rfl | _
  · simp
  · exact mul_nonpos_of_nonneg_of_nonpos h0 (Real.log_nonpos h0 h1)

private theorem neg_mul_log_le_mul_log_four {x : ℝ} (h0 : 0 ≤ x) :
    -(x * Real.log x) ≤ x * Real.log 4 + (1 / 4 - x) := by
  rcases eq_or_lt_of_le h0 with rfl | hpos
  · norm_num
  · have hlog : Real.log (1 / (4 * x)) ≤ 1 / (4 * x) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hpos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog h0
    have hcancel : x * ((4 * x)⁻¹ - 1) = 1 / 4 - x := by field_simp [hpos.ne']
    linarith

/-- The quaternary entropy of any probability distribution is nonnegative. -/
theorem quatEntropy_nonneg {q : QuatBelief} (hq : IsQuatProbDist q) :
    0 ≤ quatEntropy q := by
  rw [quatEntropy_def]
  have hI := mul_log_nonpos_of_mem_unit (hq.1 .I) (hq.apply_le_one .I)
  have hX := mul_log_nonpos_of_mem_unit (hq.1 .X) (hq.apply_le_one .X)
  have hY := mul_log_nonpos_of_mem_unit (hq.1 .Y) (hq.apply_le_one .Y)
  have hZ := mul_log_nonpos_of_mem_unit (hq.1 .Z) (hq.apply_le_one .Z)
  linarith

/-- The quaternary entropy of any probability distribution is bounded above by $\ln 4$. -/
theorem quatEntropy_le_log_four {q : QuatBelief} (hq : IsQuatProbDist q) :
    quatEntropy q ≤ Real.log 4 := by
  rw [quatEntropy_def]
  have hI := neg_mul_log_le_mul_log_four (hq.1 .I)
  have hX := neg_mul_log_le_mul_log_four (hq.1 .X)
  have hY := neg_mul_log_le_mul_log_four (hq.1 .Y)
  have hZ := neg_mul_log_le_mul_log_four (hq.1 .Z)
  have hsumLog : (q .I + q .X + q .Y + q .Z) * Real.log 4 = Real.log 4 := by
    rw [hq.2, one_mul]
  linarith [hq.2]

/-- Maximum-probability belief metric $\max(q) = \max_{M \in \{I, X, Y, Z\}} q^M$. -/
def quatMax (q : QuatBelief) : ℝ :=
  max (max (q .I) (q .X)) (max (q .Y) (q .Z))

theorem quatMax_def (q : QuatBelief) :
    quatMax q = max (max (q .I) (q .X)) (max (q .Y) (q .Z)) := by rfl

/-- Any quaternary probability distribution has maximum entry at least $1/4$. -/
theorem quarter_le_quatMax {q : QuatBelief} (hq : IsQuatProbDist q) :
    (1 : ℝ) / 4 ≤ quatMax q := by
  rw [quatMax_def]
  have hI : q .I ≤ max (max (q .I) (q .X)) (max (q .Y) (q .Z)) :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hX : q .X ≤ max (max (q .I) (q .X)) (max (q .Y) (q .Z)) :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hY : q .Y ≤ max (max (q .I) (q .X)) (max (q .Y) (q .Z)) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hZ : q .Z ≤ max (max (q .I) (q .X)) (max (q .Y) (q .Z)) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  linarith [hq.2]

/-- Any quaternary probability distribution has maximum entry at most $1$. -/
theorem quatMax_le_one {q : QuatBelief} (hq : IsQuatProbDist q) :
    quatMax q ≤ 1 := by
  rw [quatMax_def]
  exact max_le (max_le (hq.apply_le_one .I) (hq.apply_le_one .X))
    (max_le (hq.apply_le_one .Y) (hq.apply_le_one .Z))

/-- The maximum quaternary belief entry is bounded above by the $X$-soft reliability. -/
theorem quatMax_le_softReliabilityX {q : QuatBelief} (hq : IsQuatProbDist q) :
    quatMax q ≤ softReliabilityX q := by
  rw [quatMax_def, softReliabilityX_def]
  exact max_le
    (max_le (le_trans (le_add_of_nonneg_right (hq.1 .Z)) (le_max_right _ _))
      (le_trans (le_add_of_nonneg_right (hq.1 .Y)) (le_max_left _ _)))
    (max_le (le_trans (le_add_of_nonneg_left (hq.1 .X)) (le_max_left _ _))
      (le_trans (le_add_of_nonneg_left (hq.1 .I)) (le_max_right _ _)))

/-- The maximum quaternary belief entry is bounded above by the $Z$-soft reliability. -/
theorem quatMax_le_softReliabilityZ {q : QuatBelief} (hq : IsQuatProbDist q) :
    quatMax q ≤ softReliabilityZ q := by
  rw [quatMax_def, softReliabilityZ_def]
  exact max_le
    (max_le (le_trans (le_add_of_nonneg_right (hq.1 .X)) (le_max_right _ _))
      (le_trans (le_add_of_nonneg_left (hq.1 .I)) (le_max_right _ _)))
    (max_le (le_trans (le_add_of_nonneg_left (hq.1 .Z)) (le_max_left _ _))
      (le_trans (le_add_of_nonneg_right (hq.1 .Y)) (le_max_left _ _)))

/-- Maximum-a-posteriori hard-decision rule selecting a single-qubit Pauli symbol in
$\{I, X, Y, Z\}$ attaining `quatMax q` (with ties broken in canonical order $I, X, Y, Z$). -/
noncomputable def quatHardDecision (q : QuatBelief) : PauliSymbol :=
  if q .I = quatMax q then .I
  else if q .X = quatMax q then .X
  else if q .Y = quatMax q then .Y
  else .Z

theorem quatHardDecision_def (q : QuatBelief) :
    quatHardDecision q =
      if q .I = quatMax q then .I
      else if q .X = quatMax q then .X
      else if q .Y = quatMax q then .Y
      else .Z := by rfl

private theorem quatMax_eq_or (q : QuatBelief) :
    quatMax q = q .I ∨ quatMax q = q .X ∨ quatMax q = q .Y ∨ quatMax q = q .Z := by
  rw [quatMax_def]
  rcases max_choice (max (q .I) (q .X)) (max (q .Y) (q .Z)) with h1 | h2
  · rw [h1]
    rcases max_choice (q .I) (q .X) with hI | hX
    · exact Or.inl hI
    · exact Or.inr (Or.inl hX)
  · rw [h2]
    rcases max_choice (q .Y) (q .Z) with hY | hZ
    · exact Or.inr (Or.inr (Or.inl hY))
    · exact Or.inr (Or.inr (Or.inr hZ))

/-- Evaluating `q` at `quatHardDecision q` always achieves the maximum belief `quatMax q`. -/
theorem quatHardDecision_apply_eq_quatMax (q : QuatBelief) :
    q (quatHardDecision q) = quatMax q := by
  rw [quatHardDecision_def]
  split_ifs with hI hX hY
  · exact hI
  · exact hX
  · exact hY
  · rcases quatMax_eq_or q with h | h | h | h
    · exact absurd h.symm hI
    · exact absurd h.symm hX
    · exact absurd h.symm hY
    · exact h.symm

/-- Every single-qubit Pauli belief entry is bounded above by the belief at
`quatHardDecision q`. -/
theorem le_quatHardDecision (q : QuatBelief) (p : PauliSymbol) :
    q p ≤ q (quatHardDecision q) := by
  rw [quatHardDecision_apply_eq_quatMax q, quatMax_def]
  cases p with
  | I => exact le_trans (le_max_left _ _) (le_max_left _ _)
  | X => exact le_trans (le_max_right _ _) (le_max_left _ _)
  | Y => exact le_trans (le_max_left _ _) (le_max_right _ _)
  | Z => exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- Under a constant belief vector, the hard-decision rule selects `.I`. -/
@[simp] theorem quatHardDecision_const (c : ℝ) :
    quatHardDecision (fun _ ↦ c) = .I := by
  rw [quatHardDecision_def, quatMax_def]
  simp

/-- For depolarizing error rate $\varepsilon < 3/4$, the hard decision on `depolarizingInit ε`
is the identity Pauli symbol `.I`. -/
theorem quatHardDecision_depolarizingInit {ε : ℝ} (hε : ε < 3 / 4) :
    quatHardDecision (depolarizingInit ε) = .I := by
  rw [quatHardDecision_def]
  have hle : ε / 3 ≤ 1 - ε := by linarith
  have hmax : quatMax (depolarizingInit ε) = 1 - ε := by
    simp [quatMax_def, hle]
  exact ite_eq_left_iff.mpr fun hne ↦ absurd (by simp [hmax]) hne

/-- Qubit-level entropy reliability order: qubit `i` is at least as reliable as qubit `j`
under the quaternary entropy metric iff $H_4(q_i) \le H_4(q_j)$. -/
def MoreReliableEntropy {ι : Type*} (q : ι → QuatBelief) (i j : ι) : Prop :=
  quatEntropy (q i) ≤ quatEntropy (q j)

theorem moreReliableEntropy_iff {ι : Type*} (q : ι → QuatBelief) (i j : ι) :
    MoreReliableEntropy q i j ↔ quatEntropy (q i) ≤ quatEntropy (q j) := by rfl

/-- `MoreReliableEntropy` is reflexive. -/
theorem moreReliableEntropy_refl {ι : Type*} (q : ι → QuatBelief) (i : ι) :
    MoreReliableEntropy q i i := le_rfl

/-- `MoreReliableEntropy` is transitive. -/
theorem moreReliableEntropy_trans {ι : Type*} (q : ι → QuatBelief) {i j k : ι}
    (hij : MoreReliableEntropy q i j) (hjk : MoreReliableEntropy q j k) :
    MoreReliableEntropy q i k := le_trans hij hjk

/-- `MoreReliableEntropy` is total on qubits. -/
theorem moreReliableEntropy_total {ι : Type*} (q : ι → QuatBelief) (i j : ι) :
    MoreReliableEntropy q i j ∨ MoreReliableEntropy q j i :=
  le_total (quatEntropy (q i)) (quatEntropy (q j))

/-- Existence of an ascending entropy-reliability qubit sorting bijection
$\sigma : \mathrm{Fin}(|\iota|) \simeq \iota$ (highest entropy / least reliable first,
lowest entropy / most reliable last). -/
theorem exists_entropy_qubit_sort {ι : Type*} [Fintype ι] (q : ι → QuatBelief) :
    ∃ σ : Fin (Fintype.card ι) ≃ ι,
      ∀ a b : Fin (Fintype.card ι), a ≤ b → MoreReliableEntropy q (σ b) (σ a) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let key : Fin (Fintype.card ι) → ℝ := fun k ↦ -quatEntropy (q (e k))
  let τ : Equiv.Perm (Fin (Fintype.card ι)) := Tuple.sort key
  refine ⟨τ.trans e, fun a b hab ↦ ?_⟩
  have hmono : key (τ a) ≤ key (τ b) := Tuple.monotone_sort key hab
  exact neg_le_neg_iff.mp hmono

/-- Qubit-level maximum-belief reliability order: qubit `i` is at least as reliable as
qubit `j` under the maximum-probability metric iff $\max(q_i) \ge \max(q_j)$. -/
def MoreReliableMax {ι : Type*} (q : ι → QuatBelief) (i j : ι) : Prop :=
  quatMax (q j) ≤ quatMax (q i)

theorem moreReliableMax_iff {ι : Type*} (q : ι → QuatBelief) (i j : ι) :
    MoreReliableMax q i j ↔ quatMax (q j) ≤ quatMax (q i) := by rfl

/-- `MoreReliableMax` is reflexive. -/
theorem moreReliableMax_refl {ι : Type*} (q : ι → QuatBelief) (i : ι) :
    MoreReliableMax q i i := le_rfl

/-- `MoreReliableMax` is transitive. -/
theorem moreReliableMax_trans {ι : Type*} (q : ι → QuatBelief) {i j k : ι}
    (hij : MoreReliableMax q i j) (hjk : MoreReliableMax q j k) :
    MoreReliableMax q i k := le_trans hjk hij

/-- `MoreReliableMax` is total on qubits. -/
theorem moreReliableMax_total {ι : Type*} (q : ι → QuatBelief) (i j : ι) :
    MoreReliableMax q i j ∨ MoreReliableMax q j i :=
  le_total (quatMax (q j)) (quatMax (q i))

/-- Existence of an ascending maximum-belief qubit sorting bijection
$\sigma : \mathrm{Fin}(|\iota|) \simeq \iota$ (smallest maximum belief / least reliable first,
largest maximum belief / most reliable last). -/
theorem exists_max_qubit_sort {ι : Type*} [Fintype ι] (q : ι → QuatBelief) :
    ∃ σ : Fin (Fintype.card ι) ≃ ι,
      ∀ a b : Fin (Fintype.card ι), a ≤ b → MoreReliableMax q (σ b) (σ a) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let key : Fin (Fintype.card ι) → ℝ := fun k ↦ quatMax (q (e k))
  let τ : Equiv.Perm (Fin (Fintype.card ι)) := Tuple.sort key
  exact ⟨τ.trans e, fun _ _ hab ↦ Tuple.monotone_sort key hab⟩

/-- Sorting a Pauli hard-decision vector in the Pauli basis by a qubit equivalence `σ` and
converting to binary via `pauliVecToBinary` agrees with permuting the binary vector by
`Sum.map σ σ`. -/
theorem pauliVecToBinary_comp_equiv {ι κ : Type*} (σ : κ ≃ ι) (h : ι → PauliSymbol) :
    pauliVecToBinary (h ∘ σ) = pauliVecToBinary h ∘ Sum.map σ σ := by
  funext c
  cases c <;> rfl

/-! ### 6. Highly Reliable Error Coordinates -/

/-- Highly reliable error coordinate predicate: an error bit `c` is highly reliable at
threshold $\theta$ after $T$ BP iterations iff its hard-decision reliability equals $T$
or $T + 1$ and its soft reliability satisfies $\phi(c) \ge \theta$. -/
def IsHighlyReliable {ι : Type*} (T : ℕ) (θ : ℝ) (η : ι → ℤ) (q : ι → QuatBelief)
    (c : ι ⊕ ι) : Prop :=
  (η (coordQubit c) = (T : ℤ) ∨ η (coordQubit c) = (T : ℤ) + 1) ∧
    θ ≤ softReliability q c

theorem isHighlyReliable_iff {ι : Type*} (T : ℕ) (θ : ℝ) (η : ι → ℤ)
    (q : ι → QuatBelief) (c : ι ⊕ ι) :
    IsHighlyReliable T θ η q c ↔
      (η (coordQubit c) = (T : ℤ) ∨ η (coordQubit c) = (T : ℤ) + 1) ∧
        θ ≤ softReliability q c := by rfl

/-- Characterization of highly reliable error coordinates under the online BP tracker:
for a history of length $T \ge 1$, a coordinate is highly reliable iff its qubit's
hard-decision trajectory is constant across all $T$ iterations and its soft reliability
is at least $\theta$. -/
theorem isHighlyReliable_of_bp4TrackHistory_iff {ι : Type*}
    {T : ℕ} (hT : 1 ≤ T) (θ : ℝ)
    (hist : ι → List PauliSymbol) (hlen : ∀ i, (hist i).length = T)
    (η : ι → ℤ) (hη : ∀ i, η i = (bp4TrackHistory (hist i)).2)
    (q : ι → QuatBelief) (c : ι ⊕ ι) :
    IsHighlyReliable T θ η q c ↔
      (∃ p, ∀ x ∈ hist (coordQubit c), x = p) ∧ θ ≤ softReliability q c := by
  rw [isHighlyReliable_iff, hη (coordQubit c)]
  have hi_len : (hist (coordQubit c)).length = T := hlen (coordQubit c)
  have hne : hist (coordQubit c) ≠ [] := by
    intro hemp; rw [hemp, List.length_nil] at hi_len; omega
  rw [← hi_len, bp4TrackHistory_snd_eq_length_iff _ hne, bp4TrackHistory_snd_eq_succ_iff]
  constructor
  · rintro ⟨⟨p, _, hall⟩ | hall, hsoft⟩
    · exact ⟨⟨p, hall⟩, hsoft⟩
    · exact ⟨⟨.I, hall⟩, hsoft⟩
  · rintro ⟨⟨p, hall⟩, hsoft⟩
    by_cases hp : p = .I
    · subst hp; exact ⟨Or.inr hall, hsoft⟩
    · exact ⟨Or.inl ⟨p, hp, hall⟩, hsoft⟩

end Papers.arxiv_2412_21118
