module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxime Flin, Parth Mittal, "$(\Delta + 1)$
   Vertex Coloring in $O(n)$ Communication", arXiv:2404.19081, https://arxiv.org/abs/2404.19081.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Distributional
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Probability.PMF.Uniform
public import Papers.arxiv_2404_19081.Defs
import CslibFrontier.Computability.Communication.Rectangle
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Communication Lower Bound for $(\Delta + 1)$-Coloring

This module formalizes Section 5 (`main.tex:1378-1466`) of Flin and Mittal (`arXiv:2404.19081`):
the $\Omega(n)$ lower bound for transmitting a random $n$-bit string (Proposition 5.2), the
4-vertex degree-2 bit-encoding gadget (`fig:reduction`, `main.tex:1413-1465`), and the matching
$\Omega(n)$ communication lower bounds for randomized (public- and private-coin) and
non-deterministic $(\Delta + 1)$-coloring protocols (Theorem 5.1).

This module also provides unconditional non-degenerate joint-hypothesis non-vacuity witnesses for
`ValidGraphPartition`, `IsKSlackIntInstance`, and `NondetProtocol`.

## Main definitions

* `Papers.arxiv_2404_19081.gadgetGraph`: the 4-vertex degree-2 gadget graphs $H_0, H_1$
  encoding a single bit (`fig:reduction`, `main.tex:1413-1465`).
* `Papers.arxiv_2404_19081.reductionGraph`: the $n$-vertex degree-2 graph encoding a
  `BitString (n / 4)` using `n / 4` vertex-disjoint copies of `gadgetGraph`.
* `Papers.arxiv_2404_19081.decodeBitOfColoring`,
  `Papers.arxiv_2404_19081.decodeStringOfColoring`: Bob's decoder recovering the input bit
  string from any proper 3-coloring of `reductionGraph`.

## Main results

* `Papers.arxiv_2404_19081.prop_send_rand_string`: Proposition 5.2 (`prop:send-rand-string`,
  `main.tex:1395-1400`), showing that any deterministic protocol recovering a uniform $n$-bit
  string with probability at least $1/2$ has depth at least $n - 1$.
* `Papers.arxiv_2404_19081.thm_lower_bound_publicCoin`: Theorem 5.1 (`thm:lower-bound`,
  `main.tex:1382-1385`), $\Omega(n)$ public-coin randomized lower bound for constant-error
  $(\Delta + 1)$-coloring at $\Delta = 2$.
* `Papers.arxiv_2404_19081.thm_lower_bound_privateCoin`: $\Omega(n)$ private-coin lower bound.
* `Papers.arxiv_2404_19081.thm_lower_bound_nondet`: $\ge n / 4$ non-deterministic lower bound
  (`main.tex:1391-1393`).
-/

public section

namespace Papers.arxiv_2404_19081

open Cslib Cslib.Communication Cslib.Probability Finset
open scoped BigOperators

/-! ### Proposition 5.2: Transmitting a Uniformly Random String (`prop:send-rand-string`) -/

/-- General leaf-counting lower bound for recovering a uniformly random `n`-bit string with
distributional error at most `ε` (`main.tex:1395-1400`): any deterministic protocol `p` with a
post-processing decoder `decode : Z → BitString n` achieving error at most `ε` against the uniform
distribution on `BitString n` (with fixed Bob input `y₀`) satisfies
`(1 - ε) * 2 ^ n ≤ 2 ^ p.depth`. -/
theorem send_rand_string_card_bound {n : ℕ} {Y Z : Type*} (y₀ : Y)
    (p : Protocol (BitString n) Y Z) (decode : Z → BitString n) {ε : ℝ}
    (herr : p.distributionalError ((PMF.uniformOfFintype (BitString n)).map fun x => (x, y₀))
      (fun x _ z => decode z = x) ≤ ε) :
    (1 - ε) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ p.depth := by
  classical
  let μX : PMF (BitString n) := PMF.uniformOfFintype (BitString n)
  let ν : PMF (BitString n × Y) := μX.map fun x => (x, y₀)
  let good : Finset (BitString n) := univ.filter fun x => decode (p.run x y₀) = x
  let bad : Finset (BitString n) := univ.filter fun x => decode (p.run x y₀) ≠ x
  have hbad_prob : p.distributionalError ν (fun x _ z => decode z = x) =
      (bad.card : ℝ) / (2 : ℝ) ^ n := by
    rw [Protocol.distributionalError, Cslib.Probability.PMF.errorProb,
      PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hpre : ((fun x : BitString n => (x, y₀)) ⁻¹'
        {q : BitString n × Y | ¬decode (p.run q.1 q.2) = q.1}) =
        {x : BitString n | decode (p.run x y₀) ≠ x} := rfl
    rw [hpre]
    simp only [μX, PMF.uniformOfFintype_apply, BitString.card, ENNReal.toReal_inv,
      Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_pow, ENNReal.toReal_ofNat, Set.mem_ofPred_eq]
    rw [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hsplit : good.card + bad.card = 2 ^ n := by
    have hunion : good ∪ bad = univ := by
      ext x; simp only [good, bad, mem_union, mem_filter, mem_univ, true_and, iff_true]; tauto
    have hdisj : Disjoint good bad := by
      rw [disjoint_left]; intro x hx1 hx2
      exact (mem_filter.mp hx2).2 (mem_filter.mp hx1).2
    rw [← card_union_of_disjoint hdisj, hunion, card_univ, BitString.card]
  have hgood_le_leaf : good.card ≤ p.leafCount := by
    have hinj : Function.Injective (fun x : good => p.leaf x.1 y₀) := by
      intro x₁ x₂ hleaf
      dsimp only at hleaf
      have hrun : p.run x₁.1 y₀ = p.run x₂.1 y₀ := by
        rw [p.run_eq_leafOutput_leaf, p.run_eq_leafOutput_leaf, hleaf]
      have hx1 : decode (p.run x₁.1 y₀) = x₁.1 := (mem_filter.mp x₁.2).2
      have hx2 : decode (p.run x₂.1 y₀) = x₂.1 := (mem_filter.mp x₂.2).2
      exact Subtype.ext (by rw [← hx1, hrun, hx2])
    have h := Fintype.card_le_of_injective _ hinj
    simpa only [Fintype.card_coe, Fintype.card_fin] using h
  have hgood_le_pow : (good.card : ℝ) ≤ (2 : ℝ) ^ p.depth := by
    exact_mod_cast hgood_le_leaf.trans p.leafCount_le_two_pow_depth
  have hgood_ge : (1 - ε) * (2 : ℝ) ^ n ≤ (good.card : ℝ) := by
    rw [hbad_prob, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)] at herr
    have hcast : (good.card : ℝ) + (bad.card : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hsplit
    linarith
  exact hgood_ge.trans hgood_le_pow

/-- **Proposition 5.2 (`prop:send-rand-string`, `main.tex:1395-1400`)**: if Alice holds a uniformly
random string $x \in \{0, 1\}^n$ and Bob recovers $x$ with probability at least $1/2$ (error at
most $1/2$), any deterministic protocol must communicate at least $n - 1$ bits. -/
theorem prop_send_rand_string {n : ℕ} {Y : Type*} (y₀ : Y)
    (p : Protocol (BitString n) Y (BitString n))
    (herr : p.distributionalError ((PMF.uniformOfFintype (BitString n)).map fun x => (x, y₀))
      (fun x _ z => z = x) ≤ 1 / 2) :
    n - 1 ≤ p.depth := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h := send_rand_string_card_bound y₀ p id herr
  have hpow : (2 : ℝ) ^ (n - 1) ≤ (2 : ℝ) ^ p.depth := by
    have h1 : (1 - (1 / 2 : ℝ)) * (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
      ring
    linarith
  have hpowN : 2 ^ (n - 1) ≤ 2 ^ p.depth := by exact_mod_cast hpow
  exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp hpowN

/-! ### The 4-Vertex Degree-2 Bit-Encoding Gadget (`fig:reduction`, `main.tex:1413-1465`) -/

/-- Adjacency relation for the 4-vertex bit-encoding gadget $H_b$ (`fig:reduction`,
`main.tex:1452-1456`): edges `{0, 2}` and `{1, 3}` are always present; `{0, 1}` and `{2, 3}`
are present when `b = false`; `{0, 3}` and `{1, 2}` are present when `b = true`. -/
private def gadgetAdj (b : Bool) (u v : Fin 4) : Prop :=
  (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
  (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
  (b = false ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))) ∨
  (b = true ∧ ((u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)))

private instance (b : Bool) : DecidableRel (gadgetAdj b) := by
  intro u v; unfold gadgetAdj; infer_instance

/-- The 4-vertex degree-2 gadget graph $H_b$ on `Fin 4` (`fig:reduction`, `main.tex:1413-1465`). -/
def gadgetGraph (b : Bool) : SimpleGraph (Fin 4) where
  Adj := gadgetAdj b
  symm := ⟨by
    intro u v h
    fin_cases u <;> fin_cases v <;> cases b <;> revert h <;> decide⟩
  loopless := ⟨by
    intro u h
    fin_cases u <;> cases b <;> revert h <;> decide⟩

/-- Every vertex in `gadgetGraph b` has degree exactly `2`. -/
theorem gadgetGraph_degree_eq_two (b : Bool) (v : Fin 4) :
    vertexDegree (gadgetGraph b) v = 2 := by
  classical
  rw [vertexDegree_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hmem (u : Fin 4) : u ∈ (gadgetGraph b).neighborFinset v ↔ gadgetAdj b v u :=
    SimpleGraph.mem_neighborFinset _ _ _
  have hcard (s : Finset (Fin 4)) (hs : ∀ u, u ∈ s ↔ gadgetAdj b v u) (h2 : s.card = 2) :
      ((gadgetGraph b).neighborFinset v).card = 2 := by
    have heq : (gadgetGraph b).neighborFinset v = s := by ext u; rw [hmem, hs]
    rw [heq, h2]
  cases b <;> fin_cases v
  · exact hcard {1, 2} (fun u => by fin_cases u <;> simp [gadgetAdj]) (by decide)
  · exact hcard {0, 3} (fun u => by fin_cases u <;> simp [gadgetAdj]) (by decide)
  · exact hcard {0, 3} (fun u => by fin_cases u <;> simp [gadgetAdj]) (by decide)
  · exact hcard {1, 2} (fun u => by fin_cases u <;> simp [gadgetAdj]) (by decide)
  · exact hcard {2, 3} (fun u => by fin_cases u <;> simp [gadgetAdj]) (by decide)
  · exact hcard {2, 3} (fun u => by fin_cases u <;> simp [gadgetAdj]) (by decide)
  · exact hcard {0, 1} (fun u => by fin_cases u <;> simp [gadgetAdj]) (by decide)
  · exact hcard {0, 1} (fun u => by fin_cases u <;> simp [gadgetAdj]) (by decide)

/-- Bob's 1-bit decoder from a 3-coloring of `gadgetGraph b`: returns `true` iff `c 0 ≠ c 3` and
`c 1 ≠ c 2` (`main.tex:1457-1464`). -/
def decodeBitOfColoring (c : Fin 4 → Fin 3) : Bool :=
  decide (c 0 ≠ c 3 ∧ c 1 ≠ c 2)

/-- **Gadget soundness (`main.tex:1457-1464`)**: for every proper 3-coloring `c` of
`gadgetGraph b`, `decodeBitOfColoring c = b`. -/
theorem decodeBitOfColoring_eq (b : Bool) (c : Fin 4 → Fin 3)
    (hc : IsProperColoring (gadgetGraph b) c) :
    decodeBitOfColoring c = b := by
  cases b
  · rw [decodeBitOfColoring, decide_eq_false_iff_not]
    intro ⟨h03, h12⟩
    have h01 : c 0 ≠ c 1 := hc.adj (by change gadgetAdj false 0 1; decide)
    have h02 : c 0 ≠ c 2 := hc.adj (by change gadgetAdj false 0 2; decide)
    have h13 : c 1 ≠ c 3 := hc.adj (by change gadgetAdj false 1 3; decide)
    have h23 : c 2 ≠ c 3 := hc.adj (by change gadgetAdj false 2 3; decide)
    omega
  · rw [decodeBitOfColoring, decide_eq_true_eq]
    exact ⟨hc.adj (by change gadgetAdj true 0 3; decide),
      hc.adj (by change gadgetAdj true 1 2; decide)⟩

/-- Embed `n / 4` vertex-disjoint copies of `gadgetGraph (x i)` into `Fin n` (leaving any
remainder vertices `≥ 4 * (n / 4)` isolated; `main.tex:1438-1445`). -/
def reductionGraph (n : ℕ) (x : BitString (n / 4)) : SimpleGraph (Fin n) where
  Adj u v :=
    ∃ (h : u.1 / 4 < n / 4), u.1 / 4 = v.1 / 4 ∧
      (gadgetGraph (x ⟨u.1 / 4, h⟩)).Adj ⟨u.1 % 4, Nat.mod_lt _ (by norm_num)⟩
        ⟨v.1 % 4, Nat.mod_lt _ (by norm_num)⟩
  symm := ⟨by
    intro u v ⟨hu, heq, hadj⟩
    refine ⟨heq ▸ hu, heq.symm, ?_⟩
    have hidx : (⟨v.1 / 4, heq ▸ hu⟩ : Fin (n / 4)) = ⟨u.1 / 4, hu⟩ := Fin.ext heq.symm
    rw [hidx]
    exact (gadgetGraph _).symm.symm _ _ hadj⟩
  loopless := ⟨by
    intro u ⟨hu, _, hadj⟩
    exact (gadgetGraph _).loopless.irrefl _ hadj⟩

/-- Every `reductionGraph n x` paired with the empty graph `⊥` for Bob is a valid degree-2
edge-partitioned input (`main.tex:1389-1391`). -/
theorem reductionGraph_validPartition (n : ℕ) (x : BitString (n / 4)) :
    ValidGraphPartition 2 (reductionGraph n x) ⊥ := by
  classical
  refine ValidGraphPartition.mk disjoint_bot_right fun v => ?_
  rw [sup_bot_eq, vertexDegree_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hv : v.1 / 4 < n / 4
  · let b := x ⟨v.1 / 4, hv⟩
    let r : Fin 4 := ⟨v.1 % 4, Nat.mod_lt _ (by norm_num)⟩
    have hcard_le : ((reductionGraph n x).neighborFinset v).card ≤
        ((gadgetGraph b).neighborFinset r).card := by
      refine card_le_card_of_injOn (fun u => ⟨u.1 % 4, Nat.mod_lt _ (by norm_num)⟩)
        (fun u hu => ?_) (fun u₁ hu₁ u₂ hu₂ hmod => ?_)
      · have hadj : (reductionGraph n x).Adj v u :=
          (SimpleGraph.mem_neighborFinset _ _ _).mp hu
        obtain ⟨hv', hdiv, hg⟩ := hadj
        exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hg
      · have h1 : (reductionGraph n x).Adj v u₁ :=
          (SimpleGraph.mem_neighborFinset _ _ _).mp hu₁
        have h2 : (reductionGraph n x).Adj v u₂ :=
          (SimpleGraph.mem_neighborFinset _ _ _).mp hu₂
        have hmod' : u₁.1 % 4 = u₂.1 % 4 := congrArg Fin.val hmod
        have hdiv1 : v.1 / 4 = u₁.1 / 4 := h1.choose_spec.1
        have hdiv2 : v.1 / 4 = u₂.1 / 4 := h2.choose_spec.1
        exact Fin.ext (by omega)
    have hdeg2 : ((gadgetGraph b).neighborFinset r).card = 2 := by
      have := gadgetGraph_degree_eq_two b r
      rw [vertexDegree_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree] at this
      exact this
    omega
  · have hempty : (reductionGraph n x).neighborFinset v = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro u hu
      have hadj : (reductionGraph n x).Adj v u := (SimpleGraph.mem_neighborFinset _ _ _).mp hu
      exact hv hadj.choose
    rw [hempty, card_empty]
    exact Nat.zero_le 2

/-- Bob's decoder recovering `x : BitString (n / 4)` from a 3-coloring `c : Fin n → Fin 3` of
`reductionGraph n x` (`main.tex:1446-1464`). -/
def decodeStringOfColoring (n : ℕ) (c : Fin n → Fin 3) : BitString (n / 4) :=
  fun i => decodeBitOfColoring fun r : Fin 4 =>
    c ⟨4 * i.1 + r.1, by have := i.2; have := r.2; omega⟩

/-- Any proper 3-coloring of `reductionGraph n x` uniquely decodes to `x`. -/
theorem decodeStringOfColoring_eq (n : ℕ) (x : BitString (n / 4)) (c : Fin n → Fin 3)
    (hc : IsProperColoring (reductionGraph n x) c) :
    decodeStringOfColoring n c = x := by
  funext i
  refine decodeBitOfColoring_eq (x i) _ (IsProperColoring.mk fun r₁ r₂ hadj => ?_)
  let u₁ : Fin n := ⟨4 * i.1 + r₁.1, by have := i.2; have := r₁.2; omega⟩
  let u₂ : Fin n := ⟨4 * i.1 + r₂.1, by have := i.2; have := r₂.2; omega⟩
  have h1div : u₁.1 / 4 = i.1 := by change (4 * i.1 + r₁.1) / 4 = i.1; have := r₁.2; omega
  have h2div : u₂.1 / 4 = i.1 := by change (4 * i.1 + r₂.1) / 4 = i.1; have := r₂.2; omega
  have h1mod : u₁.1 % 4 = r₁.1 := by change (4 * i.1 + r₁.1) % 4 = r₁.1; have := r₁.2; omega
  have h2mod : u₂.1 % 4 = r₂.1 := by change (4 * i.1 + r₂.1) % 4 = r₂.1; have := r₂.2; omega
  have hu1 : (4 * i.1 + r₁.1) / 4 < n / 4 := by rw [h1div]; exact i.2
  refine hc.adj ⟨hu1, h1div.trans h2div.symm, ?_⟩
  have hidx : (⟨(4 * i.1 + r₁.1) / 4, hu1⟩ : Fin (n / 4)) = i := Fin.ext h1div
  have hr1 : (⟨(4 * i.1 + r₁.1) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = r₁ := Fin.ext h1mod
  have hr2 : (⟨(4 * i.1 + r₂.1) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = r₂ := Fin.ext h2mod
  simpa only [hidx, hr1, hr2] using hadj

/-! ### Theorem 5.1: $\Omega(n)$ Randomized and Non-Deterministic Lower Bounds -/

/-- **Theorem 5.1 (`thm:lower-bound`, `main.tex:1382-1385`)** in general constant-error form:
any public-coin protocol solving $(\Delta + 1)$-coloring (at $\Delta = 2$) on $n$-vertex graphs
with error at most $\varepsilon < 1$ and worst-case depth $d$ satisfies
$(1 - \varepsilon) \cdot 2^{\lfloor n / 4 \rfloor} \le 2^d$. -/
theorem thm_lower_bound_publicCoin_pow (n : ℕ) {ε : ℝ}
    {μ : PublicCoin (SimpleGraph (Fin n)) (SimpleGraph (Fin n)) (Fin n → Fin 3)}
    (hμ : μ.Solves ε (ColoringRel n 2) Set.univ Set.univ)
    {d : ℕ} (hd : μ.depth ≤ d) :
    (1 - ε) * (2 : ℝ) ^ (n / 4) ≤ (2 : ℝ) ^ d := by
  let ν : PMF (SimpleGraph (Fin n) × SimpleGraph (Fin n)) :=
    (PMF.uniformOfFintype (BitString (n / 4))).map fun x => (reductionGraph n x, ⊥)
  obtain ⟨p, hp_supp, hp_err⟩ := hμ.exists_distributionalError_le ν (fun _ _ => ⟨trivial, trivial⟩)
  have hp_depth : p.depth ≤ d := by
    have := (PublicCoin.depth_le_depth hp_supp).trans hd
    exact_mod_cast this
  let p' : Protocol (BitString (n / 4)) Unit (Fin n → Fin 3) :=
    p.comap (reductionGraph n) (fun _ => ⊥)
  have herr' : p'.distributionalError
      ((PMF.uniformOfFintype (BitString (n / 4))).map fun x => (x, ()))
      (fun x _ c => decodeStringOfColoring n c = x) ≤ ε := by
    refine le_trans ?_ hp_err
    rw [Protocol.distributionalError, Protocol.distributionalError,
      Cslib.Probability.PMF.errorProb, Cslib.Probability.PMF.errorProb,
      PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    refine Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun x hx => ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, p', Protocol.run_comap] at hx ⊢
    intro hrel
    have hprop : IsProperColoring (reductionGraph n x) (p.run (reductionGraph n x) ⊥) := by
      simpa only [sup_bot_eq] using hrel.proper (reductionGraph_validPartition n x)
    exact hx (decodeStringOfColoring_eq n x _ hprop)
  have hbound := send_rand_string_card_bound () p' (decodeStringOfColoring n) herr'
  rw [Protocol.depth_comap] at hbound
  exact hbound.trans (by exact_mod_cast Nat.pow_le_pow_right Nat.two_pos hp_depth)

/-- **Theorem 5.1 (`thm:lower-bound`, `main.tex:1382-1385`)** for public-coin protocols with error
$\varepsilon \le 1/2$ (including $\varepsilon = 1/3$): the public-coin communication complexity of
$(\Delta + 1)$-coloring on $n$-vertex graphs (at $\Delta = 2$) is at least
$\lfloor n / 4 \rfloor - 1$. -/
theorem thm_lower_bound_publicCoin (n : ℕ) {ε : ℝ} (hε : ε ≤ 1 / 2) :
    ((n / 4 - 1 : ℕ) : ℕ∞) ≤ PublicCoin.ecomplexity ε (ColoringRel n 2) Set.univ Set.univ := by
  rw [PublicCoin.le_ecomplexity_iff]
  intro μ hμ
  cases hd : μ.depth using ENat.recTopCoe with
  | top => exact le_top
  | coe d =>
    have h := thm_lower_bound_publicCoin_pow n (hμ.mono hε subset_rfl subset_rfl) hd.le
    rcases Nat.eq_zero_or_pos (n / 4) with h0 | hpos
    · rw [h0]; simp
    · have hpow : (2 : ℝ) ^ (n / 4 - 1) ≤ (2 : ℝ) ^ d := by
        have h1 : (1 - (1 / 2 : ℝ)) * (2 : ℝ) ^ (n / 4) = (2 : ℝ) ^ (n / 4 - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
          ring
        linarith
      have hpowN : 2 ^ (n / 4 - 1) ≤ 2 ^ d := by exact_mod_cast hpow
      exact_mod_cast (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp hpowN

/-- **Theorem 5.1 (`thm:lower-bound`)** for private-coin protocols: private-coin complexity is at
least public-coin complexity, hence at least $\lfloor n / 4 \rfloor - 1$. -/
theorem thm_lower_bound_privateCoin (n : ℕ) {ε : ℝ} (hε : ε ≤ 1 / 2) :
    ((n / 4 - 1 : ℕ) : ℕ∞) ≤ PrivateCoin.ecomplexity ε (ColoringRel n 2) Set.univ Set.univ :=
  (thm_lower_bound_publicCoin n hε).trans PublicCoin.ecomplexity_le_privateCoin

/-- **Non-deterministic lower bound (`main.tex:1391-1393`)**: because Alice holds all edges in the
reduction, any non-deterministic protocol of cost `k` solving $(\Delta + 1)$-coloring on $n$-vertex
graphs (at $\Delta = 2$) satisfies `n / 4 ≤ k`. -/
theorem thm_lower_bound_nondet (n k : ℕ)
    (P : NondetProtocol k (SimpleGraph (Fin n)) (SimpleGraph (Fin n)) (Fin n → Fin 3))
    (hP : P.Solves (ValidGraphPartition 2) (ColoringRel n 2)) :
    n / 4 ≤ k := by
  have hex : ∀ x : BitString (n / 4), ∃ w : BitString k,
      P.acceptA (reductionGraph n x) w = true ∧ P.acceptB ⊥ w = true :=
    fun x => hP.complete (reductionGraph_validPartition n x)
  choose witness hwA hwB using hex
  have hinj : Function.Injective witness := by
    intro x₁ x₂ hEq
    have hrel₁ := (hP.sound (reductionGraph_validPartition n x₁) (hwA x₁) (hwB x₁)).proper
      (reductionGraph_validPartition n x₁)
    have hrel₂ := (hP.sound (reductionGraph_validPartition n x₂) (hwA x₂) (hwB x₂)).proper
      (reductionGraph_validPartition n x₂)
    rw [sup_bot_eq] at hrel₁ hrel₂
    have hd₁ := decodeStringOfColoring_eq n x₁ _ hrel₁
    have hd₂ := decodeStringOfColoring_eq n x₂ _ hrel₂
    rw [hEq] at hd₁
    exact hd₁.symm.trans hd₂
  have hcard := Fintype.card_le_of_injective witness hinj
  rw [BitString.card, BitString.card] at hcard
  exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp hcard

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Concrete non-degenerate edge-partitioned witness for `ValidGraphPartition`: the 4-vertex
complete graph $K_4$ ($\Delta = 3$) partitioned into two non-empty edge-disjoint spanning subgraphs
(a 4-cycle $H_0$ for Alice and its complementary matching for Bob). -/
theorem nonvacuity_validGraphPartition :
    ∃ G_A G_B : SimpleGraph (Fin 4),
      G_A ≠ ⊥ ∧ G_B ≠ ⊥ ∧ ValidGraphPartition 3 G_A G_B := by
  let G_A : SimpleGraph (Fin 4) := gadgetGraph false
  let G_B : SimpleGraph (Fin 4) :=
    { Adj := fun u v => (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
      symm := ⟨by intro u v h; fin_cases u <;> fin_cases v <;> revert h <;> decide⟩
      loopless := ⟨by intro u h; fin_cases u <;> revert h <;> decide⟩ }
  refine ⟨G_A, G_B, ?_, ?_, ValidGraphPartition.mk ?_ ?_⟩
  · intro hbot
    have h01 : G_A.Adj 0 1 := by change gadgetAdj false 0 1; decide
    rw [hbot] at h01
    exact h01
  · intro hbot
    have h03 : G_B.Adj 0 3 := Or.inl ⟨rfl, rfl⟩
    rw [hbot] at h03
    exact h03
  · rw [disjoint_iff_inf_le]
    intro u v ⟨hA, hB⟩
    change gadgetAdj false u v at hA
    change (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) at hB
    fin_cases u <;> fin_cases v <;> simp_all [gadgetAdj]
  · intro v
    classical
    rw [vertexDegree_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hle : ((G_A ⊔ G_B).neighborFinset v).card ≤ (univ.erase v).card :=
      card_le_card fun u hu => mem_erase.mpr
        ⟨((SimpleGraph.mem_neighborFinset _ _ _).mp hu).ne', mem_univ u⟩
    simpa using hle

/-- Concrete non-degenerate witness for `IsKSlackIntInstance` with `m = 6`, `k = 2`, non-empty
sets `X = {0, 1}` and `Y = {1, 2}` satisfying `|X| + |Y| + k = 6 ≤ 6`. -/
theorem nonvacuity_isKSlackIntInstance :
    ∃ (X Y : Finset (Fin 6)), X.Nonempty ∧ Y.Nonempty ∧ IsKSlackIntInstance 6 2 X Y := by
  refine ⟨{0, 1}, {1, 2}, by decide, by decide, IsKSlackIntInstance.mk (by decide) (by decide)⟩

end Papers.arxiv_2404_19081
