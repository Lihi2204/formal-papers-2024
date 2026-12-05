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

public import CslibFrontier.Computability.Communication.Operations
public import CslibFrontier.Computability.Communication.Randomized
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ENat.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Core Definitions for $(\Delta + 1)$ Vertex Coloring in $O(n)$ Communication

This module establishes the shared mathematical definitions for our formalization of
Maxime Flin and Parth Mittal, *$(\Delta + 1)$ Vertex Coloring in $O(n)$ Communication*
(`arXiv:2404.19081`), Section 2 (`main.tex:679-704`), Section 3 (`main.tex:776-785`),
and Section 4 (`main.tex:957-964`).

## Main definitions

* `Papers.arxiv_2404_19081.IsProperColoring`: proper $q$-coloring predicate on a `SimpleGraph`,
  bridged directly to Mathlib's `SimpleGraph.Coloring`.
* `Papers.arxiv_2404_19081.vertexDegree`, `Papers.arxiv_2404_19081.ValidGraphPartition`,
  `Papers.arxiv_2404_19081.ValidGraphOverlap`, `Papers.arxiv_2404_19081.ColoringRel`:
  two-party edge-partitioned (and overlapping) bounded-degree graph inputs and the
  $(\Delta + 1)$-coloring search relation.
* `Papers.arxiv_2404_19081.IsKSlackIntInstance`, `Papers.arxiv_2404_19081.KSlackIntRel`:
  the $k$-Slack-Int communication problem (`prob:set-int`, `main.tex:957-964`).
* `Papers.arxiv_2404_19081.bitsSent`, `Papers.arxiv_2404_19081.expectedBitsSent`,
  `Papers.arxiv_2404_19081.ZeroErrorSolves`, `Papers.arxiv_2404_19081.truncateProtocol`:
  per-input communication cost, expected communication cost, zero-error correctness, and
  budget-based truncation on `Cslib.Communication.Protocol` and `Cslib.Communication.PublicCoin`.
* `Papers.arxiv_2404_19081.NondetProtocol`: non-deterministic search-problem communication
  protocols matching Section 3 (`main.tex:779-785`).
* `Papers.arxiv_2404_19081.predDegree`, `Papers.arxiv_2404_19081.availSlack`:
  predecessor degree $d_v^\pi$ and color-availability lower bound $k_v^\pi = \Delta + 1 - d_v^\pi$.
-/

public section

namespace Papers.arxiv_2404_19081

open Cslib Cslib.Communication
open scoped ENNReal

/-! ### Graph Coloring and Input Partitions -/

/-- A function `c : V → Fin q` is a proper `q`-coloring of `G` when adjacent vertices receive
distinct colors (`main.tex:686-690`). -/
def IsProperColoring {V : Type*} {q : ℕ} (G : SimpleGraph V) (c : V → Fin q) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v

/-- Characterization of `IsProperColoring`. -/
theorem isProperColoring_iff {V : Type*} {q : ℕ} {G : SimpleGraph V} {c : V → Fin q} :
    IsProperColoring G c ↔ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v := Iff.rfl

/-- Constructor for `IsProperColoring`. -/
theorem IsProperColoring.mk {V : Type*} {q : ℕ} {G : SimpleGraph V} {c : V → Fin q}
    (h : ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v) : IsProperColoring G c := h

/-- Adjacent vertices have distinct colors under a proper coloring. -/
theorem IsProperColoring.adj {V : Type*} {q : ℕ} {G : SimpleGraph V} {c : V → Fin q}
    (hc : IsProperColoring G c) {u v : V} (hadj : G.Adj u v) : c u ≠ c v := hc hadj

/-- A proper coloring of `G_A ⊔ G_B` restricts to `G_A` and `G_B`. -/
theorem IsProperColoring.of_le {V : Type*} {q : ℕ} {G H : SimpleGraph V} {c : V → Fin q}
    (hle : G ≤ H) (hc : IsProperColoring H c) : IsProperColoring G c :=
  fun _ _ hadj => hc (hle hadj)

/-- A coloring proper on both `G_A` and `G_B` is proper on `G_A ⊔ G_B`. -/
theorem IsProperColoring.sup {V : Type*} {q : ℕ} {G_A G_B : SimpleGraph V} {c : V → Fin q}
    (hA : IsProperColoring G_A c) (hB : IsProperColoring G_B c) :
    IsProperColoring (G_A ⊔ G_B) c :=
  fun _ _ hadj => hadj.elim (fun h => hA h) (fun h => hB h)

/-- Convert a proper coloring predicate into Mathlib's `SimpleGraph.Coloring`. -/
def IsProperColoring.toColoring {V : Type*} {q : ℕ} {G : SimpleGraph V} {c : V → Fin q}
    (hc : IsProperColoring G c) : G.Coloring (Fin q) :=
  SimpleGraph.Coloring.mk c fun h => hc h

/-- Every Mathlib `SimpleGraph.Coloring` yields a proper coloring function. -/
theorem SimpleGraph.Coloring.isProperColoring {V : Type*} {q : ℕ} {G : SimpleGraph V}
    (C : G.Coloring (Fin q)) : IsProperColoring G C :=
  fun _ _ h => C.valid h

/-- Canonical bijection between Mathlib's `G.Coloring (Fin q)` and `{c // IsProperColoring G c}`. -/
def coloringEquivSubtype {V : Type*} {q : ℕ} (G : SimpleGraph V) :
    G.Coloring (Fin q) ≃ {c : V → Fin q // IsProperColoring G c} where
  toFun C := ⟨C, fun _ _ h => C.valid h⟩
  invFun c := c.2.toColoring
  left_inv C := by ext v; rfl
  right_inv c := by ext v; rfl

/-- The degree of a vertex `v` in a graph on `Fin n`, defined without requiring a `DecidableRel`
instance on `G.Adj`. -/
noncomputable def vertexDegree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  Nat.card (G.neighborSet v)

/-- `vertexDegree G v` agrees with Mathlib's `G.degree v` whenever adjacency is decidable. -/
theorem vertexDegree_eq_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : vertexDegree G v = G.degree v := by
  rw [vertexDegree, ← G.card_neighborFinset_eq_degree, Nat.card_eq_fintype_card]
  have hcongr : (G.neighborSet v : Type) ≃ (G.neighborFinset v : Type) :=
    { toFun := fun ⟨u, hu⟩ => ⟨u, by simpa [SimpleGraph.mem_neighborSet] using hu⟩
      invFun := fun ⟨u, hu⟩ => ⟨u, by simpa [SimpleGraph.mem_neighborSet] using hu⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Fintype.card_congr hcongr, Fintype.card_coe]

/-- A valid edge-partitioned input to two-party $(\Delta + 1)$-coloring: Alice holds `G_A` and Bob
holds `G_B` with disjoint edge sets and combined maximum degree at most `Δ` (`main.tex:693-698`). -/
def ValidGraphPartition {n : ℕ} (Δ : ℕ) (G_A G_B : SimpleGraph (Fin n)) : Prop :=
  Disjoint G_A G_B ∧ ∀ v : Fin n, vertexDegree (G_A ⊔ G_B) v ≤ Δ

/-- Constructor for `ValidGraphPartition`. -/
theorem ValidGraphPartition.mk {n Δ : ℕ} {G_A G_B : SimpleGraph (Fin n)}
    (hdisj : Disjoint G_A G_B) (hdeg : ∀ v : Fin n, vertexDegree (G_A ⊔ G_B) v ≤ Δ) :
    ValidGraphPartition Δ G_A G_B := ⟨hdisj, hdeg⟩

/-- Edge-disjointness of a valid graph partition. -/
theorem ValidGraphPartition.disjoint {n Δ : ℕ} {G_A G_B : SimpleGraph (Fin n)}
    (h : ValidGraphPartition Δ G_A G_B) : Disjoint G_A G_B := h.1

/-- Degree bound of a valid graph partition. -/
theorem ValidGraphPartition.degree_le {n Δ : ℕ} {G_A G_B : SimpleGraph (Fin n)}
    (h : ValidGraphPartition Δ G_A G_B) (v : Fin n) : vertexDegree (G_A ⊔ G_B) v ≤ Δ := h.2 v

/-- A relaxed two-party input where Alice's and Bob's edge sets may overlap, used in Algorithm 1
and Remark 4.2 (`rem:non-disj`, `main.tex:937-940`). -/
def ValidGraphOverlap {n : ℕ} (Δ : ℕ) (G_A G_B : SimpleGraph (Fin n)) : Prop :=
  ∀ v : Fin n, vertexDegree (G_A ⊔ G_B) v ≤ Δ

/-- Constructor for `ValidGraphOverlap`. -/
theorem ValidGraphOverlap.mk {n Δ : ℕ} {G_A G_B : SimpleGraph (Fin n)}
    (hdeg : ∀ v : Fin n, vertexDegree (G_A ⊔ G_B) v ≤ Δ) :
    ValidGraphOverlap Δ G_A G_B := hdeg

/-- Degree bound of a valid overlapping graph input. -/
theorem ValidGraphOverlap.degree_le {n Δ : ℕ} {G_A G_B : SimpleGraph (Fin n)}
    (h : ValidGraphOverlap Δ G_A G_B) (v : Fin n) : vertexDegree (G_A ⊔ G_B) v ≤ Δ := h v

/-- Every edge-partitioned input is in particular an overlapping input. -/
theorem ValidGraphPartition.toOverlap {n Δ : ℕ} {G_A G_B : SimpleGraph (Fin n)}
    (h : ValidGraphPartition Δ G_A G_B) : ValidGraphOverlap Δ G_A G_B :=
  h.2

/-- The $(\Delta + 1)$-coloring search relation on partitioned `n`-vertex graphs of maximum degree
at most `Δ`. -/
def ColoringRel (n Δ : ℕ) (G_A G_B : SimpleGraph (Fin n)) (c : Fin n → Fin (Δ + 1)) : Prop :=
  ValidGraphPartition Δ G_A G_B → IsProperColoring (G_A ⊔ G_B) c

/-- Constructor for `ColoringRel`. -/
theorem ColoringRel.mk {n Δ : ℕ} {G_A G_B : SimpleGraph (Fin n)} {c : Fin n → Fin (Δ + 1)}
    (h : ValidGraphPartition Δ G_A G_B → IsProperColoring (G_A ⊔ G_B) c) :
    ColoringRel n Δ G_A G_B c := h

/-- Eliminator for `ColoringRel`. -/
theorem ColoringRel.proper {n Δ : ℕ} {G_A G_B : SimpleGraph (Fin n)} {c : Fin n → Fin (Δ + 1)}
    (h : ColoringRel n Δ G_A G_B c) (hv : ValidGraphPartition Δ G_A G_B) :
    IsProperColoring (G_A ⊔ G_B) c := h hv

/-- The $(\Delta + 1)$-coloring search relation allowing overlapping edge sets `E_A, E_B`. -/
def ColoringRelOverlap (n Δ : ℕ) (G_A G_B : SimpleGraph (Fin n)) (c : Fin n → Fin (Δ + 1)) :
    Prop :=
  ValidGraphOverlap Δ G_A G_B → IsProperColoring (G_A ⊔ G_B) c

/-- Constructor for `ColoringRelOverlap`. -/
theorem ColoringRelOverlap.mk {n Δ : ℕ} {G_A G_B : SimpleGraph (Fin n)} {c : Fin n → Fin (Δ + 1)}
    (h : ValidGraphOverlap Δ G_A G_B → IsProperColoring (G_A ⊔ G_B) c) :
    ColoringRelOverlap n Δ G_A G_B c := h

/-- Eliminator for `ColoringRelOverlap`. -/
theorem ColoringRelOverlap.proper {n Δ : ℕ} {G_A G_B : SimpleGraph (Fin n)}
    {c : Fin n → Fin (Δ + 1)} (h : ColoringRelOverlap n Δ G_A G_B c)
    (hv : ValidGraphOverlap Δ G_A G_B) :
    IsProperColoring (G_A ⊔ G_B) c := h hv

/-- Solving `ColoringRelOverlap` implies solving `ColoringRel`. -/
theorem ColoringRelOverlap.toColoringRel {n Δ : ℕ} {G_A G_B : SimpleGraph (Fin n)}
    {c : Fin n → Fin (Δ + 1)} (h : ColoringRelOverlap n Δ G_A G_B c) :
    ColoringRel n Δ G_A G_B c :=
  fun hpart => h hpart.toOverlap

/-! ### The $k$-Slack-Int Problem (`prob:set-int`) -/

/-- Promise predicate for a $k$-Slack-Int instance (`prob:set-int`, `main.tex:957-964`):
`k ≥ 1` and `|X| + |Y| ≤ m - k`, written without natural subtraction as `|X| + |Y| + k ≤ m`. -/
def IsKSlackIntInstance (m k : ℕ) (X Y : Finset (Fin m)) : Prop :=
  1 ≤ k ∧ X.card + Y.card + k ≤ m

/-- Constructor for `IsKSlackIntInstance`. -/
theorem IsKSlackIntInstance.mk {m k : ℕ} {X Y : Finset (Fin m)}
    (hk : 1 ≤ k) (hcard : X.card + Y.card + k ≤ m) : IsKSlackIntInstance m k X Y :=
  ⟨hk, hcard⟩

/-- Lower bound `1 ≤ k` of a $k$-Slack-Int instance. -/
theorem IsKSlackIntInstance.one_le {m k : ℕ} {X Y : Finset (Fin m)}
    (h : IsKSlackIntInstance m k X Y) : 1 ≤ k := h.1

/-- Slack inequality `|X| + |Y| + k ≤ m` of a $k$-Slack-Int instance. -/
theorem IsKSlackIntInstance.card_add_add_le {m k : ℕ} {X Y : Finset (Fin m)}
    (h : IsKSlackIntInstance m k X Y) : X.card + Y.card + k ≤ m := h.2

/-- In a valid $k$-Slack-Int instance, `|X| + |Y| < m`. -/
theorem IsKSlackIntInstance.card_add_lt {m k : ℕ} {X Y : Finset (Fin m)}
    (h : IsKSlackIntInstance m k X Y) : X.card + Y.card < m := by
  obtain ⟨hk, hle⟩ := h
  omega

/-- The $k$-Slack-Int search relation: whenever `|X| + |Y| < m`, output an element of
`([m] \ X) ∩ ([m] \ Y)`. -/
def KSlackIntRel (m : ℕ) (X Y : Finset (Fin m)) (c : Fin m) : Prop :=
  X.card + Y.card < m → c ∉ X ∧ c ∉ Y

/-- Constructor for `KSlackIntRel`. -/
theorem KSlackIntRel.mk {m : ℕ} {X Y : Finset (Fin m)} {c : Fin m}
    (h : X.card + Y.card < m → c ∉ X ∧ c ∉ Y) : KSlackIntRel m X Y c := h

/-- Eliminator for `KSlackIntRel`. -/
theorem KSlackIntRel.mem_compl {m : ℕ} {X Y : Finset (Fin m)} {c : Fin m}
    (h : KSlackIntRel m X Y c) (hlt : X.card + Y.card < m) : c ∉ X ∧ c ∉ Y := h hlt

/-! ### Per-Input Communication Cost, Expected Cost, and Truncation -/

section ProtocolCost

variable {X Y Z Z' X' Y' : Type*}

/-- The exact number of bits transmitted by a deterministic protocol `p` along the execution path
for inputs `(x, y)`. -/
def bitsSent : Protocol X Y Z → X → Y → ℕ
  | .output _, _, _ => 0
  | .alice send p₀ p₁, x, y => 1 + cond (send x) (bitsSent p₁ x y) (bitsSent p₀ x y)
  | .bob send p₀ p₁, x, y => 1 + cond (send y) (bitsSent p₁ x y) (bitsSent p₀ x y)

@[simp] theorem bitsSent_output (z : Z) (x : X) (y : Y) :
    bitsSent (.output z : Protocol X Y Z) x y = 0 := by rfl

@[simp] theorem bitsSent_alice (send : X → Bool) (p₀ p₁ : Protocol X Y Z) (x : X) (y : Y) :
    bitsSent (.alice send p₀ p₁) x y =
      1 + cond (send x) (bitsSent p₁ x y) (bitsSent p₀ x y) := by rfl

@[simp] theorem bitsSent_bob (send : Y → Bool) (p₀ p₁ : Protocol X Y Z) (x : X) (y : Y) :
    bitsSent (.bob send p₀ p₁) x y =
      1 + cond (send y) (bitsSent p₁ x y) (bitsSent p₀ x y) := by rfl

/-- The number of bits sent on any input is at most the worst-case tree depth. -/
theorem bitsSent_le_depth (p : Protocol X Y Z) (x : X) (y : Y) :
    bitsSent p x y ≤ p.depth := by
  induction p with
  | output _ => simp
  | alice send p₀ p₁ ih₀ ih₁ =>
    cases h : send x <;>
      simp only [bitsSent_alice, Protocol.depth_alice, h, Bool.cond_false, Bool.cond_true]
    · exact (Nat.add_le_add_left (ih₀.trans (le_max_left _ _)) 1).trans_eq (Nat.add_comm _ _)
    · exact (Nat.add_le_add_left (ih₁.trans (le_max_right _ _)) 1).trans_eq (Nat.add_comm _ _)
  | bob send p₀ p₁ ih₀ ih₁ =>
    cases h : send y <;>
      simp only [bitsSent_bob, Protocol.depth_bob, h, Bool.cond_false, Bool.cond_true]
    · exact (Nat.add_le_add_left (ih₀.trans (le_max_left _ _)) 1).trans_eq (Nat.add_comm _ _)
    · exact (Nat.add_le_add_left (ih₁.trans (le_max_right _ _)) 1).trans_eq (Nat.add_comm _ _)

/-- Relabelling outputs does not change the number of bits sent. -/
@[simp] theorem bitsSent_map (g : Z → Z') (p : Protocol X Y Z) (x : X) (y : Y) :
    bitsSent (p.map g) x y = bitsSent p x y := by
  induction p with
  | output _ => rfl
  | alice send p₀ p₁ ih₀ ih₁ =>
    cases h : send x <;> simp [Protocol.map, h, ih₀, ih₁]
  | bob send p₀ p₁ ih₀ ih₁ =>
    cases h : send y <;> simp [Protocol.map, h, ih₀, ih₁]

/-- Precomposing inputs evaluates `bitsSent` on the transformed inputs. -/
@[simp] theorem bitsSent_comap (f : X' → X) (g : Y' → Y) (p : Protocol X Y Z) (x : X') (y : Y') :
    bitsSent (p.comap f g) x y = bitsSent p (f x) (g y) := by
  induction p with
  | output _ => rfl
  | alice send p₀ p₁ ih₀ ih₁ =>
    cases h : send (f x) <;> simp [Protocol.comap, h, ih₀, ih₁]
  | bob send p₀ p₁ ih₀ ih₁ =>
    cases h : send (g y) <;> simp [Protocol.comap, h, ih₀, ih₁]

/-- Swapping players evaluates `bitsSent` with swapped arguments. -/
@[simp] theorem bitsSent_swap (p : Protocol X Y Z) (x : X) (y : Y) :
    bitsSent p.swap y x = bitsSent p x y := by
  induction p with
  | output _ => rfl
  | alice send p₀ p₁ ih₀ ih₁ =>
    cases h : send x <;> simp [Protocol.swap, h, ih₀, ih₁]
  | bob send p₀ p₁ ih₀ ih₁ =>
    cases h : send y <;> simp [Protocol.swap, h, ih₀, ih₁]

/-- Sequencing two protocols adds their per-input bit counts. -/
@[simp] theorem bitsSent_bind (p : Protocol X Y Z) (q : Z → Protocol X Y Z') (x : X) (y : Y) :
    bitsSent (p.bind q) x y = bitsSent p x y + bitsSent (q (p.run x y)) x y := by
  induction p with
  | output _ => simp [Protocol.bind]
  | alice send p₀ p₁ ih₀ ih₁ =>
    cases h : send x <;> simp [Protocol.bind, h, ih₀, ih₁, Nat.add_assoc]
  | bob send p₀ p₁ ih₀ ih₁ =>
    cases h : send y <;> simp [Protocol.bind, h, ih₀, ih₁, Nat.add_assoc]

/-- Alice sending `n` bits adds exactly `n` to the per-input bit count. -/
@[simp] theorem bitsSent_aliceSend (n : ℕ) (msg : X → BitString n)
    (cont : BitString n → Protocol X Y Z) (x : X) (y : Y) :
    bitsSent (Protocol.aliceSend n msg cont) x y = n + bitsSent (cont (msg x)) x y := by
  induction n with
  | zero =>
    rw [Protocol.aliceSend, Subsingleton.elim (msg x) Fin.elim0, Nat.zero_add]
  | succ n ih =>
    simp only [Protocol.aliceSend, bitsSent_alice, ih]
    conv_rhs => rw [← Fin.cons_self_tail (msg x)]
    cases msg x 0 <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

/-- Bob sending `n` bits adds exactly `n` to the per-input bit count. -/
@[simp] theorem bitsSent_bobSend (n : ℕ) (msg : Y → BitString n)
    (cont : BitString n → Protocol X Y Z) (x : X) (y : Y) :
    bitsSent (Protocol.bobSend n msg cont) x y = n + bitsSent (cont (msg y)) x y := by
  simp [Protocol.bobSend]

/-- The expected number of bits sent by a public-coin protocol `μ` on inputs `(x, y)`, valued in
`ℝ≥0∞`. -/
noncomputable def expectedBitsSent (μ : PublicCoin X Y Z) (x : X) (y : Y) : ℝ≥0∞ :=
  ∑' p, μ p * (bitsSent p x y : ℝ≥0∞)

/-- Expected bits sent for a mapped discrete distribution `ν.map g` equals the `ν`-expectation of
`bitsSent (g ω) x y`. -/
theorem expectedBitsSent_map_pmf {Ω : Type*} (ν : PMF Ω) (g : Ω → Protocol X Y Z)
    (x : X) (y : Y) :
    expectedBitsSent (ν.map g) x y = ∑' ω, ν ω * (bitsSent (g ω) x y : ℝ≥0∞) := by
  classical
  simp only [expectedBitsSent, PMF.map_apply]
  have h1 : ∀ p, (∑' ω, if p = g ω then ν ω else 0) * (bitsSent p x y : ℝ≥0∞) =
      ∑' ω, (if p = g ω then ν ω * (bitsSent (g ω) x y : ℝ≥0∞) else 0) := by
    intro p
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun ω => ?_
    split_ifs with h
    · subst h; rfl
    · simp
  simp_rw [h1]
  rw [tsum_comm]
  refine tsum_congr fun ω => ?_
  rw [tsum_eq_single (g ω)]
  · simp
  · intro p hp
    simp [hp]

/-- Expected bits sent for a finite-type distribution `ν.map g` as a `Finset.sum`. -/
theorem expectedBitsSent_map_fintype {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    (g : Ω → Protocol X Y Z) (x : X) (y : Y) :
    expectedBitsSent (ν.map g) x y = ∑ ω, ν ω * (bitsSent (g ω) x y : ℝ≥0∞) := by
  rw [expectedBitsSent_map_pmf, tsum_fintype]

/-- Expected bits sent for a `PMF.bind` public-coin protocol equals the weighted average of
expected bits sent over the outer randomness. -/
theorem expectedBitsSent_bind_pmf {Ω : Type*} (ν : PMF Ω) (f : Ω → PublicCoin X Y Z)
    (x : X) (y : Y) :
    expectedBitsSent (ν.bind f) x y = ∑' ω, ν ω * expectedBitsSent (f ω) x y := by
  calc expectedBitsSent (ν.bind f) x y
      = ∑' p, (∑' ω, ν ω * f ω p) * (bitsSent p x y : ℝ≥0∞) := by
        simp only [expectedBitsSent, PMF.bind_apply]
    _ = ∑' p, ∑' ω, ν ω * (f ω p * (bitsSent p x y : ℝ≥0∞)) := by
        refine tsum_congr fun p => ?_
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun ω => mul_assoc _ _ _
    _ = ∑' ω, ∑' p, ν ω * (f ω p * (bitsSent p x y : ℝ≥0∞)) := tsum_comm
    _ = ∑' ω, ν ω * expectedBitsSent (f ω) x y :=
        tsum_congr fun _ => ENNReal.tsum_mul_left

/-- Markov's inequality for per-input communication cost of a public-coin protocol: for any
positive budget `B`, the probability that `bitsSent p x y > B` is at most
`expectedBitsSent μ x y / B`. -/
theorem markov_bitsSent_gt (μ : PublicCoin X Y Z) (x : X) (y : Y) {B : ℕ} (hB : 0 < B) :
    μ.toOuterMeasure {p | B < bitsSent p x y} ≤ expectedBitsSent μ x y / (B : ℝ≥0∞) := by
  classical
  have hBne : (B : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have hBtop : (B : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top B
  rw [ENNReal.le_div_iff_mul_le (Or.inl hBne) (Or.inl hBtop)]
  rw [PMF.toOuterMeasure_apply, expectedBitsSent, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun p => ?_
  by_cases hp : B < bitsSent p x y
  · rw [Set.indicator_of_mem hp]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hp.le) zero_le
  · rw [Set.indicator_of_notMem hp, zero_mul]
    exact zero_le

/-- A public-coin protocol solves a relation `R` with zero error if every deterministic protocol in
its support solves `R` on all inputs. -/
def ZeroErrorSolves (μ : PublicCoin X Y Z) (R : X → Y → Z → Prop) : Prop :=
  ∀ p ∈ μ.support, p.Solves R Set.univ Set.univ

/-- Constructor for `ZeroErrorSolves`. -/
theorem ZeroErrorSolves.mk {μ : PublicCoin X Y Z} {R : X → Y → Z → Prop}
    (h : ∀ p ∈ μ.support, p.Solves R Set.univ Set.univ) : ZeroErrorSolves μ R := h

/-- Eliminator for `ZeroErrorSolves`. -/
theorem ZeroErrorSolves.solves {μ : PublicCoin X Y Z} {R : X → Y → Z → Prop}
    (h : ZeroErrorSolves μ R) {p : Protocol X Y Z} (hp : p ∈ μ.support) :
    p.Solves R Set.univ Set.univ := h p hp

/-- Zero-error solving implies `Cslib.Communication.PublicCoin.Solves` with error `0`. -/
theorem ZeroErrorSolves.toPublicCoinSolves {μ : PublicCoin X Y Z} {R : X → Y → Z → Prop}
    (h : ZeroErrorSolves μ R) : μ.Solves 0 R Set.univ Set.univ := by
  intro x _ y _
  have hempty : μ.toOuterMeasure {p | ¬R x y (p.run x y)} = 0 := by
    rw [PMF.toOuterMeasure_apply_eq_zero_iff]
    refine Set.disjoint_left.mpr fun p hp hnot => hnot (h p hp x trivial y trivial)
  simp [PublicCoin.errorProb, Cslib.Probability.PMF.errorProb, hempty]

/-- Truncate a deterministic protocol at depth `B`: any branch exceeding `B` transmitted bits
terminates early and outputs `default`. -/
def truncateProtocol : ℕ → Z → Protocol X Y Z → Protocol X Y Z
  | _, _, .output z => .output z
  | 0, default, _ => .output default
  | B + 1, default, .alice send p₀ p₁ =>
      .alice send (truncateProtocol B default p₀) (truncateProtocol B default p₁)
  | B + 1, default, .bob send p₀ p₁ =>
      .bob send (truncateProtocol B default p₀) (truncateProtocol B default p₁)

/-- The worst-case depth of `truncateProtocol B default p` is at most `B`. -/
theorem depth_truncateProtocol_le (B : ℕ) (default : Z) (p : Protocol X Y Z) :
    (truncateProtocol B default p).depth ≤ B := by
  induction B generalizing p with
  | zero => cases p <;> simp [truncateProtocol]
  | succ B ih =>
    cases p with
    | output z => simp [truncateProtocol]
    | alice send p₀ p₁ =>
      simp only [truncateProtocol, Protocol.depth_alice]
      have h₀ := ih p₀
      have h₁ := ih p₁
      omega
    | bob send p₀ p₁ =>
      simp only [truncateProtocol, Protocol.depth_bob]
      have h₀ := ih p₀
      have h₁ := ih p₁
      omega

/-- Whenever `p` sends at most `B` bits on `(x, y)`, `truncateProtocol B default p` produces the
exact same output as `p`. -/
theorem run_truncateProtocol_of_bitsSent_le {B : ℕ} {default : Z} {p : Protocol X Y Z}
    {x : X} {y : Y} (h : bitsSent p x y ≤ B) :
    (truncateProtocol B default p).run x y = p.run x y := by
  induction B generalizing p with
  | zero =>
    cases p with
    | output z => rfl
    | alice send p₀ p₁ => simp [bitsSent] at h
    | bob send p₀ p₁ => simp [bitsSent] at h
  | succ B ih =>
    cases p with
    | output z => rfl
    | alice send p₀ p₁ =>
      cases hs : send x <;>
        simp only [truncateProtocol, Protocol.run_alice, hs, Bool.cond_false, Bool.cond_true]
      · refine ih ?_
        have h' : 1 + bitsSent p₀ x y ≤ B + 1 := by simpa [bitsSent, hs] using h
        omega
      · refine ih ?_
        have h' : 1 + bitsSent p₁ x y ≤ B + 1 := by simpa [bitsSent, hs] using h
        omega
    | bob send p₀ p₁ =>
      cases hs : send y <;>
        simp only [truncateProtocol, Protocol.run_bob, hs, Bool.cond_false, Bool.cond_true]
      · refine ih ?_
        have h' : 1 + bitsSent p₀ x y ≤ B + 1 := by simpa [bitsSent, hs] using h
        omega
      · refine ih ?_
        have h' : 1 + bitsSent p₁ x y ≤ B + 1 := by simpa [bitsSent, hs] using h
        omega

end ProtocolCost

/-! ### Non-Deterministic Search Protocols (`main.tex:779-785`) -/

/-- A non-deterministic communication protocol of cost `k` bits for a search problem
(`main.tex:779-785`): a prover sends a `k`-bit message `w : BitString k` encoding an output
`decode w`, and Alice and Bob independently decide whether to accept (`acceptA`, `acceptB`)
without communicating with each other. -/
@[ext]
structure NondetProtocol (k : ℕ) (X Y Z : Type*) where
  /-- Shared output decoded from the prover's `k`-bit witness. -/
  decode : BitString k → Z
  /-- Alice's acceptance predicate on her input and the prover's witness. -/
  acceptA : X → BitString k → Bool
  /-- Bob's acceptance predicate on his input and the prover's witness. -/
  acceptB : Y → BitString k → Bool

/-- A `NondetProtocol` solves a relation `R` on domain `D` when:
1. (Completeness) for every valid pair `(x, y)` with `D x y`, some witness `w` is accepted by
   both players; and
2. (Soundness) whenever both players accept `w` on `(x, y)` with `D x y`, `decode w` satisfies
   `R x y (decode w)` (equivalently, any invalid output is rejected by at least one player). -/
def NondetProtocol.Solves {k : ℕ} {X Y Z : Type*} (P : NondetProtocol k X Y Z)
    (D : X → Y → Prop) (R : X → Y → Z → Prop) : Prop :=
  (∀ x y, D x y → ∃ w : BitString k, P.acceptA x w = true ∧ P.acceptB y w = true) ∧
  (∀ x y w, D x y → P.acceptA x w = true → P.acceptB y w = true → R x y (P.decode w))

/-- Constructor for `NondetProtocol.Solves`. -/
theorem NondetProtocol.Solves.mk {k : ℕ} {X Y Z : Type*} {P : NondetProtocol k X Y Z}
    {D : X → Y → Prop} {R : X → Y → Z → Prop}
    (hcomp : ∀ x y, D x y → ∃ w : BitString k, P.acceptA x w = true ∧ P.acceptB y w = true)
    (hsound : ∀ x y w, D x y → P.acceptA x w = true → P.acceptB y w = true →
      R x y (P.decode w)) :
    P.Solves D R := ⟨hcomp, hsound⟩

/-- Completeness of a solving non-deterministic protocol. -/
theorem NondetProtocol.Solves.complete {k : ℕ} {X Y Z : Type*} {P : NondetProtocol k X Y Z}
    {D : X → Y → Prop} {R : X → Y → Z → Prop} (h : P.Solves D R) {x : X} {y : Y} (hxy : D x y) :
    ∃ w : BitString k, P.acceptA x w = true ∧ P.acceptB y w = true := h.1 x y hxy

/-- Soundness of a solving non-deterministic protocol. -/
theorem NondetProtocol.Solves.sound {k : ℕ} {X Y Z : Type*} {P : NondetProtocol k X Y Z}
    {D : X → Y → Prop} {R : X → Y → Z → Prop} (h : P.Solves D R) {x : X} {y : Y}
    {w : BitString k} (hxy : D x y) (hA : P.acceptA x w = true) (hB : P.acceptB y w = true) :
    R x y (P.decode w) := h.2 x y w hxy hA hB

/-! ### Permutation Predecessor Degree and Color Slack -/

/-- The predecessor degree $d_v^\pi$: the number of neighbors of `v` in `G` that precede `v` under
permutation `π` (`main.tex:817, 903`). -/
noncomputable def predDegree {n : ℕ} (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n))
    (v : Fin n) : ℕ :=
  Nat.card {u : Fin n // G.Adj v u ∧ π u < π v}

/-- `predDegree G π v` equals the `Finset` count `#{u ∈ G.neighborFinset v | π u < π v}`. -/
theorem predDegree_eq_card_filter {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (π : Equiv.Perm (Fin n)) (v : Fin n) :
    predDegree G π v = ((G.neighborFinset v).filter fun u => π u < π v).card := by
  rw [predDegree, Nat.card_eq_fintype_card, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun ⟨u, hu⟩ => ⟨u, by simp [SimpleGraph.mem_neighborFinset, hu.1, hu.2]⟩
      invFun := fun ⟨u, hu⟩ => ⟨u, by simpa [SimpleGraph.mem_neighborFinset] using hu⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- The predecessor degree is at most the vertex degree. -/
theorem predDegree_le_vertexDegree {n : ℕ} (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n))
    (v : Fin n) : predDegree G π v ≤ vertexDegree G v := by
  classical
  rw [predDegree_eq_card_filter, vertexDegree_eq_degree, ← G.card_neighborFinset_eq_degree]
  exact Finset.card_filter_le _ _

/-- For edge-disjoint graphs `G_A` and `G_B`, predecessor degrees add cleanly. -/
theorem predDegree_sup_of_disjoint {n : ℕ} {G_A G_B : SimpleGraph (Fin n)}
    (hdisj : Disjoint G_A G_B) (π : Equiv.Perm (Fin n)) (v : Fin n) :
    predDegree (G_A ⊔ G_B) π v = predDegree G_A π v + predDegree G_B π v := by
  classical
  rw [predDegree_eq_card_filter, predDegree_eq_card_filter, predDegree_eq_card_filter]
  have hunion : ((G_A ⊔ G_B).neighborFinset v).filter (fun u => π u < π v) =
      (G_A.neighborFinset v).filter (fun u => π u < π v) ∪
        (G_B.neighborFinset v).filter (fun u => π u < π v) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_union, SimpleGraph.mem_neighborFinset,
      SimpleGraph.sup_adj]
    tauto
  have hdisjF : Disjoint ((G_A.neighborFinset v).filter (fun u => π u < π v))
      ((G_B.neighborFinset v).filter (fun u => π u < π v)) := by
    rw [Finset.disjoint_left]
    intro u huA huB
    have hA : G_A.Adj v u := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_filter.mp huA).1
    have hB : G_B.Adj v u := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_filter.mp huB).1
    exact disjoint_iff_inf_le.mp hdisj ⟨hA, hB⟩
  rw [hunion, Finset.card_union_of_disjoint hdisjF]

/-- Color-availability lower bound $k_v^\pi := \Delta + 1 - d_v^\pi$ (`main.tex:904`). -/
noncomputable def availSlack {n : ℕ} (G : SimpleGraph (Fin n)) (Δ : ℕ) (π : Equiv.Perm (Fin n))
    (v : Fin n) : ℕ :=
  Δ + 1 - predDegree G π v

/-- Formula for `availSlack`. -/
theorem availSlack_eq {n : ℕ} (G : SimpleGraph (Fin n)) (Δ : ℕ) (π : Equiv.Perm (Fin n))
    (v : Fin n) : availSlack G Δ π v = Δ + 1 - predDegree G π v := by rfl

/-- Whenever `vertexDegree G v ≤ Δ`, `availSlack G Δ π v` is at least `1`. -/
theorem one_le_availSlack {n Δ : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}
    (hdeg : vertexDegree G v ≤ Δ) (π : Equiv.Perm (Fin n)) : 1 ≤ availSlack G Δ π v := by
  have h := (predDegree_le_vertexDegree G π v).trans hdeg
  rw [availSlack]
  omega

/-- Whenever `vertexDegree G v ≤ Δ`, `predDegree G π v + availSlack G Δ π v = Δ + 1`. -/
theorem predDegree_add_availSlack {n Δ : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}
    (hdeg : vertexDegree G v ≤ Δ) (π : Equiv.Perm (Fin n)) :
    predDegree G π v + availSlack G Δ π v = Δ + 1 := by
  have h := (predDegree_le_vertexDegree G π v).trans hdeg
  rw [availSlack]
  omega

end Papers.arxiv_2404_19081
