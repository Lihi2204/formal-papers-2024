module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Zhou, Haishan Ye, Luo Luo,
   "Near-Optimal Distributed Minimax Optimization under the Second-Order Similarity",
   arXiv:2405.16126, https://arxiv.org/abs/2405.16126. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Distributed First-Order Oracle (DFO) Model and Randomized Batch Expectations

Formalization of Definition 1 (Distributed First-Order Oracle algorithm class, Appendix D), the
coordinate zero-chain subspaces $\mathcal{F}_k = \mathrm{span}\{e_1,
\dots, e_k\}$, and the uniform-batch randomized DFO sampling and expectation framework used in the
lower bounds of `Papers.arxiv_2405_16126`.

## Main declarations

- `Papers.arxiv_2405_16126.Vec`: finite-dimensional Euclidean space `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2405_16126.inZeroChain`, `Papers.arxiv_2405_16126.zeroChainSubspace`:
  coordinate subspaces $\mathcal{F}_k = \{v \in \mathbb{R}^d : \forall j \ge k,\, v_j = 0\}$.
- `Papers.arxiv_2405_16126.stdBasis0`: first standard basis vector $e_0$ ($e_1$ in 1-indexed
  notation).
- `DFOMemory`, `DFOTrace`: Definition 1 memory states and deterministic DFO execution traces
  with exact round,
  communication-complexity, and local-gradient counters.
- `Papers.arxiv_2405_16126.batchSampleSpace`, `Papers.arxiv_2405_16126.BatchDFOOutcome`,
  `Papers.arxiv_2405_16126.batchDFOExp`: finite product sample space for $R$ independent
  uniform communication rounds and expectation lemmas (`batchDFOExp_adapted_hit`,
  `batchDFOExp_sum_adapted_hits_le`, `batchDFOExp_markov_lower`).

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.16126`):
- Appendix D (`\label{dfn:oracles}`, lines 1441–1475).
- Appendix E (`\label{appx:lowercc}`, lines 1476–1667).
- Appendix F (`\label{lem:lower-scsc-000}`, lines 1711–1890).

## Formalization notes

None.
-/

@[expose] public section

open Filter Set Topology Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2405_16126

/-! ### Coordinate Spaces and Zero-Chain Subspaces -/

section ZeroChainSubspaces

/-- Finite-dimensional Euclidean space $\mathbb{R}^d$. -/
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Membership in the $k$-th coordinate subspace $\mathcal{F}_k = \mathrm{span}\{e_1, \dots, e_k\}
= \{v \in \mathbb{R}^d : \forall j \ge k,\ v_j = 0\}$. -/
def inZeroChain {d : ℕ} (k : ℕ) (v : Vec d) : Prop :=
  ∀ j : Fin d, k ≤ j.val → v.ofLp j = 0

/-- Definitional unfolding of `inZeroChain`. -/
theorem inZeroChain_def {d : ℕ} (k : ℕ) (v : Vec d) :
    inZeroChain k v ↔ ∀ j : Fin d, k ≤ j.val → v.ofLp j = 0 := Iff.rfl

/-- The zero vector belongs to $\mathcal{F}_k$ for every $k$. -/
theorem inZeroChain_zero {d : ℕ} (k : ℕ) : inZeroChain k (0 : Vec d) :=
  fun _ _ ↦ rfl

/-- $\mathcal{F}_k$ is closed under addition. -/
theorem inZeroChain_add {d : ℕ} {k : ℕ} {u v : Vec d}
    (hu : inZeroChain k u) (hv : inZeroChain k v) : inZeroChain k (u + v) := by
  intro j hj
  change u.ofLp j + v.ofLp j = 0
  rw [hu j hj, hv j hj, add_zero]

/-- $\mathcal{F}_k$ is closed under scalar multiplication. -/
theorem inZeroChain_smul {d : ℕ} {k : ℕ} (c : ℝ) {v : Vec d}
    (hv : inZeroChain k v) : inZeroChain k (c • v) := by
  intro j hj
  change c * v.ofLp j = 0
  rw [hv j hj, mul_zero]

/-- Monotonicity of coordinate subspaces: $\mathcal{F}_k \subseteq \mathcal{F}_m$ for $k \le m$. -/
theorem inZeroChain_mono {d : ℕ} {k m : ℕ} (hkm : k ≤ m) {v : Vec d}
    (hv : inZeroChain k v) : inZeroChain m v :=
  fun j hj ↦ hv j (le_trans hkm hj)

/-- $\mathcal{F}_k$ as a `Submodule ℝ (Vec d)`. -/
def zeroChainSubspace (d k : ℕ) : Submodule ℝ (Vec d) where
  carrier := {v | inZeroChain k v}
  add_mem' hu hv := inZeroChain_add hu hv
  zero_mem' := inZeroChain_zero k
  smul_mem' c _ hv := inZeroChain_smul c hv

/-- Membership characterization for `zeroChainSubspace`. -/
@[simp, grind =]
theorem mem_zeroChainSubspace_iff {d k : ℕ} {v : Vec d} :
    v ∈ zeroChainSubspace d k ↔ inZeroChain k v := Iff.rfl

/-- The first standard basis vector $e_0 \in \mathbb{R}^d$ (representing $e_1$ in 1-indexed
notation). -/
def stdBasis0 (d : ℕ) : Vec d :=
  WithLp.toLp 2 fun j : Fin d ↦ if j.val = 0 then (1 : ℝ) else 0

/-- Coordinate evaluation of `stdBasis0`. -/
@[simp, grind =]
theorem stdBasis0_apply {d : ℕ} (j : Fin d) :
    (stdBasis0 d).ofLp j = if j.val = 0 then (1 : ℝ) else 0 := rfl

/-- Inner product with `stdBasis0 d` extracts coordinate `0` for $d \ge 1$. -/
theorem inner_stdBasis0 {d : ℕ} (hd : 0 < d) (v : Vec d) :
    inner ℝ (stdBasis0 d) v = v.ofLp ⟨0, hd⟩ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, stdBasis0_apply]
  rw [Finset.sum_eq_single ⟨0, hd⟩]
  · simp
  · intro j _ hj
    have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp [hj0]
  · intro h; exact absurd (Finset.mem_univ _) h

end ZeroChainSubspaces

/-! ### Distributed First-Order Oracle (DFO) Memory and Deterministic Traces -/

section DFOClass

/-- Local memory configuration of a Distributed First-Order Oracle (DFO) algorithm on `n` nodes
in dimension `d` (Definition 1): each node `i : Fin n` holds linear
subspaces `memX i` and `memY i` of $\mathbb{R}^d$, initialized to `{0}`. -/
structure DFOMemory (n d : ℕ) where
  /-- Local $x$-variable memory $\mathcal{M}_i^x \subseteq \mathbb{R}^d$ on node $i$. -/
  memX : Fin n → Submodule ℝ (Vec d)
  /-- Local $y$-variable memory $\mathcal{M}_i^y \subseteq \mathbb{R}^d$ on node $i$. -/
  memY : Fin n → Submodule ℝ (Vec d)

/-- Initial DFO memory $\mathcal{M}_i^x = \mathcal{M}_i^y = \{0\}$ for all $i \in \mathrm{Fin}\ n$.
-/
def DFOMemory.init (n d : ℕ) : DFOMemory n d :=
  ⟨fun _ ↦ ⊥, fun _ ↦ ⊥⟩

/-- Initial $x$-memory on every node is `⊥`. -/
@[simp, grind =]
theorem DFOMemory.init_memX (n d : ℕ) (i : Fin n) : (DFOMemory.init n d).memX i = ⊥ := rfl

/-- Initial $y$-memory on every node is `⊥`. -/
@[simp, grind =]
theorem DFOMemory.init_memY (n d : ℕ) (i : Fin n) : (DFOMemory.init n d).memY i = ⊥ := rfl

/-- Client-to-server communication round with participating client set `S : Finset (Fin n)`:
updates server memory (node `0`) by taking the span of its current memory and the memories of
nodes in `S`, leaving all client memories unchanged. -/
def DFOMemory.commClientToServer {n d : ℕ} (hn : 0 < n) (M : DFOMemory n d)
    (S : Finset (Fin n)) : DFOMemory n d :=
  ⟨fun i ↦ if i = ⟨0, hn⟩ then M.memX ⟨0, hn⟩ ⊔ S.sup M.memX else M.memX i,
   fun i ↦ if i = ⟨0, hn⟩ then M.memY ⟨0, hn⟩ ⊔ S.sup M.memY else M.memY i⟩

/-- Updated $x$-memory after a client-to-server communication round. -/
@[simp, grind =]
theorem DFOMemory.commClientToServer_memX {n d : ℕ} (hn : 0 < n) (M : DFOMemory n d)
    (S : Finset (Fin n)) (i : Fin n) :
    (M.commClientToServer hn S).memX i =
      if i = ⟨0, hn⟩ then M.memX ⟨0, hn⟩ ⊔ S.sup M.memX else M.memX i := rfl

/-- Updated $y$-memory after a client-to-server communication round. -/
@[simp, grind =]
theorem DFOMemory.commClientToServer_memY {n d : ℕ} (hn : 0 < n) (M : DFOMemory n d)
    (S : Finset (Fin n)) (i : Fin n) :
    (M.commClientToServer hn S).memY i =
      if i = ⟨0, hn⟩ then M.memY ⟨0, hn⟩ ⊔ S.sup M.memY else M.memY i := rfl

/-- Server-to-client communication round with participating client set `S : Finset (Fin n)`:
updates each client $i \in S$ by spanning its memory with the server memory (node `0`). -/
def DFOMemory.commServerToClient {n d : ℕ} (hn : 0 < n) (M : DFOMemory n d)
    (S : Finset (Fin n)) : DFOMemory n d :=
  ⟨fun i ↦ if i ∈ S then M.memX i ⊔ M.memX ⟨0, hn⟩ else M.memX i,
   fun i ↦ if i ∈ S then M.memY i ⊔ M.memY ⟨0, hn⟩ else M.memY i⟩

/-- Updated $x$-memory after a server-to-client communication round. -/
@[simp, grind =]
theorem DFOMemory.commServerToClient_memX {n d : ℕ} (hn : 0 < n) (M : DFOMemory n d)
    (S : Finset (Fin n)) (i : Fin n) :
    (M.commServerToClient hn S).memX i =
      if i ∈ S then M.memX i ⊔ M.memX ⟨0, hn⟩ else M.memX i := rfl

/-- Updated $y$-memory after a server-to-client communication round. -/
@[simp, grind =]
theorem DFOMemory.commServerToClient_memY {n d : ℕ} (hn : 0 < n) (M : DFOMemory n d)
    (S : Finset (Fin n)) (i : Fin n) :
    (M.commServerToClient hn S).memY i =
      if i ∈ S then M.memY i ⊔ M.memY ⟨0, hn⟩ else M.memY i := rfl

/-- One local gradient call on node `i` at `(x', y')` in node `i`'s current memory, adjoining
$\nabla_x f_i(x', y')$ to $\mathcal{M}_i^x$ and $\nabla_y f_i(x', y')$ to $\mathcal{M}_i^y$. -/
def DFOMemory.localGradCall {n d : ℕ} (M : DFOMemory n d)
    (gradX gradY : Fin n → Vec d → Vec d → Vec d)
    (i : Fin n) (x' y' : Vec d) : DFOMemory n d :=
  ⟨fun j ↦ if j = i then M.memX i ⊔ Submodule.span ℝ {gradX i x' y'} else M.memX j,
   fun j ↦ if j = i then M.memY i ⊔ Submodule.span ℝ {gradY i x' y'} else M.memY j⟩

/-- Updated $x$-memory after one local gradient call. -/
@[simp, grind =]
theorem DFOMemory.localGradCall_memX {n d : ℕ} (M : DFOMemory n d)
    (gradX gradY : Fin n → Vec d → Vec d → Vec d) (i : Fin n) (x' y' : Vec d) (j : Fin n) :
    (M.localGradCall gradX gradY i x' y').memX j =
      if j = i then M.memX i ⊔ Submodule.span ℝ {gradX i x' y'} else M.memX j := rfl

/-- Updated $y$-memory after one local gradient call. -/
@[simp, grind =]
theorem DFOMemory.localGradCall_memY {n d : ℕ} (M : DFOMemory n d)
    (gradX gradY : Fin n → Vec d → Vec d → Vec d) (i : Fin n) (x' y' : Vec d) (j : Fin n) :
    (M.localGradCall gradX gradY i x' y').memY j =
      if j = i then M.memY i ⊔ Submodule.span ℝ {gradY i x' y'} else M.memY j := rfl

/-- An execution trace of a DFO algorithm (Definition 1) for local gradient
oracles `(gradX, gradY)`, recording every valid sequence of client-to-server communications,
server-to-client communications, and local gradient calls, together with exact counters for
communication rounds, total communication complexity $V$, and local gradient calls $C$. -/
inductive DFOTrace {n d : ℕ} (hn : 0 < n)
    (gradX gradY : Fin n → Vec d → Vec d → Vec d) :
    DFOMemory n d → ℕ → ℕ → ℕ → Prop
  | init : DFOTrace hn gradX gradY (DFOMemory.init n d) 0 0 0
  | clientToServer {M rounds comm grads} (S : Finset (Fin n)) :
      DFOTrace hn gradX gradY M rounds comm grads →
      DFOTrace hn gradX gradY (M.commClientToServer hn S) (rounds + 1) (comm + S.card) grads
  | serverToClient {M rounds comm grads} (S : Finset (Fin n)) :
      DFOTrace hn gradX gradY M rounds comm grads →
      DFOTrace hn gradX gradY (M.commServerToClient hn S) (rounds + 1) (comm + S.card) grads
  | localCall {M rounds comm grads} (i : Fin n) (x' y' : Vec d)
      (hx : x' ∈ M.memX i) (hy : y' ∈ M.memY i) :
      DFOTrace hn gradX gradY M rounds comm grads →
      DFOTrace hn gradX gradY (M.localGradCall gradX gradY i x' y') rounds comm (grads + 1)

end DFOClass

/-! ### Uniform-Batch Randomized DFO Sampling Model -/

section RandomizedDFO

/-- Sample space of participating client sets for one randomized DFO communication round of batch
size `b` on `n` nodes (server `0` + `n - 1` clients): for `b < n`, all `b`-element subsets of the
client set `Finset.univ.erase ⟨0, hn⟩` (sampling without replacement); for `b ≥ n` (full
participation `b = n`), the singleton `{Finset.univ}`. -/
def batchSampleSpace {n : ℕ} (hn : 0 < n) (b : ℕ) : Finset (Finset (Fin n)) :=
  if b < n then (Finset.univ.erase ⟨0, hn⟩).powersetCard b else {Finset.univ}

/-- Definitional unfolding of `batchSampleSpace`. -/
theorem batchSampleSpace_def {n : ℕ} (hn : 0 < n) (b : ℕ) :
    batchSampleSpace hn b =
      if b < n then (Finset.univ.erase ⟨0, hn⟩).powersetCard b else {Finset.univ} := rfl

/-- Cardinality of `batchSampleSpace hn b`. -/
theorem batchSampleSpace_card {n : ℕ} (hn : 0 < n) (b : ℕ) :
    (batchSampleSpace hn b).card = if b < n then Nat.choose (n - 1) b else 1 := by
  rw [batchSampleSpace_def]
  split_ifs with hbn
  · rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
  · simp

/-- `batchSampleSpace hn b` is always nonempty. -/
theorem batchSampleSpace_card_pos {n b : ℕ} (hn : 0 < n) :
    0 < (batchSampleSpace hn b).card := by
  rw [batchSampleSpace_card]
  split_ifs with hbn
  · exact Nat.choose_pos (by omega)
  · exact Nat.one_pos

/-- Exact hitting probability for a fixed client `i ≠ 0` in one uniform communication round of
batch size `1 ≤ b ≤ n`:
$$\mathbb{P}(i \in S) = \begin{cases} b / (n - 1), & b < n, \\ 1, & b = n. \end{cases}$$ -/
theorem batchSampleSpace_hit_prob {n b : ℕ} (hn : 2 ≤ n) (hb1 : 1 ≤ b)
    (i : Fin n) (hi : i ≠ ⟨0, by omega⟩) :
    (((batchSampleSpace (by omega : 0 < n) b).filter (fun S ↦ i ∈ S)).card : ℝ) /
        ((batchSampleSpace (by omega : 0 < n) b).card : ℝ) =
      if b < n then (b : ℝ) / ((n : ℝ) - 1) else 1 := by
  have hn0 : 0 < n := by omega
  by_cases hlt : b < n
  · simp only [hlt, ↓reduceIte]
    have htot : (batchSampleSpace hn0 b).card = Nat.choose (n - 1) b := by
      rw [batchSampleSpace_card]; simp [hlt]
    have hhit : ((batchSampleSpace hn0 b).filter (fun S ↦ i ∈ S)).card =
        Nat.choose (n - 2) (b - 1) := by
      rw [batchSampleSpace_def]
      simp only [hlt, ↓reduceIte]
      set U := Finset.univ.erase (⟨0, hn0⟩ : Fin n)
      have hiU : i ∈ U := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      have hcard_U : (U.erase i).card = n - 2 := by
        rw [Finset.card_erase_of_mem hiU, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
        omega
      have hbij : ((U.powersetCard b).filter (fun S ↦ i ∈ S)).card =
          ((U.erase i).powersetCard (b - 1)).card := by
        refine Finset.card_bij (fun S _ ↦ S.erase i) ?_ ?_ ?_
        · intro S hS
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
          rw [Finset.mem_powersetCard]
          refine ⟨fun x hx ↦ ?_, ?_⟩
          · rw [Finset.mem_erase] at hx ⊢
            exact ⟨hx.1, hS.1.1 hx.2⟩
          · rw [Finset.card_erase_of_mem hS.2, hS.1.2]
        · intro S₁ hS₁ S₂ hS₂ heq
          rw [Finset.mem_filter] at hS₁ hS₂
          rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, heq]
        · intro T hT
          rw [Finset.mem_powersetCard] at hT
          have hiT : i ∉ T := fun h ↦ (Finset.mem_erase.mp (hT.1 h)).1 rfl
          refine ⟨insert i T, ?_, Finset.erase_insert hiT⟩
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self i T⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxT
            · exact hiU
            · exact (Finset.mem_erase.mp (hT.1 hxT)).2
          · rw [Finset.card_insert_of_notMem hiT, hT.2]; omega
      rw [hbij, Finset.card_powersetCard, hcard_U]
    rw [htot, hhit]
    have hchoose_pos : (0 : ℝ) < (Nat.choose (n - 1) b : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : b ≤ n - 1)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [div_eq_div_iff hchoose_pos.ne' hn1_pos.ne']
    have hid_nat : (n - 1) * Nat.choose (n - 2) (b - 1) = Nat.choose (n - 1) b * b := by
      have h1 : n - 1 = (n - 2) + 1 := by omega
      have h2 : b = (b - 1) + 1 := by omega
      simpa [← h1, ← h2] using Nat.add_one_mul_choose_eq (n - 2) (b - 1)
    have hid_real : ((n - 1 : ℕ) : ℝ) * (Nat.choose (n - 2) (b - 1) : ℝ) =
        (Nat.choose (n - 1) b : ℝ) * (b : ℝ) := by exact_mod_cast hid_nat
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n)
    rw [hsub] at hid_real
    linarith
  · simp only [hlt, ↓reduceIte]
    rw [batchSampleSpace_def]
    simp only [hlt, ↓reduceIte]
    have hfilt : ({Finset.univ} : Finset (Finset (Fin n))).filter (fun S ↦ i ∈ S) =
        {Finset.univ} := by
      ext S; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl; exact Finset.mem_univ i
    rw [hfilt]; norm_num

/-- Upper bound on the single-round hitting probability: for $n \ge 2$ and $b \le n$,
$\mathbb{P}(i \in S) \le 2 b / n$. -/
theorem batch_hit_prob_le_two_div {n b : ℕ} (hn : 2 ≤ n) (hb : b ≤ n) :
    (if b < n then (b : ℝ) / ((n : ℝ) - 1) else 1) ≤ 2 * (b : ℝ) / (n : ℝ) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hb_nn : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  split_ifs with hlt
  · have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    rw [div_le_div_iff₀ hn1_pos hn_pos]
    nlinarith
  · have hbn : b = n := by omega
    rw [hbn]
    have : 2 * (n : ℝ) / (n : ℝ) = 2 := by field_simp [hn_pos.ne']
    linarith

/-- Finite product sample space of $R$ independent uniform communication rounds with batch sizes
`bs : Fin R → ℕ`. -/
abbrev BatchDFOOutcome {n : ℕ} (hn : 0 < n) {R : ℕ} (bs : Fin R → ℕ) :=
  (r : Fin R) → {S : Finset (Fin n) // S ∈ batchSampleSpace hn (bs r)}

/-- Under full participation (`bs r = n`), every sampled batch equals `Finset.univ`. -/
theorem batchSampleSpace_full_eq {n R : ℕ} (hn : 0 < n)
    (ω : BatchDFOOutcome hn (fun _ : Fin R ↦ n)) (r : Fin R) :
    (ω r).val = Finset.univ := by
  have hmem : (ω r).val ∈ if n < n then
      (Finset.univ.erase (⟨0, hn⟩ : Fin n)).powersetCard n else {Finset.univ} := (ω r).2
  simp only [lt_irrefl, ↓reduceIte, Finset.mem_singleton] at hmem
  exact hmem

/-- Uniform expectation over $R$ independent communication rounds with batch sizes `bs`. -/
noncomputable def batchDFOExp {n R : ℕ} (hn : 0 < n) (bs : Fin R → ℕ)
    (g : BatchDFOOutcome hn bs → ℝ) : ℝ :=
  (∏ r : Fin R, ((batchSampleSpace hn (bs r)).card : ℝ))⁻¹ *
    ∑ ω : BatchDFOOutcome hn bs, g ω

/-- Definitional unfolding of `batchDFOExp`. -/
theorem batchDFOExp_def {n R : ℕ} (hn : 0 < n) (bs : Fin R → ℕ)
    (g : BatchDFOOutcome hn bs → ℝ) :
    batchDFOExp hn bs g =
      (∏ r : Fin R, ((batchSampleSpace hn (bs r)).card : ℝ))⁻¹ *
        ∑ ω : BatchDFOOutcome hn bs, g ω := rfl

/-- Normalization `batchDFOExp hn bs (fun _ ↦ 1) = 1`. -/
theorem batchDFOExp_const_one {n R : ℕ} (hn : 0 < n) (bs : Fin R → ℕ) :
    batchDFOExp hn bs (fun _ ↦ (1 : ℝ)) = 1 := by
  rw [batchDFOExp_def]
  have hprod_pos : 0 < ∏ r : Fin R, ((batchSampleSpace hn (bs r)).card : ℝ) :=
    Finset.prod_pos fun r _ ↦ Nat.cast_pos.mpr (batchSampleSpace_card_pos hn)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_pi, Fintype.card_coe, Nat.cast_prod]
  exact inv_mul_cancel₀ hprod_pos.ne'

/-- Expectation of a constant function equals that constant. -/
theorem batchDFOExp_const {n R : ℕ} (hn : 0 < n) (bs : Fin R → ℕ) (c : ℝ) :
    batchDFOExp hn bs (fun _ ↦ c) = c := by
  have h1 := batchDFOExp_const_one hn bs
  simp only [batchDFOExp_def] at h1 ⊢
  calc (∏ r : Fin R, ((batchSampleSpace hn (bs r)).card : ℝ))⁻¹ *
        ∑ _ω : BatchDFOOutcome hn bs, c
      = c * ((∏ r : Fin R, ((batchSampleSpace hn (bs r)).card : ℝ))⁻¹ *
        ∑ _ω : BatchDFOOutcome hn bs, (1 : ℝ)) := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; ring
    _ = c := by rw [h1, mul_one]

/-- Pointwise lower bound `∀ ω, c ≤ g ω` implies `c ≤ batchDFOExp hn bs g`. -/
theorem batchDFOExp_const_le {n R : ℕ} (hn : 0 < n) (bs : Fin R → ℕ)
    {c : ℝ} {g : BatchDFOOutcome hn bs → ℝ} (hg : ∀ ω, c ≤ g ω) :
    c ≤ batchDFOExp hn bs g := by
  have hprod_pos : 0 < ∏ r : Fin R, ((batchSampleSpace hn (bs r)).card : ℝ) :=
    Finset.prod_pos fun r _ ↦ Nat.cast_pos.mpr (batchSampleSpace_card_pos hn)
  rw [← batchDFOExp_const hn bs c, batchDFOExp_def, batchDFOExp_def]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦ hg ω)
    (inv_nonneg.mpr hprod_pos.le)

/-- Expectation of a single prefix-adapted client-hitting indicator at round `r`: if `target ω`
depends only on rounds `< r` and satisfies `target ω ≠ 0`, then
$$\mathbb{E}[\mathbf{1}\{\mathrm{target}(\omega) \in S_r\}]
  = \begin{cases} b_r / (n - 1), & b_r < n, \\ 1, & b_r = n. \end{cases}$$ -/
theorem batchDFOExp_adapted_hit {n R : ℕ} (hn : 2 ≤ n) (bs : Fin R → ℕ)
    (hbs1 : ∀ r, 1 ≤ bs r)
    (r : Fin R) (target : BatchDFOOutcome (by omega : 0 < n) bs → Fin n)
    (htarget_ne : ∀ ω, target ω ≠ ⟨0, by omega⟩)
    (htarget_pre : ∀ ω₁ ω₂ : BatchDFOOutcome (by omega : 0 < n) bs,
      (∀ j : Fin R, j.val < r.val → ω₁ j = ω₂ j) → target ω₁ = target ω₂) :
    batchDFOExp (by omega : 0 < n) bs (fun ω ↦ if target ω ∈ (ω r).val then (1 : ℝ) else 0) =
      if bs r < n then (bs r : ℝ) / ((n : ℝ) - 1) else 1 := by
  have hn0 : 0 < n := by omega
  let e : BatchDFOOutcome hn0 bs ≃
      ((j : {j : Fin R // j ≠ r}) →
        {S : Finset (Fin n) // S ∈ batchSampleSpace hn0 (bs j.val)}) ×
      {S : Finset (Fin n) // S ∈ batchSampleSpace hn0 (bs r)} :=
    { toFun := fun ω ↦ (fun j ↦ ω j.val, ω r)
      invFun := fun ⟨f, s⟩ j ↦ if hj : j = r then hj ▸ s else f ⟨j, hj⟩
      left_inv := fun ω ↦ by
        funext j; by_cases hj : j = r
        · subst hj; simp
        · simp [hj]
      right_inv := fun ⟨f, s⟩ ↦ by
        apply Prod.ext
        · funext ⟨j, hj⟩; simp [hj]
        · simp }
  rw [batchDFOExp_def]
  have hsum_eq : ∑ ω : BatchDFOOutcome hn0 bs, (if target ω ∈ (ω r).val then (1 : ℝ) else 0) =
      ∑ f : (j : {j : Fin R // j ≠ r}) →
          {S : Finset (Fin n) // S ∈ batchSampleSpace hn0 (bs j.val)},
        ∑ s : {S : Finset (Fin n) // S ∈ batchSampleSpace hn0 (bs r)},
          if target (e.symm (f, s)) ∈ s.val then (1 : ℝ) else 0 := by
    calc ∑ ω : BatchDFOOutcome hn0 bs, (if target ω ∈ (ω r).val then (1 : ℝ) else 0)
        = ∑ p : ((j : {j : Fin R // j ≠ r}) →
              {S : Finset (Fin n) // S ∈ batchSampleSpace hn0 (bs j.val)}) ×
            {S : Finset (Fin n) // S ∈ batchSampleSpace hn0 (bs r)},
            if target (e.symm p) ∈ p.2.val then (1 : ℝ) else 0 :=
          Fintype.sum_equiv e _ _ fun ω ↦ by rw [e.symm_apply_apply]; rfl
      _ = ∑ f, ∑ s, if target (e.symm (f, s)) ∈ s.val then (1 : ℝ) else 0 :=
          Fintype.sum_prod_type _
  rw [hsum_eq]
  have hsr_ne : (batchSampleSpace hn0 (bs r)).Nonempty :=
    Finset.card_pos.mp (batchSampleSpace_card_pos hn0)
  obtain ⟨S₀, hS₀⟩ := hsr_ne
  let s₀ : {S : Finset (Fin n) // S ∈ batchSampleSpace hn0 (bs r)} := ⟨S₀, hS₀⟩
  have hinner : ∀ f : (j : {j : Fin R // j ≠ r}) →
        {S : Finset (Fin n) // S ∈ batchSampleSpace hn0 (bs j.val)},
      (∑ s : {S : Finset (Fin n) // S ∈ batchSampleSpace hn0 (bs r)},
        if target (e.symm (f, s)) ∈ s.val then (1 : ℝ) else 0) =
      ((batchSampleSpace hn0 (bs r)).card : ℝ) *
        (if bs r < n then (bs r : ℝ) / ((n : ℝ) - 1) else 1) := by
    intro f
    set t := target (e.symm (f, s₀))
    have ht_indep : ∀ s, target (e.symm (f, s)) = t := fun s ↦ by
      refine htarget_pre _ _ fun j hj ↦ ?_
      have hne : j ≠ r := fun h ↦ by subst h; omega
      simp [e, hne]
    simp_rw [ht_indep]
    have hcount : (∑ s : {S : Finset (Fin n) // S ∈ batchSampleSpace hn0 (bs r)},
        if t ∈ s.val then (1 : ℝ) else 0) =
        (((batchSampleSpace hn0 (bs r)).filter (fun S ↦ t ∈ S)).card : ℝ) := by
      rw [Finset.sum_coe_sort (batchSampleSpace hn0 (bs r)) (fun S ↦ if t ∈ S then (1 : ℝ) else 0)]
      rw [Finset.sum_boole]
    rw [hcount]
    have hprob := batchSampleSpace_hit_prob hn (hbs1 r) t (htarget_ne _)
    have hcard_pos : (0 : ℝ) < ((batchSampleSpace hn0 (bs r)).card : ℝ) :=
      Nat.cast_pos.mpr (batchSampleSpace_card_pos hn0)
    rw [← hprob, mul_div_cancel₀ _ hcard_pos.ne']
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_prod :
      ((Fintype.card ((j : {j : Fin R // j ≠ r}) →
        {S : Finset (Fin n) // S ∈ batchSampleSpace hn0 (bs j.val)})) : ℝ) *
        ((batchSampleSpace hn0 (bs r)).card : ℝ) =
      ∏ j : Fin R, ((batchSampleSpace hn0 (bs j)).card : ℝ) := by
    have hnat : Fintype.card ((j : {j : Fin R // j ≠ r}) →
          {S : Finset (Fin n) // S ∈ batchSampleSpace hn0 (bs j.val)}) *
        (batchSampleSpace hn0 (bs r)).card =
        ∏ j : Fin R, (batchSampleSpace hn0 (bs j)).card := by
      rw [Fintype.card_pi]
      simp only [Fintype.card_coe]
      have h1 : (∏ j : {j : Fin R // j ≠ r}, (batchSampleSpace hn0 (bs j.val)).card) =
          ∏ j ∈ Finset.univ.erase r, (batchSampleSpace hn0 (bs j)).card := by
        refine Finset.prod_bij (fun j _ ↦ j.val) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩
        · intro a _ b _ h; exact Subtype.ext h
        · intro j hj; exact ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [h1, mul_comm]
      exact Finset.mul_prod_erase Finset.univ (fun j ↦ (batchSampleSpace hn0 (bs j)).card)
        (Finset.mem_univ r)
    exact_mod_cast hnat
  have hprod_pos : 0 < ∏ j : Fin R, ((batchSampleSpace hn0 (bs j)).card : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (batchSampleSpace_card_pos hn0)
  calc (∏ j : Fin R, ((batchSampleSpace hn0 (bs j)).card : ℝ))⁻¹ *
        (((Fintype.card ((j : {j : Fin R // j ≠ r}) →
            {S : Finset (Fin n) // S ∈ batchSampleSpace hn0 (bs j.val)})) : ℝ) *
          (((batchSampleSpace hn0 (bs r)).card : ℝ) *
            (if bs r < n then (bs r : ℝ) / ((n : ℝ) - 1) else 1)))
      = (∏ j : Fin R, ((batchSampleSpace hn0 (bs j)).card : ℝ))⁻¹ *
          ((((Fintype.card ((j : {j : Fin R // j ≠ r}) →
              {S : Finset (Fin n) // S ∈ batchSampleSpace hn0 (bs j.val)})) : ℝ) *
            ((batchSampleSpace hn0 (bs r)).card : ℝ)) *
            (if bs r < n then (bs r : ℝ) / ((n : ℝ) - 1) else 1)) := by ring
    _ = (∏ j : Fin R, ((batchSampleSpace hn0 (bs j)).card : ℝ))⁻¹ *
          ((∏ j : Fin R, ((batchSampleSpace hn0 (bs j)).card : ℝ)) *
            (if bs r < n then (bs r : ℝ) / ((n : ℝ) - 1) else 1)) := by rw [hcard_prod]
    _ = if bs r < n then (bs r : ℝ) / ((n : ℝ) - 1) else 1 :=
          inv_mul_cancel_left₀ hprod_pos.ne' _

/-- **Expected Total Sequential Advances Bound** (core probabilistic step of Lemmas
`\label{lem:coordinate}` and `\label{lem:lower-scsc-000}`): for any sequence of $R$ uniform
communication rounds with batch sizes $1 \le b_r \le n$ ($n \ge 2$) and any prefix-adapted sequence
of required clients `target r ω ≠ 0`,
$$\mathbb{E}\Bigl[\sum_{r=0}^{R-1} \mathbf{1}\{\mathrm{target}_r(\omega) \in S_r\}\Bigr]
  \le \frac{2}{n} \sum_{r=0}^{R-1} b_r.$$ -/
theorem batchDFOExp_sum_adapted_hits_le {n R : ℕ} (hn : 2 ≤ n) (bs : Fin R → ℕ)
    (hbs1 : ∀ r, 1 ≤ bs r) (hbsn : ∀ r, bs r ≤ n)
    (target : Fin R → BatchDFOOutcome (by omega : 0 < n) bs → Fin n)
    (htarget_ne : ∀ r ω, target r ω ≠ ⟨0, by omega⟩)
    (htarget_pre : ∀ r ω₁ ω₂,
      (∀ j : Fin R, j.val < r.val → ω₁ j = ω₂ j) → target r ω₁ = target r ω₂) :
    batchDFOExp (by omega : 0 < n) bs
        (fun ω ↦ ∑ r : Fin R, if target r ω ∈ (ω r).val then (1 : ℝ) else 0) ≤
      2 * (∑ r : Fin R, (bs r : ℝ)) / (n : ℝ) := by
  have hlin : batchDFOExp (by omega : 0 < n) bs
        (fun ω ↦ ∑ r : Fin R, if target r ω ∈ (ω r).val then (1 : ℝ) else 0) =
      ∑ r : Fin R, batchDFOExp (by omega : 0 < n) bs
        (fun ω ↦ if target r ω ∈ (ω r).val then (1 : ℝ) else 0) := by
    simp only [batchDFOExp_def, ← Finset.mul_sum]
    congr 1
    exact Finset.sum_comm
  rw [hlin]
  calc ∑ r : Fin R, batchDFOExp (by omega : 0 < n) bs
          (fun ω ↦ if target r ω ∈ (ω r).val then (1 : ℝ) else 0)
      = ∑ r : Fin R, (if bs r < n then (bs r : ℝ) / ((n : ℝ) - 1) else 1) :=
        Finset.sum_congr rfl fun r _ ↦
          batchDFOExp_adapted_hit hn bs hbs1 r (target r) (htarget_ne r) (htarget_pre r)
    _ ≤ ∑ r : Fin R, 2 * (bs r : ℝ) / (n : ℝ) :=
        Finset.sum_le_sum fun r _ ↦ batch_hit_prob_le_two_div hn (hbsn r)
    _ = 2 * (∑ r : Fin R, (bs r : ℝ)) / (n : ℝ) := by
        rw [Finset.mul_sum, Finset.sum_div]

/-- **Finite-Space Markov Lower Bound**: if a nonnegative loss `loss ω ≥ 0` satisfies
`ε₀ ≤ loss ω` whenever `coord ω ≤ M₀` (with `M₀ > 0`), and `𝔼[coord] ≤ M₀ / 2`, then
`𝔼[loss] ≥ ε₀ / 2`. -/
theorem batchDFOExp_markov_lower {n R : ℕ} (hn : 0 < n) (bs : Fin R → ℕ)
    {M₀ : ℕ} (hM₀ : 0 < M₀) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (coord : BatchDFOOutcome hn bs → ℕ) (loss : BatchDFOOutcome hn bs → ℝ)
    (hloss_nn : ∀ ω, 0 ≤ loss ω)
    (hloss_ge : ∀ ω, coord ω ≤ M₀ → ε₀ ≤ loss ω)
    (hexp_coord : batchDFOExp hn bs (fun ω ↦ (coord ω : ℝ)) ≤ (M₀ : ℝ) / 2) :
    ε₀ / 2 ≤ batchDFOExp hn bs loss := by
  have hM₀R : (0 : ℝ) < M₀ := Nat.cast_pos.mpr hM₀
  have hpt : ∀ ω : BatchDFOOutcome hn bs,
      ε₀ ≤ loss ω + ε₀ * ((coord ω : ℝ) / (M₀ : ℝ)) := by
    intro ω
    by_cases hle : coord ω ≤ M₀
    · have h1 := hloss_ge ω hle
      have h2 : 0 ≤ ε₀ * ((coord ω : ℝ) / (M₀ : ℝ)) := by positivity
      linarith
    · have hgt : (M₀ : ℝ) ≤ (coord ω : ℝ) := by exact_mod_cast (show M₀ ≤ coord ω by omega)
      have hdiv : 1 ≤ (coord ω : ℝ) / (M₀ : ℝ) := (one_le_div hM₀R).mpr hgt
      have h1 : ε₀ ≤ ε₀ * ((coord ω : ℝ) / (M₀ : ℝ)) := by nlinarith
      linarith [hloss_nn ω]
  have hprod_pos : 0 < ∏ r : Fin R, ((batchSampleSpace hn (bs r)).card : ℝ) :=
    Finset.prod_pos fun r _ ↦ Nat.cast_pos.mpr (batchSampleSpace_card_pos hn)
  have hexp_le : batchDFOExp hn bs (fun _ ↦ ε₀) ≤
      batchDFOExp hn bs (fun ω ↦ loss ω + ε₀ * ((coord ω : ℝ) / (M₀ : ℝ))) := by
    rw [batchDFOExp_def, batchDFOExp_def]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦ hpt ω)
      (inv_nonneg.mpr hprod_pos.le)
  have hL : batchDFOExp hn bs (fun _ ↦ ε₀) = ε₀ := batchDFOExp_const hn bs ε₀
  have hR : batchDFOExp hn bs (fun ω ↦ loss ω + ε₀ * ((coord ω : ℝ) / (M₀ : ℝ))) =
      batchDFOExp hn bs loss + (ε₀ / (M₀ : ℝ)) * batchDFOExp hn bs (fun ω ↦ (coord ω : ℝ)) := by
    simp only [batchDFOExp_def, Finset.sum_add_distrib, mul_add]
    congr 1
    rw [← mul_assoc, mul_comm (ε₀ / (M₀ : ℝ)), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ by ring
  rw [hL, hR] at hexp_le
  have hbound : (ε₀ / (M₀ : ℝ)) * batchDFOExp hn bs (fun ω ↦ (coord ω : ℝ)) ≤ ε₀ / 2 := by
    calc (ε₀ / (M₀ : ℝ)) * batchDFOExp hn bs (fun ω ↦ (coord ω : ℝ))
        ≤ (ε₀ / (M₀ : ℝ)) * ((M₀ : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hexp_coord (by positivity)
      _ = ε₀ / 2 := by field_simp [hM₀R.ne']
  linarith

end RandomizedDFO

end Papers.arxiv_2405_16126
