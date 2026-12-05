module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atílio Gomes Luiz, Francisco Anderson Silva
   Vieira, "Independent [k]-Roman Domination on Graphs", arXiv:2406.11688 (v1),
   https://arxiv.org/abs/2406.11688v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Construction and Structural Properties of Loupekine $LP_1$- and $LP_0$-Snarks

Formalization of the graph constructions and gadget decompositions in Section 5 of Atílio G.
Luiz and Francisco Anderson Silva Vieira, *Independent
`[k]`-Roman Domination on Graphs* (`arXiv:2406.11688v1`), under standard Lean axioms: the
`7`-vertex basic block $B_i$, cyclic block indexing, the $\ell$-$LP_1$-snark construction
`LoupekineLP1` and its associated cubic connected graph `LoupekineLP1.graph`, the consecutive
$\ell$-$LP_0$-snark subfamily `LoupekineLP1.IsLP0`, concrete `5`-block separating and inhabiting
witnesses from Figures 14 and 15, and the partition of any $\ell$-$LP_0$-snark into $p_2$ double
gadgets and $p_3 = \sigma$ triple gadgets satisfying $2 p_2 + 3 \sigma = \ell$.

## Main declarations

- **Basic block and vertex carrier**: `lpP`, `lpQ`, `lpR`, `lpS`, `lpT`, `lpU`, `lpV`,
  `loupekineBlock`, `LoupekineVert`, `card_loupekineVert`, `cycSucc`, `cycPred`.
- **$\ell$-$LP_1$-snark family**: `LoupekineLP1`, `LoupekineLP1.plugStep`, `LoupekineLP1.graph`,
  `LoupekineLP1.three_mul_links_le`, `LoupekineLP1.isRegularOfDegree_graph`,
  `LoupekineLP1.maxDegree_graph`, `LoupekineLP1.connected_graph`.
- **$\ell$-$LP_0$-snark subfamily & witnesses**: `LoupekineLP1.IsLP0`, `lp1FiveNotLP0`,
  `not_isLP0_lp1FiveNotLP0`, `lp0FiveExample`, `isLP0_lp0FiveExample`,
  `exists_loupekineLP1_not_isLP0`.
- **Double & triple gadget decomposition**: `LoupekineLP1.doubleStarts`,
  `LoupekineLP1.tripleStart`, `LoupekineLP1.two_mul_card_doubleStarts_add_three_mul_eq`.

## Source correspondence

- `main.tex`, Section 5, lines 1564–1595
  and Figure 13: `loupekineBlock`, `LoupekineVert`, `LoupekineLP1`,
  `LoupekineLP1.graph`, `LoupekineLP1.isRegularOfDegree_graph`, `LoupekineLP1.connected_graph`.
- Lines 1596–1849, Figure 14, and Figure 15:
  `LoupekineLP1.IsLP0`, `lp1FiveNotLP0`, `not_isLP0_lp1FiveNotLP0`, `lp0FiveExample`,
  `isLP0_lp0FiveExample`.
- Lines 1901–2039 and Figure 17: `LoupekineLP1.doubleStarts`,
  `LoupekineLP1.tripleStart`, `LoupekineLP1.two_mul_card_doubleStarts_add_three_mul_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_11688

open SimpleGraph Function

/-! ### 1. Basic Block $B_i$, Vertex Carrier, and Cyclic Block Indexing -/

/-- Internal degree-`3` vertex $p_i$ (`0 : Fin 7`) of a Loupekine basic block $B_i$. -/
abbrev lpP : Fin 7 := 0

/-- Internal degree-`3` vertex $q_i$ (`1 : Fin 7`) of a Loupekine basic block $B_i$. -/
abbrev lpQ : Fin 7 := 1

/-- Border vertex $r_i$ (`2 : Fin 7`) of a Loupekine basic block $B_i$. -/
abbrev lpR : Fin 7 := 2

/-- Border vertex $s_i$ (`3 : Fin 7`) of a Loupekine basic block $B_i$. -/
abbrev lpS : Fin 7 := 3

/-- Border vertex $t_i$ (`4 : Fin 7`) of a Loupekine basic block $B_i$. -/
abbrev lpT : Fin 7 := 4

/-- Border vertex $u_i$ (`5 : Fin 7`) of a Loupekine basic block $B_i$. -/
abbrev lpU : Fin 7 := 5

/-- Border vertex $v_i$ (`6 : Fin 7`) of a Loupekine basic block $B_i$. -/
abbrev lpV : Fin 7 := 6

/-- The `7`-vertex Loupekine basic block $B_i$ consisting of the `5`-cycle
$p_i - t_i - q_i - r_i - s_i - p_i$ together with edges $u_i v_i$, $u_i p_i$, and $v_i q_i$. -/
def loupekineBlock : SimpleGraph (Fin 7) where
  Adj a b :=
    (a = lpP ∧ (b = lpT ∨ b = lpS ∨ b = lpU)) ∨
    (a = lpQ ∧ (b = lpT ∨ b = lpR ∨ b = lpV)) ∨
    (a = lpR ∧ (b = lpQ ∨ b = lpS)) ∨
    (a = lpS ∧ (b = lpR ∨ b = lpP)) ∨
    (a = lpT ∧ (b = lpP ∨ b = lpQ)) ∨
    (a = lpU ∧ (b = lpV ∨ b = lpP)) ∨
    (a = lpV ∧ (b = lpU ∨ b = lpQ))
  symm := ⟨fun a b ↦ by revert a b; decide⟩
  loopless := ⟨fun a ↦ by revert a; decide⟩

/-- Computable decidability of adjacency in `loupekineBlock`. -/
instance decidableRelLoupekineBlockAdj : DecidableRel loupekineBlock.Adj := fun a b ↦ by
  unfold loupekineBlock; dsimp only; infer_instance

/-- Internal vertices `lpP` and `lpQ` have degree `3` in `loupekineBlock`. -/
theorem degree_loupekineBlock_internal :
    loupekineBlock.degree lpP = 3 ∧ loupekineBlock.degree lpQ = 3 := by decide

/-- Border vertices `lpR, lpS, lpT, lpU, lpV` have degree `2` in `loupekineBlock`. -/
theorem degree_loupekineBlock_border :
    loupekineBlock.degree lpR = 2 ∧ loupekineBlock.degree lpS = 2 ∧
      loupekineBlock.degree lpT = 2 ∧ loupekineBlock.degree lpU = 2 ∧
      loupekineBlock.degree lpV = 2 := by decide

/-- Vertex type `(Fin ℓ × Fin 7) ⊕ Fin σ` of an $\ell$-block Loupekine snark with $\sigma$
link-vertices: `Sum.inl (i, b)` represents vertex `b` of basic block $B_i$, and `Sum.inr m`
represents the `m`-th link-vertex. -/
abbrev LoupekineVert (ℓ σ : ℕ) : Type := (Fin ℓ × Fin 7) ⊕ Fin σ

/-- An $\ell$-block Loupekine snark with $\sigma$ link-vertices has $7\ell + \sigma$ vertices. -/
theorem card_loupekineVert (ℓ σ : ℕ) : Fintype.card (LoupekineVert ℓ σ) = 7 * ℓ + σ := by
  simp [LoupekineVert, mul_comm]

/-- Cyclic successor `(i + 1) mod ℓ` on `Fin ℓ`. -/
def cycSucc {ℓ : ℕ} (i : Fin ℓ) : Fin ℓ :=
  ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

lemma cycSucc_def {ℓ : ℕ} (i : Fin ℓ) :
    cycSucc i = ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := rfl

@[simp, grind =] lemma val_cycSucc {ℓ : ℕ} (i : Fin ℓ) : (cycSucc i).val = (i.val + 1) % ℓ := rfl

/-- Cyclic predecessor `(i + ℓ - 1) mod ℓ` on `Fin ℓ`. -/
def cycPred {ℓ : ℕ} (i : Fin ℓ) : Fin ℓ :=
  ⟨(i.val + ℓ - 1) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

lemma cycPred_def {ℓ : ℕ} (i : Fin ℓ) :
    cycPred i = ⟨(i.val + ℓ - 1) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := rfl

@[simp, grind =] lemma val_cycPred {ℓ : ℕ} (i : Fin ℓ) :
    (cycPred i).val = (i.val + ℓ - 1) % ℓ := rfl

@[simp] lemma cycPred_cycSucc {ℓ : ℕ} (i : Fin ℓ) : cycPred (cycSucc i) = i := by
  have hi := i.isLt
  ext; simp only [val_cycPred, val_cycSucc]
  by_cases h : i.val + 1 < ℓ
  · rw [Nat.mod_eq_of_lt h]
    have hEq : i.val + 1 + ℓ - 1 = i.val + ℓ := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have hEq : i.val + 1 = ℓ := by omega
    rw [hEq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega

@[simp] lemma cycSucc_cycPred {ℓ : ℕ} (i : Fin ℓ) : cycSucc (cycPred i) = i := by
  have hi := i.isLt
  ext; simp only [val_cycSucc, val_cycPred]
  by_cases h0 : i.val = 0
  · have hm : (0 + ℓ - 1) % ℓ = ℓ - 1 := by rw [zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [h0, hm, show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self]
  · have hm : (i.val + ℓ - 1) % ℓ = i.val - 1 := by
      rw [show i.val + ℓ - 1 = (i.val - 1) + ℓ by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hm, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]

lemma cycSucc_injective {ℓ : ℕ} : Function.Injective (@cycSucc ℓ) :=
  Function.LeftInverse.injective cycPred_cycSucc

lemma eq_cycPred_iff {ℓ : ℕ} {i j : Fin ℓ} : i = cycPred j ↔ cycSucc i = j :=
  ⟨fun h ↦ h ▸ cycSucc_cycPred j, fun h ↦ h ▸ (cycPred_cycSucc i).symm⟩

lemma cycSucc_ne_self {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (i : Fin ℓ) : cycSucc i ≠ i := by
  intro h; have hv := congrArg Fin.val h; simp only [val_cycSucc] at hv
  by_cases hlt : i.val + 1 < ℓ
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have hEq : i.val + 1 = ℓ := by omega
    rw [hEq, Nat.mod_self] at hv; omega

lemma cycPred_ne_self {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (i : Fin ℓ) : cycPred i ≠ i :=
  fun h ↦ cycSucc_ne_self hℓ (cycPred i) (by rw [cycSucc_cycPred, h])

lemma cycSucc_cycSucc_ne_self {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (i : Fin ℓ) : cycSucc (cycSucc i) ≠ i := by
  intro h; have hv := congrArg Fin.val h; simp only [val_cycSucc] at hv
  by_cases h1 : i.val + 1 < ℓ
  · rw [Nat.mod_eq_of_lt h1] at hv
    by_cases h2 : i.val + 2 < ℓ
    · rw [show i.val + 1 + 1 = i.val + 2 by omega, Nat.mod_eq_of_lt h2] at hv; omega
    · rw [show i.val + 1 + 1 = ℓ by omega, Nat.mod_self] at hv; omega
  · rw [show i.val + 1 = ℓ by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)] at hv
    omega

/-! ### 2. The $\ell$-$LP_1$-Snark Family `LoupekineLP1` and Its Graph -/

/-- Constructive specification of an $\ell$-$LP_1$-snark with $\ell \ge 3$ odd basic blocks and
$\sigma \ge 1$ odd link-vertices:
- `plugIntersecting i` selects laminar (`false`: $\{s_i r_{i + 1}, v_i u_{i + 1}\}$) or
  intersecting (`true`: $\{s_i u_{i + 1}, v_i r_{i + 1}\}$) plug-edges from $B_i$ to $B_{i + 1}$;
- `linkTriples m` selects pairwise disjoint `3`-element sets of blocks whose border vertices $t_i$
  connect to link-vertex $z_m$;
- `repairAdj` pairs the remaining border vertices $t_i$
  ($i \notin \bigcup_m \mathrm{linkTriples}(m)$) by repairing edges $t_i t_j$ (`degree = 0` on
  linked blocks and `degree = 1` on unlinked blocks). -/
@[ext]
structure LoupekineLP1 (ℓ σ : ℕ) where
  /-- At least `3` basic blocks. -/
  three_le : 3 ≤ ℓ
  /-- Odd number of basic blocks. -/
  odd_blocks : Odd ℓ
  /-- At least `1` link-vertex. -/
  one_le_links : 1 ≤ σ
  /-- Odd number of link-vertices. -/
  odd_links : Odd σ
  /-- Choice of laminar (`false`) or intersecting (`true`) plug-edges leaving each block $B_i$. -/
  plugIntersecting : Fin ℓ → Bool
  /-- For each link-vertex $z_m$, the `3` blocks whose $t$-vertices connect to $z_m$. -/
  linkTriples : Fin σ → Finset (Fin ℓ)
  /-- Every link-vertex connects to `3` distinct blocks. -/
  card_linkTriples : ∀ m : Fin σ, (linkTriples m).card = 3
  /-- Distinct link-vertices connect to disjoint triples of blocks. -/
  pairwiseDisjoint_linkTriples : Pairwise (Disjoint on linkTriples)
  /-- Matching graph on `Fin ℓ` specifying the repairing edges $t_i t_j$ on unlinked blocks. -/
  repairAdj : SimpleGraph (Fin ℓ)
  /-- Blocks incident to a link-vertex have no repairing edges (`degree = 0` in `repairAdj`). -/
  repairAdj_not_adj_of_mem :
    ∀ i ∈ (⋃ m : Fin σ, (linkTriples m : Set (Fin ℓ))), ∀ j : Fin ℓ, ¬ repairAdj.Adj i j
  /-- Remaining blocks are paired by repairing edges (`degree = 1` in `repairAdj`). -/
  existsUnique_repairAdj_of_notMem :
    ∀ i ∉ (⋃ m : Fin σ, (linkTriples m : Set (Fin ℓ))), ∃! j : Fin ℓ, repairAdj.Adj i j

section LoupekineLP1API

variable {ℓ σ : ℕ}

/-- Every `LoupekineLP1 ℓ σ` has at least `3 * σ` basic blocks (`3 * σ ≤ ℓ`). -/
theorem LoupekineLP1.three_mul_links_le (L : LoupekineLP1 ℓ σ) : 3 * σ ≤ ℓ := by
  have hle : ((Finset.univ : Finset (Fin σ)).biUnion L.linkTriples).card ≤
      (Finset.univ : Finset (Fin ℓ)).card := Finset.card_le_univ _
  rw [Finset.card_biUnion (fun _ _ _ _ hne ↦ L.pairwiseDisjoint_linkTriples hne),
    Finset.sum_congr rfl (fun m _ ↦ L.card_linkTriples m), Finset.sum_const, Finset.card_univ,
    Finset.card_univ, Fintype.card_fin, Fintype.card_fin, smul_eq_mul, mul_comm] at hle
  exact hle

/-- In `L.repairAdj`, every block covered by a link-triple has degree `0`, and every uncovered
block has degree `1`. -/
theorem LoupekineLP1.degree_repairAdj (L : LoupekineLP1 ℓ σ) [DecidableRel L.repairAdj.Adj]
    (i : Fin ℓ) :
    (i ∈ (⋃ m : Fin σ, (L.linkTriples m : Set (Fin ℓ))) → L.repairAdj.degree i = 0) ∧
      (i ∉ (⋃ m : Fin σ, (L.linkTriples m : Set (Fin ℓ))) → L.repairAdj.degree i = 1) := by
  refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · rw [← L.repairAdj.card_neighborFinset_eq_degree, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    exact fun j hj ↦ L.repairAdj_not_adj_of_mem i hi j ((L.repairAdj.mem_neighborFinset i j).mp hj)
  · obtain ⟨j, hadj, huniq⟩ := L.existsUnique_repairAdj_of_notMem i hi
    rw [← L.repairAdj.card_neighborFinset_eq_degree, Finset.card_eq_one]
    refine ⟨j, Finset.ext fun x ↦ ?_⟩
    simp only [mem_neighborFinset, Finset.mem_singleton]
    exact ⟨fun hx ↦ huniq x hx, fun hx ↦ hx ▸ hadj⟩

/-- Directed plug-edge relation from border vertex `a ∈ {s, v}` of block `i` to border vertex
`b ∈ {r, u}` of block `cycSucc i`. -/
def LoupekineLP1.plugStep (L : LoupekineLP1 ℓ σ) (i : Fin ℓ) (a b : Fin 7) : Prop :=
  if L.plugIntersecting i then (a = lpS ∧ b = lpU) ∨ (a = lpV ∧ b = lpR)
  else (a = lpS ∧ b = lpR) ∨ (a = lpV ∧ b = lpU)

lemma LoupekineLP1.plugStep_def (L : LoupekineLP1 ℓ σ) (i : Fin ℓ) (a b : Fin 7) :
    L.plugStep i a b =
      if L.plugIntersecting i then (a = lpS ∧ b = lpU) ∨ (a = lpV ∧ b = lpR)
      else (a = lpS ∧ b = lpR) ∨ (a = lpV ∧ b = lpU) := rfl

private lemma plugStep_mem {L : LoupekineLP1 ℓ σ} {i : Fin ℓ} {a b : Fin 7}
    (h : L.plugStep i a b) : (a = lpS ∨ a = lpV) ∧ (b = lpR ∨ b = lpU) := by
  rw [LoupekineLP1.plugStep_def] at h
  split_ifs at h <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- The simple graph $G_L$ of an $\ell$-$LP_1$-snark `L`, combining block edges on each $B_i$,
plug-edges between $B_i$ and $B_{i + 1}$, repairing edges $t_i t_j$, and link-edges $t_i z_m$. -/
def LoupekineLP1.graph (L : LoupekineLP1 ℓ σ) : SimpleGraph (LoupekineVert ℓ σ) where
  Adj
    | Sum.inl (i, a), Sum.inl (j, b) =>
        (i = j ∧ loupekineBlock.Adj a b) ∨
        (j = cycSucc i ∧ L.plugStep i a b) ∨
        (i = cycSucc j ∧ L.plugStep j b a) ∨
        (a = lpT ∧ b = lpT ∧ L.repairAdj.Adj i j)
    | Sum.inl (i, a), Sum.inr m => a = lpT ∧ i ∈ L.linkTriples m
    | Sum.inr m, Sum.inl (i, a) => a = lpT ∧ i ∈ L.linkTriples m
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u w ↦ by
    rcases u with ⟨i, a⟩ | m <;> rcases w with ⟨j, b⟩ | m'
    · rintro (⟨rfl, h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨ha, hb, hr⟩)
      · exact Or.inl ⟨rfl, h.symm⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨hb, ha, hr.symm⟩))
    · exact id
    · exact id
    · exact id⟩
  loopless := ⟨fun u ↦ by
    have hℓ2 : 2 ≤ ℓ := by have := L.three_le; omega
    rcases u with ⟨i, a⟩ | m
    · rintro (⟨-, h⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨-, -, hr⟩)
      · exact loupekineBlock.loopless.irrefl a h
      · exact cycSucc_ne_self hℓ2 i hEq.symm
      · exact cycSucc_ne_self hℓ2 i hEq.symm
      · exact L.repairAdj.loopless.irrefl i hr
    · exact id⟩

/-- Classical decidability of adjacency in `L.graph`. -/
noncomputable instance instDecidableRelLoupekineGraphAdj (L : LoupekineLP1 ℓ σ) :
    DecidableRel L.graph.Adj := Classical.decRel L.graph.Adj

/-- Every `LoupekineLP1` graph has a nontrivial vertex type (`7 * ℓ + σ ≥ 22 ≥ 2`). -/
theorem LoupekineLP1.nontrivial_vert (L : LoupekineLP1 ℓ σ) :
    Nontrivial (LoupekineVert ℓ σ) :=
  ⟨Sum.inl (⟨0, by have := L.three_le; omega⟩, lpP),
   Sum.inr ⟨0, L.one_le_links⟩, by simp⟩

@[simp] lemma LoupekineLP1.graph_adj_inl_inr (L : LoupekineLP1 ℓ σ) (i : Fin ℓ) (a : Fin 7)
    (m : Fin σ) :
    L.graph.Adj (Sum.inl (i, a)) (Sum.inr m) ↔ a = lpT ∧ i ∈ L.linkTriples m := Iff.rfl

@[simp] lemma LoupekineLP1.graph_adj_inr_inl (L : LoupekineLP1 ℓ σ) (m : Fin σ) (i : Fin ℓ)
    (a : Fin 7) :
    L.graph.Adj (Sum.inr m) (Sum.inl (i, a)) ↔ a = lpT ∧ i ∈ L.linkTriples m := Iff.rfl

@[simp] lemma LoupekineLP1.not_graph_adj_inr_inr (L : LoupekineLP1 ℓ σ) (m₁ m₂ : Fin σ) :
    ¬ L.graph.Adj (Sum.inr m₁) (Sum.inr m₂) := id

lemma LoupekineLP1.graph_adj_inl_inl (L : LoupekineLP1 ℓ σ) (i j : Fin ℓ) (a b : Fin 7) :
    L.graph.Adj (Sum.inl (i, a)) (Sum.inl (j, b)) ↔
      (i = j ∧ loupekineBlock.Adj a b) ∨
      (j = cycSucc i ∧ L.plugStep i a b) ∨
      (i = cycSucc j ∧ L.plugStep j b a) ∨
      (a = lpT ∧ b = lpT ∧ L.repairAdj.Adj i j) := Iff.rfl

private lemma card_triple_finset {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]

/-- Exact open neighborhood of `(i, lpP)` in `L.graph`. -/
lemma LoupekineLP1.neighborFinset_lpP (L : LoupekineLP1 ℓ σ) (i : Fin ℓ) :
    L.graph.neighborFinset (Sum.inl (i, lpP)) =
      {Sum.inl (i, lpT), Sum.inl (i, lpS), Sum.inl (i, lpU)} := by
  ext w; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  rcases w with ⟨j, b⟩ | m
  · rw [graph_adj_inl_inl]
    refine ⟨?_, ?_⟩
    · rintro (⟨rfl, hb⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨hT, -⟩)
      · rcases (by revert b hb; decide : b = lpT ∨ b = lpS ∨ b = lpU) with rfl | rfl | rfl <;> simp
      · rcases (plugStep_mem hp).1 with h | h <;> exact absurd h (by decide)
      · rcases (plugStep_mem hp).2 with h | h <;> exact absurd h (by decide)
      · exact absurd hT (by decide)
    · rintro (h | h | h) <;> cases h <;> exact Or.inl ⟨rfl, by decide⟩
  · simp [show lpP ≠ lpT by decide]

/-- Exact open neighborhood of `(i, lpQ)` in `L.graph`. -/
lemma LoupekineLP1.neighborFinset_lpQ (L : LoupekineLP1 ℓ σ) (i : Fin ℓ) :
    L.graph.neighborFinset (Sum.inl (i, lpQ)) =
      {Sum.inl (i, lpT), Sum.inl (i, lpR), Sum.inl (i, lpV)} := by
  ext w; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  rcases w with ⟨j, b⟩ | m
  · rw [graph_adj_inl_inl]
    refine ⟨?_, ?_⟩
    · rintro (⟨rfl, hb⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨hT, -⟩)
      · rcases (by revert b hb; decide : b = lpT ∨ b = lpR ∨ b = lpV) with rfl | rfl | rfl <;> simp
      · rcases (plugStep_mem hp).1 with h | h <;> exact absurd h (by decide)
      · rcases (plugStep_mem hp).2 with h | h <;> exact absurd h (by decide)
      · exact absurd hT (by decide)
    · rintro (h | h | h) <;> cases h <;> exact Or.inl ⟨rfl, by decide⟩
  · simp [show lpQ ≠ lpT by decide]

/-- Exact open neighborhood of `(i, lpR)` in `L.graph`. -/
lemma LoupekineLP1.neighborFinset_lpR (L : LoupekineLP1 ℓ σ) (i : Fin ℓ) :
    L.graph.neighborFinset (Sum.inl (i, lpR)) =
      {Sum.inl (i, lpQ), Sum.inl (i, lpS),
        Sum.inl (cycPred i, if L.plugIntersecting (cycPred i) then lpV else lpS)} := by
  ext w; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  rcases w with ⟨j, b⟩ | m
  · rw [graph_adj_inl_inl]
    refine ⟨?_, ?_⟩
    · rintro (⟨rfl, hb⟩ | ⟨_, hp⟩ | ⟨rfl, hp⟩ | ⟨hT, -⟩)
      · have hQS : b = lpQ ∨ b = lpS := by revert b hb; decide
        exact hQS.elim (fun h ↦ Or.inl (by simp [h])) (fun h ↦ Or.inr (Or.inl (by simp [h])))
      · rcases (plugStep_mem hp).1 with h | h <;> exact absurd h (by decide)
      · right; right; rw [cycPred_cycSucc]
        rw [plugStep_def] at hp
        split_ifs at hp with hpi
        · simp only [hpi, ↓reduceIte]
          rcases hp with ⟨_, hb⟩ | ⟨rfl, _⟩
          · exact absurd hb (by decide)
          · rfl
        · simp only [Bool.not_eq_true] at hpi; simp only [hpi, Bool.false_eq_true, ↓reduceIte]
          rcases hp with ⟨rfl, _⟩ | ⟨_, hb⟩
          · rfl
          · exact absurd hb (by decide)
      · exact absurd hT (by decide)
    · rintro (h | h | h) <;> cases h
      · exact Or.inl ⟨rfl, by decide⟩
      · exact Or.inl ⟨rfl, by decide⟩
      · right; right; left; refine ⟨(cycSucc_cycPred i).symm, ?_⟩
        rw [plugStep_def]; cases L.plugIntersecting (cycPred i) <;> simp
  · simp [show lpR ≠ lpT by decide]

/-- Exact open neighborhood of `(i, lpS)` in `L.graph`. -/
lemma LoupekineLP1.neighborFinset_lpS (L : LoupekineLP1 ℓ σ) (i : Fin ℓ) :
    L.graph.neighborFinset (Sum.inl (i, lpS)) =
      {Sum.inl (i, lpR), Sum.inl (i, lpP),
        Sum.inl (cycSucc i, if L.plugIntersecting i then lpU else lpR)} := by
  ext w; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  rcases w with ⟨j, b⟩ | m
  · rw [graph_adj_inl_inl]
    refine ⟨?_, ?_⟩
    · rintro (⟨rfl, hb⟩ | ⟨rfl, hp⟩ | ⟨_, hp⟩ | ⟨hT, -⟩)
      · have hRP : b = lpR ∨ b = lpP := by revert b hb; decide
        exact hRP.elim (fun h ↦ Or.inl (by simp [h])) (fun h ↦ Or.inr (Or.inl (by simp [h])))
      · right; right; rw [plugStep_def] at hp; split_ifs at hp with hpi
        · simp only [hpi, ↓reduceIte]
          rcases hp with ⟨_, rfl⟩ | ⟨ha, _⟩
          · rfl
          · exact absurd ha (by decide)
        · simp only [Bool.not_eq_true] at hpi; simp only [hpi, Bool.false_eq_true, ↓reduceIte]
          rcases hp with ⟨_, rfl⟩ | ⟨ha, _⟩
          · rfl
          · exact absurd ha (by decide)
      · rcases (plugStep_mem hp).2 with h | h <;> exact absurd h (by decide)
      · exact absurd hT (by decide)
    · rintro (h | h | h) <;> cases h
      · exact Or.inl ⟨rfl, by decide⟩
      · exact Or.inl ⟨rfl, by decide⟩
      · right; left; refine ⟨rfl, ?_⟩; rw [plugStep_def]; cases L.plugIntersecting i <;> simp
  · simp [show lpS ≠ lpT by decide]

/-- Exact open neighborhood of `(i, lpU)` in `L.graph`. -/
lemma LoupekineLP1.neighborFinset_lpU (L : LoupekineLP1 ℓ σ) (i : Fin ℓ) :
    L.graph.neighborFinset (Sum.inl (i, lpU)) =
      {Sum.inl (i, lpV), Sum.inl (i, lpP),
        Sum.inl (cycPred i, if L.plugIntersecting (cycPred i) then lpS else lpV)} := by
  ext w; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  rcases w with ⟨j, b⟩ | m
  · rw [graph_adj_inl_inl]
    refine ⟨?_, ?_⟩
    · rintro (⟨rfl, hb⟩ | ⟨_, hp⟩ | ⟨rfl, hp⟩ | ⟨hT, -⟩)
      · have hVP : b = lpV ∨ b = lpP := by revert b hb; decide
        exact hVP.elim (fun h ↦ Or.inl (by simp [h])) (fun h ↦ Or.inr (Or.inl (by simp [h])))
      · rcases (plugStep_mem hp).1 with h | h <;> exact absurd h (by decide)
      · right; right; rw [cycPred_cycSucc]; rw [plugStep_def] at hp; split_ifs at hp with hpi
        · simp only [hpi, ↓reduceIte]
          rcases hp with ⟨rfl, _⟩ | ⟨_, hb⟩
          · rfl
          · exact absurd hb (by decide)
        · simp only [Bool.not_eq_true] at hpi; simp only [hpi, Bool.false_eq_true, ↓reduceIte]
          rcases hp with ⟨_, hb⟩ | ⟨rfl, _⟩
          · exact absurd hb (by decide)
          · rfl
      · exact absurd hT (by decide)
    · rintro (h | h | h) <;> cases h
      · exact Or.inl ⟨rfl, by decide⟩
      · exact Or.inl ⟨rfl, by decide⟩
      · right; right; left; refine ⟨(cycSucc_cycPred i).symm, ?_⟩
        rw [plugStep_def]; cases L.plugIntersecting (cycPred i) <;> simp
  · simp [show lpU ≠ lpT by decide]

/-- Exact open neighborhood of `(i, lpV)` in `L.graph`. -/
lemma LoupekineLP1.neighborFinset_lpV (L : LoupekineLP1 ℓ σ) (i : Fin ℓ) :
    L.graph.neighborFinset (Sum.inl (i, lpV)) =
      {Sum.inl (i, lpU), Sum.inl (i, lpQ),
        Sum.inl (cycSucc i, if L.plugIntersecting i then lpR else lpU)} := by
  ext w; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  rcases w with ⟨j, b⟩ | m
  · rw [graph_adj_inl_inl]
    refine ⟨?_, ?_⟩
    · rintro (⟨rfl, hb⟩ | ⟨rfl, hp⟩ | ⟨_, hp⟩ | ⟨hT, -⟩)
      · have hUQ : b = lpU ∨ b = lpQ := by revert b hb; decide
        exact hUQ.elim (fun h ↦ Or.inl (by simp [h])) (fun h ↦ Or.inr (Or.inl (by simp [h])))
      · right; right; rw [plugStep_def] at hp; split_ifs at hp with hpi
        · simp only [hpi, ↓reduceIte]
          rcases hp with ⟨ha, _⟩ | ⟨_, rfl⟩
          · exact absurd ha (by decide)
          · rfl
        · simp only [Bool.not_eq_true] at hpi; simp only [hpi, Bool.false_eq_true, ↓reduceIte]
          rcases hp with ⟨ha, _⟩ | ⟨_, rfl⟩
          · exact absurd ha (by decide)
          · rfl
      · rcases (plugStep_mem hp).2 with h | h <;> exact absurd h (by decide)
      · exact absurd hT (by decide)
    · rintro (h | h | h) <;> cases h
      · exact Or.inl ⟨rfl, by decide⟩
      · exact Or.inl ⟨rfl, by decide⟩
      · right; left; refine ⟨rfl, ?_⟩; rw [plugStep_def]; cases L.plugIntersecting i <;> simp
  · simp [show lpV ≠ lpT by decide]

/-- Exact open neighborhood of `(i, lpT)` in `L.graph` when `i ∈ L.linkTriples m`. -/
lemma LoupekineLP1.neighborFinset_lpT_of_mem (L : LoupekineLP1 ℓ σ) {i : Fin ℓ} {m : Fin σ}
    (hi : i ∈ L.linkTriples m) :
    L.graph.neighborFinset (Sum.inl (i, lpT)) =
      {Sum.inl (i, lpP), Sum.inl (i, lpQ), Sum.inr m} := by
  have hiU : i ∈ ⋃ m' : Fin σ, (L.linkTriples m' : Set (Fin ℓ)) := Set.mem_iUnion.mpr ⟨m, hi⟩
  ext w; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  rcases w with ⟨j, b⟩ | m'
  · rw [graph_adj_inl_inl]
    refine ⟨?_, ?_⟩
    · rintro (⟨rfl, hb⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨-, -, hr⟩)
      · have hPQ : b = lpP ∨ b = lpQ := by revert b hb; decide
        exact hPQ.elim (fun h ↦ Or.inl (by simp [h])) (fun h ↦ Or.inr (Or.inl (by simp [h])))
      · rcases (plugStep_mem hp).1 with h | h <;> exact absurd h (by decide)
      · rcases (plugStep_mem hp).2 with h | h <;> exact absurd h (by decide)
      · exact absurd hr (L.repairAdj_not_adj_of_mem i hiU j)
    · rintro (h | h | h) <;> cases h <;> exact Or.inl ⟨rfl, by decide⟩
  · simp only [graph_adj_inl_inr, true_and, reduceCtorEq, false_or, Sum.inr.injEq]
    refine ⟨fun hi' ↦ ?_, fun hEq ↦ hEq ▸ hi⟩
    by_contra hne
    exact Finset.disjoint_left.mp (L.pairwiseDisjoint_linkTriples (Ne.symm hne)) hi hi'

/-- Exact open neighborhood of `(i, lpT)` in `L.graph` when `L.repairAdj.Adj i j`. -/
lemma LoupekineLP1.neighborFinset_lpT_of_repairAdj (L : LoupekineLP1 ℓ σ) {i j : Fin ℓ}
    (hadj : L.repairAdj.Adj i j) :
    L.graph.neighborFinset (Sum.inl (i, lpT)) =
      {Sum.inl (i, lpP), Sum.inl (i, lpQ), Sum.inl (j, lpT)} := by
  have hnotU : i ∉ ⋃ m : Fin σ, (L.linkTriples m : Set (Fin ℓ)) :=
    fun hiU ↦ L.repairAdj_not_adj_of_mem i hiU j hadj
  obtain ⟨j₀, _, huniq⟩ := L.existsUnique_repairAdj_of_notMem i hnotU
  have hj₀ : j = j₀ := huniq j hadj
  ext w; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  rcases w with ⟨j', b⟩ | m
  · rw [graph_adj_inl_inl]
    refine ⟨?_, ?_⟩
    · rintro (⟨rfl, hb⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨-, rfl, hr⟩)
      · have hPQ : b = lpP ∨ b = lpQ := by revert b hb; decide
        exact hPQ.elim (fun h ↦ Or.inl (by simp [h])) (fun h ↦ Or.inr (Or.inl (by simp [h])))
      · rcases (plugStep_mem hp).1 with h | h <;> exact absurd h (by decide)
      · rcases (plugStep_mem hp).2 with h | h <;> exact absurd h (by decide)
      · exact Or.inr (Or.inr (by rw [huniq j' hr, hj₀]))
    · rintro (h | h | h) <;> cases h
      · exact Or.inl ⟨rfl, by decide⟩
      · exact Or.inl ⟨rfl, by decide⟩
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hadj⟩))
  · simp only [graph_adj_inl_inr, true_and, reduceCtorEq, or_false]
    exact ⟨fun hm ↦ absurd (Set.mem_iUnion.mpr ⟨m, hm⟩) hnotU, False.elim⟩

/-- Exact open neighborhood of link-vertex `Sum.inr m` in `L.graph`. -/
lemma LoupekineLP1.neighborFinset_inr (L : LoupekineLP1 ℓ σ) (m : Fin σ) :
    L.graph.neighborFinset (Sum.inr m) =
      (L.linkTriples m).map
        ⟨fun i ↦ Sum.inl (i, lpT), fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).1⟩ := by
  ext w; simp only [mem_neighborFinset, Finset.mem_map]
  rcases w with ⟨i, a⟩ | m'
  · refine ⟨fun ⟨ha, hi⟩ ↦ ⟨i, hi, by subst ha; rfl⟩, ?_⟩
    rintro ⟨i', hi', hEq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj hEq)
    exact ⟨rfl, hi'⟩
  · simp

private lemma inl_ne_inl_of_ne {i : Fin ℓ} {a b : Fin 7} (h : a ≠ b) :
    (Sum.inl (i, a) : LoupekineVert ℓ σ) ≠ Sum.inl (i, b) := by simp [h]

private lemma inl_ne_inl_of_idx_ne {i j : Fin ℓ} (h : i ≠ j) (a b : Fin 7) :
    (Sum.inl (i, a) : LoupekineVert ℓ σ) ≠ Sum.inl (j, b) := by simp [h]

/-- Every $\ell$-$LP_1$-snark graph `L.graph` is `3`-regular. -/
theorem LoupekineLP1.isRegularOfDegree_graph (L : LoupekineLP1 ℓ σ) :
    L.graph.IsRegularOfDegree 3 := by
  have hℓ2 : 2 ≤ ℓ := by have := L.three_le; omega
  rintro (⟨i, b⟩ | m) <;> rw [← L.graph.card_neighborFinset_eq_degree]
  · fin_cases b
    · change (L.graph.neighborFinset (Sum.inl (i, lpP))).card = 3
      rw [L.neighborFinset_lpP i]
      exact card_triple_finset (inl_ne_inl_of_ne (by decide)) (inl_ne_inl_of_ne (by decide))
        (inl_ne_inl_of_ne (by decide))
    · change (L.graph.neighborFinset (Sum.inl (i, lpQ))).card = 3
      rw [L.neighborFinset_lpQ i]
      exact card_triple_finset (inl_ne_inl_of_ne (by decide)) (inl_ne_inl_of_ne (by decide))
        (inl_ne_inl_of_ne (by decide))
    · change (L.graph.neighborFinset (Sum.inl (i, lpR))).card = 3
      rw [L.neighborFinset_lpR i]
      exact card_triple_finset (inl_ne_inl_of_ne (by decide))
        (inl_ne_inl_of_idx_ne (cycPred_ne_self hℓ2 i).symm _ _)
        (inl_ne_inl_of_idx_ne (cycPred_ne_self hℓ2 i).symm _ _)
    · change (L.graph.neighborFinset (Sum.inl (i, lpS))).card = 3
      rw [L.neighborFinset_lpS i]
      exact card_triple_finset (inl_ne_inl_of_ne (by decide))
        (inl_ne_inl_of_idx_ne (cycSucc_ne_self hℓ2 i).symm _ _)
        (inl_ne_inl_of_idx_ne (cycSucc_ne_self hℓ2 i).symm _ _)
    · change (L.graph.neighborFinset (Sum.inl (i, lpT))).card = 3
      by_cases hi : ∃ m : Fin σ, i ∈ L.linkTriples m
      · obtain ⟨m, hm⟩ := hi
        rw [L.neighborFinset_lpT_of_mem hm]
        exact card_triple_finset (inl_ne_inl_of_ne (by decide)) (by simp) (by simp)
      · have hnotU : i ∉ ⋃ m : Fin σ, (L.linkTriples m : Set (Fin ℓ)) := by simpa using hi
        obtain ⟨j, hadj, -⟩ := L.existsUnique_repairAdj_of_notMem i hnotU
        rw [L.neighborFinset_lpT_of_repairAdj hadj]
        exact card_triple_finset (inl_ne_inl_of_ne (by decide))
          (inl_ne_inl_of_idx_ne hadj.ne _ _) (inl_ne_inl_of_idx_ne hadj.ne _ _)
    · change (L.graph.neighborFinset (Sum.inl (i, lpU))).card = 3
      rw [L.neighborFinset_lpU i]
      exact card_triple_finset (inl_ne_inl_of_ne (by decide))
        (inl_ne_inl_of_idx_ne (cycPred_ne_self hℓ2 i).symm _ _)
        (inl_ne_inl_of_idx_ne (cycPred_ne_self hℓ2 i).symm _ _)
    · change (L.graph.neighborFinset (Sum.inl (i, lpV))).card = 3
      rw [L.neighborFinset_lpV i]
      exact card_triple_finset (inl_ne_inl_of_ne (by decide))
        (inl_ne_inl_of_idx_ne (cycSucc_ne_self hℓ2 i).symm _ _)
        (inl_ne_inl_of_idx_ne (cycSucc_ne_self hℓ2 i).symm _ _)
  · rw [L.neighborFinset_inr m, Finset.card_map, L.card_linkTriples m]

/-- Every $\ell$-$LP_1$-snark graph `L.graph` has maximum degree `3`. -/
theorem LoupekineLP1.maxDegree_graph (L : LoupekineLP1 ℓ σ) : L.graph.maxDegree = 3 := by
  have _ : Nonempty (LoupekineVert ℓ σ) := L.nontrivial_vert.to_nonempty
  exact L.isRegularOfDegree_graph.maxDegree_eq

private lemma reachable_block_from_lpP (L : LoupekineLP1 ℓ σ) (i : Fin ℓ) (b : Fin 7) :
    L.graph.Reachable (Sum.inl (i, lpP)) (Sum.inl (i, b)) := by
  have hadj {x y : Fin 7} (h : loupekineBlock.Adj x y) :
      L.graph.Reachable (Sum.inl (i, x)) (Sum.inl (i, y)) :=
    Adj.reachable (Or.inl ⟨rfl, h⟩)
  fin_cases b
  · exact Reachable.refl _
  · exact (hadj (y := lpT) (by decide)).trans (hadj (by decide))
  · exact (hadj (y := lpS) (by decide)).trans (hadj (by decide))
  · exact hadj (by decide)
  · exact hadj (by decide)
  · exact hadj (by decide)
  · exact (hadj (y := lpU) (by decide)).trans (hadj (by decide))

private lemma reachable_cycSucc_lpP (L : LoupekineLP1 ℓ σ) (i : Fin ℓ) :
    L.graph.Reachable (Sum.inl (i, lpP)) (Sum.inl (cycSucc i, lpP)) := by
  let tgt : Fin 7 := if L.plugIntersecting i then lpU else lpR
  have h1 : L.graph.Reachable (Sum.inl (i, lpP)) (Sum.inl (i, lpS)) :=
    reachable_block_from_lpP L i lpS
  have h2 : L.graph.Adj (Sum.inl (i, lpS)) (Sum.inl (cycSucc i, tgt)) := by
    refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    rw [LoupekineLP1.plugStep_def]; dsimp only [tgt]; cases L.plugIntersecting i <;> simp
  exact (h1.trans h2.reachable).trans (reachable_block_from_lpP L (cycSucc i) tgt).symm

/-- Every $\ell$-$LP_1$-snark graph `L.graph` is connected. -/
theorem LoupekineLP1.connected_graph (L : LoupekineLP1 ℓ σ) : L.graph.Connected := by
  have _ : Nonempty (LoupekineVert ℓ σ) := L.nontrivial_vert.to_nonempty
  let i₀ : Fin ℓ := ⟨0, by have := L.three_le; omega⟩
  have hstep : ∀ d : ℕ, L.graph.Reachable (Sum.inl (i₀, lpP))
      (Sum.inl (⟨d % ℓ, Nat.mod_lt _ (by have := L.three_le; omega)⟩, lpP)) := by
    intro d; induction d with
    | zero => simp [i₀]
    | succ d ih =>
      have hEq : cycSucc (⟨d % ℓ, Nat.mod_lt _ (by have := L.three_le; omega)⟩ : Fin ℓ) =
          ⟨(d + 1) % ℓ, Nat.mod_lt _ (by have := L.three_le; omega)⟩ := by
        ext; simp [cycSucc_def]
      exact ih.trans (hEq ▸ reachable_cycSucc_lpP L _)
  have hall : ∀ v : LoupekineVert ℓ σ, L.graph.Reachable (Sum.inl (i₀, lpP)) v := by
    rintro (⟨i, b⟩ | m)
    · have hi : (⟨i.val % ℓ, Nat.mod_lt _ (by have := L.three_le; omega)⟩ : Fin ℓ) = i := by
        ext; exact Nat.mod_eq_of_lt i.isLt
      exact (hi ▸ hstep i.val).trans (reachable_block_from_lpP L i b)
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [L.card_linkTriples m]; omega)
      have hi' : (⟨i.val % ℓ, Nat.mod_lt _ (by have := L.three_le; omega)⟩ : Fin ℓ) = i := by
        ext; exact Nat.mod_eq_of_lt i.isLt
      have hadj : L.graph.Adj (Sum.inl (i, lpT)) (Sum.inr m) := ⟨rfl, hi⟩
      exact ((hi' ▸ hstep i.val).trans (reachable_block_from_lpP L i lpT)).trans hadj.reachable
  exact ⟨fun u v ↦ (hall u).symm.trans (hall v)⟩

end LoupekineLP1API

/-! ### 3. The $\ell$-$LP_0$-Snark Subfamily and Concrete `5`-Block Witnesses -/

/-- An $\ell$-$LP_1$-snark `L` is an **$\ell$-$LP_0$-snark** if every link-vertex connects to three
consecutive basic blocks $\{B_i, B_{i + 1}, B_{i + 2}\}$ and every repairing edge connects two
consecutive basic blocks $t_i t_{i + 1}$. -/
def LoupekineLP1.IsLP0 {ℓ σ : ℕ} (L : LoupekineLP1 ℓ σ) : Prop :=
  (∀ m : Fin σ, ∃ i : Fin ℓ, L.linkTriples m = {i, cycSucc i, cycSucc (cycSucc i)}) ∧
    ∀ i j : Fin ℓ, L.repairAdj.Adj i j → j = cycSucc i ∨ i = cycSucc j

lemma LoupekineLP1.isLP0_def {ℓ σ : ℕ} (L : LoupekineLP1 ℓ σ) :
    L.IsLP0 = ((∀ m : Fin σ, ∃ i : Fin ℓ, L.linkTriples m = {i, cycSucc i, cycSucc (cycSucc i)}) ∧
      ∀ i j : Fin ℓ, L.repairAdj.Adj i j → j = cycSucc i ∨ i = cycSucc j) := rfl

@[grind =] lemma LoupekineLP1.isLP0_iff {ℓ σ : ℕ} {L : LoupekineLP1 ℓ σ} :
    L.IsLP0 ↔ (∀ m : Fin σ, ∃ i : Fin ℓ, L.linkTriples m = {i, cycSucc i, cycSucc (cycSucc i)}) ∧
      ∀ i j : Fin ℓ, L.repairAdj.Adj i j → j = cycSucc i ∨ i = cycSucc j := Iff.rfl

/-- Single-edge simple graph on `Fin 5` joining distinct blocks `u` and `v`. -/
def singleEdgeGraph5 (u v : Fin 5) (huv : u ≠ v) : SimpleGraph (Fin 5) where
  Adj a b := (a = u ∧ b = v) ∨ (a = v ∧ b = u)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩; exacts [huv h, huv h.symm]⟩

/-- Computable decidability of adjacency in `singleEdgeGraph5`. -/
instance decidableRelSingleEdgeGraph5 (u v : Fin 5) (huv : u ≠ v) :
    DecidableRel (singleEdgeGraph5 u v huv).Adj := fun a b ↦ by
  unfold singleEdgeGraph5; dsimp only; infer_instance

/-- Concrete `5`-block $LP_1$-snark with plug-edge pattern `false, true, false, true, false`,
non-consecutive link-triple `{0, 2, 4}`, and repairing edge `{1, 3}`. -/
def lp1FiveNotLP0 : LoupekineLP1 5 1 where
  three_le := by decide
  odd_blocks := ⟨2, rfl⟩
  one_le_links := le_rfl
  odd_links := ⟨0, rfl⟩
  plugIntersecting i := decide (i = 1 ∨ i = 3)
  linkTriples _ := {0, 2, 4}
  card_linkTriples _ := by decide
  pairwiseDisjoint_linkTriples a b hab := absurd (Subsingleton.elim a b) hab
  repairAdj := singleEdgeGraph5 1 3 (by decide)
  repairAdj_not_adj_of_mem i hi j := by
    simp only [Set.mem_iUnion, Finset.mem_coe] at hi
    obtain ⟨_, hi⟩ := hi
    change ¬ ((i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1))
    revert i j hi; decide
  existsUnique_repairAdj_of_notMem i hi := by
    have hi' : i ∉ ({0, 2, 4} : Finset (Fin 5)) := fun h ↦ hi (Set.mem_iUnion.mpr ⟨0, h⟩)
    fin_cases i
    · exact absurd (by decide) hi'
    · exact ⟨3, by decide, fun j hj ↦ by revert j hj; decide⟩
    · exact absurd (by decide) hi'
    · exact ⟨1, by decide, fun j hj ↦ by revert j hj; decide⟩
    · exact absurd (by decide) hi'

/-- The `5`-block $LP_1$-snark `lp1FiveNotLP0` is not an $LP_0$-snark. -/
theorem not_isLP0_lp1FiveNotLP0 : ¬ lp1FiveNotLP0.IsLP0 := by
  intro ⟨hlink, _⟩
  obtain ⟨i, hi⟩ := hlink 0
  have hi' : ({0, 2, 4} : Finset (Fin 5)) = {i, cycSucc i, cycSucc (cycSucc i)} := hi
  clear hlink hi
  revert i hi'; decide

/-- Concrete `5`-block $LP_0$-snark with plug-edge pattern `false, true, false, true, false`,
consecutive link-triple `{0, 1, 2}`, and repairing edge `{3, 4}`. -/
def lp0FiveExample : LoupekineLP1 5 1 where
  three_le := by decide
  odd_blocks := ⟨2, rfl⟩
  one_le_links := le_rfl
  odd_links := ⟨0, rfl⟩
  plugIntersecting i := decide (i = 1 ∨ i = 3)
  linkTriples _ := {0, 1, 2}
  card_linkTriples _ := by decide
  pairwiseDisjoint_linkTriples a b hab := absurd (Subsingleton.elim a b) hab
  repairAdj := singleEdgeGraph5 3 4 (by decide)
  repairAdj_not_adj_of_mem i hi j := by
    simp only [Set.mem_iUnion, Finset.mem_coe] at hi
    obtain ⟨_, hi⟩ := hi
    change ¬ ((i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3))
    revert i j hi; decide
  existsUnique_repairAdj_of_notMem i hi := by
    have hi' : i ∉ ({0, 1, 2} : Finset (Fin 5)) := fun h ↦ hi (Set.mem_iUnion.mpr ⟨0, h⟩)
    fin_cases i
    · exact absurd (by decide) hi'
    · exact absurd (by decide) hi'
    · exact absurd (by decide) hi'
    · exact ⟨4, by decide, fun j hj ↦ by revert j hj; decide⟩
    · exact ⟨3, by decide, fun j hj ↦ by revert j hj; decide⟩

/-- The `5`-block snark `lp0FiveExample` is a genuine $LP_0$-snark. -/
theorem isLP0_lp0FiveExample : lp0FiveExample.IsLP0 := by
  refine ⟨fun _ ↦ ⟨0, ?_⟩, fun i j hadj ↦ ?_⟩
  · change ({0, 1, 2} : Finset (Fin 5)) = {0, cycSucc 0, cycSucc (cycSucc 0)}; decide
  · have hadj' : (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) := hadj
    clear hadj
    revert i j hadj'; decide

/-- Strictness of the $LP_0 \subsetneq LP_1$ inclusion: there exists an $LP_1$-snark that is not an
$LP_0$-snark, while $LP_0$-snarks also exist at the same parameters `(5, 1)`. -/
theorem exists_loupekineLP1_not_isLP0 :
    (∃ L : LoupekineLP1 5 1, ¬ L.IsLP0) ∧ ∃ L₀ : LoupekineLP1 5 1, L₀.IsLP0 :=
  ⟨⟨lp1FiveNotLP0, not_isLP0_lp1FiveNotLP0⟩, ⟨lp0FiveExample, isLP0_lp0FiveExample⟩⟩

/-! ### 4. Double and Triple Gadget Decomposition of $\ell$-$LP_0$-Snarks -/

section Gadgets

variable {ℓ σ : ℕ}

/-- Starting block `i` of the `m`-th triple gadget `{i, cycSucc i, cycSucc (cycSucc i)}` of an
$\ell$-$LP_0$-snark `L`. -/
noncomputable def LoupekineLP1.tripleStart {L : LoupekineLP1 ℓ σ} (hL : L.IsLP0) (m : Fin σ) :
    Fin ℓ :=
  (hL.1 m).choose

/-- `L.linkTriples m` equals the `3` consecutive blocks starting at `L.tripleStart hL m`. -/
theorem LoupekineLP1.linkTriples_eq_tripleStart {L : LoupekineLP1 ℓ σ} (hL : L.IsLP0) (m : Fin σ) :
    L.linkTriples m =
      {L.tripleStart hL m, cycSucc (L.tripleStart hL m),
        cycSucc (cycSucc (L.tripleStart hL m))} :=
  (hL.1 m).choose_spec

/-- Distinct triple gadgets have distinct starting blocks, and middle blocks
`cycSucc (L.tripleStart hL m)` are injective in `m`. -/
theorem LoupekineLP1.tripleStart_injective {L : LoupekineLP1 ℓ σ} (hL : L.IsLP0) :
    Function.Injective (L.tripleStart hL) := by
  intro m₁ m₂ hEq
  by_contra hne
  have hmem₁ : L.tripleStart hL m₁ ∈ L.linkTriples m₁ := by
    rw [L.linkTriples_eq_tripleStart hL m₁]; simp
  have hmem₂ : L.tripleStart hL m₁ ∈ L.linkTriples m₂ := by
    rw [hEq, L.linkTriples_eq_tripleStart hL m₂]; simp
  exact Finset.disjoint_left.mp (L.pairwiseDisjoint_linkTriples hne) hmem₁ hmem₂

/-- Finset of starting blocks `j` of double gadgets `{j, cycSucc j}` of `L`, consisting of all
`j : Fin ℓ` linked to `cycSucc j` by a repairing edge. -/
noncomputable def LoupekineLP1.doubleStarts (L : LoupekineLP1 ℓ σ) : Finset (Fin ℓ) := by
  classical exact Finset.univ.filter fun j ↦ L.repairAdj.Adj j (cycSucc j)

@[simp, grind =] lemma LoupekineLP1.mem_doubleStarts {L : LoupekineLP1 ℓ σ} {j : Fin ℓ} :
    j ∈ L.doubleStarts ↔ L.repairAdj.Adj j (cycSucc j) := by
  classical simp [LoupekineLP1.doubleStarts]

/-- If `j ∈ L.doubleStarts`, then `cycSucc j ∉ L.doubleStarts`. -/
theorem LoupekineLP1.cycSucc_notMem_doubleStarts (L : LoupekineLP1 ℓ σ) {j : Fin ℓ}
    (hj : j ∈ L.doubleStarts) : cycSucc j ∉ L.doubleStarts := by
  rw [mem_doubleStarts] at hj ⊢
  intro hsucc
  have hnotU : cycSucc j ∉ ⋃ m : Fin σ, (L.linkTriples m : Set (Fin ℓ)) :=
    fun hU ↦ L.repairAdj_not_adj_of_mem (cycSucc j) hU j hj.symm
  obtain ⟨w, -, huniq⟩ := L.existsUnique_repairAdj_of_notMem (cycSucc j) hnotU
  have h1 : j = w := huniq j hj.symm
  have h2 : cycSucc (cycSucc j) = w := huniq (cycSucc (cycSucc j)) hsucc
  exact cycSucc_cycSucc_ne_self L.three_le j (h2.trans h1.symm)

/-- If `j ∈ L.doubleStarts`, neither `j` nor `cycSucc j` belongs to any `L.linkTriples m`. -/
theorem LoupekineLP1.notMem_linkTriples_of_mem_doubleStarts (L : LoupekineLP1 ℓ σ) {j : Fin ℓ}
    (hj : j ∈ L.doubleStarts) (m : Fin σ) :
    j ∉ L.linkTriples m ∧ cycSucc j ∉ L.linkTriples m := by
  rw [mem_doubleStarts] at hj
  exact ⟨fun hm ↦ L.repairAdj_not_adj_of_mem j (Set.mem_iUnion.mpr ⟨m, hm⟩) (cycSucc j) hj,
    fun hm ↦ L.repairAdj_not_adj_of_mem (cycSucc j) (Set.mem_iUnion.mpr ⟨m, hm⟩) j hj.symm⟩

/-- Distinct double gadgets `{j₁, cycSucc j₁}` and `{j₂, cycSucc j₂}` are disjoint. -/
theorem LoupekineLP1.disjoint_doubleGadget (L : LoupekineLP1 ℓ σ) {j₁ j₂ : Fin ℓ}
    (hj₁ : j₁ ∈ L.doubleStarts) (hj₂ : j₂ ∈ L.doubleStarts) (hne : j₁ ≠ j₂) :
    Disjoint ({j₁, cycSucc j₁} : Finset (Fin ℓ)) {j₂, cycSucc j₂} := by
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
  rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
  · exact hne h
  · exact L.cycSucc_notMem_doubleStarts hj₂ (h ▸ hj₁)
  · exact L.cycSucc_notMem_doubleStarts hj₁ (h.symm ▸ hj₂)
  · exact hne (cycSucc_injective h)

/-- In any $\ell$-$LP_0$-snark `L`, every block not in any `L.linkTriples m` belongs to
`{j, cycSucc j}` for some `j ∈ L.doubleStarts`. -/
theorem LoupekineLP1.mem_doubleStarts_or_cycPred_mem {L : LoupekineLP1 ℓ σ} (hL : L.IsLP0)
    {b : Fin ℓ} (hb : ∀ m : Fin σ, b ∉ L.linkTriples m) :
    b ∈ L.doubleStarts ∨ cycPred b ∈ L.doubleStarts := by
  have hnotU : b ∉ ⋃ m : Fin σ, (L.linkTriples m : Set (Fin ℓ)) := by simpa using hb
  obtain ⟨c, hadj, -⟩ := L.existsUnique_repairAdj_of_notMem b hnotU
  rcases hL.2 b c hadj with rfl | rfl
  · exact Or.inl (L.mem_doubleStarts.mpr hadj)
  · rw [cycPred_cycSucc]
    exact Or.inr (L.mem_doubleStarts.mpr hadj.symm)

/-- Gadget block-count identity $2 p_2 + 3 \sigma = \ell$ for any $\ell$-$LP_0$-snark `L`, where
$p_2 = |\mathrm{doubleStarts}(L)|$ is the number of double gadgets and $p_3 = \sigma$ is the number
of triple gadgets. -/
theorem LoupekineLP1.two_mul_card_doubleStarts_add_three_mul_eq {L : LoupekineLP1 ℓ σ}
    (hL : L.IsLP0) :
    2 * L.doubleStarts.card + 3 * σ = ℓ := by
  have hℓ2 : 2 ≤ ℓ := by have := L.three_le; omega
  let D : Finset (Fin ℓ) := L.doubleStarts.biUnion fun j ↦ {j, cycSucc j}
  let T : Finset (Fin ℓ) := Finset.univ.biUnion L.linkTriples
  have hDT_disj : Disjoint D T := by
    refine Finset.disjoint_left.mpr fun b hbD hbT ↦ ?_
    simp only [D, T, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_univ, true_and] at hbD hbT
    obtain ⟨j, hj, rfl | rfl⟩ := hbD <;> obtain ⟨m, hm⟩ := hbT
    · exact (L.notMem_linkTriples_of_mem_doubleStarts hj m).1 hm
    · exact (L.notMem_linkTriples_of_mem_doubleStarts hj m).2 hm
  have hDT_univ : D ∪ T = Finset.univ := by
    ext b; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hbT : b ∈ T
    · exact Or.inr hbT
    · left
      have hnot : ∀ m : Fin σ, b ∉ L.linkTriples m := fun m hm ↦
        hbT (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m, hm⟩)
      rcases L.mem_doubleStarts_or_cycPred_mem hL hnot with hb | hb
      · exact Finset.mem_biUnion.mpr ⟨b, hb, by simp⟩
      · exact Finset.mem_biUnion.mpr ⟨cycPred b, hb, by simp [cycSucc_cycPred]⟩
  have hD_card : D.card = 2 * L.doubleStarts.card := by
    rw [Finset.card_biUnion (fun j₁ hj₁ j₂ hj₂ hne ↦ L.disjoint_doubleGadget hj₁ hj₂ hne),
      Finset.sum_congr rfl fun j _ ↦ Finset.card_pair (cycSucc_ne_self hℓ2 j).symm,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hT_card : T.card = 3 * σ := by
    rw [Finset.card_biUnion (fun _ _ _ _ hne ↦ L.pairwiseDisjoint_linkTriples hne),
      Finset.sum_congr rfl fun m _ ↦ L.card_linkTriples m, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm]
  have hcard := congrArg Finset.card hDT_univ
  rw [Finset.card_union_of_disjoint hDT_disj, hD_card, hT_card, Finset.card_univ,
    Fintype.card_fin] at hcard
  exact hcard

end Gadgets

end Papers.arxiv_2406_11688
