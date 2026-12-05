module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luka Podrug, "Horadam cubes",
   arXiv:2410.03193, https://arxiv.org/abs/2410.03193. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03193.Defs
public import PaperLib.Combinatorics.SimpleGraph.FibonacciCubeDecomp
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Tactic

/-!
# Canonical Decomposition, Bipartivity, and Fibonacci Specialization

This module formalizes Theorem 1, Theorem 2, and the Fibonacci cube specialization from Sections 2
and 3 of Luka Podrug, *"Horadam cubes"* (`arXiv:2410.03193v1`), under standard Lean axioms (the
grid decomposition and quotient Theorem 3 appear in `GridQuotient.lean`):

* **Canonical decomposition and induced block embeddings (Theorem 1)**: prefix induced subgraph
  embeddings `horadamHeadSingleEmb`, `horadamHeadPairEmb`, `horadamHeadSingleProdEmb`
  ($P_a \square \Pi^{a,b}_{n+1} \hookrightarrow \Pi^{a,b}_{n+2}$), and `horadamHeadPairProdEmb`
  ($P_b \square \Pi^{a,b}_n \hookrightarrow \Pi^{a,b}_{n+2}$), together with the complete edge
  and cross-edge characterization `horadamCube_decomp_adj_iff` and `horadamCube_decomp_cross_edges`,
  plus the corresponding suffix (`snoc`) induced embeddings and decomposition
  `horadamCube_snoc_decomp_adj_iff`.
* **Bipartivity (Theorem 2)**: the coordinate-sum parity coloring `horadamColoring`, its properness
  `horadamColoring_proper`, and `isBipartite_horadamCube`.
* **Fibonacci cube specialization**: graph isomorphisms `horadamOneOneIsoFibonacciCubeZero`
  ($\Pi^{1,1}_0 \simeq_g \Gamma_0$) and `horadamOneOneIsoFibonacciCubeSucc`
  ($\Pi^{1,1}_{n+1} \simeq_g \Gamma_n$).

## Main declarations

* `Papers.arxiv_2410_03193.horadamHeadSingleEmb`, `Papers.arxiv_2410_03193.horadamHeadPairEmb`,
  `Papers.arxiv_2410_03193.horadamHeadSingleProdEmb`,
  `Papers.arxiv_2410_03193.horadamHeadPairProdEmb`,
  `Papers.arxiv_2410_03193.horadamCube_decomp_adj_iff`,
  `Papers.arxiv_2410_03193.horadamCube_decomp_cross_edges`
* `Papers.arxiv_2410_03193.horadamSnocSingleEmb`, `Papers.arxiv_2410_03193.horadamSnocPairEmb`,
  `Papers.arxiv_2410_03193.horadamSnocSingleProdEmb`,
  `Papers.arxiv_2410_03193.horadamSnocPairProdEmb`,
  `Papers.arxiv_2410_03193.horadamCube_snoc_decomp_adj_iff`,
  `Papers.arxiv_2410_03193.horadamCube_snoc_decomp_cross_edges`
* `Papers.arxiv_2410_03193.horadamColoring`, `Papers.arxiv_2410_03193.horadamColoring_proper`,
  `Papers.arxiv_2410_03193.isBipartite_horadamCube`
* `Papers.arxiv_2410_03193.horadamOneOneIsoFibonacciCubeZero`,
  `Papers.arxiv_2410_03193.horadamOneOneIsoFibonacciCubeSucc`

## Source correspondence

Corresponds to Section 2 line 132 and Section 3 lines 298–445 of
`main.tex` (`arXiv:2410.03193v1`), including Theorem 1, Figure 3, Theorem 2 (bipartivity), and
Figure 4.

## Formalization notes

In Section 2 line 132, the Fibonacci specialization corresponds to $\Pi^{1,1}_0 \simeq_g \Gamma_0$
and $\Pi^{1,1}_{n+1} \simeq_g \Gamma_n$ (dropping the forced leading `0`).
-/

public section

namespace Papers.arxiv_2410_03193

open SimpleGraph

/-! ### 1. Canonical decomposition and induced block subgraphs (Theorem 1) -/

private lemma one_le_of_fin {n : ℕ} (x : Fin n) : 1 ≤ n :=
  Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)

private lemma horadamVertex_zero_lt {a b n : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n)
    (w : HoradamVertex a b n) : w.1 ⟨0, hn⟩ < a := by
  have hw := (isHoradamList_ofFn_iff ha w.1).mp w.2
  by_contra hge
  push Not at hge
  obtain ⟨j, hj, _⟩ := hw.2 ⟨0, hn⟩ hge
  dsimp only at hj
  omega

private lemma horadamVertex_head_lt {a b n : ℕ} (ha : 1 ≤ a) (w : HoradamVertex a b (n + 1)) :
    w.1 0 < a :=
  horadamVertex_zero_lt ha (Nat.succ_pos n) w

private lemma horadamConsSingle_adj_iff {a b m x₁ x₂ : ℕ} (hx₁ : x₁ < a) (hx₂ : x₂ < a)
    (u v : HoradamVertex a b m) :
    (horadamCube a b (m + 1)).Adj (horadamVertexConsSingle hx₁ u)
        (horadamVertexConsSingle hx₂ v) ↔
      (pathGraph a □ horadamCube a b m).Adj (⟨x₁, hx₁⟩, u) (⟨x₂, hx₂⟩, v) := by
  simp only [horadamCube_adj, boxProd_adj, pathGraph_adj, horadamVertexConsSingle_apply,
    Fin.ext_iff, Subtype.ext_iff, funext_iff]
  constructor
  · rintro ⟨i, hi, hj⟩
    cases i using Fin.cases with
    | zero =>
      exact Or.inl ⟨by simpa using hi, fun k ↦ by simpa using hj k.succ (Fin.succ_ne_zero k)⟩
    | succ k =>
      refine Or.inr ⟨⟨k, by simpa using hi, fun j hne ↦ ?_⟩, ?_⟩
      · simpa using hj j.succ (Fin.succ_injective _ |>.ne hne)
      · simpa using hj 0 (Fin.succ_ne_zero k).symm
  · rintro (⟨hx, huv⟩ | ⟨⟨k, hk, hj⟩, hx⟩)
    · refine ⟨0, by simpa using hx, fun j hne ↦ ?_⟩
      cases j using Fin.cases with
      | zero => exact False.elim (hne rfl)
      | succ k => simpa using huv k
    · refine ⟨k.succ, by simpa using hk, fun j hne ↦ ?_⟩
      cases j using Fin.cases with
      | zero => simpa using hx
      | succ m' => simpa using hj m' (fun h ↦ hne (congrArg Fin.succ h))

private lemma horadamConsPair_adj_iff {a b n : ℕ} (y₁ y₂ : Fin b) (u v : HoradamVertex a b n) :
    (horadamCube a b (n + 2)).Adj
        (horadamVertexConsPair (Nat.le_add_right a y₁.val) (Nat.add_lt_add_left y₁.isLt a) u)
        (horadamVertexConsPair (Nat.le_add_right a y₂.val) (Nat.add_lt_add_left y₂.isLt a) v) ↔
      (pathGraph b □ horadamCube a b n).Adj (y₁, u) (y₂, v) := by
  simp only [horadamCube_adj, boxProd_adj, pathGraph_adj, horadamVertexConsPair_apply,
    Fin.ext_iff, Subtype.ext_iff, funext_iff]
  constructor
  · rintro ⟨i, hi, hj⟩
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero] at hi; omega
    | succ k =>
      cases k using Fin.cases with
      | zero =>
        refine Or.inl ⟨by simp only [Fin.cons_succ, Fin.cons_zero] at hi; omega, fun m ↦ ?_⟩
        simpa using hj m.succ.succ (Fin.succ_injective _ |>.ne (Fin.succ_ne_zero m))
      | succ m =>
        refine Or.inr ⟨⟨m, by simpa using hi, fun j hne ↦ ?_⟩, ?_⟩
        · simpa using hj j.succ.succ (fun h ↦ hne (Fin.succ_injective _ (Fin.succ_injective _ h)))
        · have h1 := hj (Fin.succ 0) (Fin.succ_injective _ |>.ne (Fin.succ_ne_zero m).symm)
          simp only [Fin.cons_succ, Fin.cons_zero] at h1
          omega
  · rintro (⟨hy, huv⟩ | ⟨⟨m, hm, hj⟩, hy⟩)
    · refine ⟨Fin.succ 0, by simp only [Fin.cons_succ, Fin.cons_zero]; omega, fun j hne ↦ ?_⟩
      cases j using Fin.cases with
      | zero => simp
      | succ k =>
        cases k using Fin.cases with
        | zero => exact False.elim (hne rfl)
        | succ m => simpa using huv m
    · refine ⟨m.succ.succ, by simpa using hm, fun j hne ↦ ?_⟩
      cases j using Fin.cases with
      | zero => simp
      | succ k =>
        cases k using Fin.cases with
        | zero => simp only [Fin.cons_succ, Fin.cons_zero]; omega
        | succ m' => simpa using hj m' (fun h ↦ hne (congrArg (fun t : Fin n ↦ t.succ.succ) h))

private lemma horadamSnocSingle_adj_iff {a b m x₁ x₂ : ℕ} (hx₁ : x₁ < a) (hx₂ : x₂ < a)
    (u v : HoradamVertex a b m) :
    (horadamCube a b (m + 1)).Adj (horadamVertexSnocSingle hx₁ u)
        (horadamVertexSnocSingle hx₂ v) ↔
      (horadamCube a b m □ pathGraph a).Adj (u, ⟨x₁, hx₁⟩) (v, ⟨x₂, hx₂⟩) := by
  simp only [horadamCube_adj, boxProd_adj, pathGraph_adj, horadamVertexSnocSingle_apply,
    Fin.ext_iff, Subtype.ext_iff, funext_iff]
  constructor
  · rintro ⟨i, hi, hj⟩
    cases i using Fin.lastCases with
    | last =>
      exact Or.inr ⟨by simpa using hi, fun k ↦ by
        simpa using hj k.castSucc (Fin.castSucc_lt_last k).ne⟩
    | cast k =>
      refine Or.inl ⟨⟨k, by simpa using hi, fun j hne ↦ ?_⟩, ?_⟩
      · simpa using hj j.castSucc (Fin.castSucc_injective _ |>.ne hne)
      · simpa using hj (Fin.last m) (Fin.castSucc_lt_last k).ne.symm
  · rintro (⟨⟨k, hk, hj⟩, hx⟩ | ⟨hx, huv⟩)
    · refine ⟨k.castSucc, by simpa using hk, fun j hne ↦ ?_⟩
      cases j using Fin.lastCases with
      | last => simpa using hx
      | cast m' => simpa using hj m' (fun h ↦ hne (congrArg Fin.castSucc h))
    · refine ⟨Fin.last m, by simpa using hx, fun j hne ↦ ?_⟩
      cases j using Fin.lastCases with
      | last => exact False.elim (hne rfl)
      | cast k => simpa using huv k

private lemma horadamSnocPair_adj_iff {a b n : ℕ} (y₁ y₂ : Fin b) (u v : HoradamVertex a b n) :
    (horadamCube a b (n + 2)).Adj
        (horadamVertexSnocPair (Nat.le_add_right a y₁.val) (Nat.add_lt_add_left y₁.isLt a) u)
        (horadamVertexSnocPair (Nat.le_add_right a y₂.val) (Nat.add_lt_add_left y₂.isLt a) v) ↔
      (horadamCube a b n □ pathGraph b).Adj (u, y₁) (v, y₂) := by
  simp only [horadamCube_adj, boxProd_adj, pathGraph_adj, horadamVertexSnocPair_apply,
    Fin.ext_iff, Subtype.ext_iff, funext_iff]
  constructor
  · rintro ⟨i, hi, hj⟩
    cases i using Fin.lastCases with
    | last =>
      refine Or.inr ⟨by simp only [Fin.snoc_last] at hi; omega, fun m ↦ ?_⟩
      simpa using hj m.castSucc.castSucc (Fin.castSucc_lt_last _).ne
    | cast k =>
      cases k using Fin.lastCases with
      | last => simp only [Fin.snoc_castSucc, Fin.snoc_last] at hi; omega
      | cast m =>
        refine Or.inl ⟨⟨m, by simpa using hi, fun j hne ↦ ?_⟩, ?_⟩
        · simpa using hj j.castSucc.castSucc
            (fun h ↦ hne (Fin.castSucc_injective _ (Fin.castSucc_injective _ h)))
        · have hl := hj (Fin.last (n + 1)) (Fin.castSucc_lt_last _).ne.symm
          simp only [Fin.snoc_last] at hl
          omega
  · rintro (⟨⟨m, hm, hj⟩, hy⟩ | ⟨hy, huv⟩)
    · refine ⟨m.castSucc.castSucc, by simpa using hm, fun j hne ↦ ?_⟩
      cases j using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; omega
      | cast k =>
        cases k using Fin.lastCases with
        | last => simp
        | cast m' =>
          simpa using hj m' (fun h ↦ hne (congrArg (fun t : Fin n ↦ t.castSucc.castSucc) h))
    · refine ⟨Fin.last (n + 1), by simp only [Fin.snoc_last]; omega, fun j hne ↦ ?_⟩
      cases j using Fin.lastCases with
      | last => exact False.elim (hne rfl)
      | cast k =>
        cases k using Fin.lastCases with
        | last => simp
        | cast m => simpa using huv m

/-- Prefix induced subgraph embedding $P_a \square \Pi^{a,b}_{n+1} \hookrightarrow \Pi^{a,b}_{n+2}$
sending `(k, α)` to `kα`. -/
def horadamHeadSingleProdEmb (a b n : ℕ) :
    (pathGraph a □ horadamCube a b (n + 1)) ↪g horadamCube a b (n + 2) where
  toFun p := horadamVertexConsSingle p.1.isLt p.2
  inj' p₁ p₂ h := by
    have h' := congrArg (horadamVertexDecompEquiv a b n) h
    rw [horadamVertexDecompEquiv_apply_consSingle, horadamVertexDecompEquiv_apply_consSingle] at h'
    exact Sum.inl.inj h'
  map_rel_iff' {p₁ p₂} := horadamConsSingle_adj_iff p₁.1.isLt p₂.1.isLt p₁.2 p₂.2

/-- Definitional unfolding of `horadamHeadSingleProdEmb`. -/
theorem horadamHeadSingleProdEmb_def (a b n : ℕ) (p : Fin a × HoradamVertex a b (n + 1)) :
    horadamHeadSingleProdEmb a b n p = horadamVertexConsSingle p.1.isLt p.2 := by rfl

@[simp, grind =]
theorem horadamHeadSingleProdEmb_apply (a b n : ℕ) (k : Fin a) (w : HoradamVertex a b (n + 1)) :
    horadamHeadSingleProdEmb a b n (k, w) = horadamVertexConsSingle k.isLt w := by rfl

/-- Induced subgraph embedding $k \Pi^{a,b}_{n+1} \hookrightarrow \Pi^{a,b}_{n+2}$ sending
$\alpha \mapsto k\alpha$ for $k < a$. -/
def horadamHeadSingleEmb {a b n : ℕ} (k : Fin a) :
    horadamCube a b (n + 1) ↪g horadamCube a b (n + 2) :=
  (horadamHeadSingleProdEmb a b n).comp (boxProdRight (pathGraph a) (horadamCube a b (n + 1)) k)

/-- Definitional unfolding of `horadamHeadSingleEmb`. -/
theorem horadamHeadSingleEmb_def {a b n : ℕ} (k : Fin a) (w : HoradamVertex a b (n + 1)) :
    horadamHeadSingleEmb k w = horadamVertexConsSingle k.isLt w := by rfl

@[simp, grind =]
theorem horadamHeadSingleEmb_apply {a b n : ℕ} (k : Fin a) (w : HoradamVertex a b (n + 1)) :
    horadamHeadSingleEmb k w = horadamVertexConsSingle k.isLt w := by rfl

/-- Prefix induced subgraph embedding $P_b \square \Pi^{a,b}_n \hookrightarrow \Pi^{a,b}_{n+2}$
sending `(l, β)` to `0(a+l)β`. -/
def horadamHeadPairProdEmb (a b n : ℕ) :
    (pathGraph b □ horadamCube a b n) ↪g horadamCube a b (n + 2) where
  toFun p :=
    horadamVertexConsPair (Nat.le_add_right a p.1.val) (Nat.add_lt_add_left p.1.isLt a) p.2
  inj' p₁ p₂ h := by
    have h' := congrArg (horadamVertexDecompEquiv a b n) h
    rw [horadamVertexDecompEquiv_apply_consPair, horadamVertexDecompEquiv_apply_consPair] at h'
    have h'' := Prod.ext_iff.mp (Sum.inr.inj h')
    have h1 := congrArg Fin.val h''.1
    dsimp only at h1
    exact Prod.ext (Fin.ext (by omega)) h''.2
  map_rel_iff' {p₁ p₂} := horadamConsPair_adj_iff p₁.1 p₂.1 p₁.2 p₂.2

/-- Definitional unfolding of `horadamHeadPairProdEmb`. -/
theorem horadamHeadPairProdEmb_def (a b n : ℕ) (p : Fin b × HoradamVertex a b n) :
    horadamHeadPairProdEmb a b n p =
      horadamVertexConsPair (Nat.le_add_right a p.1.val)
        (Nat.add_lt_add_left p.1.isLt a) p.2 := by rfl

@[simp, grind =]
theorem horadamHeadPairProdEmb_apply (a b n : ℕ) (l : Fin b) (w : HoradamVertex a b n) :
    horadamHeadPairProdEmb a b n (l, w) =
      horadamVertexConsPair (Nat.le_add_right a l.val) (Nat.add_lt_add_left l.isLt a) w := by rfl

/-- Induced subgraph embedding $0(a+l) \Pi^{a,b}_n \hookrightarrow \Pi^{a,b}_{n+2}$ sending
$\beta \mapsto 0(a+l)\beta$ for $l < b$. -/
def horadamHeadPairEmb {a b n : ℕ} (l : Fin b) :
    horadamCube a b n ↪g horadamCube a b (n + 2) :=
  (horadamHeadPairProdEmb a b n).comp (boxProdRight (pathGraph b) (horadamCube a b n) l)

/-- Definitional unfolding of `horadamHeadPairEmb`. -/
theorem horadamHeadPairEmb_def {a b n : ℕ} (l : Fin b) (w : HoradamVertex a b n) :
    horadamHeadPairEmb l w =
      horadamVertexConsPair (Nat.le_add_right a l.val) (Nat.add_lt_add_left l.isLt a) w := by rfl

@[simp, grind =]
theorem horadamHeadPairEmb_apply {a b n : ℕ} (l : Fin b) (w : HoradamVertex a b n) :
    horadamHeadPairEmb l w =
      horadamVertexConsPair (Nat.le_add_right a l.val) (Nat.add_lt_add_left l.isLt a) w := by rfl

/-- Exact characterization of cross edges between $k \Pi^{a,b}_{n+1}$ and $0(a+l) \Pi^{a,b}_n$:
they form a matching between `0 (a - 1) w` and `0 a w` for $a, b \ge 1$. -/
theorem horadamCube_decomp_cross_edges (a b n : ℕ) (x : Fin a) (w₁ : HoradamVertex a b (n + 1))
    (y : Fin b) (w₂ : HoradamVertex a b n) :
    (horadamCube a b (n + 2)).Adj (horadamVertexConsSingle x.isLt w₁)
        (horadamVertexConsPair (Nat.le_add_right a y.val) (Nat.add_lt_add_left y.isLt a) w₂) ↔
      ∃ (ha : 1 ≤ a) (hb : 1 ≤ b),
        x = ⟨0, ha⟩ ∧ y = ⟨0, hb⟩ ∧
          w₁ = horadamVertexConsSingle (Nat.sub_lt ha zero_lt_one) w₂ := by
  have ha : 1 ≤ a := one_le_of_fin x
  have hb : 1 ≤ b := one_le_of_fin y
  have hw₁0 : w₁.1 0 < a := horadamVertex_head_lt ha w₁
  simp only [horadamCube_adj, horadamVertexConsSingle_apply, horadamVertexConsPair_apply]
  constructor
  · rintro ⟨i, hi, hj⟩
    have hi1 : i = Fin.succ 0 := by
      by_contra hne
      have h1 := hj (Fin.succ 0) (Ne.symm hne)
      simp only [Fin.cons_succ, Fin.cons_zero] at h1
      omega
    subst hi1
    have h0 := hj 0 (Fin.succ_ne_zero 0).symm
    simp only [Fin.cons_zero] at h0
    simp only [Fin.cons_succ, Fin.cons_zero] at hi
    refine ⟨ha, hb, Fin.ext h0, Fin.ext (by dsimp only; omega), Subtype.ext ?_⟩
    rw [horadamVertexConsSingle_def]
    ext k
    cases k using Fin.cases with
    | zero => simp only [Fin.cons_zero]; omega
    | succ m =>
      have hm := hj m.succ.succ (Fin.succ_injective _ |>.ne (Fin.succ_ne_zero m))
      simpa using hm
  · rintro ⟨_, _, hx, hy, hw₁⟩
    subst hw₁
    have hx0 : x.val = 0 := congrArg Fin.val hx
    have hy0 : y.val = 0 := congrArg Fin.val hy
    refine ⟨Fin.succ 0, ?_, fun j hne ↦ ?_⟩
    · simp only [Fin.cons_succ, Fin.cons_zero, horadamVertexConsSingle_apply]; omega
    · cases j using Fin.cases with
      | zero => simp [hx0]
      | succ k =>
        cases k using Fin.cases with
        | zero => exact False.elim (hne rfl)
        | succ m => simp

/-- Cross-edge characterization specialized to explicit bounds `ha : 1 ≤ a` and `hb : 1 ≤ b`. -/
theorem horadamCube_consSingle_adj_consPair_iff {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (x : Fin a) (w₁ : HoradamVertex a b (n + 1)) (y : Fin b) (w₂ : HoradamVertex a b n) :
    (horadamCube a b (n + 2)).Adj (horadamVertexConsSingle x.isLt w₁)
        (horadamVertexConsPair (Nat.le_add_right a y.val) (Nat.add_lt_add_left y.isLt a) w₂) ↔
      x = ⟨0, ha⟩ ∧ y = ⟨0, hb⟩ ∧
        w₁ = horadamVertexConsSingle (Nat.sub_lt ha zero_lt_one) w₂ := by
  rw [horadamCube_decomp_cross_edges]
  exact ⟨fun ⟨_, _, hx, hy, hw⟩ ↦ ⟨hx, hy, hw⟩, fun ⟨hx, hy, hw⟩ ↦ ⟨ha, hb, hx, hy, hw⟩⟩

/-- **Theorem 1 (Canonical decomposition of $\Pi^{a,b}_{n+2}$)**: across
`e := horadamVertexDecompEquiv a b n`, two vertices are adjacent in `horadamCube a b (n + 2)` if
and only if either they are adjacent in the disjoint union
`(pathGraph a □ horadamCube a b (n + 1)) ⊕g (pathGraph b □ horadamCube a b n)`, or they form a
cross edge `0 (a - 1) w ~ 0 a w` (when `1 ≤ a` and `1 ≤ b`). -/
theorem horadamCube_decomp_adj_iff (a b n : ℕ) (u v : HoradamVertex a b (n + 2)) :
    let e := horadamVertexDecompEquiv a b n
    (horadamCube a b (n + 2)).Adj u v ↔
      ((pathGraph a □ horadamCube a b (n + 1)) ⊕g
          (pathGraph b □ horadamCube a b n)).Adj (e u) (e v) ∨
        ∃ (ha : 1 ≤ a) (hb : 1 ≤ b) (w : HoradamVertex a b n),
          s(e u, e v) =
            s(Sum.inl (⟨0, ha⟩, horadamVertexConsSingle (Nat.sub_lt ha zero_lt_one) w),
              Sum.inr (⟨0, hb⟩, w)) := by
  dsimp only
  set e := horadamVertexDecompEquiv a b n
  have hu : u = e.symm (e u) := (e.symm_apply_apply u).symm
  have hv : v = e.symm (e v) := (e.symm_apply_apply v).symm
  rcases h1 : e u with ⟨x₁, w₁⟩ | ⟨y₁, w₁⟩ <;> rcases h2 : e v with ⟨x₂, w₂⟩ | ⟨y₂, w₂⟩
  · rw [hu, hv, h1, h2, horadamVertexDecompEquiv_symm_inl, horadamVertexDecompEquiv_symm_inl,
      horadamConsSingle_adj_iff, sum_adj_inl]
    refine ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, _, _, hs⟩ ↦ ?_⟩
    rcases Sym2.eq_iff.mp hs with ⟨_, hc⟩ | ⟨hc, _⟩ <;> cases hc
  · rw [hu, hv, h1, h2, horadamVertexDecompEquiv_symm_inl, horadamVertexDecompEquiv_symm_inr,
      horadamCube_decomp_cross_edges]
    have hsum : ¬ ((pathGraph a □ horadamCube a b (n + 1)) ⊕g
        (pathGraph b □ horadamCube a b n)).Adj (Sum.inl (x₁, w₁)) (Sum.inr (y₂, w₂)) := by simp
    simp only [hsum, false_or]
    constructor
    · rintro ⟨ha, hb, rfl, rfl, rfl⟩; exact ⟨ha, hb, w₂, rfl⟩
    · rintro ⟨ha, hb, w, hs⟩
      rcases Sym2.eq_iff.mp hs with ⟨hl, hr⟩ | ⟨hl, _⟩
      · cases hl; cases hr; exact ⟨ha, hb, rfl, rfl, rfl⟩
      · cases hl
  · rw [hu, hv, h1, h2, horadamVertexDecompEquiv_symm_inr, horadamVertexDecompEquiv_symm_inl,
      adj_comm, horadamCube_decomp_cross_edges]
    have hsum : ¬ ((pathGraph a □ horadamCube a b (n + 1)) ⊕g
        (pathGraph b □ horadamCube a b n)).Adj (Sum.inr (y₁, w₁)) (Sum.inl (x₂, w₂)) := by simp
    simp only [hsum, false_or]
    constructor
    · rintro ⟨ha, hb, rfl, rfl, rfl⟩; exact ⟨ha, hb, w₁, Sym2.eq_swap⟩
    · rintro ⟨ha, hb, w, hs⟩
      rcases Sym2.eq_iff.mp hs with ⟨hl, _⟩ | ⟨hl, hr⟩
      · cases hl
      · cases hl; cases hr; exact ⟨ha, hb, rfl, rfl, rfl⟩
  · rw [hu, hv, h1, h2, horadamVertexDecompEquiv_symm_inr, horadamVertexDecompEquiv_symm_inr,
      horadamConsPair_adj_iff, sum_adj_inr]
    refine ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, _, _, hs⟩ ↦ ?_⟩
    rcases Sym2.eq_iff.mp hs with ⟨hc, _⟩ | ⟨_, hc⟩ <;> cases hc

/-- Suffix induced subgraph embedding
$\Pi^{a,b}_{n+1} \square P_a \hookrightarrow \Pi^{a,b}_{n+2}$ sending `(α, k)` to `αk`. -/
def horadamSnocSingleProdEmb (a b n : ℕ) :
    (horadamCube a b (n + 1) □ pathGraph a) ↪g horadamCube a b (n + 2) where
  toFun p := horadamVertexSnocSingle p.2.isLt p.1
  inj' p₁ p₂ h := by
    have h' := congrArg (horadamVertexSnocDecompEquiv a b n) h
    rw [horadamVertexSnocDecompEquiv_apply_snocSingle,
      horadamVertexSnocDecompEquiv_apply_snocSingle] at h'
    exact Sum.inl.inj h'
  map_rel_iff' {p₁ p₂} := horadamSnocSingle_adj_iff p₁.2.isLt p₂.2.isLt p₁.1 p₂.1

/-- Definitional unfolding of `horadamSnocSingleProdEmb`. -/
theorem horadamSnocSingleProdEmb_def (a b n : ℕ) (p : HoradamVertex a b (n + 1) × Fin a) :
    horadamSnocSingleProdEmb a b n p = horadamVertexSnocSingle p.2.isLt p.1 := by rfl

@[simp, grind =]
theorem horadamSnocSingleProdEmb_apply (a b n : ℕ) (w : HoradamVertex a b (n + 1)) (k : Fin a) :
    horadamSnocSingleProdEmb a b n (w, k) = horadamVertexSnocSingle k.isLt w := by rfl

/-- Suffix induced subgraph embedding $\Pi^{a,b}_{n+1} \hookrightarrow \Pi^{a,b}_{n+2}$ sending
$\alpha \mapsto \alpha k$ for $k < a$. -/
def horadamSnocSingleEmb {a b n : ℕ} (k : Fin a) :
    horadamCube a b (n + 1) ↪g horadamCube a b (n + 2) :=
  (horadamSnocSingleProdEmb a b n).comp (boxProdLeft (horadamCube a b (n + 1)) (pathGraph a) k)

/-- Definitional unfolding of `horadamSnocSingleEmb`. -/
theorem horadamSnocSingleEmb_def {a b n : ℕ} (k : Fin a) (w : HoradamVertex a b (n + 1)) :
    horadamSnocSingleEmb k w = horadamVertexSnocSingle k.isLt w := by rfl

@[simp, grind =]
theorem horadamSnocSingleEmb_apply {a b n : ℕ} (k : Fin a) (w : HoradamVertex a b (n + 1)) :
    horadamSnocSingleEmb k w = horadamVertexSnocSingle k.isLt w := by rfl

/-- Suffix induced subgraph embedding $\Pi^{a,b}_n \square P_b \hookrightarrow \Pi^{a,b}_{n+2}$
sending `(β, l)` to `β0(a+l)`. -/
def horadamSnocPairProdEmb (a b n : ℕ) :
    (horadamCube a b n □ pathGraph b) ↪g horadamCube a b (n + 2) where
  toFun p :=
    horadamVertexSnocPair (Nat.le_add_right a p.2.val) (Nat.add_lt_add_left p.2.isLt a) p.1
  inj' p₁ p₂ h := by
    have h' := congrArg (horadamVertexSnocDecompEquiv a b n) h
    rw [horadamVertexSnocDecompEquiv_apply_snocPair,
      horadamVertexSnocDecompEquiv_apply_snocPair] at h'
    have h'' := Prod.ext_iff.mp (Sum.inr.inj h')
    have h2 := congrArg Fin.val h''.2
    dsimp only at h2
    exact Prod.ext h''.1 (Fin.ext (by omega))
  map_rel_iff' {p₁ p₂} := horadamSnocPair_adj_iff p₁.2 p₂.2 p₁.1 p₂.1

/-- Definitional unfolding of `horadamSnocPairProdEmb`. -/
theorem horadamSnocPairProdEmb_def (a b n : ℕ) (p : HoradamVertex a b n × Fin b) :
    horadamSnocPairProdEmb a b n p =
      horadamVertexSnocPair (Nat.le_add_right a p.2.val)
        (Nat.add_lt_add_left p.2.isLt a) p.1 := by rfl

@[simp, grind =]
theorem horadamSnocPairProdEmb_apply (a b n : ℕ) (w : HoradamVertex a b n) (l : Fin b) :
    horadamSnocPairProdEmb a b n (w, l) =
      horadamVertexSnocPair (Nat.le_add_right a l.val) (Nat.add_lt_add_left l.isLt a) w := by rfl

/-- Suffix induced subgraph embedding $\Pi^{a,b}_n \hookrightarrow \Pi^{a,b}_{n+2}$ sending
$\beta \mapsto \beta 0(a+l)$ for $l < b$. -/
def horadamSnocPairEmb {a b n : ℕ} (l : Fin b) :
    horadamCube a b n ↪g horadamCube a b (n + 2) :=
  (horadamSnocPairProdEmb a b n).comp (boxProdLeft (horadamCube a b n) (pathGraph b) l)

/-- Definitional unfolding of `horadamSnocPairEmb`. -/
theorem horadamSnocPairEmb_def {a b n : ℕ} (l : Fin b) (w : HoradamVertex a b n) :
    horadamSnocPairEmb l w =
      horadamVertexSnocPair (Nat.le_add_right a l.val) (Nat.add_lt_add_left l.isLt a) w := by rfl

@[simp, grind =]
theorem horadamSnocPairEmb_apply {a b n : ℕ} (l : Fin b) (w : HoradamVertex a b n) :
    horadamSnocPairEmb l w =
      horadamVertexSnocPair (Nat.le_add_right a l.val) (Nat.add_lt_add_left l.isLt a) w := by rfl

/-- Exact characterization of suffix (`snoc`) cross edges between `w₁ x` and `w₂ 0 (a + y)`:
they form a matching between `w 0 (a - 1)` and `w 0 a` for $a, b \ge 1$. -/
theorem horadamCube_snoc_decomp_cross_edges (a b n : ℕ) (w₁ : HoradamVertex a b (n + 1))
    (x : Fin a) (w₂ : HoradamVertex a b n) (y : Fin b) :
    (horadamCube a b (n + 2)).Adj (horadamVertexSnocSingle x.isLt w₁)
        (horadamVertexSnocPair (Nat.le_add_right a y.val) (Nat.add_lt_add_left y.isLt a) w₂) ↔
      ∃ (ha : 1 ≤ a) (hb : 1 ≤ b),
        x = ⟨a - 1, Nat.sub_lt ha zero_lt_one⟩ ∧ y = ⟨0, hb⟩ ∧
          w₁ = horadamVertexSnocSingle ha w₂ := by
  have ha : 1 ≤ a := one_le_of_fin x
  have hb : 1 ≤ b := one_le_of_fin y
  simp only [horadamCube_adj, horadamVertexSnocSingle_apply, horadamVertexSnocPair_apply]
  constructor
  · rintro ⟨i, hi, hj⟩
    have hilast : i = Fin.last (n + 1) := by
      by_contra hne
      have hl := hj (Fin.last (n + 1)) (Ne.symm hne)
      simp only [Fin.snoc_last] at hl
      omega
    subst hilast
    simp only [Fin.snoc_last] at hi
    refine ⟨ha, hb, Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega), Subtype.ext ?_⟩
    rw [horadamVertexSnocSingle_def]
    ext k
    cases k using Fin.lastCases with
    | last =>
      have hn := hj (Fin.last n).castSucc (Fin.castSucc_lt_last (Fin.last n)).ne
      simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hn
    | cast m =>
      have hm := hj m.castSucc.castSucc (Fin.castSucc_lt_last _).ne
      simpa only [Fin.snoc_castSucc] using hm
  · rintro ⟨_, _, hx, hy, hw₁⟩
    subst hw₁
    have hxval : x.val = a - 1 := congrArg Fin.val hx
    have hyval : y.val = 0 := congrArg Fin.val hy
    refine ⟨Fin.last (n + 1), by simp only [Fin.snoc_last]; omega, fun j hne ↦ ?_⟩
    cases j using Fin.lastCases with
    | last => exact False.elim (hne rfl)
    | cast k =>
      cases k using Fin.lastCases with
      | last => simp
      | cast m => simp

/-- Suffix (`snoc`) cross-edge characterization specialized to explicit bounds `ha` and `hb`. -/
theorem horadamCube_snocSingle_adj_snocPair_iff {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (w₁ : HoradamVertex a b (n + 1)) (x : Fin a) (w₂ : HoradamVertex a b n) (y : Fin b) :
    (horadamCube a b (n + 2)).Adj (horadamVertexSnocSingle x.isLt w₁)
        (horadamVertexSnocPair (Nat.le_add_right a y.val) (Nat.add_lt_add_left y.isLt a) w₂) ↔
      x = ⟨a - 1, Nat.sub_lt ha zero_lt_one⟩ ∧ y = ⟨0, hb⟩ ∧
        w₁ = horadamVertexSnocSingle ha w₂ := by
  rw [horadamCube_snoc_decomp_cross_edges]
  exact ⟨fun ⟨_, _, hx, hy, hw⟩ ↦ ⟨hx, hy, hw⟩, fun ⟨hx, hy, hw⟩ ↦ ⟨ha, hb, hx, hy, hw⟩⟩

/-- Right-end (`snoc`) canonical decomposition of `horadamCube a b (n + 2)` across
`e := horadamVertexSnocDecompEquiv a b n`: adjacency holds iff either vertices are adjacent in
`(horadamCube a b (n + 1) □ pathGraph a) ⊕g (horadamCube a b n □ pathGraph b)` or they form a
cross edge `w 0 (a - 1) ~ w 0 a` (when `1 ≤ a` and `1 ≤ b`). -/
theorem horadamCube_snoc_decomp_adj_iff (a b n : ℕ) (u v : HoradamVertex a b (n + 2)) :
    let e := horadamVertexSnocDecompEquiv a b n
    (horadamCube a b (n + 2)).Adj u v ↔
      ((horadamCube a b (n + 1) □ pathGraph a) ⊕g
          (horadamCube a b n □ pathGraph b)).Adj (e u) (e v) ∨
        ∃ (ha : 1 ≤ a) (hb : 1 ≤ b) (w : HoradamVertex a b n),
          s(e u, e v) =
            s(Sum.inl (horadamVertexSnocSingle ha w, ⟨a - 1, Nat.sub_lt ha zero_lt_one⟩),
              Sum.inr (w, ⟨0, hb⟩)) := by
  dsimp only
  set e := horadamVertexSnocDecompEquiv a b n
  have hu : u = e.symm (e u) := (e.symm_apply_apply u).symm
  have hv : v = e.symm (e v) := (e.symm_apply_apply v).symm
  rcases h1 : e u with ⟨w₁, x₁⟩ | ⟨w₁, y₁⟩ <;> rcases h2 : e v with ⟨w₂, x₂⟩ | ⟨w₂, y₂⟩
  · rw [hu, hv, h1, h2, horadamVertexSnocDecompEquiv_symm_inl,
      horadamVertexSnocDecompEquiv_symm_inl, horadamSnocSingle_adj_iff, sum_adj_inl]
    refine ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, _, _, hs⟩ ↦ ?_⟩
    rcases Sym2.eq_iff.mp hs with ⟨_, hc⟩ | ⟨hc, _⟩ <;> cases hc
  · rw [hu, hv, h1, h2, horadamVertexSnocDecompEquiv_symm_inl,
      horadamVertexSnocDecompEquiv_symm_inr, horadamCube_snoc_decomp_cross_edges]
    have hsum : ¬ ((horadamCube a b (n + 1) □ pathGraph a) ⊕g
        (horadamCube a b n □ pathGraph b)).Adj (Sum.inl (w₁, x₁)) (Sum.inr (w₂, y₂)) := by simp
    simp only [hsum, false_or]
    constructor
    · rintro ⟨ha, hb, rfl, rfl, rfl⟩; exact ⟨ha, hb, w₂, rfl⟩
    · rintro ⟨ha, hb, w, hs⟩
      rcases Sym2.eq_iff.mp hs with ⟨hl, hr⟩ | ⟨hl, _⟩
      · cases hl; cases hr; exact ⟨ha, hb, rfl, rfl, rfl⟩
      · cases hl
  · rw [hu, hv, h1, h2, horadamVertexSnocDecompEquiv_symm_inr,
      horadamVertexSnocDecompEquiv_symm_inl, adj_comm, horadamCube_snoc_decomp_cross_edges]
    have hsum : ¬ ((horadamCube a b (n + 1) □ pathGraph a) ⊕g
        (horadamCube a b n □ pathGraph b)).Adj (Sum.inr (w₁, y₁)) (Sum.inl (w₂, x₂)) := by simp
    simp only [hsum, false_or]
    constructor
    · rintro ⟨ha, hb, rfl, rfl, rfl⟩; exact ⟨ha, hb, w₁, Sym2.eq_swap⟩
    · rintro ⟨ha, hb, w, hs⟩
      rcases Sym2.eq_iff.mp hs with ⟨hl, _⟩ | ⟨hl, hr⟩
      · cases hl
      · cases hl; cases hr; exact ⟨ha, hb, rfl, rfl, rfl⟩
  · rw [hu, hv, h1, h2, horadamVertexSnocDecompEquiv_symm_inr,
      horadamVertexSnocDecompEquiv_symm_inr, horadamSnocPair_adj_iff, sum_adj_inr]
    refine ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, _, _, hs⟩ ↦ ?_⟩
    rcases Sym2.eq_iff.mp hs with ⟨hc, _⟩ | ⟨_, hc⟩ <;> cases hc

/-! ### 2. Bipartivity (Theorem 2) -/

/-- The parity $2$-coloring $\chi(\alpha_1 \cdots \alpha_n) = (\sum_i \alpha_i) \bmod 2$ on
`HoradamVertex a b n`. -/
def horadamColoring {a b n : ℕ} (v : HoradamVertex a b n) : Fin 2 :=
  ⟨(∑ i : Fin n, v.1 i) % 2, Nat.mod_lt _ (by decide)⟩

/-- Definitional unfolding of `horadamColoring`. -/
theorem horadamColoring_def {a b n : ℕ} (v : HoradamVertex a b n) :
    horadamColoring v = ⟨(∑ i : Fin n, v.1 i) % 2, Nat.mod_lt _ (by decide)⟩ := by rfl

@[simp, grind =]
theorem horadamColoring_val {a b n : ℕ} (v : HoradamVertex a b n) :
    (horadamColoring v : ℕ) = (∑ i : Fin n, v.1 i) % 2 := by rfl

/-- Adjacent vertices in `horadamCube a b n` receive distinct colors under `horadamColoring`. -/
theorem horadamColoring_proper {a b n : ℕ} {u v : HoradamVertex a b n}
    (hadj : (horadamCube a b n).Adj u v) : horadamColoring u ≠ horadamColoring v := by
  obtain ⟨i, hi, hj⟩ := horadamCube_adj.mp hadj
  have hsu := Finset.add_sum_erase Finset.univ u.1 (Finset.mem_univ i)
  have hsv := Finset.add_sum_erase Finset.univ v.1 (Finset.mem_univ i)
  have hrest : ∑ j ∈ Finset.univ.erase i, u.1 j = ∑ j ∈ Finset.univ.erase i, v.1 j :=
    Finset.sum_congr rfl fun j hj_mem ↦ hj j (Finset.ne_of_mem_erase hj_mem)
  intro hcol
  have hmod : (∑ j : Fin n, u.1 j) % 2 = (∑ j : Fin n, v.1 j) % 2 := by
    simpa [horadamColoring_val] using congrArg Fin.val hcol
  omega

/-- The proper $2$-coloring of `horadamCube a b n` as a `SimpleGraph.Coloring`. -/
def horadamGraphColoring (a b n : ℕ) : (horadamCube a b n).Coloring (Fin 2) :=
  Coloring.mk horadamColoring fun hadj ↦ horadamColoring_proper hadj

/-- **Theorem 2**: every Horadam cube `horadamCube a b n` is bipartite. -/
theorem isBipartite_horadamCube (a b n : ℕ) : (horadamCube a b n).IsBipartite :=
  ⟨horadamGraphColoring a b n⟩

/-! ### 3. Fibonacci cube specialization -/

/-- At `n = 0`, `horadamCube 1 1 0` is isomorphic to `fibonacciCube 0` (both are edgeless graphs on
a unique vertex). -/
def horadamOneOneIsoFibonacciCubeZero : horadamCube 1 1 0 ≃g fibonacciCube 0 where
  toFun _ := fibonacciStringZero 0
  invFun _ := horadamVertexEmpty 1 1
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  map_rel_iff' {u v} := by
    have huv : u = v := Subsingleton.elim u v
    subst huv
    simp

@[simp, grind =]
theorem horadamOneOneIsoFibonacciCubeZero_apply (v : HoradamVertex 1 1 0) :
    horadamOneOneIsoFibonacciCubeZero v = fibonacciStringZero 0 := by rfl

@[simp, grind =]
theorem horadamOneOneIsoFibonacciCubeZero_symm_apply (w : FibonacciString 0) :
    horadamOneOneIsoFibonacciCubeZero.symm w = horadamVertexEmpty 1 1 := by rfl

private lemma isFibonacciString_of_horadamOneOne {n : ℕ} (v : HoradamVertex 1 1 (n + 1)) :
    IsFibonacciString (fun i : Fin n ↦ decide (v.1 i.succ = 1)) := by
  rw [isFibonacciString_iff]
  intro i hi ⟨h1, h2⟩
  simp only [decide_eq_true_eq] at h1 h2
  have hv := (isHoradamList_ofFn_iff (by decide : 1 ≤ 1) v.1).mp v.2
  obtain ⟨j, hj, hvj⟩ := hv.2 (Fin.succ ⟨i.val + 1, hi⟩) (by omega)
  have hji : j = i.succ := Fin.ext (by simp at hj ⊢; omega)
  rw [hji] at hvj
  omega

private lemma isHoradamList_cons_zero_of_fibonacciString {n : ℕ} (w : FibonacciString n) :
    IsHoradamList 1 1 (List.ofFn (Fin.cons (α := fun _ ↦ ℕ) 0 fun i ↦ if w.1 i then 1 else 0)) := by
  rw [isHoradamList_ofFn_iff (by decide : 1 ≤ 1)]
  refine ⟨fun i ↦ ?_, fun i hle ↦ ?_⟩
  · cases i using Fin.cases with
    | zero => simp
    | succ j => simp only [Fin.cons_succ]; split_ifs <;> simp
  · cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero] at hle; omega
    | succ j =>
      simp only [Fin.cons_succ] at hle
      have hwj : w.1 j = true := by cases h : w.1 j <;> simp_all
      by_cases hj0 : j.val = 0
      · exact ⟨0, by simp [hj0], by simp⟩
      · let k : Fin n := ⟨j.val - 1, by omega⟩
        have hnot := (isFibonacciString_iff.mp w.2) k (by dsimp [k]; omega)
        have hsucc : (⟨k.val + 1, by dsimp [k]; omega⟩ : Fin n) = j :=
          Fin.ext (by dsimp [k]; omega)
        have hwk : w.1 k = false := by
          cases h : w.1 k
          · rfl
          · exfalso; apply hnot; exact ⟨h, by rwa [hsucc]⟩
        refine ⟨k.succ, by simp [k]; omega, ?_⟩
        simp [hwk]

/-- Canonical graph isomorphism `horadamCube 1 1 (n + 1) ≃g fibonacciCube n`, dropping the
forced leading `0` of vertices in $\Pi^{1,1}_{n+1}$. -/
def horadamOneOneIsoFibonacciCubeSucc (n : ℕ) : horadamCube 1 1 (n + 1) ≃g fibonacciCube n where
  toFun v := ⟨fun i ↦ decide (v.1 i.succ = 1), isFibonacciString_of_horadamOneOne v⟩
  invFun w := ⟨Fin.cons 0 fun i ↦ if w.1 i then 1 else 0,
    isHoradamList_cons_zero_of_fibonacciString w⟩
  left_inv v := by
    apply Subtype.ext; ext i
    cases i using Fin.cases with
    | zero => have hv0 := horadamVertex_head_lt (by decide) v; simp only [Fin.cons_zero]; omega
    | succ j =>
      have hvj := horadamVertex_lt v j.succ
      simp only [Fin.cons_succ]
      split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega
  right_inv w := by
    apply Subtype.ext; ext i
    simp only [Fin.cons_succ]
    cases hw : w.1 i <;> simp
  map_rel_iff' {u v} := by
    have hu0 : u.1 0 < 1 := horadamVertex_head_lt (by decide) u
    have hv0 : v.1 0 < 1 := horadamVertex_head_lt (by decide) v
    simp only [fibonacciCube_adj, hypercubeGraph_adj, horadamCube_adj]
    constructor
    · rintro ⟨i, hne, heq⟩
      refine ⟨i.succ, ?_, fun j hj ↦ ?_⟩
      · have hui := horadamVertex_lt u i.succ
        have hvi := horadamVertex_lt v i.succ
        by_cases h1 : u.1 i.succ = 1 <;> by_cases h2 : v.1 i.succ = 1
        · simp [h1, h2] at hne
        · omega
        · omega
        · simp [h1, h2] at hne
      · cases j using Fin.cases with
        | zero => omega
        | succ k =>
          have huk := horadamVertex_lt u k.succ
          have hvk := horadamVertex_lt v k.succ
          have hk := heq k (fun h ↦ hj (congrArg Fin.succ h))
          by_cases h1 : u.1 k.succ = 1 <;> by_cases h2 : v.1 k.succ = 1
          · exact h1.trans h2.symm
          · simp [h1, h2] at hk
          · simp [h1, h2] at hk
          · omega
    · rintro ⟨i, hi, hj⟩
      cases i using Fin.cases with
      | zero => omega
      | succ k =>
        refine ⟨k, ?_, fun j hne ↦ ?_⟩
        · have huk := horadamVertex_lt u k.succ
          have hvk := horadamVertex_lt v k.succ
          by_cases h1 : u.1 k.succ = 1 <;> by_cases h2 : v.1 k.succ = 1
          · omega
          · simp [h1, h2]
          · simp [h1, h2]
          · omega
        · have hkj := hj j.succ (Fin.succ_injective n |>.ne hne)
          change decide (u.1 j.succ = 1) = decide (v.1 j.succ = 1)
          rw [hkj]

/-- Definitional unfolding of the forward map of `horadamOneOneIsoFibonacciCubeSucc`. -/
theorem horadamOneOneIsoFibonacciCubeSucc_def (n : ℕ) (v : HoradamVertex 1 1 (n + 1))
    (i : Fin n) :
    (horadamOneOneIsoFibonacciCubeSucc n v).1 i = decide (v.1 i.succ = 1) := by rfl

@[simp, grind =]
theorem horadamOneOneIsoFibonacciCubeSucc_apply (n : ℕ) (v : HoradamVertex 1 1 (n + 1))
    (i : Fin n) :
    (horadamOneOneIsoFibonacciCubeSucc n v).1 i = decide (v.1 i.succ = 1) := by rfl

@[simp, grind =]
theorem horadamOneOneIsoFibonacciCubeSucc_symm_apply (n : ℕ) (w : FibonacciString n)
    (i : Fin (n + 1)) :
    ((horadamOneOneIsoFibonacciCubeSucc n).symm w).1 i =
      Fin.cons (α := fun _ ↦ ℕ) 0 (fun j ↦ if w.1 j then 1 else 0) i := by rfl

end Papers.arxiv_2410_03193
