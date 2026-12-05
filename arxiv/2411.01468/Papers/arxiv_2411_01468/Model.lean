module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taisuke Hosaka, Etsuo Segawa, "Pulsation of
   quantum walk on Johnson graph", arXiv:2411.01468 (v1), https://arxiv.org/abs/2411.01468.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.JohnsonMetric
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Basic

import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Composite Johnson–Star Graph and Grover Quantum Walk Model

Formalizes the graph and discrete-time Grover quantum walk model of Section 2 of Taisuke Hosaka
and Etsuo Segawa, *Pulsation of quantum walk on
Johnson graph* (`arXiv:2411.01468v1`):

1. **Composite graph `johnsonStarGraph`**: attaches a star graph $S_m$ with $m$ leaves $V_S$
   to a fixed vertex $v^*$ of the Johnson graph $J(n, k)$ on `JohnsonVertex n k`.
2. **Exact vertex degrees and arc partition**: proves `d = k * (n - k)` regularity of $J(n, k)$,
   degrees `k * (n - k)`, `k * (n - k) + m`, and `1` in $J(n, k) \wedge_{v^*} S_m$, and the
   partition $A = A_J \sqcup S_+ \sqcup S_-$ with $|A_J| = k(n-k)\binom{n}{k}$ and $|S_\pm| = m$.
3. **Shift, boundary, and Grover evolution operators**: constructs $S$, $K$, and
   $U = S(2K^*K - I_A)$ on `ℂ`, proves $S^2 = I_A$, $S^* = S$, the partial-isometry relation
   $K K^* = I_{V \setminus V_S}$ (on positive-degree vertices), unitarity $U U^* = U^* U = I_A$,
   entrywise formulas, and leaf phase reversal $U\ket{a} = -\ket{a^{-1}}$ for $a \in S_-$.
4. **Initial state and star finding probability**: defines the uniform superposition $\ket{\psi_0}$
   on $A_J$, the $t$-step evolution $\ket{\psi_t} = U^t \ket{\psi_0}$, and the star finding
   probability $p_s(t) = \sum_{a \in A_S} |\braket{a | \psi_t}|^2$, proving $\|\psi_0\|^2 = 1$
   (for $1 \le k < n$) and $p_s(0) = 0$.

## Main declarations

- `Papers.arxiv_2411_01468.JohnsonVertex`, `Papers.arxiv_2411_01468.JohnsonStarVertex`,
  `Papers.arxiv_2411_01468.canonicalCenter`, `Papers.arxiv_2411_01468.johnsonStarGraph`
- `Papers.arxiv_2411_01468.johnsonGraph_degree`,
  `Papers.arxiv_2411_01468.johnsonStarGraph_degree_inl_of_ne`,
  `Papers.arxiv_2411_01468.johnsonStarGraph_degree_inl_vStar`,
  `Papers.arxiv_2411_01468.johnsonStarGraph_degree_inr`
- `Papers.arxiv_2411_01468.isJohnsonDart`, `Papers.arxiv_2411_01468.isStarInDart`,
  `Papers.arxiv_2411_01468.isStarOutDart`, `Papers.arxiv_2411_01468.isStarDart`,
  `Papers.arxiv_2411_01468.card_johnsonDarts`, `Papers.arxiv_2411_01468.card_starInDarts`,
  `Papers.arxiv_2411_01468.card_starOutDarts`, `Papers.arxiv_2411_01468.card_starDarts`
- `Papers.arxiv_2411_01468.shiftOp`, `Papers.arxiv_2411_01468.boundaryOp`,
  `Papers.arxiv_2411_01468.groverWalkOp`, `Papers.arxiv_2411_01468.shiftOp_mul_self`,
  `Papers.arxiv_2411_01468.shiftOp_conjTranspose`,
  `Papers.arxiv_2411_01468.boundaryOp_mul_conjTranspose_apply`,
  `Papers.arxiv_2411_01468.groverWalkOp_mul_conjTranspose`,
  `Papers.arxiv_2411_01468.conjTranspose_mul_groverWalkOp`,
  `Papers.arxiv_2411_01468.groverWalkOp_apply`,
  `Papers.arxiv_2411_01468.groverWalkOp_mulVec_single_starOut`
- `Papers.arxiv_2411_01468.initialState`, `Papers.arxiv_2411_01468.evolveState`,
  `Papers.arxiv_2411_01468.starFindingProb`, `Papers.arxiv_2411_01468.initialState_norm_sq`,
  `Papers.arxiv_2411_01468.starFindingProb_zero`

## Source correspondence

Corresponds to `main.tex`, Section 2:
- Composite graph $J(n, k) \wedge_{v^*} S_m$, vertex decomposition $V_J \sqcup V_S \sqcup \{v^*\}$,
  and degrees: `JohnsonVertex`, `JohnsonStarVertex`, `johnsonStarGraph`, `johnsonGraph_degree`,
  `johnsonStarGraph_degree_inl_of_ne`, `johnsonStarGraph_degree_inl_vStar`,
  `johnsonStarGraph_degree_inr`.
- Arc decomposition $A = A_J \sqcup A_S$ with $A_S = S_+ \sqcup S_-$: `isJohnsonDart`,
  `isStarInDart`, `isStarOutDart`, `isStarDart`, `card_johnsonDarts`, `card_starInDarts`,
  `card_starOutDarts`, `card_starDarts`.
- Operators $S$, $K$, $U = S(2K^*K - I_A)$, unitarity, and leaf phase reversal: `shiftOp`,
  `boundaryOp`, `groverWalkOp`, `shiftOp_mul_self`, `shiftOp_conjTranspose`,
  `boundaryOp_mul_conjTranspose_apply`, `groverWalkOp_mul_conjTranspose`,
  `conjTranspose_mul_groverWalkOp`, `groverWalkOp_apply`, `groverWalkOp_mulVec_single_starOut`.
- Initial state $\ket{\psi_0}$, evolution $\ket{\psi_t} = U^t\ket{\psi_0}$, and finding
  probability $p_s(t)$: `initialState`, `evolveState`, `starFindingProb`,
  `initialState_norm_sq`, `starFindingProb_zero`.

## Formalization Notes

None in Section 2; the display equation for $U\ket{a}$ in `main.tex`
(lines 302–308) writes $t(b) \notin V_S$ and $-\ket{b}$ as a typographical shorthand for the
case split on $t(a) \notin V_S$ vs. $t(a) \in V_S$ (with $-\ket{a^{-1}}$ in the latter case, as
confirmed immediately on line 310).
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace Papers.arxiv_2411_01468

/-! ### 1. Vertices and Composite Graph $J(n, k) \wedge_{v^*} S_m$ -/

/-- The canonical vertex type of the Johnson graph $J(n, k)$: $k$-subsets of `Fin n`. -/
abbrev JohnsonVertex (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

/-- The vertex type $V = V(J(n, k)) \sqcup V_S$ of $J(n, k) \wedge_{v^*} S_m$, with `Sum.inl v`
for Johnson vertices (`Sum.inl vStar` the center) and `Sum.inr i` for the $m$ leaves $V_S$. -/
abbrev JohnsonStarVertex (n k m : ℕ) := JohnsonVertex n k ⊕ Fin m

/-- The number of vertices of $J(n, k)$ is $\binom{n}{k}$. -/
theorem card_johnsonVertex (n k : ℕ) : Fintype.card (JohnsonVertex n k) = Nat.choose n k := by
  rw [SimpleGraph.card_finset_card_eq, Fintype.card_fin]

/-- A canonical center vertex $\{0, \dots, k - 1\}$ of $J(n, k)$ for $k \le n$. -/
def canonicalCenter (n k : ℕ) (hk : k ≤ n) : JohnsonVertex n k :=
  ⟨(Finset.range k).attachFin fun _ hx ↦ Nat.lt_of_lt_of_le (Finset.mem_range.mp hx) hk, by
    rw [Finset.card_attachFin, Finset.card_range]⟩

/-- Definitional unfolding of `canonicalCenter`. -/
theorem canonicalCenter_def (n k : ℕ) (hk : k ≤ n) :
    canonicalCenter n k hk =
      ⟨(Finset.range k).attachFin fun _ hx ↦ Nat.lt_of_lt_of_le (Finset.mem_range.mp hx) hk, by
        rw [Finset.card_attachFin, Finset.card_range]⟩ := rfl

@[simp, grind =]
theorem canonicalCenter_val (n k : ℕ) (hk : k ≤ n) :
    (canonicalCenter n k hk).1 =
      (Finset.range k).attachFin fun _ hx ↦ Nat.lt_of_lt_of_le (Finset.mem_range.mp hx) hk := rfl

theorem mem_canonicalCenter_iff {n k : ℕ} (hk : k ≤ n) (x : Fin n) :
    x ∈ (canonicalCenter n k hk).1 ↔ (x : ℕ) < k := by
  simp [canonicalCenter_val]

/-- The composite graph $J(n, k) \wedge_{v^*} S_m$ obtained by identifying a fixed vertex
`vStar` of $J(n, k)$ with the center of the $m$-leaf star graph $S_m$. -/
def johnsonStarGraph (n k m : ℕ) (vStar : JohnsonVertex n k) :
    SimpleGraph (JohnsonStarVertex n k m) where
  Adj
    | .inl u, .inl w => (SimpleGraph.johnsonGraph (Fin n) k).Adj u w
    | .inl u, .inr _ => u = vStar
    | .inr _, .inl u => u = vStar
    | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _ => fun h ↦ (SimpleGraph.johnsonGraph (Fin n) k).adj_symm h
    | .inl _, .inr _ => fun h ↦ h
    | .inr _, .inl _ => fun h ↦ h
    | .inr _, .inr _ => fun h ↦ h
  loopless := ⟨fun
    | .inl u => (SimpleGraph.johnsonGraph (Fin n) k).loopless.irrefl u
    | .inr _ => id⟩

/-- Decidable adjacency for `johnsonStarGraph`. -/
instance instDecidableRelJohnsonStarGraphAdj (n k m : ℕ) (vStar : JohnsonVertex n k) :
    DecidableRel (johnsonStarGraph n k m vStar).Adj
  | .inl u, .inl w => inferInstanceAs (Decidable ((SimpleGraph.johnsonGraph (Fin n) k).Adj u w))
  | .inl u, .inr _ => inferInstanceAs (Decidable (u = vStar))
  | .inr _, .inl u => inferInstanceAs (Decidable (u = vStar))
  | .inr _, .inr _ => isFalse id

/-- Definitional characterization of adjacency in `johnsonStarGraph`. -/
theorem johnsonStarGraph_def (n k m : ℕ) (vStar : JohnsonVertex n k)
    (x y : JohnsonStarVertex n k m) :
    (johnsonStarGraph n k m vStar).Adj x y ↔ match x, y with
      | .inl u, .inl w => (SimpleGraph.johnsonGraph (Fin n) k).Adj u w
      | .inl u, .inr _ => u = vStar
      | .inr _, .inl u => u = vStar
      | .inr _, .inr _ => False := Iff.rfl

@[simp, grind =]
theorem johnsonStarGraph_adj_inl_inl (n k m : ℕ) (vStar u w : JohnsonVertex n k) :
    (johnsonStarGraph n k m vStar).Adj (.inl u) (.inl w) ↔
      (SimpleGraph.johnsonGraph (Fin n) k).Adj u w := Iff.rfl

@[simp, grind =]
theorem johnsonStarGraph_adj_inl_inr (n k m : ℕ) (vStar u : JohnsonVertex n k) (i : Fin m) :
    (johnsonStarGraph n k m vStar).Adj (.inl u) (.inr i) ↔ u = vStar := Iff.rfl

@[simp, grind =]
theorem johnsonStarGraph_adj_inr_inl (n k m : ℕ) (vStar : JohnsonVertex n k) (i : Fin m)
    (u : JohnsonVertex n k) :
    (johnsonStarGraph n k m vStar).Adj (.inr i) (.inl u) ↔ u = vStar := Iff.rfl

@[simp, grind =]
theorem johnsonStarGraph_adj_inr_inr (n k m : ℕ) (vStar : JohnsonVertex n k) (i j : Fin m) :
    (johnsonStarGraph n k m vStar).Adj (.inr i) (.inr j) ↔ False := Iff.rfl

/-! ### 2. Exact Degrees in $J(n, k)$ and $J(n, k) \wedge_{v^*} S_m$ -/

/-- Every vertex $u$ of the Johnson graph $J(n, k)$ has degree $d = k(n - k)$. -/
theorem johnsonGraph_degree {n k : ℕ} (u : JohnsonVertex n k) :
    (SimpleGraph.johnsonGraph (Fin n) k).degree u = k * (n - k) := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let φ : {a : Fin n // a ∈ u.1} × {b : Fin n // b ∉ u.1} → JohnsonVertex n k :=
    fun p ↦ ⟨insert p.2.1 (u.1.erase p.1.1), by
      have hnot : p.2.1 ∉ u.1.erase p.1.1 := fun h ↦ p.2.2 (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_add_one p.1.2, u.2]⟩
  have hcard_dom :
      Fintype.card ({a : Fin n // a ∈ u.1} × {b : Fin n // b ∉ u.1}) = k * (n - k) := by
    rw [Fintype.card_prod, Fintype.card_coe, u.2, Fintype.card_subtype_compl]
    simp [Fintype.card_fin, u.2]
  rw [← hcard_dom]
  refine (Finset.card_bij (fun p _ ↦ φ p) (fun p _ ↦ ?_) (fun p _ q _ hpq ↦ ?_)
    (fun w hw ↦ ?_)).symm
  · rw [SimpleGraph.mem_neighborFinset, SimpleGraph.johnsonGraph_adj]
    have hinter : u.1 ∩ (φ p).1 = u.1.erase p.1.1 := by
      ext x; simp only [φ, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      refine ⟨fun ⟨hxu, hcase⟩ ↦ ?_, fun ⟨hne, hxu⟩ ↦ ⟨hxu, Or.inr ⟨hne, hxu⟩⟩⟩
      rcases hcase with rfl | ⟨hne, _⟩
      · exact (p.2.2 hxu).elim
      · exact ⟨hne, hxu⟩
    rw [hinter, Finset.card_erase_add_one p.1.2, u.2]
  · have hval : insert p.2.1 (u.1.erase p.1.1) = insert q.2.1 (u.1.erase q.1.1) :=
      congrArg Subtype.val hpq
    have hb : p.2.1 = q.2.1 := by
      rcases Finset.mem_insert.mp (hval ▸ Finset.mem_insert_self _ _) with h | h
      · exact h
      · exact (p.2.2 (Finset.mem_of_mem_erase h)).elim
    have ha : p.1.1 = q.1.1 := by
      have hnot_lhs : p.1.1 ∉ insert p.2.1 (u.1.erase p.1.1) := by
        simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
        exact ⟨fun h ↦ p.2.2 (h ▸ p.1.2), fun h _ ↦ h rfl⟩
      have hnot_rhs : p.1.1 ∉ insert q.2.1 (u.1.erase q.1.1) := hval ▸ hnot_lhs
      simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and] at hnot_rhs
      by_contra hne; exact hnot_rhs.2 hne p.1.2
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
  · rw [SimpleGraph.mem_neighborFinset, SimpleGraph.johnsonGraph_adj] at hw
    have h1 := Finset.card_sdiff_add_card_inter u.1 w.1
    have h2 := Finset.card_sdiff_add_card_inter w.1 u.1
    rw [u.2] at h1; rw [w.2, Finset.inter_comm w.1 u.1] at h2
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp (by omega : (u.1 \ w.1).card = 1)
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp (by omega : (w.1 \ u.1).card = 1)
    obtain ⟨hau, haw⟩ := Finset.mem_sdiff.mp (ha_eq ▸ Finset.mem_singleton_self a)
    obtain ⟨hbw, hbu⟩ := Finset.mem_sdiff.mp (hb_eq ▸ Finset.mem_singleton_self b)
    refine ⟨(⟨a, hau⟩, ⟨b, hbu⟩), Finset.mem_univ _, Subtype.ext ?_⟩
    ext x; simp only [φ, Finset.mem_insert, Finset.mem_erase]
    refine ⟨?_, fun hxw ↦ ?_⟩
    · rintro (rfl | ⟨hxa, hxu⟩)
      · exact hbw
      · by_contra hxw
        exact hxa (Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_sdiff.mpr ⟨hxu, hxw⟩))
    · by_cases hxu : x ∈ u.1
      · exact Or.inr ⟨fun hxa ↦ haw (hxa ▸ hxw), hxu⟩
      · exact Or.inl (Finset.mem_singleton.mp (hb_eq ▸ Finset.mem_sdiff.mpr ⟨hxw, hxu⟩))

private lemma degree_johnsonStarGraph_inl_eq {n k : ℕ} (m : ℕ) (vStar u : JohnsonVertex n k) :
    (johnsonStarGraph n k m vStar).degree (.inl u) =
      k * (n - k) + (Finset.univ.filter fun _ : Fin m ↦ u = vStar).card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hfilter :
      (johnsonStarGraph n k m vStar).neighborFinset (.inl u) =
        (Finset.univ.filter fun x : JohnsonStarVertex n k m ↦
          (johnsonStarGraph n k m vStar).Adj (.inl u) x) := by
    ext x; simp [SimpleGraph.mem_neighborFinset]
  have hequiv :
      {x : JohnsonStarVertex n k m // (johnsonStarGraph n k m vStar).Adj (.inl u) x} ≃
        {w : JohnsonVertex n k // (SimpleGraph.johnsonGraph (Fin n) k).Adj u w} ⊕
          {i : Fin m // u = vStar} :=
    { toFun := fun ⟨x, hx⟩ ↦ match x, hx with
        | .inl w, h => .inl ⟨w, h⟩ | .inr i, h => .inr ⟨i, h⟩
      invFun := fun | .inl ⟨w, h⟩ => ⟨.inl w, h⟩ | .inr ⟨i, h⟩ => ⟨.inr i, h⟩
      left_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl
      right_inv := fun | .inl _ => rfl | .inr _ => rfl }
  rw [hfilter, ← Fintype.card_subtype, Fintype.card_congr hequiv, Fintype.card_sum,
    Fintype.card_subtype]
  have hleft : (Finset.univ.filter fun w : JohnsonVertex n k ↦
      (SimpleGraph.johnsonGraph (Fin n) k).Adj u w).card = k * (n - k) := by
    have hnb : (Finset.univ.filter fun w : JohnsonVertex n k ↦
        (SimpleGraph.johnsonGraph (Fin n) k).Adj u w) =
          (SimpleGraph.johnsonGraph (Fin n) k).neighborFinset u := by
      ext w; simp [SimpleGraph.mem_neighborFinset]
    rw [hnb, SimpleGraph.card_neighborFinset_eq_degree, johnsonGraph_degree]
  rw [hleft, Fintype.card_subtype]

/-- Every non-center Johnson vertex $u \ne v^*$ in $J(n, k) \wedge_{v^*} S_m$ has degree
$d = k(n - k)$. -/
theorem johnsonStarGraph_degree_inl_of_ne {n k : ℕ} (m : ℕ) {vStar u : JohnsonVertex n k}
    (hne : u ≠ vStar) :
    (johnsonStarGraph n k m vStar).degree (.inl u) = k * (n - k) := by
  rw [degree_johnsonStarGraph_inl_eq]; simp [hne]

/-- The identified center vertex $v^*$ in $J(n, k) \wedge_{v^*} S_m$ has degree
$d + m = k(n - k) + m$. -/
theorem johnsonStarGraph_degree_inl_vStar {n k : ℕ} (m : ℕ) (vStar : JohnsonVertex n k) :
    (johnsonStarGraph n k m vStar).degree (.inl vStar) = k * (n - k) + m := by
  rw [degree_johnsonStarGraph_inl_eq]; simp

/-- Every leaf vertex in $V_S$ of $J(n, k) \wedge_{v^*} S_m$ has degree $1$. -/
theorem johnsonStarGraph_degree_inr {n k m : ℕ} (vStar : JohnsonVertex n k) (i : Fin m) :
    (johnsonStarGraph n k m vStar).degree (.inr i) = 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnb : (johnsonStarGraph n k m vStar).neighborFinset (.inr i) = {.inl vStar} := by
    ext x; cases x <;> simp [SimpleGraph.mem_neighborFinset]
  rw [hnb, Finset.card_singleton]

/-! ### 3. Symmetric Arcs $A = A_J \sqcup S_+ \sqcup S_-$ and Exact Cardinalities -/

/-- Symmetric arcs $a \in A_J$ internal to the Johnson graph $J(n, k)$. -/
def isJohnsonDart {n k m : ℕ} {vStar : JohnsonVertex n k}
    (d : (johnsonStarGraph n k m vStar).Dart) : Prop :=
  ∃ u w, d.fst = .inl u ∧ d.snd = .inl w
/-- Definitional unfolding of `isJohnsonDart`. -/
theorem isJohnsonDart_def {n k m : ℕ} {vStar : JohnsonVertex n k}
    (d : (johnsonStarGraph n k m vStar).Dart) :
    isJohnsonDart d ↔ ∃ u w, d.fst = .inl u ∧ d.snd = .inl w := Iff.rfl
@[simp, grind =] theorem isJohnsonDart_iff {n k m : ℕ} {vStar : JohnsonVertex n k}
    (d : (johnsonStarGraph n k m vStar).Dart) :
    isJohnsonDart d ↔ d.fst.isLeft ∧ d.snd.isLeft := by
  cases h1 : d.fst <;> cases h2 : d.snd <;> simp [isJohnsonDart, h1, h2]
/-- Decidability of `isJohnsonDart`. -/
instance instDecidablePredIsJohnsonDart {n k m : ℕ} {vStar : JohnsonVertex n k} :
    DecidablePred (isJohnsonDart (n := n) (k := k) (m := m) (vStar := vStar)) :=
  fun d ↦ decidable_of_iff (d.fst.isLeft ∧ d.snd.isLeft) (isJohnsonDart_iff d).symm

/-- Incoming star arcs $a \in S_+$ with $o(a) \in V_S$ and $t(a) = v^*$. -/
def isStarInDart {n k m : ℕ} {vStar : JohnsonVertex n k}
    (d : (johnsonStarGraph n k m vStar).Dart) : Prop :=
  ∃ i, d.fst = .inr i ∧ d.snd = .inl vStar
/-- Definitional unfolding of `isStarInDart`. -/
theorem isStarInDart_def {n k m : ℕ} {vStar : JohnsonVertex n k}
    (d : (johnsonStarGraph n k m vStar).Dart) :
    isStarInDart d ↔ ∃ i, d.fst = .inr i ∧ d.snd = .inl vStar := Iff.rfl
@[simp, grind =] theorem isStarInDart_iff {n k m : ℕ} {vStar : JohnsonVertex n k}
    (d : (johnsonStarGraph n k m vStar).Dart) :
    isStarInDart d ↔ d.fst.isRight ∧ d.snd = .inl vStar := by
  cases h1 : d.fst <;> cases h2 : d.snd <;> simp [isStarInDart, h1, h2]
/-- Decidability of `isStarInDart`. -/
instance instDecidablePredIsStarInDart {n k m : ℕ} {vStar : JohnsonVertex n k} :
    DecidablePred (isStarInDart (n := n) (k := k) (m := m) (vStar := vStar)) :=
  fun d ↦ decidable_of_iff (d.fst.isRight ∧ d.snd = .inl vStar) (isStarInDart_iff d).symm

/-- Outgoing star arcs $a \in S_-$ with $o(a) = v^*$ and $t(a) \in V_S$. -/
def isStarOutDart {n k m : ℕ} {vStar : JohnsonVertex n k}
    (d : (johnsonStarGraph n k m vStar).Dart) : Prop :=
  ∃ i, d.fst = .inl vStar ∧ d.snd = .inr i
/-- Definitional unfolding of `isStarOutDart`. -/
theorem isStarOutDart_def {n k m : ℕ} {vStar : JohnsonVertex n k}
    (d : (johnsonStarGraph n k m vStar).Dart) :
    isStarOutDart d ↔ ∃ i, d.fst = .inl vStar ∧ d.snd = .inr i := Iff.rfl
@[simp, grind =] theorem isStarOutDart_iff {n k m : ℕ} {vStar : JohnsonVertex n k}
    (d : (johnsonStarGraph n k m vStar).Dart) :
    isStarOutDart d ↔ d.fst = .inl vStar ∧ d.snd.isRight := by
  cases h1 : d.fst <;> cases h2 : d.snd <;> simp [isStarOutDart, h1, h2]
/-- Decidability of `isStarOutDart`. -/
instance instDecidablePredIsStarOutDart {n k m : ℕ} {vStar : JohnsonVertex n k} :
    DecidablePred (isStarOutDart (n := n) (k := k) (m := m) (vStar := vStar)) :=
  fun d ↦ decidable_of_iff (d.fst = .inl vStar ∧ d.snd.isRight) (isStarOutDart_iff d).symm

/-- Star arcs $a \in A_S = S_+ \sqcup S_-$. -/
def isStarDart {n k m : ℕ} {vStar : JohnsonVertex n k}
    (d : (johnsonStarGraph n k m vStar).Dart) : Prop :=
  isStarInDart d ∨ isStarOutDart d
/-- Definitional unfolding of `isStarDart`. -/
theorem isStarDart_def {n k m : ℕ} {vStar : JohnsonVertex n k}
    (d : (johnsonStarGraph n k m vStar).Dart) :
    isStarDart d ↔ isStarInDart d ∨ isStarOutDart d := Iff.rfl
@[simp, grind =] theorem isStarDart_iff {n k m : ℕ} {vStar : JohnsonVertex n k}
    (d : (johnsonStarGraph n k m vStar).Dart) :
    isStarDart d ↔ isStarInDart d ∨ isStarOutDart d := Iff.rfl
/-- Decidability of `isStarDart`. -/
instance instDecidablePredIsStarDart {n k m : ℕ} {vStar : JohnsonVertex n k} :
    DecidablePred (isStarDart (n := n) (k := k) (m := m) (vStar := vStar)) :=
  fun d ↦ inferInstanceAs (Decidable (isStarInDart d ∨ isStarOutDart d))

theorem isJohnsonDart_symm {n k m : ℕ} {vStar : JohnsonVertex n k}
    (d : (johnsonStarGraph n k m vStar).Dart) : isJohnsonDart d.symm ↔ isJohnsonDart d := by
  simp [and_comm]
theorem isStarInDart_symm {n k m : ℕ} {vStar : JohnsonVertex n k}
    (d : (johnsonStarGraph n k m vStar).Dart) : isStarInDart d.symm ↔ isStarOutDart d := by
  simp [and_comm]
theorem isStarOutDart_symm {n k m : ℕ} {vStar : JohnsonVertex n k}
    (d : (johnsonStarGraph n k m vStar).Dart) : isStarOutDart d.symm ↔ isStarInDart d := by
  simp [and_comm]
theorem isStarDart_symm {n k m : ℕ} {vStar : JohnsonVertex n k}
    (d : (johnsonStarGraph n k m vStar).Dart) : isStarDart d.symm ↔ isStarDart d := by
  rw [isStarDart_def, isStarDart_def, isStarInDart_symm, isStarOutDart_symm, or_comm]

/-- Every symmetric arc in $J(n, k) \wedge_{v^*} S_m$ lies either in $A_J$ or in $A_S$. -/
theorem not_isJohnsonDart_iff_isStarDart {n k m : ℕ} {vStar : JohnsonVertex n k}
    (d : (johnsonStarGraph n k m vStar).Dart) : ¬ isJohnsonDart d ↔ isStarDart d := by
  have hadj := d.adj
  rcases h1 : d.fst with u | i <;> rcases h2 : d.snd with w | j <;>
    simp_all [isJohnsonDart, isStarDart, isStarInDart, isStarOutDart]

private lemma filter_starDart_eq_union (n k m : ℕ) (vStar : JohnsonVertex n k) :
    (Finset.univ.filter (isStarDart (n := n) (k := k) (m := m) (vStar := vStar))) =
      Finset.univ.filter (isStarInDart (n := n) (k := k) (m := m) (vStar := vStar)) ∪
        Finset.univ.filter (isStarOutDart (n := n) (k := k) (m := m) (vStar := vStar)) := by
  ext d; simp [isStarDart]

private lemma disjoint_filter_starIn_starOut (n k m : ℕ) (vStar : JohnsonVertex n k) :
    Disjoint
      (Finset.univ.filter (isStarInDart (n := n) (k := k) (m := m) (vStar := vStar)))
      (Finset.univ.filter (isStarOutDart (n := n) (k := k) (m := m) (vStar := vStar))) := by
  refine Finset.disjoint_left.mpr fun d h1 h2 ↦ ?_
  simp only [Finset.mem_filter, isStarInDart_iff, isStarOutDart_iff] at h1 h2
  rw [h2.2.1] at h1; cases h1.2.1

/-- The number of Johnson arcs $|A_J|$ equals $k(n - k)\binom{n}{k}$. -/
theorem card_johnsonDarts (n k m : ℕ) (vStar : JohnsonVertex n k) :
    (Finset.univ.filter (isJohnsonDart (n := n) (k := k) (m := m) (vStar := vStar))).card =
      k * (n - k) * Nat.choose n k := by
  classical
  let J := SimpleGraph.johnsonGraph (Fin n) k
  rw [← Fintype.card_subtype]
  have hequiv : {d : (johnsonStarGraph n k m vStar).Dart // isJohnsonDart d} ≃ J.Dart :=
    { toFun := fun ⟨⟨(fst, snd), hadj⟩, hd⟩ ↦ match fst, snd, hadj, hd with
        | .inl u, .inl w, hadj, _ => ⟨(u, w), hadj⟩
        | .inl _, .inr _, _, h => False.elim (by simp [isJohnsonDart] at h)
        | .inr _, .inl _, _, h => False.elim (by simp [isJohnsonDart] at h)
        | .inr _, .inr _, _, h => False.elim (by simp [isJohnsonDart] at h)
      invFun := fun a ↦ ⟨⟨(.inl a.fst, .inl a.snd), a.adj⟩, ⟨a.fst, a.snd, rfl, rfl⟩⟩
      left_inv := fun ⟨⟨(fst, snd), hadj⟩, hd⟩ ↦ by
        obtain ⟨u, w, h1, h2⟩ := hd; dsimp only at h1 h2; subst h1 h2; rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr hequiv]
  have hdart_sum : Fintype.card J.Dart = ∑ u : JohnsonVertex n k, J.degree u := by
    have hsig : J.Dart ≃ Σ u : JohnsonVertex n k, J.neighborSet u :=
      { toFun := fun a ↦ ⟨a.fst, ⟨a.snd, a.adj⟩⟩
        invFun := fun ⟨u, w⟩ ↦ ⟨(u, w.1), w.2⟩
        left_inv := fun a ↦ SimpleGraph.Dart.ext _ _ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.card_congr hsig, Fintype.card_sigma]
    simp_rw [SimpleGraph.card_neighborSet_eq_degree]
  rw [hdart_sum]
  calc ∑ u : JohnsonVertex n k, J.degree u
      = ∑ _u : JohnsonVertex n k, k * (n - k) :=
          Finset.sum_congr rfl fun u _ ↦ johnsonGraph_degree u
    _ = Nat.choose n k * (k * (n - k)) := by
          rw [Finset.sum_const, Finset.card_univ, card_johnsonVertex, nsmul_eq_mul, Nat.cast_id]
    _ = k * (n - k) * Nat.choose n k := Nat.mul_comm _ _

/-- The number of incoming star arcs $|S_+|$ equals $m$. -/
theorem card_starInDarts (n k m : ℕ) (vStar : JohnsonVertex n k) :
    (Finset.univ.filter (isStarInDart (n := n) (k := k) (m := m) (vStar := vStar))).card = m := by
  rw [← Fintype.card_subtype]
  refine (Fintype.card_congr
    { toFun := fun ⟨⟨(fst, snd), hadj⟩, hd⟩ ↦ match fst, snd, hadj, hd with
        | .inr i, _, _, _ => i | .inl _, _, _, h => False.elim (by simp [isStarInDart] at h)
      invFun := fun i ↦ ⟨⟨(.inr i, .inl vStar), rfl⟩, ⟨i, rfl, rfl⟩⟩
      left_inv := fun ⟨⟨(fst, snd), hadj⟩, hd⟩ ↦ by
        obtain ⟨i, h1, h2⟩ := hd; dsimp only at h1 h2; subst h1 h2; rfl
      right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin m)

/-- The number of outgoing star arcs $|S_-|$ equals $m$. -/
theorem card_starOutDarts (n k m : ℕ) (vStar : JohnsonVertex n k) :
    (Finset.univ.filter (isStarOutDart (n := n) (k := k) (m := m) (vStar := vStar))).card = m := by
  rw [← Fintype.card_subtype]
  refine (Fintype.card_congr
    { toFun := fun ⟨⟨(fst, snd), hadj⟩, hd⟩ ↦ match fst, snd, hadj, hd with
        | _, .inr i, _, _ => i | _, .inl _, _, h => False.elim (by simp [isStarOutDart] at h)
      invFun := fun i ↦ ⟨⟨(.inl vStar, .inr i), rfl⟩, ⟨i, rfl, rfl⟩⟩
      left_inv := fun ⟨⟨(fst, snd), hadj⟩, hd⟩ ↦ by
        obtain ⟨i, h1, h2⟩ := hd; dsimp only at h1 h2; subst h1 h2; rfl
      right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin m)

/-- The total number of star arcs $|A_S| = |S_+ \sqcup S_-|$ equals $2m$. -/
theorem card_starDarts (n k m : ℕ) (vStar : JohnsonVertex n k) :
    (Finset.univ.filter
      (isStarDart (n := n) (k := k) (m := m) (vStar := vStar))).card = 2 * m := by
  rw [filter_starDart_eq_union,
    Finset.card_union_of_disjoint (disjoint_filter_starIn_starOut n k m vStar),
    card_starInDarts, card_starOutDarts, two_mul]

/-! ### 4. Shift, Boundary, and Grover Walk Operators -/

private lemma star_ofReal_eq (r : ℝ) : star (r : ℂ) = (r : ℂ) := by simp

/-- The shift operator $S : \mathcal{H}_A \to \mathcal{H}_A$ sending
$\ket{a} \mapsto \ket{a^{-1}}$. -/
def shiftOp (n k m : ℕ) (vStar : JohnsonVertex n k) :
    Matrix (johnsonStarGraph n k m vStar).Dart (johnsonStarGraph n k m vStar).Dart ℂ :=
  Matrix.of fun a b ↦ if a = b.symm then 1 else 0

/-- Definitional expansion of `shiftOp`. -/
theorem shiftOp_def (n k m : ℕ) (vStar : JohnsonVertex n k) :
    shiftOp n k m vStar = Matrix.of fun a b ↦ if a = b.symm then 1 else 0 := rfl

@[simp, grind =]
theorem shiftOp_apply (n k m : ℕ) (vStar : JohnsonVertex n k)
    (a b : (johnsonStarGraph n k m vStar).Dart) :
    shiftOp n k m vStar a b = if a = b.symm then 1 else 0 := rfl

/-- The shift operator is an involution: $S^2 = I_A$. -/
theorem shiftOp_mul_self (n k m : ℕ) (vStar : JohnsonVertex n k) :
    shiftOp n k m vStar * shiftOp n k m vStar = 1 := by
  ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      (∑ c : (johnsonStarGraph n k m vStar).Dart,
        shiftOp n k m vStar a c * shiftOp n k m vStar c b) =
        shiftOp n k m vStar a a.symm * shiftOp n k m vStar a.symm b :=
    Finset.sum_eq_single a.symm
      (fun c _ hc ↦ by have hne : a ≠ c.symm := fun h ↦ hc (by simp [h]); simp [hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)
  rw [hsum]
  have heq : a.symm = b.symm ↔ a = b :=
    ⟨fun h ↦ by simpa using congrArg SimpleGraph.Dart.symm h, fun h ↦ congrArg _ h⟩
  simp [heq]

/-- The shift operator is self-adjoint: $S^* = S$. -/
theorem shiftOp_conjTranspose (n k m : ℕ) (vStar : JohnsonVertex n k) :
    (shiftOp n k m vStar)ᴴ = shiftOp n k m vStar := by
  ext a b; have hiff : b = a.symm ↔ a = b.symm := ⟨fun h ↦ by simp [h], fun h ↦ by simp [h]⟩
  simp [Matrix.conjTranspose_apply, hiff]

/-- The boundary operator $K : \mathcal{H}_A \to \mathcal{H}_V$ projecting onto non-leaf vertices
$V \setminus V_S$ weighted by $\deg(v)^{-1/2}$. -/
noncomputable def boundaryOp (n k m : ℕ) (vStar : JohnsonVertex n k) :
    Matrix (JohnsonStarVertex n k m) (johnsonStarGraph n k m vStar).Dart ℂ :=
  Matrix.of fun v a ↦ if a.snd = v ∧ ∃ u, v = .inl u then
    (Real.sqrt ((johnsonStarGraph n k m vStar).degree v) : ℂ)⁻¹ else 0
/-- Definitional expansion of `boundaryOp`. -/
theorem boundaryOp_def (n k m : ℕ) (vStar : JohnsonVertex n k) :
    boundaryOp n k m vStar = Matrix.of fun v a ↦ if a.snd = v ∧ ∃ u, v = .inl u then
      (Real.sqrt ((johnsonStarGraph n k m vStar).degree v) : ℂ)⁻¹ else 0 := rfl
@[simp, grind =] theorem boundaryOp_apply (n k m : ℕ) (vStar : JohnsonVertex n k)
    (v : JohnsonStarVertex n k m) (a : (johnsonStarGraph n k m vStar).Dart) :
    boundaryOp n k m vStar v a = if a.snd = v ∧ ∃ u, v = .inl u then
      (Real.sqrt ((johnsonStarGraph n k m vStar).degree v) : ℂ)⁻¹ else 0 := rfl

/-- Entrywise formula for $K K^*$: it acts as the identity on positive-degree non-leaf vertices
$V \setminus V_S$ and vanishes on $V_S$. -/
theorem boundaryOp_mul_conjTranspose_apply (n k m : ℕ) (vStar : JohnsonVertex n k)
    (u v : JohnsonStarVertex n k m) :
    (boundaryOp n k m vStar * (boundaryOp n k m vStar)ᴴ) u v =
      if u = v ∧ (∃ w, u = .inl w) ∧ 0 < (johnsonStarGraph n k m vStar).degree u then 1
      else 0 := by
  rw [Matrix.mul_apply]
  by_cases huv : u = v
  · subst huv
    by_cases hu_inl : ∃ w, u = .inl w
    · have hsum : (∑ a : (johnsonStarGraph n k m vStar).Dart,
          boundaryOp n k m vStar u a * (boundaryOp n k m vStar)ᴴ a u) =
          ∑ a ∈ Finset.univ.filter (fun a : (johnsonStarGraph n k m vStar).Dart ↦ a.snd = u),
            (((Real.sqrt ((johnsonStarGraph n k m vStar).degree u))⁻¹ ^ 2 : ℝ) : ℂ) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha : a.snd = u
        · simp only [ha, hu_inl, and_self, ↓reduceIte, Matrix.conjTranspose_apply, boundaryOp_apply]
          rw [← Complex.ofReal_inv, star_ofReal_eq, ← Complex.ofReal_mul, sq]
        · simp [ha]
      have hcard : (Finset.univ.filter
          fun a : (johnsonStarGraph n k m vStar).Dart ↦ a.snd = u).card =
          (johnsonStarGraph n k m vStar).degree u := by
        rw [← (johnsonStarGraph n k m vStar).card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun a _ ↦ a.fst)
          (fun a ha ↦ by
            rw [Finset.mem_filter] at ha
            rw [(johnsonStarGraph n k m vStar).mem_neighborFinset, ← ha.2]; exact a.adj.symm)
          (fun a₁ ha₁ a₂ ha₂ h ↦ by
            rw [Finset.mem_filter] at ha₁ ha₂
            exact SimpleGraph.Dart.ext _ _ (Prod.ext h (ha₁.2.trans ha₂.2.symm)))
          (fun w hw ↦ ⟨⟨(w, u),
            (((johnsonStarGraph n k m vStar).mem_neighborFinset u w).mp hw).symm⟩, by simp, rfl⟩)
      rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul]
      by_cases hdeg : 0 < (johnsonStarGraph n k m vStar).degree u
      · have hpos : (0 : ℝ) < (johnsonStarGraph n k m vStar).degree u := Nat.cast_pos.mpr hdeg
        simp only [hu_inl, hdeg, and_self, ↓reduceIte, inv_pow, Real.sq_sqrt hpos.le,
          Complex.ofReal_inv, Complex.ofReal_natCast]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℂ).mpr hdeg.ne')
      · have hzero : (johnsonStarGraph n k m vStar).degree u = 0 := Nat.eq_zero_of_not_pos hdeg
        simp [hzero]
    · simp only [hu_inl, false_and, and_false, ↓reduceIte, Matrix.conjTranspose_apply,
        boundaryOp_apply, zero_mul, Finset.sum_const_zero]
  · simp only [huv, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases ha : a.snd = u
    · simp [Matrix.conjTranspose_apply, ha, huv]
    · simp [ha]

private lemma conjTranspose_mul_boundaryOp_apply (n k m : ℕ) (vStar : JohnsonVertex n k)
    (a b : (johnsonStarGraph n k m vStar).Dart) :
    ((boundaryOp n k m vStar)ᴴ * boundaryOp n k m vStar) a b =
      if a.snd = b.snd ∧ ∃ w, a.snd = .inl w then
        ((johnsonStarGraph n k m vStar).degree a.snd : ℂ)⁻¹
      else 0 := by
  rw [Matrix.mul_apply]
  have hsum : (∑ v : JohnsonStarVertex n k m,
      (boundaryOp n k m vStar)ᴴ a v * boundaryOp n k m vStar v b) =
      (boundaryOp n k m vStar)ᴴ a a.snd * boundaryOp n k m vStar a.snd b :=
    Finset.sum_eq_single a.snd (fun v _ hv ↦ by simp [Matrix.conjTranspose_apply, Ne.symm hv])
      (fun h ↦ absurd (Finset.mem_univ _) h)
  rw [hsum]
  by_cases hab : a.snd = b.snd
  · by_cases hw : ∃ w, a.snd = .inl w
    · have hw' : ∃ w, b.snd = .inl w := hab ▸ hw
      simp only [hab, hw', and_self, ↓reduceIte, Matrix.conjTranspose_apply, boundaryOp_apply]
      rw [← hab, ← Complex.ofReal_inv, star_ofReal_eq, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_inv, Complex.ofReal_natCast]
    · simp [Matrix.conjTranspose_apply, hw]
  · simp [Matrix.conjTranspose_apply, hab, Ne.symm hab]

private lemma boundaryOp_mul_conjTranspose_mul_boundaryOp (n k m : ℕ) (vStar : JohnsonVertex n k) :
    boundaryOp n k m vStar * ((boundaryOp n k m vStar)ᴴ * boundaryOp n k m vStar) =
      boundaryOp n k m vStar := by
  rw [← Matrix.mul_assoc]; ext v a; rw [Matrix.mul_apply]
  have hsum : (∑ u : JohnsonStarVertex n k m,
      (boundaryOp n k m vStar * (boundaryOp n k m vStar)ᴴ) v u * boundaryOp n k m vStar u a) =
      (boundaryOp n k m vStar * (boundaryOp n k m vStar)ᴴ) v v * boundaryOp n k m vStar v a :=
    Finset.sum_eq_single v (fun u _ hu ↦ by simp [boundaryOp_mul_conjTranspose_apply, Ne.symm hu])
      (fun h ↦ absurd (Finset.mem_univ _) h)
  rw [hsum, boundaryOp_mul_conjTranspose_apply]
  by_cases hcond : a.snd = v ∧ ∃ w, v = .inl w
  · have hdeg : 0 < (johnsonStarGraph n k m vStar).degree v := by
      rw [← hcond.1, ← (johnsonStarGraph n k m vStar).card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr
        ⟨a.fst, ((johnsonStarGraph n k m vStar).mem_neighborFinset _ _).mpr a.adj.symm⟩
    simp [hcond, hdeg]
  · simp only [boundaryOp_apply, hcond, ↓reduceIte, mul_zero]

/-- The discrete-time Grover quantum walk operator $U = S(2K^*K - I_A)$ on
$J(n, k) \wedge_{v^*} S_m$. -/
noncomputable def groverWalkOp (n k m : ℕ) (vStar : JohnsonVertex n k) :
    Matrix (johnsonStarGraph n k m vStar).Dart (johnsonStarGraph n k m vStar).Dart ℂ :=
  shiftOp n k m vStar * ((2 : ℂ) • ((boundaryOp n k m vStar)ᴴ * boundaryOp n k m vStar) - 1)
/-- Definitional expansion of `groverWalkOp`. -/
theorem groverWalkOp_def (n k m : ℕ) (vStar : JohnsonVertex n k) :
    groverWalkOp n k m vStar = shiftOp n k m vStar *
      ((2 : ℂ) • ((boundaryOp n k m vStar)ᴴ * boundaryOp n k m vStar) - 1) := rfl

/-- Explicit entrywise formula for the Grover walk matrix $U = S(2K^*K - I_A)$. -/
@[simp, grind =]
theorem groverWalkOp_apply (n k m : ℕ) (vStar : JohnsonVertex n k)
    (a b : (johnsonStarGraph n k m vStar).Dart) :
    groverWalkOp n k m vStar a b =
      if a = b.symm then
        if ∃ w, b.snd = .inl w then 2 / ((johnsonStarGraph n k m vStar).degree b.snd : ℂ) - 1
        else -1
      else if b.snd = a.fst ∧ ∃ w, b.snd = .inl w then
        2 / ((johnsonStarGraph n k m vStar).degree b.snd : ℂ)
      else 0 := by
  let C := (2 : ℂ) • ((boundaryOp n k m vStar)ᴴ * boundaryOp n k m vStar) - 1
  rw [groverWalkOp_def, Matrix.mul_apply]
  have hsum : (∑ c : (johnsonStarGraph n k m vStar).Dart, shiftOp n k m vStar a c * C c b) =
      C a.symm b := by
    rw [Finset.sum_eq_single a.symm
      (fun c _ hc ↦ by have hne : a ≠ c.symm := fun h ↦ hc (by simp [h]); simp [hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  rw [hsum]; dsimp only [C]
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, conjTranspose_mul_boundaryOp_apply]
  have hsnd : a.symm.snd = a.fst := rfl
  rw [hsnd]
  have hsymm_eq : a.symm = b ↔ a = b.symm := ⟨fun h ↦ by simp [← h], fun h ↦ by simp [h]⟩
  by_cases h1 : a = b.symm
  · have h2 : a.fst = b.snd := by rw [h1]; rfl
    rw [h2]; by_cases hw : ∃ w, b.snd = .inl w <;> simp [Matrix.one_apply, h1, hw, div_eq_mul_inv]
  · by_cases h2 : b.snd = a.fst
    · have h2' : a.fst = b.snd := h2.symm; rw [h2']; simp [hsymm_eq, h1, div_eq_mul_inv]
    · have hne : a.fst ≠ b.snd := fun h ↦ h2 h.symm; simp [hsymm_eq, h1, h2, hne]

private lemma coin_mul_self (n k m : ℕ) (vStar : JohnsonVertex n k) :
    let C := (2 : ℂ) • ((boundaryOp n k m vStar)ᴴ * boundaryOp n k m vStar) - 1
    C * C = 1 := by
  intro C; set P := (boundaryOp n k m vStar)ᴴ * boundaryOp n k m vStar
  have hP2 : P * P = P := by
    calc P * P = (boundaryOp n k m vStar)ᴴ *
          (boundaryOp n k m vStar * ((boundaryOp n k m vStar)ᴴ * boundaryOp n k m vStar)) := by
            simp only [P, Matrix.mul_assoc]
      _ = P := by rw [boundaryOp_mul_conjTranspose_mul_boundaryOp]
  rw [show C = (2 : ℂ) • P - 1 from rfl, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hP2]
  ext a b; simp; ring

private lemma coin_conjTranspose (n k m : ℕ) (vStar : JohnsonVertex n k) :
    ((2 : ℂ) • ((boundaryOp n k m vStar)ᴴ * boundaryOp n k m vStar) - 1)ᴴ =
      (2 : ℂ) • ((boundaryOp n k m vStar)ᴴ * boundaryOp n k m vStar) - 1 := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]; norm_num

/-- Right unitarity of the Grover walk operator: $U U^* = I_A$. -/
theorem groverWalkOp_mul_conjTranspose (n k m : ℕ) (vStar : JohnsonVertex n k) :
    groverWalkOp n k m vStar * (groverWalkOp n k m vStar)ᴴ = 1 := by
  rw [groverWalkOp_def, Matrix.conjTranspose_mul, shiftOp_conjTranspose, coin_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (shiftOp n k m vStar), coin_mul_self,
    Matrix.one_mul, shiftOp_mul_self]

/-- Left unitarity of the Grover walk operator: $U^* U = I_A$. -/
theorem conjTranspose_mul_groverWalkOp (n k m : ℕ) (vStar : JohnsonVertex n k) :
    (groverWalkOp n k m vStar)ᴴ * groverWalkOp n k m vStar = 1 := by
  rw [groverWalkOp_def, Matrix.conjTranspose_mul, shiftOp_conjTranspose, coin_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc (shiftOp n k m vStar) (shiftOp n k m vStar),
    shiftOp_mul_self, Matrix.one_mul, coin_mul_self]

/-- Phase reversal at leaves: for an outgoing star arc $a \in S_-$ ($t(a) \in V_S$),
$U\ket{a} = -\ket{a^{-1}}$. -/
theorem groverWalkOp_mulVec_single_starOut {n k m : ℕ} {vStar : JohnsonVertex n k}
    {a : (johnsonStarGraph n k m vStar).Dart} (ha : isStarOutDart a) :
    groverWalkOp n k m vStar *ᵥ Pi.single a (1 : ℂ) = -Pi.single a.symm (1 : ℂ) := by
  ext c
  simp only [Matrix.mulVec_single, Matrix.col_apply, Pi.smul_apply, op_smul_eq_smul, one_smul,
    groverWalkOp_apply, Pi.neg_apply]
  obtain ⟨i, _, hsnd⟩ := ha
  have hnot : ¬ ∃ w, a.snd = .inl w := by rw [hsnd]; rintro ⟨w, h⟩; cases h
  have hnot_eq : ¬ (a.snd = c.fst ∧ ∃ w, a.snd = .inl w) := fun h ↦ hnot h.2
  by_cases hc : c = a.symm
  · subst hc; simp only [hnot, ↓reduceIte, Pi.single_eq_same]
  · simp only [hc, hnot_eq, ↓reduceIte, Pi.single_eq_of_ne hc, neg_zero]

/-! ### 5. Initial State, Evolution, and Star Finding Probability -/

/-- The initial state $\ket{\psi_0} = |A_J|^{-1/2} \sum_{a \in A_J} \ket{a}$, uniform on the
Johnson graph arcs $A_J$ and vanishing on $A_S$. -/
noncomputable def initialState (n k m : ℕ) (vStar : JohnsonVertex n k) :
    (johnsonStarGraph n k m vStar).Dart → ℂ := fun a ↦
  if isJohnsonDart a then (Real.sqrt ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) : ℂ)⁻¹ else 0
/-- Definitional expansion of `initialState`. -/
theorem initialState_def (n k m : ℕ) (vStar : JohnsonVertex n k) :
    initialState n k m vStar = fun a ↦
      if isJohnsonDart a then (Real.sqrt ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) : ℂ)⁻¹ else 0 :=
  rfl
@[simp, grind =] theorem initialState_apply (n k m : ℕ) (vStar : JohnsonVertex n k)
    (a : (johnsonStarGraph n k m vStar).Dart) :
    initialState n k m vStar a =
      if isJohnsonDart a then (Real.sqrt ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) : ℂ)⁻¹ else 0 :=
  rfl

/-- The initial state $\ket{\psi_0}$ is a unit vector when $1 \le k < n$. -/
theorem initialState_norm_sq {n k m : ℕ} (vStar : JohnsonVertex n k) (hk1 : 1 ≤ k) (hkn : k < n) :
    ∑ a : (johnsonStarGraph n k m vStar).Dart, ‖initialState n k m vStar a‖ ^ 2 = 1 := by
  let N : ℕ := k * (n - k) * Nat.choose n k
  have hsum : (∑ a : (johnsonStarGraph n k m vStar).Dart, ‖initialState n k m vStar a‖ ^ 2) =
      ∑ a ∈ Finset.univ.filter (isJohnsonDart (n := n) (k := k) (m := m) (vStar := vStar)),
        ((N : ℝ)⁻¹) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : isJohnsonDart a
    · simp only [initialState_apply, ha, ↓reduceIte, N]
      rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg
        (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    · simp only [initialState_apply, ha, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
  rw [hsum, Finset.sum_const, card_johnsonDarts, nsmul_eq_mul]
  have hN_pos : 0 < N :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.choose_pos (by omega))
  exact mul_inv_cancel₀ (Nat.cast_pos.mpr hN_pos).ne'

/-- The $t$-step quantum walk state $\ket{\psi_t} = U^t \ket{\psi_0}$. -/
noncomputable def evolveState (n k m : ℕ) (vStar : JohnsonVertex n k) (t : ℕ) :
    (johnsonStarGraph n k m vStar).Dart → ℂ :=
  (groverWalkOp n k m vStar ^ t) *ᵥ initialState n k m vStar
/-- Definitional expansion of `evolveState`. -/
theorem evolveState_def (n k m : ℕ) (vStar : JohnsonVertex n k) (t : ℕ) :
    evolveState n k m vStar t = (groverWalkOp n k m vStar ^ t) *ᵥ initialState n k m vStar := rfl
@[simp] theorem evolveState_zero (n k m : ℕ) (vStar : JohnsonVertex n k) :
    evolveState n k m vStar 0 = initialState n k m vStar := by
  rw [evolveState_def, pow_zero, Matrix.one_mulVec]
theorem evolveState_succ (n k m : ℕ) (vStar : JohnsonVertex n k) (t : ℕ) :
    evolveState n k m vStar (t + 1) = groverWalkOp n k m vStar *ᵥ evolveState n k m vStar t := by
  rw [evolveState_def, evolveState_def, pow_succ', Matrix.mulVec_mulVec]

/-- The finding probability $p_s(t) = \sum_{a \in A_S} |\braket{a | \psi_t}|^2$ of the star
graph $S_m$ after $t$ steps. -/
noncomputable def starFindingProb (n k m : ℕ) (vStar : JohnsonVertex n k) (t : ℕ) : ℝ :=
  ∑ a ∈ Finset.univ.filter (isStarDart (n := n) (k := k) (m := m) (vStar := vStar)),
    ‖evolveState n k m vStar t a‖ ^ 2
/-- Definitional expansion of `starFindingProb`. -/
theorem starFindingProb_def (n k m : ℕ) (vStar : JohnsonVertex n k) (t : ℕ) :
    starFindingProb n k m vStar t =
      ∑ a ∈ Finset.univ.filter (isStarDart (n := n) (k := k) (m := m) (vStar := vStar)),
        ‖evolveState n k m vStar t a‖ ^ 2 := rfl
/-- The star finding probability $p_s(t)$ is always nonnegative. -/
theorem starFindingProb_nonneg (n k m : ℕ) (vStar : JohnsonVertex n k) (t : ℕ) :
    0 ≤ starFindingProb n k m vStar t :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- At $t = 0$, the probability of finding the star graph vanishes: $p_s(0) = 0$. -/
theorem starFindingProb_zero (n k m : ℕ) (vStar : JohnsonVertex n k) :
    starFindingProb n k m vStar 0 = 0 := by
  rw [starFindingProb_def]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  have hnot : ¬ isJohnsonDart a :=
    (not_isJohnsonDart_iff_isStarDart a).mpr (Finset.mem_filter.mp ha).2
  simp only [evolveState_zero, initialState_apply, hnot, ↓reduceIte, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
/-- Decomposition of $p_s(t)$ into incoming and outgoing star arc contributions $S_+$ and $S_-$. -/
theorem starFindingProb_eq_sum_starIn_add_starOut (n k m : ℕ) (vStar : JohnsonVertex n k) (t : ℕ) :
    starFindingProb n k m vStar t =
      (∑ a ∈ Finset.univ.filter (isStarInDart (n := n) (k := k) (m := m) (vStar := vStar)),
        ‖evolveState n k m vStar t a‖ ^ 2) +
      (∑ a ∈ Finset.univ.filter (isStarOutDart (n := n) (k := k) (m := m) (vStar := vStar)),
        ‖evolveState n k m vStar t a‖ ^ 2) := by
  rw [starFindingProb_def, filter_starDart_eq_union,
    Finset.sum_union (disjoint_filter_starIn_starOut n k m vStar)]

end Papers.arxiv_2411_01468
