module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiarash Banihashem, MohammadTaghi
   Hajiaghayi, Dariusz R. Kowalski, Jan Olkowski, Max Springer, "Dynamic Metric Embedding into
   $\ell_p$ Space", arXiv:2406.17210, https://arxiv.org/abs/2406.17210. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17210.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bound for Explicit Maintenance of Fully Dynamic Embeddings

This module formalizes Section 3 (`sec:lower_bound`, Theorem 3.1 at `main.tex:467-470` and its
summary Theorem 1.2 at `main.tex:285-287`) of Banihashem et al., *"Dynamic Metric Embedding into
$\ell_p$ Space"* (`arXiv:2406.17210`).

## Main definitions

* `twoCliqueGraph`, `twoCliqueWeight`, `twoCliqueWeightedGraph`: two unit-weight cliques `H` and
  `H'` on `n` vertices each joined by a single bridge edge of weight `bridgeW`.
* `alternatingTwoCliqueSeq`: the oblivious alternating update sequence setting the bridge weight
  to `1` on even steps and `W` on odd steps.

## Main results

* `changedVertices_ge_of_nonContracting`: switching bridge weight between `1` and `W` forces at
  least `n` vertex embedding updates whenever non-contracting distortion `D` satisfies `3 * D < W`.
* `changedVertices_ge_of_scaleInvariant`: even for scale-invariant distortion `D` with
  `3 * D ^ 2 < W`, at least `n - 1` vertices must move.
* `alternating_total_changes_ge`: alternating updates force `≥ n` changes per step and `≥ T * n`
  total changes over `T` updates (ruling out amortization).
* `fully_dynamic_lower_bound_whp`: Theorem 3.1 / Theorem 1.2 for randomized fully dynamic
  algorithms maintaining an $\ell_p$ embedding with high probability.
-/

public section

namespace Papers.arxiv_2406_17210

open scoped BigOperators ENNReal

/-! ### Two-Clique-Plus-Bridge Construction -/

/-- The underlying graph consisting of two `n`-cliques `H` (`Sum.inl`) and `H'` (`Sum.inr`)
connected by a single bridge edge between `Sum.inl ⟨0, hn⟩` and `Sum.inr ⟨0, hn⟩`
(`main.tex:474-480`). -/
def twoCliqueGraph (n : ℕ) (hn : 0 < n) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj x y :=
    (∃ a b : Fin n, a ≠ b ∧ x = Sum.inl a ∧ y = Sum.inl b) ∨
    (∃ a b : Fin n, a ≠ b ∧ x = Sum.inr a ∧ y = Sum.inr b) ∨
    (x = Sum.inl ⟨0, hn⟩ ∧ y = Sum.inr ⟨0, hn⟩) ∨
    (x = Sum.inr ⟨0, hn⟩ ∧ y = Sum.inl ⟨0, hn⟩)
  symm := ⟨fun x y h ↦ by
    rcases h with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨b, a, hab.symm, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨b, a, hab.symm, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨a, b, hab, hx1, hx2⟩ | ⟨a, b, hab, hx1, hx2⟩ | ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · exact hab (Sum.inl.inj (hx1.symm.trans hx2))
    · exact hab (Sum.inr.inj (hx1.symm.trans hx2))
    · exact Sum.inl_ne_inr (hx1.symm.trans hx2)
    · exact Sum.inr_ne_inl (hx1.symm.trans hx2)⟩

/-- Edge weights on `twoCliqueGraph n hn`: unit weight on clique edges and `bridgeW` on the
bridge edge `s(inl 0, inr 0)`. -/
noncomputable def twoCliqueWeight (n : ℕ) (hn : 0 < n) (bridgeW : ℝ) :
    Sym2 (Fin n ⊕ Fin n) → ℝ :=
  fun e ↦ if e = s(Sum.inl ⟨0, hn⟩, Sum.inr ⟨0, hn⟩) then bridgeW else 1

theorem twoCliqueGraph_connected (n : ℕ) (hn : 0 < n) : (twoCliqueGraph n hn).Connected := by
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, hn⟩⟩
  refine SimpleGraph.Connected.mk fun x y ↦ ?_
  have hreach_inl : ∀ a : Fin n, (twoCliqueGraph n hn).Reachable (Sum.inl a) (Sum.inl ⟨0, hn⟩) := by
    intro a
    by_cases ha : a = ⟨0, hn⟩
    · subst ha; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (Or.inl ⟨a, ⟨0, hn⟩, ha, rfl, rfl⟩)
  have hbridge : (twoCliqueGraph n hn).Reachable (Sum.inl ⟨0, hn⟩) (Sum.inr ⟨0, hn⟩) :=
    SimpleGraph.Adj.reachable (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hreach_inr : ∀ b : Fin n, (twoCliqueGraph n hn).Reachable (Sum.inr b) (Sum.inl ⟨0, hn⟩) := by
    intro b
    by_cases hb : b = ⟨0, hn⟩
    · subst hb; exact hbridge.symm
    · exact (SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨b, ⟨0, hn⟩, hb, rfl, rfl⟩))).trans
        hbridge.symm
  have hto0 : ∀ z : Fin n ⊕ Fin n, (twoCliqueGraph n hn).Reachable z (Sum.inl ⟨0, hn⟩) := by
    rintro (a | b)
    · exact hreach_inl a
    · exact hreach_inr b
  exact (hto0 x).trans (hto0 y).symm

/-- The weighted graph `G(n, bridgeW)` of two unit-weight `n`-cliques joined by a bridge of weight
`bridgeW`. -/
noncomputable def twoCliqueWeightedGraph (n : ℕ) (hn : 0 < n) (bridgeW : ℝ) (hW : 0 < bridgeW) :
    SimpleGraph.WeightedGraph (Fin n ⊕ Fin n) where
  graph := twoCliqueGraph n hn
  weight := twoCliqueWeight n hn bridgeW
  weight_pos := by
    intro u v _
    unfold twoCliqueWeight
    split_ifs
    · exact hW
    · exact zero_lt_one
  connected := twoCliqueGraph_connected n hn

theorem twoCliqueWeight_nonneg {n : ℕ} {hn : 0 < n} {bridgeW : ℝ} (hW : 0 ≤ bridgeW)
    (e : Sym2 (Fin n ⊕ Fin n)) : 0 ≤ twoCliqueWeight n hn bridgeW e := by
  unfold twoCliqueWeight
  split_ifs
  · exact hW
  · exact zero_le_one

theorem twoCliqueWeight_ge_one {n : ℕ} {hn : 0 < n} {bridgeW : ℝ} (hW : 1 ≤ bridgeW)
    (e : Sym2 (Fin n ⊕ Fin n)) : 1 ≤ twoCliqueWeight n hn bridgeW e := by
  unfold twoCliqueWeight
  split_ifs
  · exact hW
  · exact le_rfl

theorem twoClique_wdist_inl_inl {n : ℕ} {hn : 0 < n} {bridgeW : ℝ} (hW : 1 ≤ bridgeW)
    {a b : Fin n} (hab : a ≠ b) :
    wdist (twoCliqueWeightedGraph n hn bridgeW (lt_of_lt_of_le zero_lt_one hW))
      (Sum.inl a) (Sum.inl b) = 1 := by
  set Wg := twoCliqueWeightedGraph n hn bridgeW (lt_of_lt_of_le zero_lt_one hW)
  refine le_antisymm ?_ ?_
  · have hadj : Wg.graph.Adj (Sum.inl a) (Sum.inl b) :=
      show (∃ x y : Fin n, x ≠ y ∧ Sum.inl a = Sum.inl x ∧ Sum.inl b = Sum.inl y) ∨ _ from
        Or.inl ⟨a, b, hab, rfl, rfl⟩
    have hne : s(Sum.inl a, Sum.inl b) ≠
        s(Sum.inl (⟨0, hn⟩ : Fin n), Sum.inr (⟨0, hn⟩ : Fin n)) := by
      intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Sum.inl_ne_inr h2
      · exact Sum.inl_ne_inr h1
    calc
      wdist Wg (Sum.inl a) (Sum.inl b) ≤ Wg.weight s(Sum.inl a, Sum.inl b) := wdist_adj_le Wg hadj
      _ = 1 := by simp [Wg, twoCliqueWeightedGraph, twoCliqueWeight, hne]
  · obtain ⟨p, -, hp⟩ := exists_isPath_walkLength_eq_wdist Wg (Sum.inl a) (Sum.inl b)
    rw [← hp]
    cases p with
    | nil => exact absurd rfl hab
    | @cons _ v _ hadj q =>
      rw [SimpleGraph.walkLength_cons]
      have hq := SimpleGraph.walkLength_nonneg Wg.weight Wg.weight_nonneg q
      have h1 : 1 ≤ Wg.weight s(Sum.inl a, v) := twoCliqueWeight_ge_one hW _
      linarith

private theorem walkLength_cross_bridge_ge {n : ℕ} {hn : 0 < n} {bridgeW : ℝ}
    (hW : 0 ≤ bridgeW) {x y : Fin n ⊕ Fin n} (p : (twoCliqueGraph n hn).Walk x y) :
    x.isLeft → y.isRight → bridgeW ≤ SimpleGraph.walkLength (twoCliqueWeight n hn bridgeW) p := by
  induction p with
  | @nil u =>
    intro hx hy
    cases u with
    | inl _ => exact absurd hy Bool.false_ne_true
    | inr _ => exact absurd hx Bool.false_ne_true
  | @cons u v z hadj q ih =>
    intro hu hz
    rw [SimpleGraph.walkLength_cons]
    have hq0 : 0 ≤ SimpleGraph.walkLength (twoCliqueWeight n hn bridgeW) q :=
      SimpleGraph.walkLength_nonneg _ (fun _ _ _ ↦ twoCliqueWeight_nonneg hW _) q
    by_cases hvL : v.isLeft = true
    · have hih := ih hvL hz
      have hw0 := twoCliqueWeight_nonneg (hn := hn) hW s(u, v)
      linarith
    · rcases hadj with ⟨a₁, a₂, _, _, hv'⟩ | ⟨a₁, a₂, _, hu', _⟩ | ⟨hu', hv'⟩ | ⟨hu', _⟩
      · exact absurd (by simp [hv']) hvL
      · simp [hu'] at hu
      · have heq : s(u, v) = s(Sum.inl ⟨0, hn⟩, Sum.inr ⟨0, hn⟩) := by rw [hu', hv']
        have hbw : twoCliqueWeight n hn bridgeW s(u, v) = bridgeW := by
          simp [twoCliqueWeight, heq]
        linarith
      · simp [hu'] at hu

theorem twoClique_wdist_inl_inr_ge {n : ℕ} {hn : 0 < n} {bridgeW : ℝ} (hW : 0 < bridgeW)
    (a b : Fin n) :
    bridgeW ≤ wdist (twoCliqueWeightedGraph n hn bridgeW hW) (Sum.inl a) (Sum.inr b) := by
  set Wg := twoCliqueWeightedGraph n hn bridgeW hW
  obtain ⟨p, -, hp⟩ := exists_isPath_walkLength_eq_wdist Wg (Sum.inl a) (Sum.inr b)
  rw [← hp]
  exact walkLength_cross_bridge_ge hW.le p rfl rfl

theorem twoClique_wdist_inl_inr_le_three {n : ℕ} {hn : 0 < n} (a b : Fin n) :
    wdist (twoCliqueWeightedGraph n hn 1 zero_lt_one) (Sum.inl a) (Sum.inr b) ≤ 3 := by
  set Wg := twoCliqueWeightedGraph n hn 1 zero_lt_one
  have h1 : wdist Wg (Sum.inl a) (Sum.inl ⟨0, hn⟩) ≤ 1 := by
    by_cases ha : a = ⟨0, hn⟩
    · subst ha; rw [wdist_self]; exact zero_le_one
    · rw [twoClique_wdist_inl_inl le_rfl ha]
  have h2 : wdist Wg (Sum.inl ⟨0, hn⟩) (Sum.inr ⟨0, hn⟩) ≤ 1 := by
    have hadj : Wg.graph.Adj (Sum.inl ⟨0, hn⟩) (Sum.inr ⟨0, hn⟩) :=
      Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    calc
      wdist Wg (Sum.inl ⟨0, hn⟩) (Sum.inr ⟨0, hn⟩)
          ≤ Wg.weight s(Sum.inl ⟨0, hn⟩, Sum.inr ⟨0, hn⟩) := wdist_adj_le Wg hadj
      _ = 1 := by simp [Wg, twoCliqueWeightedGraph, twoCliqueWeight]
  have h3 : wdist Wg (Sum.inr ⟨0, hn⟩) (Sum.inr b) ≤ 1 := by
    by_cases hb : b = ⟨0, hn⟩
    · subst hb; rw [wdist_self]; exact zero_le_one
    · have hadj : Wg.graph.Adj (Sum.inr ⟨0, hn⟩) (Sum.inr b) :=
        Or.inr (Or.inl ⟨⟨0, hn⟩, b, Ne.symm hb, rfl, rfl⟩)
      calc
        wdist Wg (Sum.inr ⟨0, hn⟩) (Sum.inr b) ≤ Wg.weight s(Sum.inr ⟨0, hn⟩, Sum.inr b) :=
          wdist_adj_le Wg hadj
        _ = 1 := by simp [Wg, twoCliqueWeightedGraph, twoCliqueWeight]
  have htri1 := wdist_triangle Wg (Sum.inl a) (Sum.inl ⟨0, hn⟩) (Sum.inr b)
  have htri2 := wdist_triangle Wg (Sum.inl ⟨0, hn⟩) (Sum.inr ⟨0, hn⟩) (Sum.inr b)
  linarith

/-! ### Deterministic One-Step and Alternating Lower Bounds -/

/-- One-step deterministic lower bound (`main.tex:485-487`): when the bridge weight changes from
`1` to `W` (or `W` to `1`), any two non-contracting embeddings with distortion at most `D < W / 3`
must differ on at least `n` vertices. -/
theorem changedVertices_ge_of_nonContracting {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    {n : ℕ} (hn : 0 < n) {W D : ℝ} (hW : 0 < W) (hDW : 3 * D < W)
    {φ₀ φ₁ : Fin n ⊕ Fin n → X}
    (h0 : HasNonContractingDistortion
      (wdist (twoCliqueWeightedGraph n hn 1 zero_lt_one)) φ₀ D)
    (h1 : HasNonContractingDistortion
      (wdist (twoCliqueWeightedGraph n hn W hW)) φ₁ D) :
    n ≤ (changedVertices φ₀ φ₁).card := by
  by_contra hlt
  push Not at hlt
  have hexL : ∃ a : Fin n, φ₁ (Sum.inl a) = φ₀ (Sum.inl a) := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ.image (Sum.inl : Fin n → Fin n ⊕ Fin n)) ⊆ changedVertices φ₀ φ₁ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      exact mem_changedVertices_iff.mpr (hall a)
    have hcard : n ≤ (changedVertices φ₀ φ₁).card := by
      have himg : (Finset.univ.image (Sum.inl : Fin n → Fin n ⊕ Fin n)).card = n := by
        rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]
      linarith [Finset.card_le_card hsub]
    omega
  have hexR : ∃ b : Fin n, φ₁ (Sum.inr b) = φ₀ (Sum.inr b) := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ.image (Sum.inr : Fin n → Fin n ⊕ Fin n)) ⊆ changedVertices φ₀ φ₁ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨b, _, rfl⟩
      exact mem_changedVertices_iff.mpr (hall b)
    have hcard : n ≤ (changedVertices φ₀ φ₁).card := by
      have himg : (Finset.univ.image (Sum.inr : Fin n → Fin n ⊕ Fin n)).card = n := by
        rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]
      linarith [Finset.card_le_card hsub]
    omega
  obtain ⟨a, ha⟩ := hexL
  obtain ⟨b, hb⟩ := hexR
  have hD0 : 0 ≤ D := by
    have hdist0 := h0.le_dist (Sum.inl a) (Sum.inr b)
    have hdist1 := h0.dist_le (Sum.inl a) (Sum.inr b)
    have hpos : 0 < wdist (twoCliqueWeightedGraph n hn 1 zero_lt_one) (Sum.inl a) (Sum.inr b) :=
      wdist_pos_of_ne _ Sum.inl_ne_inr
    nlinarith
  have hlow : W ≤ dist (φ₁ (Sum.inl a)) (φ₁ (Sum.inr b)) :=
    (twoClique_wdist_inl_inr_ge hW a b).trans (h1.le_dist (Sum.inl a) (Sum.inr b))
  have hhigh : dist (φ₀ (Sum.inl a)) (φ₀ (Sum.inr b)) ≤ 3 * D := by
    calc
      dist (φ₀ (Sum.inl a)) (φ₀ (Sum.inr b))
          ≤ D * wdist (twoCliqueWeightedGraph n hn 1 zero_lt_one) (Sum.inl a) (Sum.inr b) :=
            h0.dist_le (Sum.inl a) (Sum.inr b)
      _ ≤ D * 3 := mul_le_mul_of_nonneg_left (twoClique_wdist_inl_inr_le_three a b) hD0
      _ = 3 * D := by ring
  rw [ha, hb] at hlow
  linarith

/-- Symmetric version of `changedVertices_ge_of_nonContracting` when switching from `W` back to `1`
(`main.tex:488`). -/
theorem changedVertices_ge_of_nonContracting_rev {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    {n : ℕ} (hn : 0 < n) {W D : ℝ} (hW : 0 < W) (hDW : 3 * D < W)
    {φ₀ φ₁ : Fin n ⊕ Fin n → X}
    (h0 : HasNonContractingDistortion
      (wdist (twoCliqueWeightedGraph n hn W hW)) φ₀ D)
    (h1 : HasNonContractingDistortion
      (wdist (twoCliqueWeightedGraph n hn 1 zero_lt_one)) φ₁ D) :
    n ≤ (changedVertices φ₀ φ₁).card := by
  rw [changedVertices_comm]
  exact changedVertices_ge_of_nonContracting hn hW hDW h1 h0

/-- Scale-invariant version: even without assuming non-contraction, if `n ≥ 2` and two embeddings
have distortion at most `D` with `3 * D ^ 2 < W`, at least `n - 1` vertices must move. -/
theorem changedVertices_ge_of_scaleInvariant {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    {n : ℕ} (hn : 2 ≤ n) {W D : ℝ} (hW : 1 ≤ W) (hDW : 3 * D ^ 2 < W)
    {φ₀ φ₁ : Fin n ⊕ Fin n → X}
    (h0 : HasDistortion (wdist (twoCliqueWeightedGraph n (by omega) 1 zero_lt_one)) φ₀ D)
    (h1 : HasDistortion
      (wdist (twoCliqueWeightedGraph n (by omega) W (lt_of_lt_of_le zero_lt_one hW))) φ₁ D) :
    n - 1 ≤ (changedVertices φ₀ φ₁).card := by
  have hn0 : 0 < n := by omega
  obtain ⟨a₀, b₀, hbd0_raw, hab₀⟩ := (hasDistortion_iff _ _ _).mp h0
  obtain ⟨ha₀, hb₀, hbd₀⟩ := (hasDistortionBounds_iff _ _ _ _).mp hbd0_raw
  obtain ⟨a₁, b₁, hbd1_raw, hab₁⟩ := (hasDistortion_iff _ _ _).mp h1
  obtain ⟨ha₁, hb₁, hbd₁⟩ := (hasDistortionBounds_iff _ _ _ _).mp hbd1_raw
  by_contra hlt
  push Not at hlt
  have hLcard : 2 ≤ (Finset.univ.filter fun a : Fin n ↦ φ₁ (Sum.inl a) = φ₀ (Sum.inl a)).card := by
    set S := Finset.univ.filter fun a : Fin n ↦ φ₁ (Sum.inl a) ≠ φ₀ (Sum.inl a)
    have hS : S.card ≤ (changedVertices φ₀ φ₁).card := by
      have hsub : S.image (Sum.inl : Fin n → Fin n ⊕ Fin n) ⊆ changedVertices φ₀ φ₁ := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact mem_changedVertices_iff.mpr ha
      calc
        S.card = (S.image (Sum.inl : Fin n → Fin n ⊕ Fin n)).card :=
          (Finset.card_image_of_injective S Sum.inl_injective).symm
        _ ≤ (changedVertices φ₀ φ₁).card := Finset.card_le_card hsub
    have hcompl :
        (Finset.univ.filter fun a : Fin n ↦ φ₁ (Sum.inl a) = φ₀ (Sum.inl a)).card + S.card = n := by
      have hdisj : Disjoint (Finset.univ.filter fun a : Fin n ↦ φ₁ (Sum.inl a) = φ₀ (Sum.inl a))
          S := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
        exact ha2 ha1
      have hunion : (Finset.univ.filter fun a : Fin n ↦ φ₁ (Sum.inl a) = φ₀ (Sum.inl a)) ∪ S =
          Finset.univ := by
        ext a
        simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact em _
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
    omega
  have hRcard : 1 ≤ (Finset.univ.filter fun b : Fin n ↦ φ₁ (Sum.inr b) = φ₀ (Sum.inr b)).card := by
    set S := Finset.univ.filter fun b : Fin n ↦ φ₁ (Sum.inr b) ≠ φ₀ (Sum.inr b)
    have hS : S.card ≤ (changedVertices φ₀ φ₁).card := by
      have hsub : S.image (Sum.inr : Fin n → Fin n ⊕ Fin n) ⊆ changedVertices φ₀ φ₁ := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact mem_changedVertices_iff.mpr hb
      calc
        S.card = (S.image (Sum.inr : Fin n → Fin n ⊕ Fin n)).card :=
          (Finset.card_image_of_injective S Sum.inr_injective).symm
        _ ≤ (changedVertices φ₀ φ₁).card := Finset.card_le_card hsub
    have hcompl :
        (Finset.univ.filter fun b : Fin n ↦ φ₁ (Sum.inr b) = φ₀ (Sum.inr b)).card + S.card = n := by
      have hdisj : Disjoint (Finset.univ.filter fun b : Fin n ↦ φ₁ (Sum.inr b) = φ₀ (Sum.inr b))
          S := by
        rw [Finset.disjoint_left]
        intro b hb1 hb2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb1 hb2
        exact hb2 hb1
      have hunion : (Finset.univ.filter fun b : Fin n ↦ φ₁ (Sum.inr b) = φ₀ (Sum.inr b)) ∪ S =
          Finset.univ := by
        ext b
        simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact em _
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
    omega
  obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by omega) hLcard)
  obtain ⟨v', hv'⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega) hRcard)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂ hv'
  have hd0_clique :
      wdist (twoCliqueWeightedGraph n hn0 1 zero_lt_one) (Sum.inl u₁) (Sum.inl u₂) = 1 :=
    twoClique_wdist_inl_inl le_rfl hne
  have hd1_clique :
      wdist (twoCliqueWeightedGraph n hn0 W (lt_of_lt_of_le zero_lt_one hW))
        (Sum.inl u₁) (Sum.inl u₂) = 1 :=
    twoClique_wdist_inl_inl hW hne
  have hd0_cross :
      wdist (twoCliqueWeightedGraph n hn0 1 zero_lt_one) (Sum.inl u₁) (Sum.inr v') ≤ 3 :=
    twoClique_wdist_inl_inr_le_three u₁ v'
  have hd1_cross :
      W ≤ wdist (twoCliqueWeightedGraph n hn0 W (lt_of_lt_of_le zero_lt_one hW))
        (Sum.inl u₁) (Sum.inr v') :=
    twoClique_wdist_inl_inr_ge (lt_of_lt_of_le zero_lt_one hW) u₁ v'
  have hpair_low : 1 / a₀ ≤ dist (φ₀ (Sum.inl u₁)) (φ₀ (Sum.inl u₂)) := by
    simpa [hd0_clique] using (hbd₀ (Sum.inl u₁) (Sum.inl u₂)).1
  have hpair_high : dist (φ₁ (Sum.inl u₁)) (φ₁ (Sum.inl u₂)) ≤ b₁ := by
    simpa [hd1_clique] using (hbd₁ (Sum.inl u₁) (Sum.inl u₂)).2
  have hcross_high : dist (φ₀ (Sum.inl u₁)) (φ₀ (Sum.inr v')) ≤ 3 * b₀ := by
    have := (hbd₀ (Sum.inl u₁) (Sum.inr v')).2
    nlinarith
  have hcross_low : W / a₁ ≤ dist (φ₁ (Sum.inl u₁)) (φ₁ (Sum.inr v')) := by
    have := (hbd₁ (Sum.inl u₁) (Sum.inr v')).1
    have hmul : (1 / a₁) * W ≤ (1 / a₁) *
        wdist (twoCliqueWeightedGraph n hn0 W (lt_of_lt_of_le zero_lt_one hW))
          (Sum.inl u₁) (Sum.inr v') :=
      mul_le_mul_of_nonneg_left hd1_cross (by positivity)
    linarith [show (1 / a₁) * W = W / a₁ by ring]
  rw [hu₁, hu₂] at hpair_high
  rw [hu₁, hv'] at hcross_low
  have h1_le : 1 ≤ a₀ * b₁ := by
    have : 1 / a₀ ≤ b₁ := hpair_low.trans hpair_high
    have hmul := mul_le_mul_of_nonneg_left this ha₀.le
    have hsimp : a₀ * (1 / a₀) = 1 := by field_simp
    linarith
  have hW_le : W ≤ 3 * (a₁ * b₀) := by
    have : W / a₁ ≤ 3 * b₀ := hcross_low.trans hcross_high
    have hmul := mul_le_mul_of_nonneg_left this ha₁.le
    have hsimp : a₁ * (W / a₁) = W := by field_simp
    linarith
  have hprod : W ≤ 3 * ((a₀ * b₀) * (a₁ * b₁)) := by
    have hmul := mul_le_mul hW_le h1_le zero_le_one (by positivity)
    nlinarith
  have hDpos : 0 < D := lt_of_lt_of_le (mul_pos ha₀ hb₀) hab₀
  have hDD : (a₀ * b₀) * (a₁ * b₁) ≤ D ^ 2 := by
    rw [sq]
    exact mul_le_mul hab₀ hab₁ (mul_pos ha₁ hb₁).le hDpos.le
  linarith

/-- The oblivious alternating fully dynamic weight sequence of `T` updates on `twoCliqueGraph n hn`,
setting the bridge weight to `1` on even time steps and `W` on odd time steps (`main.tex:488`). -/
noncomputable def alternatingTwoCliqueSeq (n : ℕ) (hn : 0 < n) (W : ℝ) (T : ℕ) :
    DynamicWeightSeq (Fin n ⊕ Fin n) T :=
  fun t ↦ twoCliqueWeight n hn (if t.val % 2 = 0 then 1 else W)

/-- The weighted graph at step `t` of `alternatingTwoCliqueSeq`. -/
noncomputable def alternatingTwoCliqueGraph (n : ℕ) (hn : 0 < n) (W : ℝ) (hW : 0 < W) (T : ℕ)
    (t : Fin (T + 1)) : SimpleGraph.WeightedGraph (Fin n ⊕ Fin n) :=
  twoCliqueWeightedGraph n hn (if t.val % 2 = 0 then 1 else W)
    (by
      split_ifs
      · exact zero_lt_one
      · exact hW)

/-- Alternating fully dynamic lower bound (`main.tex:488`): any explicit maintenance achieving
non-contracting distortion `≤ D < W / 3` at every step of the `T`-update alternating sequence
must output at least `n` vertex updates on every single update, hence `≥ T * n` total updates
(ruling out amortization). -/
theorem alternating_total_changes_ge {X : Type*} [PseudoMetricSpace X]
    {n T : ℕ} (hn : 0 < n) {W D : ℝ} (hW : 0 < W) (hDW : 3 * D < W)
    {φ : Fin (T + 1) → Fin n ⊕ Fin n → X}
    {reported : Fin T → List ((Fin n ⊕ Fin n) × X)}
    (hmaint : ExplicitlyMaintains φ reported)
    (hdist : ∀ t : Fin (T + 1),
      HasNonContractingDistortion (wdist (alternatingTwoCliqueGraph n hn W hW T t)) (φ t) D) :
    (∀ t : Fin T, n ≤ (reported t).length) ∧ T * n ≤ ∑ t : Fin T, (reported t).length := by
  classical
  have hstep : ∀ t : Fin T, n ≤ (reported t).length := by
    intro t
    have hch : n ≤ (changedVertices (φ t.castSucc) (φ t.succ)).card := by
      have h0 := hdist t.castSucc
      have h1 := hdist t.succ
      by_cases heven : t.val % 2 = 0
      · have hodd : (t.val + 1) % 2 ≠ 0 := by omega
        have h0' : HasNonContractingDistortion
            (wdist (twoCliqueWeightedGraph n hn 1 zero_lt_one)) (φ t.castSucc) D := by
          simpa [alternatingTwoCliqueGraph, heven] using h0
        have h1' : HasNonContractingDistortion
            (wdist (twoCliqueWeightedGraph n hn W hW)) (φ t.succ) D := by
          simpa [alternatingTwoCliqueGraph, hodd] using h1
        exact changedVertices_ge_of_nonContracting hn hW hDW h0' h1'
      · have hodd : (t.val + 1) % 2 = 0 := by omega
        have h0' : HasNonContractingDistortion
            (wdist (twoCliqueWeightedGraph n hn W hW)) (φ t.castSucc) D := by
          simpa [alternatingTwoCliqueGraph, heven] using h0
        have h1' : HasNonContractingDistortion
            (wdist (twoCliqueWeightedGraph n hn 1 zero_lt_one)) (φ t.succ) D := by
          simpa [alternatingTwoCliqueGraph, hodd] using h1
        exact changedVertices_ge_of_nonContracting_rev hn hW hDW h0' h1'
    exact hch.trans (card_changedVertices_le_length_reported hmaint t)
  refine ⟨hstep, ?_⟩
  calc
    T * n = ∑ _ : Fin T, n := by simp
    _ ≤ ∑ t : Fin T, (reported t).length := Finset.sum_le_sum fun t _ ↦ hstep t

/-! ### Randomized High-Probability Lower Bound (Theorem 3.1 / Theorem 1.2) -/

/-- Theorem 3.1 (`main.tex:467-470`, summarizing Theorem 1.2 at `main.tex:285-287`): any
randomized fully dynamic algorithm explicitly maintaining an $\ell_p$ embedding into `LpSpace p d`
(`1 ≤ p`) that guarantees non-contracting distortion `≤ D` (`3 * D < W`) with failure probability
at most `δ` at each step must output at least `n` vertex updates on every step `t` with probability
at least `1 - 2 * δ` (giving expected per-step work `≥ (1 - 2 * δ) * n`) and at least `T * n` total
vertex updates over `T` alternating updates with probability at least `1 - (T + 1) * δ`. -/
theorem fully_dynamic_lower_bound_whp {Ω : Type*} [Fintype Ω] (p : ℝ≥0∞) [Fact (1 ≤ p)] (d : ℕ)
    {n T : ℕ} (hn : 0 < n) {W D δ : ℝ} (hW : 0 < W) (hDW : 3 * D < W)
    (μ : PMF Ω)
    (φ : Ω → Fin (T + 1) → Fin n ⊕ Fin n → LpSpace p d)
    (reported : Ω → Fin T → List ((Fin n ⊕ Fin n) × LpSpace p d))
    (hmaint : ∀ ω ∈ μ.support, ExplicitlyMaintains (φ ω) (reported ω))
    (hwhp : ∀ t : Fin (T + 1),
      pmfProb μ (fun ω ↦
        ¬ HasNonContractingDistortion (wdist (alternatingTwoCliqueGraph n hn W hW T t)) (φ ω t) D)
      ≤ δ) :
    (∀ t : Fin T,
      1 - 2 * δ ≤ pmfProb μ (fun ω ↦ n ≤ (reported ω t).length) ∧
      (1 - 2 * δ) * (n : ℝ) ≤ pmfExpect μ (fun ω ↦ ((reported ω t).length : ℝ))) ∧
    1 - ((T + 1 : ℕ) : ℝ) * δ ≤
      pmfProb μ (fun ω ↦ T * n ≤ ∑ t : Fin T, (reported ω t).length) := by
  classical
  have hstep : ∀ t : Fin T,
      1 - 2 * δ ≤ pmfProb μ (fun ω ↦ n ≤ (reported ω t).length) ∧
      (1 - 2 * δ) * (n : ℝ) ≤ pmfExpect μ (fun ω ↦ ((reported ω t).length : ℝ)) := by
    intro t
    have hfail_le :
        pmfProb μ (fun ω ↦ ¬ (n ≤ (reported ω t).length)) ≤ 2 * δ := by
      have himp : ∀ ω ∈ μ.support, ¬ (n ≤ (reported ω t).length) →
          (¬ HasNonContractingDistortion
            (wdist (alternatingTwoCliqueGraph n hn W hW T t.castSucc)) (φ ω t.castSucc) D) ∨
          (¬ HasNonContractingDistortion
            (wdist (alternatingTwoCliqueGraph n hn W hW T t.succ)) (φ ω t.succ) D) := by
        intro ω hω hnot
        by_contra hboth
        push Not at hboth
        obtain ⟨h0, h1⟩ := hboth
        have hch : n ≤ (changedVertices (φ ω t.castSucc) (φ ω t.succ)).card := by
          by_cases heven : t.val % 2 = 0
          · have hodd : (t.val + 1) % 2 ≠ 0 := by omega
            have h0' : HasNonContractingDistortion
                (wdist (twoCliqueWeightedGraph n hn 1 zero_lt_one)) (φ ω t.castSucc) D := by
              simpa [alternatingTwoCliqueGraph, heven] using h0
            have h1' : HasNonContractingDistortion
                (wdist (twoCliqueWeightedGraph n hn W hW)) (φ ω t.succ) D := by
              simpa [alternatingTwoCliqueGraph, hodd] using h1
            exact changedVertices_ge_of_nonContracting hn hW hDW h0' h1'
          · have hodd : (t.val + 1) % 2 = 0 := by omega
            have h0' : HasNonContractingDistortion
                (wdist (twoCliqueWeightedGraph n hn W hW)) (φ ω t.castSucc) D := by
              simpa [alternatingTwoCliqueGraph, heven] using h0
            have h1' : HasNonContractingDistortion
                (wdist (twoCliqueWeightedGraph n hn 1 zero_lt_one)) (φ ω t.succ) D := by
              simpa [alternatingTwoCliqueGraph, hodd] using h1
            exact changedVertices_ge_of_nonContracting_rev hn hW hDW h0' h1'
        exact hnot (hch.trans (card_changedVertices_le_length_reported (hmaint ω hω) t))
      calc
        pmfProb μ (fun ω ↦ ¬ (n ≤ (reported ω t).length))
            ≤ pmfProb μ (fun ω ↦
                (¬ HasNonContractingDistortion
                  (wdist (alternatingTwoCliqueGraph n hn W hW T t.castSucc)) (φ ω t.castSucc) D) ∨
                (¬ HasNonContractingDistortion
                  (wdist (alternatingTwoCliqueGraph n hn W hW T t.succ)) (φ ω t.succ) D)) :=
              pmfProb_mono_on_support μ himp
        _ ≤ pmfProb μ (fun ω ↦ ¬ HasNonContractingDistortion
              (wdist (alternatingTwoCliqueGraph n hn W hW T t.castSucc)) (φ ω t.castSucc) D) +
            pmfProb μ (fun ω ↦ ¬ HasNonContractingDistortion
              (wdist (alternatingTwoCliqueGraph n hn W hW T t.succ)) (φ ω t.succ) D) :=
              pmfProb_or_le μ _ _
        _ ≤ δ + δ := add_le_add (hwhp t.castSucc) (hwhp t.succ)
        _ = 2 * δ := by ring
    have hprob : 1 - 2 * δ ≤ pmfProb μ (fun ω ↦ n ≤ (reported ω t).length) := by
      rw [pmfProb_eq_one_sub_not]
      linarith
    refine ⟨hprob, ?_⟩
    have hexp :
        pmfExpect μ (fun ω ↦ if n ≤ (reported ω t).length then (n : ℝ) else 0) ≤
          pmfExpect μ (fun ω ↦ ((reported ω t).length : ℝ)) := by
      refine pmfExpect_mono μ fun ω ↦ ?_
      split_ifs with hge
      · exact_mod_cast hge
      · positivity
    rw [pmfExpect_ite_const] at hexp
    have hmul : (1 - 2 * δ) * (n : ℝ) ≤
        (n : ℝ) * pmfProb μ (fun ω ↦ n ≤ (reported ω t).length) := by
      have := mul_le_mul_of_nonneg_left hprob (Nat.cast_nonneg n)
      linarith
    exact hmul.trans hexp
  refine ⟨hstep, ?_⟩
  have hfail_all :
      pmfProb μ (fun ω ↦ ¬ (T * n ≤ ∑ t : Fin T, (reported ω t).length)) ≤
        ((T + 1 : ℕ) : ℝ) * δ := by
    have himp : ∀ ω ∈ μ.support, ¬ (T * n ≤ ∑ t : Fin T, (reported ω t).length) →
        ∃ t ∈ (Finset.univ : Finset (Fin (T + 1))),
          ¬ HasNonContractingDistortion (wdist (alternatingTwoCliqueGraph n hn W hW T t))
            (φ ω t) D := by
      intro ω hω hnot
      by_contra hall
      push Not at hall
      have htot := (alternating_total_changes_ge hn hW hDW (hmaint ω hω)
        (fun t ↦ hall t (Finset.mem_univ t))).2
      exact hnot htot
    calc
      pmfProb μ (fun ω ↦ ¬ (T * n ≤ ∑ t : Fin T, (reported ω t).length))
          ≤ pmfProb μ (fun ω ↦ ∃ t ∈ (Finset.univ : Finset (Fin (T + 1))),
              ¬ HasNonContractingDistortion (wdist (alternatingTwoCliqueGraph n hn W hW T t))
                (φ ω t) D) := pmfProb_mono_on_support μ himp
      _ ≤ ∑ t : Fin (T + 1), pmfProb μ (fun ω ↦
            ¬ HasNonContractingDistortion (wdist (alternatingTwoCliqueGraph n hn W hW T t))
              (φ ω t) D) := pmfProb_exists_finset_le μ Finset.univ _
      _ ≤ ∑ _ : Fin (T + 1), δ := Finset.sum_le_sum fun t _ ↦ hwhp t
      _ = ((T + 1 : ℕ) : ℝ) * δ := by simp
  rw [pmfProb_eq_one_sub_not]
  linarith

end Papers.arxiv_2406_17210
