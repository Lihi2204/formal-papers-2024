module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asier Calbet, Andrea Freschi, "The
   Asymptotic Behaviour of $sat(n,\mathcal{F})$", arXiv:2401.10847,
   https://arxiv.org/abs/2401.10847, DOI: https://doi.org/10.37236/13055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.GraphSaturation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2401_10847.Antichain
public import Papers.arxiv_2401_10847.ArbitraryUpperBound
public import Papers.arxiv_2401_10847.Intervals

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Saturation Sequences for Arbitrary Families of Graphs

This module establishes the realization construction for integer sequences $(s_n)_{n \ge 0}$ via
dense graph antichains and proves the main characterization of saturation sequences
$(\mathrm{sat}(n, \mathcal{F}))_{n \ge 0}$ for arbitrary families $\mathcal{F}$ of nonempty finite
simple graphs, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_10847.exists_family_eventually_eq_of_antichain`: realizes any integer
  sequence `s : ℕ → ℤ` satisfying `s n = O(n)`, `{n : ℕ | s n = m}` a union of at most
  `(edgeSlice 𝒜 m).ncard` intervals for large `m`, and `s n → ∞` as `familySat n ℱ` eventually.
- `Papers.arxiv_2401_10847.arbitrary_family_saturation_dichotomy`: full characterization of
  $(\mathrm{sat}(n, \mathcal{F}))_{n \ge 0}$ for arbitrary families $\mathcal{F}$, producing
  positive integer sequences $a_m \ge b_m \ge 1$ with both global `=O[Filter.atTop]` bounds
  $\exp(m \log m + g(m)) \le b_m \le a_m \le \exp(m \log m + f(m))$ for all $m \in \mathbb{N}$ and
  explicit-constant eventual bounds, together with all three parts of the characterization.

## Source correspondence

- `main.tex`, lines 106–125 and 337–495 (`\label{arbfam}`,
  `arXiv:2401.10847`):
  `Papers.arxiv_2401_10847.exists_family_eventually_eq_of_antichain` and
  `Papers.arxiv_2401_10847.arbitrary_family_saturation_dichotomy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_10847

open SimpleGraph Filter Asymptotics
open scoped Finset

/-! ### Realizing general sequences `s_n` via the dense antichain -/

section PartTwo

private lemma ncard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeSet.ncard = #G.edgeFinset := by
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

private lemma ncard_edgeSet_le_of_isContained {V W : Type*} [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (h : G ⊑ H) :
    G.edgeSet.ncard ≤ H.edgeSet.ncard := by
  rcases SimpleGraph.isContained_iff_exists_le_comap.mp h with ⟨f, hf⟩
  rw [← SimpleGraph.map_le_iff_le_comap] at hf
  calc
    G.edgeSet.ncard = (G.map f).edgeSet.ncard := by
      rw [G.edgeSet_map f, Set.ncard_image_of_injective _ f.sym2Map.injective]
    _ ≤ H.edgeSet.ncard :=
      Set.ncard_le_ncard (SimpleGraph.edgeSet_subset_edgeSet.mpr hf) H.edgeSet.toFinite

private lemma card_le_of_isContained {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (h : G ⊑ H) :
    Fintype.card V ≤ Fintype.card W := by
  rcases SimpleGraph.isContained_iff_exists_le_comap.mp h with ⟨f, _⟩
  exact Fintype.card_le_of_injective f f.injective

private lemma ncard_edgeSet_sup_edge {V : Type*} [Finite V] (G : SimpleGraph V)
    {u v : V} (hne : u ≠ v) (hadj : ¬ G.Adj u v) :
    (G ⊔ SimpleGraph.edge u v).edgeSet.ncard = G.edgeSet.ncard + 1 := by
  classical
  have hmem : s(u, v) ∉ G.edgeSet := fun h ↦ hadj ((SimpleGraph.mem_edgeSet (G := G)).mp h)
  have hEq : (G ⊔ SimpleGraph.edge u v).edgeSet = insert s(u, v) G.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.edgeSet_sup, Set.mem_union, SimpleGraph.mem_edgeSet,
        SimpleGraph.edge_adj, Set.mem_insert_iff, Sym2.eq_iff]
      refine ⟨fun h ↦ h.elim Or.inr (fun h' ↦ Or.inl h'.1), fun h ↦ h.elim (fun hp ↦ Or.inr
        ⟨hp, by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hne; exact hne.symm]⟩) Or.inl⟩
  rw [hEq, Set.ncard_insert_of_notMem hmem G.edgeSet.toFinite]

private lemma ncard_edgeSet_pos_iff_ne_bot {V : Type*} [Finite V] {G : SimpleGraph V} :
    0 < G.edgeSet.ncard ↔ G ≠ ⊥ := by
  rw [Set.ncard_pos G.edgeSet.toFinite, Set.nonempty_iff_ne_empty, ne_eq,
    SimpleGraph.edgeSet_eq_empty]

private lemma degree_pos_iff_exists_adj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    0 < G.degree v ↔ ∃ w : V, G.Adj v w := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
  simp [Finset.Nonempty]

/-- The family `ℱ_I` associated with a base graph `H` on `Fin k` and interval `[a, b]` satisfying
`k + 2 ≤ a ≤ b`, consisting of one-edge extensions of `H` padded to `a` vertices and `H` padded to
`b + 1` vertices. -/
private def intervalFamily {k : ℕ} (H : SimpleGraph (Fin k)) (a b : ℕ)
    (hka : k + 2 ≤ a) (hab : a ≤ b) : Set (Σ j : ℕ, SimpleGraph (Fin j)) :=
  let H_a := padGraph H a (by omega)
  let H_b1 := padGraph H (b + 1) (by omega)
  {G |
    (∃ (u v : Fin k), u ≠ v ∧ ¬ H.Adj u v ∧
      G = ⟨a, H_a ⊔ SimpleGraph.edge (Fin.castLE (by omega) u) (Fin.castLE (by omega) v)⟩) ∨
    (∃ (u : Fin k),
      G = ⟨a, H_a ⊔ SimpleGraph.edge (Fin.castLE (by omega) u) ⟨k, by omega⟩⟩) ∨
    G = ⟨a, H_a ⊔ SimpleGraph.edge ⟨k, by omega⟩ ⟨k + 1, by omega⟩⟩ ∨
    G = ⟨b + 1, H_b1⟩}

private lemma intervalFamily_contains_base {k a b : ℕ} {H : SimpleGraph (Fin k)}
    {hka : k + 2 ≤ a} {hab : a ≤ b} {F : Σ j : ℕ, SimpleGraph (Fin j)}
    (hF : F ∈ intervalFamily H a b hka hab) :
    H ⊑ F.2 ∧ a ≤ F.1 := by
  rcases hF with ⟨u, v, _, _, rfl⟩ | ⟨u, rfl⟩ | rfl | rfl
  · exact ⟨(isContained_padGraph H (show k ≤ a by omega)).trans
      (SimpleGraph.IsContained.of_le le_sup_left), le_rfl⟩
  · exact ⟨(isContained_padGraph H (show k ≤ a by omega)).trans
      (SimpleGraph.IsContained.of_le le_sup_left), le_rfl⟩
  · exact ⟨(isContained_padGraph H (show k ≤ a by omega)).trans
      (SimpleGraph.IsContained.of_le le_sup_left), le_rfl⟩
  · exact ⟨isContained_padGraph H (show k ≤ b + 1 by omega), show a ≤ b + 1 by omega⟩

private lemma intervalFamily_free_padGraph_of_le {k a b n : ℕ} {H : SimpleGraph (Fin k)}
    {hka : k + 2 ≤ a} {hab : a ≤ b} (hnb : n ≤ b) (hkn : k ≤ n) :
    FamilyFree (intervalFamily H a b hka hab) (padGraph H n hkn) := by
  intro F hF hcont
  rcases hF with ⟨u, v, hne, hadj, rfl⟩ | ⟨u, rfl⟩ | rfl | rfl
  · have hle := ncard_edgeSet_le_of_isContained hcont
    have hne' : Fin.castLE (by omega : k ≤ a) u ≠ Fin.castLE (by omega : k ≤ a) v :=
      fun eq ↦ hne (Fin.ext (by simpa using congrArg Fin.val eq))
    have hadj' : ¬ (padGraph H a (by omega)).Adj
        (Fin.castLE (by omega) u) (Fin.castLE (by omega) v) := by rwa [padGraph_adj_castLE]
    rw [ncard_edgeSet_sup_edge _ hne' hadj', ncard_edgeSet_padGraph, ncard_edgeSet_padGraph] at hle
    omega
  · have hle := ncard_edgeSet_le_of_isContained hcont
    have hne' : Fin.castLE (by omega : k ≤ a) u ≠ (⟨k, by omega⟩ : Fin a) :=
      fun eq ↦ by have := congrArg Fin.val eq; simp at this; omega
    have hadj' : ¬ (padGraph H a (by omega)).Adj (Fin.castLE (by omega) u) ⟨k, by omega⟩ :=
      fun h ↦ lt_irrefl k (padGraph_adj.mp h).2.1
    rw [ncard_edgeSet_sup_edge _ hne' hadj', ncard_edgeSet_padGraph, ncard_edgeSet_padGraph] at hle
    omega
  · have hle := ncard_edgeSet_le_of_isContained hcont
    have hne' : (⟨k, by omega⟩ : Fin a) ≠ ⟨k + 1, by omega⟩ :=
      fun eq ↦ by have := congrArg Fin.val eq; simp at this
    have hadj' : ¬ (padGraph H a (by omega)).Adj ⟨k, by omega⟩ ⟨k + 1, by omega⟩ :=
      fun h ↦ lt_irrefl k (padGraph_adj.mp h).1
    rw [ncard_edgeSet_sup_edge _ hne' hadj', ncard_edgeSet_padGraph, ncard_edgeSet_padGraph] at hle
    omega
  · have hcard := card_le_of_isContained hcont
    simp only [Fintype.card_fin] at hcard
    omega

/-- Adding any missing edge to `padGraph H n _` when `a ≤ n` creates a member of
`intervalFamily H a b hka hab`. -/
private lemma not_familyFree_intervalFamily_padGraph_sup_edge {k a b n : ℕ}
    {H : SimpleGraph (Fin k)} {hka : k + 2 ≤ a} {hab : a ≤ b} (han : a ≤ n)
    {u v : Fin n} (hne : u ≠ v) (hadj : ¬ (padGraph H n (by omega)).Adj u v) :
    ¬ FamilyFree (intervalFamily H a b hka hab)
      (padGraph H n (by omega) ⊔ SimpleGraph.edge u v) := by
  intro hfree
  let G₁ := padGraph H n (by omega) ⊔ SimpleGraph.edge u v
  have hfH : ∀ x y : Fin k, H.Adj x y →
      G₁.Adj (Fin.castLEEmb (by omega) x) (Fin.castLEEmb (by omega) y) :=
    fun _ _ hab' ↦ Or.inl (padGraph_adj_castLE.mpr hab')
  have hG₁_uv : G₁.Adj u v :=
    Or.inr ((SimpleGraph.edge_adj (s := u) (t := v) u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
  by_cases hu : u.1 < k <;> by_cases hv : v.1 < k
  · let u' : Fin k := ⟨u.1, hu⟩
    let v' : Fin k := ⟨v.1, hv⟩
    exact hfree _ (Or.inl ⟨u', v',
        fun eq ↦ hne (Fin.ext (by have := congrArg Fin.val eq; exact this)),
        fun h ↦ hadj (padGraph_adj.mpr ⟨hu, hv, h⟩), rfl⟩)
      (padGraph_sup_edge_isContained_of_emb_in (by omega) han hfH (u₀ := u') (v₀ := v') hG₁_uv)
  · exact hfree _ (Or.inr (Or.inl ⟨⟨u.1, hu⟩, rfl⟩))
      (padGraph_sup_edge_isContained_of_emb_cross (by omega) han hfH
        (u₀ := ⟨u.1, hu⟩) (y := v) (fun w eq ↦ hv (eq ▸ w.isLt)) hG₁_uv)
  · exact hfree _ (Or.inr (Or.inl ⟨⟨v.1, hv⟩, rfl⟩))
      (padGraph_sup_edge_isContained_of_emb_cross (by omega) han hfH
        (u₀ := ⟨v.1, hv⟩) (y := u) (fun w eq ↦ hu (eq ▸ w.isLt)) hG₁_uv.symm)
  · exact hfree _ (Or.inr (Or.inr (Or.inl rfl)))
      (padGraph_sup_edge_isContained_of_emb_out hka han hfH
        (x₀ := u) (y₀ := v) (fun w eq ↦ hu (eq ▸ w.isLt)) (fun w eq ↦ hv (eq ▸ w.isLt)) hG₁_uv)

/-- If `G` on `Fin n` is `intervalFamily H a b`-free, `a ≤ n`, and `H ⊑ G`, then `n ≤ b` and `G`
has the same number of edges as `H`. -/
private lemma intervalFamily_free_of_isContained_eq_edges {k a b n : ℕ}
    {H : SimpleGraph (Fin k)} {hka : k + 2 ≤ a} {hab : a ≤ b} {G : SimpleGraph (Fin n)}
    (hfree : FamilyFree (intervalFamily H a b hka hab) G) (han : a ≤ n) (hHG : H ⊑ G) :
    n ≤ b ∧ G.edgeSet.ncard = H.edgeSet.ncard := by
  classical
  rcases SimpleGraph.isContained_iff_exists_le_comap.mp hHG with ⟨f, hf⟩
  have hf_adj : ∀ u v : Fin k, H.Adj u v → G.Adj (f u) (f v) := fun _ _ h ↦ hf h
  have hnb : n ≤ b := by
    by_contra hgt
    exact hfree ⟨b + 1, padGraph H (b + 1) (by omega)⟩ (Or.inr (Or.inr (Or.inr rfl)))
      (padGraph_isContained_of_emb (by omega) (by omega) hf_adj)
  have hno_in : ∀ u v : Fin k, G.Adj (f u) (f v) → H.Adj u v := fun u v hadjG ↦ by
    by_contra hnotH
    exact hfree _ (Or.inl ⟨u, v, fun eq ↦ hadjG.ne (congrArg f eq), hnotH, rfl⟩)
      (padGraph_sup_edge_isContained_of_emb_in (by omega) han hf_adj hadjG)
  have hno_cross : ∀ (u : Fin k) (y : Fin n), (∀ w : Fin k, f w ≠ y) → ¬ G.Adj (f u) y :=
    fun u y hy hadjG ↦
      hfree _ (Or.inr (Or.inl ⟨u, rfl⟩))
        (padGraph_sup_edge_isContained_of_emb_cross (by omega) han hf_adj hy hadjG)
  have hno_out : ∀ (x y : Fin n), (∀ w : Fin k, f w ≠ x) → (∀ w : Fin k, f w ≠ y) →
      ¬ G.Adj x y :=
    fun x y hx hy hadjG ↦
      hfree _ (Or.inr (Or.inr (Or.inl rfl)))
        (padGraph_sup_edge_isContained_of_emb_out hka han hf_adj hx hy hadjG)
  have hG_eq : G = H.map f := by
    ext x y
    rw [SimpleGraph.map_adj]
    constructor
    · intro hxy
      by_cases hx : ∃ u : Fin k, f u = x <;> by_cases hy : ∃ v : Fin k, f v = y
      · rcases hx with ⟨u, rfl⟩; rcases hy with ⟨v, rfl⟩
        exact ⟨u, v, hno_in u v hxy, rfl, rfl⟩
      · rcases hx with ⟨u, rfl⟩
        exact (hno_cross u y (fun w eq ↦ hy ⟨w, eq⟩) hxy).elim
      · rcases hy with ⟨v, rfl⟩
        exact (hno_cross v x (fun w eq ↦ hx ⟨w, eq⟩) hxy.symm).elim
      · exact (hno_out x y (fun w eq ↦ hx ⟨w, eq⟩) (fun w eq ↦ hy ⟨w, eq⟩) hxy).elim
    · rintro ⟨u, v, huv, rfl, rfl⟩
      exact hf huv
  refine ⟨hnb, ?_⟩
  rw [hG_eq, H.edgeSet_map f, Set.ncard_image_of_injective _ f.sym2Map.injective]

/-- If `H ⊑ G ⊔ edge u v` and `¬ (H ⊑ G)`, then `u` lies in the image of the embedding of `H`, so
`H.minDegree ≤ G.degree u + 1`. -/
private lemma minDegree_le_degree_add_one_of_sup_edge {k n : ℕ}
    {H : SimpleGraph (Fin k)} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (hnot : ¬ (H ⊑ G)) (hsup : H ⊑ G ⊔ SimpleGraph.edge u v) :
    H.minDegree ≤ G.degree u + 1 := by
  classical
  rcases SimpleGraph.isContained_iff_exists_le_comap.mp hsup with ⟨f, hf⟩
  have hu_mem : ∃ x : Fin k, f x = u := by
    by_contra hall
    push Not at hall
    refine hnot (SimpleGraph.isContained_iff_exists_le_comap.mpr ⟨f, fun x y hxy ↦ ?_⟩)
    rcases hf hxy with hG | hE
    · exact hG
    · rw [SimpleGraph.edge_adj] at hE
      rcases hE.1 with ⟨hfx, _⟩ | ⟨_, hfy⟩
      · exact (hall x hfx).elim
      · exact (hall y hfy).elim
  obtain ⟨x, rfl⟩ := hu_mem
  have hsub : (H.neighborFinset x).image f ⊆ insert v (G.neighborFinset (f x)) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
    have hxy : H.Adj x y := (H.mem_neighborFinset x y).mp hy
    rcases hf hxy with hG | hE
    · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset (f x) (f y)).mpr hG)
    · rw [SimpleGraph.edge_adj] at hE
      rcases hE.1 with ⟨_, hfy⟩ | ⟨hfx, hfy⟩
      · exact Finset.mem_insert.mpr (Or.inl hfy)
      · exact (hxy.ne (f.injective hfy.symm)).elim
  have hdeg : H.degree x ≤ G.degree (f x) + 1 := by
    calc
      H.degree x = #(H.neighborFinset x) := (H.card_neighborFinset_eq_degree x).symm
      _ = #((H.neighborFinset x).image f) := (Finset.card_image_of_injective _ f.injective).symm
      _ ≤ #(insert v (G.neighborFinset (f x))) := Finset.card_le_card hsub
      _ ≤ #(G.neighborFinset (f x)) + 1 := Finset.card_insert_le _ _
      _ = G.degree (f x) + 1 := by rw [G.card_neighborFinset_eq_degree]
  exact (H.minDegree_le_degree x).trans hdeg

/-- Given a dense graph antichain `𝒜` with threshold `M` and constant `C > 0` satisfying the
slice cardinality, vertex-count, and minimum-degree bounds, every integer sequence `s : ℕ → ℤ`
with `s n = O(n)`, `{n : ℕ | s n = m}` a union of at most `(edgeSlice 𝒜 m).ncard` intervals for
all large `m`, and `s n → ∞` is eventually realized as `familySat n ℱ`. -/
theorem exists_family_eventually_eq_of_antichain
    {𝒜 : Set (Σ j : ℕ, SimpleGraph (Fin j))} {C : ℝ} {M : ℕ}
    (hC : 0 < C)
    (h𝒜 : IsGraphAntichain 𝒜)
    (hfin : ∀ m : ℕ, (edgeSlice 𝒜 m).Finite)
    (hge : ∀ m ≥ M,
      (edgeSlice 𝒜 m).ncard =
        ⌊Real.exp ((m : ℝ) * Real.log m - C * (m : ℝ) * Real.log (Real.log m))⌋₊ ∧
      ∀ G ∈ edgeSlice 𝒜 m,
        G.1 = ⌊(m : ℝ) / Real.log m⌋₊ ∧
        0 < G.2.minDegree ∧
        Real.log m / C ≤ (G.2.minDegree : ℝ))
    (s : ℕ → ℤ)
    (hs_bigO : (fun n : ℕ ↦ (s n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hs_int : ∀ᶠ m : ℕ in atTop,
      IsUnionOfAtMostIntervals (edgeSlice 𝒜 m).ncard {n : ℕ | s n = (m : ℤ)})
    (hs_inf : Tendsto s atTop atTop) :
    ∃ ℱ : Set (Σ j : ℕ, SimpleGraph (Fin j)),
      ℱ.Nonempty ∧ (∀ F ∈ ℱ, F.2 ≠ ⊥) ∧
        ∀ᶠ n : ℕ in atTop, (familySat n ℱ : ℤ) = s n := by
  classical
  obtain ⟨C₁, hC₁_pos, hC₁_bound⟩ :
      ∃ C₁ : ℕ, 1 ≤ C₁ ∧ ∀ n : ℕ, s n ≤ (C₁ : ℤ) * ((n : ℤ) + 1) := by
    rw [Asymptotics.isBigO_iff] at hs_bigO
    rcases hs_bigO with ⟨K, hK⟩
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hK
    let K₀ : ℕ := max 1 (⌈max K 0⌉₊)
    let M₀ : ℕ := ((Finset.range (N₀ + 1)).image (fun n ↦ (s n).natAbs)).sup id
    refine ⟨max K₀ M₀, le_trans (le_max_left _ _) (le_max_left _ _), fun n ↦ ?_⟩
    by_cases hn : N₀ ≤ n
    · have hnorm : |(s n : ℝ)| ≤ K * (n : ℝ) := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using hN₀ n hn
      have hs_le_R : (s n : ℝ) ≤ (K₀ : ℝ) * (n : ℝ) := by
        have h2 : K ≤ (K₀ : ℝ) :=
          (le_max_left K 0).trans ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _))
        have hmul := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) n)
        exact (le_abs_self _).trans (hnorm.trans hmul)
      have hs_le_Z : s n ≤ (K₀ : ℤ) * (n : ℤ) := by exact_mod_cast hs_le_R
      have hK_le : (K₀ : ℤ) ≤ ((max K₀ M₀ : ℕ) : ℤ) := by exact_mod_cast le_max_left K₀ M₀
      have h0_le : (0 : ℤ) ≤ ((max K₀ M₀ : ℕ) : ℤ) := Nat.cast_nonneg _
      nlinarith
    · have hmem : (s n).natAbs ∈ (Finset.range (N₀ + 1)).image (fun k ↦ (s k).natAbs) :=
        Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩
      have hs_le_M₀ : s n ≤ (M₀ : ℤ) :=
        Int.le_natAbs.trans (by exact_mod_cast Finset.le_sup (f := id) hmem)
      have hM_le : (M₀ : ℤ) ≤ ((max K₀ M₀ : ℕ) : ℤ) := by exact_mod_cast le_max_right K₀ M₀
      have h0_le : (0 : ℤ) ≤ ((max K₀ M₀ : ℕ) : ℤ) := Nat.cast_nonneg _
      nlinarith
  have hlog : Tendsto (fun m : ℕ ↦ Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_C₂ : ∀ᶠ m : ℕ in atTop,
      M ≤ m ∧ 1 ≤ m ∧
      IsUnionOfAtMostIntervals (edgeSlice 𝒜 m).ncard {n : ℕ | s n = (m : ℤ)} ∧
      (4 * (C₁ : ℝ) + 4 ≤ Real.log m) ∧
      ((2 * (C₁ : ℝ) + 3) * C ≤ Real.log m) ∧
      (4 * (C₁ : ℝ) ≤ (m : ℝ)) := by
    filter_upwards [eventually_ge_atTop M, eventually_ge_atTop 1, hs_int,
      hlog.eventually_ge_atTop (4 * (C₁ : ℝ) + 4),
      hlog.eventually_ge_atTop ((2 * (C₁ : ℝ) + 3) * C),
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * (C₁ : ℝ))] with m h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨C₂, hC₂⟩ := eventually_atTop.mp hev_C₂
  have hC₂_bounds : ∀ m ≥ C₂, ∀ G ∈ edgeSlice 𝒜 m,
      (G.1 : ℝ) + 2 ≤ (m : ℝ) / (C₁ : ℝ) - 1 ∧ 2 * C₁ + 3 ≤ G.2.minDegree := by
    intro m hm G hG
    obtain ⟨hmM, _, _, hlog1, hlog2, hm4C⟩ := hC₂ m hm
    have hGspec := (hge m hmM).2 G hG
    have hC₁R : (0 : ℝ) < C₁ := by positivity
    constructor
    · have hG1_le : (G.1 : ℝ) ≤ (m : ℝ) / Real.log m := by
        rw [hGspec.1]; exact Nat.floor_le (by positivity)
      have hdiv_le : (m : ℝ) / Real.log m ≤ (m : ℝ) / (4 * (C₁ : ℝ)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by positivity) (by linarith only [hlog1])
      have h3_le : (3 : ℝ) ≤ 3 * (m : ℝ) / (4 * (C₁ : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]; linarith only [hm4C]
      have heq :
          (m : ℝ) / (4 * (C₁ : ℝ)) + 3 * (m : ℝ) / (4 * (C₁ : ℝ)) = (m : ℝ) / (C₁ : ℝ) := by
        field_simp; ring
      linarith only [hG1_le, hdiv_le, h3_le, heq]
    · exact_mod_cast ((le_div_iff₀ hC).mpr hlog2).trans hGspec.2.2
  have hdecomp : ∀ m ≥ C₂,
      ∃ (d : ℕ) (a b : Fin d → ℕ) (H : Fin d → Σ j : ℕ, SimpleGraph (Fin j)),
        (∀ i : Fin d, a i ≤ b i) ∧
        (∀ i : Fin d, H i ∈ edgeSlice 𝒜 m) ∧
        Function.Injective H ∧
        (∀ i : Fin d, (H i).1 + 2 ≤ a i) ∧
        {n : ℕ | s n = (m : ℤ)} = ⋃ i : Fin d, Set.Icc (a i) (b i) := by
    intro m hm
    obtain ⟨_, _, hint, _, _, _⟩ := hC₂ m hm
    have hfinS : ({n : ℕ | s n = (m : ℤ)} : Set ℕ).Finite := by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hs_inf.eventually_gt_atTop (m : ℤ))
      refine (Set.finite_lt_nat N).subset fun n hn ↦ ?_
      by_contra hgeN
      have hge' : N ≤ n := Nat.le_of_not_lt hgeN
      have hgt := hN n hge'
      simp only [Set.mem_ofPred_eq] at hn
      omega
    rcases hint with ⟨k, hk_le, I, hI_ord, hI_eq⟩
    let nonEmptyIdx : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ (I i).Nonempty
    let d : ℕ := #nonEmptyIdx
    have hd_le : d ≤ (edgeSlice 𝒜 m).ncard :=
      ((Finset.card_le_univ nonEmptyIdx).trans_eq (Fintype.card_fin k)).trans hk_le
    let eD : Fin d ≃ ↥nonEmptyIdx := (Fintype.equivFinOfCardEq (Fintype.card_coe nonEmptyIdx)).symm
    have hI_icc : ∀ i : Fin d, ∃ a b : ℕ, a ≤ b ∧ I (eD i).1 = Set.Icc a b := fun i ↦ by
      have hsub : I (eD i).1 ⊆ {n : ℕ | s n = (m : ℤ)} := by
        rw [hI_eq]; exact Set.subset_iUnion I (eD i).1
      exact ordConnected_nat_eq_Icc_of_finite_nonempty (hI_ord (eD i).1)
        (hfinS.subset hsub) (Finset.mem_filter.mp (eD i).2).2
    let a : Fin d → ℕ := fun i ↦ Classical.choose (hI_icc i)
    let b : Fin d → ℕ := fun i ↦ Classical.choose (Classical.choose_spec (hI_icc i))
    have hab_spec : ∀ i : Fin d, a i ≤ b i ∧ I (eD i).1 = Set.Icc (a i) (b i) :=
      fun i ↦ Classical.choose_spec (Classical.choose_spec (hI_icc i))
    obtain ⟨eH⟩ : Nonempty (Fin d ↪ ↥((hfin m).toFinset)) :=
      Function.Embedding.nonempty_of_card_le (by
        rw [Fintype.card_fin, Fintype.card_coe, ← Set.ncard_eq_toFinset_card _ (hfin m)]
        exact hd_le)
    let H : Fin d → Σ j : ℕ, SimpleGraph (Fin j) := fun i ↦ (eH i).1
    have hH_mem : ∀ i : Fin d, H i ∈ edgeSlice 𝒜 m :=
      fun i ↦ ((hfin m).mem_toFinset).mp (eH i).2
    have hH_inj : Function.Injective H := fun _ _ hij ↦ eH.injective (Subtype.ext hij)
    have hU_eq : {n : ℕ | s n = (m : ℤ)} = ⋃ i : Fin d, Set.Icc (a i) (b i) := by
      rw [hI_eq]
      ext n
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨j, hj⟩
        have hj_mem : j ∈ nonEmptyIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨n, hj⟩⟩
        refine ⟨eD.symm ⟨j, hj_mem⟩, ?_⟩
        rw [← (hab_spec _).2]
        simpa using hj
      · rintro ⟨i, hi⟩
        rw [← (hab_spec i).2] at hi
        exact ⟨(eD i).1, hi⟩
    have hka : ∀ i : Fin d, (H i).1 + 2 ≤ a i := fun i ↦ by
      have hsa : s (a i) = (m : ℤ) := by
        change a i ∈ {n : ℕ | s n = (m : ℤ)}
        rw [hU_eq]; exact Set.mem_iUnion.mpr ⟨i, le_rfl, (hab_spec i).1⟩
      have hlinR : (m : ℝ) / (C₁ : ℝ) - 1 ≤ (a i : ℝ) := by
        have hC₁R : (0 : ℝ) < C₁ := by positivity
        have hlinR' : (m : ℝ) ≤ (C₁ : ℝ) * ((a i : ℝ) + 1) := by
          exact_mod_cast (hsa ▸ hC₁_bound (a i))
        rw [sub_le_iff_le_add, div_le_iff₀ hC₁R]
        linarith only [hlinR']
      exact_mod_cast ((hC₂_bounds m hm (H i) (hH_mem i)).1.trans hlinR)
    exact ⟨d, a, b, H, fun i ↦ (hab_spec i).1, hH_mem, hH_inj, hka, hU_eq⟩
  let pack := fun (m : ℕ) (hm : C₂ ≤ m) ↦ Classical.choose (hdecomp m hm)
  let d : (m : ℕ) → C₂ ≤ m → ℕ := pack
  let a : (m : ℕ) → (hm : C₂ ≤ m) → Fin (d m hm) → ℕ :=
    fun m hm ↦ Classical.choose (Classical.choose_spec (hdecomp m hm))
  let b : (m : ℕ) → (hm : C₂ ≤ m) → Fin (d m hm) → ℕ :=
    fun m hm ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec (hdecomp m hm)))
  let H : (m : ℕ) → (hm : C₂ ≤ m) → Fin (d m hm) → Σ j : ℕ, SimpleGraph (Fin j) :=
    fun m hm ↦ Classical.choose
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdecomp m hm))))
  have hdata : ∀ (m : ℕ) (hm : C₂ ≤ m),
      (∀ i : Fin (d m hm), a m hm i ≤ b m hm i) ∧ (∀ i : Fin (d m hm), H m hm i ∈ edgeSlice 𝒜 m) ∧
      Function.Injective (H m hm) ∧ (∀ i : Fin (d m hm), (H m hm i).1 + 2 ≤ a m hm i) ∧
      {n : ℕ | s n = (m : ℤ)} = ⋃ i : Fin (d m hm), Set.Icc (a m hm i) (b m hm i) :=
    fun m hm ↦ Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdecomp m hm))))
  let ℱ : Set (Σ j : ℕ, SimpleGraph (Fin j)) :=
    {F | ∃ (m : ℕ) (hm : C₂ ≤ m) (i : Fin (d m hm)),
      F ∈ intervalFamily (H m hm i).2 (a m hm i) (b m hm i)
        ((hdata m hm).2.2.2.1 i) ((hdata m hm).1 i)}
  have hℱ_ne : ℱ.Nonempty := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hs_inf.eventually_ge_atTop (C₂ : ℤ))
    have hgeC₂ : (C₂ : ℤ) ≤ s N := hN N le_rfl
    let m₀ : ℕ := (s N).toNat
    have hm₀_eq : (m₀ : ℤ) = s N := Int.toNat_of_nonneg (by omega)
    have hm₀ : C₂ ≤ m₀ := by omega
    have hN_mem : N ∈ ⋃ i : Fin (d m₀ hm₀), Set.Icc (a m₀ hm₀ i) (b m₀ hm₀ i) := by
      rw [← (hdata m₀ hm₀).2.2.2.2]; exact hm₀_eq.symm
    rcases Set.mem_iUnion.mp hN_mem with ⟨i, _⟩
    exact ⟨⟨b m₀ hm₀ i + 1, padGraph (H m₀ hm₀ i).2 (b m₀ hm₀ i + 1)
      (by have := (hdata m₀ hm₀).2.2.2.1 i; have := (hdata m₀ hm₀).1 i; omega)⟩,
      m₀, hm₀, i, Or.inr (Or.inr (Or.inr rfl))⟩
  have hℱ_pos : ∀ F ∈ ℱ, F.2 ≠ ⊥ := by
    rintro F ⟨m, hm, i, hF⟩
    have hH_edges : (H m hm i).2.edgeSet.ncard = m := ((hdata m hm).2.1 i).2
    have hm1 : 1 ≤ m := (hC₂ m hm).2.1
    have hle := ncard_edgeSet_le_of_isContained (intervalFamily_contains_base hF).1
    exact ncard_edgeSet_pos_iff_ne_bot.mp (by omega)
  have hClaim2 : ∀ (m : ℕ) (hm : C₂ ≤ m) (i : Fin (d m hm)) (n : ℕ)
      (han : a m hm i ≤ n), n ≤ b m hm i →
      IsFamilySaturated ℱ
        (padGraph (H m hm i).2 n (by have := (hdata m hm).2.2.2.1 i; omega)) := by
    intro m hm i n han hnb
    have hka := (hdata m hm).2.2.2.1 i
    refine ⟨?_, ?_⟩
    · rintro F ⟨m', hm', i', hF'⟩ hcont
      have hH'_in : (H m' hm' i').2 ⊑ padGraph (H m hm i).2 n (by omega) :=
        (intervalFamily_contains_base hF').1.trans hcont
      have hH'_no : ∀ v : Fin (H m' hm' i').1, ∃ w, (H m' hm' i').2.Adj v w := fun v ↦ by
        have hmin := ((hge m' (hC₂ m' hm').1).2 (H m' hm' i') ((hdata m' hm').2.1 i')).2.1
        exact (degree_pos_iff_exists_adj (H m' hm' i').2 v).mp
          (lt_of_lt_of_le hmin ((H m' hm' i').2.minDegree_le_degree v))
      have hH'_sub_H := isContained_of_isContained_padGraph hH'_no hH'_in
      have hH_eq : H m' hm' i' = H m hm i := by
        by_contra hne
        exact h𝒜 _ ((hdata m' hm').2.1 i').1 _ ((hdata m hm).2.1 i).1 hne hH'_sub_H
      have hm_eq : m' = m := by
        have h1 := ((hdata m' hm').2.1 i').2
        have h2 := ((hdata m hm).2.1 i).2
        rw [hH_eq] at h1
        exact h1.symm.trans h2
      subst hm_eq
      have hi_eq : i' = i := (hdata m' hm').2.2.1 hH_eq
      subst hi_eq
      exact intervalFamily_free_padGraph_of_le hnb (by omega) F hF' hcont
    · intro u v hne hadj hfree
      exact not_familyFree_intervalFamily_padGraph_sup_edge han hne hadj
        (hfree.anti fun F hF ↦ ⟨m, hm, i, hF⟩)
  refine ⟨ℱ, hℱ_ne, hℱ_pos, ?_⟩
  filter_upwards [hs_inf.eventually_ge_atTop (C₂ : ℤ),
    eventually_ge_atTop (2 * C₁ + 3)] with n hsn_ge hn_large
  let m : ℕ := (s n).toNat
  have hm_cast : (m : ℤ) = s n := Int.toNat_of_nonneg (by omega)
  have hm : C₂ ≤ m := by omega
  have hn_mem : n ∈ ⋃ i : Fin (d m hm), Set.Icc (a m hm i) (b m hm i) := by
    rw [← (hdata m hm).2.2.2.2]; exact hm_cast.symm
  rcases Set.mem_iUnion.mp hn_mem with ⟨i₀, ha₀, hb₀⟩
  have hupper : familySat n ℱ ≤ m := by
    have hle := familySat_le_of_isFamilySaturated (Fintype.card_fin n)
      (hClaim2 m hm i₀ n ha₀ hb₀)
    rwa [ncard_edgeSet_padGraph, ((hdata m hm).2.1 i₀).2] at hle
  have hlower : m ≤ familySat n ℱ := by
    refine le_familySat_of_forall_isFamilySaturated
      (familySatSet_nonempty_of_forall_ne_bot n hℱ_pos) fun G hGsat ↦ ?_
    by_cases hform : ∃ (m' : ℕ) (hm' : C₂ ≤ m') (i' : Fin (d m' hm')),
        a m' hm' i' ≤ n ∧ (H m' hm' i').2 ⊑ G
    · rcases hform with ⟨m', hm', i', ha', hHG⟩
      obtain ⟨hnb', hedges⟩ := intervalFamily_free_of_isContained_eq_edges
        (hGsat.1.anti fun F hF ↦ ⟨m', hm', i', hF⟩) ha' hHG
      have hn_in_m' : s n = (m' : ℤ) := by
        change n ∈ {k : ℕ | s k = (m' : ℤ)}
        rw [(hdata m' hm').2.2.2.2]
        exact Set.mem_iUnion.mpr ⟨i', ha', hnb'⟩
      have hm'_eq : m' = m := by omega
      rw [hedges, ((hdata m' hm').2.1 i').2, hm'_eq]
    · push Not at hform
      have hdeg_ge : ∀ v : Fin n, 2 * C₁ + 2 ≤ G.degree v := fun v ↦ by
        by_cases hall : ∀ w : Fin n, w ≠ v → G.Adj v w
        · have hnbr : G.neighborFinset v = Finset.univ.erase v := by
            ext w
            simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨fun h ↦ h.ne.symm, fun h ↦ hall w h⟩
          rw [← G.card_neighborFinset_eq_degree, hnbr,
            Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
          omega
        · push Not at hall
          obtain ⟨w, hwv, hnotadj⟩ := hall
          have hnotfree := hGsat.2 hwv.symm hnotadj
          rw [familyFree_iff] at hnotfree; push Not at hnotfree
          obtain ⟨F, ⟨m', hm', i', hF'⟩, hFcont⟩ := hnotfree
          obtain ⟨hbase, ha_le_F⟩ := intervalFamily_contains_base hF'
          have ha_le_n : a m' hm' i' ≤ n := by
            have hcard := card_le_of_isContained hFcont
            simp only [Fintype.card_fin] at hcard; omega
          have hnotHG : ¬ ((H m' hm' i').2 ⊑ G) := fun h ↦
            (hform m' hm' i' ha_le_n).false (Classical.choice h)
          have hmin_le := minDegree_le_degree_add_one_of_sup_edge hnotHG (hbase.trans hFcont)
          have hmin_ge := (hC₂_bounds m' hm' (H m' hm' i') ((hdata m' hm').2.1 i')).2
          omega
      have hhand := G.sum_degrees_eq_twice_card_edges
      have hsum_ge : 2 * ((C₁ + 1) * n) ≤ ∑ v : Fin n, G.degree v := by
        calc
          2 * ((C₁ + 1) * n) = ∑ _v : Fin n, (2 * C₁ + 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
          _ ≤ ∑ v : Fin n, G.degree v := Finset.sum_le_sum fun v _ ↦ hdeg_ge v
      have hedges_ge : (C₁ + 1) * n ≤ G.edgeSet.ncard := by
        rw [ncard_edgeSet_eq_card_edgeFinset]
        omega
      have hlin : m ≤ C₁ * (n + 1) := by exact_mod_cast (hm_cast.symm ▸ hC₁_bound n)
      have : C₁ * (n + 1) ≤ (C₁ + 1) * n := by nlinarith
      omega
  rw [Nat.le_antisymm hupper hlower, hm_cast]

end PartTwo

/-! ### Main Characterization of Arbitrary-Family Saturation Sequences -/

section MainTheorem

/-- Characterization of saturation sequences for arbitrary families of finite simple graphs: there
exist positive integer sequences `a b : ℕ → ℕ` with `1 ≤ b m ≤ a m` for all `m : ℕ`, satisfying
both global `=O[Filter.atTop]` bounds
`exp(m log m + g m) ≤ b m ≤ a m ≤ exp(m log m + f m)` for all `m : ℕ` (where `f =O[atTop] m` and
`g =O[atTop] (m log(log m))`) and explicit-constant eventual bounds, such that:
1. For every nonempty family `ℱ` of nonempty finite simple graphs:
   (a) `familySat n ℱ = O(n)`;
   (b) for every `m : ℕ`, `{n : ℕ | familySat n ℱ = m}` is a union of at most `a m` intervals;
   (c) `familySat n ℱ` either tends to infinity or is eventually constant.
2. Every integer sequence `s : ℕ → ℤ` with `s n = O(n)`, `{n : ℕ | s n = m}` a union of at most
   `b m` intervals for all large `m`, and `s n → ∞` is eventually realized as `familySat n ℱ` for
   some nonempty family `ℱ` of nonempty finite simple graphs.
3. For every `m : ℕ`, there exists a finite nonempty family `ℱ` of nonempty finite simple graphs
   such that `familySat n ℱ = m` for all sufficiently large `n`. -/
theorem arbitrary_family_saturation_dichotomy :
    ∃ a b : ℕ → ℕ,
      (∀ m : ℕ, 1 ≤ b m) ∧
      (∀ m : ℕ, b m ≤ a m) ∧
      (∃ f g : ℕ → ℝ,
        f =O[Filter.atTop] (fun m : ℕ ↦ (m : ℝ)) ∧
        g =O[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) * Real.log (Real.log m)) ∧
        ∀ m : ℕ,
          Real.exp ((m : ℝ) * Real.log m + g m) ≤ (b m : ℝ) ∧
          (a m : ℝ) ≤ Real.exp ((m : ℝ) * Real.log m + f m)) ∧
      (∃ C₁ C₂ : ℝ,
        (∀ᶠ m : ℕ in Filter.atTop,
          (a m : ℝ) ≤ Real.exp ((m : ℝ) * Real.log m + C₁ * (m : ℝ))) ∧
        (∀ᶠ m : ℕ in Filter.atTop,
          Real.exp ((m : ℝ) * Real.log m - C₂ * (m : ℝ) * Real.log (Real.log m)) ≤ (b m : ℝ))) ∧
      (∀ ℱ : Set (Σ k : ℕ, SimpleGraph (Fin k)), ℱ.Nonempty → (∀ F ∈ ℱ, F.2 ≠ ⊥) →
        ((fun n : ℕ ↦ (familySat n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) ∧
        (∀ m : ℕ, IsUnionOfAtMostIntervals (a m) {n : ℕ | familySat n ℱ = m}) ∧
        (Filter.Tendsto (fun n : ℕ ↦ familySat n ℱ) Filter.atTop Filter.atTop ∨
          ∃ (c N : ℕ), ∀ n ≥ N, familySat n ℱ = c)) ∧
      (∀ s : ℕ → ℤ,
        ((fun n : ℕ ↦ (s n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) →
        (∀ᶠ m : ℕ in Filter.atTop,
          IsUnionOfAtMostIntervals (b m) {n : ℕ | s n = (m : ℤ)}) →
        Filter.Tendsto s Filter.atTop Filter.atTop →
        ∃ ℱ : Set (Σ k : ℕ, SimpleGraph (Fin k)),
          ℱ.Nonempty ∧ (∀ F ∈ ℱ, F.2 ≠ ⊥) ∧
            ∀ᶠ n : ℕ in Filter.atTop, (familySat n ℱ : ℤ) = s n) ∧
      (∀ m : ℕ, ∃ ℱ : Set (Σ k : ℕ, SimpleGraph (Fin k)),
        ℱ.Finite ∧ ℱ.Nonempty ∧ (∀ F ∈ ℱ, F.2 ≠ ⊥) ∧
          ∀ᶠ n : ℕ in Filter.atTop, familySat n ℱ = m) := by
  classical
  obtain ⟨𝒜, C, M, hC, h𝒜, hfin, hge, hlt⟩ := exists_dense_antichain
  let b : ℕ → ℕ := fun m ↦ max (edgeSlice 𝒜 m).ncard 1
  obtain ⟨f, hf_bigO, hf_ub⟩ := exists_isBigO_upperIntervalBound_le_exp
  obtain ⟨C₁, hC₁⟩ := upperIntervalBound_le_exp
  let g : ℕ → ℝ := fun m ↦ Real.log (b m : ℝ) - (m : ℝ) * Real.log m
  have hlog : Tendsto (fun m : ℕ ↦ Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hllog : Tendsto (fun m : ℕ ↦ Real.log (Real.log (m : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hev : ∀ᶠ m : ℕ in atTop,
      M ≤ m ∧ 2 ≤ m ∧ 1 ≤ Real.log (Real.log m) ∧
      2 ≤ Real.exp ((m : ℝ) * Real.log m - C * (m : ℝ) * Real.log (Real.log m)) := by
    have h_ev := hlog.eventually
      ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).bound
        (show (0 : ℝ) < 1 / (2 * C) by positivity))
    filter_upwards [eventually_ge_atTop M, eventually_ge_atTop 2, hlog.eventually_ge_atTop 2,
      hllog.eventually_ge_atTop 1, h_ev] with m hmM hm2 hlog2 hllog1 hratio
    have hnorm : Real.log (Real.log m) ≤ (1 / (2 * C)) * Real.log m := by
      simpa [Real.norm_eq_abs, Real.rpow_one,
        abs_of_nonneg (by linarith only [hllog1] : (0 : ℝ) ≤ Real.log (Real.log m)),
        abs_of_nonneg (by linarith only [hlog2] : (0 : ℝ) ≤ Real.log m)] using hratio
    have hCll : C * Real.log (Real.log m) ≤ Real.log m / 2 :=
      (mul_le_mul_of_nonneg_left hnorm hC.le).trans_eq (by field_simp)
    have hm2R : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have harg : (1 : ℝ) ≤ (m : ℝ) * Real.log m - C * (m : ℝ) * Real.log (Real.log m) := by
      have h1 := mul_le_mul_of_nonneg_left hCll (show (0 : ℝ) ≤ m by linarith only [hm2R])
      nlinarith only [h1, hm2R, hlog2]
    exact ⟨hmM, hm2, hllog1, Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr harg)⟩
  have hb_eq_slice : ∀ {m : ℕ}, M ≤ m →
      2 ≤ Real.exp ((m : ℝ) * Real.log m - C * (m : ℝ) * Real.log (Real.log m)) →
      b m = (edgeSlice 𝒜 m).ncard := fun {m} hmM hexp2 ↦ by
    have h1 : 1 ≤ (edgeSlice 𝒜 m).ncard := by
      rw [(hge m hmM).1]
      exact Nat.le_floor (by rw [Nat.cast_one]; linarith only [hexp2])
    exact max_eq_left h1
  refine ⟨upperIntervalBound, b, fun m ↦ le_max_right _ _, ?_, ⟨f, g, hf_bigO, ?_, ?_⟩,
    ⟨C₁, C + 1, hC₁, ?_⟩, ?_, ?_, exists_finite_family_eventually_const_familySat⟩
  · intro m
    refine max_le ?_ (one_le_upperIntervalBound m)
    rcases lt_or_ge m M with hm | hm
    · simp only [hlt m hm, Set.ncard_empty]
      exact Nat.zero_le _
    · have hmap_ex : ∀ G : ↥((hfin m).toFinset),
          ∃ H ∈ isoClassReps m, Nonempty (G.1.2 ≃g H.2) := fun G ↦ by
        have hGmem : G.1 ∈ edgeSlice 𝒜 m := ((hfin m).mem_toFinset).mp G.2
        have hno : ∀ v : Fin G.1.1, ∃ w, G.1.2.Adj v w := fun v ↦ by
          have hmin := ((hge m hm).2 G.1 hGmem).2.1
          exact (degree_pos_iff_exists_adj G.1.2 v).mp
            (lt_of_lt_of_le hmin (G.1.2.minDegree_le_degree v))
        exact (isoClassReps_spec m).2.2 G.1.1 G.1.2 hGmem.2 hno
      let φ : ↥((hfin m).toFinset) → Σ j : ℕ, SimpleGraph (Fin j) :=
        fun G ↦ Classical.choose (hmap_ex G)
      have hφ_mem : ∀ G, φ G ∈ isoClassReps m := fun G ↦ (Classical.choose_spec (hmap_ex G)).1
      have hφ_iso : ∀ G, Nonempty (G.1.2 ≃g (φ G).2) :=
        fun G ↦ (Classical.choose_spec (hmap_ex G)).2
      have hφ_inj : Function.Injective φ := fun G₁ G₂ hEq ↦ by
        by_contra hne
        have hG₁ := ((hfin m).mem_toFinset).mp G₁.2
        have hG₂ := ((hfin m).mem_toFinset).mp G₂.2
        obtain ⟨e₁⟩ := hφ_iso G₁
        obtain ⟨e₂⟩ := hφ_iso G₂
        have e₂' : G₂.1.2 ≃g (φ G₁).2 := hEq.symm ▸ e₂
        exact (h𝒜.not_iso hG₁.1 hG₂.1 (fun h ↦ hne (Subtype.ext h))).false (e₁.trans e₂'.symm)
      have hle_reps : (edgeSlice 𝒜 m).ncard ≤ #(isoClassReps m) := by
        rw [Set.ncard_eq_toFinset_card _ (hfin m), ← Fintype.card_coe]
        calc
          Fintype.card ↥((hfin m).toFinset)
            = #(Finset.univ.image φ) := by
              rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ]
          _ ≤ #(isoClassReps m) := Finset.card_le_card fun _ hx ↦ by
              rcases Finset.mem_image.mp hx with ⟨G, _, rfl⟩; exact hφ_mem G
      exact hle_reps.trans (card_isoClassReps_le_upperIntervalBound m)
  · refine IsBigO.of_bound (C + 1) ?_
    filter_upwards [hev] with m ⟨hmM, hm2, hllog1, hexp2⟩
    set x := Real.exp ((m : ℝ) * Real.log m - C * (m : ℝ) * Real.log (Real.log m))
    have hcard : (b m : ℝ) = (⌊x⌋₊ : ℝ) := by rw [hb_eq_slice hmM hexp2, (hge m hmM).1]
    have hfl_lb : x / 2 ≤ (⌊x⌋₊ : ℝ) := by linarith only [Nat.sub_one_lt_floor x, hexp2]
    have hlog_ub : Real.log (b m : ℝ) ≤ Real.log x := by
      rw [hcard]
      exact Real.log_le_log (by linarith only [hfl_lb, hexp2])
        (Nat.floor_le (by linarith only [hexp2]))
    have hlog_lb : Real.log x - Real.log 2 ≤ Real.log (b m : ℝ) := by
      rw [hcard, ← Real.log_div (by linarith only [hexp2]) (by norm_num)]
      exact Real.log_le_log (by linarith only [hexp2]) hfl_lb
    have hlog2 : Real.log 2 ≤ 1 :=
      (Real.log_le_iff_le_exp (by norm_num)).mpr Real.exp_one_gt_two.le
    have hlogx : Real.log x = (m : ℝ) * Real.log m - C * (m : ℝ) * Real.log (Real.log m) :=
      Real.log_exp _
    have hmll_ge : (1 : ℝ) ≤ (m : ℝ) * Real.log (Real.log m) := by
      have hm2R : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      nlinarith only [hm2R, hllog1]
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith only [hmll_ge] : (0 : ℝ) ≤ (m : ℝ) * Real.log (Real.log m)),
      abs_le]
    dsimp only [g]
    constructor <;> nlinarith only [hlog_lb, hlog_ub, hlogx, hlog2, hmll_ge, hC]
  · intro m
    refine ⟨?_, hf_ub m⟩
    have hb_pos : (0 : ℝ) < (b m : ℝ) := by exact_mod_cast (le_max_right (edgeSlice 𝒜 m).ncard 1)
    dsimp only [g]
    rw [add_sub_cancel, Real.exp_log hb_pos]
  · filter_upwards [hev] with m ⟨hmM, hm2, hllog1, hexp2⟩
    set x := Real.exp ((m : ℝ) * Real.log m - C * (m : ℝ) * Real.log (Real.log m))
    have hfl_lb : x / 2 ≤ (b m : ℝ) := by
      rw [hb_eq_slice hmM hexp2, (hge m hmM).1]
      linarith only [Nat.sub_one_lt_floor x, hexp2]
    have hlog2_le : Real.log 2 ≤ 1 :=
      (Real.log_le_iff_le_exp (by norm_num)).mpr Real.exp_one_gt_two.le
    have hm2R : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have hmll_ge : (1 : ℝ) ≤ (m : ℝ) * Real.log (Real.log m) := by nlinarith only [hm2R, hllog1]
    have h2_eq : x / 2 =
        Real.exp ((m : ℝ) * Real.log m - C * (m : ℝ) * Real.log (Real.log m) - Real.log 2) := by
      rw [Real.exp_sub, Real.exp_log (by norm_num)]
    have hexp_le : Real.exp ((m : ℝ) * Real.log m - (C + 1) * (m : ℝ) * Real.log (Real.log m)) ≤
        x / 2 :=
      h2_eq.symm ▸ Real.exp_le_exp.mpr (by nlinarith only [hlog2_le, hmll_ge])
    exact hexp_le.trans hfl_lb
  · exact fun ℱ hne hpos ↦ ⟨isBigO_familySat ℱ hne hpos,
      isUnionOfAtMostIntervals_familySat_eq ℱ hpos,
      familySat_tendsto_atTop_or_eventually_const ℱ hpos⟩
  · intro s hs₁ hs₂ hs₃
    refine exists_family_eventually_eq_of_antichain hC h𝒜 hfin hge s hs₁ ?_ hs₃
    filter_upwards [hs₂, hev] with m hm ⟨hmM, _, _, hexp2⟩
    rwa [← hb_eq_slice hmM hexp2]

end MainTheorem

end Papers.arxiv_2401_10847
