module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dror Chawin, Ishay Haviv, "Nearly
   Orthogonal Sets over Finite Fields", arXiv:2402.08274, https://arxiv.org/abs/2402.08274.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dror Chawin, Ishay Haviv,
"Nearly Orthogonal Sets over Finite Fields", arXiv:2402.08274 (v1),
https://arxiv.org/abs/2402.08274. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2402_08274/README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LoopedGraph.ExpanderMixing
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Looped Pseudo-Random Graphs, Expander Mixing, and the Orthogonality Graph

This module formalizes Section 4.1 (Pseudo-random Graphs) and Appendix A (Expander Mixing for
Graphs with Loops) of Dror Chawin and Ishay Haviv, *Nearly Orthogonal Sets over Finite Fields*
(`arXiv:2402.08274v1`) on top of `PaperLib.Combinatorics.LoopedGraph.ExpanderMixing`, under
standard Lean axioms:

1. **Looped Expander Mixing Lemma** (`Papers.arxiv_2402_08274.looped_expander_mixing_lemma`):
   1-to-1 paper recall of the Expander Mixing Lemma for looped $(n, d, \lambda)$-graphs from
   `PaperLib.Combinatorics.LoopedGraph.ExpanderMixing`.
2. **The finite-field orthogonality graph $G(p, t)$**:
   nonzero vectors `Papers.arxiv_2402_08274.NonzeroVec` over $\mathbb{F}_p$, the looped
   orthogonality graph `Papers.arxiv_2402_08274.orthogonalityLoopedGraph`, vertex count
   `Papers.arxiv_2402_08274.card_nonzeroVec`, regularity
   `Papers.arxiv_2402_08274.isRegularOfDegree_orthogonalityLoopedGraph`, Vinh's spectral bound
   `Papers.arxiv_2402_08274.isNdlGraph_orthogonalityLoopedGraph`, and the non-orthogonality
   product bound `Papers.arxiv_2402_08274.card_mul_card_le_of_forall_dotProduct_ne_zero`.

## Main declarations

- `Papers.arxiv_2402_08274.looped_expander_mixing_lemma`: Expander Mixing Lemma for looped
  $(n, d, \lambda)$-graphs.
- `Papers.arxiv_2402_08274.NonzeroVec`: nonzero vectors in $\mathbb{F}_p^t$.
- `Papers.arxiv_2402_08274.orthogonalityLoopedGraph`: the looped orthogonality graph $G(p, t)$.
- `Papers.arxiv_2402_08274.card_nonzeroVec`: vertex count $p^t - 1$ of $G(p, t)$.
- `Papers.arxiv_2402_08274.degree_orthogonalityLoopedGraph`,
  `Papers.arxiv_2402_08274.isRegularOfDegree_orthogonalityLoopedGraph`: $(p^{t-1} - 1)$-regularity
  of $G(p, t)$.
- `Papers.arxiv_2402_08274.dotProduct_adjMatrix_mulVec_self_orthogonalityLoopedGraph_le`,
  `Papers.arxiv_2402_08274.abs_adjEigenvalues_orthogonalityLoopedGraph_le`: zero-sum Rayleigh
  contraction and nontrivial eigenvalue bound for $G(p, t)$.
- `Papers.arxiv_2402_08274.isNdlGraph_orthogonalityLoopedGraph`: Vinh's theorem showing that
  $G(p, t)$ is a $(p^t - 1, p^{t-1} - 1, (p - 1) p^{t/2 - 1})$-graph.
- `Papers.arxiv_2402_08274.card_mul_card_le_of_forall_dotProduct_ne_zero`: upper bound
  $|C_1| \cdot |C_2| \le p^{t + 2}$ on mutually non-orthogonal subsets of $\mathbb{F}_p^t$.

## Source correspondence

Corresponds to `nearly.tex`:
- `\label{thm:pseudo_B,C}` and Appendix A `\label{app:spectral}`:
  `Papers.arxiv_2402_08274.looped_expander_mixing_lemma` (via
  `LoopedGraph.IsNdlGraph.abs_edgeCountBetween_sub_le`).
- `\label{thm:Vinh}`: `Papers.arxiv_2402_08274.NonzeroVec`,
  `Papers.arxiv_2402_08274.orthogonalityLoopedGraph`,
  `Papers.arxiv_2402_08274.card_nonzeroVec`,
  `Papers.arxiv_2402_08274.degree_orthogonalityLoopedGraph`,
  `Papers.arxiv_2402_08274.isRegularOfDegree_orthogonalityLoopedGraph`,
  `Papers.arxiv_2402_08274.isNdlGraph_orthogonalityLoopedGraph`.
- `\label{thm:vectors_B,C}`:
  `Papers.arxiv_2402_08274.card_mul_card_le_of_forall_dotProduct_ne_zero`.

## Formalization Notes

None.
-/

public section

open Finset PaperLib.SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2402_08274

/-! ### 1. Expander Mixing for Looped Graphs -/

/-- The looped Expander Mixing Lemma: for any `(n, d, lam)`-looped graph `L` and vertex subsets
`C₁` and `C₂`, the ordered edge count between `C₁` and `C₂` deviates from
`(d / n) * C₁.card * C₂.card` by at most `lam * Real.sqrt (C₁.card * C₂.card)`. -/
theorem looped_expander_mixing_lemma {V : Type*} [Fintype V] [DecidableEq V]
    {L : LoopedGraph V} {n d : ℕ} {lam : ℝ} (hL : L.IsNdlGraph n d lam) (C₁ C₂ : Finset V) :
    |(L.edgeCountBetween C₁ C₂ : ℝ) - ((d : ℝ) / (n : ℝ)) * (C₁.card : ℝ) * (C₂.card : ℝ)| ≤
      lam * Real.sqrt ((C₁.card : ℝ) * (C₂.card : ℝ)) :=
  hL.abs_edgeCountBetween_sub_le C₁ C₂

/-! ### 2. The Orthogonality Graph $G(p, t)$ and Vinh's Spectral Bound -/

/-- Nonzero vectors in `(ZMod p) ^ t`, forming the vertex set of the orthogonality graph
`G(p, t)`. -/
abbrev NonzeroVec (p t : ℕ) := {v : Fin t → ZMod p // v ≠ 0}

/-- The looped orthogonality graph `G(p, t)` on `NonzeroVec p t`, where `u` and `v` are adjacent
if and only if `u.1 ⬝ᵥ v.1 = 0` (including self-loops for self-orthogonal nonzero vectors). -/
def orthogonalityLoopedGraph (p t : ℕ) : LoopedGraph (NonzeroVec p t) where
  edgePairs := {q | q.1.1 ⬝ᵥ q.2.1 = 0}
  symm := ⟨fun _ _ h ↦ by change _ = 0; rw [dotProduct_comm]; exact h⟩

/-- Definitional expansion of adjacency in `orthogonalityLoopedGraph`. -/
theorem orthogonalityLoopedGraph_def (p t : ℕ) :
    (orthogonalityLoopedGraph p t).Adj = fun u v ↦ u.1 ⬝ᵥ v.1 = 0 := by rfl

/-- Adjacency characterization for `orthogonalityLoopedGraph`. -/
@[simp, grind =]
theorem orthogonalityLoopedGraph_adj (p t : ℕ) (u v : NonzeroVec p t) :
    (orthogonalityLoopedGraph p t).Adj u v ↔ u.1 ⬝ᵥ v.1 = 0 := by exact Iff.rfl

private lemma natCard_subtype_ne_zero {α : Type*} [Zero α] [Finite α] :
    Nat.card {x : α // x ≠ 0} = Nat.card α - 1 := by
  classical
  cases nonempty_fintype α
  have h1 : Fintype.card {x : α // x = 0} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨_, hx⟩ ↦ Subtype.ext hx⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun x : α ↦ x = 0), h1]

/-- The number of nonzero vectors in `Fin t → ZMod p` for a prime `p` equals `p ^ t - 1`. -/
theorem card_nonzeroVec (p t : ℕ) [Fact p.Prime] :
    Fintype.card (NonzeroVec p t) = p ^ t - 1 := by
  rw [← Nat.card_eq_fintype_card, natCard_subtype_ne_zero, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, ZMod.card]

private def dotFunctional (p t : ℕ) (u : NonzeroVec p t) :
    (Fin t → ZMod p) →ₗ[ZMod p] ZMod p where
  toFun w := u.1 ⬝ᵥ w
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' c w := by simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply]

private lemma dotFunctional_surjective (p t : ℕ) [Fact p.Prime] (u : NonzeroVec p t) :
    Function.Surjective (dotFunctional p t u) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp u.2
  intro c
  refine ⟨Pi.single i (c * (u.1 i)⁻¹), ?_⟩
  simp only [dotFunctional, LinearMap.coe_mk, AddHom.coe_mk, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp [mul_left_comm, mul_inv_cancel₀ hi]
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi_mem
    exact absurd (Finset.mem_univ i) hi_mem

private lemma natCard_ker_of_surjective (p t : ℕ) [Fact p.Prime] {E : Type*}
    [AddCommGroup E] [Module (ZMod p) E] [Fintype E]
    (φ : (Fin t → ZMod p) →ₗ[ZMod p] E) (hsurj : Function.Surjective φ) :
    Nat.card (LinearMap.ker φ) * Fintype.card E = p ^ t := by
  have hcard := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker φ)
  have hquot : Nat.card ((Fin t → ZMod p) ⧸ LinearMap.ker φ) = Nat.card E :=
    Nat.card_congr (LinearMap.quotKerEquivOfSurjective φ hsurj).toEquiv
  rw [hquot, Nat.card_eq_fintype_card (α := Fin t → ZMod p),
    Nat.card_eq_fintype_card (α := E), Fintype.card_fun, Fintype.card_fin, ZMod.card] at hcard
  exact hcard.symm

private lemma card_filter_mem_ker (p t : ℕ) [Fact p.Prime] {E : Type*}
    [AddCommGroup E] [Module (ZMod p) E] (φ : (Fin t → ZMod p) →ₗ[ZMod p] E)
    [DecidablePred fun w : NonzeroVec p t ↦ w.1 ∈ LinearMap.ker φ] :
    (#(Finset.univ.filter fun w : NonzeroVec p t ↦ w.1 ∈ LinearMap.ker φ)) =
      Nat.card (LinearMap.ker φ) - 1 := by
  let e : {w : NonzeroVec p t // w.1 ∈ LinearMap.ker φ} ≃ {w : LinearMap.ker φ // w ≠ 0} :=
    { toFun := fun w ↦ ⟨⟨w.1.1, w.2⟩, fun h ↦ w.1.2 (congrArg Subtype.val h)⟩
      invFun := fun w ↦ ⟨⟨w.1.1, fun h ↦ w.2 (Subtype.ext h)⟩, w.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e,
    natCard_subtype_ne_zero]

/-- Every vertex `u` in `orthogonalityLoopedGraph p t` (`p` prime, `1 ≤ t`) has degree
`p ^ (t - 1) - 1`. -/
theorem degree_orthogonalityLoopedGraph (p t : ℕ) [Fact p.Prime] (ht : 1 ≤ t)
    (u : NonzeroVec p t) :
    (orthogonalityLoopedGraph p t).degree u = p ^ (t - 1) - 1 := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hmul := natCard_ker_of_surjective p t (dotFunctional p t u) (dotFunctional_surjective p t u)
  rw [ZMod.card] at hmul
  have hpow : p ^ t = p ^ (t - 1) * p := by
    conv_lhs => rw [← Nat.sub_add_cancel ht, pow_succ]
  have hker : Nat.card (LinearMap.ker (dotFunctional p t u)) = p ^ (t - 1) :=
    Nat.mul_right_cancel hp_pos (hmul.trans hpow)
  have hdeg : (orthogonalityLoopedGraph p t).degree u =
      #(Finset.univ.filter fun w : NonzeroVec p t ↦ w.1 ∈ LinearMap.ker (dotFunctional p t u)) := by
    rw [LoopedGraph.degree_def, LoopedGraph.neighborFinset_def]
    congr 1
  rw [hdeg, card_filter_mem_ker, hker]

/-- The orthogonality graph `orthogonalityLoopedGraph p t` (`p` prime, `1 ≤ t`) is
`(p ^ (t - 1) - 1)`-regular. -/
theorem isRegularOfDegree_orthogonalityLoopedGraph (p t : ℕ) [Fact p.Prime] (ht : 1 ≤ t) :
    (orthogonalityLoopedGraph p t).IsRegularOfDegree (p ^ (t - 1) - 1) :=
  LoopedGraph.isRegularOfDegree_iff.mpr fun u ↦ degree_orthogonalityLoopedGraph p t ht u

private def pairDotFunctional (p t : ℕ) (u v : NonzeroVec p t) :
    (Fin t → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p where
  toFun w := (u.1 ⬝ᵥ w, v.1 ⬝ᵥ w)
  map_add' _ _ := by ext <;> simp
  map_smul' c w := by ext <;> simp [dotProduct_smul]

private lemma pairDotFunctional_surjective (p t : ℕ) [Fact p.Prime] {u v : NonzeroVec p t}
    (hni : ¬ ∃ c : (ZMod p)ˣ, u.1 = (c : ZMod p) • v.1) :
    Function.Surjective (pairDotFunctional p t u v) := by
  have hlin : ∀ c : ZMod p, u.1 ≠ c • v.1 := by
    intro c hc
    by_cases hc0 : c = 0
    · rw [hc0, zero_smul] at hc
      exact u.2 hc
    · exact hni ⟨Units.mk0 c hc0, hc⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp u.2
  have hdet_ex : ∃ j : Fin t, u.1 i * v.1 j - u.1 j * v.1 i ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hvi : v.1 i ≠ 0 := by
      intro hvi0
      apply v.2
      ext j
      have hj := hnone j
      rw [hvi0, mul_zero, sub_zero] at hj
      exact (mul_eq_zero.mp hj).resolve_left hi
    apply hlin (u.1 i * (v.1 i)⁻¹)
    ext j
    have hj := sub_eq_zero.mp (hnone j)
    simp only [Pi.smul_apply, smul_eq_mul]
    calc u.1 j = (u.1 j * v.1 i) * (v.1 i)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hvi, mul_one]
      _ = (u.1 i * v.1 j) * (v.1 i)⁻¹ := by rw [hj]
      _ = u.1 i * (v.1 i)⁻¹ * v.1 j := by ring
  obtain ⟨j, hj⟩ := hdet_ex
  have hij : i ≠ j := by
    rintro rfl
    apply hj
    ring
  let Δ : ZMod p := u.1 i * v.1 j - u.1 j * v.1 i
  have hΔ : Δ ≠ 0 := hj
  rintro ⟨a, b⟩
  let α : ZMod p := (v.1 j * a - u.1 j * b) * Δ⁻¹
  let β : ZMod p := (-v.1 i * a + u.1 i * b) * Δ⁻¹
  let w : Fin t → ZMod p := α • Pi.single i 1 + β • Pi.single j 1
  refine ⟨w, ?_⟩
  have hdot_single : ∀ (x : Fin t → ZMod p) (k : Fin t), x ⬝ᵥ Pi.single k (1 : ZMod p) = x k := by
    intro x k
    simp only [dotProduct]
    rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [Pi.single_eq_of_ne hmk])
      (fun h ↦ absurd (Finset.mem_univ k) h)]
    simp
  have hdot_u : u.1 ⬝ᵥ w = a := by
    rw [show u.1 ⬝ᵥ w = α * (u.1 ⬝ᵥ Pi.single i 1) + β * (u.1 ⬝ᵥ Pi.single j 1) by
      dsimp only [w]
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        mul_comm α, mul_comm β]]
    rw [hdot_single u.1 i, hdot_single u.1 j]
    dsimp only [α, β]
    calc (v.1 j * a - u.1 j * b) * Δ⁻¹ * u.1 i + (-v.1 i * a + u.1 i * b) * Δ⁻¹ * u.1 j
        = (Δ * a) * Δ⁻¹ := by dsimp only [Δ]; ring
      _ = a := by rw [mul_right_comm, mul_inv_cancel₀ hΔ, one_mul]
  have hdot_v : v.1 ⬝ᵥ w = b := by
    rw [show v.1 ⬝ᵥ w = α * (v.1 ⬝ᵥ Pi.single i 1) + β * (v.1 ⬝ᵥ Pi.single j 1) by
      dsimp only [w]
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        mul_comm α, mul_comm β]]
    rw [hdot_single v.1 i, hdot_single v.1 j]
    dsimp only [α, β]
    calc (v.1 j * a - u.1 j * b) * Δ⁻¹ * v.1 i + (-v.1 i * a + u.1 i * b) * Δ⁻¹ * v.1 j
        = (Δ * b) * Δ⁻¹ := by dsimp only [Δ]; ring
      _ = b := by rw [mul_right_comm, mul_inv_cancel₀ hΔ, one_mul]
  change (u.1 ⬝ᵥ w, v.1 ⬝ᵥ w) = (a, b)
  rw [hdot_u, hdot_v]

private lemma adjMatrix_sq_orthogonalityLoopedGraph_apply (p t : ℕ) [Fact p.Prime] (ht : 2 ≤ t)
    (u v : NonzeroVec p t) :
    ((orthogonalityLoopedGraph p t).adjMatrix ℝ *
        (orthogonalityLoopedGraph p t).adjMatrix ℝ) u v =
      ((p : ℝ) ^ (t - 2) - 1) +
        if (∃ c : (ZMod p)ˣ, u.1 = (c : ZMod p) • v.1)
        then ((p : ℝ) - 1) * (p : ℝ) ^ (t - 2) else 0 := by
  classical
  let G := orthogonalityLoopedGraph p t
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have h1_le_t1 : 1 ≤ p ^ (t - 1) := Nat.one_le_pow _ _ hp_pos
  have h1_le_t2 : 1 ≤ p ^ (t - 2) := Nat.one_le_pow _ _ hp_pos
  have hmul_eq : (G.adjMatrix ℝ * G.adjMatrix ℝ) u v =
      ((#(Finset.univ.filter fun w : NonzeroVec p t ↦
          w.1 ∈ LinearMap.ker (pairDotFunctional p t u v)) : ℕ) : ℝ) := by
    rw [Matrix.mul_apply, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hsym : G.Adj w v ↔ G.Adj v w := G.adj_comm w v
    have hker_iff : w.1 ∈ LinearMap.ker (pairDotFunctional p t u v) ↔ G.Adj u w ∧ G.Adj v w := by
      simp [LinearMap.mem_ker, pairDotFunctional, G, orthogonalityLoopedGraph_adj]
    by_cases hu : G.Adj u w <;> by_cases hv : G.Adj v w
    · have hw : w.1 ∈ LinearMap.ker (pairDotFunctional p t u v) := hker_iff.mpr ⟨hu, hv⟩
      simp [G.adjMatrix_apply_of_adj hu, G.adjMatrix_apply_of_adj (hsym.mpr hv), hw]
    · have hw : w.1 ∉ LinearMap.ker (pairDotFunctional p t u v) := fun h ↦ hv (hker_iff.mp h).2
      simp [G.adjMatrix_apply_of_adj hu, G.adjMatrix_apply_of_not_adj (mt hsym.mp hv), hw]
    · have hw : w.1 ∉ LinearMap.ker (pairDotFunctional p t u v) := fun h ↦ hu (hker_iff.mp h).1
      simp [G.adjMatrix_apply_of_not_adj hu, hw]
    · have hw : w.1 ∉ LinearMap.ker (pairDotFunctional p t u v) := fun h ↦ hu (hker_iff.mp h).1
      simp [G.adjMatrix_apply_of_not_adj hu, hw]
  change (G.adjMatrix ℝ * G.adjMatrix ℝ) u v = _
  rw [hmul_eq]
  by_cases hprop : ∃ c : (ZMod p)ˣ, u.1 = (c : ZMod p) • v.1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hprop h]
    rcases hprop with ⟨c, hc⟩
    have hfilt : (Finset.univ.filter fun w : NonzeroVec p t ↦
          w.1 ∈ LinearMap.ker (pairDotFunctional p t u v)) =
        G.neighborFinset v := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker,
        pairDotFunctional, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero,
        LoopedGraph.mem_neighborFinset, G, orthogonalityLoopedGraph_adj, hc, smul_dotProduct,
        smul_eq_mul, Units.mul_right_eq_zero, and_self]
    rw [hfilt, ← G.degree_def v, degree_orthogonalityLoopedGraph p t (by omega) v,
      Nat.cast_sub h1_le_t1, Nat.cast_one, Nat.cast_pow]
    have hpow_split : (p : ℝ) ^ (t - 1) = (p : ℝ) * (p : ℝ) ^ (t - 2) := by
      rw [show t - 1 = (t - 2) + 1 by omega, pow_succ']
    rw [hpow_split]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hprop, add_zero]
    have hsurj := pairDotFunctional_surjective p t hprop
    have hmul := natCard_ker_of_surjective p t (pairDotFunctional p t u v) hsurj
    rw [Fintype.card_prod, ZMod.card, ← pow_two] at hmul
    have hpow : p ^ t = p ^ (t - 2) * p ^ 2 := by
      conv_lhs => rw [show t = (t - 2) + 2 by omega, pow_add]
    have hker : Nat.card (LinearMap.ker (pairDotFunctional p t u v)) = p ^ (t - 2) :=
      Nat.mul_right_cancel (pow_pos hp_pos 2) (hmul.trans hpow)
    rw [card_filter_mem_ker, hker, Nat.cast_sub h1_le_t2, Nat.cast_one, Nat.cast_pow]

/-- Zero-sum Rayleigh contraction for `orthogonalityLoopedGraph p t`: for `p` prime, `1 ≤ t`, and
any `f : NonzeroVec p t → ℝ` with `∑ v, f v = 0`,
`‖A *ᵥ f‖₂² ≤ ((p - 1) * p ^ (t / 2 - 1)) ^ 2 * ‖f‖₂²`. -/
theorem dotProduct_adjMatrix_mulVec_self_orthogonalityLoopedGraph_le
    (p t : ℕ) [Fact p.Prime] (ht : 1 ≤ t)
    {f : NonzeroVec p t → ℝ} (hf : ∑ v : NonzeroVec p t, f v = 0) :
    ((orthogonalityLoopedGraph p t).adjMatrix ℝ *ᵥ f) ⬝ᵥ
        ((orthogonalityLoopedGraph p t).adjMatrix ℝ *ᵥ f) ≤
      ((p - 1 : ℝ) * (p : ℝ) ^ ((t : ℝ) / 2 - 1)) ^ 2 * (f ⬝ᵥ f) := by
  classical
  let G := orthogonalityLoopedGraph p t
  rcases eq_or_lt_of_le ht with rfl | ht2
  · have hdeg0 : G.IsRegularOfDegree 0 := by
      simpa using isRegularOfDegree_orthogonalityLoopedGraph p 1 (le_rfl)
    have hschur := hdeg0.dotProduct_adjMatrix_mulVec_self_le f
    rw [Nat.cast_zero, zero_pow (by decide), zero_mul] at hschur
    have hnn_rhs : 0 ≤ ((p - 1 : ℝ) * (p : ℝ) ^ (((1 : ℕ) : ℝ) / 2 - 1)) ^ 2 * (f ⬝ᵥ f) :=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    exact hschur.trans hnn_rhs
  · have ht_ge : 2 ≤ t := ht2
    let A := G.adjMatrix ℝ
    have hquad : (A *ᵥ f) ⬝ᵥ (A *ᵥ f) =
        ∑ u : NonzeroVec p t, ∑ v : NonzeroVec p t, (A * A) u v * f u * f v := by
      calc (A *ᵥ f) ⬝ᵥ (A *ᵥ f)
          = ∑ w : NonzeroVec p t, (∑ u : NonzeroVec p t, A w u * f u) *
              (∑ v : NonzeroVec p t, A w v * f v) := rfl
        _ = ∑ w : NonzeroVec p t, ∑ u : NonzeroVec p t, ∑ v : NonzeroVec p t,
              (A u w * A w v) * f u * f v := by
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            have hsym : A w u = A u w := by
              change (G.adjMatrix ℝ)ᵀ u w = G.adjMatrix ℝ u w
              rw [G.transpose_adjMatrix]
            rw [hsym]
            ring
        _ = ∑ u : NonzeroVec p t, ∑ v : NonzeroVec p t,
              (∑ w : NonzeroVec p t, A u w * A w v) * f u * f v := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            simp_rw [Finset.sum_mul]
        _ = ∑ u : NonzeroVec p t, ∑ v : NonzeroVec p t, (A * A) u v * f u * f v := rfl
    let R : NonzeroVec p t → NonzeroVec p t → Prop :=
      fun u v ↦ ∃ c : (ZMod p)ˣ, u.1 = (c : ZMod p) • v.1
    let S : NonzeroVec p t → Finset (NonzeroVec p t) :=
      fun u ↦ Finset.univ.filter (R u)
    have hR_symm : ∀ u v : NonzeroVec p t, R u v ↔ R v u := fun u v ↦ by
      refine ⟨?_, ?_⟩ <;> rintro ⟨c, hc⟩
      · refine ⟨c⁻¹, ?_⟩
        rw [hc, smul_smul, Units.inv_mul, one_smul]
      · refine ⟨c⁻¹, ?_⟩
        rw [hc, smul_smul, Units.inv_mul, one_smul]
    have hS_card : ∀ u : NonzeroVec p t, (S u).card = p - 1 := fun u ↦ by
      let φ : (ZMod p)ˣ → NonzeroVec p t := fun c ↦
        ⟨(c : ZMod p) • u.1, fun h0 ↦ u.2 (by
          calc u.1 = ((c⁻¹ * c : (ZMod p)ˣ) : ZMod p) • u.1 := by simp
            _ = ((c⁻¹ : (ZMod p)ˣ) : ZMod p) • ((c : ZMod p) • u.1) := by
                  rw [Units.val_mul, mul_smul]
            _ = ((c⁻¹ : (ZMod p)ˣ) : ZMod p) • (0 : Fin t → ZMod p) := by rw [h0]
            _ = 0 := smul_zero _)⟩
      have hφ_inj : Function.Injective φ := fun c₁ c₂ h ↦ by
        have hvec : (c₁ : ZMod p) • u.1 = (c₂ : ZMod p) • u.1 := congrArg Subtype.val h
        obtain ⟨i, hi⟩ := Function.ne_iff.mp u.2
        have hi_eq := congrFun hvec i
        simp only [Pi.smul_apply, smul_eq_mul] at hi_eq
        exact Units.ext (mul_right_cancel₀ hi hi_eq)
      have himg : Finset.univ.image φ = S u := by
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and, S, Finset.mem_filter, R]
        constructor
        · rintro ⟨c, rfl⟩
          refine ⟨c⁻¹, ?_⟩
          dsimp only [φ]
          rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
        · rintro ⟨c, hc⟩
          refine ⟨c⁻¹, Subtype.ext ?_⟩
          dsimp only [φ]
          rw [hc, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      rw [← himg, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_units,
        ZMod.card]
    have hAA := fun u v ↦ adjMatrix_sq_orthogonalityLoopedGraph_apply p t ht_ge u v
    let c₀ : ℝ := (p : ℝ) ^ (t - 2) - 1
    let c₁ : ℝ := ((p : ℝ) - 1) * (p : ℝ) ^ (t - 2)
    have hc₁_nonneg : 0 ≤ c₁ := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
      exact mul_nonneg (sub_nonneg.mpr hp1) (pow_nonneg (Nat.cast_nonneg _) _)
    have hsplit : (A *ᵥ f) ⬝ᵥ (A *ᵥ f) =
        c₁ * ∑ u : NonzeroVec p t, ∑ v ∈ S u, f u * f v := by
      rw [hquad]
      have hterm : ∀ u v : NonzeroVec p t, (A * A) u v * f u * f v =
          c₀ * f u * f v + if v ∈ S u then c₁ * (f u * f v) else 0 := fun u v ↦ by
        have huv := hAA u v
        change (A * A) u v = _ at huv
        rw [huv]
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, R]
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have hzero : ∑ u : NonzeroVec p t, ∑ v : NonzeroVec p t, c₀ * f u * f v = 0 := by
        calc ∑ u : NonzeroVec p t, ∑ v : NonzeroVec p t, c₀ * f u * f v
            = ∑ u : NonzeroVec p t, (c₀ * f u) * ∑ v : NonzeroVec p t, f v := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [Finset.mul_sum]
          _ = 0 := by simp [hf]
      rw [hzero, zero_add]
      simp_rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    have hsum_uv : ∑ u : NonzeroVec p t, ∑ v ∈ S u, f u * f v ≤
        ((p : ℝ) - 1) * (f ⬝ᵥ f) := by
      have hhalf : ∑ u : NonzeroVec p t, ∑ v ∈ S u, f u * f v ≤
          ∑ u : NonzeroVec p t, ∑ v ∈ S u, ((f u) ^ 2 + (f v) ^ 2) / 2 := by
        refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
        linarith [sq_nonneg (f u - f v)]
      have h1 : ∑ u : NonzeroVec p t, ∑ v ∈ S u, (f u) ^ 2 = ((p : ℝ) - 1) * (f ⬝ᵥ f) := by
        have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
        simp only [Finset.sum_const, nsmul_eq_mul, hS_card, Nat.cast_sub hp1, Nat.cast_one,
          ← Finset.mul_sum, dotProduct, sq]
      have h2 : ∑ u : NonzeroVec p t, ∑ v ∈ S u, (f v) ^ 2 = ((p : ℝ) - 1) * (f ⬝ᵥ f) := by
        have hswap : ∑ u : NonzeroVec p t, ∑ v ∈ S u, (f v) ^ 2 =
            ∑ v : NonzeroVec p t, ∑ u ∈ S v, (f v) ^ 2 := by
          have hrew : ∀ s : NonzeroVec p t → Finset (NonzeroVec p t), ∀ g : NonzeroVec p t → ℝ,
              ∑ u : NonzeroVec p t, ∑ v ∈ s u, g v =
                ∑ u : NonzeroVec p t, ∑ v : NonzeroVec p t, if v ∈ s u then g v else 0 :=
            fun s g ↦ Finset.sum_congr rfl fun u _ ↦ by
              rw [← Finset.univ_inter (s u), ← Finset.sum_ite_mem Finset.univ (s u)]
              simp only [Finset.univ_inter]
          rw [hrew S (fun v ↦ (f v) ^ 2), Finset.sum_comm]
          calc ∑ v : NonzeroVec p t, ∑ u : NonzeroVec p t, (if v ∈ S u then (f v) ^ 2 else 0)
              = ∑ v : NonzeroVec p t, ∑ u : NonzeroVec p t,
                  (if u ∈ S v then (f v) ^ 2 else 0) := by
                refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
                have hmem : v ∈ S u ↔ u ∈ S v := by
                  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact hR_symm u v
                exact if_congr hmem rfl rfl
            _ = ∑ v : NonzeroVec p t, ∑ u ∈ S v, (f v) ^ 2 :=
                Finset.sum_congr rfl fun v _ ↦ by
                  rw [Finset.sum_ite_mem, Finset.univ_inter]
        rw [hswap]
        have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
        simp only [Finset.sum_const, nsmul_eq_mul, hS_card, Nat.cast_sub hp1, Nat.cast_one,
          ← Finset.mul_sum, dotProduct, sq]
      have hcomb : ∑ u : NonzeroVec p t, ∑ v ∈ S u, ((f u) ^ 2 + (f v) ^ 2) / 2 =
          ((p : ℝ) - 1) * (f ⬝ᵥ f) := by
        simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div, h1, h2]
        ring
      exact hhalf.trans_eq hcomb
    have hrhs_eq : ((p - 1 : ℝ) * (p : ℝ) ^ ((t : ℝ) / 2 - 1)) ^ 2 = c₁ * ((p : ℝ) - 1) := by
      rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ ((t : ℝ) / 2 - 1)) 2,
        ← Real.rpow_mul (Nat.cast_nonneg p)]
      have hexp : ((t : ℝ) / 2 - 1) * (2 : ℕ) = ((t - 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub ht_ge]
        push_cast
        ring
      rw [hexp, Real.rpow_natCast]
      dsimp only [c₁]
      ring
    calc (A *ᵥ f) ⬝ᵥ (A *ᵥ f)
        = c₁ * ∑ u : NonzeroVec p t, ∑ v ∈ S u, f u * f v := hsplit
      _ ≤ c₁ * (((p : ℝ) - 1) * (f ⬝ᵥ f)) := mul_le_mul_of_nonneg_left hsum_uv hc₁_nonneg
      _ = ((p - 1 : ℝ) * (p : ℝ) ^ ((t : ℝ) / 2 - 1)) ^ 2 * (f ⬝ᵥ f) := by
          rw [hrhs_eq]
          ring

/-- Every nontrivial real adjacency eigenvalue (`0 < i`) of `orthogonalityLoopedGraph p t` satisfies
`|(orthogonalityLoopedGraph p t).adjEigenvalues i| ≤ (p - 1) * p ^ (t / 2 - 1)`. -/
theorem abs_adjEigenvalues_orthogonalityLoopedGraph_le (p t : ℕ) [Fact p.Prime] (ht : 1 ≤ t)
    {i : Fin (Fintype.card (NonzeroVec p t))} (hi : 0 < (i : ℕ)) :
    |(orthogonalityLoopedGraph p t).adjEigenvalues i| ≤
      (p - 1 : ℝ) * (p : ℝ) ^ ((t : ℝ) / 2 - 1) := by
  let G := orthogonalityLoopedGraph p t
  let lam : ℝ := (p - 1 : ℝ) * (p : ℝ) ^ ((t : ℝ) / 2 - 1)
  have hlam_nonneg : 0 ≤ lam := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    exact mul_nonneg (sub_nonneg.mpr hp1) (Real.rpow_nonneg (Nat.cast_nonneg p) _)
  have hreg := isRegularOfDegree_orthogonalityLoopedGraph p t ht
  have : Nonempty (NonzeroVec p t) := Fintype.card_pos_iff.mp (by
    rw [card_nonzeroVec]
    exact Nat.sub_pos_of_lt (one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.ne_of_gt ht)))
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (NonzeroVec p t)))
  let b : OrthonormalBasis (Fin (Fintype.card (NonzeroVec p t))) ℝ
      (EuclideanSpace ℝ (NonzeroVec p t)) :=
    G.isHermitian_adjMatrix_real.eigenvectorBasis.reindex e.symm
  have hb_mulVec : ∀ j : Fin (Fintype.card (NonzeroVec p t)),
      G.adjMatrix ℝ *ᵥ (b j).ofLp = G.adjEigenvalues j • (b j).ofLp := fun j ↦ by
    have heig_val : G.isHermitian_adjMatrix_real.eigenvalues (e j) = G.adjEigenvalues j := by
      simp [Matrix.IsHermitian.eigenvalues, e, LoopedGraph.adjEigenvalues_def]
    simpa [b, OrthonormalBasis.reindex_apply, heig_val] using
      G.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis (e j)
  let i₀ : Fin (Fintype.card (NonzeroVec p t)) := ⟨0, Fintype.card_pos⟩
  have hi_ne : i ≠ i₀ := fun h ↦ hi.ne' (congrArg Fin.val h)
  let s₀ : ℝ := ∑ u : NonzeroVec p t, b i₀ u
  let s₁ : ℝ := ∑ u : NonzeroVec p t, b i u
  have hnorm_sq : ∀ x : EuclideanSpace ℝ (NonzeroVec p t),
      x.ofLp ⬝ᵥ x.ofLp = inner ℝ x x := fun x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp
  have hinner_self : ∀ j : Fin (Fintype.card (NonzeroVec p t)), inner ℝ (b j) (b j) = 1 :=
    fun j ↦ by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
  by_cases hs₁ : s₁ = 0
  · let f : NonzeroVec p t → ℝ := (b i).ofLp
    have hf_sum : ∑ u : NonzeroVec p t, f u = 0 := hs₁
    have hf_dot : f ⬝ᵥ f = 1 := by
      rw [hnorm_sq (b i), hinner_self i]
    have hAf_dot : (G.adjMatrix ℝ *ᵥ f) ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) =
        G.adjEigenvalues i ^ 2 := by
      rw [hb_mulVec i, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hf_dot,
        mul_one, ← sq]
    have hbd := dotProduct_adjMatrix_mulVec_self_orthogonalityLoopedGraph_le p t ht hf_sum
    rw [hAf_dot, hf_dot, mul_one, ← sq_abs] at hbd
    exact le_of_sq_le_sq (by simpa only [sq] using hbd) hlam_nonneg
  · let fE : EuclideanSpace ℝ (NonzeroVec p t) := s₁ • b i₀ - s₀ • b i
    let f : NonzeroVec p t → ℝ := fE.ofLp
    have hf_sum : ∑ u : NonzeroVec p t, f u = 0 := by
      have hf_pt : ∀ u : NonzeroVec p t, f u = s₁ * b i₀ u - s₀ * b i u := fun _ ↦ rfl
      simp_rw [hf_pt, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change s₁ * s₀ - s₀ * s₁ = 0
      ring
    have h0i : inner ℝ (b i₀) (b i) = 0 := b.orthonormal.2 hi_ne.symm
    have hi0 : inner ℝ (b i) (b i₀) = 0 := b.orthonormal.2 hi_ne
    have hf_dot : f ⬝ᵥ f = s₁ ^ 2 + s₀ ^ 2 := by
      rw [hnorm_sq fE]
      simp only [fE, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, hinner_self i₀, hinner_self i, h0i, hi0]
      ring
    let AfE : EuclideanSpace ℝ (NonzeroVec p t) :=
      (s₁ * G.adjEigenvalues i₀) • b i₀ - (s₀ * G.adjEigenvalues i) • b i
    have hAf_eq : G.adjMatrix ℝ *ᵥ f = AfE.ofLp := by
      have hf_fun : f = s₁ • (b i₀).ofLp - s₀ • (b i).ofLp := rfl
      rw [hf_fun, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
        hb_mulVec i₀, hb_mulVec i, smul_smul, smul_smul]
      rfl
    have hAf_dot : (G.adjMatrix ℝ *ᵥ f) ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) =
        s₁ ^ 2 * G.adjEigenvalues i₀ ^ 2 + s₀ ^ 2 * G.adjEigenvalues i ^ 2 := by
      rw [hAf_eq, hnorm_sq AfE]
      simp only [AfE, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, hinner_self i₀, hinner_self i, h0i, hi0]
      ring
    have hev0 : G.adjEigenvalues i₀ = ((p ^ (t - 1) - 1 : ℕ) : ℝ) :=
      hreg.adjEigenvalues_zero_eq
    have hevi_sq : G.adjEigenvalues i ^ 2 ≤ G.adjEigenvalues i₀ ^ 2 := by
      rw [hev0, ← sq_abs (G.adjEigenvalues i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hreg.abs_adjEigenvalues_le i) 2
    have hlower : (s₁ ^ 2 + s₀ ^ 2) * G.adjEigenvalues i ^ 2 ≤
        (G.adjMatrix ℝ *ᵥ f) ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) := by
      rw [hAf_dot]
      have hmul : s₁ ^ 2 * G.adjEigenvalues i ^ 2 ≤ s₁ ^ 2 * G.adjEigenvalues i₀ ^ 2 :=
        mul_le_mul_of_nonneg_left hevi_sq (sq_nonneg _)
      linarith
    have hbd := dotProduct_adjMatrix_mulVec_self_orthogonalityLoopedGraph_le p t ht hf_sum
    rw [hf_dot] at hbd
    have hpos : 0 < s₁ ^ 2 + s₀ ^ 2 := by positivity
    have hsq : G.adjEigenvalues i ^ 2 ≤ lam ^ 2 := by
      have hcomb := hlower.trans hbd
      rw [mul_comm (s₁ ^ 2 + s₀ ^ 2) (G.adjEigenvalues i ^ 2)] at hcomb
      exact le_of_mul_le_mul_right hcomb hpos
    rw [← sq_abs] at hsq
    exact le_of_sq_le_sq (by simpa only [sq] using hsq) hlam_nonneg

/-- **Vinh's spectral bound**: for every prime `p` and `1 ≤ t`, the orthogonality looped graph
`orthogonalityLoopedGraph p t` is a `(p ^ t - 1, p ^ (t - 1) - 1, (p - 1) * p ^ (t / 2 - 1))`-graph.
-/
theorem isNdlGraph_orthogonalityLoopedGraph (p t : ℕ) [Fact p.Prime] (ht : 1 ≤ t) :
    (orthogonalityLoopedGraph p t).IsNdlGraph (p ^ t - 1) (p ^ (t - 1) - 1)
      ((p - 1 : ℝ) * (p : ℝ) ^ ((t : ℝ) / 2 - 1)) := by
  refine LoopedGraph.isNdlGraph_iff.mpr
    ⟨card_nonzeroVec p t, isRegularOfDegree_orthogonalityLoopedGraph p t ht, ?_,
      fun i hi ↦ abs_adjEigenvalues_orthogonalityLoopedGraph_le p t ht hi⟩
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  exact mul_nonneg (sub_nonneg.mpr hp1) (Real.rpow_nonneg (Nat.cast_nonneg p) _)

/-! ### 3. Mutually Non-Orthogonal Subsets over $\mathbb{F}_p$ -/

/-- If `p` is prime, `2 ≤ t`, and `C₁, C₂ ⊆ Fin t → ZMod p` satisfy `v₁ ⬝ᵥ v₂ ≠ 0` for all
`v₁ ∈ C₁` and `v₂ ∈ C₂`, then `C₁.card * C₂.card ≤ p ^ (t + 2)`. -/
theorem card_mul_card_le_of_forall_dotProduct_ne_zero (p t : ℕ) [Fact p.Prime] (ht : 2 ≤ t)
    (C₁ C₂ : Finset (Fin t → ZMod p)) (h : ∀ v₁ ∈ C₁, ∀ v₂ ∈ C₂, v₁ ⬝ᵥ v₂ ≠ 0) :
    C₁.card * C₂.card ≤ p ^ (t + 2) := by
  by_cases hC₁ : C₁ = ∅
  · rw [hC₁, Finset.card_empty, zero_mul]
    exact Nat.zero_le _
  by_cases hC₂ : C₂ = ∅
  · rw [hC₂, Finset.card_empty, mul_zero]
    exact Nat.zero_le _
  obtain ⟨v₂₀, hv₂₀⟩ := Finset.nonempty_iff_ne_empty.mpr hC₂
  obtain ⟨v₁₀, hv₁₀⟩ := Finset.nonempty_iff_ne_empty.mpr hC₁
  have h0_notMem₁ : (0 : Fin t → ZMod p) ∉ C₁ := fun h0 ↦
    h 0 h0 v₂₀ hv₂₀ (zero_dotProduct v₂₀)
  have h0_notMem₂ : (0 : Fin t → ZMod p) ∉ C₂ := fun h0 ↦
    h v₁₀ hv₁₀ 0 h0 (dotProduct_zero v₁₀)
  let C₁' : Finset (NonzeroVec p t) := C₁.subtype (· ≠ 0)
  let C₂' : Finset (NonzeroVec p t) := C₂.subtype (· ≠ 0)
  have hcard₁ : C₁'.card = C₁.card := by
    rw [Finset.card_subtype]
    exact congrArg Finset.card (Finset.filter_true_of_mem fun v hv h0 ↦ h0_notMem₁ (h0 ▸ hv))
  have hcard₂ : C₂'.card = C₂.card := by
    rw [Finset.card_subtype]
    exact congrArg Finset.card (Finset.filter_true_of_mem fun v hv h0 ↦ h0_notMem₂ (h0 ▸ hv))
  let G := orthogonalityLoopedGraph p t
  have hndl := isNdlGraph_orthogonalityLoopedGraph p t (by omega)
  have he0 : G.edgeCountBetween C₁' C₂' = 0 := by
    rw [G.edgeCountBetween_eq_zero_iff]
    intro x₁ hx₁ x₂ hx₂ hadj
    rw [Finset.mem_subtype] at hx₁ hx₂
    exact h x₁.1 hx₁ x₂.1 hx₂ hadj
  have hmix := looped_expander_mixing_lemma hndl C₁' C₂'
  rw [he0, Nat.cast_zero, zero_sub, abs_neg, hcard₁, hcard₂] at hmix
  let n : ℕ := p ^ t - 1
  let d : ℕ := p ^ (t - 1) - 1
  let lam : ℝ := (p - 1 : ℝ) * (p : ℝ) ^ ((t : ℝ) / 2 - 1)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hd_pos : 0 < d := Nat.sub_pos_of_lt (one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega))
  have hn_pos : 0 < n := Nat.sub_pos_of_lt (one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega))
  have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hnn : 0 ≤ ((d : ℝ) / (n : ℝ)) * (C₁.card : ℝ) * (C₂.card : ℝ) := by positivity
  rw [abs_of_nonneg hnn] at hmix
  have hM_pos : 0 < (C₁.card : ℝ) * (C₂.card : ℝ) := by
    have h1 : 0 < C₁.card := Finset.card_pos.mpr ⟨v₁₀, hv₁₀⟩
    have h2 : 0 < C₂.card := Finset.card_pos.mpr ⟨v₂₀, hv₂₀⟩
    positivity
  have hroot_pos : 0 < Real.sqrt ((C₁.card : ℝ) * (C₂.card : ℝ)) :=
    Real.sqrt_pos.mpr hM_pos
  have hM_sq : (C₁.card : ℝ) * (C₂.card : ℝ) =
      Real.sqrt ((C₁.card : ℝ) * (C₂.card : ℝ)) * Real.sqrt ((C₁.card : ℝ) * (C₂.card : ℝ)) :=
    (Real.mul_self_sqrt hM_pos.le).symm
  have hstep : ((d : ℝ) / (n : ℝ)) * Real.sqrt ((C₁.card : ℝ) * (C₂.card : ℝ)) ≤ lam := by
    refine le_of_mul_le_mul_right ?_ hroot_pos
    calc ((d : ℝ) / (n : ℝ)) * Real.sqrt ((C₁.card : ℝ) * (C₂.card : ℝ)) *
          Real.sqrt ((C₁.card : ℝ) * (C₂.card : ℝ))
        = ((d : ℝ) / (n : ℝ)) * (C₁.card : ℝ) * (C₂.card : ℝ) := by
          rw [mul_assoc, ← hM_sq, mul_assoc]
      _ ≤ lam * Real.sqrt ((C₁.card : ℝ) * (C₂.card : ℝ)) := hmix
  have hroot_le : Real.sqrt ((C₁.card : ℝ) * (C₂.card : ℝ)) ≤ (n : ℝ) * lam / (d : ℝ) := by
    rw [le_div_iff₀ hdR_pos]
    calc Real.sqrt ((C₁.card : ℝ) * (C₂.card : ℝ)) * (d : ℝ)
        = (((d : ℝ) / (n : ℝ)) * Real.sqrt ((C₁.card : ℝ) * (C₂.card : ℝ))) * (n : ℝ) := by
          rw [show ((d : ℝ) / (n : ℝ) * Real.sqrt ((C₁.card : ℝ) * (C₂.card : ℝ))) * (n : ℝ) =
              ((d : ℝ) / (n : ℝ) * (n : ℝ)) * Real.sqrt ((C₁.card : ℝ) * (C₂.card : ℝ)) by ring,
            div_mul_cancel₀ _ hnR_pos.ne', mul_comm]
      _ ≤ lam * (n : ℝ) := mul_le_mul_of_nonneg_right hstep hnR_pos.le
      _ = (n : ℝ) * lam := mul_comm _ _
  have hfrac_le : (n : ℝ) * ((p : ℝ) - 1) / (d : ℝ) ≤ (p : ℝ) ^ 2 := by
    have hn_eq : (n : ℝ) = (p : ℝ) ^ t - 1 := by
      have h1 : 1 ≤ p ^ t := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
      simp [n, Nat.cast_sub h1]
    have hd_eq : (d : ℝ) = (p : ℝ) ^ (t - 1) - 1 := by
      have h1 : 1 ≤ p ^ (t - 1) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
      simp [d, Nat.cast_sub h1]
    have hpow_le : (p : ℝ) ≤ (p : ℝ) ^ (t - 1) := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
      simpa only [pow_one] using pow_le_pow_right₀ hp1 (by omega : 1 ≤ t - 1)
    have hnum_le : (n : ℝ) ≤ ((p : ℝ) + 1) * (d : ℝ) := by
      rw [hn_eq, hd_eq]
      have hpow_t : (p : ℝ) ^ t = (p : ℝ) * (p : ℝ) ^ (t - 1) := by
        conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
      linarith
    have hpR2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hp1_nonneg : 0 ≤ (p : ℝ) - 1 := by linarith
    have hmul_le : (n : ℝ) * ((p : ℝ) - 1) ≤ ((p : ℝ) ^ 2 - 1) * (d : ℝ) := by
      calc (n : ℝ) * ((p : ℝ) - 1)
          ≤ (((p : ℝ) + 1) * (d : ℝ)) * ((p : ℝ) - 1) :=
            mul_le_mul_of_nonneg_right hnum_le hp1_nonneg
        _ = ((p : ℝ) ^ 2 - 1) * (d : ℝ) := by ring
    rw [div_le_iff₀ hdR_pos]
    exact hmul_le.trans (mul_le_mul_of_nonneg_right (by linarith) hdR_pos.le)
  have hlam_bound : (n : ℝ) * lam / (d : ℝ) ≤ (p : ℝ) ^ 2 * (p : ℝ) ^ ((t : ℝ) / 2 - 1) := by
    calc (n : ℝ) * lam / (d : ℝ)
        = ((n : ℝ) * ((p : ℝ) - 1) / (d : ℝ)) * (p : ℝ) ^ ((t : ℝ) / 2 - 1) := by
          dsimp only [lam]
          ring
      _ ≤ (p : ℝ) ^ 2 * (p : ℝ) ^ ((t : ℝ) / 2 - 1) :=
          mul_le_mul_of_nonneg_right hfrac_le (Real.rpow_nonneg hp_pos.le _)
  have hreal_bound : (C₁.card : ℝ) * (C₂.card : ℝ) ≤ (p : ℝ) ^ (t + 2) := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hroot_le.trans hlam_bound) 2
    rw [Real.sq_sqrt hM_pos.le, mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ ((t : ℝ) / 2 - 1)) 2,
      ← Real.rpow_mul hp_pos.le] at hsq
    have hexp : ((t : ℝ) / 2 - 1) * (2 : ℕ) = ((t - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub ht]
      push_cast
      ring
    rw [hexp, Real.rpow_natCast, ← pow_mul, ← pow_add,
      show 2 * 2 + (t - 2) = t + 2 by omega] at hsq
    exact hsq
  exact_mod_cast hreal_bound

end Papers.arxiv_2402_08274
