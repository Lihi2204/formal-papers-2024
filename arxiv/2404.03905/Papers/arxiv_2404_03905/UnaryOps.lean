module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najiya V K, Chithra A V, "$A_\alpha$-energy
   of graphs formed by some unary operations", arXiv:2404.03905,
   https://arxiv.org/abs/2404.03905. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Energy
public import PaperLib.Combinatorics.SpectralGraph.ConvexLaplacianSpec
public import PaperLib.Combinatorics.SpectralGraph.ProductMatrix
public import PaperLib.Combinatorics.SpectralGraph.VertexEnergy
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# $A_\alpha$-Energy and Unary Graph Operations

Nikiforov's $A_\alpha$-energy $\varepsilon_\alpha(G)$ and the nine unary operations in Najiya V K
and Chithra A V (`arXiv:2404.03905v1`): `middleGraph` ($M(G)$), `centralGraph` ($C(G)$),
`SimpleGraph.multiSplittingGraph` ($\mathrm{Spl}_m(G)$), `closedSplittingGraph` ($\Lambda(G)$),
`SimpleGraph.shadowGraph` ($D_m(G)$), `closedShadowGraph` ($D_2[G]$),
`extendedBipartiteDoubleGraph` ($\mathrm{Ebd}(G)$), `iteratedLineGraph` ($L^k(G)$), and
`mDuplicateGraph` ($D^m(G)$).

## Main declarations

- **$A_\alpha$-energy & spectra**: `convexAdjEnergy`, `convexAdjEnergy_def`,
  `convexAdjEnergy_nonneg`, `convexAdjEnergy_zero`, `Iso.convexAdjEnergy_eq`,
  `convexAdjEnergy_eq_sum_eigenvalues₀`, `convexAdjMatrix_sub_eq_smul_degMatrix_sub_adjMatrix`,
  `convexAdjMatrix_sub_eq_smul_lapMatrix`, `IsRegularOfDegree.convexAdjMatrix_eq`,
  `IsRegularOfDegree.convexAdjSpectrum_eq`, `IsRegularOfDegree.convexAdjEnergy_eq_abs`,
  `IsRegularOfDegree.convexAdjEnergy_eq`, `IsRegularOfDegree.convexAdjEnergy_eq_of_mem_Ico`,
  `convexAdjEnergy_top_abs`, `convexAdjEnergy_top`, `convexAdjEnergy_top_of_mem_Ico`.
- **Unary graph operations & matrix expansions**: `middleGraph`, `centralGraph`,
  `card_edgeFinset_multiSplittingGraph`, `adjMatrix_multiSplittingGraph`,
  `IsRegularOfDegree.degMatrix_multiSplittingGraph`,
  `IsRegularOfDegree.convexAdjMatrix_multiSplittingGraph`, `closedSplittingGraph`,
  `IsRegularOfDegree.shadowGraph`, `IsRegularOfDegree.doubleShadowGraph`,
  `card_edgeFinset_shadowGraph`, `degMatrix_shadowGraph`, `convexAdjMatrix_shadowGraph`,
  `IsRegularOfDegree.convexAdjMatrix_shadowGraph`, `closedShadowGraph`,
  `extendedBipartiteDoubleGraph`, `iteratedLinePair`, `IteratedLineVertex`, `iteratedLineGraph`,
  `iteratedLineDegree`, `mDuplicatePair`, `MDuplicateVertex`, `mDuplicateGraph`.

## Source correspondence & notes

Corresponds to `unary.tex` (Sections 1–2). See
`README.md#formalization-notes`.
-/

public section

open SimpleGraph
open scoped Matrix Kronecker Polynomial

namespace Papers.arxiv_2404_03905

/-! ### 1. $A_\alpha$-Energy, Regularity, and Complete Graphs -/

section ConvexAdjEnergy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **$A_\alpha$-energy** $\varepsilon_\alpha(G) = \sum_{i} |\lambda_i(A_\alpha(G)) -
\frac{2\alpha q}{p}|$ of a finite simple graph `G`. -/
@[expose] noncomputable def convexAdjEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) : ℝ :=
  ((G.convexAdjSpectrum α).map
    (fun μ ↦ |μ - 2 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)|)).sum

/-- Definitional expansion of `convexAdjEnergy`. -/
theorem convexAdjEnergy_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    convexAdjEnergy G α = ((G.convexAdjSpectrum α).map
      (fun μ ↦ |μ - 2 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)|)).sum := rfl

/-- The $A_\alpha$-energy of any finite simple graph is nonnegative. -/
theorem convexAdjEnergy_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    0 ≤ convexAdjEnergy G α :=
  Multiset.sum_nonneg fun _ hx ↦ by obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hx; exact abs_nonneg _

/-- Expressing `convexAdjEnergy G α` as an explicit finite sum over `eigenvalues₀`. -/
theorem convexAdjEnergy_eq_sum_eigenvalues₀ (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    convexAdjEnergy G α = ∑ i : Fin (Fintype.card V),
      |(G.isHermitian_convexAdjMatrix α).eigenvalues₀ i -
        2 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)| := by
  rw [convexAdjEnergy_def, convexAdjSpectrum_def, convexAdjCharpoly_def,
    (G.isHermitian_convexAdjMatrix α).roots_charpoly_eq_eigenvalues₀, Multiset.map_map]; rfl

/-- At `α = 0`, `convexAdjEnergy G 0` reduces to the classical adjacency energy `G.energy`. -/
@[simp] theorem convexAdjEnergy_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    convexAdjEnergy G 0 = G.energy := by
  rw [convexAdjEnergy_def, energy_def, convexAdjSpectrum_def, convexAdjCharpoly_def,
    convexAdjMatrix_zero, G.roots_charpoly_adjMatrix_real, Multiset.map_map]
  simp only [mul_zero, zero_mul, zero_div, sub_zero]; rfl

omit [DecidableEq V] in
private lemma iso_card_edgeFinset_eq {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.edgeFinset.card = H.edgeFinset.card := by
  classical
  rw [← G.card_edgeSet, ← H.card_edgeSet]
  refine Fintype.card_congr ⟨fun ⟨x, hx⟩ ↦ ⟨x.map e, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨y.map e.symm, ?_⟩,
    fun ⟨_, _⟩ ↦ Subtype.ext (by simp [Sym2.map_map]),
    fun ⟨_, _⟩ ↦ Subtype.ext (by simp [Sym2.map_map])⟩
  · induction x using Sym2.ind with | _ u v => simpa [mem_edgeSet, e.map_rel_iff] using hx
  · induction y using Sym2.ind with | _ u v => simpa [mem_edgeSet, e.symm.map_rel_iff] using hy

/-- Isomorphic finite simple graphs have equal $A_\alpha$-energy. -/
theorem Iso.convexAdjEnergy_eq {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (α : ℝ) :
    convexAdjEnergy G α = convexAdjEnergy H α := by
  rw [convexAdjEnergy_def, convexAdjEnergy_def, e.convexAdjSpectrum_eq α,
    Fintype.card_congr e.toEquiv, iso_card_edgeFinset_eq e]

/-- For an `r`-regular graph `G`, $A_\alpha(G) = (\alpha r) I + (1 - \alpha) A(G)$. -/
theorem IsRegularOfDegree.convexAdjMatrix_eq {R : Type*} [Ring R] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (α : R) :
    G.convexAdjMatrix α = (α * (r : R)) • (1 : Matrix V V R) + (1 - α) • G.adjMatrix R := by
  ext u v; by_cases huv : u = v <;> simp [huv, hreg _]

/-- Difference of two $A_\alpha$-matrices (`unary.tex:116`):
$A_\alpha(G) - A_\beta(G) = (\alpha - \beta)(D(G) - A(G))$ over any ring `R`. -/
theorem convexAdjMatrix_sub_eq_smul_degMatrix_sub_adjMatrix {R : Type*} [Ring R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α β : R) :
    G.convexAdjMatrix α - G.convexAdjMatrix β = (α - β) • (G.degMatrix R - G.adjMatrix R) := by
  ext u v
  by_cases huv : u = v
  · subst huv
    simp [SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, sub_mul]
  · by_cases hadj : G.Adj u v
    · simp [SimpleGraph.degMatrix, huv, hadj, SimpleGraph.adjMatrix_apply, sub_eq_add_neg]
      abel
    · simp [SimpleGraph.degMatrix, huv, hadj, SimpleGraph.adjMatrix_apply]

/-- Laplacian form of the $A_\alpha$-matrix difference identity (`unary.tex:116`):
$A_\alpha(G) - A_\beta(G) = (\alpha - \beta) L(G)$ over any ring `R`. -/
theorem convexAdjMatrix_sub_eq_smul_lapMatrix {R : Type*} [Ring R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α β : R) :
    G.convexAdjMatrix α - G.convexAdjMatrix β = (α - β) • G.lapMatrix R :=
  convexAdjMatrix_sub_eq_smul_degMatrix_sub_adjMatrix G α β

private lemma charpoly_affine_of_isHermitian {A : Matrix V V ℝ} (hA : A.IsHermitian) (a b : ℝ) :
    (a • (1 : Matrix V V ℝ) + b • A).charpoly =
      ∏ i : V, (Polynomial.X - Polynomial.C (a + b * hA.eigenvalues i)) := by
  let U := hA.eigenvectorUnitary
  have hdiag : a • (1 : Matrix V V ℝ) + b • A =
      Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal fun i ↦ a + b * hA.eigenvalues i) := by
    have h1 : (1 : Matrix V V ℝ) = Unitary.conjStarAlgAut ℝ _ U (1 : Matrix V V ℝ) := by simp
    conv_lhs => rw [hA.spectral_theorem, h1]; rw [← map_smul, ← map_smul, ← map_add]
    congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← mul_assoc]
  simp [Matrix.charpoly_diagonal]

/-- Unordered real $A_\alpha$-spectrum multiset of an `r`-regular finite simple graph `G`. -/
theorem IsRegularOfDegree.convexAdjSpectrum_eq {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (α : ℝ) : G.convexAdjSpectrum α =
      ((G.adjMatrix ℝ).charpoly.roots).map (fun μ ↦ α * (r : ℝ) + (1 - α) * μ) := by
  have hA := G.isHermitian_adjMatrix_real
  have hcp : G.convexAdjCharpoly α =
      ∏ i : V, (Polynomial.X - Polynomial.C (α * (r : ℝ) + (1 - α) * hA.eigenvalues i)) := by
    rw [convexAdjCharpoly_def, IsRegularOfDegree.convexAdjMatrix_eq hreg α]
    exact charpoly_affine_of_isHermitian hA (α * (r : ℝ)) (1 - α)
  have hroots : ((G.adjMatrix ℝ).charpoly).roots = Multiset.map hA.eigenvalues Finset.univ.val := by
    simpa [RCLike.ofReal_real_eq_id] using hA.roots_charpoly_eq_eigenvalues
  rw [convexAdjSpectrum_def, hcp, hroots, Multiset.map_map,
    show (∏ i : V, (Polynomial.X - Polynomial.C (α * (r : ℝ) + (1 - α) * hA.eigenvalues i))) =
      ((Finset.univ.val.map fun i : V ↦ α * (r : ℝ) + (1 - α) * hA.eigenvalues i).map fun s ↦
        Polynomial.X - Polynomial.C s).prod by rw [Multiset.map_map]; rfl,
    Polynomial.roots_multiset_prod_X_sub_C]; rfl

/-- For any `r`-regular graph `G` and `α : ℝ`, $\varepsilon_\alpha(G) = |1 - \alpha|\varepsilon(G)$.
-/
theorem IsRegularOfDegree.convexAdjEnergy_eq_abs {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (α : ℝ) : convexAdjEnergy G α = |1 - α| * G.energy := by
  rw [convexAdjEnergy_def, IsRegularOfDegree.convexAdjSpectrum_eq hreg α,
    G.roots_charpoly_adjMatrix_real, Multiset.map_map, Multiset.map_map, energy_def]
  change ∑ i : Fin (Fintype.card V), |(α * (r : ℝ) + (1 - α) * G.adjEigenvalues i) -
      2 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)| =
    |1 - α| * ∑ i : Fin (Fintype.card V), |G.adjEigenvalues i|
  by_cases hV : Fintype.card V = 0
  · simp [Finset.univ_eq_empty_iff.mpr (Fin.isEmpty_iff.mpr hV)]
  · have h2q : 2 * (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (r : ℝ) := by
      exact_mod_cast (by rw [← G.sum_degrees_eq_twice_card_edges]; simp [hreg.degree_eq] :
        2 * G.edgeFinset.card = Fintype.card V * r)
    have hshift : 2 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) = α * (r : ℝ) := by
      rw [mul_comm 2 α, mul_assoc α 2 _, h2q, mul_left_comm,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hV)]
    rw [hshift, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show α * (r : ℝ) + (1 - α) * G.adjEigenvalues i - α * (r : ℝ) =
      (1 - α) * G.adjEigenvalues i by ring, abs_mul]

/-- For an `r`-regular graph `G` and `α ≤ 1`, $\varepsilon_\alpha(G) = (1 - \alpha)\varepsilon(G)$.
-/
theorem IsRegularOfDegree.convexAdjEnergy_eq {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) {α : ℝ} (hα : α ≤ 1) :
    convexAdjEnergy G α = (1 - α) * G.energy := by
  rw [IsRegularOfDegree.convexAdjEnergy_eq_abs hreg α, abs_of_nonneg (sub_nonneg.mpr hα)]

/-- For an `r`-regular graph `G` and `α ∈ [0, 1)`,
$\varepsilon_\alpha(G) = (1 - \alpha)\varepsilon(G)$. -/
theorem IsRegularOfDegree.convexAdjEnergy_eq_of_mem_Ico {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    convexAdjEnergy G α = (1 - α) * G.energy := IsRegularOfDegree.convexAdjEnergy_eq hreg hα.2.le

private lemma energy_top [Nonempty V] :
    (⊤ : SimpleGraph V).energy = 2 * ((Fintype.card V : ℝ) - 1) := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  have hcast : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hcp : ((⊤ : SimpleGraph V).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C ((Fintype.card V : ℝ) - 1)) *
        (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ (Fintype.card V - 1) := by
    rw [charpoly_adjMatrix_top (V := V) ℝ,
      show ((Fintype.card V - 1 : ℕ) : ℝ[X]) = Polynomial.C ((Fintype.card V : ℝ) - 1) by
        rw [← hcast]; simp,
      show (Polynomial.X + 1 : ℝ[X]) = Polynomial.X - Polynomial.C (-1 : ℝ) by
        simp [sub_neg_eq_add]]
  rw [energy_def, show (∑ i : Fin (Fintype.card V), |(⊤ : SimpleGraph V).adjEigenvalues i|) =
      ((((⊤ : SimpleGraph V).adjMatrix ℝ).charpoly.roots).map abs).sum from by
      rw [(⊤ : SimpleGraph V).roots_charpoly_adjMatrix_real, Multiset.map_map]; rfl,
    hcp, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))),
    Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Multiset.nsmul_singleton, Multiset.map_add, Multiset.map_singleton, Multiset.map_replicate,
    Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_replicate, nsmul_eq_mul, hcast,
    abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)), abs_neg, abs_one, mul_one, two_mul]

/-- For nonempty `V` and any `α : ℝ`, $\varepsilon_\alpha(K_V) = 2 |1 - \alpha| (|V| - 1)$. -/
theorem convexAdjEnergy_top_abs [Nonempty V] (α : ℝ) :
    convexAdjEnergy (⊤ : SimpleGraph V) α = 2 * |1 - α| * ((Fintype.card V : ℝ) - 1) := by
  rw [IsRegularOfDegree.convexAdjEnergy_eq_abs (IsRegularOfDegree.top (V := V)) α, energy_top]; ring

/-- For nonempty `V` and `α ≤ 1`, $\varepsilon_\alpha(K_V) = 2 (1 - \alpha) (|V| - 1)$. -/
theorem convexAdjEnergy_top [Nonempty V] {α : ℝ} (hα : α ≤ 1) :
    convexAdjEnergy (⊤ : SimpleGraph V) α = 2 * (1 - α) * ((Fintype.card V : ℝ) - 1) := by
  rw [convexAdjEnergy_top_abs α, abs_of_nonneg (sub_nonneg.mpr hα)]

/-- For nonempty `V` and `α ∈ [0, 1)`, $\varepsilon_\alpha(K_V) = 2 (1 - \alpha) (|V| - 1)$. -/
theorem convexAdjEnergy_top_of_mem_Ico [Nonempty V] {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    convexAdjEnergy (⊤ : SimpleGraph V) α = 2 * (1 - α) * ((Fintype.card V : ℝ) - 1) :=
  convexAdjEnergy_top hα.2.le

end ConvexAdjEnergy

/-! ### 2. Shared Helpers for Unary Operations -/

section SharedHelpers

/-- Decidability of adjacency in the line graph `G.lineGraph` when `[DecidableEq V]`. -/
scoped instance instDecidableRelLineGraphAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    DecidableRel G.lineGraph.Adj := fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↦
  let hdec : Decidable (∃ v : V, v ∈ e₁ ∧ v ∈ e₂) :=
    Sym2.recOnSubsingleton e₁ fun a b ↦ decidable_of_iff (a ∈ e₂ ∨ b ∈ e₂)
      ⟨Or.rec (fun ha ↦ ⟨a, Sym2.mem_mk_left a b, ha⟩) (fun hb ↦ ⟨b, Sym2.mem_mk_right a b, hb⟩),
       fun ⟨v, hv₁, hv₂⟩ ↦ (Sym2.mem_iff.mp hv₁).imp
         (fun (h : v = a) ↦ h ▸ hv₂) (fun (h : v = b) ↦ h ▸ hv₂)⟩
  let _ := hdec
  decidable_of_iff ((⟨e₁, he₁⟩ : G.edgeSet) ≠ ⟨e₂, he₂⟩ ∧ ∃ v : V, v ∈ e₁ ∧ v ∈ e₂)
    lineGraph_adj_iff_exists.symm

private lemma degree_sum_inl_eq {V W : Type*} [Fintype V] [Fintype W] (H : SimpleGraph (V ⊕ W))
    [DecidableRel H.Adj] (u : V) (s₁ : Finset V) (s₂ : Finset W)
    (h₁ : ∀ v, v ∈ s₁ ↔ H.Adj (.inl u) (.inl v)) (h₂ : ∀ w, w ∈ s₂ ↔ H.Adj (.inl u) (.inr w)) :
    H.degree (.inl u) = s₁.card + s₂.card := by
  classical
  rw [← card_neighborFinset_eq_degree,
    show H.neighborFinset (.inl u) = s₁.disjSum s₂ from by ext (v | w) <;> simp [h₁, h₂],
    Finset.card_disjSum]

private lemma degree_sum_inr_eq {V W : Type*} [Fintype V] [Fintype W] (H : SimpleGraph (V ⊕ W))
    [DecidableRel H.Adj] (w : W) (s₁ : Finset V) (s₂ : Finset W)
    (h₁ : ∀ v, v ∈ s₁ ↔ H.Adj (.inr w) (.inl v)) (h₂ : ∀ z, z ∈ s₂ ↔ H.Adj (.inr w) (.inr z)) :
    H.degree (.inr w) = s₁.card + s₂.card := by
  classical
  rw [← card_neighborFinset_eq_degree,
    show H.neighborFinset (.inr w) = s₁.disjSum s₂ from by ext (v | z) <;> simp [h₁, h₂],
    Finset.card_disjSum]

private lemma card_incidentEdges_eq_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (Finset.univ.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)).card = G.degree v := by
  rw [← card_neighborFinset_eq_degree, eq_comm]
  refine Finset.card_bij
    (fun u hu ↦ ⟨s(v, u), G.mem_edgeSet.mpr ((G.mem_neighborFinset v u).mp hu)⟩)
    (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left v u⟩)
    (fun _ _ _ _ h ↦ Sym2.congr_right.mp (Subtype.mk.inj h)) (fun ⟨e₀, he₀⟩ he ↦ ?_)
  rcases Sym2.exists.mp ⟨e₀, rfl⟩ with ⟨a, b, rfl⟩
  have hab : G.Adj a b := G.mem_edgeSet.mp he₀
  rcases Sym2.mem_iff.mp (Finset.mem_filter.mp he).2 with rfl | rfl
  · exact ⟨b, (G.mem_neighborFinset v b).mpr hab, rfl⟩
  · exact ⟨a, (G.mem_neighborFinset v a).mpr hab.symm, Subtype.ext Sym2.eq_swap⟩

private lemma degMatrix_sum_eq_fromBlocks {V W R : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [Semiring R] (H : SimpleGraph (V ⊕ W)) [DecidableRel H.Adj]
    (D₁ : Matrix V V R) (D₂ : Matrix W W R)
    (hD₁ : ∀ u, D₁ u u = (H.degree (.inl u) : R)) (hD₁₀ : ∀ u₁ u₂, u₁ ≠ u₂ → D₁ u₁ u₂ = 0)
    (hD₂ : ∀ w, D₂ w w = (H.degree (.inr w) : R)) (hD₂₀ : ∀ w₁ w₂, w₁ ≠ w₂ → D₂ w₁ w₂ = 0) :
    H.degMatrix R = Matrix.fromBlocks D₁ 0 0 D₂ := by
  ext (u₁ | w₁) (u₂ | w₂)
  · by_cases hu : u₁ = u₂ <;> simp [degMatrix, hu, hD₁, hD₁₀]
  · simp [degMatrix]
  · simp [degMatrix]
  · by_cases hw : w₁ = w₂ <;> simp [degMatrix, hw, hD₂, hD₂₀]

private lemma convexAdjMatrix_sum_fromBlocks {V W R : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [Ring R] (H : SimpleGraph (V ⊕ W)) [DecidableRel H.Adj]
    (α : R) (D₁ : Matrix V V R) (D₂ : Matrix W W R)
    (A₁₁ : Matrix V V R) (A₁₂ : Matrix V W R) (A₂₁ : Matrix W V R) (A₂₂ : Matrix W W R)
    (hD : H.degMatrix R = Matrix.fromBlocks D₁ 0 0 D₂)
    (hA : H.adjMatrix R = Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) :
    H.convexAdjMatrix α = Matrix.fromBlocks (α • D₁ + (1 - α) • A₁₁) ((1 - α) • A₁₂)
      ((1 - α) • A₂₁) (α • D₂ + (1 - α) • A₂₂) := by
  rw [convexAdjMatrix_def, hD, hA]; ext (u₁ | w₁) (u₂ | w₂) <;> simp

private lemma adjMatrix_sum_inc {V R : Type*} [DecidableEq V] [Semiring R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph (V ⊕ G.edgeSet)) [DecidableRel H.Adj]
    (A₁₁ : Matrix V V R) (A₂₂ : Matrix G.edgeSet G.edgeSet R)
    (h11 : ∀ u v, A₁₁ u v = if H.Adj (.inl u) (.inl v) then 1 else 0)
    (h12 : ∀ (u : V) (e : G.edgeSet), H.Adj (.inl u) (.inr e) ↔ u ∈ (e : Sym2 V))
    (h21 : ∀ (e : G.edgeSet) (u : V), H.Adj (.inr e) (.inl u) ↔ u ∈ (e : Sym2 V))
    (h22 : ∀ e₁ e₂, A₂₂ e₁ e₂ = if H.Adj (.inr e₁) (.inr e₂) then 1 else 0) :
    H.adjMatrix R = Matrix.fromBlocks A₁₁ ((G.incMatrix R).submatrix id Subtype.val)
      ((G.incMatrix R).submatrix id Subtype.val)ᵀ A₂₂ := by
  ext (u | e₁) (v | e₂)
  · simp [adjMatrix_apply, h11]
  · simp only [Matrix.fromBlocks_apply₁₂, adjMatrix_apply, Matrix.submatrix_apply, id_eq,
      G.incMatrix_apply']
    congr 1; exact propext ((h12 u e₂).trans ⟨fun hv ↦ ⟨e₂.2, hv⟩, And.right⟩)
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, adjMatrix_apply,
      Matrix.submatrix_apply, id_eq, G.incMatrix_apply']
    congr 1; exact propext ((h21 e₁ v).trans ⟨fun hv ↦ ⟨e₁.2, hv⟩, And.right⟩)
  · simp [adjMatrix_apply, h22]

private lemma degree_congr {W : Type*} [Fintype W] {H₁ H₂ : SimpleGraph W}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (h : H₁ = H₂) (x : W) :
    H₁.degree x = H₂.degree x := by subst h; congr 1; exact Subsingleton.elim _ _

private lemma degree_congr_fintype {W : Type*} (H : SimpleGraph W) (x : W)
    {F₁ F₂ : Fintype (H.neighborSet x)} :
    @SimpleGraph.degree W H x F₁ = @SimpleGraph.degree W H x F₂ := by
  obtain rfl := Subsingleton.elim F₁ F₂; rfl

private lemma card_edgeFinset_congr {W : Type*} [Fintype W] {H₁ H₂ : SimpleGraph W}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (h : H₁ = H₂) :
    H₁.edgeFinset.card = H₂.edgeFinset.card := by subst h; congr 2; exact Subsingleton.elim _ _

private lemma adjMatrix_congr {W R : Type*} [Semiring R] {H₁ H₂ : SimpleGraph W}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (h : H₁ = H₂) :
    H₁.adjMatrix R = H₂.adjMatrix R := by subst h; congr 1

private lemma degMatrix_congr {W R : Type*} [Fintype W] [DecidableEq W] [Semiring R]
    {H₁ H₂ : SimpleGraph W} [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (h : H₁ = H₂) :
    H₁.degMatrix R = H₂.degMatrix R := by subst h; congr 1

private lemma convexAdjMatrix_congr {W R : Type*} [Fintype W] [DecidableEq W] [Ring R]
    {H₁ H₂ : SimpleGraph W} [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (h : H₁ = H₂) (α : R) :
    H₁.convexAdjMatrix α = H₂.convexAdjMatrix α := by
  rw [convexAdjMatrix_def, convexAdjMatrix_def, degMatrix_congr h, adjMatrix_congr h]

private lemma degMatrix_eq_smul_one {V R : Type*} [Fintype V] [DecidableEq V] [Semiring R]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    G.degMatrix R = (r : R) • (1 : Matrix V V R) := by
  ext u v; by_cases huv : u = v <;> simp [degMatrix, huv, hreg _]

private def sumSelfLoopGraph {V : Type*} (G : SimpleGraph V) (bL bR : Bool) :
    SimpleGraph (V ⊕ V) where
  Adj
    | .inl u, .inl v => bL = true ∧ G.Adj u v | .inl u, .inr v => u = v ∨ G.Adj u v
    | .inr u, .inl v => u = v ∨ G.Adj u v | .inr u, .inr v => bR = true ∧ G.Adj u v
  symm.symm
    | .inl _, .inl _ => And.imp_right G.adj_symm | .inl _, .inr _ => Or.imp Eq.symm G.adj_symm
    | .inr _, .inl _ => Or.imp Eq.symm G.adj_symm | .inr _, .inr _ => And.imp_right G.adj_symm
  loopless.irrefl
    | .inl u => fun ⟨_, h⟩ ↦ G.loopless.irrefl u h | .inr u => fun ⟨_, h⟩ ↦ G.loopless.irrefl u h

private instance instDecidableRelSumSelfLoopGraphAdj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (bL bR : Bool) :
    DecidableRel (sumSelfLoopGraph G bL bR).Adj
  | .inl u, .inl v => inferInstanceAs (Decidable (bL = true ∧ G.Adj u v))
  | .inl u, .inr v => inferInstanceAs (Decidable (u = v ∨ G.Adj u v))
  | .inr u, .inl v => inferInstanceAs (Decidable (u = v ∨ G.Adj u v))
  | .inr u, .inr v => inferInstanceAs (Decidable (bR = true ∧ G.Adj u v))

private lemma degree_sumSelfLoopGraph_inl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (bL bR : Bool) (u : V) :
    (sumSelfLoopGraph G bL bR).degree (.inl u) =
      (if bL then 2 * G.degree u + 1 else G.degree u + 1) := by
  cases bL
  · rw [degree_sum_inl_eq (sumSelfLoopGraph G false bR) u ∅ (insert u (G.neighborFinset u))
      (fun _ ↦ by simp [sumSelfLoopGraph]) (fun _ ↦ by simp [sumSelfLoopGraph, eq_comm]),
      Finset.card_empty, zero_add, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u),
      card_neighborFinset_eq_degree]; rfl
  · rw [degree_sum_inl_eq (sumSelfLoopGraph G true bR) u (G.neighborFinset u)
      (insert u (G.neighborFinset u)) (fun _ ↦ by simp [sumSelfLoopGraph])
      (fun _ ↦ by simp [sumSelfLoopGraph, eq_comm]),
      Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u),
      card_neighborFinset_eq_degree]; simp; ring

private lemma degree_sumSelfLoopGraph_inr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (bL bR : Bool) (u : V) :
    (sumSelfLoopGraph G bL bR).degree (.inr u) =
      (if bR then 2 * G.degree u + 1 else G.degree u + 1) := by
  let e : sumSelfLoopGraph G bL bR ≃g sumSelfLoopGraph G bR bL :=
    { toEquiv := Equiv.sumComm V V
      map_rel_iff' := by rintro (x | x) (y | y) <;> simp [sumSelfLoopGraph] }
  have h : e (.inr u) = .inl u := rfl
  rw [← e.degree_eq (.inr u), h]
  exact degree_sumSelfLoopGraph_inl G bR bL u

private lemma card_edgeFinset_sumSelfLoopGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (bL bR : Bool) :
    (sumSelfLoopGraph G bL bR).edgeFinset.card =
      ((if bL then 2 else 1) + (if bR then 2 else 1)) * G.edgeFinset.card + Fintype.card V := by
  have h2 := (sumSelfLoopGraph G bL bR).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at h2
  simp_rw [degree_sumSelfLoopGraph_inl, degree_sumSelfLoopGraph_inr] at h2
  cases bL <;> cases bR <;> · simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    G.sum_degrees_eq_twice_card_edges] at h2 ⊢; omega

private lemma adjMatrix_sumSelfLoopGraph {V R : Type*} [DecidableEq V] [Semiring R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (bL bR : Bool) :
    (sumSelfLoopGraph G bL bR).adjMatrix R = Matrix.fromBlocks
      (if bL then G.adjMatrix R else 0) (G.adjMatrix R + 1) (G.adjMatrix R + 1)
      (if bR then G.adjMatrix R else 0) := by
  have hadd : ∀ u v : V, (G.adjMatrix R + 1) u v = if u = v ∨ G.Adj u v then 1 else 0 :=
    fun u v ↦ by by_cases huv : u = v <;> simp [adjMatrix_apply, huv]
  ext (u | u) (v | v)
  · rw [Matrix.fromBlocks_apply₁₁, adjMatrix_apply]
    cases bL <;> simp [sumSelfLoopGraph, adjMatrix_apply]
  · rw [Matrix.fromBlocks_apply₁₂, adjMatrix_apply, hadd]; simp [sumSelfLoopGraph]; congr 1
  · rw [Matrix.fromBlocks_apply₂₁, adjMatrix_apply, hadd]; simp [sumSelfLoopGraph]; congr 1
  · rw [Matrix.fromBlocks_apply₂₂, adjMatrix_apply]
    cases bR <;> simp [sumSelfLoopGraph, adjMatrix_apply]

private lemma degMatrix_sumSelfLoopGraph {V R : Type*} [Fintype V] [DecidableEq V] [Semiring R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (bL bR : Bool) :
    (sumSelfLoopGraph G bL bR).degMatrix R = Matrix.fromBlocks
      ((if bL then (2 : R) • G.degMatrix R + 1 else G.degMatrix R + 1)) 0 0
      ((if bR then (2 : R) • G.degMatrix R + 1 else G.degMatrix R + 1)) := by
  refine degMatrix_sum_eq_fromBlocks (sumSelfLoopGraph G bL bR) _ _
    (fun u ↦ by cases bL <;> simp [degMatrix, degree_sumSelfLoopGraph_inl])
    (fun _ _ h ↦ by cases bL <;> simp [degMatrix, h])
    (fun u ↦ by cases bR <;> simp [degMatrix, degree_sumSelfLoopGraph_inr])
    (fun _ _ h ↦ by cases bR <;> simp [degMatrix, h])

private lemma convexAdjMatrix_sumSelfLoopGraph {V R : Type*} [Fintype V] [DecidableEq V] [Ring R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (bL bR : Bool) (α : R) :
    (sumSelfLoopGraph G bL bR).convexAdjMatrix α = Matrix.fromBlocks
      (α • (if bL then (2 : R) • G.degMatrix R + 1 else G.degMatrix R + 1) +
        (1 - α) • (if bL then G.adjMatrix R else 0))
      ((1 - α) • (G.adjMatrix R + 1)) ((1 - α) • (G.adjMatrix R + 1))
      (α • (if bR then (2 : R) • G.degMatrix R + 1 else G.degMatrix R + 1) +
        (1 - α) • (if bR then G.adjMatrix R else 0)) :=
  convexAdjMatrix_sum_fromBlocks (sumSelfLoopGraph G bL bR) α _ _ _ _ _ _
    (degMatrix_sumSelfLoopGraph G bL bR) (adjMatrix_sumSelfLoopGraph G bL bR)

private lemma regular_diag_block {V R : Type*} [DecidableEq V] [Ring R] (α c : R) (r : ℕ) :
    α • (c • ((r : R) • (1 : Matrix V V R)) + 1) =
      (α * (c * (r : R) + 1)) • (1 : Matrix V V R) := by
  ext u v; by_cases huv : u = v <;> simp [huv, mul_add]

private def incidentOtherEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Finset G.edgeSet :=
  ((G.neighborFinset x).erase y).attach.map
    ⟨fun z ↦ ⟨s(x, z.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset x z.1).mp
      (Finset.mem_erase.mp z.2).2)⟩,
     fun _ _ hz ↦ Subtype.ext (Sym2.congr_right.mp (Subtype.mk.inj hz))⟩

private lemma mem_incidentOtherEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) (e : G.edgeSet) :
    e ∈ incidentOtherEdges G x y ↔ ∃ z, z ≠ y ∧ G.Adj x z ∧ (e : Sym2 V) = s(x, z) := by
  simp only [incidentOtherEdges, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_erase, G.mem_neighborFinset]
  exact ⟨fun ⟨z, ⟨hz₁, hz₂⟩, h⟩ ↦ ⟨z, hz₁, hz₂, congrArg Subtype.val h.symm⟩,
    fun ⟨z, hz₁, hz₂, h⟩ ↦ ⟨z, ⟨hz₁, hz₂⟩, Subtype.ext h.symm⟩⟩

private lemma degree_lineGraph_mk {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} (h : s(x, y) ∈ G.edgeSet) :
    G.lineGraph.degree ⟨s(x, y), h⟩ = G.degree x + G.degree y - 2 := by
  have hxy : G.Adj x y := G.mem_edgeSet.mp h
  let e : G.edgeSet := ⟨s(x, y), h⟩
  have hnb : G.lineGraph.neighborFinset e =
      incidentOtherEdges G x y ∪ incidentOtherEdges G y x := by
    ext ⟨e₀', he₀'⟩; rcases Sym2.exists.mp ⟨e₀', rfl⟩ with ⟨a, b, rfl⟩
    have hab : G.Adj a b := G.mem_edgeSet.mp he₀'
    simp only [mem_neighborFinset, lineGraph_adj_iff_exists, ne_eq, Finset.mem_union,
      mem_incidentOtherEdges, Subtype.mk.injEq, e]
    clear he₀'
    refine ⟨?_, ?_⟩
    · rintro ⟨hne_e, w, hw₁, hw₂⟩
      rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hw₂ with hwa | hwb
      · subst a; exact Or.inl ⟨b, fun hby ↦ hne_e (hby ▸ rfl), hab, rfl⟩
      · subst b; exact Or.inl ⟨a, fun hay ↦ hne_e (hay ▸ Sym2.eq_swap), hab.symm, Sym2.eq_swap⟩
      · subst a; exact Or.inr ⟨b, fun hbx ↦ hne_e (hbx ▸ Sym2.eq_swap), hab, rfl⟩
      · subst b; exact Or.inr ⟨a, fun hax ↦ hne_e (hax ▸ rfl), hab.symm, Sym2.eq_swap⟩
    · rintro (⟨z, hzy, _, hz⟩ | ⟨z, hzx, _, hz⟩)
      · rcases Sym2.eq_iff.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · subst a; subst b; exact ⟨fun hEq ↦ hzy (Sym2.congr_right.mp hEq).symm, x,
            Sym2.mem_mk_left x y, Sym2.mem_mk_left x z⟩
        · subst b; subst a
          exact ⟨fun hEq ↦ hzy (Sym2.congr_right.mp (hEq.trans Sym2.eq_swap)).symm,
            x, Sym2.mem_mk_left x y, Sym2.mem_mk_right z x⟩
      · rcases Sym2.eq_iff.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · subst a; subst b
          exact ⟨fun hEq ↦ hzx (Sym2.congr_right.mp (Sym2.eq_swap.trans hEq)).symm,
            y, Sym2.mem_mk_right x y, Sym2.mem_mk_left y z⟩
        · subst b; subst a; exact ⟨fun hEq ↦ hzx
            (Sym2.congr_right.mp (Sym2.eq_swap.trans (hEq.trans Sym2.eq_swap))).symm, y,
            Sym2.mem_mk_right x y, Sym2.mem_mk_right z y⟩
  have hdisj : Disjoint (incidentOtherEdges G x y) (incidentOtherEdges G y x) := by
    rw [Finset.disjoint_left]; rintro e' he₁ he₂
    rw [mem_incidentOtherEdges] at he₁ he₂
    obtain ⟨a, _, _, ha⟩ := he₁; obtain ⟨b, hbx, _, hb⟩ := he₂
    rcases Sym2.eq_iff.mp (ha.symm.trans hb) with ⟨hxy', _⟩ | ⟨hxb', _⟩
    · exact G.ne_of_adj hxy hxy'
    · exact hbx hxb'.symm
  have hdx : 1 ≤ G.degree x := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨y, (G.mem_neighborFinset x y).mpr hxy⟩
  have hdy : 1 ≤ G.degree y := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨x, (G.mem_neighborFinset y x).mpr hxy.symm⟩
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_union_of_disjoint hdisj]
  simp only [incidentOtherEdges, Finset.card_map, Finset.card_attach,
    Finset.card_erase_of_mem ((G.mem_neighborFinset x y).mpr hxy),
    Finset.card_erase_of_mem ((G.mem_neighborFinset y x).mpr hxy.symm),
    card_neighborFinset_eq_degree]
  omega

end SharedHelpers

/-! ### 4. Middle Graph $M(G)$ -/

section MiddleGraph

/-- The **middle graph** $M(G)$ of a simple graph `G : SimpleGraph V` on `V ⊕ G.edgeSet`. -/
@[expose] def middleGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ G.edgeSet) where
  Adj
    | .inl _, .inl _ => False | .inl u, .inr e => u ∈ (e : Sym2 V)
    | .inr e, .inl u => u ∈ (e : Sym2 V) | .inr e₁, .inr e₂ => G.lineGraph.Adj e₁ e₂
  symm.symm
    | .inl _, .inl _ => id | .inl _, .inr _ => id
    | .inr _, .inl _ => id | .inr _, .inr _ => G.lineGraph.adj_symm
  loopless.irrefl | .inl _ => id | .inr e => G.lineGraph.loopless.irrefl e

lemma middleGraph_def {V : Type*} (G : SimpleGraph V) : (middleGraph G).Adj = fun x y ↦
    match x, y with
    | .inl _, .inl _ => False | .inl u, .inr e => u ∈ (e : Sym2 V)
    | .inr e, .inl u => u ∈ (e : Sym2 V) | .inr e₁, .inr e₂ => G.lineGraph.Adj e₁ e₂ := rfl

instance instDecidableRelMiddleGraphAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    DecidableRel (middleGraph G).Adj
  | .inl _, .inl _ => isFalse id | .inl u, .inr e => inferInstanceAs (Decidable (u ∈ (e : Sym2 V)))
  | .inr e, .inl u => inferInstanceAs (Decidable (u ∈ (e : Sym2 V)))
  | .inr e₁, .inr e₂ => inferInstanceAs (Decidable (G.lineGraph.Adj e₁ e₂))

@[simp, grind =] theorem middleGraph_adj_inl_inl {V : Type*} (G : SimpleGraph V) (u v : V) :
    (middleGraph G).Adj (.inl u) (.inl v) ↔ False := Iff.rfl
@[simp, grind =] theorem middleGraph_adj_inl_inr {V : Type*} (G : SimpleGraph V) (u : V)
    (e : G.edgeSet) : (middleGraph G).Adj (.inl u) (.inr e) ↔ u ∈ (e : Sym2 V) := Iff.rfl
@[simp, grind =] theorem middleGraph_adj_inr_inl {V : Type*} (G : SimpleGraph V) (e : G.edgeSet)
    (u : V) : (middleGraph G).Adj (.inr e) (.inl u) ↔ u ∈ (e : Sym2 V) := Iff.rfl
@[simp, grind =] theorem middleGraph_adj_inr_inr {V : Type*} (G : SimpleGraph V)
    (e₁ e₂ : G.edgeSet) : (middleGraph G).Adj (.inr e₁) (.inr e₂) ↔ G.lineGraph.Adj e₁ e₂ := Iff.rfl

/-- Every original vertex `.inl v` in `middleGraph G` has degree `G.degree v`. -/
theorem degree_middleGraph_inl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : (middleGraph G).degree (.inl v) = G.degree v := by
  rw [degree_sum_inl_eq (middleGraph G) v ∅
    (Finset.univ.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V))
    (fun _ ↦ by simp) (fun _ ↦ by simp), Finset.card_empty, zero_add, card_incidentEdges_eq_degree]

/-- Every edge-vertex `.inr ⟨s(u, v), h⟩` in `middleGraph G` has degree `G.degree u + G.degree v`.
-/
theorem degree_middleGraph_inr_mk {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (h : s(u, v) ∈ G.edgeSet) :
    (middleGraph G).degree (.inr ⟨s(u, v), h⟩) = G.degree u + G.degree v := by
  have huv : G.Adj u v := G.mem_edgeSet.mp h
  let e : G.edgeSet := ⟨s(u, v), h⟩
  rw [degree_sum_inr_eq (middleGraph G) e {u, v} (G.lineGraph.neighborFinset e)
    (fun w ↦ by simp [e, Sym2.mem_iff]) (fun _ ↦ by simp [e]),
    Finset.card_pair (G.ne_of_adj huv), card_neighborFinset_eq_degree, degree_lineGraph_mk G h]
  have hdu : 1 ≤ G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
  have hdv : 1 ≤ G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv.symm⟩
  omega

/-- If `G` is `r`-regular, every edge-vertex `.inr e` in `middleGraph G` has degree `2 * r`. -/
theorem IsRegularOfDegree.degree_middleGraph_inr {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (e : G.edgeSet) : (middleGraph G).degree (.inr e) = 2 * r := by
  rcases e with ⟨e₀, he₀⟩; revert he₀; refine Sym2.ind (fun u v he₀ ↦ ?_) e₀
  rw [degree_middleGraph_inr_mk G he₀, hreg u, hreg v, two_mul]

/-- Over `R`, `middleGraph G` has adjacency matrix
$\begin{bmatrix} 0 & R(G) \\ R(G)^T & A(L(G)) \end{bmatrix}$. -/
theorem adjMatrix_middleGraph {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Type*) [Semiring R] : (middleGraph G).adjMatrix R =
      Matrix.fromBlocks 0 ((G.incMatrix R).submatrix id Subtype.val)
        ((G.incMatrix R).submatrix id Subtype.val)ᵀ (G.lineGraph.adjMatrix R) :=
  adjMatrix_sum_inc G (middleGraph G) 0 (G.lineGraph.adjMatrix R)
    (fun _ _ ↦ by simp) (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)
    (fun _ _ ↦ by simp [adjMatrix_apply])

/-- Over `R`, if `G` is `r`-regular, `middleGraph G` has degree matrix
$\mathrm{diag}(r I_V, 2 r I_{E(G)})$. -/
theorem IsRegularOfDegree.degMatrix_middleGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (R : Type*)
    [Semiring R] : (middleGraph G).degMatrix R = Matrix.fromBlocks
      ((r : R) • (1 : Matrix V V R)) 0 0 ((2 * (r : R)) • (1 : Matrix G.edgeSet G.edgeSet R)) :=
  degMatrix_sum_eq_fromBlocks (middleGraph G) _ _
    (fun u ↦ by simp [degree_middleGraph_inl, hreg u]) (fun _ _ h ↦ by simp [h])
    (fun e ↦ by simp [IsRegularOfDegree.degree_middleGraph_inr hreg e]) (fun _ _ h ↦ by simp [h])

/-- Over `R`, if `G` is `r`-regular, the $A_\alpha$-matrix of `middleGraph G` in block form. -/
theorem IsRegularOfDegree.convexAdjMatrix_middleGraph {V R : Type*} [Fintype V] [DecidableEq V]
    [Ring R] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (α : R) : (middleGraph G).convexAdjMatrix α = Matrix.fromBlocks
      ((α * (r : R)) • (1 : Matrix V V R)) ((1 - α) • (G.incMatrix R).submatrix id Subtype.val)
      ((1 - α) • ((G.incMatrix R).submatrix id Subtype.val)ᵀ)
      ((2 * α * (r : R)) • (1 : Matrix G.edgeSet G.edgeSet R) +
        (1 - α) • G.lineGraph.adjMatrix R) := by
  rw [convexAdjMatrix_sum_fromBlocks (middleGraph G) α _ _ _ _ _ _
    (IsRegularOfDegree.degMatrix_middleGraph hreg R) (adjMatrix_middleGraph G R)]
  have h2 : α * (2 : R) = 2 * α := by
    rw [← one_add_one_eq_two, mul_add, add_mul, mul_one, one_mul]
  simp only [smul_zero, add_zero, smul_smul, ← mul_assoc, h2]

end MiddleGraph

/-! ### 5. Central Graph $C(G)$ -/

section CentralGraph

/-- The **central graph** $C(G)$ of a simple graph `G : SimpleGraph V` on `V ⊕ G.edgeSet`. -/
@[expose] def centralGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ G.edgeSet) where
  Adj
    | .inl u, .inl v => u ≠ v ∧ ¬ G.Adj u v | .inl u, .inr e => u ∈ (e : Sym2 V)
    | .inr e, .inl u => u ∈ (e : Sym2 V) | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _ => fun ⟨hne, hn⟩ ↦ ⟨hne.symm, fun hadj ↦ hn hadj.symm⟩
    | .inl _, .inr _ => id | .inr _, .inl _ => id | .inr _, .inr _ => id
  loopless.irrefl | .inl _ => fun ⟨hne, _⟩ ↦ hne rfl | .inr _ => id

lemma centralGraph_def {V : Type*} (G : SimpleGraph V) : (centralGraph G).Adj = fun x y ↦
    match x, y with
    | .inl u, .inl v => u ≠ v ∧ ¬ G.Adj u v | .inl u, .inr e => u ∈ (e : Sym2 V)
    | .inr e, .inl u => u ∈ (e : Sym2 V) | .inr _, .inr _ => False := rfl

instance instDecidableRelCentralGraphAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (centralGraph G).Adj
  | .inl u, .inl v => inferInstanceAs (Decidable (u ≠ v ∧ ¬ G.Adj u v))
  | .inl u, .inr e => inferInstanceAs (Decidable (u ∈ (e : Sym2 V)))
  | .inr e, .inl u => inferInstanceAs (Decidable (u ∈ (e : Sym2 V))) | .inr _, .inr _ => isFalse id

@[simp, grind =] theorem centralGraph_adj_inl_inl {V : Type*} (G : SimpleGraph V) (u v : V) :
    (centralGraph G).Adj (.inl u) (.inl v) ↔ u ≠ v ∧ ¬ G.Adj u v := Iff.rfl
@[simp, grind =] theorem centralGraph_adj_inl_inr {V : Type*} (G : SimpleGraph V) (u : V)
    (e : G.edgeSet) : (centralGraph G).Adj (.inl u) (.inr e) ↔ u ∈ (e : Sym2 V) := Iff.rfl
@[simp, grind =] theorem centralGraph_adj_inr_inl {V : Type*} (G : SimpleGraph V) (e : G.edgeSet)
    (u : V) : (centralGraph G).Adj (.inr e) (.inl u) ↔ u ∈ (e : Sym2 V) := Iff.rfl
@[simp, grind =] theorem centralGraph_adj_inr_inr {V : Type*} (G : SimpleGraph V)
    (e₁ e₂ : G.edgeSet) : (centralGraph G).Adj (.inr e₁) (.inr e₂) ↔ False := Iff.rfl

/-- Every original vertex `.inl v` in `centralGraph G` has degree `Fintype.card V - 1`. -/
theorem degree_centralGraph_inl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : (centralGraph G).degree (.inl v) = Fintype.card V - 1 := by
  let s₁ : Finset V := (Finset.univ.erase v).filter (fun u ↦ ¬ G.Adj v u)
  let s₂ : Finset G.edgeSet := Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ (e : Sym2 V))
  have hc₁ : s₁.card + G.degree v = Fintype.card V - 1 := by
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ.erase v) (p := G.Adj v)
    have hflt : (Finset.univ.erase v).filter (G.Adj v) = G.neighborFinset v := by
      ext u; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        G.mem_neighborFinset, and_iff_right_iff_imp]; exact fun h he ↦ G.loopless.irrefl v (he ▸ h)
    rw [hflt, G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, add_comm] at hpart; exact hpart
  rw [degree_sum_inl_eq (centralGraph G) v s₁ s₂ (fun _ ↦ by simp [s₁, ne_comm])
    (fun _ ↦ by simp [s₂]), card_incidentEdges_eq_degree, hc₁]

/-- Every subdivision vertex `.inr e` in `centralGraph G` has degree `2`. -/
theorem degree_centralGraph_inr {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : G.edgeSet) : (centralGraph G).degree (.inr e) = 2 := by
  rcases e with ⟨e₀, he₀⟩; revert he₀; refine Sym2.ind (fun u v he₀ ↦ ?_) e₀
  rw [degree_sum_inr_eq (centralGraph G) ⟨s(u, v), he₀⟩ {u, v} ∅
    (fun _ ↦ by simp [Sym2.mem_iff]) (fun _ ↦ by simp),
    Finset.card_pair (G.ne_of_adj (G.mem_edgeSet.mp he₀)), Finset.card_empty, add_zero]

/-- Over `R`, `centralGraph G` has adjacency matrix
$\begin{bmatrix} A(G^c) & R(G) \\ R(G)^T & 0 \end{bmatrix}$. -/
theorem adjMatrix_centralGraph {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Type*) [Semiring R] : (centralGraph G).adjMatrix R =
      Matrix.fromBlocks (Gᶜ.adjMatrix R) ((G.incMatrix R).submatrix id Subtype.val)
        ((G.incMatrix R).submatrix id Subtype.val)ᵀ 0 :=
  adjMatrix_sum_inc G (centralGraph G) (Gᶜ.adjMatrix R) 0
    (fun _ _ ↦ by simp [adjMatrix_apply, compl_adj]) (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)
    (fun _ _ ↦ by simp)

/-- Over `R`, `centralGraph G` has degree matrix $\mathrm{diag}((p - 1) I_V, 2 I_{E(G)})$. -/
theorem degMatrix_centralGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Type*) [Semiring R] : (centralGraph G).degMatrix R =
      Matrix.fromBlocks (((Fintype.card V - 1 : ℕ) : R) • (1 : Matrix V V R)) 0 0
        ((2 : R) • (1 : Matrix G.edgeSet G.edgeSet R)) :=
  degMatrix_sum_eq_fromBlocks (centralGraph G) _ _
    (fun u ↦ by simp [degree_centralGraph_inl]) (fun _ _ h ↦ by simp [h])
    (fun e ↦ by simp [degree_centralGraph_inr]) (fun _ _ h ↦ by simp [h])

/-- Over `R`, the $A_\alpha$-matrix of `centralGraph G` in block form. -/
theorem convexAdjMatrix_centralGraph {V R : Type*} [Fintype V] [DecidableEq V] [Ring R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) :
    (centralGraph G).convexAdjMatrix α = Matrix.fromBlocks
      (((Fintype.card V : R) * α - 1) • (1 : Matrix V V R) +
        (1 - α) • (Matrix.of (fun _ _ ↦ (1 : R)) - G.adjMatrix R))
      ((1 - α) • (G.incMatrix R).submatrix id Subtype.val)
      ((1 - α) • ((G.incMatrix R).submatrix id Subtype.val)ᵀ)
      ((2 * α) • (1 : Matrix G.edgeSet G.edgeSet R)) := by
  rw [convexAdjMatrix_sum_fromBlocks (centralGraph G) α _ _ _ _ _ _
    (degMatrix_centralGraph G R) (adjMatrix_centralGraph G R)]
  have h2 : α * (2 : R) = 2 * α := by
    rw [← one_add_one_eq_two, mul_add, add_mul, mul_one, one_mul]
  simp only [smul_zero, add_zero, smul_smul, h2]
  congr 1; ext u v; by_cases huv : u = v
  · subst huv
    have hcast : ((Fintype.card V - 1 : ℕ) : R) = (Fintype.card V : R) - 1 := by
      rw [Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨u⟩), Nat.cast_one]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, hcast,
      Matrix.sub_apply, Matrix.of_apply, adjMatrix_apply, Gᶜ.loopless.irrefl u,
      G.loopless.irrefl u, ↓reduceIte, mul_zero, add_zero, mul_one]
    rw [mul_sub, mul_one, (Nat.cast_commute (Fintype.card V) α).symm]; noncomm_ring
  · by_cases hadj : G.Adj u v <;> simp [adjMatrix_apply, compl_adj, huv, hadj]

end CentralGraph

/-! ### 6. $m$-Splitting Graph $\mathrm{Spl}_m(G)$ (`SimpleGraph.multiSplittingGraph`) -/

section MultiSplittingGraph

/-- The `m`-splitting graph `G.multiSplittingGraph m` has `(2 * m + 1) * G.edgeFinset.card` edges.
-/
theorem card_edgeFinset_multiSplittingGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : ℕ) :
    (G.multiSplittingGraph m).edgeFinset.card = (2 * m + 1) * G.edgeFinset.card := by
  classical
  have h2 := (G.multiSplittingGraph m).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at h2
  simp_rw [degree_multiSplittingGraph_inl, degree_multiSplittingGraph_inr, ← Finset.mul_sum,
    G.sum_degrees_eq_twice_card_edges, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h2
  rw [show (m + 1) * (2 * G.edgeFinset.card) + m * (2 * G.edgeFinset.card) =
    2 * ((2 * m + 1) * G.edgeFinset.card) by ring] at h2
  exact Nat.eq_of_mul_eq_mul_left zero_lt_two h2.symm

/-- Over any semiring `R`, the adjacency matrix of `G.multiSplittingGraph m` in block form. -/
theorem adjMatrix_multiSplittingGraph {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : ℕ) (R : Type*) [Semiring R] :
    (G.multiSplittingGraph m).adjMatrix R = Matrix.fromBlocks (G.adjMatrix R)
      (Matrix.of fun (u : V) (iv : Fin m × V) ↦ G.adjMatrix R u iv.2)
      (Matrix.of fun (iv : Fin m × V) (u : V) ↦ G.adjMatrix R iv.2 u) 0 := by
  ext (u | ⟨i, u⟩) (v | ⟨j, v⟩) <;> simp [adjMatrix_apply]

/-- Kronecker-product identification for the top-right block of `G.multiSplittingGraph m`. -/
theorem kronecker_one_adjMatrix_eq {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (R : Type*) [Semiring R] :
    ((Matrix.of fun (_ : Unit) (_ : Fin m) ↦ (1 : R)) ⊗ₖ G.adjMatrix R).reindex
        (Equiv.uniqueProd V Unit) (Equiv.refl (Fin m × V)) =
      Matrix.of fun (u : V) (iv : Fin m × V) ↦ G.adjMatrix R u iv.2 := by
  ext u ⟨i, v⟩; simp [Matrix.reindex_apply]

/-- Over `R`, if `G` is `r`-regular, `G.multiSplittingGraph m` has degree matrix
$\mathrm{diag}((m + 1) r I_V, r I_{mp})$. -/
theorem IsRegularOfDegree.degMatrix_multiSplittingGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (m : ℕ)
    (R : Type*) [Semiring R] : (G.multiSplittingGraph m).degMatrix R = Matrix.fromBlocks
      ((((m + 1 : ℕ) : R) * (r : R)) • (1 : Matrix V V R)) 0 0
      ((r : R) • (1 : Matrix (Fin m × V) (Fin m × V) R)) :=
  degMatrix_sum_eq_fromBlocks (G.multiSplittingGraph m) _ _
    (fun u ↦ by simp [degree_multiSplittingGraph_inl, hreg u]) (fun _ _ h ↦ by simp [h])
    (fun ⟨i, u⟩ ↦ by simp [degree_multiSplittingGraph_inr, hreg u]) (fun _ _ h ↦ by simp [h])

/-- Over `R`, if `G` is `r`-regular, the $A_\alpha$-matrix of `G.multiSplittingGraph m` in block
form. -/
theorem IsRegularOfDegree.convexAdjMatrix_multiSplittingGraph {V R : Type*} [Fintype V]
    [DecidableEq V] [Ring R] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (m : ℕ) (α : R) :
    (G.multiSplittingGraph m).convexAdjMatrix α = Matrix.fromBlocks
      ((α * ((m + 1 : ℕ) : R) * (r : R)) • (1 : Matrix V V R) + (1 - α) • G.adjMatrix R)
      ((1 - α) • Matrix.of fun (u : V) (iv : Fin m × V) ↦ G.adjMatrix R u iv.2)
      ((1 - α) • Matrix.of fun (iv : Fin m × V) (u : V) ↦ G.adjMatrix R iv.2 u)
      ((α * (r : R)) • (1 : Matrix (Fin m × V) (Fin m × V) R)) := by
  rw [convexAdjMatrix_sum_fromBlocks (G.multiSplittingGraph m) α _ _ _ _ _ _
    (IsRegularOfDegree.degMatrix_multiSplittingGraph hreg m R)
    (adjMatrix_multiSplittingGraph G m R)]
  simp [smul_smul, mul_assoc]

end MultiSplittingGraph

/-! ### 7. Closed Splitting Graph $\Lambda(G)$ -/

section ClosedSplittingGraph

/-- The **closed splitting graph** $\Lambda(G)$ of `G : SimpleGraph V` on `V ⊕ V`. -/
@[expose] def closedSplittingGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ V) where
  Adj
    | .inl u, .inl v => G.Adj u v | .inl u, .inr v => u = v ∨ G.Adj u v
    | .inr u, .inl v => u = v ∨ G.Adj u v | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _ => G.adj_symm | .inl _, .inr _ => Or.imp Eq.symm G.adj_symm
    | .inr _, .inl _ => Or.imp Eq.symm G.adj_symm | .inr _, .inr _ => id
  loopless.irrefl | .inl u => G.loopless.irrefl u | .inr _ => id

lemma closedSplittingGraph_def {V : Type*} (G : SimpleGraph V) : (closedSplittingGraph G).Adj =
    fun x y ↦ match x, y with
    | .inl u, .inl v => G.Adj u v | .inl u, .inr v => u = v ∨ G.Adj u v
    | .inr u, .inl v => u = v ∨ G.Adj u v | .inr _, .inr _ => False := rfl

instance instDecidableRelClosedSplittingGraphAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (closedSplittingGraph G).Adj
  | .inl u, .inl v => ‹DecidableRel G.Adj› u v
  | .inl u, .inr v => inferInstanceAs (Decidable (u = v ∨ G.Adj u v))
  | .inr u, .inl v => inferInstanceAs (Decidable (u = v ∨ G.Adj u v)) | .inr _, .inr _ => isFalse id

@[simp, grind =] theorem closedSplittingGraph_adj_inl_inl {V : Type*} (G : SimpleGraph V)
    (u v : V) : (closedSplittingGraph G).Adj (.inl u) (.inl v) ↔ G.Adj u v := Iff.rfl
@[simp, grind =] theorem closedSplittingGraph_adj_inl_inr {V : Type*} (G : SimpleGraph V)
    (u v : V) : (closedSplittingGraph G).Adj (.inl u) (.inr v) ↔ u = v ∨ G.Adj u v := Iff.rfl
@[simp, grind =] theorem closedSplittingGraph_adj_inr_inl {V : Type*} (G : SimpleGraph V)
    (u v : V) : (closedSplittingGraph G).Adj (.inr u) (.inl v) ↔ u = v ∨ G.Adj u v := Iff.rfl
@[simp, grind =] theorem closedSplittingGraph_adj_inr_inr {V : Type*} (G : SimpleGraph V)
    (u v : V) : (closedSplittingGraph G).Adj (.inr u) (.inr v) ↔ False := Iff.rfl

private lemma closedSplittingGraph_eq {V : Type*} (G : SimpleGraph V) :
    closedSplittingGraph G = sumSelfLoopGraph G true false := by
  ext (u | u) (v | v) <;> simp [sumSelfLoopGraph]

/-- Every original vertex `.inl u` in `closedSplittingGraph G` has degree `2 * G.degree u + 1`. -/
theorem degree_closedSplittingGraph_inl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) :
    (closedSplittingGraph G).degree (.inl u) = 2 * G.degree u + 1 := by
  rw [degree_congr (closedSplittingGraph_eq G), degree_sumSelfLoopGraph_inl]; simp

/-- Every shadow vertex `.inr u` in `closedSplittingGraph G` has degree `G.degree u + 1`. -/
theorem degree_closedSplittingGraph_inr {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : (closedSplittingGraph G).degree (.inr u) = G.degree u + 1 := by
  rw [degree_congr (closedSplittingGraph_eq G), degree_sumSelfLoopGraph_inr]; simp

/-- `closedSplittingGraph G` has `3 * G.edgeFinset.card + Fintype.card V` edges. -/
theorem card_edgeFinset_closedSplittingGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (closedSplittingGraph G).edgeFinset.card = 3 * G.edgeFinset.card + Fintype.card V := by
  rw [card_edgeFinset_congr (closedSplittingGraph_eq G), card_edgeFinset_sumSelfLoopGraph]; simp

/-- Over `R`, `closedSplittingGraph G` has adjacency matrix
$\begin{bmatrix} A & A + I \\ A + I & 0 \end{bmatrix}$. -/
theorem adjMatrix_closedSplittingGraph {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Type*) [Semiring R] : (closedSplittingGraph G).adjMatrix R =
      Matrix.fromBlocks (G.adjMatrix R) (G.adjMatrix R + 1) (G.adjMatrix R + 1) 0 := by
  rw [adjMatrix_congr (closedSplittingGraph_eq G), adjMatrix_sumSelfLoopGraph]; simp

/-- Over `R`, `closedSplittingGraph G` has degree matrix $\mathrm{diag}(2 D(G) + I, D(G) + I)$. -/
theorem degMatrix_closedSplittingGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Type*) [Semiring R] : (closedSplittingGraph G).degMatrix R =
      Matrix.fromBlocks ((2 : R) • G.degMatrix R + 1) 0 0 (G.degMatrix R + 1) := by
  rw [degMatrix_congr (closedSplittingGraph_eq G), degMatrix_sumSelfLoopGraph]; simp

/-- Over any ring `R`, the $A_\alpha$-matrix of `closedSplittingGraph G` in block form. -/
theorem convexAdjMatrix_closedSplittingGraph {V R : Type*} [Fintype V] [DecidableEq V] [Ring R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) :
    (closedSplittingGraph G).convexAdjMatrix α = Matrix.fromBlocks
      (α • ((2 : R) • G.degMatrix R + 1) + (1 - α) • G.adjMatrix R)
      ((1 - α) • (G.adjMatrix R + 1)) ((1 - α) • (G.adjMatrix R + 1))
      (α • (G.degMatrix R + 1)) := by
  rw [convexAdjMatrix_congr (closedSplittingGraph_eq G), convexAdjMatrix_sumSelfLoopGraph]; simp

/-- Over `R`, if `G` is `r`-regular, the $A_\alpha$-matrix of `closedSplittingGraph G` in block
form. -/
theorem IsRegularOfDegree.convexAdjMatrix_closedSplittingGraph {V R : Type*} [Fintype V]
    [DecidableEq V] [Ring R] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (α : R) :
    (closedSplittingGraph G).convexAdjMatrix α = Matrix.fromBlocks
      ((α * (2 * (r : R) + 1)) • (1 : Matrix V V R) + (1 - α) • G.adjMatrix R)
      ((1 - α) • (G.adjMatrix R + 1)) ((1 - α) • (G.adjMatrix R + 1))
      ((α * ((r : R) + 1)) • (1 : Matrix V V R)) := by
  rw [_root_.Papers.arxiv_2404_03905.convexAdjMatrix_closedSplittingGraph G α,
    degMatrix_eq_smul_one hreg, regular_diag_block α 2 r]
  have hbr := regular_diag_block (V := V) α (1 : R) r
  simp only [one_smul, one_mul] at hbr; rw [hbr]

end ClosedSplittingGraph

/-! ### 8. $m$-Shadow Graph $D_m(G)$ (`SimpleGraph.shadowGraph`) -/

section ShadowGraph

/-- If `G` is `r`-regular, then `G.shadowGraph m` is `(m * r)`-regular. -/
theorem IsRegularOfDegree.shadowGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (m : ℕ) :
    (G.shadowGraph m).IsRegularOfDegree (m * r) := fun ⟨i, v⟩ ↦ by
  rw [degree_shadowGraph i v, hreg v]

/-- If `G` is `r`-regular, then `G.doubleShadowGraph` is `(2 * r)`-regular. -/
theorem IsRegularOfDegree.doubleShadowGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    G.doubleShadowGraph.IsRegularOfDegree (2 * r) := fun x ↦ by
  classical
  have h := IsRegularOfDegree.shadowGraph hreg 2 (G.shadowGraphTwoIso.symm x)
  rwa [← G.shadowGraphTwoIso.symm.degree_eq x]

/-- The `m`-shadow graph `G.shadowGraph m` has `m ^ 2 * G.edgeFinset.card` edges. -/
theorem card_edgeFinset_shadowGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : ℕ) :
    (G.shadowGraph m).edgeFinset.card = m ^ 2 * G.edgeFinset.card := by
  classical
  have h2 := (G.shadowGraph m).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_prod_type] at h2
  simp_rw [degree_shadowGraph, ← Finset.mul_sum, G.sum_degrees_eq_twice_card_edges,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  rw [show m * (m * (2 * G.edgeFinset.card)) = 2 * (m ^ 2 * G.edgeFinset.card) by ring] at h2
  exact Nat.eq_of_mul_eq_mul_left zero_lt_two h2.symm

/-- Over any semiring `R`, the degree matrix of `G.shadowGraph m` equals $I_m \otimes (m D(G))$. -/
theorem degMatrix_shadowGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : ℕ) (R : Type*) [Semiring R] : (G.shadowGraph m).degMatrix R =
      (1 : Matrix (Fin m) (Fin m) R) ⊗ₖ ((m : R) • G.degMatrix R) := by
  ext ⟨i, u⟩ ⟨j, v⟩
  by_cases hij : i = j <;> by_cases huv : u = v <;>
    simp [degMatrix, hij, huv, degree_shadowGraph]

/-- Over any ring `R`, the $A_\alpha$-matrix of `G.shadowGraph m` in Kronecker form. -/
theorem convexAdjMatrix_shadowGraph {V R : Type*} [Fintype V] [DecidableEq V] [Ring R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (α : R) :
    (G.shadowGraph m).convexAdjMatrix α =
      (1 : Matrix (Fin m) (Fin m) R) ⊗ₖ ((α * (m : R)) • G.degMatrix R) +
        (1 - α) • ((Matrix.of fun (_ _ : Fin m) ↦ (1 : R)) ⊗ₖ G.adjMatrix R) := by
  rw [convexAdjMatrix_def, degMatrix_shadowGraph, adjMatrix_shadowGraph]
  ext ⟨i, u⟩ ⟨j, v⟩; by_cases hij : i = j <;> by_cases huv : u = v <;> simp [hij, huv, mul_assoc]

/-- Over `R`, if `G` is `r`-regular, `G.shadowGraph m` has $A_\alpha$-matrix
$\alpha m r I_{mp} + (1 - \alpha)(J_m \otimes A)$. -/
theorem IsRegularOfDegree.convexAdjMatrix_shadowGraph {V R : Type*} [Fintype V] [DecidableEq V]
    [Ring R] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (m : ℕ) (α : R) : (G.shadowGraph m).convexAdjMatrix α =
      (α * (m : R) * (r : R)) • (1 : Matrix (Fin m × V) (Fin m × V) R) +
        (1 - α) • ((Matrix.of fun (_ _ : Fin m) ↦ (1 : R)) ⊗ₖ G.adjMatrix R) := by
  rw [IsRegularOfDegree.convexAdjMatrix_eq (IsRegularOfDegree.shadowGraph hreg m) α,
    adjMatrix_shadowGraph]; simp [Nat.cast_mul, mul_assoc]

end ShadowGraph

/-! ### 9. Closed Shadow Graph $D_2[G]$ -/

section ClosedShadowGraph

/-- The **closed shadow graph** $D_2[G]$ of `G : SimpleGraph V` on `V ⊕ V`. -/
@[expose] def closedShadowGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ V) where
  Adj
    | .inl u, .inl v => G.Adj u v | .inl u, .inr v => u = v ∨ G.Adj u v
    | .inr u, .inl v => u = v ∨ G.Adj u v | .inr u, .inr v => G.Adj u v
  symm.symm
    | .inl _, .inl _ => G.adj_symm | .inl _, .inr _ => Or.imp Eq.symm G.adj_symm
    | .inr _, .inl _ => Or.imp Eq.symm G.adj_symm | .inr _, .inr _ => G.adj_symm
  loopless.irrefl | .inl u => G.loopless.irrefl u | .inr u => G.loopless.irrefl u

lemma closedShadowGraph_def {V : Type*} (G : SimpleGraph V) : (closedShadowGraph G).Adj =
    fun x y ↦ match x, y with
    | .inl u, .inl v => G.Adj u v | .inl u, .inr v => u = v ∨ G.Adj u v
    | .inr u, .inl v => u = v ∨ G.Adj u v | .inr u, .inr v => G.Adj u v := rfl

instance instDecidableRelClosedShadowGraphAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (closedShadowGraph G).Adj
  | .inl u, .inl v => ‹DecidableRel G.Adj› u v
  | .inl u, .inr v => inferInstanceAs (Decidable (u = v ∨ G.Adj u v))
  | .inr u, .inl v => inferInstanceAs (Decidable (u = v ∨ G.Adj u v))
  | .inr u, .inr v => ‹DecidableRel G.Adj› u v

@[simp, grind =] theorem closedShadowGraph_adj_inl_inl {V : Type*} (G : SimpleGraph V) (u v : V) :
    (closedShadowGraph G).Adj (.inl u) (.inl v) ↔ G.Adj u v := Iff.rfl
@[simp, grind =] theorem closedShadowGraph_adj_inl_inr {V : Type*} (G : SimpleGraph V) (u v : V) :
    (closedShadowGraph G).Adj (.inl u) (.inr v) ↔ u = v ∨ G.Adj u v := Iff.rfl
@[simp, grind =] theorem closedShadowGraph_adj_inr_inl {V : Type*} (G : SimpleGraph V) (u v : V) :
    (closedShadowGraph G).Adj (.inr u) (.inl v) ↔ u = v ∨ G.Adj u v := Iff.rfl
@[simp, grind =] theorem closedShadowGraph_adj_inr_inr {V : Type*} (G : SimpleGraph V) (u v : V) :
    (closedShadowGraph G).Adj (.inr u) (.inr v) ↔ G.Adj u v := Iff.rfl

private lemma closedShadowGraph_eq {V : Type*} (G : SimpleGraph V) :
    closedShadowGraph G = sumSelfLoopGraph G true true := by
  ext (u | u) (v | v) <;> simp [sumSelfLoopGraph]

/-- Every left vertex `.inl u` in `closedShadowGraph G` has degree `2 * G.degree u + 1`. -/
theorem degree_closedShadowGraph_inl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : (closedShadowGraph G).degree (.inl u) = 2 * G.degree u + 1 := by
  rw [degree_congr (closedShadowGraph_eq G), degree_sumSelfLoopGraph_inl]; simp

/-- Every right vertex `.inr u` in `closedShadowGraph G` has degree `2 * G.degree u + 1`. -/
theorem degree_closedShadowGraph_inr {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : (closedShadowGraph G).degree (.inr u) = 2 * G.degree u + 1 := by
  rw [degree_congr (closedShadowGraph_eq G), degree_sumSelfLoopGraph_inr]; simp

/-- If `G` is `r`-regular, then `closedShadowGraph G` is `(2 * r + 1)`-regular. -/
theorem IsRegularOfDegree.closedShadowGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    (_root_.Papers.arxiv_2404_03905.closedShadowGraph G).IsRegularOfDegree (2 * r + 1) := by
  rintro (u | u)
  · rw [degree_closedShadowGraph_inl, hreg u]
  · rw [degree_closedShadowGraph_inr, hreg u]

/-- `closedShadowGraph G` has `4 * G.edgeFinset.card + Fintype.card V` edges. -/
theorem card_edgeFinset_closedShadowGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (closedShadowGraph G).edgeFinset.card = 4 * G.edgeFinset.card + Fintype.card V := by
  rw [card_edgeFinset_congr (closedShadowGraph_eq G), card_edgeFinset_sumSelfLoopGraph]; simp

/-- Over `R`, `closedShadowGraph G` has adjacency matrix
$\begin{bmatrix} A & A + I \\ A + I & A \end{bmatrix}$. -/
theorem adjMatrix_closedShadowGraph {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Type*) [Semiring R] : (closedShadowGraph G).adjMatrix R =
      Matrix.fromBlocks (G.adjMatrix R) (G.adjMatrix R + 1)
        (G.adjMatrix R + 1) (G.adjMatrix R) := by
  rw [adjMatrix_congr (closedShadowGraph_eq G), adjMatrix_sumSelfLoopGraph]; simp

/-- Over `R`, `closedShadowGraph G` has degree matrix $\mathrm{diag}(2 D(G) + I, 2 D(G) + I)$. -/
theorem degMatrix_closedShadowGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Type*) [Semiring R] : (closedShadowGraph G).degMatrix R =
      Matrix.fromBlocks ((2 : R) • G.degMatrix R + 1) 0 0 ((2 : R) • G.degMatrix R + 1) := by
  rw [degMatrix_congr (closedShadowGraph_eq G), degMatrix_sumSelfLoopGraph]; simp

/-- Over any ring `R`, the $A_\alpha$-matrix of `closedShadowGraph G` in block form. -/
theorem convexAdjMatrix_closedShadowGraph {V R : Type*} [Fintype V] [DecidableEq V] [Ring R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) :
    (closedShadowGraph G).convexAdjMatrix α = Matrix.fromBlocks
      (α • ((2 : R) • G.degMatrix R + 1) + (1 - α) • G.adjMatrix R)
      ((1 - α) • (G.adjMatrix R + 1)) ((1 - α) • (G.adjMatrix R + 1))
      (α • ((2 : R) • G.degMatrix R + 1) + (1 - α) • G.adjMatrix R) := by
  rw [convexAdjMatrix_congr (closedShadowGraph_eq G), convexAdjMatrix_sumSelfLoopGraph]; simp

/-- Over `R`, if `G` is `r`-regular, the $A_\alpha$-matrix of `closedShadowGraph G` in block form.
-/
theorem IsRegularOfDegree.convexAdjMatrix_closedShadowGraph {V R : Type*} [Fintype V]
    [DecidableEq V] [Ring R] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (α : R) :
    (_root_.Papers.arxiv_2404_03905.closedShadowGraph G).convexAdjMatrix α = Matrix.fromBlocks
      ((α * (2 * (r : R) + 1)) • (1 : Matrix V V R) + (1 - α) • G.adjMatrix R)
      ((1 - α) • (G.adjMatrix R + 1)) ((1 - α) • (G.adjMatrix R + 1))
      ((α * (2 * (r : R) + 1)) • (1 : Matrix V V R) + (1 - α) • G.adjMatrix R) := by
  rw [_root_.Papers.arxiv_2404_03905.convexAdjMatrix_closedShadowGraph G α,
    degMatrix_eq_smul_one hreg, regular_diag_block α 2 r]

end ClosedShadowGraph

/-! ### 10. Extended Bipartite Double Graph $\mathrm{Ebd}(G)$ -/

section ExtendedBipartiteDoubleGraph

/-- The **extended bipartite double graph** $\mathrm{Ebd}(G)$ of `G : SimpleGraph V` on `V ⊕ V`. -/
@[expose] def extendedBipartiteDoubleGraph {V : Type*} (G : SimpleGraph V) :
    SimpleGraph (V ⊕ V) where
  Adj
    | .inl _, .inl _ => False | .inl u, .inr v => u = v ∨ G.Adj u v
    | .inr u, .inl v => u = v ∨ G.Adj u v | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _ => id | .inl _, .inr _ => Or.imp Eq.symm G.adj_symm
    | .inr _, .inl _ => Or.imp Eq.symm G.adj_symm | .inr _, .inr _ => id
  loopless.irrefl | .inl _ => id | .inr _ => id

lemma extendedBipartiteDoubleGraph_def {V : Type*} (G : SimpleGraph V) :
    (extendedBipartiteDoubleGraph G).Adj = fun x y ↦ match x, y with
      | .inl _, .inl _ => False | .inl u, .inr v => u = v ∨ G.Adj u v
      | .inr u, .inl v => u = v ∨ G.Adj u v | .inr _, .inr _ => False := rfl

instance instDecidableRelExtendedBipartiteDoubleGraphAdj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : DecidableRel (extendedBipartiteDoubleGraph G).Adj
  | .inl _, .inl _ => isFalse id
  | .inl u, .inr v => inferInstanceAs (Decidable (u = v ∨ G.Adj u v))
  | .inr u, .inl v => inferInstanceAs (Decidable (u = v ∨ G.Adj u v)) | .inr _, .inr _ => isFalse id

@[simp, grind =] theorem extendedBipartiteDoubleGraph_adj_inl_inl {V : Type*} (G : SimpleGraph V)
    (u v : V) : (extendedBipartiteDoubleGraph G).Adj (.inl u) (.inl v) ↔ False := Iff.rfl
@[simp, grind =] theorem extendedBipartiteDoubleGraph_adj_inl_inr {V : Type*} (G : SimpleGraph V)
    (u v : V) : (extendedBipartiteDoubleGraph G).Adj (.inl u) (.inr v) ↔ u = v ∨ G.Adj u v :=
  Iff.rfl
@[simp, grind =] theorem extendedBipartiteDoubleGraph_adj_inr_inl {V : Type*} (G : SimpleGraph V)
    (u v : V) : (extendedBipartiteDoubleGraph G).Adj (.inr u) (.inl v) ↔ u = v ∨ G.Adj u v :=
  Iff.rfl
@[simp, grind =] theorem extendedBipartiteDoubleGraph_adj_inr_inr {V : Type*} (G : SimpleGraph V)
    (u v : V) : (extendedBipartiteDoubleGraph G).Adj (.inr u) (.inr v) ↔ False := Iff.rfl

private lemma extendedBipartiteDoubleGraph_eq {V : Type*} (G : SimpleGraph V) :
    extendedBipartiteDoubleGraph G = sumSelfLoopGraph G false false := by
  ext (u | u) (v | v) <;> simp [sumSelfLoopGraph]

/-- The extended bipartite double graph `extendedBipartiteDoubleGraph G` is bipartite. -/
theorem isBipartite_extendedBipartiteDoubleGraph {V : Type*} (G : SimpleGraph V) :
    (extendedBipartiteDoubleGraph G).IsBipartite := by
  refine ⟨Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1), ?_⟩
  rintro (u | u) (v | v) h <;> simp at h ⊢

/-- Every left vertex `.inl u` in `extendedBipartiteDoubleGraph G` has degree `G.degree u + 1`. -/
theorem degree_extendedBipartiteDoubleGraph_inl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (extendedBipartiteDoubleGraph G).degree (.inl u) = G.degree u + 1 := by
  rw [degree_congr (extendedBipartiteDoubleGraph_eq G), degree_sumSelfLoopGraph_inl]; simp

/-- Every right vertex `.inr u` in `extendedBipartiteDoubleGraph G` has degree `G.degree u + 1`. -/
theorem degree_extendedBipartiteDoubleGraph_inr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (extendedBipartiteDoubleGraph G).degree (.inr u) = G.degree u + 1 := by
  rw [degree_congr (extendedBipartiteDoubleGraph_eq G), degree_sumSelfLoopGraph_inr]; simp

/-- If `G` is `r`-regular, then `extendedBipartiteDoubleGraph G` is `(r + 1)`-regular. -/
theorem IsRegularOfDegree.extendedBipartiteDoubleGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    (_root_.Papers.arxiv_2404_03905.extendedBipartiteDoubleGraph G).IsRegularOfDegree
      (r + 1) := by
  rintro (u | u)
  · rw [degree_extendedBipartiteDoubleGraph_inl, hreg u]
  · rw [degree_extendedBipartiteDoubleGraph_inr, hreg u]

/-- `extendedBipartiteDoubleGraph G` has `2 * G.edgeFinset.card + Fintype.card V` edges. -/
theorem card_edgeFinset_extendedBipartiteDoubleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (extendedBipartiteDoubleGraph G).edgeFinset.card = 2 * G.edgeFinset.card + Fintype.card V := by
  rw [card_edgeFinset_congr (extendedBipartiteDoubleGraph_eq G), card_edgeFinset_sumSelfLoopGraph]
  simp

/-- Over `R`, `extendedBipartiteDoubleGraph G` has adjacency matrix
$\begin{bmatrix} 0 & A + I \\ A + I & 0 \end{bmatrix}$. -/
theorem adjMatrix_extendedBipartiteDoubleGraph {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Type*) [Semiring R] : (extendedBipartiteDoubleGraph G).adjMatrix R =
      Matrix.fromBlocks 0 (G.adjMatrix R + 1) (G.adjMatrix R + 1) 0 := by
  rw [adjMatrix_congr (extendedBipartiteDoubleGraph_eq G), adjMatrix_sumSelfLoopGraph]; simp

/-- Over `R`, `extendedBipartiteDoubleGraph G` has degree matrix
$\mathrm{diag}(D(G) + I, D(G) + I)$. -/
theorem degMatrix_extendedBipartiteDoubleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [Semiring R] :
    (extendedBipartiteDoubleGraph G).degMatrix R =
      Matrix.fromBlocks (G.degMatrix R + 1) 0 0 (G.degMatrix R + 1) := by
  rw [degMatrix_congr (extendedBipartiteDoubleGraph_eq G), degMatrix_sumSelfLoopGraph]; simp

/-- Over any ring `R`, the $A_\alpha$-matrix of `extendedBipartiteDoubleGraph G` in block form. -/
theorem convexAdjMatrix_extendedBipartiteDoubleGraph {V R : Type*} [Fintype V] [DecidableEq V]
    [Ring R] (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) :
    (extendedBipartiteDoubleGraph G).convexAdjMatrix α = Matrix.fromBlocks
      (α • (G.degMatrix R + 1)) ((1 - α) • (G.adjMatrix R + 1))
      ((1 - α) • (G.adjMatrix R + 1)) (α • (G.degMatrix R + 1)) := by
  rw [convexAdjMatrix_congr (extendedBipartiteDoubleGraph_eq G), convexAdjMatrix_sumSelfLoopGraph]
  simp

/-- Over `R`, if `G` is `r`-regular, the $A_\alpha$-matrix of `extendedBipartiteDoubleGraph G` in
block form. -/
theorem IsRegularOfDegree.convexAdjMatrix_extendedBipartiteDoubleGraph {V R : Type*} [Fintype V]
    [DecidableEq V] [Ring R] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (α : R) :
    (_root_.Papers.arxiv_2404_03905.extendedBipartiteDoubleGraph G).convexAdjMatrix α =
      Matrix.fromBlocks ((α * ((r : R) + 1)) • (1 : Matrix V V R))
        ((1 - α) • (G.adjMatrix R + 1)) ((1 - α) • (G.adjMatrix R + 1))
        ((α * ((r : R) + 1)) • (1 : Matrix V V R)) := by
  rw [_root_.Papers.arxiv_2404_03905.convexAdjMatrix_extendedBipartiteDoubleGraph G α,
    degMatrix_eq_smul_one hreg]
  have hdiag := regular_diag_block (V := V) α (1 : R) r
  simp only [one_smul, one_mul] at hdiag; rw [hdiag]

end ExtendedBipartiteDoubleGraph

/-! ### 11. Iterated Line Graph $L^k(G)$ -/

section IteratedLineGraph

universe u

/-- Dependent pair `(W, L^k(G))` defining the `k`-th iterated line graph by recursion on `k`. -/
@[expose] def iteratedLinePair {V : Type u} (G : SimpleGraph V) : ℕ → (W : Type u) × SimpleGraph W
  | 0 => ⟨V, G⟩
  | k + 1 => let p := iteratedLinePair G k; ⟨p.2.edgeSet, p.2.lineGraph⟩

/-- The vertex type of the `k`-th iterated line graph of `G`. -/
@[expose] def IteratedLineVertex {V : Type u} (G : SimpleGraph V) (k : ℕ) : Type u :=
  (iteratedLinePair G k).1

/-- The `k`-th iterated line graph $L^k(G)$ of `G`, with $L^0(G) = G$ and $L^{k+1}(G) = L(L^k(G))$.
-/
@[expose] def iteratedLineGraph {V : Type u} (G : SimpleGraph V) (k : ℕ) :
    SimpleGraph (IteratedLineVertex G k) := (iteratedLinePair G k).2

/-- Canonical `DecidableEq` instance on `IteratedLineVertex G k`. -/
instance instDecidableEqIteratedLineVertex {V : Type u} [DecidableEq V] (G : SimpleGraph V) :
    (k : ℕ) → DecidableEq (IteratedLineVertex G k)
  | 0 => ‹DecidableEq V›
  | k + 1 => @Subtype.instDecidableEq (Sym2 (IteratedLineVertex G k))
      (fun e ↦ e ∈ (iteratedLineGraph G k).edgeSet)
      (@Sym2.instDecidableEq (IteratedLineVertex G k) (instDecidableEqIteratedLineVertex G k))

/-- Canonical `DecidableRel` instance on `(iteratedLineGraph G k).Adj`. -/
instance instDecidableRelIteratedLineGraphAdj {V : Type u} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (k : ℕ) → DecidableRel (iteratedLineGraph G k).Adj
  | 0 => ‹DecidableRel G.Adj›
  | k + 1 => @instDecidableRelLineGraphAdj (IteratedLineVertex G k)
      (instDecidableEqIteratedLineVertex G k) (iteratedLineGraph G k)

/-- Canonical `Fintype` instance on `IteratedLineVertex G k`. -/
instance instFintypeIteratedLineVertex {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : (k : ℕ) → Fintype (IteratedLineVertex G k)
  | 0 => ‹Fintype V›
  | k + 1 => @SimpleGraph.fintypeEdgeSet (IteratedLineVertex G k) (iteratedLineGraph G k)
      (@Sym2.instFintype (IteratedLineVertex G k) (instFintypeIteratedLineVertex G k))
      (instDecidableRelIteratedLineGraphAdj G k)

/-- If `G` is `r`-regular, then its line graph `G.lineGraph` is `(2 * r - 2)`-regular. -/
theorem IsRegularOfDegree.lineGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    G.lineGraph.IsRegularOfDegree (2 * r - 2) := by
  intro ⟨e₀, he₀⟩; revert he₀; refine Sym2.ind (fun x y he₀ ↦ ?_) e₀
  rw [degree_lineGraph_mk G he₀, hreg x, hreg y]; omega

/-- Degree recurrence `d_{k+1} = 2 d_k - 2` with `d_0 = r` for iterated line graphs. -/
@[expose] def iteratedLineDegree (r : ℕ) : ℕ → ℕ
  | 0 => r
  | k + 1 => 2 * iteratedLineDegree r k - 2

@[simp, grind =] theorem iteratedLineDegree_zero (r : ℕ) : iteratedLineDegree r 0 = r := rfl
@[simp, grind =] theorem iteratedLineDegree_succ (r k : ℕ) :
    iteratedLineDegree r (k + 1) = 2 * iteratedLineDegree r k - 2 := rfl

/-- Closed-form degree `2 ^ k * (r - 2) + 2` for `iteratedLineDegree r k` when `2 ≤ r`. -/
theorem iteratedLineDegree_of_two_le {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    iteratedLineDegree r k = 2 ^ k * (r - 2) + 2 := by
  induction k with
  | zero => simp; omega
  | succ k ih =>
    rw [iteratedLineDegree_succ, ih, show 2 ^ (k + 1) * (r - 2) = 2 * (2 ^ k * (r - 2)) by ring]
    omega

/-- If `G` is `r`-regular, then `iteratedLineGraph G k` is `(iteratedLineDegree r k)`-regular. -/
theorem IsRegularOfDegree.iteratedLineGraph {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (k : ℕ) :
    (_root_.Papers.arxiv_2404_03905.iteratedLineGraph G k).IsRegularOfDegree
      (iteratedLineDegree r k) := by
  induction k with
  | zero => exact hreg
  | succ k ih =>
    intro v
    rw [degree_congr_fintype (_root_.Papers.arxiv_2404_03905.iteratedLineGraph G (k + 1)) v]
    exact IsRegularOfDegree.lineGraph ih v

/-- Regularity of `iteratedLineGraph G (k + 1)` when `G` is `r`-regular. -/
theorem IsRegularOfDegree.iteratedLineGraph_succ {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (k : ℕ) :
    (_root_.Papers.arxiv_2404_03905.iteratedLineGraph G (k + 1)).IsRegularOfDegree
      (iteratedLineDegree r (k + 1)) := IsRegularOfDegree.iteratedLineGraph hreg (k + 1)

/-- For `2 ≤ r`, `iteratedLineGraph G (k + 1)` is `(2 ^ (k + 1) * (r - 2) + 2)`-regular. -/
theorem IsRegularOfDegree.iteratedLineGraph_succ_of_two_le {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hr : 2 ≤ r) (k : ℕ) :
    (_root_.Papers.arxiv_2404_03905.iteratedLineGraph G (k + 1)).IsRegularOfDegree
      (2 ^ (k + 1) * (r - 2) + 2) := by
  rw [← iteratedLineDegree_of_two_le hr (k + 1)]
  exact IsRegularOfDegree.iteratedLineGraph hreg (k + 1)

/-- Multiplicative vertex-count identity: $2^{k+1} |V(L^{k+1}(G))| = |V(G)| \prod_{i=0}^{k} d_i$.
-/
theorem card_iteratedLineVertex_succ {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (k : ℕ) :
    2 ^ (k + 1) * Fintype.card (IteratedLineVertex G (k + 1)) =
      Fintype.card V * ∏ i ∈ Finset.range (k + 1), iteratedLineDegree r i := by
  induction k with
  | zero =>
    have hcard1 : Fintype.card (IteratedLineVertex G 1) = G.edgeFinset.card :=
      (Fintype.card_congr (Equiv.refl G.edgeSet)).trans G.card_edgeSet
    have h2 : 2 * G.edgeFinset.card = Fintype.card V * r := by
      rw [← G.sum_degrees_eq_twice_card_edges]; simp [hreg.degree_eq]
    simpa [hcard1] using h2
  | succ k ih =>
    have hcard_next : Fintype.card (IteratedLineVertex G (k + 2)) =
        (iteratedLineGraph G (k + 1)).edgeFinset.card :=
      (Fintype.card_congr (Equiv.refl (iteratedLineGraph G (k + 1)).edgeSet)).trans
        (iteratedLineGraph G (k + 1)).card_edgeSet
    have h2 : 2 * (iteratedLineGraph G (k + 1)).edgeFinset.card =
        Fintype.card (IteratedLineVertex G (k + 1)) * iteratedLineDegree r (k + 1) := by
      rw [← (iteratedLineGraph G (k + 1)).sum_degrees_eq_twice_card_edges]
      simp [(IsRegularOfDegree.iteratedLineGraph hreg (k + 1)).degree_eq]
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih]
    calc 2 ^ (k + 2) * Fintype.card (IteratedLineVertex G (k + 2))
        = 2 ^ (k + 1) * (2 * (iteratedLineGraph G (k + 1)).edgeFinset.card) := by
            rw [hcard_next, pow_succ']; ring
      _ = 2 ^ (k + 1) * Fintype.card (IteratedLineVertex G (k + 1)) *
            iteratedLineDegree r (k + 1) := by rw [h2, mul_assoc]

/-- Closed-form vertex count:
$2^{k+1} |V(L^{k+1}(G))| = |V(G)| \prod_{i=0}^{k} (2^i (r - 2) + 2)$. -/
theorem card_iteratedLineVertex_succ_of_two_le {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hr : 2 ≤ r) (k : ℕ) : 2 ^ (k + 1) * Fintype.card (IteratedLineVertex G (k + 1)) =
      Fintype.card V * ∏ i ∈ Finset.range (k + 1), (2 ^ i * (r - 2) + 2) := by
  rw [card_iteratedLineVertex_succ G hreg k]
  exact congrArg (Fintype.card V * ·)
    (Finset.prod_congr rfl fun i _ ↦ iteratedLineDegree_of_two_le hr i)

/-- Real-valued vertex count of `iteratedLineGraph G (k + 1)` for `2 ≤ r`:
$|V(L^{k+1}(G))| = \frac{|V(G)|}{2^{k+1}} \prod_{i=0}^{k} (2^i (r - 2) + 2)$. -/
theorem card_iteratedLineVertex_succ_real {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hr : 2 ≤ r) (k : ℕ) : (Fintype.card (IteratedLineVertex G (k + 1)) : ℝ) =
      (Fintype.card V : ℝ) *
        (∏ i ∈ Finset.range (k + 1), ((2 : ℝ) ^ i * ((r : ℝ) - 2) + 2)) / 2 ^ (k + 1) := by
  have h := congrArg (Nat.cast (R := ℝ)) (card_iteratedLineVertex_succ_of_two_le G hreg hr k)
  push_cast at h
  have hcast : (∏ i ∈ Finset.range (k + 1), ((2 : ℝ) ^ i * ((r - 2 : ℕ) : ℝ) + 2)) =
      ∏ i ∈ Finset.range (k + 1), ((2 : ℝ) ^ i * ((r : ℝ) - 2) + 2) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [Nat.cast_sub hr, Nat.cast_ofNat]
  rw [hcast, mul_comm ((2 : ℝ) ^ (k + 1)) _] at h
  exact eq_div_of_mul_eq (pow_ne_zero (k + 1) two_ne_zero) h

end IteratedLineGraph

/-! ### 12. $m$-Duplicate Graph $D^m(G)$ -/

section MDuplicateGraph

universe u

/-- Dependent pair `(W, D^m(G))` defining the `m`-duplicate graph by recursion on `m`. -/
@[expose] def mDuplicatePair {V : Type u} (G : SimpleGraph V) : ℕ → (W : Type u) × SimpleGraph W
  | 0 => ⟨V, G⟩
  | m + 1 => let p := mDuplicatePair G m; ⟨p.1 ⊕ p.1, p.2.bipartiteDoubleCover⟩

/-- The vertex type of the `m`-duplicate graph of `G`. -/
@[expose] def MDuplicateVertex {V : Type u} (G : SimpleGraph V) (m : ℕ) : Type u :=
  (mDuplicatePair G m).1

/-- The `m`-duplicate graph $D^m(G)$ of `G`, with $D^0(G) = G$ and
$D^{m+1}(G) = \mathrm{bipartiteDoubleCover}(D^m(G))$. -/
@[expose] def mDuplicateGraph {V : Type u} (G : SimpleGraph V) (m : ℕ) :
    SimpleGraph (MDuplicateVertex G m) := (mDuplicatePair G m).2

/-- Canonical `Fintype` instance on `MDuplicateVertex G m`. -/
instance instFintypeMDuplicateVertex {V : Type u} [Fintype V] (G : SimpleGraph V) :
    (m : ℕ) → Fintype (MDuplicateVertex G m)
  | 0 => ‹Fintype V›
  | m + 1 => @instFintypeSum (MDuplicateVertex G m) (MDuplicateVertex G m)
      (instFintypeMDuplicateVertex G m) (instFintypeMDuplicateVertex G m)

/-- Canonical `DecidableEq` instance on `MDuplicateVertex G m`. -/
instance instDecidableEqMDuplicateVertex {V : Type u} [DecidableEq V] (G : SimpleGraph V) :
    (m : ℕ) → DecidableEq (MDuplicateVertex G m)
  | 0 => ‹DecidableEq V›
  | m + 1 => @instDecidableEqSum (MDuplicateVertex G m) (MDuplicateVertex G m)
      (instDecidableEqMDuplicateVertex G m) (instDecidableEqMDuplicateVertex G m)

/-- Canonical `DecidableRel` instance on `(mDuplicateGraph G m).Adj`. -/
instance instDecidableRelMDuplicateGraphAdj {V : Type u} (G : SimpleGraph V) [DecidableRel G.Adj] :
    (m : ℕ) → DecidableRel (mDuplicateGraph G m).Adj
  | 0 => ‹DecidableRel G.Adj›
  | m + 1 => let inst := instDecidableRelMDuplicateGraphAdj G m; fun a b ↦ match a, b with
    | .inl _, .inl _ => isFalse id | .inl u, .inr v => inst u v
    | .inr u, .inl v => inst u v | .inr _, .inr _ => isFalse id

/-- Every left vertex `.inl v` in `G.bipartiteDoubleCover` has degree `G.degree v`. -/
theorem degree_bipartiteDoubleCover_inl {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.bipartiteDoubleCover.degree (.inl v) = G.degree v := by
  classical
  rw [degree_sum_inl_eq G.bipartiteDoubleCover v ∅ (G.neighborFinset v)
    (fun _ ↦ by simp) (fun _ ↦ by simp), Finset.card_empty, zero_add, card_neighborFinset_eq_degree]

/-- Every right vertex `.inr v` in `G.bipartiteDoubleCover` has degree `G.degree v`. -/
theorem degree_bipartiteDoubleCover_inr {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.bipartiteDoubleCover.degree (.inr v) = G.degree v := by
  classical
  rw [degree_sum_inr_eq G.bipartiteDoubleCover v (G.neighborFinset v) ∅
    (fun _ ↦ by simp) (fun _ ↦ by simp), Finset.card_empty, add_zero, card_neighborFinset_eq_degree]

/-- If `G` is `r`-regular, then `G.bipartiteDoubleCover` is `r`-regular. -/
theorem IsRegularOfDegree.bipartiteDoubleCover {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    G.bipartiteDoubleCover.IsRegularOfDegree r := by
  rintro (v | v)
  · rw [degree_bipartiteDoubleCover_inl, hreg v]
  · rw [degree_bipartiteDoubleCover_inr, hreg v]

/-- If `G` is `r`-regular, then `mDuplicateGraph G m` is `r`-regular for every `m`. -/
theorem IsRegularOfDegree.mDuplicateGraph {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (m : ℕ) :
    (_root_.Papers.arxiv_2404_03905.mDuplicateGraph G m).IsRegularOfDegree r := by
  induction m with
  | zero => exact hreg
  | succ m ih =>
    intro v
    rw [degree_congr_fintype (_root_.Papers.arxiv_2404_03905.mDuplicateGraph G (m + 1)) v]
    exact IsRegularOfDegree.bipartiteDoubleCover ih v

/-- The `m`-duplicate graph `mDuplicateGraph G m` has `2 ^ m * Fintype.card V` vertices. -/
theorem card_mDuplicateVertex {V : Type u} [Fintype V] (G : SimpleGraph V) (m : ℕ) :
    Fintype.card (MDuplicateVertex G m) = 2 ^ m * Fintype.card V := by
  induction m with
  | zero => simp [MDuplicateVertex, mDuplicatePair]
  | succ m ih =>
    change Fintype.card (MDuplicateVertex G m ⊕ MDuplicateVertex G m) = _
    rw [Fintype.card_sum, ih]; ring

/-- The `m`-duplicate graph `mDuplicateGraph G m` has `2 ^ m * G.edgeFinset.card` edges. -/
theorem card_edgeFinset_mDuplicateGraph {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    (mDuplicateGraph G m).edgeFinset.card = 2 ^ m * G.edgeFinset.card := by
  classical
  induction m with
  | zero => rw [iso_card_edgeFinset_eq (⟨Equiv.refl V, Iff.rfl⟩ : mDuplicateGraph G 0 ≃g G)]; ring
  | succ m ih =>
    rw [iso_card_edgeFinset_eq (⟨Equiv.refl _, Iff.rfl⟩ :
      mDuplicateGraph G (m + 1) ≃g (mDuplicateGraph G m).bipartiteDoubleCover),
      card_edgeFinset_bipartiteDoubleCover, ih]; ring

end MDuplicateGraph

end Papers.arxiv_2404_03905
