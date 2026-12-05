module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rocio Gonzalez-Diaz, Miguel A.
   Gutiérrez-Naranjo, Eduardo Paluzo-Hidalgo, "SIMAP: A simplicial-map layer for neural
   networks", arXiv:2403.15083 (v1), https://arxiv.org/abs/2403.15083v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Shattering
public import Mathlib.Data.ENat.Lattice
public import Papers.arxiv_2403_15083.SimapLayer

import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# VC-Dimension and Single-Simplex Classification Capacity of SIMAP Layers

This module formalizes the Vapnik–Chervonenkis dimension analysis and single-simplex multi-class
separation results from Subsection 3.3 (`\label{subsec:training}`, lines 526–571) of Rocio
Gonzalez-Diaz, Miguel A. Gutiérrez-Naranjo, and Eduardo Paluzo-Hidalgo, *"SIMAP: A simplicial-map
layer for neural networks"* (`arXiv:2403.15083v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_15083.vcDimNat`, `Papers.arxiv_2403_15083.vcDimNat_le_iff_hasVCDimLe`,
  `Papers.arxiv_2403_15083.vcDimNat_eq_of_shatters_of_hasVCDimLe`: $\mathbb{N}_\infty$-valued
  Vapnik–Chervonenkis dimension and its upper/exact characterization via `HasVCDimLe`.
- `Papers.arxiv_2403_15083.coupledSimapBinaryClass`,
  `Papers.arxiv_2403_15083.vcDimNat_coupledSimapBinaryClass`,
  `Papers.arxiv_2403_15083.vcDimNat_coupledSimapBinaryClass_one`,
  `Papers.arxiv_2403_15083.not_shattersSet_coupledSimapBinaryClass_one_one`,
  `Papers.arxiv_2403_15083.theorem_3_6_counterexample`: exact VC-dimension $|V(\mathrm{Sd}^k
  \sigma)|$ ($2^{n+1} - 1$ at $k = 1$) of the vertex-indexed SIMAP layer $\mathcal{N}^k$, and
  explicit $n = 1, k = 1$ counterexample showing $3 \ne ((1 + 1)!)^1 (1 + 1) = 4$.
- `Papers.arxiv_2403_15083.MaximalSubdivSimplex`,
  `Papers.arxiv_2403_15083.card_maximalSubdivSimplex`,
  `Papers.arxiv_2403_15083.chosenMaxSimplex`,
  `Papers.arxiv_2403_15083.uncoupledSimapBinaryClass`,
  `Papers.arxiv_2403_15083.vcDimNat_uncoupledSimapBinaryClass`: exact facet count $((n+1)!)^k$
  of $\mathrm{Sd}^k \sigma$ and exact VC-dimension $((n+1)!)^k (n + 1)$ of the uncoupled
  simplex-wise perceptron architecture.
- `Papers.arxiv_2403_15083.lemma_3_7_counterexample`,
  `Papers.arxiv_2403_15083.not_correctlyClassified_of_oneHotRows`,
  `Papers.arxiv_2403_15083.not_shattered_within_simplex`: explicit $n = 1, k = 0, C = 3$
  counterexample for unconstrained weights, together with sharp impossibility theorems under
  one-hot simplicial-map rows and for binary shattering within a single simplex.

## Source correspondence

- `main.tex` (`arXiv:2403.15083v1`), Subsection
  `\label{subsec:training}` (lines 526–571):
  - VC-dimension capacity analysis (lines 526–545): `vcDimNat`, `coupledSimapBinaryClass`,
    `vcDimNat_coupledSimapBinaryClass`, `vcDimNat_coupledSimapBinaryClass_one`,
    `not_shattersSet_coupledSimapBinaryClass_one_one`, `theorem_3_6_counterexample`,
    `MaximalSubdivSimplex`, `card_maximalSubdivSimplex`, `uncoupledSimapBinaryClass`,
    `vcDimNat_uncoupledSimapBinaryClass`.
  - Multi-class classification within a single simplex (lines 549–571): `lemma_3_7_counterexample`,
    `not_correctlyClassified_of_oneHotRows`, `not_shattered_within_simplex`.

## Formalization Notes

Two statements in Subsection `\label{subsec:training}` are refined here with compiling
counterexamples and sharp repaired theorems (see `README.md#formalization-notes`):
1. The coupled vertex-indexed SIMAP layer $\mathcal{N}^k$ has VC-dimension $|V(\mathrm{Sd}^k
   \sigma)|$ (`vcDimNat_coupledSimapBinaryClass`), giving $3$ rather than $4$ at $n = 1, k = 1$
   (`theorem_3_6_counterexample`), whereas $((n+1)!)^k (n+1)$ is the exact VC-dimension of the
   uncoupled simplex-wise perceptron model (`vcDimNat_uncoupledSimapBinaryClass`).
2. With unconstrained weights and $C \ge n + 2$ classes, $n + 2$ points in a single simplex can
   be strictly separated (`lemma_3_7_counterexample`); impossibility holds under one-hot rows
   (`not_correctlyClassified_of_oneHotRows`) and for binary shattering
   (`not_shattered_within_simplex`).
-/

@[expose] public section

namespace Papers.arxiv_2403_15083

open Finset Set

/-! ### 1. VC-Dimension of the Coupled Vertex-Indexed SIMAP Layer -/

section CoupledVCDimension

/-- The Vapnik–Chervonenkis dimension $\mathrm{VC}(\mathcal{C}) \in \mathbb{N} \cup \{\infty\}$ of
a set family $\mathcal{C} \subseteq \mathcal{P}(\alpha)$, defined as the supremum of cardinalities
of finite subsets shattered by $\mathcal{C}$. -/
noncomputable def vcDimNat {α : Type*} (𝒞 : Set (Set α)) : ℕ∞ :=
  sSup ((Nat.cast : ℕ → ℕ∞) ''
    { d : ℕ | ∃ S : Finset α, S.card = d ∧ ProbabilityTheory.ShattersSet 𝒞 (S : Set α) })

/-- Definitional unfolding of `vcDimNat`. -/
theorem vcDimNat_def {α : Type*} (𝒞 : Set (Set α)) :
    vcDimNat 𝒞 = sSup ((Nat.cast : ℕ → ℕ∞) ''
      { d : ℕ | ∃ S : Finset α, S.card = d ∧ ProbabilityTheory.ShattersSet 𝒞 (S : Set α) }) :=
  rfl

/-- Upper-bound characterization: `vcDimNat 𝒞 ≤ d` if and only if `HasVCDimLe 𝒞 d`. -/
theorem vcDimNat_le_iff_hasVCDimLe {α : Type*} (𝒞 : Set (Set α)) (d : ℕ) :
    vcDimNat 𝒞 ≤ d ↔ ProbabilityTheory.HasVCDimLe 𝒞 d := by
  constructor
  · intro hle S hcard hshat
    have hmem : ((d + 1 : ℕ) : ℕ∞) ≤ vcDimNat 𝒞 :=
      le_sSup ⟨d + 1, ⟨S, hcard, hshat⟩, rfl⟩
    have hlt : d + 1 ≤ d := Nat.cast_le.mp (hmem.trans hle)
    omega
  · intro hvc
    refine sSup_le ?_
    rintro _ ⟨m, ⟨S, rfl, hshat⟩, rfl⟩
    by_contra! hgt
    have hm : d < S.card := Nat.cast_lt.mp hgt
    exact ProbabilityTheory.hasVCDimLe_iff_forall_card_gt.mp hvc S hm hshat

/-- Exact VC-dimension certification from a shattered $d$-element witness and `HasVCDimLe 𝒞 d`. -/
theorem vcDimNat_eq_of_shatters_of_hasVCDimLe {α : Type*} {𝒞 : Set (Set α)} {d : ℕ}
    {S : Finset α} (hcard : S.card = d)
    (hshat : ProbabilityTheory.ShattersSet 𝒞 (S : Set α))
    (hle : ProbabilityTheory.HasVCDimLe 𝒞 d) :
    vcDimNat 𝒞 = d :=
  le_antisymm ((vcDimNat_le_iff_hasVCDimLe 𝒞 d).mpr hle)
    (le_sSup ⟨d, ⟨S, hcard, hshat⟩, rfl⟩)

/-- Binary decision-region concept class induced by the vertex-indexed SIMAP layer
$\mathcal{N}^k$ on $|\sigma|$. -/
def coupledSimapBinaryClass (n k : ℕ) : Set (Set (SimapDomain n)) :=
  { S | ∃ Ω : Matrix (SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k) (Fin 2) ℝ,
    S = { x : SimapDomain n |
      coupledSimapLayer n k 2 Ω x 0 < coupledSimapLayer n k 2 Ω x 1 } }

/-- Definitional unfolding of `coupledSimapBinaryClass`. -/
theorem coupledSimapBinaryClass_def (n k : ℕ) :
    coupledSimapBinaryClass n k =
      { S | ∃ Ω : Matrix (SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k) (Fin 2) ℝ,
        S = { x : SimapDomain n |
          coupledSimapLayer n k 2 Ω x 0 < coupledSimapLayer n k 2 Ω x 1 } } :=
  rfl

private theorem mem_coupledSimapBinaryClass_iff (n k : ℕ) (S : Set (SimapDomain n)) :
    S ∈ coupledSimapBinaryClass n k ↔
      ∃ w : SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k → ℝ,
        S = { x : SimapDomain n | 0 < ∑ v, subdivBarycentricCoords n k x.1 v * w v } := by
  constructor
  · rintro ⟨Ω, rfl⟩
    refine ⟨fun v ↦ Ω v 1 - Ω v 0, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, coupledSimapLayer_def, softmax_lt_softmax_iff,
      coupledSimapLogits_apply, mul_sub, Finset.sum_sub_distrib, sub_pos]
  · rintro ⟨w, rfl⟩
    refine ⟨Matrix.of fun v c ↦ if c = 1 then w v else 0, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, coupledSimapLayer_def, softmax_lt_softmax_iff,
      coupledSimapLogits_apply, Matrix.of_apply]
    simp

private theorem not_shattersSet_linearThreshold {α ι : Type*} [Fintype ι]
    (𝒞 : Set (Set α)) (S : Finset α) (φ : α → ι → ℝ)
    (hcard : Fintype.card ι < S.card)
    (hclass : ∀ C ∈ 𝒞, ∃ w : ι → ℝ, ∀ x ∈ S, (x ∈ C ↔ 0 < ∑ i : ι, φ x i * w i)) :
    ¬ ProbabilityTheory.ShattersSet 𝒞 (S : Set α) := by
  classical
  intro hshat
  let f : S → (ι → ℝ) := fun x i ↦ φ x.1 i
  have hnot_indep : ¬ LinearIndependent ℝ f := by
    intro hindep
    have hle := hindep.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_coe] at hle
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot_indep
  obtain ⟨c₀, hc₀_sum, x₀, hx₀_ne⟩ := hnot_indep
  have hex_pos : ∃ c : S → ℝ, (∑ x : S, c x • f x = 0) ∧ ∃ x₁ : S, 0 < c x₁ := by
    rcases lt_trichotomy (c₀ x₀) 0 with hneg | heq | hpos
    · refine ⟨fun x ↦ -c₀ x, ?_, x₀, neg_pos.mpr hneg⟩
      simp only [neg_smul, Finset.sum_neg_distrib, hc₀_sum, neg_zero]
    · exact (hx₀_ne heq).elim
    · exact ⟨c₀, hc₀_sum, x₀, hpos⟩
  obtain ⟨c, hc_sum, x₁, hx₁_pos⟩ := hex_pos
  let T : Set α := { y : α | ∃ hy : y ∈ S, 0 < c ⟨y, hy⟩ }
  have hTS : T ⊆ (S : Set α) := fun _ ⟨hy, _⟩ ↦ Finset.mem_coe.mpr hy
  obtain ⟨C, hC, hSC⟩ := hshat hTS
  obtain ⟨w, hw⟩ := hclass C hC
  have hterm_nonneg : ∀ x : S, 0 ≤ c x * ∑ i : ι, φ x.1 i * w i := fun x ↦ by
    by_cases hcx : 0 < c x
    · have hxT : x.1 ∈ T := ⟨x.2, by simpa using hcx⟩
      have hxC : x.1 ∈ C := (hSC.symm ▸ hxT).2
      exact mul_nonneg hcx.le ((hw x.1 x.2).mp hxC).le
    · push Not at hcx
      have hxT : x.1 ∉ T := fun ⟨hy, hpos⟩ ↦ by
        have heq : (⟨x.1, hy⟩ : S) = x := Subtype.ext rfl
        rw [heq] at hpos
        linarith
      have hxC : x.1 ∉ C := fun hmem ↦ hxT (hSC ▸ ⟨Finset.mem_coe.mpr x.2, hmem⟩)
      have hsum_le : ∑ i : ι, φ x.1 i * w i ≤ 0 := by
        by_contra! hgt
        exact hxC ((hw x.1 x.2).mpr hgt)
      exact mul_nonneg_of_nonpos_of_nonpos hcx hsum_le
  have hx₁_pos_term : 0 < c x₁ * ∑ i : ι, φ x₁.1 i * w i := by
    have hxT : x₁.1 ∈ T := ⟨x₁.2, by simpa using hx₁_pos⟩
    have hxC : x₁.1 ∈ C := (hSC.symm ▸ hxT).2
    exact mul_pos hx₁_pos ((hw x₁.1 x₁.2).mp hxC)
  have htotal_pos : 0 < ∑ x : S, c x * ∑ i : ι, φ x.1 i * w i := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₁)]
    exact add_pos_of_pos_of_nonneg hx₁_pos_term
      (Finset.sum_nonneg fun x _ ↦ hterm_nonneg x)
  have htotal_zero : ∑ x : S, c x * ∑ i : ι, φ x.1 i * w i = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi := congrFun hc_sum i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    calc
      ∑ x : S, c x * (φ x.1 i * w i) = (∑ x : S, c x * f x i) * w i := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ ↦ by dsimp [f]; ring
      _ = 0 := by rw [hi, zero_mul]
  linarith

private noncomputable def coupledWitnessPoint (n k : ℕ)
    (v : SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k) : SimapDomain n :=
  ⟨subdivVertexEmbed (⊤ : AbstractSimplicialComplex (Fin (n + 1))) (enclosingSimplex n).points k v,
    by
      change _ ∈ (enclosingSimplex n).closedSimplex
      rw [← subdivGeomComplex_space (enclosingSimplex n) k]
      exact (subdivGeomComplex (enclosingSimplex n) k).vertices_subset_space
        ((subdivGeomComplex_vertices (enclosingSimplex n) k).symm ▸ Set.mem_range_self v)⟩

private theorem coupledWitnessPoint_injective (n k : ℕ) :
    Function.Injective (coupledWitnessPoint n k) := fun _ _ huv ↦
  subdivVertexEmbed_top_injective (enclosingSimplex n) k (congrArg Subtype.val huv)

private theorem sum_subdivBarycentricCoords_coupledWitness (n k : ℕ)
    (v : SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k)
    (w : SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k → ℝ) :
    ∑ u, subdivBarycentricCoords n k (coupledWitnessPoint n k v).1 u * w u = w v := by
  rw [Finset.sum_eq_single v]
  · change subdivBarycentricCoords n k
      (subdivVertexEmbed (⊤ : AbstractSimplicialComplex (Fin (n + 1)))
        (enclosingSimplex n).points k v) v * w v = w v
    rw [subdivBarycentricCoords_vertex n k v v, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      one_mul]
  · intro u _ huv
    change subdivBarycentricCoords n k
      (subdivVertexEmbed (⊤ : AbstractSimplicialComplex (Fin (n + 1)))
        (enclosingSimplex n).points k v) u * w u = 0
    rw [subdivBarycentricCoords_vertex n k v u, ite_eq_right (fun h ↦ (huv h).elim), zero_mul]
  · intro hnot
    exact (hnot (Finset.mem_univ v)).elim

/-- Exact VC-dimension of the vertex-indexed SIMAP layer $\mathcal{N}^k$: for all $n, k \in
\mathbb{N}$, $\mathrm{VC}(\mathcal{N}^k) = |V(\mathrm{Sd}^k \sigma)|$. -/
theorem vcDimNat_coupledSimapBinaryClass (n k : ℕ) :
    vcDimNat (coupledSimapBinaryClass n k) =
      (Fintype.card (SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k) : ℕ∞) := by
  classical
  let S : Finset (SimapDomain n) := Finset.univ.image (coupledWitnessPoint n k)
  have hScard : S.card =
      Fintype.card (SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k) := by
    rw [Finset.card_image_of_injective _ (coupledWitnessPoint_injective n k), Finset.card_univ]
  have hshat : ProbabilityTheory.ShattersSet (coupledSimapBinaryClass n k)
      (S : Set (SimapDomain n)) := by
    intro T hT
    let w : SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k → ℝ := fun v ↦
      if coupledWitnessPoint n k v ∈ T then 1 else -1
    obtain ⟨C, hC_mem, hC_eq⟩ : ∃ C ∈ coupledSimapBinaryClass n k,
        C = { x : SimapDomain n |
          0 < ∑ v : SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k,
            subdivBarycentricCoords n k x.1 v * w v } :=
      ⟨_, (mem_coupledSimapBinaryClass_iff n k _).mpr ⟨w, rfl⟩, rfl⟩
    refine ⟨C, hC_mem, ?_⟩
    ext x
    rw [hC_eq, Set.mem_inter_iff]
    change x ∈ (S : Set (SimapDomain n)) ∧
      0 < ∑ v, subdivBarycentricCoords n k x.1 v * w v ↔ x ∈ T
    constructor
    · rintro ⟨hxS, hxC⟩
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxS)
      rw [sum_subdivBarycentricCoords_coupledWitness n k v w] at hxC
      by_cases hvT : coupledWitnessPoint n k v ∈ T
      · exact hvT
      · exfalso
        dsimp only [w] at hxC
        rw [ite_eq_right (fun h ↦ (hvT h).elim)] at hxC
        linarith
    · intro hxT
      have hxS : x ∈ (S : Set (SimapDomain n)) := hT hxT
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxS)
      refine ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ v)), ?_⟩
      rw [sum_subdivBarycentricCoords_coupledWitness n k v w]
      dsimp only [w]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hxT).elim)]
      exact zero_lt_one
  have hle : ProbabilityTheory.HasVCDimLe (coupledSimapBinaryClass n k)
      (Fintype.card (SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k)) := by
    intro S' hS'_card
    refine not_shattersSet_linearThreshold (coupledSimapBinaryClass n k) S'
      (fun x v ↦ subdivBarycentricCoords n k x.1 v) (by omega) ?_
    intro C hC
    obtain ⟨w, rfl⟩ := (mem_coupledSimapBinaryClass_iff n k C).mp hC
    exact ⟨w, fun x _ ↦ Iff.rfl⟩
  exact vcDimNat_eq_of_shatters_of_hasVCDimLe hScard hshat hle

private theorem card_subdivVertex_one (n : ℕ) :
    Fintype.card (SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) 1) =
      2 ^ (n + 1) - 1 := by
  classical
  let TopSimp : AbstractSimplicialComplex (Fin (n + 1)) := ⊤
  have hcompl := Fintype.card_subtype_compl (fun s : Finset (Fin (n + 1)) ↦ s.Nonempty)
  have htot : Fintype.card (Finset (Fin (n + 1))) = 2 ^ (n + 1) := by simp
  have hempty : Fintype.card { s : Finset (Fin (n + 1)) // ¬ s.Nonempty } = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨∅, Finset.not_nonempty_empty⟩, fun ⟨s, hs⟩ ↦ ?_⟩
    exact Subtype.ext (Finset.not_nonempty_iff_eq_empty.mp hs)
  have hnonempty : Fintype.card { s : Finset (Fin (n + 1)) // s.Nonempty } = 2 ^ (n + 1) - 1 := by
    omega
  have hequiv : SubdivVertex TopSimp 1 ≃ { s : Finset (Fin (n + 1)) // s.Nonempty } :=
    { toFun := fun s ↦ ⟨s.1, TauCeti.AbstractSimplicialComplex.mem_top_iff.mp s.2⟩
      invFun := fun s ↦ ⟨s.1, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr s.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Fintype.card_congr hequiv).trans hnonempty

/-- At first barycentric subdivision ($k = 1$), the vertex-indexed SIMAP layer has VC-dimension
$2^{n + 1} - 1$. -/
theorem vcDimNat_coupledSimapBinaryClass_one (n : ℕ) :
    vcDimNat (coupledSimapBinaryClass n 1) = (2 ^ (n + 1) - 1 : ℕ) := by
  rw [vcDimNat_coupledSimapBinaryClass n 1, card_subdivVertex_one n]

/-- In dimension $n = 1$ after $k = 1$ subdivision, no $4$-point subset of $|\sigma| = [0, 1]$ can
be shattered by the vertex-indexed SIMAP layer. -/
theorem not_shattersSet_coupledSimapBinaryClass_one_one (x : Fin 4 → SimapDomain 1)
    (hx : Function.Injective x) :
    ¬ ProbabilityTheory.ShattersSet (coupledSimapBinaryClass 1 1) (Set.range x) := by
  have hle : ProbabilityTheory.HasVCDimLe (coupledSimapBinaryClass 1 1) 3 := by
    rw [← vcDimNat_le_iff_hasVCDimLe, vcDimNat_coupledSimapBinaryClass_one 1]
    norm_num
  let S : Finset (SimapDomain 1) := Finset.univ.image x
  have hScard : S.card = 3 + 1 := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
  have hSrange : (S : Set (SimapDomain 1)) = Set.range x := by simp [S]
  rw [← hSrange]
  exact hle S hScard

/-- Explicit counterexample at $n = 1, k = 1$: the vertex-indexed SIMAP layer has VC-dimension
$3$, strictly less than $((1 + 1)!)^1 \cdot (1 + 1) = 4$. -/
theorem theorem_3_6_counterexample :
    vcDimNat (coupledSimapBinaryClass 1 1) = 3 ∧
      (3 : ℕ∞) ≠ (((1 + 1).factorial) ^ 1 * (1 + 1) : ℕ) := by
  refine ⟨?_, ?_⟩
  · rw [vcDimNat_coupledSimapBinaryClass_one 1]
    norm_num
  · norm_num [Nat.factorial]

end CoupledVCDimension

/-! ### 2. Maximal Simplices and Uncoupled Simplex-Wise Perceptron Capacity -/

section UncoupledVCDimension

/-- Type of maximal simplices (facets) of $\mathrm{Sd}^k \sigma$. -/
def MaximalSubdivSimplex (n k : ℕ) : Type :=
  { ρ : Finset (SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k) //
    IsMaximalSimplex (iterSubdivComplex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k) ρ }

/-- Finiteness of `MaximalSubdivSimplex n k` at every dimension $n$ and depth $k$. -/
noncomputable instance instFintypeMaximalSubdivSimplex (n k : ℕ) :
    Fintype (MaximalSubdivSimplex n k) := by
  classical
  exact inferInstanceAs
    (Fintype { ρ : Finset (SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k) //
      IsMaximalSimplex (iterSubdivComplex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k) ρ })

private def IsPureComplex {V : Type*} (K : AbstractSimplicialComplex V) (d : ℕ) : Prop :=
  ∀ σ ∈ K, ∃ τ ∈ K, σ ⊆ τ ∧ τ.card = d + 1

private abbrev MaxSimp {V : Type*} (K : AbstractSimplicialComplex V) : Type _ :=
  { σ : Finset V // IsMaximalSimplex K σ }

private noncomputable abbrev SdComplex {V : Type*} (K : AbstractSimplicialComplex V) :
    AbstractSimplicialComplex (TauCeti.SetLike.Face K) :=
  TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K.toPreAbstractSimplicialComplex

private theorem card_le_of_isPureComplex {V : Type*} {K : AbstractSimplicialComplex V} {d : ℕ}
    (hPure : IsPureComplex K d) {σ : Finset V} (hσ : σ ∈ K) : σ.card ≤ d + 1 := by
  obtain ⟨τ, _, hστ, hτ⟩ := hPure σ hσ
  exact hτ ▸ Finset.card_le_card hστ

private theorem card_eq_of_isMaximalSimplex {V : Type*} {K : AbstractSimplicialComplex V} {d : ℕ}
    (hPure : IsPureComplex K d) {σ : Finset V} (hσ : IsMaximalSimplex K σ) : σ.card = d + 1 := by
  obtain ⟨τ, hτ, hστ, hcard⟩ := hPure σ hσ.1
  exact (hσ.2 hτ hστ) ▸ hcard

private theorem chain_card_injOn {V : Type*} {K : AbstractSimplicialComplex V}
    {ρ : Finset (TauCeti.SetLike.Face K)}
    (hρ : ρ ∈ SdComplex K) :
    Set.InjOn (fun a : TauCeti.SetLike.Face K ↦ a.1.card) (ρ : Set (TauCeti.SetLike.Face K)) := by
  classical
  intro a ha b hb hcard
  apply Subtype.ext
  rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
    hρ ha hb with h | h
  · exact Finset.eq_of_subset_of_card_le h hcard.ge
  · exact (Finset.eq_of_subset_of_card_le h hcard.le).symm

private theorem exists_face_between_of_chain {V : Type*}
    {K : AbstractSimplicialComplex V} {d : ℕ} (hPure : IsPureComplex K d)
    {ρ : Finset (TauCeti.SetLike.Face K)} (hρ : ρ ∈ SdComplex K)
    {m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ d + 1) (hno : ∀ a ∈ ρ, a.1.card ≠ m) :
    ∃ f : Finset V, f ∈ K ∧ f.card = m ∧ ∀ a ∈ ρ, a.1 ⊆ f ∨ f ⊆ a.1 := by
  classical
  let L := ρ.filter fun a ↦ a.1.card < m
  let R := ρ.filter fun a ↦ m < a.1.card
  have hpart : ∀ a ∈ ρ, a ∈ L ∨ a ∈ R := fun a ha ↦ by
    have hne := hno a ha
    rcases lt_trichotomy a.1.card m with hlt | heq | hgt
    · exact Or.inl (Finset.mem_filter.mpr ⟨ha, hlt⟩)
    · exact (hne heq).elim
    · exact Or.inr (Finset.mem_filter.mpr ⟨ha, hgt⟩)
  have hLR_sub : ∀ a ∈ L, ∀ b ∈ R, a.1 ⊆ b.1 := fun a ha b hb ↦ by
    have haρ : a ∈ ρ := (Finset.mem_filter.mp ha).1
    have hbρ : b ∈ ρ := (Finset.mem_filter.mp hb).1
    have hlt : a.1.card < b.1.card :=
      (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2
    rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
      hρ haρ hbρ with hab | hba
    · exact hab
    · exfalso
      have := Finset.card_le_card hba
      omega
  rcases L.eq_empty_or_nonempty with hL_emp | hL_ne
  · have hρ_ne : ρ.Nonempty :=
      (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mp hρ).1
    obtain ⟨x, hx⟩ := hρ_ne
    have hR_ne : R.Nonempty := ⟨x, (hpart x hx).resolve_left (by simp [hL_emp])⟩
    obtain ⟨b₀, hb₀R, hb₀_min⟩ := Finset.exists_min_image R (fun b ↦ b.1.card) hR_ne
    have hb₀ρ : b₀ ∈ ρ := (Finset.mem_filter.mp hb₀R).1
    have hm_lt : m < b₀.1.card := (Finset.mem_filter.mp hb₀R).2
    obtain ⟨f, hfb₀, hf_card⟩ := Finset.exists_subset_card_eq hm_lt.le
    have hf_ne : f.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨f, K.isRelLowerSet_faces.mem_of_le b₀.2 hfb₀ hf_ne, hf_card, fun a ha ↦ ?_⟩
    have haR : a ∈ R := (hpart a ha).resolve_left (by simp [hL_emp])
    rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
      hρ hb₀ρ ha with hb₀a | hab₀
    · exact Or.inr (hfb₀.trans hb₀a)
    · have heq : a.1 = b₀.1 := Finset.eq_of_subset_of_card_le hab₀ (hb₀_min a haR)
      exact Or.inr (heq ▸ hfb₀)
  · obtain ⟨a₀, ha₀L, ha₀_max⟩ := Finset.exists_max_image L (fun a ↦ a.1.card) hL_ne
    have ha₀ρ : a₀ ∈ ρ := (Finset.mem_filter.mp ha₀L).1
    have ha₀_lt : a₀.1.card < m := (Finset.mem_filter.mp ha₀L).2
    have ha_sub_a₀ : ∀ a ∈ L, a.1 ⊆ a₀.1 := fun a haL ↦ by
      have haρ : a ∈ ρ := (Finset.mem_filter.mp haL).1
      rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
        hρ haρ ha₀ρ with haa₀ | ha₀a
      · exact haa₀
      · exact (Finset.eq_of_subset_of_card_le ha₀a (ha₀_max a haL)).symm.subset
    rcases R.eq_empty_or_nonempty with hR_emp | hR_ne
    · obtain ⟨τ, hτ, ha₀τ, hτ_card⟩ := hPure a₀.1 a₀.2
      obtain ⟨f, ha₀f, hfτ, hf_card⟩ := Finset.exists_subsuperset_card_eq ha₀τ ha₀_lt.le (by omega)
      have hf_ne : f.Nonempty := Finset.card_pos.mp (by omega)
      refine ⟨f, K.isRelLowerSet_faces.mem_of_le hτ hfτ hf_ne, hf_card, fun a ha ↦ ?_⟩
      have haL : a ∈ L := (hpart a ha).resolve_right (by simp [hR_emp])
      exact Or.inl ((ha_sub_a₀ a haL).trans ha₀f)
    · obtain ⟨b₀, hb₀R, hb₀_min⟩ := Finset.exists_min_image R (fun b ↦ b.1.card) hR_ne
      have hb₀ρ : b₀ ∈ ρ := (Finset.mem_filter.mp hb₀R).1
      have hm_lt : m < b₀.1.card := (Finset.mem_filter.mp hb₀R).2
      have hb₀_sub_b : ∀ b ∈ R, b₀.1 ⊆ b.1 := fun b hbR ↦ by
        have hbρ : b ∈ ρ := (Finset.mem_filter.mp hbR).1
        rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
          hρ hb₀ρ hbρ with hb₀b | hbb₀
        · exact hb₀b
        · exact (Finset.eq_of_subset_of_card_le hbb₀ (hb₀_min b hbR)).symm.subset
      obtain ⟨f, ha₀f, hfb₀, hf_card⟩ :=
        Finset.exists_subsuperset_card_eq (hLR_sub a₀ ha₀L b₀ hb₀R) ha₀_lt.le hm_lt.le
      have hf_ne : f.Nonempty := Finset.card_pos.mp (by omega)
      refine ⟨f, K.isRelLowerSet_faces.mem_of_le b₀.2 hfb₀ hf_ne, hf_card, fun a ha ↦ ?_⟩
      rcases hpart a ha with haL | haR
      · exact Or.inl ((ha_sub_a₀ a haL).trans ha₀f)
      · exact Or.inr (hfb₀.trans (hb₀_sub_b a haR))

private theorem card_eq_of_isMaximalSimplex_sd {V : Type*}
    {K : AbstractSimplicialComplex V} {d : ℕ} (hPure : IsPureComplex K d)
    {ρ : Finset (TauCeti.SetLike.Face K)} (hρ : IsMaximalSimplex (SdComplex K) ρ) :
    ρ.card = d + 1 := by
  classical
  have himg_sub : ρ.image (fun a : TauCeti.SetLike.Face K ↦ a.1.card) ⊆ Finset.Icc 1 (d + 1) := by
    intro m hm
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (K.isRelLowerSet_faces.prop_of_mem a.2),
      card_le_of_isPureComplex hPure a.2⟩
  have hcard_le : ρ.card ≤ d + 1 := by
    calc
      ρ.card = (ρ.image (fun a : TauCeti.SetLike.Face K ↦ a.1.card)).card :=
        (Finset.card_image_of_injOn (chain_card_injOn hρ.1)).symm
      _ ≤ (Finset.Icc 1 (d + 1)).card := Finset.card_le_card himg_sub
      _ = d + 1 := by simp
  by_contra hne
  have hlt : (ρ.image (fun a : TauCeti.SetLike.Face K ↦ a.1.card)).card <
      (Finset.Icc 1 (d + 1)).card := by
    rw [Finset.card_image_of_injOn (chain_card_injOn hρ.1), Nat.card_Icc]
    omega
  obtain ⟨m, hmIcc, hm_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmIcc).1
  have hmd : m ≤ d + 1 := (Finset.mem_Icc.mp hmIcc).2
  have hno : ∀ a ∈ ρ, a.1.card ≠ m := fun a ha hcard ↦
    hm_not (Finset.mem_image.mpr ⟨a, ha, hcard⟩)
  obtain ⟨f, hfK, hf_card, hf_chain⟩ := exists_face_between_of_chain hPure hρ.1 hm1 hmd hno
  let v : TauCeti.SetLike.Face K := ⟨f, hfK⟩
  have hv_not : v ∉ ρ := fun hvρ ↦ hno v hvρ hf_card
  have hins_mem : insert v ρ ∈ SdComplex K := by
    rw [TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff']
    refine ⟨Finset.insert_nonempty v ρ, fun a ha b hb ↦ ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | haρ <;>
      rcases Finset.mem_insert.mp hb with rfl | hbρ
    · exact Or.inl Finset.Subset.rfl
    · exact (hf_chain b hbρ).symm
    · exact hf_chain a haρ
    · exact TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
        hρ.1 haρ hbρ
  have heq := hρ.2 hins_mem (Finset.subset_insert v ρ)
  exact hv_not (heq ▸ Finset.mem_insert_self v ρ)

private theorem isPureComplex_sd {V : Type*} [Finite V]
    {K : AbstractSimplicialComplex V} {d : ℕ} (hPure : IsPureComplex K d) :
    IsPureComplex (SdComplex K) d := by
  classical
  let _ := Fintype.ofFinite V
  intro ρ₀ hρ₀
  let S := (Finset.univ : Finset (Finset (TauCeti.SetLike.Face K))).filter
    (fun ρ ↦ ρ ∈ SdComplex K ∧ ρ₀ ⊆ ρ)
  have hSne : S.Nonempty := ⟨ρ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ₀, Finset.Subset.rfl⟩⟩
  obtain ⟨ρ, hρS, hρ_max⟩ := Finset.exists_max_image S Finset.card hSne
  obtain ⟨_, hρ_mem, hρ₀ρ⟩ := Finset.mem_filter.mp hρS
  have hmax : IsMaximalSimplex (SdComplex K) ρ := ⟨hρ_mem, fun τ hτ hρτ ↦ by
    have hτS : τ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ, hρ₀ρ.trans hρτ⟩
    exact Finset.eq_of_subset_of_card_le hρτ (hρ_max τ hτS)⟩
  exact ⟨ρ, hρ_mem, hρ₀ρ, card_eq_of_isMaximalSimplex_sd hPure hmax⟩

private def sdFaceOfPerm {V : Type*} {K : AbstractSimplicialComplex V} {d : ℕ}
    (σ : MaxSimp K) (π : Fin (d + 1) ≃ σ.1) (j : Fin (d + 1)) : TauCeti.SetLike.Face K :=
  ⟨(Finset.Iic j).map ⟨fun i ↦ (π i).1, fun a b h ↦ π.injective (Subtype.ext h)⟩,
    K.isRelLowerSet_faces.mem_of_le σ.2.1
      (fun x hx ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
        exact (π i).2)
      ⟨(π 0).1, Finset.mem_map.mpr ⟨0, Finset.mem_Iic.mpr (Fin.zero_le j), rfl⟩⟩⟩

private theorem card_sdFaceOfPerm {V : Type*} {K : AbstractSimplicialComplex V} {d : ℕ}
    (σ : MaxSimp K) (π : Fin (d + 1) ≃ σ.1) (j : Fin (d + 1)) :
    (sdFaceOfPerm σ π j).1.card = j.val + 1 := by
  simp [sdFaceOfPerm, Fin.card_Iic]

private noncomputable def sdPermToMaxSimp {V : Type*} [Finite V]
    {K : AbstractSimplicialComplex V} {d : ℕ} (hPure : IsPureComplex K d)
    (p : Σ σ : MaxSimp K, (Fin (d + 1) ≃ σ.1)) : MaxSimp (SdComplex K) := by
  classical
  let _ := Fintype.ofFinite V
  let ρ : Finset (TauCeti.SetLike.Face K) := Finset.univ.image (sdFaceOfPerm p.1 p.2)
  have hinj : Function.Injective (sdFaceOfPerm p.1 p.2) := fun j₁ j₂ h ↦ by
    have hc := congrArg (fun a : TauCeti.SetLike.Face K ↦ a.1.card) h
    rw [card_sdFaceOfPerm, card_sdFaceOfPerm] at hc
    exact Fin.ext (by omega)
  have hρ_mem : ρ ∈ SdComplex K := by
    rw [TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff']
    refine ⟨Finset.univ_nonempty.image _, fun a ha b hb ↦ ?_⟩
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hb
    rcases le_total j₁ j₂ with h | h
    · exact Or.inl (Finset.map_subset_map.mpr (Finset.Iic_subset_Iic.mpr h))
    · exact Or.inr (Finset.map_subset_map.mpr (Finset.Iic_subset_Iic.mpr h))
  have hρ_card : ρ.card = d + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  exact ⟨ρ, hρ_mem, fun τ hτ hρτ ↦
    Finset.eq_of_subset_of_card_le hρτ
      ((card_le_of_isPureComplex (isPureComplex_sd hPure) hτ).trans_eq hρ_card.symm)⟩

private theorem exists_face_card_of_maxSimpSd {V : Type*}
    {K : AbstractSimplicialComplex V} {d : ℕ} (hPure : IsPureComplex K d)
    (ρ : MaxSimp (SdComplex K)) (j : Fin (d + 1)) :
    ∃ a ∈ ρ.1, a.1.card = j.val + 1 := by
  classical
  have hρ_card : ρ.1.card = d + 1 := card_eq_of_isMaximalSimplex_sd hPure ρ.2
  have himg_eq : ρ.1.image (fun a : TauCeti.SetLike.Face K ↦ a.1.card) = Finset.Icc 1 (d + 1) := by
    refine Finset.eq_of_subset_of_card_le (fun m hm ↦ ?_) ?_
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (K.isRelLowerSet_faces.prop_of_mem a.2),
        card_le_of_isPureComplex hPure a.2⟩
    · rw [Finset.card_image_of_injOn (chain_card_injOn ρ.2.1), hρ_card, Nat.card_Icc]
      omega
  have hj : j.val + 1 ∈ Finset.Icc 1 (d + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← himg_eq] at hj
  exact Finset.mem_image.mp hj

private noncomputable def maxSimpSdFace {V : Type*}
    {K : AbstractSimplicialComplex V} {d : ℕ} (hPure : IsPureComplex K d)
    (ρ : MaxSimp (SdComplex K)) (j : Fin (d + 1)) : TauCeti.SetLike.Face K :=
  (exists_face_card_of_maxSimpSd hPure ρ j).choose

private theorem maxSimpSdFace_mem {V : Type*}
    {K : AbstractSimplicialComplex V} {d : ℕ} (hPure : IsPureComplex K d)
    (ρ : MaxSimp (SdComplex K)) (j : Fin (d + 1)) :
    maxSimpSdFace hPure ρ j ∈ ρ.1 :=
  (exists_face_card_of_maxSimpSd hPure ρ j).choose_spec.1

private theorem maxSimpSdFace_card {V : Type*}
    {K : AbstractSimplicialComplex V} {d : ℕ} (hPure : IsPureComplex K d)
    (ρ : MaxSimp (SdComplex K)) (j : Fin (d + 1)) :
    (maxSimpSdFace hPure ρ j).1.card = j.val + 1 :=
  (exists_face_card_of_maxSimpSd hPure ρ j).choose_spec.2

private theorem maxSimpSdFace_mono {V : Type*}
    {K : AbstractSimplicialComplex V} {d : ℕ} (hPure : IsPureComplex K d)
    (ρ : MaxSimp (SdComplex K)) {j₁ j₂ : Fin (d + 1)} (hj : j₁ ≤ j₂) :
    (maxSimpSdFace hPure ρ j₁).1 ⊆ (maxSimpSdFace hPure ρ j₂).1 := by
  rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
    ρ.2.1 (maxSimpSdFace_mem hPure ρ j₁) (maxSimpSdFace_mem hPure ρ j₂) with h | h
  · exact h
  · have hc := Finset.card_le_card h
    rw [maxSimpSdFace_card, maxSimpSdFace_card] at hc
    have heq_card : (maxSimpSdFace hPure ρ j₁).1.card = (maxSimpSdFace hPure ρ j₂).1.card := by
      rw [maxSimpSdFace_card, maxSimpSdFace_card]; omega
    exact (Finset.eq_of_subset_of_card_le h heq_card.le).symm.subset

private noncomputable def maxSimpSdTop {V : Type*}
    {K : AbstractSimplicialComplex V} {d : ℕ} (hPure : IsPureComplex K d)
    (ρ : MaxSimp (SdComplex K)) : MaxSimp K :=
  ⟨(maxSimpSdFace hPure ρ (Fin.last d)).1, (maxSimpSdFace hPure ρ (Fin.last d)).2,
    fun τ hτ hστ ↦ Finset.eq_of_subset_of_card_le hστ
      ((card_le_of_isPureComplex hPure hτ).trans_eq
        (by simp [maxSimpSdFace_card]))⟩

private noncomputable def maxSimpSdPerm {V : Type*}
    {K : AbstractSimplicialComplex V} {d : ℕ} (hPure : IsPureComplex K d)
    (ρ : MaxSimp (SdComplex K)) : Fin (d + 1) ≃ (maxSimpSdTop hPure ρ).1 := by
  classical
  have hex0 : ∃ v : V, (maxSimpSdFace hPure ρ 0).1 = {v} :=
    Finset.card_eq_one.mp (by simp [maxSimpSdFace_card])
  have hex_succ : ∀ m : Fin d, ∃ v : V,
      (maxSimpSdFace hPure ρ m.succ).1 \ (maxSimpSdFace hPure ρ m.castSucc).1 = {v} := fun m ↦ by
    refine Finset.card_eq_one.mp ?_
    rw [Finset.card_sdiff_of_subset (maxSimpSdFace_mono hPure ρ (Fin.castSucc_le_succ m)),
      maxSimpSdFace_card, maxSimpSdFace_card]
    simp
  let elem : Fin (d + 1) → (maxSimpSdTop hPure ρ).1 := Fin.cases
    ⟨hex0.choose, maxSimpSdFace_mono hPure ρ (Fin.zero_le _)
      (Eq.mp (congrArg (fun s ↦ hex0.choose ∈ s) hex0.choose_spec.symm)
        (Finset.mem_singleton_self hex0.choose))⟩
    (fun m ↦ ⟨(hex_succ m).choose, maxSimpSdFace_mono hPure ρ (Fin.le_last _)
      (Finset.sdiff_subset (Eq.mp (congrArg (fun s ↦ (hex_succ m).choose ∈ s)
        (hex_succ m).choose_spec.symm) (Finset.mem_singleton_self (hex_succ m).choose)))⟩)
  have helem_iic : ∀ j : Fin (d + 1),
      (Finset.Iic j).image (fun i ↦ (elem i).1) = (maxSimpSdFace hPure ρ j).1 := fun j ↦ by
    refine Fin.induction ?_ (fun m ih ↦ ?_) j
    · have hiic0 : Finset.Iic (0 : Fin (d + 1)) = {0} := by ext i; simp
      rw [hiic0, Finset.image_singleton]
      exact hex0.choose_spec.symm
    · have hiic_succ : Finset.Iic m.succ = insert m.succ (Finset.Iic m.castSucc) := by
        ext i
        simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_iff_val_le_val,
          Fin.val_succ, Fin.val_castSucc]
        omega
      rw [hiic_succ, Finset.image_insert, ih]
      change insert (hex_succ m).choose (maxSimpSdFace hPure ρ m.castSucc).1 =
        (maxSimpSdFace hPure ρ m.succ).1
      rw [← Finset.singleton_union, ← (hex_succ m).choose_spec,
        Finset.sdiff_union_of_subset (maxSimpSdFace_mono hPure ρ (Fin.castSucc_le_succ m))]
  have helem_inj : Function.Injective elem := fun i₁ i₂ heq ↦ by
    have hlast := helem_iic (Fin.last d)
    have hcard_eq : ((Finset.Iic (Fin.last d)).image (fun i ↦ (elem i).1)).card =
        (Finset.Iic (Fin.last d)).card := by
      rw [hlast]
      simp [maxSimpSdFace_card, Fin.card_Iic]
    exact Finset.card_image_iff.mp hcard_eq
      (Finset.mem_Iic.mpr (Fin.le_last i₁)) (Finset.mem_Iic.mpr (Fin.le_last i₂))
      (congrArg Subtype.val heq)
  have hcard_σ : Fintype.card (Fin (d + 1)) = Fintype.card (maxSimpSdTop hPure ρ).1 := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact (card_eq_of_isMaximalSimplex hPure (maxSimpSdTop hPure ρ).2).symm
  exact Equiv.ofBijective elem ((Fintype.bijective_iff_injective_and_card elem).mpr
    ⟨helem_inj, hcard_σ⟩)

private theorem sdFaceOfPerm_val {V : Type*} [DecidableEq V]
    {K : AbstractSimplicialComplex V} {d : ℕ}
    (σ : MaxSimp K) (π : Fin (d + 1) ≃ σ.1) (j : Fin (d + 1)) :
    (sdFaceOfPerm σ π j).1 = (Finset.Iic j).image (fun i ↦ (π i).1) := by
  ext v
  simp only [sdFaceOfPerm, Finset.mem_map, Finset.mem_image, Finset.mem_Iic]
  rfl

private theorem sdFaceOfPerm_maxSimpSd {V : Type*}
    {K : AbstractSimplicialComplex V} {d : ℕ} (hPure : IsPureComplex K d)
    (ρ : MaxSimp (SdComplex K)) (j : Fin (d + 1)) :
    sdFaceOfPerm (maxSimpSdTop hPure ρ) (maxSimpSdPerm hPure ρ) j = maxSimpSdFace hPure ρ j := by
  classical
  apply Subtype.ext
  rw [sdFaceOfPerm_val]
  have hex0 : ∃ v : V, (maxSimpSdFace hPure ρ 0).1 = {v} :=
    Finset.card_eq_one.mp (by simp [maxSimpSdFace_card])
  have hex_succ : ∀ m : Fin d, ∃ v : V,
      (maxSimpSdFace hPure ρ m.succ).1 \ (maxSimpSdFace hPure ρ m.castSucc).1 = {v} := fun m ↦ by
    refine Finset.card_eq_one.mp ?_
    rw [Finset.card_sdiff_of_subset (maxSimpSdFace_mono hPure ρ (Fin.castSucc_le_succ m)),
      maxSimpSdFace_card, maxSimpSdFace_card]
    simp
  have hperm0 : (maxSimpSdPerm hPure ρ 0).1 = hex0.choose := rfl
  have hperm_succ : ∀ m : Fin d, (maxSimpSdPerm hPure ρ m.succ).1 = (hex_succ m).choose :=
    fun _ ↦ rfl
  refine Fin.induction ?_ (fun m ih ↦ ?_) j
  · have hiic0 : Finset.Iic (0 : Fin (d + 1)) = {0} := by ext i; simp
    rw [hiic0, Finset.image_singleton, hperm0]
    exact hex0.choose_spec.symm
  · have hiic_succ : Finset.Iic m.succ = insert m.succ (Finset.Iic m.castSucc) := by
      ext i
      simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_iff_val_le_val,
        Fin.val_succ, Fin.val_castSucc]
      omega
    rw [hiic_succ, Finset.image_insert, ih, hperm_succ, ← Finset.singleton_union,
      ← (hex_succ m).choose_spec,
      Finset.sdiff_union_of_subset (maxSimpSdFace_mono hPure ρ (Fin.castSucc_le_succ m))]

private theorem sigma_equiv_ext {V : Type*} {K : AbstractSimplicialComplex V}
    {a b : MaxSimp K} {m : ℕ} (hab : a = b)
    (e₁ : Fin m ≃ a.1) (e₂ : Fin m ≃ b.1)
    (h : ∀ i : Fin m, (e₁ i).1 = (e₂ i).1) :
    (⟨a, e₁⟩ : Σ s : MaxSimp K, (Fin m ≃ s.1)) = ⟨b, e₂⟩ := by
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  cases hab
  exact Sigma.mk.inj_iff.mpr ⟨rfl, heq_of_eq (Equiv.ext fun i ↦ Subtype.ext (h i))⟩

private noncomputable def maxSimpSdEquiv {V : Type*} [Finite V]
    {K : AbstractSimplicialComplex V} {d : ℕ} (hPure : IsPureComplex K d) :
    MaxSimp (SdComplex K) ≃ Σ σ : MaxSimp K, (Fin (d + 1) ≃ σ.1) where
  toFun ρ := ⟨maxSimpSdTop hPure ρ, maxSimpSdPerm hPure ρ⟩
  invFun := sdPermToMaxSimp hPure
  left_inv ρ := by
    classical
    let _ := Fintype.ofFinite V
    apply Subtype.ext
    change Finset.univ.image (sdFaceOfPerm (maxSimpSdTop hPure ρ) (maxSimpSdPerm hPure ρ)) = ρ.1
    have hsub : Finset.univ.image
        (sdFaceOfPerm (maxSimpSdTop hPure ρ) (maxSimpSdPerm hPure ρ)) ⊆ ρ.1 := by
      intro a ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
      rw [sdFaceOfPerm_maxSimpSd]
      exact maxSimpSdFace_mem hPure ρ j
    have hinj : Function.Injective
        (sdFaceOfPerm (maxSimpSdTop hPure ρ) (maxSimpSdPerm hPure ρ)) := fun j₁ j₂ h ↦ by
      have hc := congrArg (fun a : TauCeti.SetLike.Face K ↦ a.1.card) h
      rw [card_sdFaceOfPerm, card_sdFaceOfPerm] at hc
      exact Fin.ext (by omega)
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
      card_eq_of_isMaximalSimplex_sd hPure ρ.2]
  right_inv := fun ⟨σ, π⟩ ↦ by
    classical
    let _ := Fintype.ofFinite V
    let ρ := sdPermToMaxSimp hPure ⟨σ, π⟩
    have hface_eq : ∀ j : Fin (d + 1), maxSimpSdFace hPure ρ j = sdFaceOfPerm σ π j := fun j ↦ by
      have hmem : maxSimpSdFace hPure ρ j ∈
          Finset.univ.image (sdFaceOfPerm σ π) := maxSimpSdFace_mem hPure ρ j
      obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp hmem
      have hc := congrArg (fun a : TauCeti.SetLike.Face K ↦ a.1.card) hj'
      rw [card_sdFaceOfPerm, maxSimpSdFace_card] at hc
      have hjj' : j' = j := Fin.ext (by omega)
      subst hjj'
      exact hj'.symm
    have htop : maxSimpSdTop hPure ρ = σ := by
      apply Subtype.ext
      change (maxSimpSdFace hPure ρ (Fin.last d)).1 = σ.1
      rw [hface_eq (Fin.last d), sdFaceOfPerm_val]
      ext v
      simp only [Finset.mem_image, Finset.mem_Iic, Fin.le_last, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (π i).2, fun hv ↦ ⟨π.symm ⟨v, hv⟩, by simp⟩⟩
    have hiic_eq : ∀ j : Fin (d + 1),
        (Finset.Iic j).image (fun k ↦ (maxSimpSdPerm hPure ρ k).1) =
          (Finset.Iic j).image (fun k ↦ (π k).1) := fun j ↦ by
      have h1 := congrArg Subtype.val (sdFaceOfPerm_maxSimpSd hPure ρ j)
      have h2 := congrArg Subtype.val (hface_eq j)
      rw [sdFaceOfPerm_val] at h1 h2
      exact h1.trans h2
    have hperm_inj : Function.Injective (fun k ↦ (maxSimpSdPerm hPure ρ k).1) :=
      fun a b h ↦ (maxSimpSdPerm hPure ρ).injective (Subtype.ext h)
    have hπ_inj : Function.Injective (fun k ↦ (π k).1) :=
      fun a b h ↦ π.injective (Subtype.ext h)
    have h_prefix : ∀ j : Fin (d + 1), ∀ k ≤ j,
        (maxSimpSdPerm hPure ρ k).1 = (π k).1 := fun j ↦ by
      refine Fin.induction ?_ (fun m ih ↦ ?_) j
      · intro k hk
        have hk0 : k = 0 := Fin.ext (by simpa using Fin.le_iff_val_le_val.mp hk)
        subst hk0
        have h0 := hiic_eq 0
        have hiic0 : Finset.Iic (0 : Fin (d + 1)) = {0} := by ext r; simp
        rw [hiic0, Finset.image_singleton, Finset.image_singleton] at h0
        exact Finset.singleton_injective h0
      · have hm := hiic_eq m.succ
        have hiic_succ : Finset.Iic m.succ = insert m.succ (Finset.Iic m.castSucc) := by
          ext r
          simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_iff_val_le_val,
            Fin.val_succ, Fin.val_castSucc]
          omega
        have himg_eq : (Finset.Iic m.castSucc).image (fun r ↦ (maxSimpSdPerm hPure ρ r).1) =
            (Finset.Iic m.castSucc).image (fun r ↦ (π r).1) :=
          Finset.image_congr fun r hr ↦ ih r (Finset.mem_Iic.mp hr)
        rw [hiic_succ, Finset.image_insert, Finset.image_insert, himg_eq] at hm
        set S_m := (Finset.Iic m.castSucc).image (fun r ↦ (π r).1)
        have hnot_mem : m.succ ∉ Finset.Iic m.castSucc := by
          simp [Fin.le_iff_val_le_val]
        have h1_not : (maxSimpSdPerm hPure ρ m.succ).1 ∉ S_m := by
          rw [← himg_eq, Finset.mem_image]
          rintro ⟨r, hr, hreq⟩
          exact hnot_mem ((hperm_inj hreq) ▸ hr)
        have hmem : (maxSimpSdPerm hPure ρ m.succ).1 ∈ insert (π m.succ).1 S_m := by
          rw [← hm]
          exact Finset.mem_insert_self _ _
        have hsucc_eq : (maxSimpSdPerm hPure ρ m.succ).1 = (π m.succ).1 :=
          (Finset.mem_insert.mp hmem).resolve_right h1_not
        intro k hk
        have hk_mem : k ∈ insert m.succ (Finset.Iic m.castSucc) :=
          hiic_succ ▸ Finset.mem_Iic.mpr hk
        rcases Finset.mem_insert.mp hk_mem with rfl | hk_cast
        · exact hsucc_eq
        · exact ih k (Finset.mem_Iic.mp hk_cast)
    exact sigma_equiv_ext htop (maxSimpSdPerm hPure ρ) π fun i ↦
      h_prefix (Fin.last d) i (Fin.le_last i)

private theorem card_maxSimp_sd {V : Type*} [Finite V]
    {K : AbstractSimplicialComplex V} {d : ℕ} (hPure : IsPureComplex K d)
    [Fintype (MaxSimp (SdComplex K))] [Fintype (MaxSimp K)] :
    Fintype.card (MaxSimp (SdComplex K)) = Fintype.card (MaxSimp K) * (d + 1).factorial := by
  classical
  rw [Fintype.card_congr (maxSimpSdEquiv hPure), Fintype.card_sigma]
  have hterm : ∀ σ : MaxSimp K, Fintype.card (Fin (d + 1) ≃ σ.1) = (d + 1).factorial := fun σ ↦ by
    have hcard : Fintype.card (Fin (d + 1)) = Fintype.card σ.1 := by
      rw [Fintype.card_fin, Fintype.card_coe]
      exact (card_eq_of_isMaximalSimplex hPure σ.2).symm
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hcard), Fintype.card_fin]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private theorem isPureComplex_top_fin (n : ℕ) :
    IsPureComplex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) n := fun σ _ ↦
  ⟨Finset.univ, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr Finset.univ_nonempty,
    Finset.subset_univ σ, by simp⟩

private theorem isPureComplex_iterSubdiv (n k : ℕ) :
    IsPureComplex (iterSubdivComplex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k) n := by
  induction k with
  | zero => exact isPureComplex_top_fin n
  | succ k ih => exact isPureComplex_sd ih

/-- Exact count of maximal simplices (facets) of $\mathrm{Sd}^k \sigma$:
$|\mathrm{MaxSimp}(\mathrm{Sd}^k \sigma)| = ((n + 1)!)^k$. -/
theorem card_maximalSubdivSimplex (n k : ℕ) :
    Fintype.card (MaximalSubdivSimplex n k) = ((n + 1).factorial) ^ k := by
  induction k with
  | zero =>
      rw [pow_zero, Fintype.card_eq_one_iff]
      refine ⟨⟨Finset.univ,
        ⟨TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr Finset.univ_nonempty,
          fun τ _ hsub ↦ Finset.eq_of_subset_of_card_le hsub (Finset.card_le_univ τ)⟩⟩, ?_⟩
      rintro ⟨σ, hσ⟩
      exact Subtype.ext (hσ.2 (TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
        Finset.univ_nonempty) (Finset.subset_univ σ))
  | succ k ih =>
      classical
      have hcard := card_maxSimp_sd (isPureComplex_iterSubdiv n k)
      have h1 : Fintype.card (MaximalSubdivSimplex n (k + 1)) =
          Fintype.card (MaxSimp (SdComplex
            (iterSubdivComplex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k))) :=
        Fintype.card_congr (Equiv.refl _)
      have h2 : Fintype.card (MaxSimp
          (iterSubdivComplex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k)) =
          Fintype.card (MaximalSubdivSimplex n k) :=
        Fintype.card_congr (Equiv.refl _)
      rw [h1, hcard, h2, ih, pow_succ]

private theorem exists_maximalSubdivSimplex_mem_aux (n k : ℕ) (x : SimapDomain n) :
    ∃ ρ : MaximalSubdivSimplex n k,
      x.1 ∈ convexHull ℝ
        ((ρ.1.image (subdivVertexEmbed (⊤ : AbstractSimplicialComplex (Fin (n + 1)))
          (enclosingSimplex n).points k) : Finset _) : Set _) := by
  classical
  let TopSimp : AbstractSimplicialComplex (Fin (n + 1)) := ⊤
  let Kk := iterSubdivComplex TopSimp k
  let emb := subdivVertexEmbed TopSimp (enclosingSimplex n).points k
  let Gk := subdivGeomComplex (enclosingSimplex n) k
  have hx_space : x.1 ∈ Gk.space := (subdivGeomComplex_space (enclosingSimplex n) k).symm ▸ x.2
  obtain ⟨τ_geom, hτ_geom, hx_τ⟩ := Gk.mem_space_iff.mp hx_space
  obtain ⟨τ, hτ, rfl⟩ := (subdivGeomComplex_faces (enclosingSimplex n) k τ_geom).mp hτ_geom
  let S := (Finset.univ : Finset (Finset (SubdivVertex TopSimp k))).filter
    (fun ρ ↦ ρ ∈ Kk ∧ τ ⊆ ρ)
  have hSne : S.Nonempty := ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ, Finset.Subset.rfl⟩⟩
  obtain ⟨ρ, hρS, hρ_max⟩ := Finset.exists_max_image S Finset.card hSne
  obtain ⟨_, hρ_mem, hτρ⟩ := Finset.mem_filter.mp hρS
  have hmax : IsMaximalSimplex Kk ρ := ⟨hρ_mem, fun σ hσ hρσ ↦ by
    have hσS : σ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ, hτρ.trans hρσ⟩
    exact Finset.eq_of_subset_of_card_le hρσ (hρ_max σ hσS)⟩
  refine ⟨⟨ρ, hmax⟩, convexHull_mono ?_ hx_τ⟩
  exact Finset.coe_subset.mpr (Finset.image_subset_image hτρ)

/-- Every point $x \in |\sigma|$ lies in at least one maximal simplex of $\mathrm{Sd}^k \sigma$. -/
theorem exists_maximalSubdivSimplex_mem (n k : ℕ) (x : SimapDomain n) :
    ∃ ρ : MaximalSubdivSimplex n k,
      x.1 ∈ convexHull ℝ
        ((ρ.1.image (subdivVertexEmbed (⊤ : AbstractSimplicialComplex (Fin (n + 1)))
          (enclosingSimplex n).points k) : Finset _) : Set _) :=
  exists_maximalSubdivSimplex_mem_aux n k x

/-- Chosen maximal simplex $\mu(x)$ of $\mathrm{Sd}^k \sigma$ containing $x \in |\sigma|$. -/
noncomputable def chosenMaxSimplex (n k : ℕ) (x : SimapDomain n) : MaximalSubdivSimplex n k :=
  (exists_maximalSubdivSimplex_mem n k x).choose

/-- Every point $x \in |\sigma|$ lies in the geometric simplex spanned by `chosenMaxSimplex n k x`.
-/
theorem mem_convexHull_chosenMaxSimplex (n k : ℕ) (x : SimapDomain n) :
    x.1 ∈ convexHull ℝ
      (((chosenMaxSimplex n k x).1.image
        (subdivVertexEmbed (⊤ : AbstractSimplicialComplex (Fin (n + 1)))
          (enclosingSimplex n).points k) : Finset _) : Set _) :=
  (exists_maximalSubdivSimplex_mem n k x).choose_spec

/-- Pre-softmax logits of the uncoupled simplex-wise perceptron model, where each maximal
simplex $\rho$ of $\mathrm{Sd}^k \sigma$ carries an independent local weight matrix. -/
noncomputable def uncoupledSimapLogits (n k C : ℕ)
    (Ω : (ρ : MaximalSubdivSimplex n k) → ρ.1 → Fin C → ℝ)
    (x : SimapDomain n) (c : Fin C) : ℝ :=
  ∑ v : (chosenMaxSimplex n k x).1,
    subdivBarycentricCoords n k x.1 v.1 * Ω (chosenMaxSimplex n k x) v c

/-- Definitional unfolding of `uncoupledSimapLogits`. -/
theorem uncoupledSimapLogits_def (n k C : ℕ)
    (Ω : (ρ : MaximalSubdivSimplex n k) → ρ.1 → Fin C → ℝ)
    (x : SimapDomain n) (c : Fin C) :
    uncoupledSimapLogits n k C Ω x c =
      ∑ v : (chosenMaxSimplex n k x).1,
        subdivBarycentricCoords n k x.1 v.1 * Ω (chosenMaxSimplex n k x) v c :=
  rfl

/-- Softmax output vector of the uncoupled simplex-wise perceptron model. -/
noncomputable def uncoupledSimapLayer (n k C : ℕ)
    (Ω : (ρ : MaximalSubdivSimplex n k) → ρ.1 → Fin C → ℝ)
    (x : SimapDomain n) : Fin C → ℝ :=
  softmax (uncoupledSimapLogits n k C Ω x)

/-- Definitional unfolding of `uncoupledSimapLayer`. -/
theorem uncoupledSimapLayer_def (n k C : ℕ)
    (Ω : (ρ : MaximalSubdivSimplex n k) → ρ.1 → Fin C → ℝ)
    (x : SimapDomain n) :
    uncoupledSimapLayer n k C Ω x = softmax (uncoupledSimapLogits n k C Ω x) :=
  rfl

/-- Binary decision-region concept class induced by the uncoupled simplex-wise perceptron model
with independent weight vectors on each maximal simplex of $\mathrm{Sd}^k \sigma$. -/
def uncoupledSimapBinaryClass (n k : ℕ) : Set (Set (SimapDomain n)) :=
  { S | ∃ Ω : (ρ : MaximalSubdivSimplex n k) → ρ.1 → Fin 2 → ℝ,
    S = { x : SimapDomain n |
      uncoupledSimapLayer n k 2 Ω x 0 < uncoupledSimapLayer n k 2 Ω x 1 } }

/-- Definitional unfolding of `uncoupledSimapBinaryClass`. -/
theorem uncoupledSimapBinaryClass_def (n k : ℕ) :
    uncoupledSimapBinaryClass n k =
      { S | ∃ Ω : (ρ : MaximalSubdivSimplex n k) → ρ.1 → Fin 2 → ℝ,
        S = { x : SimapDomain n |
          uncoupledSimapLayer n k 2 Ω x 0 < uncoupledSimapLayer n k 2 Ω x 1 } } :=
  rfl

private theorem mem_uncoupledSimapBinaryClass_iff (n k : ℕ) (S : Set (SimapDomain n)) :
    S ∈ uncoupledSimapBinaryClass n k ↔
      ∃ w : (ρ : MaximalSubdivSimplex n k) → ρ.1 → ℝ,
        S = { x : SimapDomain n |
          0 < ∑ v : (chosenMaxSimplex n k x).1,
            subdivBarycentricCoords n k x.1 v.1 * w (chosenMaxSimplex n k x) v } := by
  constructor
  · rintro ⟨Ω, rfl⟩
    refine ⟨fun ρ v ↦ Ω ρ v 1 - Ω ρ v 0, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, uncoupledSimapLayer_def, softmax_lt_softmax_iff,
      uncoupledSimapLogits_def, mul_sub, Finset.sum_sub_distrib, sub_pos]
  · rintro ⟨w, rfl⟩
    refine ⟨fun ρ v c ↦ if c = 1 then w ρ v else 0, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, uncoupledSimapLayer_def, softmax_lt_softmax_iff,
      uncoupledSimapLogits_def]
    simp

private noncomputable def uncoupledWitnessWeight (n : ℕ) {k : ℕ}
    (ρ : MaximalSubdivSimplex n k) (j u : ρ.1) : ℝ :=
  (if u = j then (1 / 2 : ℝ) else 0) + 1 / (2 * ((n : ℝ) + 1))

private theorem uncoupledWitnessWeight_pos (n : ℕ) {k : ℕ}
    (ρ : MaximalSubdivSimplex n k) (j u : ρ.1) :
    0 < uncoupledWitnessWeight n ρ j u := by
  dsimp only [uncoupledWitnessWeight]
  have h1 : (0 : ℝ) ≤ if u = j then 1 / 2 else 0 := by split_ifs <;> norm_num
  have h2 : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
  linarith

private theorem sum_uncoupledWitnessWeight (n : ℕ) {k : ℕ}
    (ρ : MaximalSubdivSimplex n k) (j : ρ.1) :
    ∑ u : ρ.1, uncoupledWitnessWeight n ρ j u = 1 := by
  classical
  have hcard : (Fintype.card ρ.1 : ℝ) = (n : ℝ) + 1 := by
    rw [Fintype.card_coe, card_eq_of_isMaximalSimplex (isPureComplex_iterSubdiv n k) ρ.2]
    push_cast
    ring
  simp only [uncoupledWitnessWeight, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hpos]
  ring

private noncomputable def uncoupledWitnessPointVal (n k : ℕ)
    (ρ : MaximalSubdivSimplex n k) (j : ρ.1) : EuclideanSpace ℝ (Fin n) :=
  ∑ u : ρ.1, uncoupledWitnessWeight n ρ j u •
    subdivVertexEmbed (⊤ : AbstractSimplicialComplex (Fin (n + 1)))
      (enclosingSimplex n).points k u.1

private theorem uncoupledWitnessPointVal_mem_face (n k : ℕ)
    (ρ : MaximalSubdivSimplex n k) (j : ρ.1) :
    uncoupledWitnessPointVal n k ρ j ∈ convexHull ℝ
      ((ρ.1.image (subdivVertexEmbed (⊤ : AbstractSimplicialComplex (Fin (n + 1)))
        (enclosingSimplex n).points k) : Finset _) : Set _) := by
  refine (convex_convexHull ℝ _).sum_mem
    (fun u _ ↦ (uncoupledWitnessWeight_pos n ρ j u).le)
    (sum_uncoupledWitnessWeight n ρ j) fun u _ ↦ ?_
  exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ u.2))

private theorem uncoupledWitnessPointVal_mem_domain (n k : ℕ)
    (ρ : MaximalSubdivSimplex n k) (j : ρ.1) :
    uncoupledWitnessPointVal n k ρ j ∈ SimapDomain n := by
  change _ ∈ (enclosingSimplex n).closedSimplex
  rw [← subdivGeomComplex_space (enclosingSimplex n) k]
  refine (subdivGeomComplex (enclosingSimplex n) k).convexHull_subset_space ?_
    (uncoupledWitnessPointVal_mem_face n k ρ j)
  exact (subdivGeomComplex_faces (enclosingSimplex n) k _).mpr ⟨ρ.1, ρ.2.1, rfl⟩

private noncomputable def uncoupledWitnessPoint (n k : ℕ)
    (ρ : MaximalSubdivSimplex n k) (j : ρ.1) : SimapDomain n :=
  ⟨uncoupledWitnessPointVal n k ρ j, uncoupledWitnessPointVal_mem_domain n k ρ j⟩

private theorem subdivBarycentricCoords_uncoupledWitnessPoint (n k : ℕ)
    (ρ : MaximalSubdivSimplex n k) (j : ρ.1)
    (v : SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k) :
    subdivBarycentricCoords n k (uncoupledWitnessPointVal n k ρ j) v =
      ∑ u : ρ.1, if u.1 = v then uncoupledWitnessWeight n ρ j u else 0 := by
  classical
  let TopSimp : AbstractSimplicialComplex (Fin (n + 1)) := ⊤
  let emb := subdivVertexEmbed TopSimp (enclosingSimplex n).points k
  let Gk := subdivGeomComplex (enclosingSimplex n) k
  let F := ρ.1.image emb
  have hF : F ∈ Gk.faces := (subdivGeomComplex_faces (enclosingSimplex n) k F).mpr ⟨ρ.1, ρ.2.1, rfl⟩
  have hxF := uncoupledWitnessPointVal_mem_face n k ρ j
  have hinj : Function.Injective emb := subdivVertexEmbed_top_injective (enclosingSimplex n) k
  let b : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦
    ∑ u : ρ.1, if emb u.1 = w then uncoupledWitnessWeight n ρ j u else 0
  have hb_emb : ∀ u₀ : ρ.1, b (emb u₀.1) = uncoupledWitnessWeight n ρ j u₀ := fun u₀ ↦ by
    dsimp only [b]
    rw [Finset.sum_eq_single u₀]
    · simp
    · intro u _ hu
      have hne : emb u.1 ≠ emb u₀.1 := fun h ↦ hu (Subtype.ext (hinj h))
      simp [hne]
    · intro hnot
      exact (hnot (Finset.mem_univ u₀)).elim
  have hb_supp : ∀ w ∉ F, b w = 0 := fun w hw ↦ by
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    split_ifs with heq
    · subst heq
      exact (hw (Finset.mem_image_of_mem emb u.2)).elim
    · rfl
  have hb_sum : ∑ w ∈ F, b w = 1 := by
    rw [Finset.sum_image hinj.injOn, ← Finset.sum_coe_sort ρ.1]
    simp_rw [hb_emb]
    exact sum_uncoupledWitnessWeight n ρ j
  have hb_comb : ∑ w ∈ F, b w • w = uncoupledWitnessPointVal n k ρ j := by
    rw [Finset.sum_image hinj.injOn, ← Finset.sum_coe_sort ρ.1]
    simp_rw [hb_emb]
    rfl
  have huniq := simplexBarycentricCoord_unique Gk hF hxF hb_supp hb_sum hb_comb
  have hcomplex := complexBarycentricCoord_eq_simplexBarycentricCoord Gk hF hxF
  change complexBarycentricCoord Gk (uncoupledWitnessPointVal n k ρ j) (emb v) = _
  rw [hcomplex, ← huniq]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases huv : u.1 = v
  · subst huv; simp
  · have hne : emb u.1 ≠ emb v := hinj.ne huv
    simp [huv, hne]

private theorem subdivBarycentricCoords_uncoupledWitnessPoint_mem (n k : ℕ)
    (ρ : MaximalSubdivSimplex n k) (j u : ρ.1) :
    subdivBarycentricCoords n k (uncoupledWitnessPointVal n k ρ j) u.1 =
      uncoupledWitnessWeight n ρ j u := by
  rw [subdivBarycentricCoords_uncoupledWitnessPoint]
  rw [Finset.sum_eq_single u]
  · simp
  · intro u' _ hu'
    have hne : u'.1 ≠ u.1 := fun h ↦ hu' (Subtype.ext h)
    simp [hne]
  · intro hnot
    exact (hnot (Finset.mem_univ u)).elim

private theorem chosenMaxSimplex_uncoupledWitnessPoint (n k : ℕ)
    (ρ : MaximalSubdivSimplex n k) (j : ρ.1) :
    chosenMaxSimplex n k (uncoupledWitnessPoint n k ρ j) = ρ := by
  let ρ' := chosenMaxSimplex n k (uncoupledWitnessPoint n k ρ j)
  have hxρ' := mem_convexHull_chosenMaxSimplex n k (uncoupledWitnessPoint n k ρ j)
  have hsub : ρ.1 ⊆ ρ'.1 := fun v hv ↦ by
    by_contra hv_not
    have hzero := subdivBarycentricCoords_eq_zero_of_notMem_face n k ρ'.2.1 hxρ' hv_not
    have hpos := uncoupledWitnessWeight_pos n ρ j ⟨v, hv⟩
    rw [← subdivBarycentricCoords_uncoupledWitnessPoint_mem n k ρ j ⟨v, hv⟩] at hpos
    change subdivBarycentricCoords n k (uncoupledWitnessPointVal n k ρ j) v = 0 at hzero
    linarith
  exact Subtype.ext (ρ.2.2 ρ'.2.1 hsub).symm

private theorem uncoupledWitnessPoint_injective (n k : ℕ) :
    Function.Injective (fun idx : Σ ρ : MaximalSubdivSimplex n k, ρ.1 ↦
      uncoupledWitnessPoint n k idx.1 idx.2) := by
  rintro ⟨ρ₁, j₁⟩ ⟨ρ₂, j₂⟩ heq
  have hρ : ρ₁ = ρ₂ := by
    have hc := congrArg (chosenMaxSimplex n k) heq
    rwa [chosenMaxSimplex_uncoupledWitnessPoint, chosenMaxSimplex_uncoupledWitnessPoint] at hc
  subst hρ
  have hval : uncoupledWitnessPointVal n k ρ₁ j₁ = uncoupledWitnessPointVal n k ρ₁ j₂ :=
    congrArg Subtype.val heq
  have hcoord := congrArg (fun x ↦ subdivBarycentricCoords n k x j₁.1) hval
  rw [subdivBarycentricCoords_uncoupledWitnessPoint_mem n k ρ₁ j₁ j₁,
    subdivBarycentricCoords_uncoupledWitnessPoint_mem n k ρ₁ j₂ j₁] at hcoord
  dsimp only [uncoupledWitnessWeight] at hcoord
  by_cases hj : j₁ = j₂
  · subst hj; rfl
  · exfalso
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      ite_eq_right (fun h ↦ (hj h).elim)] at hcoord
    linarith

private theorem uncoupled_chosen_sum_eq (n k : ℕ) (x : SimapDomain n)
    (ρ : MaximalSubdivSimplex n k) (hch : chosenMaxSimplex n k x = ρ)
    (w : (ρ : MaximalSubdivSimplex n k) → ρ.1 → ℝ) :
    (∑ v : (chosenMaxSimplex n k x).1,
      subdivBarycentricCoords n k x.1 v.1 * w (chosenMaxSimplex n k x) v) =
      ∑ u : ρ.1, subdivBarycentricCoords n k x.1 u.1 * w ρ u := by
  subst hch
  rfl

/-- Exact VC-dimension of the uncoupled simplex-wise perceptron model with independent linear
classifiers on each maximal simplex of $\mathrm{Sd}^k \sigma$: for all $n, k \in \mathbb{N}$,
$\mathrm{VC}(\mathcal{N}_{\mathrm{uncoupled}}^k) = ((n + 1)!)^k (n + 1)$. -/
theorem vcDimNat_uncoupledSimapBinaryClass (n k : ℕ) :
    vcDimNat (uncoupledSimapBinaryClass n k) = (((n + 1).factorial) ^ k * (n + 1) : ℕ) := by
  classical
  let Idx := Σ ρ : MaximalSubdivSimplex n k, ρ.1
  have hIdx_card : Fintype.card Idx = ((n + 1).factorial) ^ k * (n + 1) := by
    rw [Fintype.card_sigma]
    have hterm : ∀ ρ : MaximalSubdivSimplex n k, Fintype.card ρ.1 = n + 1 := fun ρ ↦ by
      rw [Fintype.card_coe, card_eq_of_isMaximalSimplex (isPureComplex_iterSubdiv n k) ρ.2]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, card_maximalSubdivSimplex]
  let witness : Idx → SimapDomain n := fun idx ↦ uncoupledWitnessPoint n k idx.1 idx.2
  let S : Finset (SimapDomain n) := Finset.univ.image witness
  have hScard : S.card = ((n + 1).factorial) ^ k * (n + 1) := by
    rw [Finset.card_image_of_injective _ (uncoupledWitnessPoint_injective n k),
      Finset.card_univ, hIdx_card]
  have hshat : ProbabilityTheory.ShattersSet (uncoupledSimapBinaryClass n k)
      (S : Set (SimapDomain n)) := by
    intro T hT
    let w : (ρ : MaximalSubdivSimplex n k) → ρ.1 → ℝ := fun ρ u ↦
      if uncoupledWitnessPoint n k ρ u ∈ T then 1 else -1
    obtain ⟨C, hC_mem, hC_eq⟩ : ∃ C ∈ uncoupledSimapBinaryClass n k,
        C = { x : SimapDomain n |
          0 < ∑ v : (chosenMaxSimplex n k x).1,
            subdivBarycentricCoords n k x.1 v.1 * w (chosenMaxSimplex n k x) v } :=
      ⟨_, (mem_uncoupledSimapBinaryClass_iff n k _).mpr ⟨w, rfl⟩, rfl⟩
    refine ⟨C, hC_mem, ?_⟩
    ext x
    rw [hC_eq, Set.mem_inter_iff]
    change x ∈ (S : Set (SimapDomain n)) ∧
      (0 < ∑ v : (chosenMaxSimplex n k x).1,
        subdivBarycentricCoords n k x.1 v.1 * w (chosenMaxSimplex n k x) v) ↔ x ∈ T
    have hscore_eval : ∀ (ρ : MaximalSubdivSimplex n k) (j : ρ.1),
        (∑ v : (chosenMaxSimplex n k (uncoupledWitnessPoint n k ρ j)).1,
          subdivBarycentricCoords n k (uncoupledWitnessPoint n k ρ j).1 v.1 *
            w (chosenMaxSimplex n k (uncoupledWitnessPoint n k ρ j)) v) =
          ∑ u : ρ.1, uncoupledWitnessWeight n ρ j u * w ρ u := fun ρ j ↦ by
      rw [uncoupled_chosen_sum_eq n k (uncoupledWitnessPoint n k ρ j) ρ
        (chosenMaxSimplex_uncoupledWitnessPoint n k ρ j) w]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      change subdivBarycentricCoords n k (uncoupledWitnessPointVal n k ρ j) u.1 * w ρ u = _
      rw [subdivBarycentricCoords_uncoupledWitnessPoint_mem n k ρ j u]
    have hmargin : ∀ (ρ : MaximalSubdivSimplex n k) (j : ρ.1),
        (uncoupledWitnessPoint n k ρ j ∈ T →
          0 < ∑ u : ρ.1, uncoupledWitnessWeight n ρ j u * w ρ u) ∧
        (uncoupledWitnessPoint n k ρ j ∉ T →
          ∑ u : ρ.1, uncoupledWitnessWeight n ρ j u * w ρ u < 0) := fun ρ j ↦ by
      have herase_card : ((Finset.univ : Finset ρ.1).erase j).card = n := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_coe,
          card_eq_of_isMaximalSimplex (isPureComplex_iterSubdiv n k) ρ.2]
        omega
      have hw_bounds : ∀ u : ρ.1, -1 ≤ w ρ u ∧ w ρ u ≤ 1 := fun u ↦ by
        dsimp only [w]; split_ifs <;> constructor <;> norm_num
      have hsplit : ∑ u : ρ.1, uncoupledWitnessWeight n ρ j u * w ρ u =
          ((1 / 2 : ℝ) + 1 / (2 * ((n : ℝ) + 1))) * w ρ j +
            ∑ u ∈ (Finset.univ : Finset ρ.1).erase j, (1 / (2 * ((n : ℝ) + 1))) * w ρ u := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        refine congrArg₂ (· + ·) (by simp [uncoupledWitnessWeight])
          (Finset.sum_congr rfl fun u hu ↦ ?_)
        simp [uncoupledWitnessWeight, (Finset.mem_erase.mp hu).1]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hinv : (0 : ℝ) ≤ 1 / (2 * ((n : ℝ) + 1)) := by positivity
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      constructor
      · intro hjT
        have hwj : w ρ j = 1 := by
          dsimp only [w]; rw [ite_eq_left_iff.mpr (fun h ↦ (h hjT).elim)]
        have hsum_ge : -((n : ℝ) / (2 * ((n : ℝ) + 1))) ≤
            ∑ u ∈ (Finset.univ : Finset ρ.1).erase j, (1 / (2 * ((n : ℝ) + 1))) * w ρ u := by
          calc
            -((n : ℝ) / (2 * ((n : ℝ) + 1))) =
                ∑ _u ∈ (Finset.univ : Finset ρ.1).erase j, (-(1 / (2 * ((n : ℝ) + 1)))) := by
              rw [Finset.sum_const, herase_card, nsmul_eq_mul]; ring
            _ ≤ ∑ u ∈ (Finset.univ : Finset ρ.1).erase j, (1 / (2 * ((n : ℝ) + 1))) * w ρ u :=
              Finset.sum_le_sum fun u _ ↦ by have := (hw_bounds u).1; nlinarith
        rw [hsplit, hwj, mul_one]
        have heq_m : (1 / 2 + 1 / (2 * ((n : ℝ) + 1))) + -((n : ℝ) / (2 * ((n : ℝ) + 1))) =
            1 / ((n : ℝ) + 1) := by field_simp [hne]; ring
        linarith
      · intro hjT
        have hwj : w ρ j = -1 := by
          dsimp only [w]; rw [ite_eq_right (fun h ↦ (hjT h).elim)]
        have hsum_le : ∑ u ∈ (Finset.univ : Finset ρ.1).erase j,
            (1 / (2 * ((n : ℝ) + 1))) * w ρ u ≤ (n : ℝ) / (2 * ((n : ℝ) + 1)) := by
          calc
            ∑ u ∈ (Finset.univ : Finset ρ.1).erase j, (1 / (2 * ((n : ℝ) + 1))) * w ρ u ≤
                ∑ _u ∈ (Finset.univ : Finset ρ.1).erase j, (1 / (2 * ((n : ℝ) + 1))) :=
              Finset.sum_le_sum fun u _ ↦ by have := (hw_bounds u).2; nlinarith
            _ = (n : ℝ) / (2 * ((n : ℝ) + 1)) := by
              rw [Finset.sum_const, herase_card, nsmul_eq_mul]; ring
        rw [hsplit, hwj]
        have heq_m : (1 / 2 + 1 / (2 * ((n : ℝ) + 1))) * (-1) + (n : ℝ) / (2 * ((n : ℝ) + 1)) =
            -(1 / ((n : ℝ) + 1)) := by field_simp [hne]; ring
        linarith
    constructor
    · rintro ⟨hxS, hxC⟩
      obtain ⟨⟨ρ, j⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxS)
      change 0 < ∑ v : (chosenMaxSimplex n k (uncoupledWitnessPoint n k ρ j)).1,
        subdivBarycentricCoords n k (uncoupledWitnessPoint n k ρ j).1 v.1 *
          w (chosenMaxSimplex n k (uncoupledWitnessPoint n k ρ j)) v at hxC
      rw [hscore_eval ρ j] at hxC
      by_contra hjT
      linarith [(hmargin ρ j).2 hjT]
    · intro hxT
      have hxS : x ∈ (S : Set (SimapDomain n)) := hT hxT
      obtain ⟨⟨ρ, j⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxS)
      refine ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨ρ, j⟩ : Idx))), ?_⟩
      change 0 < ∑ v : (chosenMaxSimplex n k (uncoupledWitnessPoint n k ρ j)).1,
        subdivBarycentricCoords n k (uncoupledWitnessPoint n k ρ j).1 v.1 *
          w (chosenMaxSimplex n k (uncoupledWitnessPoint n k ρ j)) v
      rw [hscore_eval ρ j]
      exact (hmargin ρ j).1 hxT
  have hle : ProbabilityTheory.HasVCDimLe (uncoupledSimapBinaryClass n k)
      (((n + 1).factorial) ^ k * (n + 1)) := by
    intro S' hS'_card
    let φ : SimapDomain n → Idx → ℝ := fun x idx ↦
      if h : idx.1 = chosenMaxSimplex n k x then
        subdivBarycentricCoords n k x.1 (h ▸ idx.2).1
      else 0
    refine not_shattersSet_linearThreshold (uncoupledSimapBinaryClass n k) S' φ
      (by rw [hIdx_card]; omega) ?_
    intro C hC
    obtain ⟨w, rfl⟩ := (mem_uncoupledSimapBinaryClass_iff n k C).mp hC
    refine ⟨fun idx ↦ w idx.1 idx.2, fun x _ ↦ ?_⟩
    change (0 < ∑ v : (chosenMaxSimplex n k x).1,
      subdivBarycentricCoords n k x.1 v.1 * w (chosenMaxSimplex n k x) v) ↔ _
    have hsum_eq : ∑ idx : Idx, φ x idx * w idx.1 idx.2 =
        ∑ v : (chosenMaxSimplex n k x).1,
          subdivBarycentricCoords n k x.1 v.1 * w (chosenMaxSimplex n k x) v := by
      rw [Fintype.sum_sigma]
      rw [Finset.sum_eq_single (chosenMaxSimplex n k x)]
      · refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp [φ]
      · intro ρ _ hρ
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        simp [φ, hρ]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    rw [hsum_eq]
  exact vcDimNat_eq_of_shatters_of_hasVCDimLe hScard hshat hle

end UncoupledVCDimension

/-! ### 3. Multi-Class and Binary Separation Within a Single Simplex -/

section SingleSimplexSeparation

private noncomputable def lemma37Point (t : ℝ) (ht : WithLp.toLp 2 ![t] ∈ unitHypercube 1) :
    SimapDomain 1 :=
  ⟨WithLp.toLp 2 ![t], unitHypercube_subset_enclosingSimplex 1 ht⟩

private theorem mem_unitHypercube_one_of_Icc {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    WithLp.toLp 2 ![t] ∈ unitHypercube 1 := by
  intro j
  fin_cases j
  simpa using ⟨h0, h1⟩

private def lemma37Weights :
    Matrix (SubdivVertex (⊤ : AbstractSimplicialComplex (Fin 2)) 0) (Fin 3) ℝ :=
  fun v c ↦
    let i : Fin 2 := v
    if i = 0 then (if c = 0 then 10 else if c = 1 then 6 else 0)
    else (if c = 0 then 0 else if c = 1 then 6 else 10)

private noncomputable def lemma37Label (x : SimapDomain 1) : Fin 3 :=
  if x.1 0 < 1 / 4 then 0 else if x.1 0 < 3 / 4 then 1 else 2

/-- Explicit counterexample at $n = 1, k = 0, C = 3$: with unconstrained weight matrices $\Omega$,
three distinct points $\{0, 1/2, 1\}$ in the single $1$-simplex $|\sigma| = [0, 1]$ can receive
pairwise distinct strict argmax classifications. -/
theorem lemma_3_7_counterexample :
    ∃ (Y : Finset (SimapDomain 1)) (label : SimapDomain 1 → Fin 3)
      (Ω : Matrix (SubdivVertex (⊤ : AbstractSimplicialComplex (Fin 2)) 0) (Fin 3) ℝ),
      Y.card = 1 + 2 ∧ Set.InjOn label (Y : Set (SimapDomain 1)) ∧
        ∀ x ∈ Y, StrictArgmaxClass (coupledSimapLayer 1 0 3 Ω x) (label x) := by
  let x₀ := lemma37Point 0 (mem_unitHypercube_one_of_Icc (by norm_num) (by norm_num))
  let x₁ := lemma37Point (1 / 2) (mem_unitHypercube_one_of_Icc (by norm_num) (by norm_num))
  let x₂ := lemma37Point 1 (mem_unitHypercube_one_of_Icc (by norm_num) (by norm_num))
  have hx₀_val : x₀.1 0 = 0 := by simp [x₀, lemma37Point]
  have hx₁_val : x₁.1 0 = 1 / 2 := by simp [x₁, lemma37Point]
  have hx₂_val : x₂.1 0 = 1 := by simp [x₂, lemma37Point]
  have h01 : x₀ ≠ x₁ := fun h ↦ by have := congrArg (fun x : SimapDomain 1 ↦ x.1 0) h; linarith
  have h02 : x₀ ≠ x₂ := fun h ↦ by have := congrArg (fun x : SimapDomain 1 ↦ x.1 0) h; linarith
  have h12 : x₁ ≠ x₂ := fun h ↦ by have := congrArg (fun x : SimapDomain 1 ↦ x.1 0) h; linarith
  have hl0 : lemma37Label x₀ = 0 := by
    dsimp only [lemma37Label]; rw [hx₀_val, ite_eq_left_iff.mpr (fun h ↦ by linarith)]
  have hl1 : lemma37Label x₁ = 1 := by
    dsimp only [lemma37Label]
    rw [hx₁_val, ite_eq_right (fun h ↦ by linarith), ite_eq_left_iff.mpr (fun h ↦ by linarith)]
  have hl2 : lemma37Label x₂ = 2 := by
    dsimp only [lemma37Label]
    rw [hx₂_val, ite_eq_right (fun h ↦ by linarith), ite_eq_right (fun h ↦ by linarith)]
  have hlogits : ∀ (x : SimapDomain 1) (c : Fin 3),
      coupledSimapLogits 1 0 3 lemma37Weights x c =
        (1 - x.1 0) * lemma37Weights (0 : Fin 2) c + x.1 0 * lemma37Weights (1 : Fin 2) c := by
    intro x c
    rw [coupledSimapLogits_apply]
    change ∑ v : Fin 2, subdivBarycentricCoords 1 0 x.1 v * lemma37Weights v c = _
    rw [Fin.sum_univ_two]
    have hb0 : subdivBarycentricCoords 1 0 x.1 (0 : Fin 2) = 1 - x.1 0 := by
      rw [subdivBarycentricCoords_zero_apply 1 x.2 (0 : Fin 2),
        enclosingBarycentricCoords_apply_zero, Fin.sum_univ_one]
      norm_num
    have hb1 : subdivBarycentricCoords 1 0 x.1 (1 : Fin 2) = x.1 0 := by
      change subdivBarycentricCoords 1 0 x.1 (0 : Fin 1).succ = _
      rw [subdivBarycentricCoords_zero_apply 1 x.2 (0 : Fin 1).succ,
        enclosingBarycentricCoords_apply_succ]
      norm_num
    rw [hb0, hb1]
  refine ⟨{x₀, x₁, x₂}, lemma37Label, lemma37Weights, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  · intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | rfl | (exfalso; simp only [hl0, hl1, hl2] at hab; exact absurd hab (by decide))
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · rw [hl0, coupledSimapLayer_def, strictArgmaxClass_softmax]
      intro c hc; rw [hlogits x₀ c, hlogits x₀ 0, hx₀_val]
      fin_cases c
      · exact (hc rfl).elim
      · simp [lemma37Weights]; norm_num
      · simp [lemma37Weights]
    · rw [hl1, coupledSimapLayer_def, strictArgmaxClass_softmax]
      intro c hc; rw [hlogits x₁ c, hlogits x₁ 1, hx₁_val]
      fin_cases c
      · simp [lemma37Weights]; norm_num
      · exact (hc rfl).elim
      · simp [lemma37Weights]; norm_num
    · rw [hl2, coupledSimapLayer_def, strictArgmaxClass_softmax]
      intro c hc; rw [hlogits x₂ c, hlogits x₂ 2, hx₂_val]
      fin_cases c
      · simp [lemma37Weights]
      · simp [lemma37Weights]; norm_num
      · exact (hc rfl).elim

/-- Sharp multi-class impossibility within a single simplex under one-hot simplicial-map rows:
if every row of $\Omega^k$ is a one-hot class vector $e_{c(v)}$, then no $n + 2$ points in a
single simplex $|\mu|$ of $\mathrm{Sd}^k \sigma$ can receive pairwise distinct strict argmax
classifications. -/
theorem not_correctlyClassified_of_oneHotRows {n k C : ℕ}
    (Ω : Matrix (SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k) (Fin C) ℝ)
    (hrow : ∀ v, ∃ c : Fin C, Ω v = oneHotLabel c)
    {μ : Finset (SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k)}
    (hμ : μ ∈ iterSubdivComplex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k)
    {Y : Finset (SimapDomain n)} (hYcard : Y.card = n + 2)
    (hYμ : ∀ x ∈ Y, x.1 ∈ convexHull ℝ
      ((μ.image (subdivVertexEmbed (⊤ : AbstractSimplicialComplex (Fin (n + 1)))
        (enclosingSimplex n).points k) : Finset _) : Set _))
    {label : SimapDomain n → Fin C} (hinj : Set.InjOn label (Y : Set (SimapDomain n))) :
    ¬ ∀ x ∈ Y, StrictArgmaxClass (coupledSimapLayer n k C Ω x) (label x) := by
  classical
  intro hclass
  let cls : SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k → Fin C :=
    fun v ↦ (hrow v).choose
  have hΩ_cls : ∀ v c, Ω v c = if c = cls v then 1 else 0 := fun v c ↦ by
    simpa [oneHotLabel_apply] using congrFun (hrow v).choose_spec c
  have hsub : Y.image label ⊆ μ.image cls := by
    intro c hc
    obtain ⟨x, hxY, rfl⟩ := Finset.mem_image.mp hc
    have hsum1 : ∑ v ∈ μ, subdivBarycentricCoords n k x.1 v = 1 := by
      rw [← sum_subdivBarycentricCoords n k x.2]
      exact Finset.sum_subset (Finset.subset_univ μ) fun v _ hv ↦
        subdivBarycentricCoords_eq_zero_of_notMem_face n k hμ (hYμ x hxY) hv
    have hex_pos : ∃ v ∈ μ, 0 < subdivBarycentricCoords n k x.1 v := by
      by_contra! hall
      linarith [Finset.sum_nonpos hall]
    obtain ⟨v₀, hv₀μ, hv₀_pos⟩ := hex_pos
    have hlogit_pos : ∀ c' : Fin C,
        coupledSimapLogits n k C Ω x c' =
          ∑ v ∈ μ, if c' = cls v then subdivBarycentricCoords n k x.1 v else 0 := fun c' ↦ by
      rw [coupledSimapLogits_apply, ← Finset.sum_subset (Finset.subset_univ μ) (fun v _ hv ↦ by
        rw [subdivBarycentricCoords_eq_zero_of_notMem_face n k hμ (hYμ x hxY) hv, zero_mul])]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hΩ_cls v c', mul_ite, mul_one, mul_zero]
    have hcls_v₀_pos : 0 < coupledSimapLogits n k C Ω x (cls v₀) := by
      rw [hlogit_pos (cls v₀), ← Finset.add_sum_erase μ _ hv₀μ]
      simp only [↓reduceIte]
      refine add_pos_of_pos_of_nonneg hv₀_pos (Finset.sum_nonneg fun v _ ↦ ?_)
      split_ifs
      · exact subdivBarycentricCoords_nonneg n k x.1 v
      · exact le_rfl
    have hlabel_pos : 0 < coupledSimapLogits n k C Ω x (label x) := by
      have harg := (strictArgmaxClass_softmax _ (label x)).mp (hclass x hxY)
      by_cases heq : cls v₀ = label x
      · rwa [← heq]
      · exact hcls_v₀_pos.trans (harg (cls v₀) heq)
    by_contra hnot
    have hzero : coupledSimapLogits n k C Ω x (label x) = 0 := by
      rw [hlogit_pos (label x)]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hne : label x ≠ cls v := fun h ↦ hnot (Finset.mem_image.mpr ⟨v, hv, h.symm⟩)
      simp [hne]
    linarith
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, hYcard] at hcard_le
  have hμ_le : (μ.image cls).card ≤ n + 1 :=
    (Finset.card_image_le).trans (card_le_of_isPureComplex (isPureComplex_iterSubdiv n k) hμ)
  omega

/-- Sharp binary shattering impossibility within a single simplex: no $n + 2$ points in a single
simplex $|\mu|$ of $\mathrm{Sd}^k \sigma$ can be shattered by the binary SIMAP layer
$\mathcal{N}^k$. -/
theorem not_shattered_within_simplex {n k : ℕ}
    {μ : Finset (SubdivVertex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k)}
    (hμ : μ ∈ iterSubdivComplex (⊤ : AbstractSimplicialComplex (Fin (n + 1))) k)
    {Y : Finset (SimapDomain n)} (hYcard : Y.card = n + 2)
    (hYμ : ∀ x ∈ Y, x.1 ∈ convexHull ℝ
      ((μ.image (subdivVertexEmbed (⊤ : AbstractSimplicialComplex (Fin (n + 1)))
        (enclosingSimplex n).points k) : Finset _) : Set _)) :
    ¬ ProbabilityTheory.ShattersSet (coupledSimapBinaryClass n k) (Y : Set (SimapDomain n)) := by
  have hμ_le : Fintype.card μ < Y.card := by
    rw [Fintype.card_coe, hYcard]
    have := card_le_of_isPureComplex (isPureComplex_iterSubdiv n k) hμ
    omega
  refine not_shattersSet_linearThreshold (coupledSimapBinaryClass n k) Y
    (fun x (v : μ) ↦ subdivBarycentricCoords n k x.1 v.1) hμ_le ?_
  intro C hC
  obtain ⟨w, rfl⟩ := (mem_coupledSimapBinaryClass_iff n k C).mp hC
  refine ⟨fun v : μ ↦ w v.1, fun x hxY ↦ ?_⟩
  change (0 < ∑ v, subdivBarycentricCoords n k x.1 v * w v) ↔
    (0 < ∑ v : μ, subdivBarycentricCoords n k x.1 v.1 * w v.1)
  have hsum : ∑ v, subdivBarycentricCoords n k x.1 v * w v =
      ∑ v : μ, subdivBarycentricCoords n k x.1 v.1 * w v.1 := by
    rw [Finset.sum_coe_sort μ (fun v ↦ subdivBarycentricCoords n k x.1 v * w v)]
    exact (Finset.sum_subset (Finset.subset_univ μ) fun v _ hv ↦ by
      rw [subdivBarycentricCoords_eq_zero_of_notMem_face n k hμ (hYμ x hxY) hv, zero_mul]).symm
  rw [hsum]

end SingleSimplexSeparation

end Papers.arxiv_2403_15083
