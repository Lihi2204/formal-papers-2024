module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Khorunzhiy, "Limit theorems for walks
   and triangles on Erdős-Rényi random graphs with large interaction radius", arXiv:2407.11667,
   https://arxiv.org/abs/2407.11667. Original paper copyright (c) 2026 O. Khorunzhiy, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2407_11667.GraphRiemannSums
public import Papers.arxiv_2407_11667.Regimes
public import Papers.arxiv_2407_11667.WalkDiagrams
public import Papers.arxiv_2407_11667.WalkTreeEnumeration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Walk Cumulant Asymptotics Across Dense, Dilute, and Sparse Regimes

This module proves the Section 4 diagram-weight and family-weight asymptotic lemmas (Lemmas 4.1
and 4.2), the main walk cumulant convergence theorems (Theorems 2.1 and 2.2), Remarks 1, 2, and 3
of Section 2 (constant-concentration sparse regime, classical `ψ = 0, R = N` Erdős–Rényi
specialization, and small-order dilute polynomials `(2.20)`), and concrete discrepancy
witnesses on `benchmarkProfile` for the literal printed expressions `(2.12)–(2.13)` and `(2.20)`
under standard Lean axioms (`arXiv:2407.11667`).

## Main declarations

- `Papers.«arxiv-2407.11667».walkFamilyWeight`,
  `Papers.«arxiv-2407.11667».walkDiagramSpatialIntegral`,
  `Papers.«arxiv-2407.11667».diluteWalkCumulantLimit`,
  `Papers.«arxiv-2407.11667».diluteWalkCumulantLimitZero`.
- `Papers.«arxiv-2407.11667».tendsto_walkDiagramWeight_div`,
  `Papers.«arxiv-2407.11667».walkDiagramSpatialIntegral_isTreeDiagram`,
  `Papers.«arxiv-2407.11667».tendsto_treeWalkDiagramWeight_div`: Lemma 4.2 (`(4.7)–(4.8)`).
- `Papers.«arxiv-2407.11667».tendsto_walkFamilyWeight_dense_ratio`,
  `Papers.«arxiv-2407.11667».tendsto_walkFamilyWeight_dilute_ratio`,
  `Papers.«arxiv-2407.11667».tendsto_walkFamilyWeight_sparse_ratio`: Lemma 4.1 (`(4.2)–(4.4)`).
- `Papers.«arxiv-2407.11667».tendsto_cumulant_openWalkCount_zero_dense`,
  `Papers.«arxiv-2407.11667».tendsto_cumulant_openWalkCount_zero_dilute`,
  `Papers.«arxiv-2407.11667».tendsto_cumulant_openWalkCount_zero_sparse`:
  Theorem 2.1 (`(2.8)–(2.10)`).
- `Papers.«arxiv-2407.11667».tendsto_cumulant_openWalkCount_one_dense`,
  `Papers.«arxiv-2407.11667».tendsto_cumulant_openWalkCount_one_dilute`,
  `Papers.«arxiv-2407.11667».tendsto_cumulant_openWalkCount_one_sparse`:
  Theorem 2.2 (`(2.15)–(2.17)`).
- `Papers.«arxiv-2407.11667».tendsto_cumulant_openWalkCount_constantConcSparse`: Section 2 Remark 1.
- `Papers.«arxiv-2407.11667».tendsto_cumulant_openWalkCount_zeroProfile_dense`,
  `Papers.«arxiv-2407.11667».tendsto_cumulant_openWalkCount_zeroProfile_dilute`,
  `Papers.«arxiv-2407.11667».tendsto_cumulant_openWalkCount_zeroProfile_sparse`: Section 2 Remark 2.
- `Papers.«arxiv-2407.11667».diluteWalkCumulantLimit_one_two`,
  `Papers.«arxiv-2407.11667».diluteWalkCumulantLimit_two_two`,
  `Papers.«arxiv-2407.11667».diluteWalkCumulantLimit_one_two_ne_printed`,
  `Papers.«arxiv-2407.11667».diluteWalkCumulantLimit_two_two_ne_printed`,
  `Papers.«arxiv-2407.11667».printedDiluteWalkPolyZero_one_two_ne`,
  `Papers.«arxiv-2407.11667».printedDiluteWalkPolyZero_two_two_ne`: Section 2 Remark 3 and
  discrepancy witnesses for `(2.12)–(2.13)` and `(2.20)`.

## Source correspondence

`LTWT-06-26.tex`:
- Section 2, Theorem 2.1 (`(2.8)–(2.13)`), Theorem 2.2 (`(2.15)–(2.19)`), Remarks 1–3 (`(2.20)`).
- Section 4, `(4.1)–(4.4)` (Lemma 4.1), `(4.7)–(4.8)` (Lemma 4.2), `(4.17)–(4.26)`.

## Formalization notes

- In `(2.12)–(2.13)`, the printed polynomial `∑_{l=1}^{k(q-1)+1} s^l ϕ_k^{(q,l)}` with
  `ϕ_k^{(q,l)} = 2^{k-1} V_0^{l-k+1} (l-k+1)^{k-2} ∑_{r_1+⋯+r_k=l} ∏ r_i T^{(q)}(r_i)` shifts the
  degree of `s` by `1` at `k = 1` (`s^2 V_0^2 + s V_0` instead of `s V_0^2 + V_0`) and omits
  non-maximal tree gluings where two contracted walks share more than one edge without creating
  cycles (missing `2 V_0^2` at `(k, q) = (2, 2)`). `diluteWalkCumulantLimitZero` defines the exact
  tree-diagram polynomial `∑_{D : Tree(k,q)} s^{E(D)-1} V_0^{E(D)}`.
- In `(2.20)`, the printed expressions `Ξ_1^{(2,2)}(s) = s V_1 + V_2` and
  `Ξ_2^{(2,2)}(s) = 8 s^2 V_1^2 V_2 + 8 s V_1 V_3 + 2 V_4` omit the exponent `2` on `V_1^2` at
  `k = 1` and omit `2 s V_2^2` at `k = 2`.
-/

public section

namespace Papers.arxiv_2407_11667

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped BigOperators

/-! ### 1. Asymptotic Regime Helpers and Walk-Family Definitions -/

private lemma tendsto_finset_sum {α ι : Type*} {l : Filter ι} (s : Finset α)
    {f : α → ι → ℝ} {g : α → ℝ} (h : ∀ a ∈ s, Tendsto (f a) l (𝓝 (g a))) :
    Tendsto (fun i ↦ ∑ a ∈ s, f a i) l (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

/-- Under `Tendsto n l atTop` and `R i / N_i → 0`, one also has `R i / (n i : ℝ) → 0`. -/
theorem tendsto_div_nat_of_div_vertexCard {ι : Type*} {l : Filter ι} {n : ι → ℕ} {R : ι → ℝ}
    (hn : Tendsto n l atTop)
    (hRN : Tendsto (fun i ↦ R i / (Fintype.card (Vertex (n i)) : ℝ)) l (𝓝 0)) :
    Tendsto (fun i ↦ R i / (n i : ℝ)) l (𝓝 0) := by
  have hev : ∀ᶠ i in l, R i / (n i : ℝ) =
      (R i / (Fintype.card (Vertex (n i)) : ℝ)) * (2 + ((n i : ℝ))⁻¹) := by
    filter_upwards [hn (eventually_ge_atTop 1)] with i hi
    have hi1 : 1 ≤ n i := hi
    have hn0 : (n i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [vertexCard_real]; field_simp [hn0]
  rw [tendsto_congr' hev, show (0 : ℝ) = 0 * (2 + 0) by ring]
  exact hRN.mul (tendsto_const_nhds.add (tendsto_natCast_atTop_atTop.comp hn).inv_tendsto_atTop)

/-- In `IsLargeRadiusLimit l n c R`, `R i / (n i : ℝ) → 0`. -/
theorem IsLargeRadiusLimit.tendsto_div_nat {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ}
    (h : IsLargeRadiusLimit l n c R) :
    Tendsto (fun i ↦ R i / (n i : ℝ)) l (𝓝 0) :=
  tendsto_div_nat_of_div_vertexCard h.1 h.2.2.2.1

/-- In `IsLargeRadiusLimit l n c R`, `(Fintype.card (Vertex (n i)) : ℝ) → ∞`. -/
theorem IsLargeRadiusLimit.tendsto_vertexCard_atTop {ι : Type*} {l : Filter ι} {n : ι → ℕ}
    {c R : ι → ℝ} (h : IsLargeRadiusLimit l n c R) :
    Tendsto (fun i ↦ (Fintype.card (Vertex (n i)) : ℝ)) l atTop := by
  simp_rw [vertexCard_real]
  exact ((tendsto_natCast_atTop_atTop.comp h.1).const_mul_atTop two_pos).atTop_add
    tendsto_const_nhds

/-- In `IsConstantConcSparseRegime l n c₀ R`, `R i / (n i : ℝ) → 0`. -/
theorem IsConstantConcSparseRegime.tendsto_div_nat {ι : Type*} {l : Filter ι} {n : ι → ℕ}
    {c₀ : ℝ} {R : ι → ℝ} (h : IsConstantConcSparseRegime l n c₀ R) :
    Tendsto (fun i ↦ R i / (n i : ℝ)) l (𝓝 0) :=
  tendsto_div_nat_of_div_vertexCard h.2.1 h.2.2.2

/-- In `IsConstantConcSparseRegime l n c₀ R`, `c₀ / N_i → 0`. -/
theorem IsConstantConcSparseRegime.tendsto_c_div_card {ι : Type*} {l : Filter ι} {n : ι → ℕ}
    {c₀ : ℝ} {R : ι → ℝ} (h : IsConstantConcSparseRegime l n c₀ R) :
    Tendsto (fun i ↦ c₀ / (Fintype.card (Vertex (n i)) : ℝ)) l (𝓝 0) := by
  have hN : Tendsto (fun i ↦ (Fintype.card (Vertex (n i)) : ℝ)) l atTop := by
    simp_rw [vertexCard_real]
    exact ((tendsto_natCast_atTop_atTop.comp h.2.1).const_mul_atTop two_pos).atTop_add
      tendsto_const_nhds
  exact tendsto_const_nhds.div_atTop hN

/-- In `IsConstantConcSparseRegime l n c₀ R`, `c₀ * R i / N_i → 0`. -/
theorem IsConstantConcSparseRegime.tendsto_c_mul_R_div_card {ι : Type*} {l : Filter ι}
    {n : ι → ℕ} {c₀ : ℝ} {R : ι → ℝ} (h : IsConstantConcSparseRegime l n c₀ R) :
    Tendsto (fun i ↦ c₀ * R i / (Fintype.card (Vertex (n i)) : ℝ)) l (𝓝 0) := by
  simpa [mul_div_assoc, mul_zero] using tendsto_const_nhds.mul h.2.2.2

/-- Total diagram weight `𝒲_{N,c,R}(𝒟) = ∑_{D ∈ F} W_{N,c,R}(D)` of a finite family `F` of walk
diagrams (`(4.1)`). -/
noncomputable def walkFamilyWeight {k q : ℕ} (n : ℕ) (c R α : ℝ) (ψ : ℝ → ℝ)
    (F : Finset (WalkDiagram k q)) : ℝ :=
  ∑ D ∈ F, walkDiagramWeight n c R α ψ D

/-- Definitional unfolding of `walkFamilyWeight`. -/
theorem walkFamilyWeight_def {k q : ℕ} (n : ℕ) (c R α : ℝ) (ψ : ℝ → ℝ)
    (F : Finset (WalkDiagram k q)) :
    walkFamilyWeight n c R α ψ F = ∑ D ∈ F, walkDiagramWeight n c R α ψ D := by
  unfold walkFamilyWeight; rfl

/-- Continuum spatial integral `w^{(α)}(D)` attached to a normalized walk diagram `D` (`(4.8)`). -/
noncomputable def walkDiagramSpatialIntegral {k q : ℕ} (α : ℝ) (ψ : ℝ → ℝ)
    (D : WalkDiagram k q) : ℝ :=
  if hV : 1 ≤ D.V then
    let eFin : Fin D.V ≃ Fin ((D.V - 1) + 1) := finCongr (by omega)
    graphSpatialIntegral α ψ (D.graph.map eFin.toEmbedding) (fun e' ↦ D.mult (e'.map eFin.symm))
  else 0

/-- Definitional unfolding of `walkDiagramSpatialIntegral`. -/
theorem walkDiagramSpatialIntegral_def {k q : ℕ} (α : ℝ) (ψ : ℝ → ℝ) (D : WalkDiagram k q) :
    walkDiagramSpatialIntegral α ψ D =
      if hV : 1 ≤ D.V then
        let eFin : Fin D.V ≃ Fin ((D.V - 1) + 1) := finCongr (by omega)
        graphSpatialIntegral α ψ (D.graph.map eFin.toEmbedding)
          (fun e' ↦ D.mult (e'.map eFin.symm))
      else 0 := by
  unfold walkDiagramSpatialIntegral; rfl

/-- Exact dilute walk cumulant polynomial `Ξ_k^{(q,2)}(s) = ∑_{D : Tree(k,q)} s^{E(D)-1} ∏ V_{m(e)}`
(`(2.16)`). -/
noncomputable def diluteWalkCumulantLimit (V : ℕ → ℝ) (k q : ℕ) (s : ℝ) : ℝ :=
  ∑ D ∈ Finset.univ.filter (WalkDiagram.IsTreeDiagram (k := k) (q := q)),
    s ^ (D.graph.edgeFinset.card - 1) * ∏ e ∈ D.graph.edgeFinset, V (D.mult e)

/-- Definitional unfolding of `diluteWalkCumulantLimit`. -/
theorem diluteWalkCumulantLimit_def (V : ℕ → ℝ) (k q : ℕ) (s : ℝ) :
    diluteWalkCumulantLimit V k q s =
      ∑ D ∈ Finset.univ.filter (WalkDiagram.IsTreeDiagram (k := k) (q := q)),
        s ^ (D.graph.edgeFinset.card - 1) * ∏ e ∈ D.graph.edgeFinset, V (D.mult e) := by
  unfold diluteWalkCumulantLimit; rfl

/-- Exact homogeneous dilute walk cumulant polynomial `Φ_k^{(q,2)}(s)` (`(2.9)`, `(2.12)`
repaired). -/
noncomputable def diluteWalkCumulantLimitZero (V₀ : ℝ) (k q : ℕ) (s : ℝ) : ℝ :=
  diluteWalkCumulantLimit (fun _ ↦ V₀) k q s

/-- Definitional unfolding of `diluteWalkCumulantLimitZero`. -/
theorem diluteWalkCumulantLimitZero_def (V₀ : ℝ) (k q : ℕ) (s : ℝ) :
    diluteWalkCumulantLimitZero V₀ k q s = diluteWalkCumulantLimit (fun _ ↦ V₀) k q s := by
  unfold diluteWalkCumulantLimitZero; rfl

/-- At `s = 0`, `diluteWalkCumulantLimit V k q 0` evaluates to the sparse limit
`2^{k - 1} V_{k q}` (`1 ≤ k`, `1 ≤ q`). -/
theorem diluteWalkCumulantLimit_zero_right {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) (V : ℕ → ℝ) :
    diluteWalkCumulantLimit V k q 0 = (2 : ℝ) ^ (k - 1) * V (k * q) := by
  classical
  rw [diluteWalkCumulantLimit_def, ← sum_minWalkTreeDiagrams_prod_mult hk hq V]
  have hsub : Finset.univ.filter (WalkDiagram.IsMinTreeDiagram (k := k) (q := q)) ⊆
      Finset.univ.filter (WalkDiagram.IsTreeDiagram (k := k) (q := q)) := fun D hD ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ D, (Finset.mem_filter.mp hD).2.isTreeDiagram⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun D hD ↦ ?_
    have hm := (D.isMinTreeDiagram_iff.mp (Finset.mem_filter.mp hD).2).2.2
    rw [hm]; simp
  · intro D hDT hnotMin
    have hT : D.IsTreeDiagram := (Finset.mem_filter.mp hDT).2
    have hE_ne1 : D.graph.edgeFinset.card ≠ 1 := fun h1 ↦ hnotMin <| Finset.mem_filter.mpr
      ⟨Finset.mem_univ D, D.isMinTreeDiagram_iff.mpr
        ⟨(D.isTreeDiagram_iff.mp hT).1, by have := (D.isTreeDiagram_iff.mp hT).2; omega, h1⟩⟩
    have hE_ge1 : 1 ≤ D.graph.edgeFinset.card := D.one_le_edgeCard hk hq
    rw [zero_pow (by omega : D.graph.edgeFinset.card - 1 ≠ 0), zero_mul]

/-- Strict positivity of `diluteWalkCumulantLimit (profileMomentAlpha α ψ) k q s` for `1 ≤ k`,
`1 ≤ q`, `0 ≤ α`, `0 ≤ s`, and valid profile moments (`α = 0 ∨ HasAllProfileMoments ψ`). -/
theorem diluteWalkCumulantLimit_pos {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) {α s : ℝ}
    (hα : 0 ≤ α) (hs : 0 ≤ s) {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : α = 0 ∨ HasAllProfileMoments ψ) :
    0 < diluteWalkCumulantLimit (profileMomentAlpha α ψ) k q s := by
  classical
  have hVp : ∀ m : ℕ, 0 < profileMomentAlpha α ψ m := fun m ↦
    profileMomentAlpha_pos hψ hα (hmom.elim Or.inl (fun h ↦ Or.inr (Or.inr h)))
  have hsub : Finset.univ.filter (WalkDiagram.IsMinTreeDiagram (k := k) (q := q)) ⊆
      Finset.univ.filter (WalkDiagram.IsTreeDiagram (k := k) (q := q)) := fun D hD ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ D, (Finset.mem_filter.mp hD).2.isTreeDiagram⟩
  have hmin_pos : 0 < ∑ D ∈ Finset.univ.filter (WalkDiagram.IsMinTreeDiagram (k := k) (q := q)),
      s ^ (D.graph.edgeFinset.card - 1) * ∏ e ∈ D.graph.edgeFinset,
        profileMomentAlpha α ψ (D.mult e) := by
    have hcongr : ∀ D ∈ Finset.univ.filter (WalkDiagram.IsMinTreeDiagram (k := k) (q := q)),
        s ^ (D.graph.edgeFinset.card - 1) *
          (∏ e ∈ D.graph.edgeFinset, profileMomentAlpha α ψ (D.mult e)) =
        ∏ e ∈ D.graph.edgeFinset, profileMomentAlpha α ψ (D.mult e) := fun D hD ↦ by
      rw [(D.isMinTreeDiagram_iff.mp (Finset.mem_filter.mp hD).2).2.2]; simp
    rw [Finset.sum_congr rfl hcongr, sum_minWalkTreeDiagrams_prod_mult hk hq]
    exact mul_pos (by positivity) (hVp _)
  exact hmin_pos.trans_le <| Finset.sum_le_sum_of_subset_of_nonneg hsub fun D _ _ ↦
    mul_nonneg (pow_nonneg hs _) (Finset.prod_nonneg fun _ _ ↦ (hVp _).le)

/-! ### 2. Lemma 4.2 (`(4.7)–(4.8)`): Diagram Riemann-Sum Limit and Tree Factorization -/

/-- **Connected walk-diagram normalized Riemann-sum limit**: for any e-connected
`D : WalkDiagram k q` (`1 ≤ k`, `1 ≤ q`),
`((c / N)^E * N * R^{V - 1})⁻¹ * walkDiagramWeight n c R α ψ D` converges to
`walkDiagramSpatialIntegral α ψ D`. -/
theorem tendsto_walkDiagramWeight_div {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    {D : WalkDiagram k q} (hD : D.IsEConnected) {α : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ}
    (hn : Tendsto n l atTop) (hR : Tendsto R l atTop)
    (hRN : Tendsto (fun i ↦ R i / (Fintype.card (Vertex (n i)) : ℝ)) l (𝓝 0))
    (hc_ne : ∀ᶠ i in l, c i ≠ 0) :
    Tendsto (fun i ↦
      ((c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ D.graph.edgeFinset.card *
        (Fintype.card (Vertex (n i)) : ℝ) * (R i) ^ (D.V - 1))⁻¹ *
        walkDiagramWeight (n i) (c i) (R i) α ψ D)
      l (𝓝 (walkDiagramSpatialIntegral α ψ D)) := by
  classical
  have hV2 : 2 ≤ D.V := D.two_le_V hk hq
  have hV1 : 1 ≤ D.V := by omega
  let eFin : Fin D.V ≃ Fin ((D.V - 1) + 1) := finCongr (by omega)
  let G' : SimpleGraph (Fin ((D.V - 1) + 1)) := D.graph.map eFin.toEmbedding
  let mult' : Sym2 (Fin ((D.V - 1) + 1)) → ℕ := fun e' ↦ D.mult (e'.map eFin.symm)
  have hG'_conn : G'.Connected :=
    (SimpleGraph.Iso.connected_iff (SimpleGraph.Iso.map eFin D.graph)).mp
      (D.graph_connected_of_isEConnected hk hD)
  have hmom' : ∀ e' ∈ G'.edgeSet, α = 0 ∨ mult' e' = 0 ∨ HasAllProfileMoments ψ :=
    fun _ _ ↦ hmom.elim Or.inl (fun h ↦ Or.inr (Or.inr h))
  have hlim := tendsto_connectedGraph_embedding_sum_div G' hG'_conn hψ mult' hmom' hn hR
    (tendsto_div_nat_of_div_vertexCard hn hRN)
  have hsp : walkDiagramSpatialIntegral α ψ D = graphSpatialIntegral α ψ G' mult' := by
    rw [walkDiagramSpatialIntegral_def]; simp only [hV1, ↓reduceDIte]; rfl
  rw [hsp]
  have hmap_fin : G'.edgeFinset = D.graph.edgeFinset.map eFin.toEmbedding.sym2Map := by
    ext e'; induction e' using Sym2.ind with | _ u' v' =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_map]
    constructor
    · rintro ⟨_, u, v, hadj, rfl, rfl⟩; exact ⟨s(u, v), hadj, rfl⟩
    · rintro ⟨e, he, hmap⟩; induction e using Sym2.ind with | _ u v =>
      have hadj : D.graph.Adj u v := he
      rcases Sym2.eq_iff.mp hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨eFin.injective.ne (D.graph.ne_of_adj hadj), u, v, hadj, rfl, rfl⟩
      · exact ⟨eFin.injective.ne (D.graph.ne_of_adj hadj.symm), v, u, hadj.symm, rfl, rfl⟩
  refine hlim.congr' ?_
  filter_upwards [hc_ne, hR (eventually_ge_atTop 1)] with i hci hRi
  have hN_ne : (Fintype.card (Vertex (n i)) : ℝ) ≠ 0 := vertexCard_ne_zero (n i)
  have hp_ne : (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ D.graph.edgeFinset.card ≠ 0 :=
    pow_ne_zero _ (div_ne_zero hci hN_ne)
  rw [walkDiagramWeight_def]
  have hsum_eq : (∑ s : Fin D.V ↪ Vertex (n i),
      ∏ e ∈ D.graph.edgeFinset, (c i / (Fintype.card (Vertex (n i)) : ℝ)) *
        sym2EdgeKernel α ψ (D.mult e) (R i) (fun v ↦ (s v : ℤ)) e) =
      (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ D.graph.edgeFinset.card *
        ∑ s' : (Fin ((D.V - 1) + 1) ↪ Set.Icc (-(n i : ℤ)) (n i)),
          ∏ e' ∈ G'.edgeFinset,
            sym2EdgeKernel α ψ (mult' e') (R i) (fun w ↦ (s' w : ℤ)) e' := by
    let eEmb : (Fin D.V ↪ Vertex (n i)) ≃ (Fin ((D.V - 1) + 1) ↪ Set.Icc (-(n i : ℤ)) (n i)) :=
      { toFun := fun s ↦ eFin.symm.toEmbedding.trans s
        invFun := fun s' ↦ eFin.toEmbedding.trans s'
        left_inv := fun s ↦ by ext v; simp
        right_inv := fun s' ↦ by ext w; simp }
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv eEmb _ _ fun s ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, hmap_fin, Finset.prod_map]
    congr 1; refine Finset.prod_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ u v =>
    dsimp [eEmb, mult']; simp [sym2EdgeKernel_mk]
  rw [hsum_eq, ← vertexCard_real (n i)]
  have hR_ne : (R i) ^ (D.V - 1) ≠ 0 := pow_ne_zero _ (zero_lt_one.trans_le hRi).ne'
  field_simp [hp_ne, hN_ne, hR_ne]

/-- **Tree factorization `(4.8)` (Lemma 4.2)**: for any tree-type walk diagram `D` (`1 ≤ k`,
`1 ≤ q`), `walkDiagramSpatialIntegral α ψ D` equals
`∏ e ∈ D.graph.edgeFinset, profileMomentAlpha α ψ (D.mult e)`. -/
theorem walkDiagramSpatialIntegral_isTreeDiagram {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    {D : WalkDiagram k q} (hT : D.IsTreeDiagram) {α : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ) :
    walkDiagramSpatialIntegral α ψ D =
      ∏ e ∈ D.graph.edgeFinset, profileMomentAlpha α ψ (D.mult e) := by
  classical
  have hV2 : 2 ≤ D.V := D.two_le_V hk hq
  have hV1 : 1 ≤ D.V := by omega
  let eFin : Fin D.V ≃ Fin ((D.V - 1) + 1) := finCongr (by omega)
  let G' : SimpleGraph (Fin ((D.V - 1) + 1)) := D.graph.map eFin.toEmbedding
  let mult' : Sym2 (Fin ((D.V - 1) + 1)) → ℕ := fun e' ↦ D.mult (e'.map eFin.symm)
  have hG'_tree : G'.IsTree :=
    (SimpleGraph.Iso.isTree_iff (SimpleGraph.Iso.map eFin D.graph)).mp
      ((D.isTreeDiagram_iff_isTree hk).mp hT).2
  have hmom' : ∀ e' ∈ G'.edgeSet, α = 0 ∨ mult' e' = 0 ∨ HasAllProfileMoments ψ :=
    fun _ _ ↦ hmom.elim Or.inl (fun h ↦ Or.inr (Or.inr h))
  rw [walkDiagramSpatialIntegral_def]
  simp only [hV1, ↓reduceDIte]
  rw [graphSpatialIntegral_isTree α hψ G' hG'_tree mult' hmom']
  have hmap_fin : G'.edgeFinset = D.graph.edgeFinset.map eFin.toEmbedding.sym2Map := by
    ext e'; induction e' using Sym2.ind with | _ u' v' =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_map]
    constructor
    · rintro ⟨_, u, v, hadj, rfl, rfl⟩; exact ⟨s(u, v), hadj, rfl⟩
    · rintro ⟨e, he, hmap⟩; induction e using Sym2.ind with | _ u v =>
      have hadj : D.graph.Adj u v := he
      rcases Sym2.eq_iff.mp hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨eFin.injective.ne (D.graph.ne_of_adj hadj), u, v, hadj, rfl, rfl⟩
      · exact ⟨eFin.injective.ne (D.graph.ne_of_adj hadj.symm), v, u, hadj.symm, rfl, rfl⟩
  rw [hmap_fin, Finset.prod_map]; refine Finset.prod_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v => dsimp [mult']; simp

/-- **Lemma 4.2 (`(4.7)`)**: for any tree-type walk diagram `D` (`1 ≤ k`, `1 ≤ q`),
`(N * ((c / N) * R)^E)⁻¹ * walkDiagramWeight n c R α ψ D` converges to
`∏ e, profileMomentAlpha α ψ (D.mult e)`. -/
theorem tendsto_treeWalkDiagramWeight_div {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    {D : WalkDiagram k q} (hT : D.IsTreeDiagram) {α : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ}
    (hn : Tendsto n l atTop) (hR : Tendsto R l atTop)
    (hRN : Tendsto (fun i ↦ R i / (Fintype.card (Vertex (n i)) : ℝ)) l (𝓝 0))
    (hc_ne : ∀ᶠ i in l, c i ≠ 0) :
    Tendsto (fun i ↦
      ((Fintype.card (Vertex (n i)) : ℝ) *
        ((c i / (Fintype.card (Vertex (n i)) : ℝ)) * R i) ^ D.graph.edgeFinset.card)⁻¹ *
        walkDiagramWeight (n i) (c i) (R i) α ψ D)
      l (𝓝 (∏ e ∈ D.graph.edgeFinset, profileMomentAlpha α ψ (D.mult e))) := by
  obtain ⟨hc, hVE⟩ := D.isTreeDiagram_iff.mp hT
  have hVE_sub : D.V - 1 = D.graph.edgeFinset.card := by omega
  rw [← walkDiagramSpatialIntegral_isTreeDiagram hk hq hT hψ hmom]
  refine (tendsto_walkDiagramWeight_div hk hq hc hψ hmom hn hR hRN hc_ne).congr fun i ↦ ?_
  rw [hVE_sub, mul_pow]; congr 1; congr 1; ring

/-! ### 3. Order Decomposition and Lemma 4.1 (`(4.2)–(4.4)`) -/

private lemma walk_order_identity {V E : ℕ} (hV2 : 2 ≤ V) (hVE : V ≤ E + 1)
    {c R N : ℝ} (hN : N ≠ 0) :
    (c / N) ^ E * N * R ^ (V - 1) =
      (c * R) * (c * R / N) ^ (V - 2) * (c / N) ^ (E + 1 - V) := by
  have hexp_c : (V - 2) + (E + 1 - V) + 1 = E := by omega
  have hexp_R : (V - 2) + 1 = V - 1 := by omega
  have hexp_N : (V - 2) + (E + 1 - V) + 1 = E := by omega
  rw [div_pow, div_pow, div_pow, mul_pow]
  field_simp [hN]
  have hc_pow : c * c ^ (V - 2) * c ^ (E + 1 - V) = c ^ E := by
    calc c * c ^ (V - 2) * c ^ (E + 1 - V)
        = c ^ ((V - 2) + (E + 1 - V) + 1) := by rw [pow_add, pow_add, pow_one]; ring
      _ = c ^ E := by rw [hexp_c]
  have hR_pow : R * R ^ (V - 2) = R ^ (V - 1) := by
    rw [mul_comm, ← pow_succ, hexp_R]
  have hN_pow : N * (N ^ (V - 2) * N ^ (E + 1 - V)) = N ^ E := by
    calc N * (N ^ (V - 2) * N ^ (E + 1 - V))
        = N ^ ((V - 2) + (E + 1 - V) + 1) := by rw [pow_add, pow_add, pow_one]; ring
      _ = N ^ E := by rw [hexp_N]
  calc c ^ E * N * R ^ (V - 1) * N ^ (V - 2) * N ^ (E + 1 - V)
      = c ^ E * R ^ (V - 1) * (N * (N ^ (V - 2) * N ^ (E + 1 - V))) := by ring
    _ = c ^ E * R ^ (V - 1) * N ^ E := by rw [hN_pow]
    _ = (c * c ^ (V - 2) * c ^ (E + 1 - V)) * (R * R ^ (V - 2)) * N ^ E := by
        rw [hc_pow, hR_pow]
    _ = N ^ E * c * R * c ^ (V - 2) * R ^ (V - 2) * c ^ (E + 1 - V) := by ring

private lemma tendsto_walkDiagramWeight_dense_nonMax_zero {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    {D : WalkDiagram k q} (hD : D.IsEConnected) (hnotMax : ¬ D.IsMaxTreeDiagram)
    {α : ℝ} {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ} (hreg : IsDenseWalkRegime l n c R) :
    Tendsto (fun i ↦
      ((c i * R i) * (c i * R i / (Fintype.card (Vertex (n i)) : ℝ)) ^ (k * (q - 1)))⁻¹ *
        walkDiagramWeight (n i) (c i) (R i) α ψ D) l (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_walkDiagramWeight_le hk hq hD hψ hmom
  have hV2 : 2 ≤ D.V := D.two_le_V hk hq
  have hVE : D.V ≤ D.graph.edgeFinset.card + 1 := D.V_le_edgeCard_add_one hk hD
  have hE_max : D.graph.edgeFinset.card ≤ k * (q - 1) + 1 := D.edgeCard_le_max hk hq hD
  have hV_lt : D.V < k * (q - 1) + 2 := by
    have hle : D.V ≤ k * (q - 1) + 2 := by omega
    exact lt_of_le_of_ne hle fun hEq ↦ hnotMax ((D.isMaxTreeDiagram_iff hk hq).mpr ⟨hD, hEq⟩)
  have hgap : 1 ≤ k * (q - 1) - (D.V - 2) := by omega
  set m : ℕ := k * (q - 1) - (D.V - 2)
  set d : ℕ := D.graph.edgeFinset.card + 1 - D.V
  have hu_top := hreg.2
  have hp_zero := hreg.1.2.2.2.2
  have hdom : Tendsto (fun i ↦ C *
      ((c i * R i / (Fintype.card (Vertex (n i)) : ℝ)) ^ m)⁻¹ *
      (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ d) l (𝓝 0) := by
    have h1 : Tendsto (fun i ↦ ((c i * R i / (Fintype.card (Vertex (n i)) : ℝ)) ^ m)⁻¹)
        l (𝓝 0) := ((tendsto_pow_atTop (by omega : m ≠ 0)).comp hu_top).inv_tendsto_atTop
    rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
    · simp only [hd0, pow_zero, mul_one]
      conv_rhs => rw [show (0 : ℝ) = C * 0 by ring]
      exact tendsto_const_nhds.mul h1
    · rw [show (0 : ℝ) = C * 0 * 0 by ring]
      exact (tendsto_const_nhds.mul h1).mul (by simpa [zero_pow hd_pos.ne'] using hp_zero.pow d)
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [hreg.1.2.1 (eventually_gt_atTop 0), hreg.1.2.2.1 (eventually_ge_atTop 1)]
    with i hci hRi
  have hci_pos : 0 < c i := hci
  have hRi1 : 1 ≤ R i := hRi
  have hR_pos : 0 < R i := zero_lt_one.trans_le hRi1
  have hN_pos : 0 < (Fintype.card (Vertex (n i)) : ℝ) := vertexCard_pos (n i)
  have hu_pos : 0 < c i * R i / (Fintype.card (Vertex (n i)) : ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
  calc ((c i * R i) * (c i * R i / (Fintype.card (Vertex (n i)) : ℝ)) ^ (k * (q - 1)))⁻¹ *
        |walkDiagramWeight (n i) (c i) (R i) α ψ D|
      ≤ ((c i * R i) * (c i * R i / (Fintype.card (Vertex (n i)) : ℝ)) ^ (k * (q - 1)))⁻¹ *
          (C * ((c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ D.graph.edgeFinset.card *
            (Fintype.card (Vertex (n i)) : ℝ) * (R i) ^ (D.V - 1))) := by
        gcongr; linarith [hC (n i) (c i) (R i) hci_pos.le hRi1]
    _ = C * ((c i * R i / (Fintype.card (Vertex (n i)) : ℝ)) ^ m)⁻¹ *
          (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ d := by
        rw [walk_order_identity hV2 hVE hN_pos.ne']
        have hm_add : (D.V - 2) + m = k * (q - 1) := by dsimp [m]; omega
        rw [← hm_add, pow_add]
        field_simp [hci_pos.ne', hR_pos.ne', hu_pos.ne']
        rfl

private lemma tendsto_walkDiagramWeight_dilute_nonTree_zero {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    {D : WalkDiagram k q} (hD : D.IsEConnected) (hnotTree : ¬ D.IsTreeDiagram)
    {α s : ℝ} {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ}
    (hc_pos : ∀ᶠ i in l, 0 < c i) (hR : Tendsto R l atTop)
    (hp : Tendsto (fun i ↦ c i / (Fintype.card (Vertex (n i)) : ℝ)) l (𝓝 0))
    (hu : Tendsto (fun i ↦ c i * R i / (Fintype.card (Vertex (n i)) : ℝ)) l (𝓝 s)) :
    Tendsto (fun i ↦ (c i * R i)⁻¹ * walkDiagramWeight (n i) (c i) (R i) α ψ D) l (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_walkDiagramWeight_le hk hq hD hψ hmom
  have hV2 : 2 ≤ D.V := D.two_le_V hk hq
  have hVE : D.V ≤ D.graph.edgeFinset.card + 1 := D.V_le_edgeCard_add_one hk hD
  have hVE_ne : D.V ≠ D.graph.edgeFinset.card + 1 := fun hEq ↦
    hnotTree (D.isTreeDiagram_iff.mpr ⟨hD, hEq⟩)
  set d : ℕ := D.graph.edgeFinset.card + 1 - D.V
  have hd_pos : 1 ≤ d := by dsimp [d]; omega
  have hdom : Tendsto (fun i ↦ C *
      (c i * R i / (Fintype.card (Vertex (n i)) : ℝ)) ^ (D.V - 2) *
      (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ d) l (𝓝 0) := by
    rw [show (0 : ℝ) = C * s ^ (D.V - 2) * 0 by ring]
    exact (tendsto_const_nhds.mul (hu.pow (D.V - 2))).mul
      (by simpa [zero_pow (by omega : d ≠ 0)] using hp.pow d)
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [hc_pos, hR (eventually_ge_atTop 1)] with i hci hRi
  have hR_pos : 0 < R i := zero_lt_one.trans_le hRi
  have hN_pos : 0 < (Fintype.card (Vertex (n i)) : ℝ) := vertexCard_pos (n i)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hci hR_pos))]
  calc (c i * R i)⁻¹ * |walkDiagramWeight (n i) (c i) (R i) α ψ D|
      ≤ (c i * R i)⁻¹ * (C * ((c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ D.graph.edgeFinset.card *
          (Fintype.card (Vertex (n i)) : ℝ) * (R i) ^ (D.V - 1))) := by
        gcongr; linarith [hC (n i) (c i) (R i) hci.le hRi]
    _ = C * (c i * R i / (Fintype.card (Vertex (n i)) : ℝ)) ^ (D.V - 2) *
          (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ d := by
        rw [walk_order_identity hV2 hVE hN_pos.ne']
        field_simp [hci.ne', hR_pos.ne']
        rfl

/-- **Normalized dense family-weight convergence**: both the e-connected family weight and the
maximal tree-diagram family weight, divided by `(c R) (c R / N)^{k(q-1)}`, converge to
`denseWalkCumulantLimitOne (profileMomentAlpha α ψ) k q`. -/
theorem tendsto_walkFamilyWeight_dense_div {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    {α : ℝ} {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ} (hreg : IsDenseWalkRegime l n c R) :
    Tendsto (fun i ↦
      ((c i * R i) * (c i * R i / (Fintype.card (Vertex (n i)) : ℝ)) ^ (k * (q - 1)))⁻¹ *
        walkFamilyWeight (n i) (c i) (R i) α ψ
          (Finset.univ.filter (WalkDiagram.IsMaxTreeDiagram (k := k) (q := q))))
      l (𝓝 (denseWalkCumulantLimitOne (profileMomentAlpha α ψ) k q)) ∧
    Tendsto (fun i ↦
      ((c i * R i) * (c i * R i / (Fintype.card (Vertex (n i)) : ℝ)) ^ (k * (q - 1)))⁻¹ *
        walkFamilyWeight (n i) (c i) (R i) α ψ
          (Finset.univ.filter (WalkDiagram.IsEConnected (k := k) (q := q))))
      l (𝓝 (denseWalkCumulantLimitOne (profileMomentAlpha α ψ) k q)) := by
  classical
  have hc_ne : ∀ᶠ i in l, c i ≠ 0 := by
    filter_upwards [hreg.1.2.1 (eventually_gt_atTop 0)] with i hi using hi.ne'
  have hmax_lim : Tendsto (fun i ↦
      ((c i * R i) * (c i * R i / (Fintype.card (Vertex (n i)) : ℝ)) ^ (k * (q - 1)))⁻¹ *
        walkFamilyWeight (n i) (c i) (R i) α ψ
          (Finset.univ.filter (WalkDiagram.IsMaxTreeDiagram (k := k) (q := q))))
      l (𝓝 (denseWalkCumulantLimitOne (profileMomentAlpha α ψ) k q)) := by
    rw [← sum_maxWalkTreeDiagrams_prod_mult hk hq (profileMomentAlpha α ψ)]
    simp_rw [walkFamilyWeight_def, Finset.mul_sum]
    refine tendsto_finset_sum _ fun D hD ↦ ?_
    have hDmax : D.IsMaxTreeDiagram := (Finset.mem_filter.mp hD).2
    have hE : D.graph.edgeFinset.card = k * (q - 1) + 1 := (D.isMaxTreeDiagram_def ▸ hDmax).2.2
    refine (tendsto_treeWalkDiagramWeight_div hk hq hDmax.isTreeDiagram hψ hmom
      hreg.1.1 hreg.1.2.2.1 hreg.1.2.2.2.1 hc_ne).congr' ?_
    filter_upwards [hc_ne, hreg.1.2.2.1 (eventually_ge_atTop 1)] with i hci hRi
    have hN_ne : (Fintype.card (Vertex (n i)) : ℝ) ≠ 0 := vertexCard_ne_zero (n i)
    rw [hE, pow_succ]
    congr 1; congr 1
    field_simp [hN_ne]
  refine ⟨hmax_lim, ?_⟩
  have hsub : Finset.univ.filter (WalkDiagram.IsMaxTreeDiagram (k := k) (q := q)) ⊆
      Finset.univ.filter (WalkDiagram.IsEConnected (k := k) (q := q)) := fun D hD ↦
    Finset.mem_filter.mpr
      ⟨Finset.mem_univ D, (D.isMaxTreeDiagram_def ▸ (Finset.mem_filter.mp hD).2).1⟩
  have hrest : Tendsto (fun i ↦
      ((c i * R i) * (c i * R i / (Fintype.card (Vertex (n i)) : ℝ)) ^ (k * (q - 1)))⁻¹ *
        walkFamilyWeight (n i) (c i) (R i) α ψ
          (Finset.univ.filter (WalkDiagram.IsEConnected (k := k) (q := q)) \
            Finset.univ.filter (WalkDiagram.IsMaxTreeDiagram (k := k) (q := q)))) l (𝓝 0) := by
    simp_rw [walkFamilyWeight_def, Finset.mul_sum]
    have h0 := tendsto_finset_sum
      (Finset.univ.filter (WalkDiagram.IsEConnected (k := k) (q := q)) \
        Finset.univ.filter (WalkDiagram.IsMaxTreeDiagram (k := k) (q := q)))
      (g := fun _ ↦ (0 : ℝ)) fun D hD ↦ by
        obtain ⟨hDc, hnotMax⟩ := Finset.mem_sdiff.mp hD
        exact tendsto_walkDiagramWeight_dense_nonMax_zero hk hq (Finset.mem_filter.mp hDc).2
          (fun hm ↦ hnotMax (Finset.mem_filter.mpr ⟨Finset.mem_univ D, hm⟩)) hψ hmom hreg
    rwa [Finset.sum_const_zero] at h0
  have hadd := hmax_lim.add hrest
  rw [add_zero] at hadd
  refine hadd.congr fun i ↦ ?_
  rw [← mul_add, walkFamilyWeight_def, walkFamilyWeight_def, walkFamilyWeight_def,
    ← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub]

/-- **Normalized unified dilute/sparse family-weight convergence**: under `n → ∞`, `R → ∞`,
`R / N → 0`, `c / N → 0`, `c * R / N → s`, and eventually `0 < c`, both the tree family weight and
the e-connected family weight, divided by `c * R`, converge to
`diluteWalkCumulantLimit (profileMomentAlpha α ψ) k q s`. -/
theorem tendsto_walkFamilyWeight_dilute_div_aux {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    {α s : ℝ} {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ}
    (hn : Tendsto n l atTop) (hR : Tendsto R l atTop)
    (hRN : Tendsto (fun i ↦ R i / (Fintype.card (Vertex (n i)) : ℝ)) l (𝓝 0))
    (hp : Tendsto (fun i ↦ c i / (Fintype.card (Vertex (n i)) : ℝ)) l (𝓝 0))
    (hu : Tendsto (fun i ↦ c i * R i / (Fintype.card (Vertex (n i)) : ℝ)) l (𝓝 s))
    (hc_pos : ∀ᶠ i in l, 0 < c i) :
    Tendsto (fun i ↦ (c i * R i)⁻¹ *
        walkFamilyWeight (n i) (c i) (R i) α ψ
          (Finset.univ.filter (WalkDiagram.IsTreeDiagram (k := k) (q := q))))
      l (𝓝 (diluteWalkCumulantLimit (profileMomentAlpha α ψ) k q s)) ∧
    Tendsto (fun i ↦ (c i * R i)⁻¹ *
        walkFamilyWeight (n i) (c i) (R i) α ψ
          (Finset.univ.filter (WalkDiagram.IsEConnected (k := k) (q := q))))
      l (𝓝 (diluteWalkCumulantLimit (profileMomentAlpha α ψ) k q s)) := by
  classical
  have hc_ne : ∀ᶠ i in l, c i ≠ 0 := by filter_upwards [hc_pos] with i hi using hi.ne'
  have htree_lim : Tendsto (fun i ↦ (c i * R i)⁻¹ *
      walkFamilyWeight (n i) (c i) (R i) α ψ
        (Finset.univ.filter (WalkDiagram.IsTreeDiagram (k := k) (q := q))))
      l (𝓝 (diluteWalkCumulantLimit (profileMomentAlpha α ψ) k q s)) := by
    rw [diluteWalkCumulantLimit_def]
    simp_rw [walkFamilyWeight_def, Finset.mul_sum]
    refine tendsto_finset_sum _ fun D hD ↦ ?_
    have hDT : D.IsTreeDiagram := (Finset.mem_filter.mp hD).2
    have hE1 : 1 ≤ D.graph.edgeFinset.card := D.one_le_edgeCard hk hq
    have hterm := (hu.pow (D.graph.edgeFinset.card - 1)).mul
      (tendsto_treeWalkDiagramWeight_div hk hq hDT hψ hmom hn hR hRN hc_ne)
    refine hterm.congr' ?_
    filter_upwards [hc_pos, hR (eventually_ge_atTop 1)] with i hci hRi
    have hN_ne : (Fintype.card (Vertex (n i)) : ℝ) ≠ 0 := vertexCard_ne_zero (n i)
    have hR_ne : R i ≠ 0 := (zero_lt_one.trans_le hRi).ne'
    have hE_eq : (D.graph.edgeFinset.card - 1) + 1 = D.graph.edgeFinset.card := by omega
    have hscale : (Fintype.card (Vertex (n i)) : ℝ) *
        ((c i / (Fintype.card (Vertex (n i)) : ℝ)) * R i) ^ D.graph.edgeFinset.card =
        (c i * R i) * (c i * R i / (Fintype.card (Vertex (n i)) : ℝ)) ^
          (D.graph.edgeFinset.card - 1) := by
      conv_lhs => rw [← hE_eq, pow_succ]
      field_simp [hN_ne]
    rw [hscale, mul_inv, ← mul_assoc]
    by_cases hE_one : D.graph.edgeFinset.card = 1
    · rw [hE_one]; simp
    · have hu_ne : (c i * R i / (Fintype.card (Vertex (n i)) : ℝ)) ^
          (D.graph.edgeFinset.card - 1) ≠ 0 :=
        pow_ne_zero _ (div_ne_zero (mul_ne_zero hci.ne' hR_ne) hN_ne)
      field_simp [hci.ne', hR_ne, hu_ne]
  refine ⟨htree_lim, ?_⟩
  have hsub : Finset.univ.filter (WalkDiagram.IsTreeDiagram (k := k) (q := q)) ⊆
      Finset.univ.filter (WalkDiagram.IsEConnected (k := k) (q := q)) := fun D hD ↦
    Finset.mem_filter.mpr
      ⟨Finset.mem_univ D, (D.isTreeDiagram_iff.mp (Finset.mem_filter.mp hD).2).1⟩
  have hrest : Tendsto (fun i ↦ (c i * R i)⁻¹ *
      walkFamilyWeight (n i) (c i) (R i) α ψ
        (Finset.univ.filter (WalkDiagram.IsEConnected (k := k) (q := q)) \
          Finset.univ.filter (WalkDiagram.IsTreeDiagram (k := k) (q := q)))) l (𝓝 0) := by
    simp_rw [walkFamilyWeight_def, Finset.mul_sum]
    have h0 := tendsto_finset_sum
      (Finset.univ.filter (WalkDiagram.IsEConnected (k := k) (q := q)) \
        Finset.univ.filter (WalkDiagram.IsTreeDiagram (k := k) (q := q)))
      (g := fun _ ↦ (0 : ℝ)) fun D hD ↦ by
        obtain ⟨hDc, hnotT⟩ := Finset.mem_sdiff.mp hD
        exact tendsto_walkDiagramWeight_dilute_nonTree_zero hk hq (Finset.mem_filter.mp hDc).2
          (fun ht ↦ hnotT (Finset.mem_filter.mpr ⟨Finset.mem_univ D, ht⟩)) hψ hmom hc_pos hR hp hu
    rwa [Finset.sum_const_zero] at h0
  have hadd := htree_lim.add hrest
  rw [add_zero] at hadd
  refine hadd.congr fun i ↦ ?_
  rw [← mul_add, walkFamilyWeight_def, walkFamilyWeight_def, walkFamilyWeight_def,
    ← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub]

/-- **Lemma 4.1(1) (`(4.2)`)**: in the dense walk regime (`c R / N → ∞`), the ratio
`𝒲(𝔇^{con}) / 𝒲(𝔗^{max})` converges to `1` (`0 ≤ α`). -/
theorem tendsto_walkFamilyWeight_dense_ratio {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    {α : ℝ} (hα : 0 ≤ α) {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ} (hreg : IsDenseWalkRegime l n c R) :
    Tendsto (fun i ↦
      walkFamilyWeight (n i) (c i) (R i) α ψ
        (Finset.univ.filter (WalkDiagram.IsEConnected (k := k) (q := q))) /
      walkFamilyWeight (n i) (c i) (R i) α ψ
        (Finset.univ.filter (WalkDiagram.IsMaxTreeDiagram (k := k) (q := q)))) l (𝓝 1) := by
  obtain ⟨hmax, hcon⟩ := tendsto_walkFamilyWeight_dense_div hk hq hψ hmom hreg
  have hL_pos : 0 < denseWalkCumulantLimitOne (profileMomentAlpha α ψ) k q := by
    rw [← sum_maxWalkTreeDiagrams_prod_mult hk hq]
    have hcard_pos :
        0 < (Finset.univ.filter (WalkDiagram.IsMaxTreeDiagram (k := k) (q := q))).card := by
      have hc := card_maxWalkTreeDiagrams hk hq
      have hm_pos : 0 < maxTreeDiagramCount k q := by
        rw [maxTreeDiagramCount_def]; positivity
      exact Nat.cast_pos.mp (hc ▸ hm_pos)
    obtain ⟨D₀, hD₀⟩ := Finset.card_pos.mp hcard_pos
    have hVp : ∀ m : ℕ, 0 < profileMomentAlpha α ψ m := fun m ↦
      profileMomentAlpha_pos hψ hα (hmom.elim Or.inl (fun h ↦ Or.inr (Or.inr h)))
    exact lt_of_lt_of_le (Finset.prod_pos fun _ _ ↦ hVp _)
      (Finset.single_le_sum (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (hVp _).le) hD₀)
  have hdiv := hcon.div hmax hL_pos.ne'
  rw [div_self hL_pos.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hreg.1.2.1 (eventually_gt_atTop 0), hreg.1.2.2.1 (eventually_ge_atTop 1)]
    with i hci hRi
  have hci_pos : 0 < c i := hci
  have hR_pos : 0 < R i := zero_lt_one.trans_le hRi
  have hN_pos : 0 < (Fintype.card (Vertex (n i)) : ℝ) := vertexCard_pos (n i)
  have hS_ne : ((c i * R i) *
      (c i * R i / (Fintype.card (Vertex (n i)) : ℝ)) ^ (k * (q - 1)))⁻¹ ≠ 0 :=
    inv_ne_zero (by positivity)
  exact mul_div_mul_left _ _ hS_ne

/-- **Lemma 4.1(2) (`(4.3)`)**: in the dilute walk regime (`c R / N → s`, `0 ≤ s`), the ratio
`𝒲(𝔇^{con}) / 𝒲(𝔗)` converges to `1` (`0 ≤ α`). -/
theorem tendsto_walkFamilyWeight_dilute_ratio {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s) {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ} (hreg : IsDiluteWalkRegime l n c R s) :
    Tendsto (fun i ↦
      walkFamilyWeight (n i) (c i) (R i) α ψ
        (Finset.univ.filter (WalkDiagram.IsEConnected (k := k) (q := q))) /
      walkFamilyWeight (n i) (c i) (R i) α ψ
        (Finset.univ.filter (WalkDiagram.IsTreeDiagram (k := k) (q := q)))) l (𝓝 1) := by
  obtain ⟨htree, hcon⟩ := tendsto_walkFamilyWeight_dilute_div_aux hk hq hψ hmom
    hreg.1.1 hreg.1.2.2.1 hreg.1.2.2.2.1 hreg.1.2.2.2.2 hreg.2
    (hreg.1.2.1 (eventually_gt_atTop 0))
  have hL_pos := diluteWalkCumulantLimit_pos hk hq hα hs hψ hmom
  have hdiv := hcon.div htree hL_pos.ne'
  rw [div_self hL_pos.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hreg.1.2.1 (eventually_gt_atTop 0), hreg.1.2.2.1 (eventually_ge_atTop 1)]
    with i hci hRi
  exact mul_div_mul_left _ _ (inv_ne_zero (mul_pos hci (zero_lt_one.trans_le hRi)).ne')

/-- **Lemma 4.1(3) (`(4.4)`)**: in the sparse walk regime (`c R / N → 0`), the ratio
`𝒲(𝔇^{con}) / 𝒲(𝔗^{min})` converges to `1` (`0 ≤ α`). -/
theorem tendsto_walkFamilyWeight_sparse_ratio {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    {α : ℝ} (hα : 0 ≤ α) {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ} (hreg : IsSparseWalkRegime l n c R) :
    Tendsto (fun i ↦
      walkFamilyWeight (n i) (c i) (R i) α ψ
        (Finset.univ.filter (WalkDiagram.IsEConnected (k := k) (q := q))) /
      walkFamilyWeight (n i) (c i) (R i) α ψ
        (Finset.univ.filter (WalkDiagram.IsMinTreeDiagram (k := k) (q := q)))) l (𝓝 1) := by
  classical
  have hc_pos : ∀ᶠ i in l, 0 < c i := hreg.1.2.1 (eventually_gt_atTop 0)
  have hc_ne : ∀ᶠ i in l, c i ≠ 0 := by filter_upwards [hc_pos] with i hi using hi.ne'
  obtain ⟨_, hcon⟩ := tendsto_walkFamilyWeight_dilute_div_aux hk hq hψ hmom
    hreg.1.1 hreg.1.2.2.1 hreg.1.2.2.2.1 hreg.1.2.2.2.2 hreg.2 hc_pos
  rw [diluteWalkCumulantLimit_zero_right hk hq] at hcon
  have hmin : Tendsto (fun i ↦ (c i * R i)⁻¹ *
      walkFamilyWeight (n i) (c i) (R i) α ψ
        (Finset.univ.filter (WalkDiagram.IsMinTreeDiagram (k := k) (q := q))))
      l (𝓝 ((2 : ℝ) ^ (k - 1) * profileMomentAlpha α ψ (k * q))) := by
    rw [← sum_minWalkTreeDiagrams_prod_mult hk hq]
    simp_rw [walkFamilyWeight_def, Finset.mul_sum]
    refine tendsto_finset_sum _ fun D hD ↦ ?_
    have hDm : D.IsMinTreeDiagram := (Finset.mem_filter.mp hD).2
    have hE1 : D.graph.edgeFinset.card = 1 := (D.isMinTreeDiagram_iff.mp hDm).2.2
    refine (tendsto_treeWalkDiagramWeight_div hk hq hDm.isTreeDiagram hψ hmom
      hreg.1.1 hreg.1.2.2.1 hreg.1.2.2.2.1 hc_ne).congr fun i ↦ ?_
    have hN_ne : (Fintype.card (Vertex (n i)) : ℝ) ≠ 0 := vertexCard_ne_zero (n i)
    rw [hE1, pow_one]; congr 1; congr 1; field_simp [hN_ne]
  have hVp : 0 < (2 : ℝ) ^ (k - 1) * profileMomentAlpha α ψ (k * q) :=
    mul_pos (by positivity)
      (profileMomentAlpha_pos hψ hα (hmom.elim Or.inl (fun h ↦ Or.inr (Or.inr h))))
  have hdiv := hcon.div hmin hVp.ne'
  rw [div_self hVp.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hc_pos, hreg.1.2.2.1 (eventually_ge_atTop 1)] with i hci hRi
  exact mul_div_mul_left _ _ (inv_ne_zero (mul_pos hci (zero_lt_one.trans_le hRi)).ne')

/-! ### 4. Theorems 2.1 & 2.2 and Section 2 Remarks 1–3 -/

private lemma zero_mem_interior_integrableExpSet_finite {Ω : Type*} [MeasurableSpace Ω]
    [Finite Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → ℝ) :
    (0 : ℝ) ∈ interior (integrableExpSet X μ) := by
  have huniv : integrableExpSet X μ = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ Integrable.of_finite
  rw [huniv]; simp

private lemma tendsto_cumulant_of_connected_sum {k q : ℕ} (hk : 1 ≤ k)
    {α L : ℝ} (hα : 0 ≤ α) {ψ : ℝ → ℝ} (hψ : Function.Even ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R S : ι → ℝ}
    (hc_pos : ∀ᶠ i in l, 0 ≤ c i)
    (hp : Tendsto (fun i ↦ c i / (Fintype.card (Vertex (n i)) : ℝ)) l (𝓝 0))
    (hS_pos : ∀ᶠ i in l, 0 < S i)
    (hcon : Tendsto (fun i ↦ (S i)⁻¹ *
      walkFamilyWeight (n i) (c i) (R i) α ψ
        (Finset.univ.filter (WalkDiagram.IsEConnected (k := k) (q := q)))) l (𝓝 L)) :
    Tendsto (fun i ↦ (S i)⁻¹ * cumulant (openWalkCount (n i) q α (R i) ψ) k
      (erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ)) l (𝓝 L) := by
  obtain ⟨C_k, hCk_nn, hCk⟩ := abs_cumulant_openWalkCount_sub_sum_connected_le hk q
  have hc_le : ∀ᶠ i in l, c i ≤ (Fintype.card (Vertex (n i)) : ℝ) := by
    filter_upwards [hp.eventually (gt_mem_nhds zero_lt_one)] with i hi
    exact (div_le_one (vertexCard_pos (n i))).mp hi.le
  have hdiff : Tendsto (fun i ↦ (S i)⁻¹ * cumulant (openWalkCount (n i) q α (R i) ψ) k
        (erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ) -
      (S i)⁻¹ * walkFamilyWeight (n i) (c i) (R i) α ψ
        (Finset.univ.filter (WalkDiagram.IsEConnected (k := k) (q := q)))) l (𝓝 0) := by
    have hdom : Tendsto (fun i ↦ C_k * (c i / (Fintype.card (Vertex (n i)) : ℝ)) *
        |(S i)⁻¹ * walkFamilyWeight (n i) (c i) (R i) α ψ
          (Finset.univ.filter (WalkDiagram.IsEConnected (k := k) (q := q)))|) l (𝓝 0) := by
      rw [show (0 : ℝ) = C_k * 0 * |L| by ring]
      exact (tendsto_const_nhds.mul hp).mul hcon.abs
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [hc_pos, hc_le, hS_pos] with i hci0 hciN hSi
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hSi), walkFamilyWeight_def]
    have hb := hCk (n i) (R := R i) hα hci0 hciN hψ
    calc (S i)⁻¹ * |cumulant (openWalkCount (n i) q α (R i) ψ) k
            (erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ) - ∑ D ∈ _, _|
        ≤ (S i)⁻¹ * (C_k * (c i / (Fintype.card (Vertex (n i)) : ℝ)) * ∑ D ∈ _, _) :=
          mul_le_mul_of_nonneg_left hb (inv_pos.mpr hSi).le
      _ ≤ C_k * (c i / (Fintype.card (Vertex (n i)) : ℝ)) * |(S i)⁻¹ * ∑ D ∈ _, _| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hSi)]
          have : ∑ D ∈ Finset.univ.filter (WalkDiagram.IsEConnected (k := k) (q := q)),
              walkDiagramWeight (n i) (c i) (R i) α ψ D ≤
              |∑ D ∈ Finset.univ.filter (WalkDiagram.IsEConnected (k := k) (q := q)),
                walkDiagramWeight (n i) (c i) (R i) α ψ D| := le_abs_self _
          have hfac : 0 ≤ C_k * (c i / (Fintype.card (Vertex (n i)) : ℝ)) * (S i)⁻¹ :=
            mul_nonneg (mul_nonneg hCk_nn (div_nonneg hci0 (vertexCard_pos (n i)).le))
              (inv_pos.mpr hSi).le
          nlinarith
  simpa using hdiff.add hcon

/-- **Unified dense walk cumulant theorem (`(4.18)`)**: for `1 ≤ k`, `1 ≤ q`, `0 ≤ α`, in the
dense walk regime (`c R / N → ∞`), `(c R)⁻¹ * cumulant ((N / (c R))^{q - 1} Y^{(α, q)}) k`
converges to `denseWalkCumulantLimitOne (profileMomentAlpha α ψ) k q`. -/
theorem tendsto_cumulant_openWalkCount_dense {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    {α : ℝ} (hα : 0 ≤ α) {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ} (hreg : IsDenseWalkRegime l n c R) :
    Tendsto (fun i ↦ (c i * R i)⁻¹ * cumulant
      (fun G ↦ ((Fintype.card (Vertex (n i)) : ℝ) ^ (q - 1) / (c i * R i) ^ (q - 1)) *
        openWalkCount (n i) q α (R i) ψ G) k
      (erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ))
      l (𝓝 (denseWalkCumulantLimitOne (profileMomentAlpha α ψ) k q)) := by
  obtain ⟨_, hcon⟩ := tendsto_walkFamilyWeight_dense_div hk hq hψ hmom hreg
  have hraw := tendsto_cumulant_of_connected_sum hk hα hψ.even
    (by filter_upwards [hreg.1.2.1 (eventually_gt_atTop 0)] with i hi using hi.le)
    hreg.1.2.2.2.2
    (by filter_upwards [hreg.1.2.1 (eventually_gt_atTop 0), hreg.1.2.2.1 (eventually_ge_atTop 1)]
        with i hci hRi
        have hci_pos : 0 < c i := hci
        have hR_pos : 0 < R i := zero_lt_one.trans_le hRi
        have hN_pos : 0 < (Fintype.card (Vertex (n i)) : ℝ) := vertexCard_pos (n i)
        positivity)
    hcon
  refine hraw.congr' ?_
  filter_upwards [hreg.1.2.1 (eventually_gt_atTop 0), hreg.1.2.2.1 (eventually_ge_atTop 1)]
    with i hci hRi
  have hci_pos : 0 < c i := hci
  have hR_pos : 0 < R i := zero_lt_one.trans_le hRi
  have hN_ne : (Fintype.card (Vertex (n i)) : ℝ) ≠ 0 := vertexCard_ne_zero (n i)
  rw [cumulant_const_mul (zero_mem_interior_integrableExpSet_finite _ _) _ k, ← mul_assoc]
  congr 1
  rw [div_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm (q - 1) k]
  field_simp [hci_pos.ne', hR_pos.ne', hN_ne]

/-- **Unified dilute/sparse walk cumulant theorem**: under `n → ∞`, `R → ∞`, `R / N → 0`,
`c / N → 0`, `c * R / N → s`, and eventually `0 < c`,
`(c R)⁻¹ * cumulant (Y^{(α, q)}) k → diluteWalkCumulantLimit (profileMomentAlpha α ψ) k q s`. -/
theorem tendsto_cumulant_openWalkCount_dilute_aux {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    {α s : ℝ} (hα : 0 ≤ α) {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ}
    (hn : Tendsto n l atTop) (hR : Tendsto R l atTop)
    (hRN : Tendsto (fun i ↦ R i / (Fintype.card (Vertex (n i)) : ℝ)) l (𝓝 0))
    (hp : Tendsto (fun i ↦ c i / (Fintype.card (Vertex (n i)) : ℝ)) l (𝓝 0))
    (hu : Tendsto (fun i ↦ c i * R i / (Fintype.card (Vertex (n i)) : ℝ)) l (𝓝 s))
    (hc_pos : ∀ᶠ i in l, 0 < c i) :
    Tendsto (fun i ↦ (c i * R i)⁻¹ * cumulant (openWalkCount (n i) q α (R i) ψ) k
      (erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ))
      l (𝓝 (diluteWalkCumulantLimit (profileMomentAlpha α ψ) k q s)) := by
  obtain ⟨_, hcon⟩ := tendsto_walkFamilyWeight_dilute_div_aux hk hq hψ hmom hn hR hRN hp hu hc_pos
  exact tendsto_cumulant_of_connected_sum hk hα hψ.even
    (by filter_upwards [hc_pos] with i hi using hi.le) hp
    (by filter_upwards [hc_pos, hR (eventually_ge_atTop 1)] with i hci hRi
        exact mul_pos hci (zero_lt_one.trans_le hRi))
    hcon

/-- **Theorem 2.1(i) (`(2.8)`, `(2.11)`)**: dense homogeneous walk cumulant convergence to
`denseWalkCumulantLimitZero (profileIntegral ψ) k q = t_k^{(q)} V_0^{k(q-1)+1}`. -/
theorem tendsto_cumulant_openWalkCount_zero_dense {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ} (hreg : IsDenseWalkRegime l n c R) :
    Tendsto (fun i ↦ (c i * R i)⁻¹ * cumulant
      (fun G ↦ ((Fintype.card (Vertex (n i)) : ℝ) ^ (q - 1) / (c i * R i) ^ (q - 1)) *
        openWalkCount (n i) q 0 (R i) ψ G) k
      (erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ))
      l (𝓝 (denseWalkCumulantLimitZero (profileIntegral ψ) k q)) := by
  rw [← denseWalkCumulantLimitOne_const hk q
    (V := profileMomentAlpha 0 ψ) (fun m _ ↦ profileMomentAlpha_zero_left ψ m)]
  exact tendsto_cumulant_openWalkCount_dense hk hq le_rfl hψ (Or.inl rfl) hreg

/-- **Theorem 2.1(ii) (`(2.9)`)**: dilute homogeneous walk cumulant convergence to
`diluteWalkCumulantLimitZero (profileIntegral ψ) k q s`. -/
theorem tendsto_cumulant_openWalkCount_zero_dilute {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    {s : ℝ} {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ} (hreg : IsDiluteWalkRegime l n c R s) :
    Tendsto (fun i ↦ (c i * R i)⁻¹ * cumulant (openWalkCount (n i) q 0 (R i) ψ) k
      (erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ))
      l (𝓝 (diluteWalkCumulantLimitZero (profileIntegral ψ) k q s)) := by
  have hfun : profileMomentAlpha 0 ψ = fun _ ↦ profileIntegral ψ :=
    funext (profileMomentAlpha_zero_left ψ)
  simpa [diluteWalkCumulantLimitZero_def, hfun] using
    tendsto_cumulant_openWalkCount_dilute_aux hk hq (α := 0) le_rfl hψ (Or.inl rfl)
      hreg.1.1 hreg.1.2.2.1 hreg.1.2.2.2.1 hreg.1.2.2.2.2 hreg.2
      (hreg.1.2.1 (eventually_gt_atTop 0))

/-- **Theorem 2.1(iii) (`(2.10)`)**: sparse homogeneous walk cumulant convergence to
`2^{k - 1} V_0`. -/
theorem tendsto_cumulant_openWalkCount_zero_sparse {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ} (hreg : IsSparseWalkRegime l n c R) :
    Tendsto (fun i ↦ (c i * R i)⁻¹ * cumulant (openWalkCount (n i) q 0 (R i) ψ) k
      (erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ))
      l (𝓝 ((2 : ℝ) ^ (k - 1) * profileIntegral ψ)) := by
  simpa [diluteWalkCumulantLimit_zero_right hk hq, profileMomentAlpha_zero_left] using
    tendsto_cumulant_openWalkCount_dilute_aux hk hq (α := 0) (s := 0) le_rfl hψ (Or.inl rfl)
      hreg.1.1 hreg.1.2.2.1 hreg.1.2.2.2.1 hreg.1.2.2.2.2 hreg.2
      (hreg.1.2.1 (eventually_gt_atTop 0))

/-- **Theorem 2.2(i) (`(2.15)`, `(2.18)`)**: dense inhomogeneous (`α = 1`) walk cumulant
convergence to `denseWalkCumulantLimitOne (profileMoment ψ) k q`. -/
theorem tendsto_cumulant_openWalkCount_one_dense {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (hmom : HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ} (hreg : IsDenseWalkRegime l n c R) :
    Tendsto (fun i ↦ (c i * R i)⁻¹ * cumulant
      (fun G ↦ ((Fintype.card (Vertex (n i)) : ℝ) ^ (q - 1) / (c i * R i) ^ (q - 1)) *
        openWalkCount (n i) q 1 (R i) ψ G) k
      (erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ))
      l (𝓝 (denseWalkCumulantLimitOne (profileMoment ψ) k q)) := by
  have hfun : profileMomentAlpha 1 ψ = profileMoment ψ := funext (profileMomentAlpha_one_left ψ)
  simpa [hfun] using
    tendsto_cumulant_openWalkCount_dense hk hq zero_le_one hψ (Or.inr hmom) hreg

/-- **Theorem 2.2(ii) (`(2.16)`)**: dilute inhomogeneous (`α = 1`) walk cumulant convergence to
`diluteWalkCumulantLimit (profileMoment ψ) k q s`. -/
theorem tendsto_cumulant_openWalkCount_one_dilute {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    {s : ℝ} {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (hmom : HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ} (hreg : IsDiluteWalkRegime l n c R s) :
    Tendsto (fun i ↦ (c i * R i)⁻¹ * cumulant (openWalkCount (n i) q 1 (R i) ψ) k
      (erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ))
      l (𝓝 (diluteWalkCumulantLimit (profileMoment ψ) k q s)) := by
  have hfun : profileMomentAlpha 1 ψ = profileMoment ψ := funext (profileMomentAlpha_one_left ψ)
  simpa [hfun] using
    tendsto_cumulant_openWalkCount_dilute_aux hk hq zero_le_one hψ (Or.inr hmom)
      hreg.1.1 hreg.1.2.2.1 hreg.1.2.2.2.1 hreg.1.2.2.2.2 hreg.2
      (hreg.1.2.1 (eventually_gt_atTop 0))

/-- **Theorem 2.2(iii) (`(2.17)`)**: sparse inhomogeneous (`α = 1`) walk cumulant convergence to
`2^{k - 1} V_{k q}`. -/
theorem tendsto_cumulant_openWalkCount_one_sparse {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (hmom : HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c R : ι → ℝ} (hreg : IsSparseWalkRegime l n c R) :
    Tendsto (fun i ↦ (c i * R i)⁻¹ * cumulant (openWalkCount (n i) q 1 (R i) ψ) k
      (erdosRenyiRadiusMeasure (n i) (c i) (R i) ψ))
      l (𝓝 ((2 : ℝ) ^ (k - 1) * profileMoment ψ (k * q))) := by
  simpa [diluteWalkCumulantLimit_zero_right hk hq, profileMomentAlpha_one_left] using
    tendsto_cumulant_openWalkCount_dilute_aux hk hq (α := 1) (s := 0) zero_le_one hψ (Or.inr hmom)
      hreg.1.1 hreg.1.2.2.1 hreg.1.2.2.2.1 hreg.1.2.2.2.2 hreg.2
      (hreg.1.2.1 (eventually_gt_atTop 0))

/-- **Section 2 Remark 1 (Constant-Concentration Sparse Regime)**: when `c = c₀ > 0` is held
constant while `n → ∞`, `R → ∞`, and `R / N → 0`, `(c₀ R)⁻¹ * cumulant (Y^{(α, q)}) k` still
converges to `2^{k - 1} V^{(α)}_{k q}` (covering both Theorem 2.1(iii) at `α = 0` and Theorem
2.2(iii) at `α = 1`). -/
theorem tendsto_cumulant_openWalkCount_constantConcSparse {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    {α c₀ : ℝ} (hα : 0 ≤ α) {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {R : ι → ℝ}
    (hreg : IsConstantConcSparseRegime l n c₀ R) :
    Tendsto (fun i ↦ (c₀ * R i)⁻¹ * cumulant (openWalkCount (n i) q α (R i) ψ) k
      (erdosRenyiRadiusMeasure (n i) c₀ (R i) ψ))
      l (𝓝 ((2 : ℝ) ^ (k - 1) * profileMomentAlpha α ψ (k * q))) := by
  simpa [diluteWalkCumulantLimit_zero_right hk hq] using
    tendsto_cumulant_openWalkCount_dilute_aux hk hq (s := 0) (c := fun _ ↦ c₀) hα hψ hmom
      hreg.2.1 hreg.2.2.1 hreg.2.2.2 hreg.tendsto_c_div_card hreg.tendsto_c_mul_R_div_card
      (Eventually.of_forall fun _ ↦ hreg.1)

/-! ### 5. Section 2 Remark 2: Classical `ψ = 0, R = N` Erdős–Rényi Specialization -/

private lemma walkDiagramWeight_zero_profile {k q : ℕ} (n : ℕ) (c R α : ℝ) (D : WalkDiagram k q) :
    walkDiagramWeight n c R α (fun _ ↦ 0) D =
      (c / (Fintype.card (Vertex n) : ℝ)) ^ D.graph.edgeFinset.card *
        ((Fintype.card (Vertex n)).descFactorial D.V : ℝ) := by
  rw [walkDiagramWeight_def]
  have h1 : ∀ (s : Fin D.V ↪ Vertex n) (e : Sym2 (Fin D.V)),
      sym2EdgeKernel α (fun _ ↦ 0) (D.mult e) R (fun v ↦ (s v : ℤ)) e = 1 := fun s e ↦ by
    induction e using Sym2.ind with | _ u v => simp [sym2EdgeKernel_mk, edgeKernel_def]
  have hterm : ∀ s : Fin D.V ↪ Vertex n,
      (∏ e ∈ D.graph.edgeFinset, (c / (Fintype.card (Vertex n) : ℝ)) *
        sym2EdgeKernel α (fun _ ↦ 0) (D.mult e) R (fun v ↦ (s v : ℤ)) e) =
      (c / (Fintype.card (Vertex n) : ℝ)) ^ D.graph.edgeFinset.card := fun s ↦ by
    simp_rw [h1 s, mul_one, Finset.prod_const]
  rw [Finset.sum_congr rfl (fun s _ ↦ hterm s), Finset.sum_const, Finset.card_univ,
    Fintype.card_embedding_eq, Fintype.card_fin, nsmul_eq_mul, mul_comm]

private lemma tendsto_descFactorial_div_pow_vertexCard (V : ℕ) {ι : Type*} {l : Filter ι}
    {n : ι → ℕ} (hn : Tendsto n l atTop) :
    Tendsto (fun i ↦ ((Fintype.card (Vertex (n i))).descFactorial V : ℝ) /
      (Fintype.card (Vertex (n i)) : ℝ) ^ V) l (𝓝 1) := by
  induction V with
  | zero =>
    simp only [Nat.descFactorial_zero, Nat.cast_one, pow_zero, div_one]
    exact tendsto_const_nhds
  | succ V ih =>
    have hN : Tendsto (fun i ↦ (Fintype.card (Vertex (n i)) : ℝ)) l atTop := by
      simp_rw [vertexCard_real]
      exact ((tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop two_pos).atTop_add
        tendsto_const_nhds
    have hratio : Tendsto (fun i ↦
        (((Fintype.card (Vertex (n i)) - V : ℕ) : ℝ) / (Fintype.card (Vertex (n i)) : ℝ)))
        l (𝓝 1) := by
      have hev : ∀ᶠ i in l,
          (((Fintype.card (Vertex (n i)) - V : ℕ) : ℝ) / (Fintype.card (Vertex (n i)) : ℝ)) =
          1 - (V : ℝ) / (Fintype.card (Vertex (n i)) : ℝ) := by
        filter_upwards [hn (eventually_ge_atTop V)] with i hi
        have hiV : V ≤ n i := hi
        have hle : V ≤ Fintype.card (Vertex (n i)) := by rw [vertexCard]; omega
        have hN0 : (Fintype.card (Vertex (n i)) : ℝ) ≠ 0 := vertexCard_ne_zero (n i)
        rw [Nat.cast_sub hle, sub_div, div_self hN0]
      rw [tendsto_congr' hev]
      conv_rhs => rw [show (1 : ℝ) = 1 - 0 by ring]
      exact tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hN)
    simpa [Nat.descFactorial_succ, pow_succ, mul_comm, mul_div_mul_comm] using ih.mul hratio

/-- **Section 2 Remark 2 (Dense `ψ = 0, R = N`)**: for classical homogeneous Erdős–Rényi
`G(N, c / N)` (`ψ = 0, R = N`) with `c → ∞` and `c / N → 0`,
`(c N)⁻¹ * cumulant (c^{-(q-1)} Y^{(α, q)}) k → maxTreeDiagramCount k q` (`V_j` replaced by `1`). -/
theorem tendsto_cumulant_openWalkCount_zeroProfile_dense {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    {α : ℝ} (hα : 0 ≤ α) {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c : ι → ℝ}
    (hn : Tendsto n l atTop) (hc : Tendsto c l atTop)
    (hp : Tendsto (fun i ↦ c i / (Fintype.card (Vertex (n i)) : ℝ)) l (𝓝 0)) :
    Tendsto (fun i ↦ (c i * (Fintype.card (Vertex (n i)) : ℝ))⁻¹ * cumulant
      (fun G ↦ (1 / (c i) ^ (q - 1)) *
        openWalkCount (n i) q α (Fintype.card (Vertex (n i)) : ℝ) (fun _ ↦ 0) G) k
      (erdosRenyiRadiusMeasure (n i) (c i) (Fintype.card (Vertex (n i)) : ℝ) (fun _ ↦ 0)))
      l (𝓝 (maxTreeDiagramCount k q)) := by
  classical
  have hcon : Tendsto (fun i ↦
      ((c i * (Fintype.card (Vertex (n i)) : ℝ)) * (c i) ^ (k * (q - 1)))⁻¹ *
        walkFamilyWeight (n i) (c i) (Fintype.card (Vertex (n i)) : ℝ) α (fun _ ↦ 0)
          (Finset.univ.filter (WalkDiagram.IsEConnected (k := k) (q := q))))
      l (𝓝 (maxTreeDiagramCount k q)) := by
    have hterm : ∀ D ∈ Finset.univ.filter (WalkDiagram.IsEConnected (k := k) (q := q)),
        Tendsto (fun i ↦
          ((c i * (Fintype.card (Vertex (n i)) : ℝ)) * (c i) ^ (k * (q - 1)))⁻¹ *
            walkDiagramWeight (n i) (c i) (Fintype.card (Vertex (n i)) : ℝ) α (fun _ ↦ 0) D)
          l (𝓝 (if D.IsMaxTreeDiagram then (1 : ℝ) else 0)) := fun D hD ↦ by
      have hDc : D.IsEConnected := (Finset.mem_filter.mp hD).2
      let V : ℕ := D.V
      let E : ℕ := D.graph.edgeFinset.card
      have hV2 : 2 ≤ V := D.two_le_V hk hq
      have hVE : V ≤ E + 1 := D.V_le_edgeCard_add_one hk hDc
      have hE_max : E ≤ k * (q - 1) + 1 := D.edgeCard_le_max hk hq hDc
      have hdesc := tendsto_descFactorial_div_pow_vertexCard V hn
      by_cases hM : D.IsMaxTreeDiagram
      · simp only [hM, ↓reduceIte]
        have hMV : V = k * (q - 1) + 2 := (D.isMaxTreeDiagram_def ▸ hM).2.1
        have hME : E = k * (q - 1) + 1 := (D.isMaxTreeDiagram_def ▸ hM).2.2
        refine hdesc.congr' ?_
        filter_upwards [hc (eventually_gt_atTop 0)] with i hci
        symm
        have hci_pos : 0 < c i := hci
        have hN0 : (Fintype.card (Vertex (n i)) : ℝ) ≠ 0 := vertexCard_ne_zero (n i)
        rw [walkDiagramWeight_zero_profile]
        change ((c i * (Fintype.card (Vertex (n i)) : ℝ)) * (c i) ^ (k * (q - 1)))⁻¹ *
            ((c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ E *
              ((Fintype.card (Vertex (n i))).descFactorial V : ℝ)) =
            ((Fintype.card (Vertex (n i))).descFactorial V : ℝ) /
              (Fintype.card (Vertex (n i)) : ℝ) ^ V
        rw [hMV, hME, div_pow, pow_succ (c i) (k * (q - 1)),
          show k * (q - 1) + 2 = (k * (q - 1) + 1) + 1 by omega,
          pow_succ (Fintype.card (Vertex (n i)) : ℝ) (k * (q - 1) + 1)]
        field_simp [hci_pos.ne', hN0]
      · simp only [hM, ↓reduceIte]
        have hV_lt : V < k * (q - 1) + 2 :=
          lt_of_le_of_ne (by omega) fun hEq ↦ hM ((D.isMaxTreeDiagram_iff hk hq).mpr ⟨hDc, hEq⟩)
        set m : ℕ := k * (q - 1) - (V - 2)
        set d : ℕ := E + 1 - V
        have hm1 : 1 ≤ m := by dsimp [m]; omega
        have hzero : Tendsto (fun i ↦
            (((c i) ^ m)⁻¹ * (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ d) *
              (((Fintype.card (Vertex (n i))).descFactorial V : ℝ) /
                (Fintype.card (Vertex (n i)) : ℝ) ^ V)) l (𝓝 0) := by
          have hc_inv : Tendsto (fun i ↦ ((c i) ^ m)⁻¹) l (𝓝 0) :=
            ((tendsto_pow_atTop (by omega : m ≠ 0)).comp hc).inv_tendsto_atTop
          have h1 : Tendsto (fun i ↦ ((c i) ^ m)⁻¹ *
              (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ d) l (𝓝 0) := by
            rcases Nat.eq_zero_or_pos d with hd0 | hdp
            · simpa [hd0] using hc_inv
            · simpa [zero_pow hdp.ne'] using hc_inv.mul (hp.pow d)
          simpa using h1.mul hdesc
        refine hzero.congr' ?_
        filter_upwards [hc (eventually_gt_atTop 0)] with i hci
        symm
        have hci_pos : 0 < c i := hci
        have hN0 : (Fintype.card (Vertex (n i)) : ℝ) ≠ 0 := vertexCard_ne_zero (n i)
        rw [walkDiagramWeight_zero_profile]
        change ((c i * (Fintype.card (Vertex (n i)) : ℝ)) * (c i) ^ (k * (q - 1)))⁻¹ *
            ((c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ E *
              ((Fintype.card (Vertex (n i))).descFactorial V : ℝ)) = _
        have hid := walk_order_identity hV2 hVE hN0 (c := c i)
          (R := (Fintype.card (Vertex (n i)) : ℝ))
        rw [mul_div_cancel_right₀ (c i) hN0] at hid
        have hpow_N : (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ E *
            (Fintype.card (Vertex (n i)) : ℝ) ^ V =
            (c i * (Fintype.card (Vertex (n i)) : ℝ)) * (c i) ^ (V - 2) *
              (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ d := by
          have hV_pred : (V - 1) + 1 = V := by omega
          calc (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ E *
                (Fintype.card (Vertex (n i)) : ℝ) ^ V
              = (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ E *
                  (Fintype.card (Vertex (n i)) : ℝ) *
                  (Fintype.card (Vertex (n i)) : ℝ) ^ (V - 1) := by
                conv_lhs => rw [← hV_pred, pow_succ]
                ring
            _ = _ := hid
        have hm_add : (V - 2) + m = k * (q - 1) := by dsimp [m]; omega
        rw [← hm_add, pow_add]
        field_simp [hci_pos.ne', hN0]
        linear_combination ((Fintype.card (Vertex (n i))).descFactorial V : ℝ) * hpow_N
    simp_rw [walkFamilyWeight_def, Finset.mul_sum]
    have hsum := tendsto_finset_sum _ hterm
    have heval : (∑ D ∈ Finset.univ.filter (WalkDiagram.IsEConnected (k := k) (q := q)),
        if D.IsMaxTreeDiagram then (1 : ℝ) else 0) = maxTreeDiagramCount k q := by
      have hflt : (Finset.univ.filter (WalkDiagram.IsEConnected (k := k) (q := q))).filter
          WalkDiagram.IsMaxTreeDiagram =
          Finset.univ.filter (WalkDiagram.IsMaxTreeDiagram (k := k) (q := q)) := by
        ext D; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨And.right, fun h ↦ ⟨(D.isMaxTreeDiagram_def ▸ h).1, h⟩⟩
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hflt, Finset.sum_const, nsmul_one,
        card_maxWalkTreeDiagrams hk hq]
    rwa [heval] at hsum
  have hraw := tendsto_cumulant_of_connected_sum hk hα (fun _ ↦ rfl)
    (by filter_upwards [hc (eventually_gt_atTop 0)] with i hi using hi.le) hp
    (by filter_upwards [hc (eventually_gt_atTop 0)] with i hci
        have hci_pos : 0 < c i := hci
        have hN_pos := vertexCard_pos (n i); positivity) hcon
  refine hraw.congr' ?_
  filter_upwards [hc (eventually_gt_atTop 0)] with i hci
  rw [cumulant_const_mul (zero_mem_interior_integrableExpSet_finite _ _) _ k,
    one_div, inv_pow, ← pow_mul, mul_comm (q - 1) k, mul_inv, ← mul_assoc]

/-- **Section 2 Remark 2 (Dilute `ψ = 0, R = N`)**: for classical homogeneous Erdős–Rényi
`G(N, c / N)` (`ψ = 0, R = N`) with `c → s` (`0 < c` eventually) and `n → ∞`,
`(c N)⁻¹ * cumulant (Y^{(α, q)}) k → diluteWalkCumulantLimit (fun _ ↦ 1) k q s`. -/
theorem tendsto_cumulant_openWalkCount_zeroProfile_dilute {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    {α s : ℝ} (hα : 0 ≤ α) {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c : ι → ℝ}
    (hn : Tendsto n l atTop) (hc : Tendsto c l (𝓝 s)) (hc_pos : ∀ᶠ i in l, 0 < c i) :
    Tendsto (fun i ↦ (c i * (Fintype.card (Vertex (n i)) : ℝ))⁻¹ *
      cumulant (openWalkCount (n i) q α (Fintype.card (Vertex (n i)) : ℝ) (fun _ ↦ 0)) k
        (erdosRenyiRadiusMeasure (n i) (c i) (Fintype.card (Vertex (n i)) : ℝ) (fun _ ↦ 0)))
      l (𝓝 (diluteWalkCumulantLimit (fun _ ↦ 1) k q s)) := by
  classical
  have hN : Tendsto (fun i ↦ (Fintype.card (Vertex (n i)) : ℝ)) l atTop := by
    simp_rw [vertexCard_real]
    exact ((tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop two_pos).atTop_add
      tendsto_const_nhds
  have hp : Tendsto (fun i ↦ c i / (Fintype.card (Vertex (n i)) : ℝ)) l (𝓝 0) :=
    hc.div_atTop hN
  have hcon : Tendsto (fun i ↦ (c i * (Fintype.card (Vertex (n i)) : ℝ))⁻¹ *
      walkFamilyWeight (n i) (c i) (Fintype.card (Vertex (n i)) : ℝ) α (fun _ ↦ 0)
        (Finset.univ.filter (WalkDiagram.IsEConnected (k := k) (q := q))))
      l (𝓝 (diluteWalkCumulantLimit (fun _ ↦ 1) k q s)) := by
    have hterm : ∀ D ∈ Finset.univ.filter (WalkDiagram.IsEConnected (k := k) (q := q)),
        Tendsto (fun i ↦ (c i * (Fintype.card (Vertex (n i)) : ℝ))⁻¹ *
          walkDiagramWeight (n i) (c i) (Fintype.card (Vertex (n i)) : ℝ) α (fun _ ↦ 0) D)
          l (𝓝 (if D.IsTreeDiagram then s ^ (D.graph.edgeFinset.card - 1) else 0)) := fun D hD ↦ by
      have hDc : D.IsEConnected := (Finset.mem_filter.mp hD).2
      let V : ℕ := D.V
      let E : ℕ := D.graph.edgeFinset.card
      have hV2 : 2 ≤ V := D.two_le_V hk hq
      have hVE : V ≤ E + 1 := D.V_le_edgeCard_add_one hk hDc
      have hdesc := tendsto_descFactorial_div_pow_vertexCard V hn
      set d : ℕ := E + 1 - V
      have hbase : Tendsto (fun i ↦
          ((c i) ^ (V - 2) * (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ d) *
            (((Fintype.card (Vertex (n i))).descFactorial V : ℝ) /
              (Fintype.card (Vertex (n i)) : ℝ) ^ V))
          l (𝓝 (if D.IsTreeDiagram then s ^ (E - 1) else 0)) := by
        by_cases hT : D.IsTreeDiagram
        · simp only [hT, ↓reduceIte]
          have hTV : V = E + 1 := (D.isTreeDiagram_iff.mp hT).2
          have hd0 : d = 0 := by dsimp [d]; omega
          have hVE_sub : V - 2 = E - 1 := by omega
          simpa [hd0, hVE_sub] using (hc.pow (V - 2)).mul hdesc
        · simp only [hT, ↓reduceIte]
          have hd_pos : 1 ≤ d := by
            have hne : V ≠ E + 1 := fun hEq ↦ hT (D.isTreeDiagram_iff.mpr ⟨hDc, hEq⟩)
            dsimp [d]; omega
          simpa [zero_pow (by omega : d ≠ 0)] using
            ((hc.pow (V - 2)).mul (hp.pow d)).mul hdesc
      refine hbase.congr' ?_
      filter_upwards [hc_pos] with i hci
      symm
      have hN0 : (Fintype.card (Vertex (n i)) : ℝ) ≠ 0 := vertexCard_ne_zero (n i)
      rw [walkDiagramWeight_zero_profile]
      change (c i * (Fintype.card (Vertex (n i)) : ℝ))⁻¹ *
          ((c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ E *
            ((Fintype.card (Vertex (n i))).descFactorial V : ℝ)) = _
      have hid := walk_order_identity hV2 hVE hN0 (c := c i)
        (R := (Fintype.card (Vertex (n i)) : ℝ))
      rw [mul_div_cancel_right₀ (c i) hN0] at hid
      have hpow_N : (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ E *
          (Fintype.card (Vertex (n i)) : ℝ) ^ V =
          (c i * (Fintype.card (Vertex (n i)) : ℝ)) * (c i) ^ (V - 2) *
            (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ d := by
        have hV_pred : (V - 1) + 1 = V := by omega
        calc (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ E *
              (Fintype.card (Vertex (n i)) : ℝ) ^ V
            = (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ E *
                (Fintype.card (Vertex (n i)) : ℝ) *
                (Fintype.card (Vertex (n i)) : ℝ) ^ (V - 1) := by
              conv_lhs => rw [← hV_pred, pow_succ]
              ring
          _ = _ := hid
      field_simp [hci.ne', hN0]
      linear_combination ((Fintype.card (Vertex (n i))).descFactorial V : ℝ) * hpow_N
    simp_rw [walkFamilyWeight_def, Finset.mul_sum]
    have hsum := tendsto_finset_sum _ hterm
    have heval : (∑ D ∈ Finset.univ.filter (WalkDiagram.IsEConnected (k := k) (q := q)),
        if D.IsTreeDiagram then s ^ (D.graph.edgeFinset.card - 1) else 0) =
        diluteWalkCumulantLimit (fun _ ↦ 1) k q s := by
      have hflt : (Finset.univ.filter (WalkDiagram.IsEConnected (k := k) (q := q))).filter
          WalkDiagram.IsTreeDiagram =
          Finset.univ.filter (WalkDiagram.IsTreeDiagram (k := k) (q := q)) := by
        ext D; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨And.right, fun h ↦ ⟨(D.isTreeDiagram_iff.mp h).1, h⟩⟩
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hflt, diluteWalkCumulantLimit_def]
      simp
    rwa [heval] at hsum
  exact tendsto_cumulant_of_connected_sum hk hα (fun _ ↦ rfl)
    (by filter_upwards [hc_pos] with i hi using hi.le) hp
    (by filter_upwards [hc_pos] with i hci
        exact mul_pos hci (vertexCard_pos (n i))) hcon

/-- **Section 2 Remark 2 (Sparse `ψ = 0, R = N`)**: for classical homogeneous Erdős–Rényi
`G(N, c / N)` (`ψ = 0, R = N`) with `c → 0` (`0 < c` eventually) and `n → ∞`,
`(c N)⁻¹ * cumulant (Y^{(α, q)}) k → 2^{k - 1}`. -/
theorem tendsto_cumulant_openWalkCount_zeroProfile_sparse {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    {α : ℝ} (hα : 0 ≤ α) {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c : ι → ℝ}
    (hn : Tendsto n l atTop) (hc : Tendsto c l (𝓝 0)) (hc_pos : ∀ᶠ i in l, 0 < c i) :
    Tendsto (fun i ↦ (c i * (Fintype.card (Vertex (n i)) : ℝ))⁻¹ *
      cumulant (openWalkCount (n i) q α (Fintype.card (Vertex (n i)) : ℝ) (fun _ ↦ 0)) k
        (erdosRenyiRadiusMeasure (n i) (c i) (Fintype.card (Vertex (n i)) : ℝ) (fun _ ↦ 0)))
      l (𝓝 ((2 : ℝ) ^ (k - 1))) := by
  simpa [diluteWalkCumulantLimit_zero_right hk hq] using
    tendsto_cumulant_openWalkCount_zeroProfile_dilute hk hq hα hn hc hc_pos

/-! ### 6. Section 2 Remark 3 (`(2.20)`) and Discrepancy Witnesses -/

/-- Repaired `(2.20)` evaluation of `Ξ_1^{(2,2)}(s) = s V_1^2 + V_2`. -/
theorem diluteWalkCumulantLimit_one_two (V : ℕ → ℝ) (s : ℝ) :
    diluteWalkCumulantLimit V 1 2 s = s * (V 1) ^ 2 + V 2 :=
  sum_treeDiagrams_one_two s V

/-- Repaired `(2.20)` evaluation of
`Ξ_2^{(2,2)}(s) = 8 s^2 V_1^2 V_2 + s (8 V_1 V_3 + 2 V_2^2) + 2 V_4`. -/
theorem diluteWalkCumulantLimit_two_two (V : ℕ → ℝ) (s : ℝ) :
    diluteWalkCumulantLimit V 2 2 s =
      8 * s ^ 2 * (V 1) ^ 2 * V 2 + s * (8 * V 1 * V 3 + 2 * (V 2) ^ 2) + 2 * V 4 :=
  sum_treeDiagrams_two_two s V

/-- **Counterexample to Literal `(2.20)` (`k = 1, q = 2`)**: on `benchmarkProfile`, for
every `s > 0`, the true dilute limit `s V_1^2 + V_2` strictly differs from the printed formula
`s V_1 + V_2` (since `V_1 ≥ 2 e^{-1} √π > 1`). -/
theorem diluteWalkCumulantLimit_one_two_ne_printed {s : ℝ} (hs : 0 < s) :
    diluteWalkCumulantLimit (profileMoment benchmarkProfile) 1 2 s ≠
      s * profileMoment benchmarkProfile 1 + profileMoment benchmarkProfile 2 := by
  rw [diluteWalkCumulantLimit_one_two]
  have hV1_gt : 1 < profileMoment benchmarkProfile 1 := by
    have hge : 2 * profileIntegral benchmarkProfile ≤ profileMoment benchmarkProfile 1 := by
      rw [profileIntegral_def, ← integral_const_mul, profileMoment_def]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity)
        (hasAllProfileMoments_benchmarkProfile 1) (Eventually.of_forall fun x ↦ ?_)
      dsimp; rw [sq_benchmarkProfile, pow_one]
      have : 0 ≤ x ^ 2 := sq_nonneg x
      have hexp : 0 ≤ Real.exp (-(x ^ 2 + 1)) := (Real.exp_pos _).le
      nlinarith
    have hgt1 : 1 < 2 * profileIntegral benchmarkProfile := by
      rw [profileIntegral_benchmarkProfile, Real.exp_neg, ← mul_assoc, mul_comm 2, mul_assoc,
        lt_inv_mul_iff₀ (Real.exp_pos 1), mul_one]
      have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h3 : (3 : ℝ) < 2 * Real.sqrt Real.pi := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3),
          ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_three])
      exact lt_trans he3 h3
    exact lt_of_lt_of_le hgt1 hge
  intro hEq
  have h1 : s * profileMoment benchmarkProfile 1 * (profileMoment benchmarkProfile 1 - 1) = 0 := by
    linarith
  have hpos : 0 < s * profileMoment benchmarkProfile 1 *
      (profileMoment benchmarkProfile 1 - 1) :=
    mul_pos (mul_pos hs (by linarith)) (sub_pos.mpr hV1_gt)
  linarith

/-- **Counterexample to Literal `(2.20)` (`k = 2, q = 2`)**: for every interaction profile
`ψ` with `HasAllProfileMoments ψ` (in particular `benchmarkProfile`) and every `s > 0`, the true
dilute limit strictly exceeds the printed formula `8 s^2 V_1^2 V_2 + 8 s V_1 V_3 + 2 V_4` by
`2 s V_2^2 > 0`. -/
theorem diluteWalkCumulantLimit_two_two_ne_printed {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : HasAllProfileMoments ψ) {s : ℝ} (hs : 0 < s) :
    diluteWalkCumulantLimit (profileMoment ψ) 2 2 s ≠
      8 * s ^ 2 * (profileMoment ψ 1) ^ 2 * profileMoment ψ 2 +
        8 * s * profileMoment ψ 1 * profileMoment ψ 3 + 2 * profileMoment ψ 4 := by
  rw [diluteWalkCumulantLimit_two_two]
  have hV2 : 0 < profileMoment ψ 2 := profileMoment_pos hψ.continuous hmom 2
  have hextra : 0 < 2 * s * (profileMoment ψ 2) ^ 2 := by positivity
  linarith

/-- Number `T^{(q)}(r)` of single `q`-step tree contractions with `r` edges (`(2.13)`). -/
noncomputable def singleWalkTreeCount (q r : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun D : WalkDiagram 1 q ↦
    D.IsTreeDiagram ∧ D.graph.edgeFinset.card = r)).card

/-- At `q = 2`, `singleWalkTreeCount 2 1 = 1` and `singleWalkTreeCount 2 2 = 1`. -/
theorem singleWalkTreeCount_two :
    singleWalkTreeCount 2 1 = 1 ∧ singleWalkTreeCount 2 2 = 1 := by
  classical
  obtain ⟨_, hmax, hmin⟩ := card_walkTreeDiagrams_one_two
  unfold singleWalkTreeCount
  have hf1 : Finset.univ.filter
      (fun D : WalkDiagram 1 2 ↦ D.IsTreeDiagram ∧ D.graph.edgeFinset.card = 1) =
      Finset.univ.filter WalkDiagram.IsMinTreeDiagram :=
    Finset.filter_congr fun D _ ↦
      ⟨fun ⟨hT, hE⟩ ↦ D.isMinTreeDiagram_iff.mpr
        ⟨(D.isTreeDiagram_iff.mp hT).1, by have := (D.isTreeDiagram_iff.mp hT).2; omega, hE⟩,
       fun hm ↦ ⟨hm.isTreeDiagram, (D.isMinTreeDiagram_iff.mp hm).2.2⟩⟩
  have hf2 : Finset.univ.filter
      (fun D : WalkDiagram 1 2 ↦ D.IsTreeDiagram ∧ D.graph.edgeFinset.card = 2) =
      Finset.univ.filter WalkDiagram.IsMaxTreeDiagram :=
    Finset.filter_congr fun D _ ↦
      ⟨fun ⟨hT, hE⟩ ↦ by
        rw [D.isMaxTreeDiagram_def]
        exact ⟨(D.isTreeDiagram_iff.mp hT).1, by have := (D.isTreeDiagram_iff.mp hT).2; omega, hE⟩,
       fun hm ↦ ⟨hm.isTreeDiagram, (D.isMaxTreeDiagram_def ▸ hm).2.2⟩⟩
  rw [hf1, hf2]
  exact ⟨hmin, hmax⟩

/-- Literal printed coefficient `ϕ_k^{(q,l)}` from `(2.13)`. -/
noncomputable def printedDiluteWalkCoeffZero (V₀ : ℝ) (k q l : ℕ) : ℝ := by
  classical
  exact (2 : ℝ) ^ ((k : ℤ) - 1) * V₀ ^ (l + 1 - k) * ((l + 1 - k : ℕ) : ℝ) ^ ((k : ℤ) - 2) *
    ∑ r ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 q).filter (fun r ↦ ∑ i, r i = l),
      ∏ i : Fin k, (r i : ℝ) * (singleWalkTreeCount q (r i) : ℝ)

/-- Literal printed dilute polynomial `∑_{l=1}^{k(q-1)+1} s^l ϕ_k^{(q,l)}` from `(2.12)`. -/
noncomputable def printedDiluteWalkPolyZero (V₀ : ℝ) (k q : ℕ) (s : ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 (k * (q - 1) + 1), s ^ l * printedDiluteWalkCoeffZero V₀ k q l

/-- **Counterexample to Literal `(2.12)–(2.13)` at `(k, q) = (1, 2)`**: at `s = 2`, for
every `V₀ > 0` (in particular `profileIntegral benchmarkProfile`), `(2.12)–(2.13)` evaluates to
`4 V₀^2 + 2 V₀`, strictly differing from the true limit `2 V₀^2 + V₀`. -/
theorem printedDiluteWalkPolyZero_one_two_ne {V₀ : ℝ} (hV₀ : 0 < V₀) :
    printedDiluteWalkPolyZero V₀ 1 2 2 ≠ diluteWalkCumulantLimitZero V₀ 1 2 2 := by
  classical
  rw [diluteWalkCumulantLimitZero_def, diluteWalkCumulantLimit_one_two]
  obtain ⟨hT1, hT2⟩ := singleWalkTreeCount_two
  have hl1 : printedDiluteWalkCoeffZero V₀ 1 2 1 = V₀ := by
    unfold printedDiluteWalkCoeffZero
    have hfilt : (Fintype.piFinset fun _ : Fin 1 ↦ Finset.Icc (1 : ℕ) 2).filter
        (fun r : Fin 1 → ℕ ↦ ∑ i, r i = 1) = {fun _ ↦ 1} := by
      ext r; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Fin.sum_univ_one,
        Finset.mem_singleton]
      exact ⟨fun ⟨_, hr⟩ ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact hr,
        fun h ↦ by subst h; decide⟩
    rw [hfilt, Finset.sum_singleton, Fin.prod_univ_one, hT1]; norm_num
  have hl2 : printedDiluteWalkCoeffZero V₀ 1 2 2 = V₀ ^ 2 := by
    unfold printedDiluteWalkCoeffZero
    have hfilt : (Fintype.piFinset fun _ : Fin 1 ↦ Finset.Icc (1 : ℕ) 2).filter
        (fun r : Fin 1 → ℕ ↦ ∑ i, r i = 2) = {fun _ ↦ 2} := by
      ext r; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Fin.sum_univ_one,
        Finset.mem_singleton]
      exact ⟨fun ⟨_, hr⟩ ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact hr,
        fun h ↦ by subst h; decide⟩
    rw [hfilt, Finset.sum_singleton, Fin.prod_univ_one, hT2]; norm_num; ring
  have hpoly : printedDiluteWalkPolyZero V₀ 1 2 2 = 4 * V₀ ^ 2 + 2 * V₀ := by
    unfold printedDiluteWalkPolyZero
    rw [show Finset.Icc 1 (1 * (2 - 1) + 1) = {1, 2} by decide,
      Finset.sum_pair (by decide), hl1, hl2]; ring
  rw [hpoly]
  have hsq : 0 < V₀ ^ 2 := sq_pos_of_pos hV₀
  linarith

/-- **Counterexample to Literal `(2.12)–(2.13)` at `(k, q) = (2, 2)`**: at `s = 1`, for
every `V₀ > 0`, `(2.12)–(2.13)` evaluates to `8 V₀^2 + 2 V₀` (and even extending `l` up to
`k * q = 4` gives `8 V₀^3 + 8 V₀^2 + 2 V₀`, still omitting the `2` full-overlap `E = 2, V = 3`
tree diagrams), strictly differing from the true limit `8 V₀^3 + 10 V₀^2 + 2 V₀`. -/
theorem printedDiluteWalkPolyZero_two_two_ne {V₀ : ℝ} (hV₀ : 0 < V₀) :
    printedDiluteWalkPolyZero V₀ 2 2 1 ≠ diluteWalkCumulantLimitZero V₀ 2 2 1 ∧
      (∑ l ∈ Finset.Icc 2 4, printedDiluteWalkCoeffZero V₀ 2 2 l) ≠
        diluteWalkCumulantLimitZero V₀ 2 2 1 := by
  classical
  rw [diluteWalkCumulantLimitZero_def, diluteWalkCumulantLimit_two_two]
  obtain ⟨hT1, hT2⟩ := singleWalkTreeCount_two
  have hpi : ∀ l : ℕ,
      (∑ r ∈ (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (1 : ℕ) 2).filter
          (fun r : Fin 2 → ℕ ↦ ∑ i, r i = l),
        ∏ i : Fin 2, (r i : ℝ) * (singleWalkTreeCount 2 (r i) : ℝ)) =
      ∑ p ∈ (Finset.Icc (1 : ℕ) 2 ×ˢ Finset.Icc (1 : ℕ) 2).filter
          (fun p : ℕ × ℕ ↦ p.1 + p.2 = l),
        (p.1 : ℝ) * (singleWalkTreeCount 2 p.1 : ℝ) *
          ((p.2 : ℝ) * (singleWalkTreeCount 2 p.2 : ℝ)) := fun l ↦ by
    refine Finset.sum_bij (fun r _ ↦ (r 0, r 1)) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Fin.sum_univ_two] at hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr.1 0, hr.1 1⟩, hr.2⟩
    · intro r₁ _ r₂ _ h
      funext i; fin_cases i
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    · intro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      refine ⟨![a, b], Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩, rfl⟩
      · fin_cases i <;> simp [hp.1.1, hp.1.2]
      · simp [Fin.sum_univ_two, hp.2]
    · intro r _; simp [Fin.prod_univ_two]
  have hl1 : printedDiluteWalkCoeffZero V₀ 2 2 1 = 0 := by
    unfold printedDiluteWalkCoeffZero; rw [hpi 1]
    have hemp : (Finset.Icc 1 2 ×ˢ Finset.Icc 1 2).filter (fun p : ℕ × ℕ ↦ p.1 + p.2 = 1) = ∅ := by
      decide
    rw [hemp]; simp
  have hl2 : printedDiluteWalkCoeffZero V₀ 2 2 2 = 2 * V₀ := by
    unfold printedDiluteWalkCoeffZero; rw [hpi 2]
    have hs2 : (Finset.Icc 1 2 ×ˢ Finset.Icc 1 2).filter (fun p : ℕ × ℕ ↦ p.1 + p.2 = 2) =
        {(1, 1)} := by decide
    rw [hs2, Finset.sum_singleton, hT1]; norm_num
  have hl3 : printedDiluteWalkCoeffZero V₀ 2 2 3 = 8 * V₀ ^ 2 := by
    unfold printedDiluteWalkCoeffZero; rw [hpi 3]
    have hs3 : (Finset.Icc 1 2 ×ˢ Finset.Icc 1 2).filter (fun p : ℕ × ℕ ↦ p.1 + p.2 = 3) =
        {(1, 2), (2, 1)} := by decide
    rw [hs3, Finset.sum_pair (by decide), hT1, hT2]; norm_num; ring
  have hl4 : printedDiluteWalkCoeffZero V₀ 2 2 4 = 8 * V₀ ^ 3 := by
    unfold printedDiluteWalkCoeffZero; rw [hpi 4]
    have hs4 : (Finset.Icc 1 2 ×ˢ Finset.Icc 1 2).filter (fun p : ℕ × ℕ ↦ p.1 + p.2 = 4) =
        {(2, 2)} := by decide
    rw [hs4, Finset.sum_singleton, hT2]; norm_num; ring
  have hpoly : printedDiluteWalkPolyZero V₀ 2 2 1 = 8 * V₀ ^ 2 + 2 * V₀ := by
    unfold printedDiluteWalkPolyZero
    have hIcc : Finset.Icc 1 (2 * (2 - 1) + 1) = {1, 2, 3} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hl1, hl2, hl3]; ring
  have hext : (∑ l ∈ Finset.Icc 2 4, printedDiluteWalkCoeffZero V₀ 2 2 l) =
      8 * V₀ ^ 3 + 8 * V₀ ^ 2 + 2 * V₀ := by
    have hIcc : Finset.Icc 2 4 = {2, 3, 4} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hl2, hl3, hl4]; ring
  rw [hpoly, hext]
  have hsq : 0 < V₀ ^ 2 := sq_pos_of_pos hV₀
  have hcub : 0 < V₀ ^ 3 := pow_pos hV₀ 3
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2407_11667
