module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Khorunzhiy, "Limit theorems for walks
   and triangles on Erdős-Rényi random graphs with large interaction radius", arXiv:2407.11667,
   https://arxiv.org/abs/2407.11667. Original paper copyright (c) 2026 O. Khorunzhiy, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2407_11667.TriangleCumulants

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Section 2 Remarks 1–3, Fourier Specializations, and Classical `ψ = 0` Limits

This module formalizes Section 2 Remarks 1, 2, and 3 (`(2.25)–(2.28)`) for triangle cumulants,
including the constant-concentration sparse regime (`Remark 1`), explicit Fourier-space and
dilute-regime formulas for `Θ_1` and `Θ_2` (`Remark 2`), concrete discrepancy witnesses for
the literal printed expressions `(2.25)` and `(2.26)`, and classical homogeneous Erdős–Rényi
`G(N, c / N)` (`ψ = 0, R = N`) cumulant convergence (`Remark 3`, `(2.27)–(2.28)`) under standard
Lean axioms (`arXiv:2407.11667`).

## Main declarations

- `Papers.«arxiv-2407.11667».tendsto_cumulant_closedWalkCount_three_constantConcSparse`:
  Section 2 Remark 1 (`c = c₀ > 0`, `R → ∞`, `R / N → 0`).
- `Papers.«arxiv-2407.11667».denseTriCumulantLimit_one_eq_fourier`,
  `Papers.«arxiv-2407.11667».denseTriCumulantLimit_two_eq_fourier`,
  `Papers.«arxiv-2407.11667».diluteTriCumulantLimit_one_eq`,
  `Papers.«arxiv-2407.11667».diluteTriCumulantLimit_two_eq`:
  Section 2 Remark 2 (`(2.25)–(2.26)` repaired).
- `Papers.«arxiv-2407.11667».denseTriCumulantLimit_one_ne_printed`,
  `Papers.«arxiv-2407.11667».denseTriCumulantLimit_two_ne_printed`,
  `Papers.«arxiv-2407.11667».diluteTriCumulantLimit_two_ne_printed`:
  Counterexample theorems to literal `(2.25)` and `(2.26)`.
- `Papers.«arxiv-2407.11667».tendsto_cumulant_closedWalkCount_three_zeroProfile_dense`,
  `Papers.«arxiv-2407.11667».tendsto_cumulant_closedWalkCount_three_zeroProfile_dilute`,
  `Papers.«arxiv-2407.11667».tendsto_cumulant_closedWalkCount_three_zeroProfile_sparse`:
  Section 2 Remark 3 (`ψ = 0, R = N`, `(2.27)–(2.28)`).

## Source correspondence

`LTWT-06-26.tex`, Section 2, Remarks 1–3 (`(2.25)–(2.28)`).

## Formalization notes

- In `(2.25)`, `Θ_1^{(α, i)}` is printed with `h̃_2^{(α)}(p)` instead of `h̃_1^{(α)}(p)`, and
  `Θ_2^{(α, i)}` is printed with prefactor `9 / π` instead of `9 / (2 π^2)` (where
  `((h̃_1)^2 * h̃_2)(p) = ∫ (h̃_1(q))^2 h̃_2(p - q) dq` is the unnormalized convolution, so
  `18 * (1 / (4 π^2)) = 9 / (2 π^2)`).
- In `(2.26)`, `Θ_2^{(α, ii)}(s)` prints `+ 3 s Θ_1^{(α, i)}` instead of `+ 6 s H̃_2^{(α, 3)}`:
  there are `6^{2 - 1} = 6` minimal two-triangle diagrams, each with edge multiplicity `2`.
- In `(2.28)`, the homogeneous prefactor prints `(1 / 3) 6^{u - 1}` instead of `(1 / 2) 6^k`
  (`homogTriangleTreePoly`, see `printedTrianglePrefactor_ne_homogTriangleTreePoly`).
-/

public section

namespace Papers.arxiv_2407_11667

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped BigOperators

private lemma tendsto_finset_sum_rem {α ι : Type*} {l : Filter ι} (s : Finset α)
    {f : α → ι → ℝ} {g : α → ℝ} (h : ∀ a ∈ s, Tendsto (f a) l (𝓝 (g a))) :
    Tendsto (fun i ↦ ∑ a ∈ s, f a i) l (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

/-! ### 1. Section 2 Remarks 1–2 (`(2.25)–(2.26)`) and Discrepancy Witnesses -/

/-- **Section 2 Remark 1 (Constant-Concentration Sparse Triangle Regime)**: when `c = c₀ > 0` is
held constant while `n → ∞`, `R → ∞`, and `R / N → 0`,
`(N^2 / (c₀^3 R^2)) * cumulant (X^{(α, 3)}) k` converges to `sparseTriCumulantLimit α ψ k`. -/
theorem tendsto_cumulant_closedWalkCount_three_constantConcSparse {k : ℕ} (hk : 1 ≤ k)
    {α c₀ : ℝ} (hα : 0 ≤ α) {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : α = 0 ∨ HasAllProfileMoments ψ)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {R : ι → ℝ}
    (hreg : IsConstantConcSparseRegime l n c₀ R) :
    Tendsto (fun i ↦
      ((Fintype.card (Vertex (n i)) : ℝ) ^ 2 / (c₀ ^ 3 * R i ^ 2)) *
        cumulant (closedWalkCount (n i) 3 α (R i) ψ) k
          (erdosRenyiRadiusMeasure (n i) c₀ (R i) ψ))
      l (𝓝 (sparseTriCumulantLimit α ψ k)) := by
  have hu : Tendsto (fun i ↦ c₀ ^ 2 * R i / (Fintype.card (Vertex (n i)) : ℝ) ^ 2) l (𝓝 0) := by
    have hev : ∀ i, c₀ ^ 2 * R i / (Fintype.card (Vertex (n i)) : ℝ) ^ 2 =
        c₀ * (c₀ / (Fintype.card (Vertex (n i)) : ℝ)) *
          (R i / (Fintype.card (Vertex (n i)) : ℝ)) := fun i ↦ by ring
    simp_rw [hev]
    simpa using (tendsto_const_nhds.mul hreg.tendsto_c_div_card).mul hreg.2.2.2
  obtain ⟨_, hcon⟩ := tendsto_triFamilyWeight_sparse_div_aux hk hψ hmom
    hreg.2.1 hreg.2.2.1 hreg.2.2.2 hreg.tendsto_c_div_card hu (Eventually.of_forall fun _ ↦ hreg.1)
  have hc0_pos : 0 < c₀ := hreg.1
  refine (tendsto_tri_cumulant_of_connected_sum hk hα hψ.even
    (Eventually.of_forall fun _ ↦ hc0_pos.le) hreg.tendsto_c_div_card
    (by filter_upwards [hreg.2.2.1 (eventually_ge_atTop 1)] with i hRi
        have hR0 : 0 < R i := zero_lt_one.trans_le hRi
        have hN0 := vertexCard_pos (n i)
        positivity)
    hcon).congr fun i ↦ by rw [inv_div]

/-- **Repaired `(2.25)` (`k = 1`)**: `Θ_1^{(α, i)} = (1 / (2 π)) ∫ (h̃_1^{(α)}(p))^3 dp`. -/
theorem denseTriCumulantLimit_one_eq_fourier {α : ℝ} {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : α = 0 ∨ HasAllProfileMoments ψ) :
    denseTriCumulantLimit α ψ 1 =
      (1 / (2 * Real.pi)) * ∫ p : ℝ, (edgeKernelFourier α ψ 1 p) ^ 3 := by
  rw [denseTriCumulantLimit_def, sum_maxTriTreeDiagrams_one_spatialIntegral hψ hmom,
    ← triangleFourierIntegral_eq_spatial hψ (hmom.elim Or.inl (Or.inr ∘ Or.inr)),
    triangleFourierIntegral_def]

/-- **Repaired `(2.25)` (`k = 2`)**:
`Θ_2^{(α, i)} = (9 / (2 π^2)) ∫ (∫ (h̃_1^{(α)}(q))^2 h̃_2^{(α)}(p - q) dq) (h̃_1^{(α)}(p))^2 dp`. -/
theorem denseTriCumulantLimit_two_eq_fourier {α : ℝ} {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : α = 0 ∨ HasAllProfileMoments ψ) :
    denseTriCumulantLimit α ψ 2 =
      (9 / (2 * Real.pi ^ 2)) *
        ∫ p : ℝ, (∫ q : ℝ, (edgeKernelFourier α ψ 1 q) ^ 2 * edgeKernelFourier α ψ 2 (p - q)) *
          (edgeKernelFourier α ψ 1 p) ^ 2 := by
  rw [denseTriCumulantLimit_def, sum_maxTriTreeDiagrams_two_spatialIntegral hψ hmom,
    doubleTriangleSpatialIntegral_eq_fourier hψ hmom]
  ring

/-- **Counterexample to Literal `(2.25)` (`k = 1`, `α = 1`)**: for every interaction profile
`ψ` with `HasAllProfileMoments ψ` (in particular `benchmarkProfile`), `Θ_1^{(1, i)}` strictly
differs from the printed expression `(1 / (2 π)) ∫ (h̃_2^{(1)}(p))^3 dp`. -/
theorem denseTriCumulantLimit_one_ne_printed {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : HasAllProfileMoments ψ) :
    denseTriCumulantLimit 1 ψ 1 ≠
      (1 / (2 * Real.pi)) * ∫ p : ℝ, (edgeKernelFourier 1 ψ 2 p) ^ 3 := by
  rw [denseTriCumulantLimit_one_eq_fourier hψ (Or.inr hmom), ← triangleFourierIntegral_def,
    ← triangleFourierIntegral_def]
  exact (triangleFourierIntegral_one_lt_two hψ hmom).ne

/-- **Counterexample to Literal `(2.25)` (`k = 2`)**: for every `0 ≤ α` and interaction
profile `ψ` with `α = 0 ∨ HasAllProfileMoments ψ` (in particular `benchmarkProfile`),
`Θ_2^{(α, i)}` strictly differs from the printed expression with prefactor `9 / π` instead of
`9 / (2 π^2)`. -/
theorem denseTriCumulantLimit_two_ne_printed {α : ℝ} (hα : 0 ≤ α) {ψ : ℝ → ℝ}
    (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ) :
    denseTriCumulantLimit α ψ 2 ≠
      (9 / Real.pi) *
        ∫ p : ℝ, (∫ q : ℝ, (edgeKernelFourier α ψ 1 q) ^ 2 * edgeKernelFourier α ψ 2 (p - q)) *
          (edgeKernelFourier α ψ 1 p) ^ 2 := by
  set I : ℝ := ∫ p : ℝ,
    (∫ q : ℝ, (edgeKernelFourier α ψ 1 q) ^ 2 * edgeKernelFourier α ψ 2 (p - q)) *
      (edgeKernelFourier α ψ 1 p) ^ 2
  have hdt := doubleTriangleSpatialIntegral_eq_fourier hψ hmom
  have hdt_pos := doubleTriangleSpatialIntegral_pos hψ hα hmom
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hI_pos : 0 < I := by
    have : 0 < (1 / (4 * Real.pi ^ 2)) * I := hdt ▸ hdt_pos
    exact pos_of_mul_pos_right this (by positivity)
  rw [denseTriCumulantLimit_two_eq_fourier hψ hmom]
  change (9 / (2 * Real.pi ^ 2)) * I ≠ (9 / Real.pi) * I
  intro hEq
  have hcoef : 9 / (2 * Real.pi ^ 2) = 9 / Real.pi := mul_right_cancel₀ hI_pos.ne' hEq
  have h2pi : 2 * Real.pi = 1 := by
    field_simp [hpi_pos.ne'] at hcoef
    nlinarith
  linarith [Real.pi_gt_three]

/-- **Evaluation of `(2.26)` at `k = 1`**: `Θ_1^{(α, ii)}(s) = s Θ_1^{(α, i)}`. -/
theorem diluteTriCumulantLimit_one_eq {α : ℝ} {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : α = 0 ∨ HasAllProfileMoments ψ) (s : ℝ) :
    diluteTriCumulantLimit α ψ 1 s = s * denseTriCumulantLimit α ψ 1 := by
  rw [diluteTriCumulantLimit_def, denseTriCumulantLimit_def,
    sum_superTriangleTrees_one_spatialIntegral hψ hmom s,
    sum_maxTriTreeDiagrams_one_spatialIntegral hψ hmom]

/-- **Repaired `(2.26)` (`k = 2`)**:
`Θ_2^{(α, ii)}(s) = s^2 Θ_2^{(α, i)} + 6 s H̃_2^{(α, 3)}`. -/
theorem diluteTriCumulantLimit_two_eq {α : ℝ} {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : α = 0 ∨ HasAllProfileMoments ψ) (s : ℝ) :
    diluteTriCumulantLimit α ψ 2 s =
      s ^ 2 * denseTriCumulantLimit α ψ 2 + 6 * s * triangleFourierIntegral α ψ 2 := by
  rw [diluteTriCumulantLimit_def, denseTriCumulantLimit_def,
    sum_superTriangleTrees_two_spatialIntegral hψ hmom s,
    sum_maxTriTreeDiagrams_two_spatialIntegral hψ hmom,
    triangleFourierIntegral_eq_spatial hψ (hmom.elim Or.inl (Or.inr ∘ Or.inr))]
  ring

/-- **Counterexample to Literal `(2.26)` (`k = 2`)**: for every `0 ≤ α`, `0 < s`, and
interaction profile `ψ` with `α = 0 ∨ HasAllProfileMoments ψ` (in particular `benchmarkProfile`),
`Θ_2^{(α, ii)}(s)` strictly exceeds the printed formula `s^2 Θ_2^{(α, i)} + 3 s Θ_1^{(α, i)}`. -/
theorem diluteTriCumulantLimit_two_ne_printed {α s : ℝ} (hα : 0 ≤ α) (hs : 0 < s)
    {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (hmom : α = 0 ∨ HasAllProfileMoments ψ) :
    diluteTriCumulantLimit α ψ 2 s ≠
      s ^ 2 * denseTriCumulantLimit α ψ 2 + 3 * s * denseTriCumulantLimit α ψ 1 := by
  rw [diluteTriCumulantLimit_two_eq hψ hmom s, denseTriCumulantLimit_one_eq_fourier hψ hmom,
    ← triangleFourierIntegral_def]
  have hH1_pos : 0 < triangleFourierIntegral α ψ 1 :=
    triangleFourierIntegral_pos hψ hα (hmom.elim Or.inl (Or.inr ∘ Or.inr))
  have hH_le : triangleFourierIntegral α ψ 1 ≤ triangleFourierIntegral α ψ 2 := by
    rw [triangleFourierIntegral_eq_spatial hψ (hmom.elim Or.inl (Or.inr ∘ Or.inr)),
      triangleFourierIntegral_eq_spatial hψ (hmom.elim Or.inl (Or.inr ∘ Or.inr)),
      ← graphSpatialIntegral_triangle hψ 1 (hmom.elim Or.inl (Or.inr ∘ Or.inr)),
      ← graphSpatialIntegral_triangle hψ 2 (hmom.elim Or.inl (Or.inr ∘ Or.inr))]
    have hc3 : (SimpleGraph.cycleGraph 3).Connected := by
      refine { preconnected := fun u v ↦ ?_, nonempty := ⟨0⟩ }
      have h0 : ∀ w : Fin 3, (SimpleGraph.cycleGraph 3).Reachable 0 w := fun w ↦ by
        fin_cases w
        · exact SimpleGraph.Reachable.rfl
        · exact SimpleGraph.Adj.reachable (by decide)
        · exact SimpleGraph.Adj.reachable (by decide)
      exact (h0 u).symm.trans (h0 v)
    have hn : Tendsto (fun m : ℕ ↦ m ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
    have hR : Tendsto (fun m : ℕ ↦ (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hRN : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m ^ 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
      refine (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp [Function.comp]; push_cast; field_simp [hm0]
    have ht1 := tendsto_connectedGraph_sum_div (SimpleGraph.cycleGraph 3) hc3 hψ (fun _ ↦ 1)
      (fun _ _ ↦ hmom.elim Or.inl (Or.inr ∘ Or.inr)) hn hR hRN
    have ht2 := tendsto_connectedGraph_sum_div (SimpleGraph.cycleGraph 3) hc3 hψ (fun _ ↦ 2)
      (fun _ _ ↦ hmom.elim Or.inl (Or.inr ∘ Or.inr)) hn hR hRN
    refine le_of_tendsto_of_tendsto ht1 ht2 (Eventually.of_forall fun m ↦ ?_)
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) (by positivity)
    gcongr with e _
    · intro e' _
      induction e' using Sym2.ind with | _ u v =>
      rw [sym2EdgeKernel_mk]; exact edgeKernel_nonneg hα ψ 1 _
    · induction e using Sym2.ind with | _ u v =>
      rw [sym2EdgeKernel_mk, sym2EdgeKernel_mk, edgeKernel_def, edgeKernel_def, pow_one]
      have h1 : 1 + α * (ψ (|((s u : ℤ) : ℝ) - ((s v : ℤ) : ℝ)| / (m : ℝ))) ^ 2 ≤
          (1 + α * (ψ (|((s u : ℤ) : ℝ) - ((s v : ℤ) : ℝ)| / (m : ℝ))) ^ 2) ^ 2 := by
        have : 0 ≤ α * (ψ (|((s u : ℤ) : ℝ) - ((s v : ℤ) : ℝ)| / (m : ℝ))) ^ 2 :=
          mul_nonneg hα (sq_nonneg _)
        nlinarith
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  nlinarith

/-! ### 2. Section 2 Remark 3: Classical `ψ = 0, R = N` Specialization (`(2.27)–(2.28)`) -/

private lemma triDiagramWeight_zero_profile {k n : ℕ} {c : ℝ} (hc0 : 0 ≤ c)
    (hcN : c ≤ 2 * (n : ℝ) + 1) (α R : ℝ) (D : TriDiagram k) :
    triDiagramWeight n c α R (fun _ ↦ 0) D =
      (c / (Fintype.card (Vertex n) : ℝ)) ^ D.graph.edgeFinset.card *
        ((Fintype.card (Vertex n)).descFactorial D.V : ℝ) := by
  rw [triDiagramWeight_eq_sum_prod hc0 hcN α R (fun _ ↦ rfl) D, ← vertexCard_real n]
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

private lemma tendsto_descFactorial_div_pow_vertexCard_tri (V : ℕ) {ι : Type*} {l : Filter ι}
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

private lemma triDiagramWeight_zero_profile_order {k n : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc0 : 0 ≤ c)
    (hcN : c ≤ 2 * (n : ℝ) + 1) (α : ℝ) {D : TriDiagram k} (hDc : D.IsEConnected) :
    triDiagramWeight n c α (Fintype.card (Vertex n) : ℝ) (fun _ ↦ 0) D =
      ((c * (Fintype.card (Vertex n) : ℝ)) *
        (c ^ 2 / (Fintype.card (Vertex n) : ℝ)) ^ (D.V - 2) *
        (c / (Fintype.card (Vertex n) : ℝ)) ^ (D.graph.edgeFinset.card + 3 - 2 * D.V)) *
        (((Fintype.card (Vertex n)).descFactorial D.V : ℝ) /
          (Fintype.card (Vertex n) : ℝ) ^ D.V) := by
  have hN0 : (Fintype.card (Vertex n) : ℝ) ≠ 0 := vertexCard_ne_zero n
  have hV3 : 3 ≤ D.V := D.three_le_V hk
  have hVE : 2 * D.V ≤ D.graph.edgeFinset.card + 3 := D.two_mul_V_le_edgeCard_add_three hDc
  rw [triDiagramWeight_zero_profile hc0 hcN]
  have hid := tri_order_identity hV3 hVE hN0 (c := c) (R := (Fintype.card (Vertex n) : ℝ))
  have hu_simp : c ^ 2 * (Fintype.card (Vertex n) : ℝ) / (Fintype.card (Vertex n) : ℝ) ^ 2 =
      c ^ 2 / (Fintype.card (Vertex n) : ℝ) := by
    rw [sq (Fintype.card (Vertex n) : ℝ)]; field_simp [hN0]
  rw [hu_simp] at hid
  have hpow_N : (c / (Fintype.card (Vertex n) : ℝ)) ^ D.graph.edgeFinset.card *
      (Fintype.card (Vertex n) : ℝ) ^ D.V =
      (c * (Fintype.card (Vertex n) : ℝ)) *
        (c ^ 2 / (Fintype.card (Vertex n) : ℝ)) ^ (D.V - 2) *
        (c / (Fintype.card (Vertex n) : ℝ)) ^ (D.graph.edgeFinset.card + 3 - 2 * D.V) := by
    calc (c / (Fintype.card (Vertex n) : ℝ)) ^ D.graph.edgeFinset.card *
            (Fintype.card (Vertex n) : ℝ) ^ D.V
        = (c / (Fintype.card (Vertex n) : ℝ)) ^ D.graph.edgeFinset.card *
            (Fintype.card (Vertex n) : ℝ) *
            (Fintype.card (Vertex n) : ℝ) ^ (D.V - 1) := by
          have hpow_V : (Fintype.card (Vertex n) : ℝ) ^ D.V =
              (Fintype.card (Vertex n) : ℝ) ^ (D.V - 1) * (Fintype.card (Vertex n) : ℝ) := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ D.V)]
          rw [hpow_V]; ring
      _ = _ := hid
  field_simp [hN0]
  linear_combination ((Fintype.card (Vertex n)).descFactorial D.V : ℝ) * hpow_N

private lemma tendsto_c_div_card_of_sq_div {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c : ι → ℝ}
    {s : ℝ} (hn : Tendsto n l atTop)
    (hu : Tendsto (fun i ↦ c i ^ 2 / (Fintype.card (Vertex (n i)) : ℝ)) l (𝓝 s))
    (hc_pos : ∀ᶠ i in l, 0 < c i) :
    Tendsto (fun i ↦ c i / (Fintype.card (Vertex (n i)) : ℝ)) l (𝓝 0) := by
  have hN : Tendsto (fun i ↦ (Fintype.card (Vertex (n i)) : ℝ)) l atTop := by
    simp_rw [vertexCard_real]
    exact ((tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop two_pos).atTop_add
      tendsto_const_nhds
  have hp_sq : Tendsto (fun i ↦ (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ 2) l (𝓝 0) := by
    have hev : ∀ i, (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ 2 =
        (c i ^ 2 / (Fintype.card (Vertex (n i)) : ℝ)) /
          (Fintype.card (Vertex (n i)) : ℝ) := fun i ↦ by
      rw [div_pow, sq (Fintype.card (Vertex (n i)) : ℝ), div_div]
    simp_rw [hev]; exact hu.div_atTop hN
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hp_sq
  rw [Function.comp_def, Real.sqrt_zero] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [hc_pos] with i hci
  exact Real.sqrt_sq (div_nonneg hci.le (vertexCard_pos (n i)).le)

/-- **Section 2 Remark 3 (Dense `ψ = 0, R = N`, `(2.27)`)**: for classical homogeneous Erdős–Rényi
`G(N, c / N)` (`ψ = 0, R = N`) with `c^2 / N → ∞` and `c / N → 0`,
`(c N)⁻¹ * cumulant ((N / c^2) X^{(α, 3)}) k` converges to
`maxTreeDiagramCount k 3 = 2^{k - 1} 3^k (2k + 1)^{k - 2}`. -/
theorem tendsto_cumulant_closedWalkCount_three_zeroProfile_dense {k : ℕ} (hk : 1 ≤ k)
    {α : ℝ} (hα : 0 ≤ α) {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c : ι → ℝ}
    (hn : Tendsto n l atTop) (hc : Tendsto c l atTop)
    (hp : Tendsto (fun i ↦ c i / (Fintype.card (Vertex (n i)) : ℝ)) l (𝓝 0))
    (hu : Tendsto (fun i ↦ c i ^ 2 / (Fintype.card (Vertex (n i)) : ℝ)) l atTop) :
    Tendsto (fun i ↦ (c i * (Fintype.card (Vertex (n i)) : ℝ))⁻¹ * cumulant
      (fun G ↦ ((Fintype.card (Vertex (n i)) : ℝ) / c i ^ 2) *
        closedWalkCount (n i) 3 α (Fintype.card (Vertex (n i)) : ℝ) (fun _ ↦ 0) G) k
      (erdosRenyiRadiusMeasure (n i) (c i) (Fintype.card (Vertex (n i)) : ℝ) (fun _ ↦ 0)))
      l (𝓝 (maxTreeDiagramCount k 3)) := by
  classical
  have hc_pos : ∀ᶠ i in l, 0 < c i := hc (eventually_gt_atTop 0)
  have hc_le : ∀ᶠ i in l, c i ≤ 2 * (n i : ℝ) + 1 := by
    filter_upwards [hp.eventually (gt_mem_nhds zero_lt_one)] with i hi
    have h := (div_le_one (vertexCard_pos (n i))).mp hi.le
    rwa [vertexCard_real] at h
  have hcon : Tendsto (fun i ↦
      ((c i * (Fintype.card (Vertex (n i)) : ℝ)) *
        (c i ^ 2 / (Fintype.card (Vertex (n i)) : ℝ)) ^ k)⁻¹ *
        triFamilyWeight (n i) (c i) α (Fintype.card (Vertex (n i)) : ℝ) (fun _ ↦ 0)
          (Finset.univ.filter (TriDiagram.IsEConnected (k := k))))
      l (𝓝 (maxTreeDiagramCount k 3)) := by
    have hterm : ∀ D ∈ Finset.univ.filter (TriDiagram.IsEConnected (k := k)),
        Tendsto (fun i ↦
          ((c i * (Fintype.card (Vertex (n i)) : ℝ)) *
            (c i ^ 2 / (Fintype.card (Vertex (n i)) : ℝ)) ^ k)⁻¹ *
            triDiagramWeight (n i) (c i) α (Fintype.card (Vertex (n i)) : ℝ) (fun _ ↦ 0) D)
          l (𝓝 (if D.IsMaxTriTree then (1 : ℝ) else 0)) := fun D hD ↦ by
      have hDc : D.IsEConnected := (Finset.mem_filter.mp hD).2
      have hdesc := tendsto_descFactorial_div_pow_vertexCard_tri D.V hn
      by_cases hM : D.IsMaxTriTree
      · simp only [hM, ↓reduceIte]
        obtain ⟨_, hMV, hME⟩ := D.isMaxTriTree_def ▸ hM
        refine hdesc.congr' ?_
        filter_upwards [hc_pos, hc_le] with i hci hciN
        symm
        have hci0 : 0 < c i := hci
        have hN0 : (Fintype.card (Vertex (n i)) : ℝ) ≠ 0 := vertexCard_ne_zero (n i)
        rw [triDiagramWeight_zero_profile_order hk hci0.le hciN α hDc]
        have hV2 : D.V - 2 = k := by omega
        have hd0 : D.graph.edgeFinset.card + 3 - 2 * D.V = 0 := by omega
        rw [hV2, hd0, pow_zero, mul_one]
        have hu0 : c i ^ 2 / (Fintype.card (Vertex (n i)) : ℝ) ≠ 0 :=
          div_ne_zero (pow_ne_zero 2 hci0.ne') hN0
        field_simp [hci0.ne', hN0, hu0]
      · simp only [hM, ↓reduceIte]
        have hVk : D.V < k + 2 := lt_of_le_of_ne (D.V_le_add_two hDc) fun hEq ↦
          hM (D.isMaxTriTree_iff.mpr ⟨hDc, hEq⟩)
        set m : ℕ := k - (D.V - 2)
        set d : ℕ := D.graph.edgeFinset.card + 3 - 2 * D.V
        have hm1 : 1 ≤ m := by have := D.three_le_V hk; dsimp [m]; omega
        have hzero : Tendsto (fun i ↦
            (((c i ^ 2 / (Fintype.card (Vertex (n i)) : ℝ)) ^ m)⁻¹ *
              (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ d) *
              (((Fintype.card (Vertex (n i))).descFactorial D.V : ℝ) /
                (Fintype.card (Vertex (n i)) : ℝ) ^ D.V)) l (𝓝 0) := by
          have hu_inv : Tendsto (fun i ↦
              ((c i ^ 2 / (Fintype.card (Vertex (n i)) : ℝ)) ^ m)⁻¹) l (𝓝 0) :=
            ((tendsto_pow_atTop (by omega : m ≠ 0)).comp hu).inv_tendsto_atTop
          have h1 : Tendsto (fun i ↦
              ((c i ^ 2 / (Fintype.card (Vertex (n i)) : ℝ)) ^ m)⁻¹ *
                (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ d) l (𝓝 0) := by
            rcases Nat.eq_zero_or_pos d with hd0 | hdp
            · simpa [hd0] using hu_inv
            · simpa [zero_pow hdp.ne'] using hu_inv.mul (hp.pow d)
          simpa using h1.mul hdesc
        refine hzero.congr' ?_
        filter_upwards [hc_pos, hc_le] with i hci hciN
        symm
        have hci0 : 0 < c i := hci
        have hN0 : (Fintype.card (Vertex (n i)) : ℝ) ≠ 0 := vertexCard_ne_zero (n i)
        rw [triDiagramWeight_zero_profile_order hk hci0.le hciN α hDc]
        have hm_add : (D.V - 2) + m = k := by have := D.three_le_V hk; dsimp [m]; omega
        have hpow_k :
            (c i ^ 2 / (Fintype.card (Vertex (n i)) : ℝ)) ^ k =
              (c i ^ 2 / (Fintype.card (Vertex (n i)) : ℝ)) ^ (D.V - 2) *
                (c i ^ 2 / (Fintype.card (Vertex (n i)) : ℝ)) ^ m := by
          rw [← pow_add, hm_add]
        rw [hpow_k]
        have hu0 : c i ^ 2 / (Fintype.card (Vertex (n i)) : ℝ) ≠ 0 :=
          div_ne_zero (pow_ne_zero 2 hci0.ne') hN0
        dsimp only [d]; field_simp [hci0.ne', hN0, hu0]
    simp_rw [triFamilyWeight_def, Finset.mul_sum]
    have hsum := tendsto_finset_sum_rem _ hterm
    have heval : (∑ D ∈ Finset.univ.filter (TriDiagram.IsEConnected (k := k)),
        if D.IsMaxTriTree then (1 : ℝ) else 0) = maxTreeDiagramCount k 3 := by
      have hflt : (Finset.univ.filter (TriDiagram.IsEConnected (k := k))).filter
          TriDiagram.IsMaxTriTree =
          Finset.univ.filter (TriDiagram.IsMaxTriTree (k := k)) := by
        ext D; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨And.right, fun h ↦ ⟨(D.isMaxTriTree_def ▸ h).1, h⟩⟩
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hflt, Finset.sum_const, nsmul_one,
        card_maxTriTreeDiagrams hk]
    rwa [heval] at hsum
  have hraw := tendsto_tri_cumulant_of_connected_sum hk hα (fun _ ↦ rfl)
    (by filter_upwards [hc_pos] with i hi using hi.le) hp
    (by filter_upwards [hc_pos] with i hci
        have hci0 : 0 < c i := hci
        have hN0 := vertexCard_pos (n i); positivity) hcon
  refine hraw.congr' ?_
  filter_upwards [hc_pos] with i hci
  have hci0 : 0 < c i := hci
  have hN0 : (Fintype.card (Vertex (n i)) : ℝ) ≠ 0 := vertexCard_ne_zero (n i)
  rw [cumulant_const_mul (zero_mem_interior_integrableExpSet_of_finite _ _) _ k, ← mul_assoc]
  congr 1; rw [div_pow, div_pow]; field_simp [hci0.ne', hN0]

/-- **Section 2 Remark 3 (Dilute `ψ = 0, R = N`, `(2.28)` repaired)**: for classical homogeneous
Erdős–Rényi `G(N, c / N)` (`ψ = 0, R = N`) with `c^2 / N → s` (`0 < c` eventually) and `n → ∞`,
`(c N)⁻¹ * cumulant (X^{(α, 3)}) k` converges to `homogTriangleTreePoly k s`. -/
theorem tendsto_cumulant_closedWalkCount_three_zeroProfile_dilute {k : ℕ} (hk : 1 ≤ k)
    {α s : ℝ} (hα : 0 ≤ α) {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c : ι → ℝ}
    (hn : Tendsto n l atTop)
    (hu : Tendsto (fun i ↦ c i ^ 2 / (Fintype.card (Vertex (n i)) : ℝ)) l (𝓝 s))
    (hc_pos : ∀ᶠ i in l, 0 < c i) :
    Tendsto (fun i ↦ (c i * (Fintype.card (Vertex (n i)) : ℝ))⁻¹ *
      cumulant (closedWalkCount (n i) 3 α (Fintype.card (Vertex (n i)) : ℝ) (fun _ ↦ 0)) k
        (erdosRenyiRadiusMeasure (n i) (c i) (Fintype.card (Vertex (n i)) : ℝ) (fun _ ↦ 0)))
      l (𝓝 (homogTriangleTreePoly k s)) := by
  classical
  have hp := tendsto_c_div_card_of_sq_div hn hu hc_pos
  have hc_le : ∀ᶠ i in l, c i ≤ 2 * (n i : ℝ) + 1 := by
    filter_upwards [hp.eventually (gt_mem_nhds zero_lt_one)] with i hi
    have h := (div_le_one (vertexCard_pos (n i))).mp hi.le
    rwa [vertexCard_real] at h
  have hcon : Tendsto (fun i ↦ (c i * (Fintype.card (Vertex (n i)) : ℝ))⁻¹ *
      triFamilyWeight (n i) (c i) α (Fintype.card (Vertex (n i)) : ℝ) (fun _ ↦ 0)
        (Finset.univ.filter (TriDiagram.IsEConnected (k := k))))
      l (𝓝 (homogTriangleTreePoly k s)) := by
    have hterm : ∀ D ∈ Finset.univ.filter (TriDiagram.IsEConnected (k := k)),
        Tendsto (fun i ↦ (c i * (Fintype.card (Vertex (n i)) : ℝ))⁻¹ *
          triDiagramWeight (n i) (c i) α (Fintype.card (Vertex (n i)) : ℝ) (fun _ ↦ 0) D)
          l (𝓝 (if D.IsSuperTriangleTree then s ^ (Fintype.card D.Cluster) else 0)) := fun D hD ↦ by
      have hDc : D.IsEConnected := (Finset.mem_filter.mp hD).2
      have hdesc := tendsto_descFactorial_div_pow_vertexCard_tri D.V hn
      set d : ℕ := D.graph.edgeFinset.card + 3 - 2 * D.V
      have hbase : Tendsto (fun i ↦
          ((c i ^ 2 / (Fintype.card (Vertex (n i)) : ℝ)) ^ (D.V - 2) *
            (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ d) *
            (((Fintype.card (Vertex (n i))).descFactorial D.V : ℝ) /
              (Fintype.card (Vertex (n i)) : ℝ) ^ D.V))
          l (𝓝 (if D.IsSuperTriangleTree then s ^ (Fintype.card D.Cluster) else 0)) := by
        by_cases hS : D.IsSuperTriangleTree
        · simp only [hS, ↓reduceIte]
          have hVc : D.V - 2 = Fintype.card D.Cluster := by
            have := (D.isSuperTriangleTree_iff.mp hS).2.1; omega
          have hd0 : d = 0 := by
            have := (D.isSuperTriangleTree_def ▸ hS).2; dsimp [d]; omega
          simpa [hd0, hVc] using (hu.pow (D.V - 2)).mul hdesc
        · simp only [hS, ↓reduceIte]
          have hd1 : 1 ≤ d := by
            have hVE := D.two_mul_V_le_edgeCard_add_three hDc
            have hne : 2 * D.V ≠ D.graph.edgeFinset.card + 3 := fun hEq ↦
              hS (D.isSuperTriangleTree_def ▸ ⟨hDc, hEq⟩)
            dsimp [d]; omega
          simpa [zero_pow (by omega : d ≠ 0)] using
            ((hu.pow (D.V - 2)).mul (hp.pow d)).mul hdesc
      refine hbase.congr' ?_
      filter_upwards [hc_pos, hc_le] with i hci hciN
      symm
      have hci0 : 0 < c i := hci
      have hN0 : (Fintype.card (Vertex (n i)) : ℝ) ≠ 0 := vertexCard_ne_zero (n i)
      rw [triDiagramWeight_zero_profile_order hk hci0.le hciN α hDc]
      dsimp only [d]; field_simp [hci0.ne', hN0]
    simp_rw [triFamilyWeight_def, Finset.mul_sum]
    have hsum := tendsto_finset_sum_rem _ hterm
    have heval : (∑ D ∈ Finset.univ.filter (TriDiagram.IsEConnected (k := k)),
        if D.IsSuperTriangleTree then s ^ (Fintype.card D.Cluster) else 0) =
        homogTriangleTreePoly k s := by
      have hflt : (Finset.univ.filter (TriDiagram.IsEConnected (k := k))).filter
          TriDiagram.IsSuperTriangleTree =
          Finset.univ.filter (TriDiagram.IsSuperTriangleTree (k := k)) := by
        ext D; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨And.right, fun h ↦ ⟨(D.isSuperTriangleTree_def ▸ h).1, h⟩⟩
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hflt, sum_superTriangleTrees_pow hk s]
    rwa [heval] at hsum
  exact tendsto_tri_cumulant_of_connected_sum hk hα (fun _ ↦ rfl)
    (by filter_upwards [hc_pos] with i hi using hi.le) hp
    (by filter_upwards [hc_pos] with i hci using mul_pos hci (vertexCard_pos (n i))) hcon

/-- **Section 2 Remark 3 (Sparse `ψ = 0, R = N`)**: for classical homogeneous Erdős–Rényi
`G(N, c / N)` (`ψ = 0, R = N`) with `c^2 / N → 0` (`0 < c` eventually) and `n → ∞`,
`(c^3)⁻¹ * cumulant (X^{(α, 3)}) k` converges to `6 ^ (k - 1)`. -/
theorem tendsto_cumulant_closedWalkCount_three_zeroProfile_sparse {k : ℕ} (hk : 1 ≤ k)
    {α : ℝ} (hα : 0 ≤ α) {ι : Type*} {l : Filter ι} {n : ι → ℕ} {c : ι → ℝ}
    (hn : Tendsto n l atTop)
    (hu : Tendsto (fun i ↦ c i ^ 2 / (Fintype.card (Vertex (n i)) : ℝ)) l (𝓝 0))
    (hc_pos : ∀ᶠ i in l, 0 < c i) :
    Tendsto (fun i ↦ (c i ^ 3)⁻¹ *
      cumulant (closedWalkCount (n i) 3 α (Fintype.card (Vertex (n i)) : ℝ) (fun _ ↦ 0)) k
        (erdosRenyiRadiusMeasure (n i) (c i) (Fintype.card (Vertex (n i)) : ℝ) (fun _ ↦ 0)))
      l (𝓝 ((6 : ℝ) ^ (k - 1))) := by
  classical
  have hp := tendsto_c_div_card_of_sq_div hn hu hc_pos
  have hc_le : ∀ᶠ i in l, c i ≤ 2 * (n i : ℝ) + 1 := by
    filter_upwards [hp.eventually (gt_mem_nhds zero_lt_one)] with i hi
    have h := (div_le_one (vertexCard_pos (n i))).mp hi.le
    rwa [vertexCard_real] at h
  have hcon : Tendsto (fun i ↦ (c i ^ 3)⁻¹ *
      triFamilyWeight (n i) (c i) α (Fintype.card (Vertex (n i)) : ℝ) (fun _ ↦ 0)
        (Finset.univ.filter (TriDiagram.IsEConnected (k := k))))
      l (𝓝 ((6 : ℝ) ^ (k - 1))) := by
    have hterm : ∀ D ∈ Finset.univ.filter (TriDiagram.IsEConnected (k := k)),
        Tendsto (fun i ↦ (c i ^ 3)⁻¹ *
          triDiagramWeight (n i) (c i) α (Fintype.card (Vertex (n i)) : ℝ) (fun _ ↦ 0) D)
          l (𝓝 (if D.IsMinTriTree then (1 : ℝ) else 0)) := fun D hD ↦ by
      have hDc : D.IsEConnected := (Finset.mem_filter.mp hD).2
      have hdesc := tendsto_descFactorial_div_pow_vertexCard_tri D.V hn
      set m : ℕ := D.V - 3
      set d : ℕ := D.graph.edgeFinset.card + 3 - 2 * D.V
      have hbase : Tendsto (fun i ↦
          ((c i ^ 2 / (Fintype.card (Vertex (n i)) : ℝ)) ^ m *
            (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ d) *
            (((Fintype.card (Vertex (n i))).descFactorial D.V : ℝ) /
              (Fintype.card (Vertex (n i)) : ℝ) ^ D.V))
          l (𝓝 (if D.IsMinTriTree then (1 : ℝ) else 0)) := by
        by_cases hM : D.IsMinTriTree
        · simp only [hM, ↓reduceIte]
          obtain ⟨_, hMV, hME⟩ := D.isMinTriTree_def ▸ hM
          have hm0 : m = 0 := by dsimp [m]; omega
          have hd0 : d = 0 := by dsimp [d]; omega
          simpa [hm0, hd0] using hdesc
        · simp only [hM, ↓reduceIte]
          have hm1 : 1 ≤ m := by
            have hV3 := D.three_le_V hk
            have hne3 : D.V ≠ 3 := fun hEq ↦ hM (D.isMinTriTree_iff_V_eq_three.mpr hEq)
            dsimp [m]; omega
          have hu_m : Tendsto (fun i ↦
              (c i ^ 2 / (Fintype.card (Vertex (n i)) : ℝ)) ^ m) l (𝓝 0) := by
            simpa [zero_pow (by omega : m ≠ 0)] using hu.pow m
          have h1 : Tendsto (fun i ↦
              (c i ^ 2 / (Fintype.card (Vertex (n i)) : ℝ)) ^ m *
                (c i / (Fintype.card (Vertex (n i)) : ℝ)) ^ d) l (𝓝 0) := by
            rcases Nat.eq_zero_or_pos d with hd0 | hdp
            · simpa [hd0] using hu_m
            · simpa [zero_pow hdp.ne'] using hu_m.mul (hp.pow d)
          simpa using h1.mul hdesc
      refine hbase.congr' ?_
      filter_upwards [hc_pos, hc_le] with i hci hciN
      symm
      have hci0 : 0 < c i := hci
      have hN0 : (Fintype.card (Vertex (n i)) : ℝ) ≠ 0 := vertexCard_ne_zero (n i)
      rw [triDiagramWeight_zero_profile_order hk hci0.le hciN α hDc]
      have hm_succ : m + 1 = D.V - 2 := by have := D.three_le_V hk; dsimp [m]; omega
      rw [← hm_succ, pow_succ _ m]
      dsimp only [d]; field_simp [hci0.ne', hN0]
    simp_rw [triFamilyWeight_def, Finset.mul_sum]
    have hsum := tendsto_finset_sum_rem _ hterm
    have heval : (∑ D ∈ Finset.univ.filter (TriDiagram.IsEConnected (k := k)),
        if D.IsMinTriTree then (1 : ℝ) else 0) = (6 : ℝ) ^ (k - 1) := by
      have hflt : (Finset.univ.filter (TriDiagram.IsEConnected (k := k))).filter
          TriDiagram.IsMinTriTree =
          Finset.univ.filter (TriDiagram.IsMinTriTree (k := k)) := by
        ext D; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨And.right, fun h ↦ ⟨(D.isMinTriTree_def ▸ h).1, h⟩⟩
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hflt, Finset.sum_const, nsmul_one,
        card_minTriTreeDiagrams hk]
      push_cast; rfl
    rwa [heval] at hsum
  exact tendsto_tri_cumulant_of_connected_sum hk hα (fun _ ↦ rfl)
    (by filter_upwards [hc_pos] with i hi using hi.le) hp
    (by filter_upwards [hc_pos] with i hci using pow_pos hci 3) hcon

end Papers.arxiv_2407_11667
