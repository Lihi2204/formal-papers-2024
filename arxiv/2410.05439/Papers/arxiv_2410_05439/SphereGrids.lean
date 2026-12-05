module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Chiwere, Grady B. Wright,
   "Barycentric interpolation formulas for the sphere and the disk", arXiv:2410.05439,
   https://arxiv.org/abs/2410.05439, DOI: https://doi.org/10.1007/s10543-025-01055-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Barycentric.Polynomial
public import PaperLib.NumericalAnalysis.Approximation.Barycentric.TrigonometricIdentities
public import PaperLib.NumericalAnalysis.Approximation.LegendreNodes
public import Papers.arxiv_2410_05439.DFS

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tensor-Product Spherical Grids and Cosine/Sine Barycentric Evaluators

Formalization of Section 3.1 and Section 3.2 of Michael Chiwere and Grady B. Wright,
*Barycentric interpolation
formulas for the sphere and the disk* (`arXiv:2410.05439`):

1. **Tensor-product spherical grids**: `SphericalGridKind`
   (`.eq`, `.seq`, `.gl`), azimuthal nodes `sphLonOffset`/`sphLonNode`, colatitude nodes
   `sphEqLatNode`/`sphSeqLatNode`/`sphGlLatNode`/`sphLatNode`, strict monotonicity, $[0, \pi]$
   containment, injectivity of $\theta_j \mapsto \cos \theta_j$, and pole inclusion/avoidance.
2. **Cosine & sine barycentric evaluators**:
   `cosWeightedBarycentricEval`/`cosBarycentricEval`,
   `sinEndpointWeightedBarycentricEval`/`sinEndpointBarycentricEval`, and
   `sinInteriorWeightedBarycentricEval`/`sinInteriorBarycentricEval`, with symmetry,
   $2\pi$-periodicity, nodal interpolation, constant reproduction, and `ContDiff ℝ ⊤` smoothness.
3. **Equispaced weight simplifications**:
   `eqCosWeight` and `seqCosWeight`, proportionality to `Lagrange.nodalWeight` on `cos ∘ θ_j`,
   and simplified barycentric formulas for EQ and SEQ grids.

## Source correspondence

* `paper.tex` (`arXiv:2410.05439`):
  `\label{sec:tensor_product}`, `\label{tbl:lat_formulas}`.
-/

@[expose] public section

open scoped Finset Topology

namespace Papers.arxiv_2410_05439.SphereBarycentric

open PaperLib

/-! ### 1. Tensor-Product Spherical Grids -/

/-- The three tensor-product spherical grid families in Section 3.1: equally spaced (`eq`),
shifted equally spaced (`seq`), and Gauss--Legendre (`gl`). -/
inductive SphericalGridKind : Type | eq | seq | gl deriving DecidableEq, Repr

/-- Azimuthal longitude grid offset $\phi_0$: $0$ for `eq` and `gl`, and $\pi / (2m)$ for `seq`. -/
noncomputable def sphLonOffset (kind : SphericalGridKind) (m : ℕ) : ℝ :=
  match kind with | .eq => 0 | .seq => Real.pi / (2 * (m : ℝ)) | .gl => 0
theorem sphLonOffset_def (kind : SphericalGridKind) (m : ℕ) : sphLonOffset kind m =
    match kind with | .eq => 0 | .seq => Real.pi / (2 * (m : ℝ)) | .gl => 0 := rfl
@[simp] theorem sphLonOffset_eq (m : ℕ) : sphLonOffset .eq m = 0 := rfl
@[simp] theorem sphLonOffset_seq (m : ℕ) : sphLonOffset .seq m = Real.pi / (2 * (m : ℝ)) := rfl
@[simp] theorem sphLonOffset_gl (m : ℕ) : sphLonOffset .gl m = 0 := rfl

/-- Azimuthal longitude nodes $\phi_k = \phi_0 + \pi k / m$ for $k = 0, \dots, 2m - 1$. -/
noncomputable def sphLonNode (kind : SphericalGridKind) (m : ℕ) (k : Fin (2 * m)) : ℝ :=
  Trigonometric.equispacedTwoPiNode m (sphLonOffset kind m) k
theorem sphLonNode_def (kind : SphericalGridKind) (m : ℕ) (k : Fin (2 * m)) :
    sphLonNode kind m k = Trigonometric.equispacedTwoPiNode m (sphLonOffset kind m) k := rfl

/-- When `1 ≤ m`, the azimuthal longitude nodes `sphLonNode kind m` are strictly increasing. -/
theorem strictMono_sphLonNode (kind : SphericalGridKind) {m : ℕ} (hm : 1 ≤ m) :
    StrictMono (sphLonNode kind m) :=
  Trigonometric.strictMono_equispacedTwoPiNode hm (sphLonOffset kind m)

/-- When `1 ≤ m`, `sphLonNode kind m` is injective. -/
theorem injective_sphLonNode (kind : SphericalGridKind) {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (sphLonNode kind m) := (strictMono_sphLonNode kind hm).injective

/-- Shifting a longitude grid index by `m` advances `sphLonNode kind m` by $\pi$. -/
theorem sphLonNode_add_m (kind : SphericalGridKind) (m : ℕ) (k : Fin m) :
    sphLonNode kind m ⟨(k : ℕ) + m, by omega⟩ =
      sphLonNode kind m ⟨(k : ℕ), by omega⟩ + Real.pi := by
  rw [sphLonNode_def, Trigonometric.equispacedTwoPiNode_add_m, sphLonNode_def,
    Trigonometric.equispacedTwoPiNode_cast_le]

/-- Equally spaced (EQ) colatitude nodes $\theta_j = \pi j / (n - 1)$ for `j : Fin n`. -/
noncomputable def sphEqLatNode (n : ℕ) (j : Fin n) : ℝ := Real.pi * (j : ℝ) / ((n - 1 : ℕ) : ℝ)
theorem sphEqLatNode_def (n : ℕ) (j : Fin n) :
    sphEqLatNode n j = Real.pi * (j : ℝ) / ((n - 1 : ℕ) : ℝ) := rfl

/-- Shifted equally spaced (SEQ) colatitude nodes $\theta_j = \pi (j + 1/2) / n$ for `j : Fin n`. -/
noncomputable def sphSeqLatNode (n : ℕ) (j : Fin n) : ℝ := Real.pi * ((j : ℝ) + 1 / 2) / (n : ℝ)
theorem sphSeqLatNode_def (n : ℕ) (j : Fin n) :
    sphSeqLatNode n j = Real.pi * ((j : ℝ) + 1 / 2) / (n : ℝ) := rfl

/-- Gauss--Legendre (GL) colatitude nodes $\theta_j = \arccos(z_j)$ for `j : Fin n`. -/
noncomputable def sphGlLatNode (n : ℕ) (j : Fin n) : ℝ := Polynomial.legendreColatitudeNode n j
theorem sphGlLatNode_def (n : ℕ) (j : Fin n) :
    sphGlLatNode n j = Polynomial.legendreColatitudeNode n j := rfl

/-- Colatitude nodes $\theta_j$ for a spherical grid of kind `kind`. -/
noncomputable def sphLatNode (kind : SphericalGridKind) (n : ℕ) (j : Fin n) : ℝ :=
  match kind with | .eq => sphEqLatNode n j | .seq => sphSeqLatNode n j | .gl => sphGlLatNode n j
theorem sphLatNode_def (kind : SphericalGridKind) (n : ℕ) (j : Fin n) :
    sphLatNode kind n j = match kind with
      | .eq => sphEqLatNode n j | .seq => sphSeqLatNode n j | .gl => sphGlLatNode n j := rfl
@[simp] theorem sphLatNode_eq (n : ℕ) (j : Fin n) : sphLatNode .eq n j = sphEqLatNode n j := rfl
@[simp] theorem sphLatNode_seq (n : ℕ) (j : Fin n) : sphLatNode .seq n j = sphSeqLatNode n j := rfl
@[simp] theorem sphLatNode_gl (n : ℕ) (j : Fin n) : sphLatNode .gl n j = sphGlLatNode n j := rfl

/-- When `2 ≤ n`, the EQ colatitude nodes `sphEqLatNode n` are strictly increasing. -/
theorem strictMono_sphEqLatNode {n : ℕ} (hn : 2 ≤ n) : StrictMono (sphEqLatNode n) := by
  intro i j hij; have : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij; simp only [sphEqLatNode_def]; gcongr

/-- When `1 ≤ n`, the SEQ colatitude nodes `sphSeqLatNode n` are strictly increasing. -/
theorem strictMono_sphSeqLatNode {n : ℕ} (hn : 1 ≤ n) : StrictMono (sphSeqLatNode n) := by
  intro i j hij; have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij; simp only [sphSeqLatNode_def]; gcongr

/-- The GL colatitude nodes `sphGlLatNode n` are strictly increasing. -/
theorem strictMono_sphGlLatNode (n : ℕ) : StrictMono (sphGlLatNode n) :=
  Polynomial.strictMono_legendreColatitudeNode n

/-- Strict monotonicity of `sphLatNode kind n` under the respective grid size condition. -/
theorem strictMono_sphLatNode (kind : SphericalGridKind) {n : ℕ}
    (hn : match kind with | .eq => 2 ≤ n | .seq => 1 ≤ n | .gl => True) :
    StrictMono (sphLatNode kind n) := by
  cases kind <;> [exact strictMono_sphEqLatNode hn; exact strictMono_sphSeqLatNode hn;
    exact strictMono_sphGlLatNode n]

/-- Every EQ colatitude node lies in `[0, π]`. -/
theorem sphEqLatNode_mem_Icc (n : ℕ) (j : Fin n) : sphEqLatNode n j ∈ Set.Icc 0 Real.pi := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · exact j.elim0
  by_cases hn1 : n = 1; · subst hn1; simp [sphEqLatNode_def, Real.pi_nonneg]
  · have hden : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hj_le : (j : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    rw [sphEqLatNode_def, Set.mem_Icc]; refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hden]; nlinarith [Real.pi_pos]

/-- Every SEQ colatitude node lies strictly inside `(0, π)`. -/
theorem sphSeqLatNode_mem_Ioo {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    sphSeqLatNode n j ∈ Set.Ioo 0 Real.pi := by
  have hden : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hj_lt : (j : ℝ) + 1 / 2 < (n : ℝ) := by
    have hj_le : ((j : ℕ).succ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt j.2)
    push_cast at hj_le; linarith
  rw [sphSeqLatNode_def, Set.mem_Ioo]; refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ hden]; nlinarith [Real.pi_pos]

/-- Every SEQ colatitude node lies in `[0, π]`. -/
theorem sphSeqLatNode_mem_Icc (n : ℕ) (j : Fin n) : sphSeqLatNode n j ∈ Set.Icc 0 Real.pi := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · exact j.elim0
  · exact Set.Ioo_subset_Icc_self (sphSeqLatNode_mem_Ioo hn j)

/-- Every GL colatitude node lies strictly inside `(0, π)`. -/
theorem sphGlLatNode_mem_Ioo (n : ℕ) (j : Fin n) : sphGlLatNode n j ∈ Set.Ioo 0 Real.pi :=
  Polynomial.legendreColatitudeNode_mem_Ioo n j

/-- Every GL colatitude node lies in `[0, π]`. -/
theorem sphGlLatNode_mem_Icc (n : ℕ) (j : Fin n) : sphGlLatNode n j ∈ Set.Icc 0 Real.pi :=
  Set.Ioo_subset_Icc_self (sphGlLatNode_mem_Ioo n j)

/-- Every spherical colatitude node `sphLatNode kind n j` lies in `[0, π]`. -/
theorem sphLatNode_mem_Icc (kind : SphericalGridKind) (n : ℕ) (j : Fin n) :
    sphLatNode kind n j ∈ Set.Icc 0 Real.pi := by
  cases kind <;> [exact sphEqLatNode_mem_Icc n j; exact sphSeqLatNode_mem_Icc n j;
    exact sphGlLatNode_mem_Icc n j]

private theorem injective_cos_of_strictMono {ι : Type*} [LinearOrder ι] {θ : ι → ℝ}
    (hmono : StrictMono θ) (hmem : ∀ j, θ j ∈ Set.Icc 0 Real.pi) :
    Function.Injective (fun j ↦ Real.cos (θ j)) :=
  StrictAnti.injective fun _ _ hij ↦ Real.strictAntiOn_cos (hmem _) (hmem _) (hmono hij)

/-- When `2 ≤ n`, `j ↦ Real.cos (sphEqLatNode n j)` is injective. -/
theorem injective_cos_sphEqLatNode {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (fun j ↦ Real.cos (sphEqLatNode n j)) :=
  injective_cos_of_strictMono (strictMono_sphEqLatNode hn) (sphEqLatNode_mem_Icc n)

/-- When `1 ≤ n`, `j ↦ Real.cos (sphSeqLatNode n j)` is injective. -/
theorem injective_cos_sphSeqLatNode {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (fun j ↦ Real.cos (sphSeqLatNode n j)) :=
  injective_cos_of_strictMono (strictMono_sphSeqLatNode hn) (sphSeqLatNode_mem_Icc n)

/-- `j ↦ Real.cos (sphGlLatNode n j)` is injective. -/
theorem injective_cos_sphGlLatNode (n : ℕ) :
    Function.Injective (fun j ↦ Real.cos (sphGlLatNode n j)) :=
  injective_cos_of_strictMono (strictMono_sphGlLatNode n) (sphGlLatNode_mem_Icc n)

/-- Injectivity of `j ↦ Real.cos (sphLatNode kind n j)` under the grid size condition. -/
theorem injective_cos_sphLatNode (kind : SphericalGridKind) {n : ℕ}
    (hn : match kind with | .eq => 2 ≤ n | .seq => 1 ≤ n | .gl => True) :
    Function.Injective (fun j ↦ Real.cos (sphLatNode kind n j)) :=
  injective_cos_of_strictMono (strictMono_sphLatNode kind hn) (sphLatNode_mem_Icc kind n)

/-- The first EQ colatitude node (`j = 0`) is the north pole `0`. -/
@[simp] theorem sphEqLatNode_zero {n : ℕ} (hn : 1 ≤ n) : sphEqLatNode n ⟨0, hn⟩ = 0 := by
  simp [sphEqLatNode_def]

/-- When `2 ≤ n`, the last EQ colatitude node (`j = n - 1`) is the south pole `π`. -/
@[simp] theorem sphEqLatNode_last {n : ℕ} (hn : 2 ≤ n) :
    sphEqLatNode n ⟨n - 1, by omega⟩ = Real.pi := by
  have hden : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [sphEqLatNode_def, hden]

/-- Every interior EQ colatitude node (`0 < j` and `j + 1 < n`) lies in `(0, π)`. -/
theorem sphEqLatNode_mem_Ioo {n : ℕ} {j : Fin n} (hj0 : 0 < (j : ℕ)) (hjn : (j : ℕ) + 1 < n) :
    sphEqLatNode n j ∈ Set.Ioo 0 Real.pi := by
  have hden : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj0
  have hj_lt : (j : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
  rw [sphEqLatNode_def, Set.mem_Ioo]; refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ hden]; nlinarith [Real.pi_pos]

/-- Sine does not vanish at any interior EQ colatitude node. -/
theorem sin_sphEqLatNode_ne_zero {n : ℕ} {j : Fin n} (hj0 : 0 < (j : ℕ)) (hjn : (j : ℕ) + 1 < n) :
    Real.sin (sphEqLatNode n j) ≠ 0 :=
  (Real.sin_pos_of_mem_Ioo (sphEqLatNode_mem_Ioo hj0 hjn)).ne'

/-- Sine does not vanish at any SEQ colatitude node (`1 ≤ n`). -/
theorem sin_sphSeqLatNode_ne_zero {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    Real.sin (sphSeqLatNode n j) ≠ 0 := (Real.sin_pos_of_mem_Ioo (sphSeqLatNode_mem_Ioo hn j)).ne'

/-- Sine does not vanish at any GL colatitude node. -/
theorem sin_sphGlLatNode_ne_zero (n : ℕ) (j : Fin n) : Real.sin (sphGlLatNode n j) ≠ 0 :=
  Polynomial.sin_legendreColatitudeNode_ne_zero n j

/-! ### 2. General Cosine and Sine Barycentric Evaluators -/

section GeneralBarycentric

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Weighted cosine barycentric evaluator. -/
noncomputable def cosWeightedBarycentricEval {n : ℕ} (θNodes w : Fin n → ℝ)
    (f : Fin n → E) (θ : ℝ) : E :=
  Lagrange.weightedBarycentricEval Finset.univ (fun j ↦ Real.cos (θNodes j)) w f (Real.cos θ)
theorem cosWeightedBarycentricEval_def {n : ℕ} (θNodes w : Fin n → ℝ) (f : Fin n → E) (θ : ℝ) :
    cosWeightedBarycentricEval θNodes w f θ =
      Lagrange.weightedBarycentricEval Finset.univ (fun j ↦ Real.cos (θNodes j)) w f
        (Real.cos θ) := rfl

/-- Standard cosine barycentric evaluator. -/
noncomputable abbrev cosBarycentricEval {n : ℕ} (θNodes : Fin n → ℝ) (f : Fin n → E) (θ : ℝ) : E :=
  cosWeightedBarycentricEval θNodes (Lagrange.nodalWeight Finset.univ (fun j ↦ Real.cos (θNodes j)))
    f θ
theorem cosBarycentricEval_def {n : ℕ} (θNodes : Fin n → ℝ) (f : Fin n → E) (θ : ℝ) :
    cosBarycentricEval θNodes f θ = cosWeightedBarycentricEval θNodes
      (Lagrange.nodalWeight Finset.univ (fun j ↦ Real.cos (θNodes j))) f θ := rfl

/-- Away from the nodes, `cosWeightedBarycentricEval` evaluates the second-form quotient. -/
theorem cosWeightedBarycentricEval_of_forall_ne {n : ℕ} {θNodes : Fin n → ℝ} (w : Fin n → ℝ)
    (f : Fin n → E) {θ : ℝ} (hθ : ∀ j, Real.cos θ ≠ Real.cos (θNodes j)) :
    cosWeightedBarycentricEval θNodes w f θ =
      (∑ j, w j / (Real.cos θ - Real.cos (θNodes j)))⁻¹ •
        ∑ j, (w j / (Real.cos θ - Real.cos (θNodes j))) • f j :=
  Lagrange.weightedBarycentricEval_of_forall_ne w f fun j _ ↦ hθ j

/-- Evenness of `cosWeightedBarycentricEval` in `θ`. -/
@[simp, grind =] theorem cosWeightedBarycentricEval_neg {n : ℕ} (θNodes w : Fin n → ℝ)
    (f : Fin n → E) (θ : ℝ) :
    cosWeightedBarycentricEval θNodes w f (-θ) = cosWeightedBarycentricEval θNodes w f θ := by
  simp [cosWeightedBarycentricEval_def]

/-- $2\pi$-periodicity of `cosWeightedBarycentricEval` in `θ`. -/
@[simp, grind =] theorem cosWeightedBarycentricEval_periodic {n : ℕ} (θNodes w : Fin n → ℝ)
    (f : Fin n → E) (θ : ℝ) : cosWeightedBarycentricEval θNodes w f (θ + 2 * Real.pi) =
      cosWeightedBarycentricEval θNodes w f θ := by simp [cosWeightedBarycentricEval_def]

/-- Nodal interpolation of `cosWeightedBarycentricEval`. -/
@[simp] theorem cosWeightedBarycentricEval_node {n : ℕ} {θNodes : Fin n → ℝ}
    (hcos : Function.Injective (fun j ↦ Real.cos (θNodes j))) (w : Fin n → ℝ) (f : Fin n → E)
    (j : Fin n) : cosWeightedBarycentricEval θNodes w f (θNodes j) = f j :=
  Lagrange.weightedBarycentricEval_node hcos.injOn w f (Finset.mem_univ j)

/-- Nonzero constant weight scaling invariance of `cosWeightedBarycentricEval`. -/
theorem cosWeightedBarycentricEval_const_mul_weights {n : ℕ} {θNodes w w' : Fin n → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hw : ∀ j, w' j = c * w j) (f : Fin n → E) (θ : ℝ) :
    cosWeightedBarycentricEval θNodes w' f θ = cosWeightedBarycentricEval θNodes w f θ :=
  Lagrange.weightedBarycentricEval_const_mul_weights hc (fun j _ ↦ hw j) f (Real.cos θ)

/-- Constant reproduction for `cosWeightedBarycentricEval`. -/
theorem cosWeightedBarycentricEval_const {n : ℕ} (hn : 1 ≤ n) {θNodes w : Fin n → ℝ}
    (hcos : Function.Injective (fun j ↦ Real.cos (θNodes j))) {c : ℝ} (hc : c ≠ 0)
    (hw : ∀ j, w j = c * Lagrange.nodalWeight Finset.univ (fun i ↦ Real.cos (θNodes i)) j)
    (y : E) (θ : ℝ) : cosWeightedBarycentricEval θNodes w (fun _ ↦ y) θ = y :=
  Lagrange.weightedBarycentricEval_const hcos.injOn
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))) hc (fun j _ ↦ hw j) y _

/-- Constant reproduction for `cosBarycentricEval`. -/
theorem cosBarycentricEval_const {n : ℕ} (hn : 1 ≤ n) {θNodes : Fin n → ℝ}
    (hcos : Function.Injective (fun j ↦ Real.cos (θNodes j))) (y : E) (θ : ℝ) :
    cosBarycentricEval θNodes (fun _ ↦ y) θ = y :=
  cosWeightedBarycentricEval_const hn hcos one_ne_zero (fun _ ↦ (one_mul _).symm) y θ

/-- Weighted sine barycentric evaluator (`\label{eq:oddt}`, first branch) for endpoint-including
colatitude grids ($0, \pi \in \mathcal{S}_n$). -/
noncomputable def sinEndpointWeightedBarycentricEval {n : ℕ} (θNodes w : Fin n → ℝ)
    (f : Fin n → E) (θ : ℝ) : E :=
  Real.sin θ • Lagrange.weightedBarycentricEval Finset.univ (fun j ↦ Real.cos (θNodes j))
    (fun j ↦ w j * Real.sin (θNodes j) ^ 2) (fun j ↦ (Real.sin (θNodes j))⁻¹ • f j) (Real.cos θ)
theorem sinEndpointWeightedBarycentricEval_def {n : ℕ} (θNodes w : Fin n → ℝ)
    (f : Fin n → E) (θ : ℝ) : sinEndpointWeightedBarycentricEval θNodes w f θ =
      Real.sin θ • Lagrange.weightedBarycentricEval Finset.univ (fun j ↦ Real.cos (θNodes j))
        (fun j ↦ w j * Real.sin (θNodes j) ^ 2)
        (fun j ↦ (Real.sin (θNodes j))⁻¹ • f j) (Real.cos θ) := rfl

/-- Standard endpoint-including sine barycentric evaluator (`\label{eq:oddt}`, first branch). -/
noncomputable abbrev sinEndpointBarycentricEval {n : ℕ} (θNodes : Fin n → ℝ)
    (f : Fin n → E) (θ : ℝ) : E :=
  sinEndpointWeightedBarycentricEval θNodes
    (Lagrange.nodalWeight Finset.univ (fun j ↦ Real.cos (θNodes j))) f θ
theorem sinEndpointBarycentricEval_def {n : ℕ} (θNodes : Fin n → ℝ) (f : Fin n → E) (θ : ℝ) :
    sinEndpointBarycentricEval θNodes f θ = sinEndpointWeightedBarycentricEval θNodes
      (Lagrange.nodalWeight Finset.univ (fun j ↦ Real.cos (θNodes j))) f θ := rfl

private lemma sin_sq_div_smul_inv_smul (w s d : ℝ) (y : E) :
    (w * s ^ 2 / d) • (s⁻¹ • y) = (w * s / d) • y := by
  by_cases hs : s = 0; · subst hs; simp
  · rw [smul_smul]; congr 1; field_simp [hs]

/-- Away from the nodes, `sinEndpointWeightedBarycentricEval` simplifies to the quotient in
`\label{eq:oddt}` (first branch). -/
theorem sinEndpointWeightedBarycentricEval_of_forall_ne {n : ℕ} {θNodes : Fin n → ℝ}
    (w : Fin n → ℝ) (f : Fin n → E) {θ : ℝ} (hθ : ∀ j, Real.cos θ ≠ Real.cos (θNodes j)) :
    sinEndpointWeightedBarycentricEval θNodes w f θ =
      Real.sin θ •
        ((∑ j, w j * Real.sin (θNodes j) ^ 2 / (Real.cos θ - Real.cos (θNodes j)))⁻¹ •
          ∑ j, (w j * Real.sin (θNodes j) / (Real.cos θ - Real.cos (θNodes j))) • f j) := by
  rw [sinEndpointWeightedBarycentricEval_def,
    Lagrange.weightedBarycentricEval_of_forall_ne _ _ (fun j _ ↦ hθ j)]
  congr 2; exact Finset.sum_congr rfl fun j _ ↦ sin_sq_div_smul_inv_smul _ _ _ _

/-- Oddness of `sinEndpointWeightedBarycentricEval` in `θ`. -/
@[simp, grind =] theorem sinEndpointWeightedBarycentricEval_neg {n : ℕ} (θNodes w : Fin n → ℝ)
    (f : Fin n → E) (θ : ℝ) : sinEndpointWeightedBarycentricEval θNodes w f (-θ) =
      -sinEndpointWeightedBarycentricEval θNodes w f θ := by
  simp [sinEndpointWeightedBarycentricEval_def]

/-- $2\pi$-periodicity of `sinEndpointWeightedBarycentricEval` in `θ`. -/
@[simp, grind =] theorem sinEndpointWeightedBarycentricEval_periodic {n : ℕ}
    (θNodes w : Fin n → ℝ) (f : Fin n → E) (θ : ℝ) :
    sinEndpointWeightedBarycentricEval θNodes w f (θ + 2 * Real.pi) =
      sinEndpointWeightedBarycentricEval θNodes w f θ := by
  simp [sinEndpointWeightedBarycentricEval_def]

/-- At any pole node where `Real.sin (θNodes j) = 0`, `sinEndpointWeightedBarycentricEval`
evaluates to `0`. -/
theorem sinEndpointWeightedBarycentricEval_node_of_sin_eq_zero {n : ℕ} {θNodes : Fin n → ℝ}
    (hcos : Function.Injective (fun i ↦ Real.cos (θNodes i))) (w : Fin n → ℝ) (f : Fin n → E)
    {j : Fin n} (hs : Real.sin (θNodes j) = 0) :
    sinEndpointWeightedBarycentricEval θNodes w f (θNodes j) = 0 := by
  rw [sinEndpointWeightedBarycentricEval_def,
    Lagrange.weightedBarycentricEval_node hcos.injOn _ _ (Finset.mem_univ j), hs, zero_smul]

/-- At any interior node where `Real.sin (θNodes j) ≠ 0`, `sinEndpointWeightedBarycentricEval`
interpolates `f j`. -/
theorem sinEndpointWeightedBarycentricEval_node_of_sin_ne_zero {n : ℕ} {θNodes : Fin n → ℝ}
    (hcos : Function.Injective (fun i ↦ Real.cos (θNodes i))) (w : Fin n → ℝ) (f : Fin n → E)
    {j : Fin n} (hs : Real.sin (θNodes j) ≠ 0) :
    sinEndpointWeightedBarycentricEval θNodes w f (θNodes j) = f j := by
  rw [sinEndpointWeightedBarycentricEval_def,
    Lagrange.weightedBarycentricEval_node hcos.injOn _ _ (Finset.mem_univ j), smul_inv_smul₀ hs]

/-- Nodal interpolation of `sinEndpointWeightedBarycentricEval` when `f j = 0` at pole indices. -/
theorem sinEndpointWeightedBarycentricEval_node {n : ℕ} {θNodes : Fin n → ℝ}
    (hcos : Function.Injective (fun i ↦ Real.cos (θNodes i))) (w : Fin n → ℝ) (f : Fin n → E)
    (j : Fin n) (hf : Real.sin (θNodes j) = 0 → f j = 0) :
    sinEndpointWeightedBarycentricEval θNodes w f (θNodes j) = f j := by
  by_cases hs : Real.sin (θNodes j) = 0
  · rw [sinEndpointWeightedBarycentricEval_node_of_sin_eq_zero hcos w f hs, hf hs]
  · exact sinEndpointWeightedBarycentricEval_node_of_sin_ne_zero hcos w f hs

/-- Nonzero constant weight scaling invariance of `sinEndpointWeightedBarycentricEval`. -/
theorem sinEndpointWeightedBarycentricEval_const_mul_weights {n : ℕ} {θNodes w w' : Fin n → ℝ}
    {c : ℝ} (hc : c ≠ 0) (hw : ∀ j, w' j = c * w j) (f : Fin n → E) (θ : ℝ) :
    sinEndpointWeightedBarycentricEval θNodes w' f θ =
      sinEndpointWeightedBarycentricEval θNodes w f θ := by
  rw [sinEndpointWeightedBarycentricEval_def, sinEndpointWeightedBarycentricEval_def]
  congr 1; exact Lagrange.weightedBarycentricEval_const_mul_weights hc
    (fun j _ ↦ by rw [hw j]; ring) _ (Real.cos θ)

/-- Weighted sine barycentric evaluator (`\label{eq:oddt}`, second branch) for endpoint-excluding
colatitude grids ($0, \pi \notin \mathcal{S}_n$). -/
noncomputable def sinInteriorWeightedBarycentricEval {n : ℕ} (θNodes w : Fin n → ℝ)
    (f : Fin n → E) (θ : ℝ) : E :=
  Real.sin θ • Lagrange.weightedBarycentricEval Finset.univ (fun j ↦ Real.cos (θNodes j)) w
    (fun j ↦ (Real.sin (θNodes j))⁻¹ • f j) (Real.cos θ)
theorem sinInteriorWeightedBarycentricEval_def {n : ℕ} (θNodes w : Fin n → ℝ)
    (f : Fin n → E) (θ : ℝ) : sinInteriorWeightedBarycentricEval θNodes w f θ =
      Real.sin θ • Lagrange.weightedBarycentricEval Finset.univ (fun j ↦ Real.cos (θNodes j)) w
        (fun j ↦ (Real.sin (θNodes j))⁻¹ • f j) (Real.cos θ) := rfl

/-- Standard endpoint-excluding sine barycentric evaluator (`\label{eq:oddt}`, second branch). -/
noncomputable abbrev sinInteriorBarycentricEval {n : ℕ} (θNodes : Fin n → ℝ)
    (f : Fin n → E) (θ : ℝ) : E :=
  sinInteriorWeightedBarycentricEval θNodes
    (Lagrange.nodalWeight Finset.univ (fun j ↦ Real.cos (θNodes j))) f θ
theorem sinInteriorBarycentricEval_def {n : ℕ} (θNodes : Fin n → ℝ) (f : Fin n → E) (θ : ℝ) :
    sinInteriorBarycentricEval θNodes f θ = sinInteriorWeightedBarycentricEval θNodes
      (Lagrange.nodalWeight Finset.univ (fun j ↦ Real.cos (θNodes j))) f θ := rfl

/-- Away from the nodes, `sinInteriorWeightedBarycentricEval` evaluates the second-form quotient
in `\label{eq:oddt}` (second branch). -/
theorem sinInteriorWeightedBarycentricEval_of_forall_ne {n : ℕ} {θNodes : Fin n → ℝ}
    (w : Fin n → ℝ) (f : Fin n → E) {θ : ℝ} (hθ : ∀ j, Real.cos θ ≠ Real.cos (θNodes j)) :
    sinInteriorWeightedBarycentricEval θNodes w f θ =
      Real.sin θ •
        ((∑ j, w j / (Real.cos θ - Real.cos (θNodes j)))⁻¹ •
          ∑ j, (w j / (Real.cos θ - Real.cos (θNodes j))) •
            ((Real.sin (θNodes j))⁻¹ • f j)) := by
  rw [sinInteriorWeightedBarycentricEval_def,
    Lagrange.weightedBarycentricEval_of_forall_ne w _ (fun j _ ↦ hθ j)]

/-- Oddness of `sinInteriorWeightedBarycentricEval` in `θ`. -/
@[simp, grind =] theorem sinInteriorWeightedBarycentricEval_neg {n : ℕ} (θNodes w : Fin n → ℝ)
    (f : Fin n → E) (θ : ℝ) : sinInteriorWeightedBarycentricEval θNodes w f (-θ) =
      -sinInteriorWeightedBarycentricEval θNodes w f θ := by
  simp [sinInteriorWeightedBarycentricEval_def]

/-- $2\pi$-periodicity of `sinInteriorWeightedBarycentricEval` in `θ`. -/
@[simp, grind =] theorem sinInteriorWeightedBarycentricEval_periodic {n : ℕ}
    (θNodes w : Fin n → ℝ) (f : Fin n → E) (θ : ℝ) :
    sinInteriorWeightedBarycentricEval θNodes w f (θ + 2 * Real.pi) =
      sinInteriorWeightedBarycentricEval θNodes w f θ := by
  simp [sinInteriorWeightedBarycentricEval_def]

/-- Nodal interpolation of `sinInteriorWeightedBarycentricEval` when `Real.sin (θNodes j) ≠ 0`. -/
@[simp] theorem sinInteriorWeightedBarycentricEval_node {n : ℕ} {θNodes : Fin n → ℝ}
    (hcos : Function.Injective (fun i ↦ Real.cos (θNodes i))) (w : Fin n → ℝ) (f : Fin n → E)
    {j : Fin n} (hs : Real.sin (θNodes j) ≠ 0) :
    sinInteriorWeightedBarycentricEval θNodes w f (θNodes j) = f j := by
  rw [sinInteriorWeightedBarycentricEval_def,
    Lagrange.weightedBarycentricEval_node hcos.injOn w _ (Finset.mem_univ j), smul_inv_smul₀ hs]

/-- Nonzero constant weight scaling invariance of `sinInteriorWeightedBarycentricEval`. -/
theorem sinInteriorWeightedBarycentricEval_const_mul_weights {n : ℕ} {θNodes w w' : Fin n → ℝ}
    {c : ℝ} (hc : c ≠ 0) (hw : ∀ j, w' j = c * w j) (f : Fin n → E) (θ : ℝ) :
    sinInteriorWeightedBarycentricEval θNodes w' f θ =
      sinInteriorWeightedBarycentricEval θNodes w f θ := by
  rw [sinInteriorWeightedBarycentricEval_def, sinInteriorWeightedBarycentricEval_def]
  congr 1; exact Lagrange.weightedBarycentricEval_const_mul_weights hc (fun j _ ↦ hw j) _ _

end GeneralBarycentric

section SmoothBarycentric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smoothness (`ContDiff ℝ ⊤`) of `cosWeightedBarycentricEval`. -/
theorem contDiff_cosWeightedBarycentricEval {n : ℕ} (hn : 1 ≤ n) {θNodes w : Fin n → ℝ}
    (hcos : Function.Injective (fun j ↦ Real.cos (θNodes j))) {c : ℝ} (hc : c ≠ 0)
    (hw : ∀ j, w j = c * Lagrange.nodalWeight Finset.univ (fun i ↦ Real.cos (θNodes i)) j)
    (f : Fin n → E) : ContDiff ℝ ⊤ (cosWeightedBarycentricEval θNodes w f) :=
  (Lagrange.contDiff_weightedBarycentricEval hcos.injOn
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))) hc
    (fun j _ ↦ hw j) f).comp Real.contDiff_cos

/-- Smoothness (`ContDiff ℝ ⊤`) of `cosBarycentricEval`. -/
theorem contDiff_cosBarycentricEval {n : ℕ} (hn : 1 ≤ n) {θNodes : Fin n → ℝ}
    (hcos : Function.Injective (fun j ↦ Real.cos (θNodes j))) (f : Fin n → E) :
    ContDiff ℝ ⊤ (cosBarycentricEval θNodes f) :=
  contDiff_cosWeightedBarycentricEval hn hcos one_ne_zero (fun _ ↦ (one_mul _).symm) f

/-- Smoothness (`ContDiff ℝ ⊤`) of `sinInteriorWeightedBarycentricEval`. -/
theorem contDiff_sinInteriorWeightedBarycentricEval {n : ℕ} (hn : 1 ≤ n) {θNodes w : Fin n → ℝ}
    (hcos : Function.Injective (fun j ↦ Real.cos (θNodes j))) {c : ℝ} (hc : c ≠ 0)
    (hw : ∀ j, w j = c * Lagrange.nodalWeight Finset.univ (fun i ↦ Real.cos (θNodes i)) j)
    (f : Fin n → E) : ContDiff ℝ ⊤ (sinInteriorWeightedBarycentricEval θNodes w f) :=
  Real.contDiff_sin.smul ((Lagrange.contDiff_weightedBarycentricEval hcos.injOn
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))) hc
    (fun j _ ↦ hw j) _).comp Real.contDiff_cos)

/-- Smoothness (`ContDiff ℝ ⊤`) of `sinInteriorBarycentricEval`. -/
theorem contDiff_sinInteriorBarycentricEval {n : ℕ} (hn : 1 ≤ n) {θNodes : Fin n → ℝ}
    (hcos : Function.Injective (fun j ↦ Real.cos (θNodes j))) (f : Fin n → E) :
    ContDiff ℝ ⊤ (sinInteriorBarycentricEval θNodes f) :=
  contDiff_sinInteriorWeightedBarycentricEval hn hcos one_ne_zero (fun _ ↦ (one_mul _).symm) f

private lemma cos_pole_pair_mul {a b : ℝ} (ha : Real.sin a = 0) (hb : Real.sin b = 0)
    (hab : Real.cos a ≠ Real.cos b) (y : ℝ) : (y - Real.cos a) * (y - Real.cos b) = y ^ 2 - 1 := by
  have ha2 : Real.cos a ^ 2 = 1 := by have h := Real.sin_sq_add_cos_sq a; rw [ha] at h; linarith
  have hb2 : Real.cos b ^ 2 = 1 := by have h := Real.sin_sq_add_cos_sq b; rw [hb] at h; linarith
  have hsum : Real.cos a + Real.cos b = 0 :=
    (mul_eq_zero.mp (by linarith : (Real.cos a - Real.cos b) * (Real.cos a + Real.cos b) = 0)
      ).resolve_left (sub_ne_zero.mpr hab)
  have hmul : Real.cos a * Real.cos b = -1 := by nlinarith
  calc (y - Real.cos a) * (y - Real.cos b) =
      y ^ 2 - (Real.cos a + Real.cos b) * y + Real.cos a * Real.cos b := by ring
    _ = y ^ 2 - 1 := by rw [hsum, hmul]; ring

private lemma sum_univ_erase_two {n : ℕ} {M : Type*} [AddCommMonoid M] (g : Fin n → M)
    {j₀ j₁ : Fin n} (hj01 : j₀ ≠ j₁) (hg0 : g j₀ = 0) (hg1 : g j₁ = 0) :
    ∑ i ∈ Finset.univ, g i = ∑ i ∈ (Finset.univ.erase j₀).erase j₁, g i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hg0, zero_add,
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j₁⟩),
    hg1, zero_add]

/-- Smoothness (`ContDiff ℝ ⊤`) of `sinEndpointWeightedBarycentricEval` on any node set containing
two distinct pole nodes (`Real.sin (θNodes j₀) = 0` and `Real.sin (θNodes j₁) = 0`). -/
theorem contDiff_sinEndpointWeightedBarycentricEval {n : ℕ} {θNodes w : Fin n → ℝ}
    (hcos : Function.Injective (fun j ↦ Real.cos (θNodes j))) {j₀ j₁ : Fin n} (hj01 : j₀ ≠ j₁)
    (hz₀ : Real.sin (θNodes j₀) = 0) (hz₁ : Real.sin (θNodes j₁) = 0) {c : ℝ} (hc : c ≠ 0)
    (hw : ∀ j, w j = c * Lagrange.nodalWeight Finset.univ (fun i ↦ Real.cos (θNodes i)) j)
    (f : Fin n → E) : ContDiff ℝ ⊤ (sinEndpointWeightedBarycentricEval θNodes w f) := by
  let v : Fin n → ℝ := fun j ↦ Real.cos (θNodes j)
  let sInt : Finset (Fin n) := (Finset.univ.erase j₀).erase j₁
  have hmem_sInt : ∀ k, k ≠ j₀ → k ≠ j₁ → k ∈ sInt := fun k h0 h1 ↦
    Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h0, Finset.mem_univ k⟩⟩
  have hsin_eq0 : ∀ {θ : ℝ} {j : Fin n},
      Real.cos θ = v j → Real.sin (θNodes j) = 0 → Real.sin θ = 0 := by
    intro θ j hθj hsj; apply sq_eq_zero_iff.mp
    have h1 := Real.sin_sq_add_cos_sq θ; have h2 := Real.sin_sq_add_cos_sq (θNodes j)
    rw [hθj] at h1; rw [hsj] at h2; linarith
  rcases sInt.eq_empty_or_nonempty with hemp | hne
  · have hall_zero : ∀ j : Fin n, Real.sin (θNodes j) = 0 := by
      intro j; by_cases h0 : j = j₀; · exact h0 ▸ hz₀
      by_cases h1 : j = j₁; · exact h1 ▸ hz₁
      have hm := hmem_sInt j h0 h1; rw [hemp] at hm; exact (Finset.notMem_empty j hm).elim
    have hfun : sinEndpointWeightedBarycentricEval θNodes w f = fun _ ↦ (0 : E) := by
      ext θ; by_cases hex : ∃ j, Real.cos θ = v j
      · rcases hex with ⟨j, hθj⟩
        rw [sinEndpointWeightedBarycentricEval_def, hsin_eq0 hθj (hall_zero j), zero_smul]
      · push Not at hex; rw [sinEndpointWeightedBarycentricEval_of_forall_ne w f hex]
        simp [hall_zero]
    rw [hfun]; exact contDiff_const
  · have hbridge : sinEndpointWeightedBarycentricEval θNodes w f = fun θ ↦ Real.sin θ •
        Lagrange.weightedBarycentricEval sInt v (fun i ↦ w i * Real.sin (θNodes i) ^ 2)
          (fun i ↦ (Real.sin (θNodes i))⁻¹ • f i) (Real.cos θ) := by
      ext θ; by_cases hex : ∃ j, Real.cos θ = v j
      · rcases hex with ⟨j, hθj⟩
        by_cases hj_pole : j = j₀ ∨ j = j₁
        · have hsj : Real.sin (θNodes j) = 0 := by rcases hj_pole with rfl | rfl <;> assumption
          rw [sinEndpointWeightedBarycentricEval_def, hsin_eq0 hθj hsj, zero_smul, zero_smul]
        · push Not at hj_pole; rw [sinEndpointWeightedBarycentricEval_def, hθj,
            Lagrange.weightedBarycentricEval_node hcos.injOn _ _ (Finset.mem_univ j),
            Lagrange.weightedBarycentricEval_node (hcos.injOn.mono (Finset.subset_univ _)) _ _
              (hmem_sInt j hj_pole.1 hj_pole.2)]
      · push Not at hex; rw [sinEndpointWeightedBarycentricEval_def,
          Lagrange.weightedBarycentricEval_of_forall_ne _ _ (fun j _ ↦ hex j),
          Lagrange.weightedBarycentricEval_of_forall_ne _ _ (fun i _ ↦ hex i),
          sum_univ_erase_two _ hj01 (by simp [hz₀]) (by simp [hz₁]),
          sum_univ_erase_two _ hj01 (by simp [hz₀]) (by simp [hz₁])]
    have hw_int : ∀ i ∈ sInt,
        w i * Real.sin (θNodes i) ^ 2 = (-c) * Lagrange.nodalWeight sInt v i := by
      intro i hi; have hi1 : i ≠ j₁ := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have herase_comm' : (((Finset.univ : Finset (Fin n)).erase i).erase j₀).erase j₁ =
          sInt.erase i := by ext x; simp only [sInt, Finset.mem_erase]; tauto
      have hnw : Lagrange.nodalWeight Finset.univ v i =
          (v i - v j₀)⁻¹ * ((v i - v j₁)⁻¹ * Lagrange.nodalWeight sInt v i) := by
        rw [Lagrange.nodalWeight,
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hi0.symm, Finset.mem_univ j₀⟩),
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hj01.symm,
            Finset.mem_erase.mpr ⟨hi1.symm, Finset.mem_univ j₁⟩⟩), herase_comm']; rfl
      have hsin2 : Real.sin (θNodes i) ^ 2 = -((v i - v j₀) * (v i - v j₁)) := by
        have hpair := cos_pole_pair_mul hz₀ hz₁ (fun h ↦ hj01 (hcos h)) (v i)
        have hsc := Real.sin_sq_add_cos_sq (θNodes i); dsimp [v] at hpair ⊢; linarith
      rw [hw i, hnw, hsin2]
      calc c * ((v i - v j₀)⁻¹ * ((v i - v j₁)⁻¹ * Lagrange.nodalWeight sInt v i)) *
            -((v i - v j₀) * (v i - v j₁))
          = (-c) * Lagrange.nodalWeight sInt v i *
              (((v i - v j₀)⁻¹ * (v i - v j₀)) * ((v i - v j₁)⁻¹ * (v i - v j₁))) := by ring
        _ = (-c) * Lagrange.nodalWeight sInt v i := by
            rw [inv_mul_cancel₀ (sub_ne_zero.mpr fun h ↦ hi0 (hcos h)),
              inv_mul_cancel₀ (sub_ne_zero.mpr fun h ↦ hi1 (hcos h))]; ring
    rw [hbridge]; exact Real.contDiff_sin.smul
      ((Lagrange.contDiff_weightedBarycentricEval (hcos.injOn.mono (Finset.subset_univ _)) hne
        (neg_ne_zero.mpr hc) hw_int _).comp Real.contDiff_cos)

/-- Smoothness (`ContDiff ℝ ⊤`) of `sinEndpointBarycentricEval`. -/
theorem contDiff_sinEndpointBarycentricEval {n : ℕ} {θNodes : Fin n → ℝ}
    (hcos : Function.Injective (fun j ↦ Real.cos (θNodes j))) {j₀ j₁ : Fin n} (hj01 : j₀ ≠ j₁)
    (hz₀ : Real.sin (θNodes j₀) = 0) (hz₁ : Real.sin (θNodes j₁) = 0) (f : Fin n → E) :
    ContDiff ℝ ⊤ (sinEndpointBarycentricEval θNodes f) :=
  contDiff_sinEndpointWeightedBarycentricEval hcos hj01 hz₀ hz₁ one_ne_zero
    (fun _ ↦ (one_mul _).symm) f

end SmoothBarycentric

/-! ### 3. Equispaced Weight Simplifications -/

/-- Explicit cosine barycentric weights for the EQ grid. -/
noncomputable def eqCosWeight (n : ℕ) (j : Fin n) : ℝ :=
  (-1 : ℝ) ^ (j : ℕ) * (if (j : ℕ) = 0 ∨ (j : ℕ) = n - 1 then (1 / 2 : ℝ) else 1)
theorem eqCosWeight_def (n : ℕ) (j : Fin n) : eqCosWeight n j =
    (-1 : ℝ) ^ (j : ℕ) * (if (j : ℕ) = 0 ∨ (j : ℕ) = n - 1 then (1 / 2 : ℝ) else 1) := rfl

/-- `eqCosWeight n j` never vanishes. -/
theorem eqCosWeight_ne_zero (n : ℕ) (j : Fin n) : eqCosWeight n j ≠ 0 := by
  rw [eqCosWeight_def]; split_ifs <;> norm_num

/-- Explicit cosine barycentric weights for the SEQ grid. -/
noncomputable def seqCosWeight (n : ℕ) (j : Fin n) : ℝ :=
  (-1 : ℝ) ^ (j : ℕ) * Real.sin (sphSeqLatNode n j)
theorem seqCosWeight_def (n : ℕ) (j : Fin n) :
    seqCosWeight n j = (-1 : ℝ) ^ (j : ℕ) * Real.sin (sphSeqLatNode n j) := rfl

/-- When `1 ≤ n`, `seqCosWeight n j` never vanishes. -/
theorem seqCosWeight_ne_zero {n : ℕ} (hn : 1 ≤ n) (j : Fin n) : seqCosWeight n j ≠ 0 := by
  rw [seqCosWeight_def]; exact mul_ne_zero (by norm_num) (sin_sphSeqLatNode_ne_zero hn j)

private noncomputable def nodalDenom {n : ℕ} (v : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∏ i ∈ Finset.univ.erase j, (v j - v i)

private lemma nodalDenom_ne_zero {n : ℕ} {v : Fin n → ℝ} (hv : Function.Injective v) (j : Fin n) :
    nodalDenom v j ≠ 0 := by
  dsimp [nodalDenom]; rw [← ne_eq, Finset.prod_ne_zero_iff]
  exact fun i hi ↦ sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hi).1 (hv h).symm

private lemma proportional_of_denom_step {n : ℕ} (hn : 1 ≤ n) {v w : Fin n → ℝ}
    (hv : Function.Injective v) (hw0 : w ⟨0, hn⟩ ≠ 0)
    (hstep : ∀ (j : ℕ) (hj1 : j + 1 < n),
      nodalDenom v ⟨j + 1, hj1⟩ * w ⟨j + 1, hj1⟩ = nodalDenom v ⟨j, by omega⟩ * w ⟨j, by omega⟩) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ j : Fin n, w j = c * Lagrange.nodalWeight Finset.univ v j := by
  have hrel : ∀ (j : ℕ) (hj : j < n),
      nodalDenom v ⟨j, hj⟩ * w ⟨j, hj⟩ = nodalDenom v ⟨0, hn⟩ * w ⟨0, hn⟩ := by
    intro j; induction j with
    | zero => intro _; rfl
    | succ j ih => intro hj1; rw [hstep j hj1, ih (by omega)]
  let c : ℝ := nodalDenom v ⟨0, hn⟩ * w ⟨0, hn⟩
  refine ⟨c, mul_ne_zero (nodalDenom_ne_zero hv ⟨0, hn⟩) hw0, fun j ↦ ?_⟩
  have hden_ne : nodalDenom v j ≠ 0 := nodalDenom_ne_zero hv j
  dsimp [nodalDenom] at hden_ne ⊢; rw [Lagrange.nodalWeight, Finset.prod_inv_distrib]
  apply mul_left_cancel₀ hden_ne
  calc (∏ i ∈ Finset.univ.erase j, (v j - v i)) * w j = c := hrel j.1 j.2
    _ = (∏ i ∈ Finset.univ.erase j, (v j - v i)) *
          (c * (∏ i ∈ Finset.univ.erase j, (v j - v i))⁻¹) := by
        rw [← mul_assoc, mul_comm _ c, mul_assoc, mul_inv_cancel₀ hden_ne, mul_one]

private lemma prod_univ_erase_nat {n : ℕ} (g : ℕ → ℝ) (k : Fin n) :
    ∏ i ∈ Finset.univ.erase k, g i =
      (∏ i ∈ Finset.range (k : ℕ), g i) * ∏ i ∈ Finset.Ico ((k : ℕ) + 1) n, g i := by
  have hk_lt : (k : ℕ) < n := k.2
  have hdisj : Disjoint (Finset.range (k : ℕ)) (Finset.Ico ((k : ℕ) + 1) n) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
  rw [← Finset.prod_union hdisj]
  refine Finset.prod_bij (fun i (_ : i ∈ Finset.univ.erase k) ↦ (i : ℕ)) ?_ ?_ ?_ ?_
  · intro i hi; have hval : (i : ℕ) ≠ (k : ℕ) := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
    have hilt : (i : ℕ) < n := i.2
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  · intro _ _ _ _ h; exact Fin.ext h
  · intro m hm; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hm
    refine ⟨⟨m, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
    intro heq; have hval : m = (k : ℕ) := congrArg Fin.val heq; omega
  · intro _ _; rfl

private noncomputable def sinDiffProd (n : ℕ) (h : ℝ) (k : Fin n) : ℝ :=
  ∏ i ∈ Finset.univ.erase k, Real.sin ((h / 2) * ((i : ℝ) - (k : ℝ)))

private noncomputable def sinSumProd (n : ℕ) (a h : ℝ) (k : Fin n) : ℝ :=
  ∏ i ∈ Finset.univ.erase k, Real.sin (a + (h / 2) * ((i : ℝ) + (k : ℝ)))

private noncomputable def sTerm (a h : ℝ) (j i : ℕ) : ℝ :=
  Real.sin (a + (h / 2) * ((i : ℝ) + (j : ℝ)))

private lemma sTerm_succ_left (a h : ℝ) (j i : ℕ) : sTerm a h (j + 1) i = sTerm a h j (i + 1) := by
  simp only [sTerm]; push_cast; ring_nf

private lemma prod_Ico_shift_one (f : ℕ → ℝ) (a b : ℕ) :
    ∏ i ∈ Finset.Ico a b, f (i + 1) = ∏ r ∈ Finset.Ico (a + 1) (b + 1), f r := by
  refine Finset.prod_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
  · intro _ _ _ _ h; omega
  · intro r hr; simp only [Finset.mem_Ico] at hr
    exact ⟨r - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _; rfl

private lemma prod_Ico_peel_left (f : ℕ → ℝ) {a b : ℕ} (hab : a < b) :
    ∏ r ∈ Finset.Ico a b, f r = f a * ∏ r ∈ Finset.Ico (a + 1) b, f r := by
  have herase : (Finset.Ico a b).erase a = Finset.Ico (a + 1) b := by
    ext r; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
  rw [← Finset.mul_prod_erase (Finset.Ico a b) f (Finset.left_mem_Ico.mpr hab), herase]

private lemma sinDiffProd_step {n : ℕ} (h : ℝ) {j : ℕ} (hj1 : j + 1 < n) :
    sinDiffProd n h ⟨j + 1, hj1⟩ * Real.sin ((h / 2) * (((n - 1 : ℕ) : ℝ) - (j : ℝ))) =
      -(sinDiffProd n h ⟨j, by omega⟩ * Real.sin ((h / 2) * ((j + 1 : ℕ) : ℝ))) := by
  rw [sinDiffProd, prod_univ_erase_nat (fun i ↦ Real.sin ((h / 2) * ((i : ℝ) - ((j + 1 : ℕ) : ℝ)))),
    sinDiffProd, prod_univ_erase_nat (fun i ↦ Real.sin ((h / 2) * ((i : ℝ) - (j : ℝ))))]
  have hleft : ∏ i ∈ Finset.range (j + 1), Real.sin ((h / 2) * ((i : ℝ) - ((j + 1 : ℕ) : ℝ))) =
      (∏ i ∈ Finset.range j, Real.sin ((h / 2) * ((i : ℝ) - (j : ℝ)))) *
        (-Real.sin ((h / 2) * ((j + 1 : ℕ) : ℝ))) := by
    rw [Finset.prod_range_succ']; congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_; congr 1; push_cast; ring
    · rw [← Real.sin_neg]; congr 1; ring
  have hright0 : ∏ i ∈ Finset.Ico (j + 1) n, Real.sin ((h / 2) * ((i : ℝ) - (j : ℝ))) =
      (∏ i ∈ Finset.Ico (j + 1) (n - 1), Real.sin ((h / 2) * ((i : ℝ) - (j : ℝ)))) *
        Real.sin ((h / 2) * (((n - 1 : ℕ) : ℝ) - (j : ℝ))) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    exact Finset.prod_Ico_succ_top (by omega : j + 1 ≤ n - 1) _
  have hright1 : ∏ i ∈ Finset.Ico (j + 2) n, Real.sin ((h / 2) * ((i : ℝ) - ((j + 1 : ℕ) : ℝ))) =
      ∏ i ∈ Finset.Ico (j + 1) (n - 1), Real.sin ((h / 2) * ((i : ℝ) - (j : ℝ))) := by
    have hshift := prod_Ico_shift_one
      (fun i ↦ Real.sin ((h / 2) * ((i : ℝ) - ((j + 1 : ℕ) : ℝ)))) (j + 1) (n - 1)
    rw [show (n - 1) + 1 = n by omega] at hshift; rw [← hshift]
    refine Finset.prod_congr rfl fun i _ ↦ ?_; congr 1; push_cast; ring
  rw [hleft, hright0, hright1]; ring

private lemma sinSumProd_parts {n : ℕ} (a h : ℝ) {j : ℕ} (hj1 : j + 1 < n) :
    sinSumProd n a h ⟨j + 1, hj1⟩ =
      (∏ r ∈ Finset.Ico 1 (j + 2), sTerm a h j r) *
        ∏ r ∈ Finset.Ico (j + 3) (n + 1), sTerm a h j r ∧
    sinSumProd n a h ⟨j, by omega⟩ =
      (∏ r ∈ Finset.Ico 0 j, sTerm a h j r) *
        ∏ r ∈ Finset.Ico (j + 1) n, sTerm a h j r := by
  refine ⟨?_, ?_⟩
  · have h1 : sinSumProd n a h ⟨j + 1, hj1⟩ =
        (∏ i ∈ Finset.range (j + 1), sTerm a h (j + 1) i) *
          ∏ i ∈ Finset.Ico (j + 2) n, sTerm a h (j + 1) i :=
      prod_univ_erase_nat (sTerm a h (j + 1)) ⟨j + 1, hj1⟩
    rw [h1]; simp_rw [sTerm_succ_left]
    rw [Finset.range_eq_Ico, prod_Ico_shift_one (sTerm a h j) 0 (j + 1),
      prod_Ico_shift_one (sTerm a h j) (j + 2) n]
  · have h2 : sinSumProd n a h ⟨j, by omega⟩ =
        (∏ i ∈ Finset.range j, sTerm a h j i) * ∏ i ∈ Finset.Ico (j + 1) n, sTerm a h j i :=
      prod_univ_erase_nat (sTerm a h j) ⟨j, by omega⟩
    rw [h2, Finset.range_eq_Ico]

private lemma sinSumProd_step_zero {n : ℕ} (hn : 2 ≤ n) (a h : ℝ) :
    sinSumProd n a h ⟨1, by omega⟩ * sTerm a h 0 2 =
      sinSumProd n a h ⟨0, by omega⟩ * sTerm a h 0 n := by
  rcases sinSumProd_parts a h (by omega : 0 + 1 < n) with ⟨hL, hR⟩
  rw [hL, hR, Finset.Ico_eq_empty_of_le (le_refl 0), Finset.prod_empty, one_mul,
    ← Finset.prod_Ico_succ_top (by omega : 1 ≤ n) (sTerm a h 0),
    prod_Ico_peel_left (sTerm a h 0) (by omega : 1 < n + 1),
    prod_Ico_peel_left (sTerm a h 0) (by omega : 2 < n + 1)]; norm_num; ring

private lemma sinSumProd_step_pos_lt {n : ℕ} (a h : ℝ) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j + 1 < n) :
    sinSumProd n a h ⟨j + 1, hjn⟩ * sTerm a h j 0 * sTerm a h j (j + 2) =
      sinSumProd n a h ⟨j, by omega⟩ * sTerm a h j j * sTerm a h j n := by
  rcases sinSumProd_parts a h hjn with ⟨hL, hR⟩; rw [hL, hR]
  conv_lhs => rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ j + 1) (sTerm a h j),
    Finset.prod_Ico_succ_top hj1 (sTerm a h j)]
  conv_rhs => rw [prod_Ico_peel_left (sTerm a h j) (by omega : 0 < j),
    mul_right_comm _ (sTerm a h j j) (sTerm a h j n), mul_assoc _ _ (sTerm a h j n),
    ← Finset.prod_Ico_succ_top (by omega : j + 1 ≤ n) (sTerm a h j),
    prod_Ico_peel_left (sTerm a h j) (by omega : j + 1 < n + 1),
    prod_Ico_peel_left (sTerm a h j) (by omega : j + 2 < n + 1)]
  ring

private lemma sinSumProd_step_pos_last {n : ℕ} (a h : ℝ) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j + 2 = n) :
    sinSumProd n a h ⟨j + 1, by omega⟩ * sTerm a h j 0 =
      sinSumProd n a h ⟨j, by omega⟩ * sTerm a h j j := by
  rcases sinSumProd_parts a h (by omega : j + 1 < n) with ⟨hL, hR⟩; rw [hL, hR]
  conv_lhs => rw [Finset.Ico_eq_empty_of_le (by omega : n + 1 ≤ j + 3), Finset.prod_empty, mul_one,
    Finset.prod_Ico_succ_top (by omega : 1 ≤ j + 1) (sTerm a h j),
    Finset.prod_Ico_succ_top hj1 (sTerm a h j)]
  conv_rhs => rw [prod_Ico_peel_left (sTerm a h j) (by omega : 0 < j),
    prod_Ico_peel_left (sTerm a h j) (by omega : j + 1 < n),
    Finset.Ico_eq_empty_of_le (by omega : n ≤ j + 2), Finset.prod_empty, mul_one]
  ring

private lemma nodalDenom_arith_prog {n : ℕ} (a h : ℝ) (k : Fin n) :
    nodalDenom (fun i : Fin n ↦ Real.cos (a + h * (i : ℝ))) k =
      (2 : ℝ) ^ (n - 1) * sinDiffProd n h k * sinSumProd n a h k := by
  dsimp [nodalDenom, sinDiffProd, sinSumProd]
  have hterm : ∀ i ∈ Finset.univ.erase k,
      Real.cos (a + h * (k : ℝ)) - Real.cos (a + h * (i : ℝ)) =
        2 * (Real.sin ((h / 2) * ((i : ℝ) - (k : ℝ))) *
          Real.sin (a + (h / 2) * ((i : ℝ) + (k : ℝ)))) := fun i _ ↦ by
    rw [Real.cos_sub_cos,
      show ((a + h * (k : ℝ)) + (a + h * (i : ℝ))) / 2 =
        a + (h / 2) * ((i : ℝ) + (k : ℝ)) by ring,
      show ((a + h * (k : ℝ)) - (a + h * (i : ℝ))) / 2 =
        -((h / 2) * ((i : ℝ) - (k : ℝ))) by ring,
      Real.sin_neg]; ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
    Fintype.card_fin]; ring

private lemma nodalDenom_arith_prog_cancel {n : ℕ} (a h : ℝ) {j : ℕ} (hj1 : j + 1 < n)
    {wL wR : ℝ} (A B C D : ℝ) (hA : A ≠ 0) (hC : C ≠ 0)
    (hd : sinDiffProd n h ⟨j + 1, hj1⟩ * A = -(sinDiffProd n h ⟨j, by omega⟩ * B))
    (hs : sinSumProd n a h ⟨j + 1, hj1⟩ * C = sinSumProd n a h ⟨j, by omega⟩ * D)
    (hrel : B * D * wR = A * C * wL) :
    nodalDenom (fun i : Fin n ↦ Real.cos (a + h * (i : ℝ))) ⟨j + 1, hj1⟩ * wR =
      -(nodalDenom (fun i : Fin n ↦ Real.cos (a + h * (i : ℝ))) ⟨j, by omega⟩ * wL) := by
  let v : Fin n → ℝ := fun i ↦ Real.cos (a + h * (i : ℝ))
  apply mul_right_cancel₀ (mul_ne_zero hA hC)
  calc nodalDenom v ⟨j + 1, hj1⟩ * wR * (A * C)
      = (2 : ℝ) ^ (n - 1) * (sinDiffProd n h ⟨j + 1, hj1⟩ * A) *
          (sinSumProd n a h ⟨j + 1, hj1⟩ * C) * wR := by rw [nodalDenom_arith_prog]; ring
    _ = -(nodalDenom v ⟨j, by omega⟩) * (B * D * wR) := by rw [hd, hs, nodalDenom_arith_prog]; ring
    _ = -(nodalDenom v ⟨j, by omega⟩ * wL) * (A * C) := by rw [hrel]; ring

private lemma sin_pi_div_two_mul_ne_zero {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r < m) :
    Real.sin (Real.pi * (r : ℝ) / (2 * (m : ℝ))) ≠ 0 := by
  have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have : (r : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hrm
  refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
  rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]

private lemma cos_pi_div_two_mul_ne_zero {m r : ℕ} (hm : 1 ≤ m) (hrm : r < m) :
    Real.cos (Real.pi * (r : ℝ) / (2 * (m : ℝ))) ≠ 0 := by
  have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have : (r : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hrm
  refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
  · linarith [show 0 ≤ Real.pi * (r : ℝ) / (2 * (m : ℝ)) by positivity, Real.pi_pos]
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]

private lemma sin_pi_half_add_cos {m r : ℕ} (hm : 1 ≤ m) :
    Real.sin (Real.pi * ((m + r : ℕ) : ℝ) / (2 * (m : ℝ))) =
      Real.cos (Real.pi * (r : ℝ) / (2 * (m : ℝ))) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show Real.pi * ((m + r : ℕ) : ℝ) / (2 * (m : ℝ)) =
    Real.pi * (r : ℝ) / (2 * (m : ℝ)) + Real.pi / 2 by push_cast; field_simp [hm_ne]; ring,
    Real.sin_add_pi_div_two]

private lemma sin_pi_half_sub_cos {m r : ℕ} (hm : 1 ≤ m) (hrm : r ≤ m) :
    Real.sin (Real.pi * ((m - r : ℕ) : ℝ) / (2 * (m : ℝ))) =
      Real.cos (Real.pi * (r : ℝ) / (2 * (m : ℝ))) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show Real.pi * ((m - r : ℕ) : ℝ) / (2 * (m : ℝ)) =
    Real.pi / 2 - Real.pi * (r : ℝ) / (2 * (m : ℝ)) by rw [Nat.cast_sub hrm]; field_simp [hm_ne],
    Real.sin_pi_div_two_sub]

/-- Proportionality of `seqCosWeight n` to `Lagrange.nodalWeight` on `cos ∘ sphSeqLatNode n`
(`1 ≤ n`). -/
theorem exists_seqCosWeight_eq_mul_nodalWeight {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ j : Fin n, seqCosWeight n j =
      c * Lagrange.nodalWeight Finset.univ (fun i ↦ Real.cos (sphSeqLatNode n i)) j := by
  let v : Fin n → ℝ := fun i ↦ Real.cos (sphSeqLatNode n i)
  refine proportional_of_denom_step hn (injective_cos_sphSeqLatNode hn)
    (seqCosWeight_ne_zero hn ⟨0, hn⟩) fun j hj1 ↦ ?_
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let α : ℕ → ℝ := fun r ↦ Real.pi * (r : ℝ) / (2 * (n : ℝ))
  have hfun : v = fun i : Fin n ↦
      Real.cos (Real.pi / (2 * (n : ℝ)) + (Real.pi / (n : ℝ)) * (i : ℝ)) := by
    ext i; dsimp [v]; rw [sphSeqLatNode_def]; congr 1; field_simp [hn_ne]; ring
  have hdiff := sinDiffProd_step (Real.pi / (n : ℝ)) hj1
  rw [show ((Real.pi / (n : ℝ)) / 2) * (((n - 1 : ℕ) : ℝ) - (j : ℝ)) = α (n - 1 - j) by
      dsimp [α]; rw [Nat.cast_sub (by omega : j ≤ n - 1)]; field_simp [hn_ne],
    show ((Real.pi / (n : ℝ)) / 2) * ((j + 1 : ℕ) : ℝ) = α (j + 1) by
      dsimp [α]; field_simp [hn_ne]] at hdiff
  have hs_ang : ∀ r q : ℕ, sTerm (Real.pi / (2 * (n : ℝ))) (Real.pi / (n : ℝ)) q r =
      Real.sin (α (r + q + 1)) := fun r q ↦ by
    simp only [sTerm, α]; push_cast; field_simp [hn_ne]; ring
  have hθ_ang : ∀ q (hq : q < n), sphSeqLatNode n ⟨q, hq⟩ = α (2 * q + 1) := fun q _ ↦ by
    rw [sphSeqLatNode_def]; dsimp [α]; push_cast; field_simp [hn_ne]
  have hstep_sin : nodalDenom v ⟨j + 1, hj1⟩ * Real.sin (sphSeqLatNode n ⟨j + 1, hj1⟩) =
      -(nodalDenom v ⟨j, by omega⟩ * Real.sin (sphSeqLatNode n ⟨j, by omega⟩)) := by
    rw [hfun]; rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · have hsum := sinSumProd_step_zero (by omega : 2 ≤ n)
        (Real.pi / (2 * (n : ℝ))) (Real.pi / (n : ℝ))
      rw [hs_ang 2 0, hs_ang n 0] at hsum
      have hn_eq : Real.sin (α (n + 0 + 1)) = Real.sin (α (n - 1 - 0)) := by
        rw [show (n + 0 + 1 : ℕ) = n + 1 by omega, show (n - 1 - 0 : ℕ) = n - 1 by omega]
        dsimp [α]; rw [sin_pi_half_add_cos hn, sin_pi_half_sub_cos hn (by omega)]
      rw [show (2 + 0 + 1 : ℕ) = 2 * 1 + 1 by omega, ← hθ_ang 1 hj1, hn_eq] at hsum
      rw [show α (0 + 1) = sphSeqLatNode n ⟨0, by omega⟩ by
        rw [show (0 + 1 : ℕ) = 2 * 0 + 1 by omega, ← hθ_ang 0 (by omega)]] at hdiff
      exact nodalDenom_arith_prog_cancel _ _ hj1 (Real.sin (α (n - 1 - 0)))
        (Real.sin (sphSeqLatNode n ⟨0, by omega⟩)) (Real.sin (sphSeqLatNode n ⟨1, hj1⟩))
        (Real.sin (α (n - 1 - 0)))
        (sin_pi_div_two_mul_ne_zero (r := n - 1 - 0) (m := n) (by omega) (by omega))
        (sin_sphSeqLatNode_ne_zero hn ⟨1, hj1⟩) hdiff hsum (by ring)
    · have hsum := sinSumProd_step_pos_lt (Real.pi / (2 * (n : ℝ))) (Real.pi / (n : ℝ))
        (by omega : 1 ≤ j) hj1
      rw [hs_ang 0 j, hs_ang (j + 2) j, hs_ang j j, hs_ang n j] at hsum
      have hnj_eq : Real.sin (α (n + j + 1)) = Real.sin (α (n - 1 - j)) := by
        rw [show (n + j + 1 : ℕ) = n + (j + 1) by omega,
          show (n - 1 - j : ℕ) = n - (j + 1) by omega]
        dsimp [α]; rw [sin_pi_half_add_cos hn, sin_pi_half_sub_cos hn (by omega)]
      rw [show (0 + j + 1 : ℕ) = j + 1 by omega,
        show α (j + 2 + j + 1) = sphSeqLatNode n ⟨j + 1, hj1⟩ by
          rw [show j + 2 + j + 1 = 2 * (j + 1) + 1 by omega, hθ_ang (j + 1) hj1],
        show α (j + j + 1) = sphSeqLatNode n ⟨j, by omega⟩ by
          rw [show j + j + 1 = 2 * j + 1 by omega, hθ_ang j (by omega)], hnj_eq] at hsum
      exact nodalDenom_arith_prog_cancel _ _ hj1 (Real.sin (α (n - 1 - j))) (Real.sin (α (j + 1)))
        (Real.sin (α (j + 1)) * Real.sin (sphSeqLatNode n ⟨j + 1, hj1⟩))
        (Real.sin (sphSeqLatNode n ⟨j, by omega⟩) * Real.sin (α (n - 1 - j)))
        (sin_pi_div_two_mul_ne_zero (r := n - 1 - j) (m := n) (by omega) (by omega))
        (mul_ne_zero (sin_pi_div_two_mul_ne_zero (r := j + 1) (m := n) (by omega) (by omega))
          (sin_sphSeqLatNode_ne_zero hn ⟨j + 1, hj1⟩))
        hdiff (by simpa only [mul_assoc] using hsum) (by ring)
  rw [seqCosWeight_def, seqCosWeight_def]
  calc nodalDenom v ⟨j + 1, hj1⟩ * ((-1 : ℝ) ^ (j + 1) * Real.sin (sphSeqLatNode n ⟨j + 1, hj1⟩))
      = (-1 : ℝ) ^ (j + 1) *
          (nodalDenom v ⟨j + 1, hj1⟩ * Real.sin (sphSeqLatNode n ⟨j + 1, hj1⟩)) := by ring
    _ = nodalDenom v ⟨j, by omega⟩ * ((-1 : ℝ) ^ j * Real.sin (sphSeqLatNode n ⟨j, by omega⟩)) := by
      rw [hstep_sin, pow_succ]; ring

/-- Proportionality of `eqCosWeight n` to `Lagrange.nodalWeight` on `cos ∘ sphEqLatNode n`
(`2 ≤ n`). -/
theorem exists_eqCosWeight_eq_mul_nodalWeight {n : ℕ} (hn : 2 ≤ n) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ j : Fin n, eqCosWeight n j =
      c * Lagrange.nodalWeight Finset.univ (fun i ↦ Real.cos (sphEqLatNode n i)) j := by
  let v : Fin n → ℝ := fun i ↦ Real.cos (sphEqLatNode n i)
  have hv_inj : Function.Injective v := injective_cos_sphEqLatNode hn
  by_cases hn2 : n = 2
  · subst hn2
    have h0 : Lagrange.nodalWeight Finset.univ (fun i ↦ Real.cos (sphEqLatNode 2 i)) 0 =
        (1 / 2 : ℝ) := by
      rw [Lagrange.nodalWeight, show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
        Finset.prod_singleton]; simp [sphEqLatNode_def]; norm_num
    have h1 : Lagrange.nodalWeight Finset.univ (fun i ↦ Real.cos (sphEqLatNode 2 i)) 1 =
        -(1 / 2 : ℝ) := by
      rw [Lagrange.nodalWeight, show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide,
        Finset.prod_singleton]; simp [sphEqLatNode_def]; norm_num
    refine ⟨1, one_ne_zero, fun j ↦ ?_⟩; fin_cases j <;> rw [eqCosWeight_def] <;> simp [h0, h1]
  · have hn3 : 3 ≤ n := by omega
    let m : ℕ := n - 1
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let α : ℕ → ℝ := fun r ↦ Real.pi * (r : ℝ) / (2 * (m : ℝ))
    refine proportional_of_denom_step (by omega : 1 ≤ n) hv_inj
      (eqCosWeight_ne_zero n ⟨0, by omega⟩) fun j hj1 ↦ ?_
    have hfun : v = fun i : Fin n ↦ Real.cos (0 + (Real.pi / (m : ℝ)) * (i : ℝ)) := by
      ext i; dsimp [v, m]; rw [sphEqLatNode_def]; ring
    have hdiff := sinDiffProd_step (Real.pi / (m : ℝ)) hj1
    rw [show ((Real.pi / (m : ℝ)) / 2) * (((n - 1 : ℕ) : ℝ) - (j : ℝ)) = α (m - j) by
        dsimp [α]; rw [show ((m - j : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) - (j : ℝ) by
          dsimp [m]; exact Nat.cast_sub (by omega)]; field_simp [hm_ne],
      show ((Real.pi / (m : ℝ)) / 2) * ((j + 1 : ℕ) : ℝ) = α (j + 1) by
        dsimp [α]; field_simp [hm_ne]] at hdiff
    have hs_ang : ∀ r q : ℕ, sTerm 0 (Real.pi / (m : ℝ)) q r = Real.sin (α (r + q)) := fun r q ↦ by
      simp only [sTerm, α]; push_cast; field_simp [hm_ne]; ring
    have heq_wt : ∀ (k : ℕ) (hk : k < n), eqCosWeight n ⟨k, hk⟩ =
        (-1 : ℝ) ^ k * (if k = m then (1 / 2 : ℝ) else 1) *
          (if k = 0 then (1 / 2 : ℝ) else 1) := by
      intro k hk; rw [eqCosWeight_def]; dsimp [m]
      by_cases hk0 : k = 0; · subst hk0; simp [show (0 : ℕ) ≠ n - 1 by omega]
      · by_cases hkm : k = n - 1; · subst hkm; simp [hk0]
        · simp [hk0, hkm]
    have hsin2 : ∀ r : ℕ, Real.sin (α (2 * r)) = 2 * Real.sin (α r) * Real.cos (α r) := fun r ↦ by
      rw [show α (2 * r) = 2 * α r by dsimp [α]; push_cast; ring, Real.sin_two_mul]
    have hsinm : Real.sin (α m) = 1 := by
      rw [show α m = Real.pi / 2 by dsimp [α]; field_simp [hm_ne], Real.sin_pi_div_two]
    have hstep_mid : nodalDenom v ⟨j + 1, hj1⟩ * (if j + 1 = m then (1 / 2 : ℝ) else 1) =
        -(nodalDenom v ⟨j, by omega⟩ * (if j = 0 then (1 / 2 : ℝ) else 1)) := by
      rw [hfun]; rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · have hsum := sinSumProd_step_zero (by omega : 2 ≤ n) 0 (Real.pi / (m : ℝ))
        rw [hs_ang 2 0, hs_ang n 0, hsin2 1, show Real.sin (α (n + 0)) = Real.cos (α 1) by
          rw [show (n + 0 : ℕ) = m + 1 by dsimp [m]; omega]
          exact sin_pi_half_add_cos (r := 1) (by omega : 1 ≤ m)] at hsum
        rw [Nat.sub_zero, hsinm, mul_one] at hdiff
        rw [ite_eq_right_iff.mpr (by dsimp [m]; omega), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        exact nodalDenom_arith_prog_cancel 0 (Real.pi / (m : ℝ)) hj1 1 (Real.sin (α 1))
          (2 * Real.sin (α 1) * Real.cos (α 1)) (Real.cos (α 1)) one_ne_zero
          (mul_ne_zero (mul_ne_zero two_ne_zero
            (sin_pi_div_two_mul_ne_zero (r := 1) (m := m) le_rfl (by omega)))
            (cos_pi_div_two_mul_ne_zero (r := 1) (m := m) (by omega) (by omega)))
          (by simpa using hdiff) hsum (by ring)
      · by_cases hlast : j + 1 = m
        · have hsum := sinSumProd_step_pos_last (n := n) (j := j) 0 (Real.pi / (m : ℝ))
            (by omega : 1 ≤ j) (by dsimp [m] at hlast; omega)
          rw [hs_ang 0 j, hs_ang j j,
            show Real.sin (α (0 + j)) = Real.cos (α 1) by
              rw [show 0 + j = n - 1 - 1 by dsimp [m] at hlast; omega]
              exact @sin_pi_half_sub_cos (n - 1) 1 (by omega) (by omega),
            show Real.sin (α (j + j)) = 2 * Real.sin (α 1) * Real.cos (α 1) by
              have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
              rw [show α (j + j) = Real.pi - 2 * α 1 by
                dsimp [α]; rw [show j + j = 2 * (m - 1) by omega]; push_cast; rw [hsub]
                field_simp [hm_ne],
                Real.sin_pi_sub, Real.sin_two_mul]] at hsum
          rw [show m - j = 1 by omega, show Real.sin (α (j + 1)) = 1 by rw [hlast]; exact hsinm,
            mul_one] at hdiff
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hlast h, ite_eq_right_iff.mpr (by omega)]
          exact nodalDenom_arith_prog_cancel 0 (Real.pi / (m : ℝ)) hj1 (Real.sin (α 1)) 1
            (Real.cos (α 1)) (2 * Real.sin (α 1) * Real.cos (α 1))
            (sin_pi_div_two_mul_ne_zero (r := 1) (m := m) le_rfl (by omega))
            (cos_pi_div_two_mul_ne_zero (r := 1) (m := m) (by omega) (by omega))
            (by simpa using hdiff) hsum (by ring)
        · have hsum := sinSumProd_step_pos_lt 0 (Real.pi / (m : ℝ)) (by omega : 1 ≤ j) hj1
          rw [hs_ang 0 j, hs_ang (j + 2) j, hs_ang j j, hs_ang n j, Nat.zero_add,
            show Real.sin (α (n + j)) = Real.cos (α (j + 1)) by
              rw [show (n + j : ℕ) = m + (j + 1) by dsimp [m]; omega]
              exact sin_pi_half_add_cos (r := j + 1) (by omega : 1 ≤ m),
            show Real.sin (α (j + j)) = 2 * Real.sin (α j) * Real.cos (α j) by
              rw [show j + j = 2 * j by omega]; exact hsin2 j,
            show Real.sin (α (j + 2 + j)) = 2 * Real.sin (α (j + 1)) * Real.cos (α (j + 1)) by
              rw [show j + 2 + j = 2 * (j + 1) by omega]; exact hsin2 (j + 1)] at hsum
          rw [sin_pi_half_sub_cos (r := j) (m := m) (by omega) (by omega)] at hdiff
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
          exact nodalDenom_arith_prog_cancel 0 (Real.pi / (m : ℝ)) hj1 (Real.cos (α j))
            (Real.sin (α (j + 1)))
            (Real.sin (α j) * (2 * Real.sin (α (j + 1)) * Real.cos (α (j + 1))))
            (2 * Real.sin (α j) * Real.cos (α j) * Real.cos (α (j + 1)))
            (cos_pi_div_two_mul_ne_zero (r := j) (m := m) (by omega) (by omega))
            (mul_ne_zero (sin_pi_div_two_mul_ne_zero (r := j) (m := m) (by omega) (by omega))
              (mul_ne_zero (mul_ne_zero two_ne_zero
                (sin_pi_div_two_mul_ne_zero (r := j + 1) (m := m) (by omega) (by omega)))
                (cos_pi_div_two_mul_ne_zero (r := j + 1) (m := m) (by omega) (by omega))))
            hdiff (by simpa only [mul_assoc] using hsum) (by ring)
    have hj_ne_m : j ≠ m := by dsimp [m]; omega
    calc nodalDenom v ⟨j + 1, hj1⟩ * eqCosWeight n ⟨j + 1, hj1⟩
        = (-1 : ℝ) ^ (j + 1) * (if j + 1 = 0 then (1 / 2 : ℝ) else 1) *
            (nodalDenom v ⟨j + 1, hj1⟩ * (if j + 1 = m then (1 / 2 : ℝ) else 1)) := by
          rw [heq_wt (j + 1) hj1]; ring
      _ = nodalDenom v ⟨j, by omega⟩ * eqCosWeight n ⟨j, by omega⟩ := by
        rw [hstep_mid, heq_wt j (by omega), ite_eq_right_iff.mpr (by omega),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hj_ne_m), pow_succ]; ring

section EquispacedEvaluators

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- On the EQ grid (`2 ≤ n`), `cosWeightedBarycentricEval` with explicit weights `eqCosWeight n`
coincides with `cosBarycentricEval`. -/
theorem cosWeightedBarycentricEval_sphEqLatNode_eqCosWeight {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → E) (θ : ℝ) : cosWeightedBarycentricEval (sphEqLatNode n) (eqCosWeight n) f θ =
      cosBarycentricEval (sphEqLatNode n) f θ := by
  rcases exists_eqCosWeight_eq_mul_nodalWeight hn with ⟨c, hc, hw⟩
  exact cosWeightedBarycentricEval_const_mul_weights hc hw f θ

/-- On the SEQ grid (`1 ≤ n`), `cosWeightedBarycentricEval` with explicit weights `seqCosWeight n`
coincides with `cosBarycentricEval`. -/
theorem cosWeightedBarycentricEval_sphSeqLatNode_seqCosWeight {n : ℕ} (hn : 1 ≤ n)
    (f : Fin n → E) (θ : ℝ) : cosWeightedBarycentricEval (sphSeqLatNode n) (seqCosWeight n) f θ =
      cosBarycentricEval (sphSeqLatNode n) f θ := by
  rcases exists_seqCosWeight_eq_mul_nodalWeight hn with ⟨c, hc, hw⟩
  exact cosWeightedBarycentricEval_const_mul_weights hc hw f θ

/-- On the EQ grid (`2 ≤ n`), `sinEndpointWeightedBarycentricEval` with explicit weights
`eqCosWeight n` coincides with `sinEndpointBarycentricEval`. -/
theorem sinEndpointWeightedBarycentricEval_sphEqLatNode_eqCosWeight {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → E) (θ : ℝ) :
    sinEndpointWeightedBarycentricEval (sphEqLatNode n) (eqCosWeight n) f θ =
      sinEndpointBarycentricEval (sphEqLatNode n) f θ := by
  rcases exists_eqCosWeight_eq_mul_nodalWeight hn with ⟨c, hc, hw⟩
  exact sinEndpointWeightedBarycentricEval_const_mul_weights hc hw f θ

/-- Simplified EQ sine barycentric formula (`\label{eq:odde}` / Table 1 `\label{tbl:lat_formulas}`)
away from the nodes: endpoint half-weights cancel against $\sin \theta_0 = \sin \theta_{n-1} = 0$.
-/
theorem sinEndpointBarycentricEval_sphEqLatNode_of_forall_ne {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → E) {θ : ℝ} (hθ : ∀ j, Real.cos θ ≠ Real.cos (sphEqLatNode n j)) :
    sinEndpointBarycentricEval (sphEqLatNode n) f θ =
      Real.sin θ •
        ((∑ j : Fin n, (-1 : ℝ) ^ (j : ℕ) * Real.sin (sphEqLatNode n j) ^ 2 /
            (Real.cos θ - Real.cos (sphEqLatNode n j)))⁻¹ •
          ∑ j : Fin n, ((-1 : ℝ) ^ (j : ℕ) * Real.sin (sphEqLatNode n j) /
            (Real.cos θ - Real.cos (sphEqLatNode n j))) • f j) := by
  rw [← sinEndpointWeightedBarycentricEval_sphEqLatNode_eqCosWeight hn,
    sinEndpointWeightedBarycentricEval_of_forall_ne _ f hθ]
  have hw_pow : ∀ (p : ℕ) (hp : 1 ≤ p) (j : Fin n),
      eqCosWeight n j * Real.sin (sphEqLatNode n j) ^ p =
        (-1 : ℝ) ^ (j : ℕ) * Real.sin (sphEqLatNode n j) ^ p := by
    intro p hp j; have hp0 : p ≠ 0 := by omega
    rw [eqCosWeight_def]; split_ifs with h
    · rcases h with hj0 | hjn
      · simp [show j = ⟨0, by omega⟩ from Fin.ext hj0, sphEqLatNode_zero, zero_pow hp0]
      · simp [show j = ⟨n - 1, by omega⟩ from Fin.ext hjn, sphEqLatNode_last hn, zero_pow hp0]
    · ring
  have hw1 := hw_pow 2 (by omega)
  have hw2 : ∀ j : Fin n, eqCosWeight n j * Real.sin (sphEqLatNode n j) =
      (-1 : ℝ) ^ (j : ℕ) * Real.sin (sphEqLatNode n j) := fun j ↦ by simpa using hw_pow 1 le_rfl j
  simp_rw [hw1, hw2]

/-- On the SEQ grid (`1 ≤ n`), `sinInteriorWeightedBarycentricEval` with explicit weights
`seqCosWeight n` coincides with `sinInteriorBarycentricEval`. -/
theorem sinInteriorWeightedBarycentricEval_sphSeqLatNode_seqCosWeight {n : ℕ} (hn : 1 ≤ n)
    (f : Fin n → E) (θ : ℝ) :
    sinInteriorWeightedBarycentricEval (sphSeqLatNode n) (seqCosWeight n) f θ =
      sinInteriorBarycentricEval (sphSeqLatNode n) f θ := by
  rcases exists_seqCosWeight_eq_mul_nodalWeight hn with ⟨c, hc, hw⟩
  exact sinInteriorWeightedBarycentricEval_const_mul_weights hc hw f θ

/-- Simplified SEQ sine barycentric formula (`\label{eq:odde}` / Table 1 `\label{tbl:lat_formulas}`)
away from the nodes: $\sin \theta_j \csc \theta_j = 1$ cancels in the numerator. -/
theorem sinInteriorBarycentricEval_sphSeqLatNode_of_forall_ne {n : ℕ} (hn : 1 ≤ n)
    (f : Fin n → E) {θ : ℝ} (hθ : ∀ j, Real.cos θ ≠ Real.cos (sphSeqLatNode n j)) :
    sinInteriorBarycentricEval (sphSeqLatNode n) f θ =
      Real.sin θ •
        ((∑ j : Fin n, (-1 : ℝ) ^ (j : ℕ) * Real.sin (sphSeqLatNode n j) /
            (Real.cos θ - Real.cos (sphSeqLatNode n j)))⁻¹ •
          ∑ j : Fin n, ((-1 : ℝ) ^ (j : ℕ) /
            (Real.cos θ - Real.cos (sphSeqLatNode n j))) • f j) := by
  rw [← sinInteriorWeightedBarycentricEval_sphSeqLatNode_seqCosWeight hn,
    sinInteriorWeightedBarycentricEval_of_forall_ne _ f hθ]
  refine congrArg (Real.sin θ • ·) (congrArg₂ (· • ·) (congrArg Inv.inv ?_) ?_)
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [seqCosWeight_def]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [seqCosWeight_def, ← mul_smul]; congr 1
    have hs : Real.sin (sphSeqLatNode n j) ≠ 0 := sin_sphSeqLatNode_ne_zero hn j
    field_simp [hs]

end EquispacedEvaluators

end Papers.arxiv_2410_05439.SphereBarycentric
