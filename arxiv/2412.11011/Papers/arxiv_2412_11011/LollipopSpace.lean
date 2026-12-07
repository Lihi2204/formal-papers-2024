module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Santos Monteiro, "Algebraic
   Topology Without Open Sets: A Net Approach to Homotopy Theory in Limit Spaces",
   arXiv:2412.11011 (v2), https://arxiv.org/abs/2412.11011v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_11011.ContinuousConvergence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import TauCeti.Geometry.Sphere.Circle
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.AffineSubspace
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc

/-!
# The Planar Lollipop Limit Space, Adherence Non-Idempotence, and Path Confinement

Planar geometric carrier for the lollipop space $X = L \cup C \subseteq \mathbb{R}^2$ of
Example `\label{lollipop}`, analysis and counterexamples for the literal meshing clause (2)(ii)
($\varphi^\uparrow \# D$), the repaired limit preconvergence $\lambda$
($D \in \varphi^\uparrow$) and bundled `ConvergenceSpace` carrier `LollipopSpace` (instantiated
on `StdLollipop`), failure of adherence idempotence and non-topologicality
(`TCC-Arxiv.tex:1569-1575`), and confinement of continuous paths starting on $C$ together with
the circle subspace homeomorphism (`TCC-Arxiv.tex:2025-2033`) for `arXiv:2412.11011v2`
(Rodrigo Santos Monteiro).

## Main declarations

- `Papers.arxiv_2412_11011.Plane`, `LollipopCarrier`, `lineSub`, `circleSub`, `stemSub`,
  `denseSub`, `basePt`, `stdBasePt`, `stdTangentLine`, `stdDenseStem`: general planar lollipop
  geometry in `EuclideanSpace ℝ (Fin 2)` and concrete standard tangent-line lollipop.
- `Papers.arxiv_2412_11011.lollipopLiteralPreconvergence`,
  `lollipopLiteralPreconvergence_eq_ofTopologicalSpace`,
  `isTopological_lollipopLiteralPreconvergence`, `basePt_mem_adherence_lollipopLiteral`: literal
  meshing preconvergence and compiling counterexamples to `TCC-Arxiv.tex:1573,2026`.
- `Papers.arxiv_2412_11011.lollipopPreconvergence`,
  `convergesFilter_lollipopPreconvergence_iff`,
  `convergesNet_lollipopPreconvergence_iff_three_clauses`, `isLimit_lollipopPreconvergence`,
  `LollipopSpace`, `StdLollipop`: repaired lollipop limit space and `ConvergenceSpace` carrier.
- `Papers.arxiv_2412_11011.Preconvergence.IsTopological.adherence_idem`,
  `adherence_stemSub_sdiff_denseSub`, `adherence_stemSub`, `adherence_adherence_ne_adherence`,
  `not_isTopological_lollipopPreconvergence`: adherence calculation and non-topologicality.
- `Papers.arxiv_2412_11011.lollipopPreconvergence_continuous_mem_circleSub`,
  `subspace_circleSub_lollipopPreconvergence`, `spherePlaneHomeomorphCircle`,
  `circleSubHomeomorphCircle`: path confinement to $C$ and circle subspace homeomorphism.

## Source correspondence

- Preprint: Rodrigo Santos Monteiro, `arXiv:2412.11011v2` (`TCC-Arxiv.tex`):
  `\label{lollipop}` (`TCC-Arxiv.tex:944-976`), adherence calculation (`1569-1575`), and
  lollipop loop confinement (`2025-2033`).

## Formalization Notes

- `TCC-Arxiv.tex:961,1573,2026`: Clause (2)(ii) of Example `\label{lollipop}` writes
  $\varphi^\uparrow \# D$ (`Filter.Meshes`). Since $D$ is dense in $S = L \setminus \{p\}$ and
  $p \in \overline{S}$, $p \in \overline{D}$, so $\mathcal{N}_p$ meshes with $D$; thus the
  literal preconvergence equals `Preconvergence.ofTopologicalSpace`
  (`lollipopLiteralPreconvergence_eq_ofTopologicalSpace`), is topological
  (`isTopological_lollipopLiteralPreconvergence`), satisfies $p \in \mathrm{adh}(S \setminus D)$
  (`basePt_mem_adherence_lollipopLiteral`), and admits sequences in $S \setminus D$ converging
  to $p$ (`exists_seq_stemSub_sdiff_denseSub_convergesNet_lollipopLiteral`). Replacing
  $\varphi^\uparrow \# D$ by $D \in \varphi^\uparrow$ (`lollipopPreconvergence`) recovers the
  intended non-topological limit space satisfying $\mathrm{adh}_\lambda(S \setminus D) = S$,
  $\mathrm{adh}_\lambda(S) = L$, and confinement of continuous paths starting on $C$.
-/

public section
noncomputable section

namespace Papers.arxiv_2412_11011

open _root_.Filter _root_.Set _root_.Topology Topology
open scoped Filter RealInnerProductSpace

/-! ### Section 1: Planar Lollipop Geometry and Concrete Standard Instance -/

/-- The Euclidean plane `ℝ²`, modeled as `EuclideanSpace ℝ (Fin 2)`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Carrier subtype `X = L ∪ C ⊆ ℝ²` of a planar lollipop formed by an affine line `L` and a
circle `Metric.sphere c r`. -/
abbrev LollipopCarrier (L : AffineSubspace ℝ Plane) (c : Plane) (r : ℝ) : Type :=
  ↥((L : Set Plane) ∪ Metric.sphere c r)

/-- Line subset `L ⊆ X` inside `LollipopCarrier L c r`. -/
def lineSub (L : AffineSubspace ℝ Plane) (c : Plane) (r : ℝ) : Set (LollipopCarrier L c r) :=
  Subtype.val ⁻¹' (L : Set Plane)
theorem lineSub_def (L : AffineSubspace ℝ Plane) (c : Plane) (r : ℝ) :
    lineSub L c r = Subtype.val ⁻¹' (L : Set Plane) := by rfl
@[simp, grind =] theorem mem_lineSub_iff {L : AffineSubspace ℝ Plane} {c : Plane} {r : ℝ}
    {x : LollipopCarrier L c r} : x ∈ lineSub L c r ↔ x.1 ∈ (L : Set Plane) := by rfl

/-- Circle subset `C ⊆ X` inside `LollipopCarrier L c r`. -/
def circleSub (L : AffineSubspace ℝ Plane) (c : Plane) (r : ℝ) : Set (LollipopCarrier L c r) :=
  Subtype.val ⁻¹' Metric.sphere c r
theorem circleSub_def (L : AffineSubspace ℝ Plane) (c : Plane) (r : ℝ) :
    circleSub L c r = Subtype.val ⁻¹' Metric.sphere c r := by rfl
@[simp, grind =] theorem mem_circleSub_iff {L : AffineSubspace ℝ Plane} {c : Plane} {r : ℝ}
    {x : LollipopCarrier L c r} : x ∈ circleSub L c r ↔ x.1 ∈ Metric.sphere c r := by rfl

/-- Stem subset `S = L \ {p} ⊆ X` inside `LollipopCarrier L c r`. -/
def stemSub (L : AffineSubspace ℝ Plane) (c : Plane) (r : ℝ) (p : Plane) :
    Set (LollipopCarrier L c r) := Subtype.val ⁻¹' ((L : Set Plane) \ {p})
theorem stemSub_def (L : AffineSubspace ℝ Plane) (c : Plane) (r : ℝ) (p : Plane) :
    stemSub L c r p = Subtype.val ⁻¹' ((L : Set Plane) \ {p}) := by rfl
@[simp, grind =] theorem mem_stemSub_iff {L : AffineSubspace ℝ Plane} {c : Plane} {r : ℝ}
    {p : Plane} {x : LollipopCarrier L c r} :
    x ∈ stemSub L c r p ↔ x.1 ∈ (L : Set Plane) ∧ x.1 ≠ p := by rfl

/-- Induced subset `D ⊆ X` inside `LollipopCarrier L c r`. -/
def denseSub (L : AffineSubspace ℝ Plane) (c : Plane) (r : ℝ) (D : Set Plane) :
    Set (LollipopCarrier L c r) := Subtype.val ⁻¹' D
theorem denseSub_def (L : AffineSubspace ℝ Plane) (c : Plane) (r : ℝ) (D : Set Plane) :
    denseSub L c r D = Subtype.val ⁻¹' D := by rfl
@[simp, grind =] theorem mem_denseSub_iff {L : AffineSubspace ℝ Plane} {c : Plane} {r : ℝ}
    {D : Set Plane} {x : LollipopCarrier L c r} : x ∈ denseSub L c r D ↔ x.1 ∈ D := by rfl

/-- Tangent intersection point `p ∈ L ∩ C` as the basepoint of `LollipopCarrier L c r`. -/
def basePt {L : AffineSubspace ℝ Plane} {c : Plane} {r : ℝ} {p : Plane}
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) : LollipopCarrier L c r :=
  ⟨p, Or.inl (Set.singleton_subset_iff.mp hLC.symm.subset).1⟩
theorem basePt_def {L : AffineSubspace ℝ Plane} {c : Plane} {r : ℝ} {p : Plane}
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) :
    basePt hLC = ⟨p, Or.inl (Set.singleton_subset_iff.mp hLC.symm.subset).1⟩ := by rfl
@[simp, grind =] theorem basePt_val {L : AffineSubspace ℝ Plane} {c : Plane} {r : ℝ} {p : Plane}
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) : (basePt hLC).1 = p := by rfl

section LollipopGeometry

variable {L : AffineSubspace ℝ Plane} {c : Plane} {r : ℝ} {p : Plane} {D : Set Plane}

theorem mem_line_of_inter_eq_singleton (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) :
    p ∈ (L : Set Plane) := (Set.singleton_subset_iff.mp hLC.symm.subset).1

theorem mem_sphere_of_inter_eq_singleton (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) :
    p ∈ Metric.sphere c r := (Set.singleton_subset_iff.mp hLC.symm.subset).2

theorem basePt_mem_lineSub (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) :
    basePt hLC ∈ lineSub L c r := mem_line_of_inter_eq_singleton hLC

theorem basePt_mem_circleSub (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) :
    basePt hLC ∈ circleSub L c r := mem_sphere_of_inter_eq_singleton hLC

theorem basePt_notMem_stemSub (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) :
    basePt hLC ∉ stemSub L c r p := by simp

theorem stemSub_subset_lineSub : stemSub L c r p ⊆ lineSub L c r := fun _ hx ↦ hx.1

theorem denseSub_subset_stemSub (hDS : D ⊆ (L : Set Plane) \ {p}) :
    denseSub L c r D ⊆ stemSub L c r p := fun _ hx ↦ hDS hx

theorem lineSub_inter_circleSub (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) :
    lineSub L c r ∩ circleSub L c r = {basePt hLC} := by
  ext x
  simp only [Set.mem_inter_iff, mem_lineSub_iff, mem_circleSub_iff, Set.mem_singleton_iff,
    Subtype.ext_iff, basePt_val]
  change x.1 ∈ (L : Set Plane) ∩ Metric.sphere c r ↔ x.1 = p; rw [hLC, Set.mem_singleton_iff]

theorem stemSub_eq_compl_circleSub (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) :
    stemSub L c r p = (circleSub L c r)ᶜ := by
  ext x; simp only [mem_stemSub_iff, Set.mem_compl_iff, mem_circleSub_iff]
  refine ⟨fun ⟨hxL, hxp⟩ hxC ↦ hxp ?_, fun hxC ↦ ⟨x.2.resolve_right hxC, fun hxp ↦ hxC ?_⟩⟩
  · have hx : x.1 ∈ (L : Set Plane) ∩ Metric.sphere c r := ⟨hxL, hxC⟩
    rwa [hLC, Set.mem_singleton_iff] at hx
  · rw [hxp]; exact mem_sphere_of_inter_eq_singleton hLC

theorem isClosed_lineSub : _root_.IsClosed (lineSub L c r) :=
  (AffineSubspace.isClosed_of_finiteDimensional L).preimage continuous_subtype_val

theorem isClosed_circleSub : _root_.IsClosed (circleSub L c r) :=
  Metric.isClosed_sphere.preimage continuous_subtype_val

private lemma add_smul_mem_line {u : Plane} (hu : u ∈ L.direction) (hp : p ∈ (L : Set Plane))
    (t : ℝ) : p + t • u ∈ (L : Set Plane) := by
  have hv : t • u +ᵥ p ∈ L :=
    AffineSubspace.vadd_mem_of_mem_direction (L.direction.smul_mem t hu) (SetLike.mem_coe.mp hp)
  rw [vadd_eq_add, add_comm] at hv; exact SetLike.mem_coe.mpr hv

private lemma exists_unit_mem_direction (hL : Module.finrank ℝ L.direction = 1) :
    ∃ u : Plane, u ∈ L.direction ∧ ‖u‖ = 1 ∧ ∀ z ∈ (L : Set Plane),
      p ∈ (L : Set Plane) → z = p + ⟪u, z - p⟫ • u := by
  obtain ⟨v, hv0, hvspan⟩ := finrank_eq_one_iff'.mp hL
  have hv0' : (v : Plane) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  let u : Plane := ‖(v : Plane)‖⁻¹ • (v : Plane)
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hv0'
  refine ⟨u, L.direction.smul_mem ‖(v : Plane)‖⁻¹ v.2, hu_norm, fun z hz hp ↦ ?_⟩
  have hsub : z - p ∈ L.direction := by
    simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hz hp
  obtain ⟨t, ht⟩ := hvspan ⟨z - p, hsub⟩
  have hzu : z - p = (t * ‖(v : Plane)‖) • u := by
    have ht' : t • (v : Plane) = z - p := congrArg Subtype.val ht
    rw [← ht', smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv0'), mul_one]
  have hinner : ⟪u, z - p⟫ = t * ‖(v : Plane)‖ := by
    rw [hzu, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
  rw [hinner, ← hzu, add_sub_cancel]

private lemma exists_stem_sdiff_in_interval (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p})
    (hDcount : D.Countable) {u : Plane} (hu_dir : u ∈ L.direction) (hu_norm : ‖u‖ = 1) {a b : ℝ}
    (hab : a < b) (h0 : (0 : ℝ) ∉ Set.Ioo a b) :
    ∃ t ∈ Set.Ioo a b, ∃ y : LollipopCarrier L c r,
      y.1 = p + t • u ∧ y ∈ stemSub L c r p \ denseSub L c r D := by
  have hp : p ∈ (L : Set Plane) := mem_line_of_inter_eq_singleton hLC
  let φ : ℝ → Plane := fun t ↦ p + t • u
  have hφ_inj : Function.Injective φ := fun t₁ t₂ h ↦ by
    have hsub : (t₁ - t₂) • u = 0 := by
      calc (t₁ - t₂) • u = (p + t₁ • u) - (p + t₂ • u) := by rw [sub_smul]; abel
        _ = 0 := sub_eq_zero.mpr h
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right
      (norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)))
  have hunc : ¬ (Set.Ioo a b).Countable := by
    rw [Cardinal.Real.Ioo_countable_iff]; exact not_le.mpr hab
  obtain ⟨t, ht_mem, ht_notD⟩ := Set.not_subset.mp
    (fun hsub : Set.Ioo a b ⊆ φ ⁻¹' D ↦ hunc ((hDcount.preimage hφ_inj).mono hsub))
  have ht0 : t ≠ 0 := fun h ↦ h0 (h ▸ ht_mem)
  have hmemL : φ t ∈ (L : Set Plane) := add_smul_mem_line hu_dir hp t
  refine ⟨t, ht_mem, ⟨φ t, Or.inl hmemL⟩, rfl, ⟨hmemL, fun hxp ↦ ht0 ?_⟩, ht_notD⟩
  have hxp' : p + t • u = p := hxp
  exact hφ_inj (by dsimp only [φ]; rw [hxp', zero_smul, add_zero])

/-- Every point of `stemSub` lies in the Euclidean closure of `stemSub \ denseSub`. -/
theorem stemSub_subset_closure_stemSub_sdiff_denseSub
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p})
    (hL : Module.finrank ℝ L.direction = 1) (hDcount : D.Countable) :
    stemSub L c r p ⊆ closure (stemSub L c r p \ denseSub L c r D) := by
  obtain ⟨u, hu_dir, hu_norm, hcoord⟩ := exists_unit_mem_direction (p := p) hL
  have hpL : p ∈ (L : Set Plane) := mem_line_of_inter_eq_singleton hLC
  intro x ⟨hxL, hxp⟩; rw [Metric.mem_closure_iff]; intro ε hε
  let t₀ : ℝ := ⟪u, x.1 - p⟫
  have hx_eq : x.1 = p + t₀ • u := hcoord x.1 hxL hpL
  have ht₀ : t₀ ≠ 0 := fun h0 ↦ hxp (by simp [hx_eq, h0])
  let δ : ℝ := min (ε / 2) (|t₀| / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (abs_pos.mpr ht₀))
  have h0_notMem : (0 : ℝ) ∉ Set.Ioo (t₀ - δ) (t₀ + δ) := fun h0 ↦ by
    have hlt : |t₀| < δ := abs_lt.mpr ⟨by linarith [h0.2], by linarith [h0.1]⟩
    linarith [min_le_right (ε / 2) (|t₀| / 2), abs_pos.mpr ht₀]
  obtain ⟨t, ht_ioo, y, hy_eq, hy_mem⟩ :=
    exists_stem_sdiff_in_interval hLC hDcount hu_dir hu_norm (by linarith) h0_notMem
  refine ⟨y, hy_mem, ?_⟩
  change dist x.1 y.1 < ε
  rw [hx_eq, hy_eq, dist_eq_norm, show (p + t₀ • u) - (p + t • u) = (t₀ - t) • u by
    rw [sub_smul]; abel, norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
  have habs : |t₀ - t| < δ := abs_lt.mpr ⟨by linarith [ht_ioo.2], by linarith [ht_ioo.1]⟩
  exact habs.trans_le ((min_le_left _ _).trans (by linarith))

/-- There exists a sequence in `stemSub \ denseSub` converging topologically to `basePt`. -/
theorem exists_seq_stemSub_sdiff_denseSub_tendsto_basePt
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p})
    (hL : Module.finrank ℝ L.direction = 1) (hDcount : D.Countable) :
    ∃ s : ℕ → LollipopCarrier L c r,
      (∀ n, s n ∈ stemSub L c r p \ denseSub L c r D) ∧
        Filter.Tendsto s Filter.atTop (𝓝 (basePt hLC)) := by
  obtain ⟨u, hu_dir, hu_norm, _⟩ := exists_unit_mem_direction (p := p) hL
  have hex : ∀ n : ℕ, ∃ y : LollipopCarrier L c r,
      y ∈ stemSub L c r p \ denseSub L c r D ∧ dist y (basePt hLC) < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨t, ht, y, hy_eq, hy_mem⟩ := exists_stem_sdiff_in_interval hLC hDcount hu_dir hu_norm
      (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) (fun h0 ↦ lt_irrefl (0 : ℝ) h0.1)
    refine ⟨y, hy_mem, ?_⟩
    change dist y.1 p < 1 / ((n : ℝ) + 1)
    rw [hy_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hu_norm, mul_one,
      abs_of_pos ht.1]
    exact ht.2
  choose s hs_mem hs_dist using hex
  exact ⟨s, hs_mem, tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hs_dist n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)⟩

/-- The tangent point `basePt` lies in the closure of `denseSub` inside `LollipopCarrier`. -/
theorem basePt_mem_closure_denseSub
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) (hL : Module.finrank ℝ L.direction = 1)
    (hDS : D ⊆ (L : Set Plane) \ {p}) (hDdense : (L : Set Plane) \ {p} ⊆ closure D) :
    basePt hLC ∈ closure (denseSub L c r D) := by
  obtain ⟨u, hu_dir, hu_norm, _⟩ := exists_unit_mem_direction (p := p) hL
  have hpL : p ∈ (L : Set Plane) := mem_line_of_inter_eq_singleton hLC
  rw [Metric.mem_closure_iff]; intro ε hε
  let z : Plane := p + (ε / 2) • u
  have hz_stem : z ∈ (L : Set Plane) \ {p} := by
    refine ⟨add_smul_mem_line hu_dir hpL (ε / 2), fun hzp ↦ ?_⟩
    have hnorm : ‖z - p‖ = 0 := by rw [hzp, sub_self, norm_zero]
    rw [show z - p = (ε / 2) • u by simp [z], norm_smul, Real.norm_eq_abs, hu_norm, mul_one,
      abs_of_pos (half_pos hε)] at hnorm; linarith
  obtain ⟨w, hwD, hwdist⟩ := Metric.mem_closure_iff.mp (hDdense hz_stem) (ε / 2) (half_pos hε)
  refine ⟨⟨w, Or.inl (hDS hwD).1⟩, hwD, ?_⟩
  change dist p w < ε
  have hpz : dist p z = ε / 2 := by
    rw [dist_comm, dist_eq_norm, show z - p = (ε / 2) • u by simp [z], norm_smul,
      Real.norm_eq_abs, hu_norm, mul_one, abs_of_pos (half_pos hε)]
  linarith [dist_triangle p z w]

end LollipopGeometry

/-- Tangent basepoint `(1, 0)` of the standard unit-circle lollipop in `Plane`. -/
def stdBasePt : Plane := !₂[(1 : ℝ), 0]
theorem stdBasePt_def : stdBasePt = !₂[(1 : ℝ), 0] := by rfl

/-- Vertical tangent affine line `x = 1` through `(1, 0)` in `Plane`. -/
def stdTangentLine : AffineSubspace ℝ Plane := AffineSubspace.mk' stdBasePt (ℝ ∙ !₂[(0 : ℝ), 1])
theorem stdTangentLine_def :
    stdTangentLine = AffineSubspace.mk' stdBasePt (ℝ ∙ !₂[(0 : ℝ), 1]) := by rfl

/-- Countable dense subset `{(1, q) | q ∈ ℚ, q ≠ 0}` of the standard lollipop stem. -/
def stdDenseStem : Set Plane := Set.range (fun q : {q : ℚ // q ≠ 0} ↦ !₂[(1 : ℝ), (q.1 : ℝ)])
theorem stdDenseStem_def :
    stdDenseStem = Set.range (fun q : {q : ℚ // q ≠ 0} ↦ !₂[(1 : ℝ), (q.1 : ℝ)]) := by rfl

/-- The vertical tangent line `stdTangentLine` has direction of dimension `1`. -/
theorem finrank_stdTangentLine_direction : Module.finrank ℝ stdTangentLine.direction = 1 := by
  rw [stdTangentLine_def, AffineSubspace.direction_mk']
  refine finrank_span_singleton fun h0 ↦ ?_
  have h1 : (!₂[(0 : ℝ), 1] : Plane) 1 = 0 := by rw [h0]; rfl
  norm_num at h1

/-- `stdTangentLine` meets the unit circle `Metric.sphere 0 1` solely at `stdBasePt`. -/
theorem stdTangentLine_inter_sphere :
    (stdTangentLine : Set Plane) ∩ Metric.sphere (0 : Plane) 1 = {stdBasePt} := by
  ext x; simp only [Set.mem_inter_iff, SetLike.mem_coe, Metric.mem_sphere, dist_zero_right,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hxL, hnorm⟩
    rw [stdTangentLine_def, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
      at hxL
    obtain ⟨t, ht⟩ := hxL
    have hx0 : x 0 = 1 := by
      have h := congr_arg (fun v : Plane ↦ v 0) ht; simp [stdBasePt_def] at h; linarith
    have hx1 : x 1 = t := by
      have h := congr_arg (fun v : Plane ↦ v 1) ht; simp [stdBasePt_def] at h; linarith
    have hsq : ‖x‖ ^ 2 = 1 := by rw [hnorm, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    simp only [Real.norm_eq_abs, sq_abs, hx0, hx1] at hsq
    have ht0 : t = 0 := by nlinarith
    ext i; fin_cases i <;> simp [stdBasePt_def, hx0, hx1, ht0]
  · rintro rfl
    refine ⟨by rw [stdTangentLine_def]; exact AffineSubspace.self_mem_mk' _ _, ?_⟩
    have hsq : ‖stdBasePt‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [stdBasePt_def]
    nlinarith [norm_nonneg stdBasePt]

/-- `stdDenseStem` lies inside the punctured tangent line `stdTangentLine \ {stdBasePt}`. -/
theorem stdDenseStem_subset : stdDenseStem ⊆ (stdTangentLine : Set Plane) \ {stdBasePt} := by
  rintro x ⟨q, rfl⟩; refine ⟨SetLike.mem_coe.mpr ?_, fun h ↦ ?_⟩
  · rw [stdTangentLine_def, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
    exact ⟨(q.1 : ℝ), by ext i; fin_cases i <;> simp [stdBasePt_def]⟩
  · have h1 := congr_arg (fun v : Plane ↦ v 1) h
    simp only [stdBasePt_def, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    exact q.2 (Rat.cast_eq_zero.mp h1)

/-- `stdDenseStem` is countable. -/
theorem countable_stdDenseStem : stdDenseStem.Countable := Set.countable_range _

/-- `stdDenseStem` is dense in the stem `stdTangentLine \ {stdBasePt}`. -/
theorem stdStem_subset_closure_stdDenseStem :
    (stdTangentLine : Set Plane) \ {stdBasePt} ⊆ closure stdDenseStem := by
  rintro x ⟨hxL, hxp⟩
  have hxL' : x ∈ stdTangentLine := SetLike.mem_coe.mp hxL
  rw [stdTangentLine_def, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
    at hxL'
  obtain ⟨t, ht⟩ := hxL'
  have hx0 : x 0 = 1 := by
    have h := congr_arg (fun v : Plane ↦ v 0) ht; simp [stdBasePt_def] at h; linarith
  have hx1 : x 1 = t := by
    have h := congr_arg (fun v : Plane ↦ v 1) ht; simp [stdBasePt_def] at h; linarith
  have ht0 : t ≠ 0 := fun h0 ↦
    hxp (by ext i; fin_cases i <;> simp [stdBasePt_def, hx0, hx1, h0])
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast t
    (min (ε / 2) (|t| / 2)) (lt_min (half_pos hε) (half_pos (abs_pos.mpr ht0)))
  have hq0 : q ≠ 0 := fun h0 ↦ by
    rw [h0, Rat.cast_zero, Real.dist_0_eq_abs] at hq
    linarith [min_le_right (ε / 2) (|t| / 2), abs_pos.mpr ht0]
  refine ⟨!₂[(1 : ℝ), (q : ℝ)], ⟨⟨q, hq0⟩, rfl⟩, ?_⟩
  have hdist_sq : dist x !₂[(1 : ℝ), (q : ℝ)] ^ 2 = (t - (q : ℝ)) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [Real.dist_eq, sq_abs, hx0, hx1]
  have habs : dist x !₂[(1 : ℝ), (q : ℝ)] = |t - (q : ℝ)| := by
    have h1 := congr_arg Real.sqrt hdist_sq
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq_eq_abs] at h1
  rw [habs, ← Real.dist_eq]
  exact hq.trans_le ((min_le_left _ _).trans (by linarith))

/-! ### Section 2: Literal Meshing Preconvergence and Counterexamples -/

/-- Preconvergence on `LollipopCarrier L c r` defined using literal filter meshing
`Filter.Meshes G.1 (denseSub L c r D)` at `basePt`. -/
def lollipopLiteralPreconvergence
    (L : AffineSubspace ℝ Plane) (c : Plane) (r : ℝ) (p : Plane) (D : Set Plane)
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) :
    Preconvergence (LollipopCarrier L c r) where
  lim F _ := {x | (x ≠ basePt hLC → F ≤ 𝓝 x) ∧
    (x = basePt hLC → ∃ s : Finset {G : Filter (LollipopCarrier L c r) // G.NeBot},
      s.Nonempty ∧ (∀ G ∈ s, G.1 ≤ 𝓝 (basePt hLC) ∧
        (circleSub L c r ∈ G.1 ∨ Filter.Meshes G.1 (denseSub L c r D))) ∧
      F ≤ s.sup Subtype.val)}

theorem lollipopLiteralPreconvergence_def
    (L : AffineSubspace ℝ Plane) (c : Plane) (r : ℝ) (p : Plane) (D : Set Plane)
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) :
    lollipopLiteralPreconvergence L c r p D hLC =
      { lim := fun F _ ↦ {x | (x ≠ basePt hLC → F ≤ 𝓝 x) ∧
          (x = basePt hLC → ∃ s : Finset {G : Filter (LollipopCarrier L c r) // G.NeBot},
            s.Nonempty ∧ (∀ G ∈ s, G.1 ≤ 𝓝 (basePt hLC) ∧
              (circleSub L c r ∈ G.1 ∨ Filter.Meshes G.1 (denseSub L c r D))) ∧
            F ≤ s.sup Subtype.val)} } := by rfl

section LiteralDiscrepancy

variable {L : AffineSubspace ℝ Plane} {c : Plane} {r : ℝ} {p : Plane} {D : Set Plane}

theorem convergesFilter_lollipopLiteralPreconvergence_of_ne
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p})
    {F : Filter (LollipopCarrier L c r)} [F.NeBot] {x : LollipopCarrier L c r}
    (hx : x ≠ basePt hLC) :
    (lollipopLiteralPreconvergence L c r p D hLC).ConvergesFilter F x ↔ F ≤ 𝓝 x := by
  simp [Preconvergence.convergesFilter_iff, lollipopLiteralPreconvergence_def, hx]

theorem convergesFilter_lollipopLiteralPreconvergence_basePt
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p})
    (F : Filter (LollipopCarrier L c r)) [F.NeBot] :
    (lollipopLiteralPreconvergence L c r p D hLC).ConvergesFilter F (basePt hLC) ↔
      ∃ s : Finset {G : Filter (LollipopCarrier L c r) // G.NeBot},
        s.Nonempty ∧ (∀ G ∈ s, G.1 ≤ 𝓝 (basePt hLC) ∧
          (circleSub L c r ∈ G.1 ∨ Filter.Meshes G.1 (denseSub L c r D))) ∧
        F ≤ s.sup Subtype.val := by
  simp [Preconvergence.convergesFilter_iff, lollipopLiteralPreconvergence_def]

/-- Because `basePt ∈ closure denseSub`, `𝓝 basePt` meshes with `denseSub`, collapsing
`lollipopLiteralPreconvergence` to `Preconvergence.ofTopologicalSpace`. -/
theorem lollipopLiteralPreconvergence_eq_ofTopologicalSpace
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) (hL : Module.finrank ℝ L.direction = 1)
    (hDS : D ⊆ (L : Set Plane) \ {p}) (hDdense : (L : Set Plane) \ {p} ⊆ closure D) :
    lollipopLiteralPreconvergence L c r p D hLC =
      Preconvergence.ofTopologicalSpace (LollipopCarrier L c r) := by
  refine Preconvergence.ext_convergesFilter fun F _ x ↦ ?_
  rw [Preconvergence.convergesFilter_ofTopologicalSpace_iff]
  by_cases hx : x = basePt hLC
  · subst hx; rw [convergesFilter_lollipopLiteralPreconvergence_basePt]
    refine ⟨fun ⟨s, _, hGs, hFs⟩ ↦ hFs.trans (Finset.sup_le fun G hG ↦ (hGs G hG).1),
      fun hF ↦ ?_⟩
    have hmesh : Filter.Meshes (𝓝 (basePt hLC)) (denseSub L c r D) :=
      Topology.mem_closure_iff_nhds_meshes.mp (basePt_mem_closure_denseSub hLC hL hDS hDdense)
    let G₀ : {G : Filter (LollipopCarrier L c r) // G.NeBot} := ⟨𝓝 (basePt hLC), inferInstance⟩
    exact ⟨{G₀}, Finset.singleton_nonempty G₀, by simp [G₀, hmesh], by simp [G₀, hF]⟩
  · exact convergesFilter_lollipopLiteralPreconvergence_of_ne hLC hx

/-- Under literal meshing, `lollipopLiteralPreconvergence` is induced by a topology. -/
theorem isTopological_lollipopLiteralPreconvergence
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) (hL : Module.finrank ℝ L.direction = 1)
    (hDS : D ⊆ (L : Set Plane) \ {p}) (hDdense : (L : Set Plane) \ {p} ⊆ closure D) :
    (lollipopLiteralPreconvergence L c r p D hLC).IsTopological := by
  rw [lollipopLiteralPreconvergence_eq_ofTopologicalSpace hLC hL hDS hDdense]
  exact Preconvergence.isTopological_ofTopologicalSpace _

/-- Under literal meshing, there exists a sequence in `stemSub \ denseSub` converging to
`basePt` in `lollipopLiteralPreconvergence`. -/
theorem exists_seq_stemSub_sdiff_denseSub_convergesNet_lollipopLiteral
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) (hL : Module.finrank ℝ L.direction = 1)
    (hDS : D ⊆ (L : Set Plane) \ {p}) (hDcount : D.Countable)
    (hDdense : (L : Set Plane) \ {p} ⊆ closure D) :
    ∃ s : ℕ → LollipopCarrier L c r, (∀ n, s n ∈ stemSub L c r p \ denseSub L c r D) ∧
      (lollipopLiteralPreconvergence L c r p D hLC).ConvergesNet s (basePt hLC) := by
  obtain ⟨s, hs_mem, hs_lim⟩ := exists_seq_stemSub_sdiff_denseSub_tendsto_basePt hLC hL hDcount
  rw [lollipopLiteralPreconvergence_eq_ofTopologicalSpace hLC hL hDS hDdense]
  exact ⟨s, hs_mem,
    (Preconvergence.convergesNet_ofTopologicalSpace_iff s (basePt hLC)).mpr hs_lim⟩

/-- Under literal meshing, `basePt` belongs to `adherence (stemSub \ denseSub)`. -/
theorem basePt_mem_adherence_lollipopLiteral
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) (hL : Module.finrank ℝ L.direction = 1)
    (hDS : D ⊆ (L : Set Plane) \ {p}) (hDcount : D.Countable)
    (hDdense : (L : Set Plane) \ {p} ⊆ closure D) :
    basePt hLC ∈ (lollipopLiteralPreconvergence L c r p D hLC).adherence
      (stemSub L c r p \ denseSub L c r D) := by
  obtain ⟨s, hs_mem, hs_conv⟩ :=
    exists_seq_stemSub_sdiff_denseSub_convergesNet_lollipopLiteral hLC hL hDS hDcount hDdense
  refine ⟨inducedNetFilter s, inferInstance, fun A hA ↦ ?_, hs_conv⟩
  obtain ⟨N, hN⟩ := mem_inducedNetFilter_iff.mp hA; exact ⟨s N, hN N le_rfl, hs_mem N⟩

theorem adherence_stemSub_sdiff_denseSub_lollipopLiteral_ne
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) (hL : Module.finrank ℝ L.direction = 1)
    (hDS : D ⊆ (L : Set Plane) \ {p}) (hDcount : D.Countable)
    (hDdense : (L : Set Plane) \ {p} ⊆ closure D) :
    (lollipopLiteralPreconvergence L c r p D hLC).adherence
      (stemSub L c r p \ denseSub L c r D) ≠ stemSub L c r p := by
  intro heq
  have hmem := basePt_mem_adherence_lollipopLiteral hLC hL hDS hDcount hDdense
  rw [heq] at hmem; exact basePt_notMem_stemSub hLC hmem

end LiteralDiscrepancy

/-! ### Section 3: Repaired Lollipop Limit Space, `LollipopSpace`, and `StdLollipop` -/

private lemma mem_finset_sup_filter {X α : Type*} (s : Finset α) (f : α → Filter X)
    (A : Set X) : A ∈ s.sup f ↔ ∀ a ∈ s, A ∈ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t _ ih => rw [Finset.sup_insert, Filter.mem_sup, ih, Finset.forall_mem_insert]

/-- The repaired lollipop limit preconvergence `λ` on `LollipopCarrier L c r`, requiring
`circleSub ∈ G.1 ∨ denseSub ∈ G.1` on the mixing components at `basePt`. -/
def lollipopPreconvergence
    (L : AffineSubspace ℝ Plane) (c : Plane) (r : ℝ) (p : Plane) (D : Set Plane)
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) :
    Preconvergence (LollipopCarrier L c r) where
  lim F _ := {x | (x ≠ basePt hLC → F ≤ 𝓝 x) ∧
    (x = basePt hLC → ∃ s : Finset {G : Filter (LollipopCarrier L c r) // G.NeBot},
      s.Nonempty ∧ (∀ G ∈ s, G.1 ≤ 𝓝 (basePt hLC) ∧
        (circleSub L c r ∈ G.1 ∨ denseSub L c r D ∈ G.1)) ∧ F ≤ s.sup Subtype.val)}

theorem lollipopPreconvergence_def
    (L : AffineSubspace ℝ Plane) (c : Plane) (r : ℝ) (p : Plane) (D : Set Plane)
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) :
    lollipopPreconvergence L c r p D hLC =
      { lim := fun F _ ↦ {x | (x ≠ basePt hLC → F ≤ 𝓝 x) ∧
          (x = basePt hLC → ∃ s : Finset {G : Filter (LollipopCarrier L c r) // G.NeBot},
            s.Nonempty ∧ (∀ G ∈ s, G.1 ≤ 𝓝 (basePt hLC) ∧
              (circleSub L c r ∈ G.1 ∨ denseSub L c r D ∈ G.1)) ∧
            F ≤ s.sup Subtype.val)} } := by rfl

section RepairedLollipop

variable {L : AffineSubspace ℝ Plane} {c : Plane} {r : ℝ} {p : Plane} {D : Set Plane}

/-- Closed-form filter characterization of `lollipopPreconvergence`: `F →_λ x` iff `F ≤ 𝓝 x`
and, when `x = basePt`, `circleSub ∪ denseSub ∈ F`. -/
@[simp, grind =] theorem convergesFilter_lollipopPreconvergence_iff
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p})
    (F : Filter (LollipopCarrier L c r)) [hF : F.NeBot] (x : LollipopCarrier L c r) :
    (lollipopPreconvergence L c r p D hLC).ConvergesFilter F x ↔
      F ≤ 𝓝 x ∧ (x = basePt hLC → circleSub L c r ∪ denseSub L c r D ∈ F) := by
  classical
  rw [Preconvergence.convergesFilter_iff, lollipopPreconvergence_def]
  change ((x ≠ basePt hLC → F ≤ 𝓝 x) ∧ _) ↔ _
  by_cases hx : x = basePt hLC
  · subst hx; constructor
    · rintro ⟨_, hbase⟩; obtain ⟨s, _, hGs, hFs⟩ := hbase rfl
      refine ⟨hFs.trans (Finset.sup_le fun G hG ↦ (hGs G hG).1), fun _ ↦ hFs ?_⟩
      rw [mem_finset_sup_filter]; intro G hG
      exact (hGs G hG).2.elim (fun hC ↦ Filter.mem_of_superset hC subset_union_left)
        (fun hD ↦ Filter.mem_of_superset hD subset_union_right)
    · rintro ⟨hFnhds, hunion'⟩
      have hunion : circleSub L c r ∪ denseSub L c r D ∈ F := hunion' rfl
      refine ⟨fun hne ↦ False.elim (hne rfl), fun _ ↦ ?_⟩
      let G₁ : Filter (LollipopCarrier L c r) := F ⊓ 𝓟 (circleSub L c r)
      let G₂ : Filter (LollipopCarrier L c r) := F ⊓ 𝓟 (denseSub L c r D)
      have hsup : G₁ ⊔ G₂ = F := by
        ext A; simp only [G₁, G₂, Filter.mem_sup, Filter.mem_inf_principal]
        refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun hA ↦
          ⟨Filter.mem_of_superset hA fun _ hx _ ↦ hx,
            Filter.mem_of_superset hA fun _ hx _ ↦ hx⟩⟩
        refine Filter.mem_of_superset (Filter.inter_mem hunion (Filter.inter_mem h₁ h₂)) ?_
        rintro z ⟨hzCD, hz₁, hz₂⟩; exact hzCD.elim (fun h ↦ hz₁ h) (fun h ↦ hz₂ h)
      have hG₁C : circleSub L c r ∈ G₁ := Filter.mem_inf_of_right (Filter.mem_principal_self _)
      have hG₂D : denseSub L c r D ∈ G₂ := Filter.mem_inf_of_right (Filter.mem_principal_self _)
      rcases eq_or_neBot G₁ with hG₁_bot | hG₁_nb
      · have hG₂_eq : G₂ = F := by simpa [hG₁_bot] using hsup
        let g₂ : {G : Filter (LollipopCarrier L c r) // G.NeBot} := ⟨G₂, hG₂_eq ▸ hF⟩
        refine ⟨{g₂}, Finset.singleton_nonempty g₂, ?_, by simp [g₂, hG₂_eq]⟩
        simp only [Finset.mem_singleton, forall_eq]
        exact ⟨inf_le_left.trans hFnhds, Or.inr hG₂D⟩
      · rcases eq_or_neBot G₂ with hG₂_bot | hG₂_nb
        · have hG₁_eq : G₁ = F := by simpa [hG₂_bot] using hsup
          let g₁ : {G : Filter (LollipopCarrier L c r) // G.NeBot} := ⟨G₁, hG₁_nb⟩
          refine ⟨{g₁}, Finset.singleton_nonempty g₁, ?_, by simp [g₁, hG₁_eq]⟩
          simp only [Finset.mem_singleton, forall_eq]
          exact ⟨inf_le_left.trans hFnhds, Or.inl hG₁C⟩
        · let g₁ : {G : Filter (LollipopCarrier L c r) // G.NeBot} := ⟨G₁, hG₁_nb⟩
          let g₂ : {G : Filter (LollipopCarrier L c r) // G.NeBot} := ⟨G₂, hG₂_nb⟩
          refine ⟨{g₁, g₂}, by simp, ?_, by simp [g₁, g₂, hsup]⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
          exact ⟨⟨inf_le_left.trans hFnhds, Or.inl hG₁C⟩,
            ⟨inf_le_left.trans hFnhds, Or.inr hG₂D⟩⟩
  · simp [hx]

@[simp, grind =] theorem convergesNet_lollipopPreconvergence_iff
    {D' : Type*} [Preorder D'] [IsDirected D' (· ≤ ·)] [Nonempty D']
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p})
    (φ : D' → LollipopCarrier L c r) (x : LollipopCarrier L c r) :
    (lollipopPreconvergence L c r p D hLC).ConvergesNet φ x ↔
      Filter.Tendsto φ Filter.atTop (𝓝 x) ∧
        (x = basePt hLC → circleSub L c r ∪ denseSub L c r D ∈ inducedNetFilter φ) := by
  rw [Preconvergence.convergesNet_iff, convergesFilter_lollipopPreconvergence_iff]; rfl

/-- Three-clause finite-mixing subnet characterization of net convergence at `basePt` in
`lollipopPreconvergence`. -/
theorem convergesNet_lollipopPreconvergence_iff_three_clauses
    {D' : Type*} [Preorder D'] [IsDirected D' (· ≤ ·)] [Nonempty D']
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) (φ : D' → LollipopCarrier L c r) :
    (lollipopPreconvergence L c r p D hLC).ConvergesNet φ (basePt hLC) ↔
      ∃ (n : ℕ) (ψ : Fin (n + 1) → Net (LollipopCarrier L c r)),
        (∀ i, Filter.Tendsto (ψ i).toFun Filter.atTop (𝓝 (basePt hLC)) ∧
          (circleSub L c r ∈ (ψ i).inducedFilter ∨ denseSub L c r D ∈ (ψ i).inducedFilter)) ∧
        (⋂ i, (ψ i).inducedFilter.sets) ⊆ (inducedNetFilter φ).sets := by
  classical
  rw [Preconvergence.convergesNet_iff, Preconvergence.convergesFilter_iff,
    lollipopPreconvergence_def]
  change ((basePt hLC ≠ basePt hLC → _) ∧ _) ↔ _
  constructor
  · rintro ⟨_, hbase⟩; obtain ⟨s, hs, hGs, hFs⟩ := hbase rfl
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hs).ne'
    let e : Fin (n + 1) ≃ ↥s := (finCongr hn.symm).trans s.equivFin.symm
    let ψ : Fin (n + 1) → Net (LollipopCarrier L c r) :=
      fun i ↦ @Net.ofFilter _ (e i).1.1 (e i).1.2
    refine ⟨n, ψ, fun i ↦ ?_, fun A hA ↦ hFs ((mem_finset_sup_filter s Subtype.val A).mpr
      fun G hG ↦ ?_)⟩
    · have hGi := hGs (e i).1 (e i).2
      have hfilt : (ψ i).inducedFilter = (e i).1.1 :=
        @Net.inducedFilter_ofFilter _ (e i).1.1 (e i).1.2
      change (ψ i).inducedFilter ≤ 𝓝 (basePt hLC) ∧ _; rwa [hfilt]
    · have hi := Set.mem_iInter.mp hA (e.symm ⟨G, hG⟩)
      have heq : (e (e.symm ⟨G, hG⟩)).1 = G := congrArg Subtype.val (e.apply_symm_apply ⟨G, hG⟩)
      have hψeq : (ψ (e.symm ⟨G, hG⟩)).inducedFilter = G.1 := by
        dsimp only [ψ]
        rw [@Net.inducedFilter_ofFilter _ (e (e.symm ⟨G, hG⟩)).1.1 (e (e.symm ⟨G, hG⟩)).1.2,
          heq]
      rwa [hψeq] at hi
  · rintro ⟨n, ψ, hψ, hsub⟩
    refine ⟨fun hne ↦ False.elim (hne rfl), fun _ ↦ ?_⟩
    let s := Finset.univ.image (fun i : Fin (n + 1) ↦
      (⟨(ψ i).inducedFilter, inferInstance⟩ : {G : Filter (LollipopCarrier L c r) // G.NeBot}))
    refine ⟨s, ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩,
      Finset.forall_mem_image.mpr fun i _ ↦ hψ i, fun A hA ↦ hsub ?_⟩
    rw [mem_finset_sup_filter] at hA
    exact Set.mem_iInter.mpr fun i ↦ hA _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- `lollipopPreconvergence` is finer than the Euclidean subspace topology on
`LollipopCarrier`. -/
theorem ofTopologicalSpace_le_lollipopPreconvergence
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) :
    Preconvergence.ofTopologicalSpace (LollipopCarrier L c r) ≤
      lollipopPreconvergence L c r p D hLC :=
  Preconvergence.le_iff_convergesFilter.mpr fun F _ x hFx ↦
    ((convergesFilter_lollipopPreconvergence_iff hLC F x).mp hFx).1

/-- `lollipopPreconvergence` is centered, isotone, and stable (`IsLimit`). -/
theorem isLimit_lollipopPreconvergence (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) :
    (lollipopPreconvergence L c r p D hLC).IsLimit := by
  rw [Preconvergence.isLimit_iff_filter]
  refine ⟨fun x ↦ ?_, fun _ _ _ _ _ hGF hFx ↦ ?_, fun _ _ _ _ _ hFx hGx ↦ ?_⟩
  · rw [convergesFilter_lollipopPreconvergence_iff]
    exact ⟨pure_le_nhds x, fun hx ↦ hx ▸ mem_pure.mpr (Or.inl (basePt_mem_circleSub hLC))⟩
  · rw [convergesFilter_lollipopPreconvergence_iff] at hFx ⊢
    exact ⟨hGF.trans hFx.1, fun hx ↦ hGF (hFx.2 hx)⟩
  · rw [convergesFilter_lollipopPreconvergence_iff] at hFx hGx ⊢
    exact ⟨sup_le hFx.1 hGx.1, fun hx ↦ Filter.mem_sup.mpr ⟨hFx.2 hx, hGx.2 hx⟩⟩

end RepairedLollipop

/-- Typeclass carrier wrapping `LollipopCarrier L c r` with the limit-space structure induced by
`lollipopPreconvergence L c r p D hLC`. -/
@[ext]
structure LollipopSpace
    (L : AffineSubspace ℝ Plane) (c : Plane) (r : ℝ) (p : Plane) (D : Set Plane)
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) where
  /-- Underlying point of `LollipopCarrier L c r`. -/
  val : LollipopCarrier L c r

namespace LollipopSpace

variable (L : AffineSubspace ℝ Plane) (c : Plane) (r : ℝ) (p : Plane) (D : Set Plane)
  (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p})

/-- Canonical bijection between `LollipopSpace` and `LollipopCarrier`. -/
def equiv : LollipopSpace L c r p D hLC ≃ LollipopCarrier L c r where
  toFun x := x.val
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
theorem equiv_def : equiv L c r p D hLC =
    { toFun := fun x ↦ x.val, invFun := fun x ↦ ⟨x⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } := by rfl
@[simp] theorem equiv_apply (x : LollipopSpace L c r p D hLC) :
    equiv L c r p D hLC x = x.val := by rfl
@[simp] theorem equiv_symm_apply_val (x : LollipopCarrier L c r) :
    ((equiv L c r p D hLC).symm x).val = x := by rfl

/-- Basepoint `p` in `LollipopSpace`. -/
def basePt : LollipopSpace L c r p D hLC := ⟨Papers.arxiv_2412_11011.basePt hLC⟩
theorem basePt_def : basePt L c r p D hLC = ⟨Papers.arxiv_2412_11011.basePt hLC⟩ := by rfl
@[simp] theorem basePt_val :
    (basePt L c r p D hLC).val = Papers.arxiv_2412_11011.basePt hLC := by rfl

/-- Line subset `L` inside `LollipopSpace`. -/
def lineSub : Set (LollipopSpace L c r p D hLC) :=
  LollipopSpace.val ⁻¹' Papers.arxiv_2412_11011.lineSub L c r
theorem lineSub_def : lineSub L c r p D hLC =
    LollipopSpace.val ⁻¹' Papers.arxiv_2412_11011.lineSub L c r := by rfl
@[simp] theorem mem_lineSub_iff {x : LollipopSpace L c r p D hLC} :
    x ∈ lineSub L c r p D hLC ↔ x.val ∈ Papers.arxiv_2412_11011.lineSub L c r := by rfl

/-- Circle subset `C` inside `LollipopSpace`. -/
def circleSub : Set (LollipopSpace L c r p D hLC) :=
  LollipopSpace.val ⁻¹' Papers.arxiv_2412_11011.circleSub L c r
theorem circleSub_def : circleSub L c r p D hLC =
    LollipopSpace.val ⁻¹' Papers.arxiv_2412_11011.circleSub L c r := by rfl
@[simp] theorem mem_circleSub_iff {x : LollipopSpace L c r p D hLC} :
    x ∈ circleSub L c r p D hLC ↔ x.val ∈ Papers.arxiv_2412_11011.circleSub L c r := by rfl
theorem basePt_mem_circleSub : basePt L c r p D hLC ∈ circleSub L c r p D hLC :=
  Papers.arxiv_2412_11011.basePt_mem_circleSub hLC

/-- Stem subset `S = L \ {p}` inside `LollipopSpace`. -/
def stemSub : Set (LollipopSpace L c r p D hLC) :=
  LollipopSpace.val ⁻¹' Papers.arxiv_2412_11011.stemSub L c r p
theorem stemSub_def : stemSub L c r p D hLC =
    LollipopSpace.val ⁻¹' Papers.arxiv_2412_11011.stemSub L c r p := by rfl
@[simp] theorem mem_stemSub_iff {x : LollipopSpace L c r p D hLC} :
    x ∈ stemSub L c r p D hLC ↔ x.val ∈ Papers.arxiv_2412_11011.stemSub L c r p := by rfl

/-- Dense countable stem subset `D` inside `LollipopSpace`. -/
def denseSub : Set (LollipopSpace L c r p D hLC) :=
  LollipopSpace.val ⁻¹' Papers.arxiv_2412_11011.denseSub L c r D
theorem denseSub_def : denseSub L c r p D hLC =
    LollipopSpace.val ⁻¹' Papers.arxiv_2412_11011.denseSub L c r D := by rfl
@[simp] theorem mem_denseSub_iff {x : LollipopSpace L c r p D hLC} :
    x ∈ denseSub L c r p D hLC ↔ x.val ∈ Papers.arxiv_2412_11011.denseSub L c r D := by rfl

/-- Canonical `ConvergenceSpace` instance on `LollipopSpace` via `toConvergenceSpace`. -/
instance instConvergenceSpace : ConvergenceSpace (LollipopSpace L c r p D hLC) :=
  ((lollipopPreconvergence L c r p D hLC).comap LollipopSpace.val).toConvergenceSpace
    ((isLimit_lollipopPreconvergence hLC).comap LollipopSpace.val)

theorem ofConvergenceSpace_eq :
    Preconvergence.ofConvergenceSpace (LollipopSpace L c r p D hLC) =
      (lollipopPreconvergence L c r p D hLC).comap LollipopSpace.val :=
  Preconvergence.ofConvergenceSpace_toConvergenceSpace _

theorem converges_of_neBot_iff (F : Filter (LollipopSpace L c r p D hLC)) [F.NeBot]
    (x : LollipopSpace L c r p D hLC) :
    ConvergenceSpace.Converges F x ↔
      Filter.map LollipopSpace.val F ≤ 𝓝 x.val ∧
        (x = basePt L c r p D hLC →
          Papers.arxiv_2412_11011.circleSub L c r ∪
            Papers.arxiv_2412_11011.denseSub L c r D ∈ Filter.map LollipopSpace.val F) := by
  rw [instConvergenceSpace, Preconvergence.converges_toConvergenceSpace_of_neBot_iff,
    Preconvergence.convergesFilter_comap_iff, convergesFilter_lollipopPreconvergence_iff,
    LollipopSpace.ext_iff, basePt_val]

/-- Forgetful projection `LollipopSpace.val` to Euclidean `LollipopCarrier` is continuous. -/
theorem isContinuous_val :
    @ConvergenceSpace.IsContinuous (LollipopSpace L c r p D hLC) (LollipopCarrier L c r) _
      (ConvergenceSpace.ofTopologicalSpace (LollipopCarrier L c r)) LollipopSpace.val := by
  rw [@ConvergenceSpace.isContinuous_iff _ _ _
    (ConvergenceSpace.ofTopologicalSpace (LollipopCarrier L c r))]
  intro F x hFx
  rcases eq_or_neBot F with rfl | hF
  · simp
  · exact ((converges_of_neBot_iff L c r p D hLC F x).mp hFx).1

end LollipopSpace

/-- Concrete intended-domain lollipop limit space on `stdTangentLine ∪ Metric.sphere 0 1`. -/
abbrev StdLollipop : Type :=
  LollipopSpace stdTangentLine 0 1 stdBasePt stdDenseStem stdTangentLine_inter_sphere

/-! ### Section 4: Adherence Non-Idempotence and Non-Topologicality -/

namespace Preconvergence

/-- In any topological preconvergence space, the adherence operator is idempotent. -/
theorem IsTopological.adherence_idem {Y : Type*} {M : Preconvergence Y} (hM : M.IsTopological)
    (A : Set Y) : M.adherence (M.adherence A) = M.adherence A := by
  obtain ⟨τ, rfl⟩ := isTopological_iff.mp hM
  simp only [adherence_ofTopologicalSpace, closure_closure]

end Preconvergence

section AdherenceAndNonTopologicality

variable {L : AffineSubspace ℝ Plane} {c : Plane} {r : ℝ} {p : Plane} {D : Set Plane}

/-- In `lollipopPreconvergence`, `adherence (stemSub \ denseSub) = stemSub`. -/
theorem adherence_stemSub_sdiff_denseSub
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p})
    (hL : Module.finrank ℝ L.direction = 1) (hDcount : D.Countable) :
    (lollipopPreconvergence L c r p D hLC).adherence
      (stemSub L c r p \ denseSub L c r D) = stemSub L c r p := by
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨F, hF, hmesh, hFx⟩; let _ := hF
    rw [convergesFilter_lollipopPreconvergence_iff] at hFx
    by_contra hxS
    have hxC : x ∈ circleSub L c r := by
      rw [stemSub_eq_compl_circleSub hLC, Set.mem_compl_iff, not_not] at hxS; exact hxS
    by_cases hxb : x = basePt hLC
    · obtain ⟨z, hzCD, hzSD⟩ := hmesh (hFx.2 hxb)
      rcases hzCD with hzC | hzD
      · have hzS := hzSD.1; rw [stemSub_eq_compl_circleSub hLC] at hzS; exact hzS hzC
      · exact hzSD.2 hzD
    · have hxnotL : x ∉ lineSub L c r := fun hxL ↦
        hxb (Set.mem_singleton_iff.mp (by rw [← lineSub_inter_circleSub hLC]; exact ⟨hxL, hxC⟩))
      obtain ⟨z, hznotL, hzSD⟩ := hmesh (hFx.1 (isClosed_lineSub.isOpen_compl.mem_nhds hxnotL))
      exact hznotL (stemSub_subset_lineSub hzSD.1)
  · intro x hxS
    have hxb : x ≠ basePt hLC := fun h ↦ basePt_notMem_stemSub hLC (h ▸ hxS)
    have hcl := stemSub_subset_closure_stemSub_sdiff_denseSub hLC hL hDcount hxS
    refine ⟨𝓝 x, inferInstance, Topology.mem_closure_iff_nhds_meshes.mp hcl, ?_⟩
    rw [convergesFilter_lollipopPreconvergence_iff]; exact ⟨le_rfl, fun h ↦ False.elim (hxb h)⟩

/-- In `lollipopPreconvergence`, `adherence stemSub = lineSub`. -/
theorem adherence_stemSub
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) (hL : Module.finrank ℝ L.direction = 1)
    (hDS : D ⊆ (L : Set Plane) \ {p}) (hDdense : (L : Set Plane) \ {p} ⊆ closure D) :
    (lollipopPreconvergence L c r p D hLC).adherence (stemSub L c r p) = lineSub L c r := by
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨F, hF, hmesh, hFx⟩; let _ := hF
    have hFnhds : F ≤ 𝓝 x := ((convergesFilter_lollipopPreconvergence_iff hLC F x).mp hFx).1
    have hcl : x ∈ closure (stemSub L c r p) :=
      Topology.mem_closure_iff_nhds_meshes.mpr fun V hV ↦ hmesh (hFnhds hV)
    exact isClosed_lineSub.closure_subset (closure_mono stemSub_subset_lineSub hcl)
  · intro x hxL
    by_cases hxb : x = basePt hLC
    · subst hxb
      have hmeshD : Filter.Meshes (𝓝 (basePt hLC)) (denseSub L c r D) :=
        Topology.mem_closure_iff_nhds_meshes.mp (basePt_mem_closure_denseSub hLC hL hDS hDdense)
      have hnb : (𝓝 (basePt hLC) ⊓ 𝓟 (denseSub L c r D)).NeBot :=
        Filter.meshes_iff_inf_principal_neBot.mp hmeshD
      let _ := hnb
      refine ⟨𝓝 (basePt hLC) ⊓ 𝓟 (denseSub L c r D), hnb, fun A hA ↦ ?_, ?_⟩
      · obtain ⟨z, hzA, hzD⟩ := Filter.nonempty_of_mem
          (Filter.inter_mem hA (Filter.mem_inf_of_right (Filter.mem_principal_self _)))
        exact ⟨z, hzA, denseSub_subset_stemSub hDS hzD⟩
      · rw [convergesFilter_lollipopPreconvergence_iff]
        exact ⟨inf_le_left, fun _ ↦ Filter.mem_of_superset
          (Filter.mem_inf_of_right (Filter.mem_principal_self _)) subset_union_right⟩
    · exact (isLimit_lollipopPreconvergence hLC).1.1.subset_adherence _
        ⟨hxL, fun hxp ↦ hxb (Subtype.ext hxp)⟩

/-- Adherence is not idempotent on `lollipopPreconvergence`:
`adh(adh(S \ D)) = L ≠ S = adh(S \ D)`. -/
theorem adherence_adherence_ne_adherence
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) (hL : Module.finrank ℝ L.direction = 1)
    (hDS : D ⊆ (L : Set Plane) \ {p}) (hDcount : D.Countable)
    (hDdense : (L : Set Plane) \ {p} ⊆ closure D) :
    (lollipopPreconvergence L c r p D hLC).adherence
      ((lollipopPreconvergence L c r p D hLC).adherence
        (stemSub L c r p \ denseSub L c r D)) ≠
      (lollipopPreconvergence L c r p D hLC).adherence
        (stemSub L c r p \ denseSub L c r D) := by
  rw [adherence_stemSub_sdiff_denseSub hLC hL hDcount, adherence_stemSub hLC hL hDS hDdense]
  intro heq; have hmem : basePt hLC ∈ lineSub L c r := basePt_mem_lineSub hLC
  rw [heq] at hmem; exact basePt_notMem_stemSub hLC hmem

/-- `lollipopPreconvergence` is not induced by any topology on `LollipopCarrier`. -/
theorem not_isTopological_lollipopPreconvergence
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) (hL : Module.finrank ℝ L.direction = 1)
    (hDS : D ⊆ (L : Set Plane) \ {p}) (hDcount : D.Countable)
    (hDdense : (L : Set Plane) \ {p} ⊆ closure D) :
    ¬ (lollipopPreconvergence L c r p D hLC).IsTopological :=
  fun htop ↦ adherence_adherence_ne_adherence hLC hL hDS hDcount hDdense (htop.adherence_idem _)

end AdherenceAndNonTopologicality

/-- Concrete verification that the standard lollipop preconvergence is not topological. -/
theorem not_isTopological_stdLollipop :
    ¬ (lollipopPreconvergence stdTangentLine 0 1 stdBasePt stdDenseStem
        stdTangentLine_inter_sphere).IsTopological :=
  not_isTopological_lollipopPreconvergence stdTangentLine_inter_sphere
    finrank_stdTangentLine_direction stdDenseStem_subset countable_stdDenseStem
    stdStem_subset_closure_stdDenseStem

/-! ### Section 5: Path Confinement to `C` and Circle Subspace Homeomorphism -/

section PathConfinementAndCircle

variable {L : AffineSubspace ℝ Plane} {c : Plane} {r : ℝ} {p : Plane} {D : Set Plane}

/-- Every continuous map `γ : [0, 1] → (X, λ)` with `γ(0) ∈ C` stays inside `C` for all
`t ∈ [0, 1]`. -/
theorem lollipopPreconvergence_continuous_mem_circleSub
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p})
    (hL : Module.finrank ℝ L.direction = 1) (hDcount : D.Countable)
    {γ : unitInterval → LollipopCarrier L c r}
    (hγ : Preconvergence.IsContinuous (Preconvergence.ofTopologicalSpace unitInterval)
      (lollipopPreconvergence L c r p D hLC) γ)
    (hγ0 : γ 0 ∈ circleSub L c r) (t : unitInterval) :
    γ t ∈ circleSub L c r := by
  by_contra hγt
  have hcont : Continuous γ := Preconvergence.isContinuous_ofTopologicalSpace_iff.mp
    (fun _ _ _ hF ↦ ofTopologicalSpace_le_lollipopPreconvergence hLC _ inferInstance (hγ hF))
  let K : Set unitInterval := Set.Iic t ∩ γ ⁻¹' circleSub L c r
  let Kℝ : Set ℝ := Subtype.val '' K
  have hKℝ_compact : _root_.IsCompact Kℝ :=
    ((isClosed_Iic.inter (isClosed_circleSub.preimage hcont)).isCompact).image
      continuous_subtype_val
  obtain ⟨t₀, ⟨ht₀_le, hγt₀C⟩, ht₀_eq⟩ :=
    hKℝ_compact.sSup_mem ⟨0, ⟨0, ⟨unitInterval.nonneg t, hγ0⟩, rfl⟩⟩
  have ht₀_lt : (t₀ : ℝ) < (t : ℝ) :=
    lt_of_le_of_ne ht₀_le fun heq ↦ hγt (Subtype.ext heq ▸ hγt₀C)
  have hstem_after : ∀ s : unitInterval, (t₀ : ℝ) < (s : ℝ) → (s : ℝ) ≤ (t : ℝ) →
      γ s ∈ stemSub L c r p := fun s hs_gt hs_le ↦ by
    rw [stemSub_eq_compl_circleSub hLC]; intro hsC
    linarith [le_csSup hKℝ_compact.bddAbove ⟨s, ⟨hs_le, hsC⟩, rfl⟩, ht₀_eq]
  let tSeq : ℕ → unitInterval := fun n ↦ ⟨min (t : ℝ) ((t₀ : ℝ) + 1 / ((n : ℝ) + 1)),
    ⟨le_min t.2.1 (add_nonneg t₀.2.1 (by positivity)), (min_le_left _ _).trans t.2.2⟩⟩
  have htSeq_gt : ∀ n : ℕ, (t₀ : ℝ) < (tSeq n : ℝ) := fun n ↦
    lt_min ht₀_lt (lt_add_of_pos_right (t₀ : ℝ) (by positivity))
  have htSeq_le : ∀ n : ℕ, (tSeq n : ℝ) ≤ (t : ℝ) := fun _ ↦ min_le_left _ _
  have htSeq_tendsto : Filter.Tendsto tSeq Filter.atTop (𝓝 t₀) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
    change |(tSeq n : ℝ) - (t₀ : ℝ)| ≤ 1 / ((n : ℝ) + 1)
    rw [abs_of_nonneg (sub_nonneg.mpr (htSeq_gt n).le)]
    linarith [min_le_right (t : ℝ) ((t₀ : ℝ) + 1 / ((n : ℝ) + 1))]
  have hγt₀L : γ t₀ ∈ lineSub L c r :=
    isClosed_lineSub.mem_of_tendsto (hcont.tendsto t₀ |>.comp htSeq_tendsto)
      (Filter.Eventually.of_forall fun n ↦
        stemSub_subset_lineSub (hstem_after (tSeq n) (htSeq_gt n) (htSeq_le n)))
  have hγt₀_eq : γ t₀ = basePt hLC :=
    Set.mem_singleton_iff.mp (by rw [← lineSub_inter_circleSub hLC]; exact ⟨hγt₀L, hγt₀C⟩)
  obtain ⟨u, _, _, hcoord⟩ := exists_unit_mem_direction (p := p) hL
  have hpL : p ∈ (L : Set Plane) := mem_line_of_inter_eq_singleton hLC
  let coord : Plane → ℝ := fun z ↦ ⟪u, z - p⟫
  have hg_cont : Continuous (fun s : ℝ ↦ coord (γ (Set.projIcc 0 1 zero_le_one s)).1) :=
    (continuous_const.inner (continuous_id.sub continuous_const)).comp
      (continuous_subtype_val.comp (hcont.comp continuous_projIcc))
  have hex : ∀ n : ℕ, ∃ x : unitInterval,
      γ x ∈ stemSub L c r p \ denseSub L c r D ∧ dist x t₀ ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    let cn : ℝ := coord (γ (tSeq n)).1
    have hstem_n := hstem_after (tSeq n) (htSeq_gt n) (htSeq_le n)
    have hcn0 : cn ≠ 0 := fun h0 ↦
      hstem_n.2 (by simpa [cn, coord, h0] using hcoord (γ (tSeq n)).1 hstem_n.1 hpL)
    have hmin_lt_max : min 0 cn < max 0 cn := by
      rcases lt_or_gt_of_ne hcn0 with hlt | hgt
      · rwa [min_eq_right hlt.le, max_eq_left hlt.le]
      · rwa [min_eq_left hgt.le, max_eq_right hgt.le]
    have hunc : ¬ (Set.Ioo (min 0 cn) (max 0 cn)).Countable := by
      rw [Cardinal.Real.Ioo_countable_iff]; exact not_le.mpr hmin_lt_max
    obtain ⟨y, hy_ioo, hy_notD⟩ := Set.not_subset.mp
      (fun hsub : Set.Ioo (min 0 cn) (max 0 cn) ⊆ coord '' D ↦
        hunc ((hDcount.image coord).mono hsub))
    have hy0 : y ≠ 0 := fun h0 ↦ by
      rw [h0] at hy_ioo
      rcases le_total 0 cn with hle | hle
      · rw [min_eq_left hle] at hy_ioo; exact lt_irrefl 0 hy_ioo.1
      · rw [max_eq_left hle] at hy_ioo; exact lt_irrefl 0 hy_ioo.2
    have hivt :=
      intermediate_value_uIcc (a := (t₀ : ℝ)) (b := (tSeq n : ℝ)) hg_cont.continuousOn
    rw [Set.uIcc_of_le (htSeq_gt n).le, Set.projIcc_of_mem zero_le_one t₀.2,
      Set.projIcc_of_mem zero_le_one (tSeq n).2, hγt₀_eq,
      show coord (basePt hLC).1 = 0 by simp [coord], Set.uIcc] at hivt
    obtain ⟨rn, hrn_mem, hgrn⟩ := hivt ⟨hy_ioo.1.le, hy_ioo.2.le⟩
    have hrn_Icc : rn ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨t₀.2.1.trans hrn_mem.1, hrn_mem.2.trans (tSeq n).2.2⟩
    let xn : unitInterval := Set.projIcc 0 1 zero_le_one rn
    have hxn_coe : (xn : ℝ) = rn :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hrn_Icc)
    have hcoord_xn : coord (γ xn).1 = y := hgrn
    have hxn_gt : (t₀ : ℝ) < (xn : ℝ) := by
      refine lt_of_le_of_ne (hxn_coe.symm ▸ hrn_mem.1) fun heq ↦ hy0 ?_
      have hxnt₀ : xn = t₀ := Subtype.ext heq.symm
      rw [← hcoord_xn, hxnt₀, hγt₀_eq]; simp [coord]
    have hxn_le_t : (xn : ℝ) ≤ (t : ℝ) := (hxn_coe.symm ▸ hrn_mem.2).trans (htSeq_le n)
    refine ⟨xn, ⟨hstem_after xn hxn_gt hxn_le_t, fun hxD ↦ hy_notD ⟨(γ xn).1, hxD, hcoord_xn⟩⟩,
      ?_⟩
    change |(xn : ℝ) - (t₀ : ℝ)| ≤ 1 / ((n : ℝ) + 1)
    rw [abs_of_nonneg (sub_nonneg.mpr hxn_gt.le), hxn_coe]
    linarith [hrn_mem.2, min_le_right (t : ℝ) ((t₀ : ℝ) + 1 / ((n : ℝ) + 1))]
  choose xSeq hxSeq_mem hxSeq_dist using hex
  have hconv_cod := hγ.convergesNet ((Preconvergence.convergesNet_ofTopologicalSpace_iff xSeq
    t₀).mpr (tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) hxSeq_dist
      tendsto_one_div_add_atTop_nhds_zero_nat)))
  rw [hγt₀_eq, convergesNet_lollipopPreconvergence_iff] at hconv_cod
  obtain ⟨N, hN⟩ := mem_inducedNetFilter_iff.mp (hconv_cod.2 rfl)
  rcases hN N le_rfl with hC | hD
  · have hS := (hxSeq_mem N).1; rw [stemSub_eq_compl_circleSub hLC] at hS; exact hS hC
  · exact (hxSeq_mem N).2 hD

/-- Every preconvergence path in `lollipopPreconvergence` starting in `circleSub` stays in
`circleSub`. -/
theorem Preconvergence.Path.mem_circleSub_lollipopPreconvergence
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p})
    (hL : Module.finrank ℝ L.direction = 1) (hDcount : D.Countable)
    {x y : LollipopCarrier L c r}
    (γ : Preconvergence.Path (lollipopPreconvergence L c r p D hLC) x y)
    (hx : x ∈ circleSub L c r) (t : unitInterval) : γ t ∈ circleSub L c r :=
  lollipopPreconvergence_continuous_mem_circleSub hLC hL hDcount γ.isContinuous
    (by simpa only [γ.apply_zero] using hx) t

/-- The subspace preconvergence induced by `lollipopPreconvergence` on `circleSub` coincides
with the Euclidean subspace topology. -/
@[simp] theorem subspace_circleSub_lollipopPreconvergence
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) :
    (lollipopPreconvergence L c r p D hLC).subspace (circleSub L c r) =
      Preconvergence.ofTopologicalSpace ↥(circleSub L c r) := by
  refine Preconvergence.ext_convergesFilter fun F _ x ↦ ?_
  have hnhds : Filter.map Subtype.val F ≤ 𝓝 x.1 ↔ F ≤ 𝓝 x := by
    rcases x with ⟨xval, hxval⟩
    rw [nhds_subtype_eq_comap (x := xval) (h := hxval), Filter.map_le_iff_le_comap]
  rw [Preconvergence.convergesFilter_subspace_iff, convergesFilter_lollipopPreconvergence_iff,
    Preconvergence.convergesFilter_ofTopologicalSpace_iff, hnhds]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ ↦ Filter.mem_map.mpr ?_⟩⟩
  exact Filter.mem_of_superset Filter.univ_mem fun z _ ↦ Or.inl z.2

/-- `ConvergenceSpace.subspace` version on `circleSub`: the limit-space subspace structure on
`circleSub` coincides with `ConvergenceSpace.ofTopologicalSpace ↥(circleSub L c r)`. -/
theorem subspace_circleSub_toConvergenceSpace_lollipopPreconvergence
    (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p}) :
    @ConvergenceSpace.subspace (LollipopCarrier L c r)
      ((lollipopPreconvergence L c r p D hLC).toConvergenceSpace
        (isLimit_lollipopPreconvergence hLC))
      (circleSub L c r) =
      ConvergenceSpace.ofTopologicalSpace ↥(circleSub L c r) := by
  refine ConvergenceSpace.ext fun F x ↦ ?_
  rw [@ConvergenceSpace.converges_subspace_iff (LollipopCarrier L c r)
    ((lollipopPreconvergence L c r p D hLC).toConvergenceSpace
      (isLimit_lollipopPreconvergence hLC))]
  rcases eq_or_neBot F with rfl | hF
  · rw [Filter.map_bot]
    exact ⟨fun _ ↦ @ConvergenceSpace.converges_bot _ (ConvergenceSpace.ofTopologicalSpace _) x,
      fun _ ↦ @ConvergenceSpace.converges_bot _
        ((lollipopPreconvergence L c r p D hLC).toConvergenceSpace
          (isLimit_lollipopPreconvergence hLC)) x.1⟩
  · have hmap : (Filter.map Subtype.val F).NeBot := Filter.map_neBot
    rw [@Preconvergence.converges_toConvergenceSpace_of_neBot_iff _ _
        (isLimit_lollipopPreconvergence hLC) (Filter.map Subtype.val F) hmap x.1,
      ← Preconvergence.convergesFilter_subspace_iff,
      subspace_circleSub_lollipopPreconvergence hLC,
      Preconvergence.convergesFilter_ofTopologicalSpace_iff]
    rfl

end PathConfinementAndCircle

private lemma smul_sub_mem_unitSphere (c : Plane) {r : ℝ} (hr : 0 < r)
    (x : ↥(Metric.sphere c r)) : r⁻¹ • (x.1 - c) ∈ Metric.sphere (0 : Plane) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
    mem_sphere_iff_norm.mp x.2, inv_mul_cancel₀ hr.ne']

private lemma add_smul_mem_sphere (c : Plane) {r : ℝ} (hr : 0 < r)
    (y : ↥(Metric.sphere (0 : Plane) 1)) : c + r • y.1 ∈ Metric.sphere c r := by
  rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    mem_sphere_zero_iff_norm.mp y.2, mul_one]

/-- Homeomorphism between any positive-radius planar circle `Metric.sphere c r` in
`EuclideanSpace ℝ (Fin 2)` and the standard unit sphere `Metric.sphere 0 1`. -/
def spherePlaneHomeomorphUnitSphere (c : Plane) {r : ℝ} (hr : 0 < r) :
    ↥(Metric.sphere c r) ≃ₜ ↥(Metric.sphere (0 : Plane) 1) where
  toFun x := ⟨r⁻¹ • (x.1 - c), smul_sub_mem_unitSphere c hr x⟩
  invFun y := ⟨c + r • y.1, add_smul_mem_sphere c hr y⟩
  left_inv x := Subtype.ext (by
    dsimp only; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel])
  right_inv y := Subtype.ext (by
    dsimp only; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul])
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem spherePlaneHomeomorphUnitSphere_apply_coe (c : Plane) {r : ℝ} (hr : 0 < r)
    (x : ↥(Metric.sphere c r)) :
    (spherePlaneHomeomorphUnitSphere c hr x : Plane) = r⁻¹ • (x.1 - c) := by
  rfl

@[simp] theorem spherePlaneHomeomorphUnitSphere_symm_apply_coe (c : Plane) {r : ℝ} (hr : 0 < r)
    (y : ↥(Metric.sphere (0 : Plane) 1)) :
    ((spherePlaneHomeomorphUnitSphere c hr).symm y : Plane) = c + r • y.1 := by
  rfl

/-- Homeomorphism between any positive-radius planar circle `Metric.sphere c r` in
`EuclideanSpace ℝ (Fin 2)` and `Circle`. -/
def spherePlaneHomeomorphCircle (c : Plane) {r : ℝ} (hr : 0 < r) :
    ↥(Metric.sphere c r) ≃ₜ Circle :=
  (spherePlaneHomeomorphUnitSphere c hr).trans TauCeti.EuclideanSpace.sphereHomeomorphCircle

/-- Homeomorphism between `↥(circleSub L c r)` in `LollipopCarrier L c r` and
`Metric.sphere c r`. -/
def circleSubHomeomorphSphere (L : AffineSubspace ℝ Plane) (c : Plane) (r : ℝ) :
    ↥(circleSub L c r) ≃ₜ ↥(Metric.sphere c r) where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, Or.inr y.2⟩, y.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Homeomorphism between the lollipop circle subspace `↥(circleSub L c r)` and `Circle`. -/
def circleSubHomeomorphCircle (L : AffineSubspace ℝ Plane) (c : Plane) {r : ℝ} (hr : 0 < r) :
    ↥(circleSub L c r) ≃ₜ Circle :=
  (circleSubHomeomorphSphere L c r).trans (spherePlaneHomeomorphCircle c hr)

theorem circleSubHomeomorphCircle_def (L : AffineSubspace ℝ Plane) (c : Plane) {r : ℝ}
    (hr : 0 < r) :
    circleSubHomeomorphCircle L c hr =
      (circleSubHomeomorphSphere L c r).trans (spherePlaneHomeomorphCircle c hr) := by rfl

namespace LollipopSpace

section ConfinementAndCircle

variable {L : AffineSubspace ℝ Plane} {c : Plane} {r : ℝ} {p : Plane} {D : Set Plane}
  (hLC : (L : Set Plane) ∩ Metric.sphere c r = {p})

/-- Every continuous map `γ : [0, 1] → LollipopSpace` with `γ(0) ∈ circleSub` stays in
`circleSub`. -/
theorem continuous_mem_circleSub
    (hL : Module.finrank ℝ L.direction = 1) (hDcount : D.Countable)
    {γ : unitInterval → LollipopSpace L c r p D hLC}
    (hγ : @ConvergenceSpace.IsContinuous unitInterval (LollipopSpace L c r p D hLC)
      (ConvergenceSpace.ofTopologicalSpace unitInterval) _ γ)
    (hγ0 : γ 0 ∈ circleSub L c r p D hLC) (t : unitInterval) :
    γ t ∈ circleSub L c r p D hLC := by
  have hγ_pre : Preconvergence.IsContinuous (Preconvergence.ofTopologicalSpace unitInterval)
      (lollipopPreconvergence L c r p D hLC) (LollipopSpace.val ∘ γ) := by
    have h1 := (@Preconvergence.isContinuous_ofConvergenceSpace_iff unitInterval
      (LollipopSpace L c r p D hLC)
      (ConvergenceSpace.ofTopologicalSpace unitInterval) _ γ).mpr hγ
    rwa [Preconvergence.ofConvergenceSpace_ofTopologicalSpace, ofConvergenceSpace_eq,
      Preconvergence.isContinuous_comap_rng_iff] at h1
  exact lollipopPreconvergence_continuous_mem_circleSub hLC hL hDcount hγ_pre hγ0 t

/-- Every `ConvergenceSpace.Path` in `LollipopSpace` starting in `circleSub` stays in
`circleSub`. -/
theorem path_mem_circleSub
    (hL : Module.finrank ℝ L.direction = 1) (hDcount : D.Countable)
    {x y : LollipopSpace L c r p D hLC} (γ : ConvergenceSpace.Path x y)
    (hx : x ∈ circleSub L c r p D hLC) (t : unitInterval) :
    γ t ∈ circleSub L c r p D hLC :=
  continuous_mem_circleSub hLC hL hDcount γ.isContinuous
    (by simpa only [γ.apply_zero] using hx) t

/-- Bijection between `↥(LollipopSpace.circleSub)` and `Circle` for `0 < r`. -/
def circleSubEquivCircle (D : Set Plane) (hr : 0 < r) :
    ↥(circleSub L c r p D hLC) ≃ Circle :=
  { toFun := fun x ↦
      circleSubHomeomorphCircle L c hr ⟨x.1.val, (mem_circleSub_iff L c r p D hLC).mp x.2⟩
    invFun := fun z ↦
      let y := (circleSubHomeomorphCircle L c hr).symm z
      ⟨⟨y.1⟩, (mem_circleSub_iff L c r p D hLC).mpr y.2⟩
    left_inv := fun x ↦ Subtype.ext (LollipopSpace.ext (congrArg Subtype.val
      ((circleSubHomeomorphCircle L c hr).symm_apply_apply
        ⟨x.1.val, (mem_circleSub_iff L c r p D hLC).mp x.2⟩)))
    right_inv := fun z ↦ (circleSubHomeomorphCircle L c hr).apply_symm_apply z }

/-- `circleSubEquivCircle` is continuous from `ConvergenceSpace.subspace circleSub` to
`Circle`. -/
theorem isContinuous_circleSubEquivCircle (D : Set Plane) (hr : 0 < r) :
    @ConvergenceSpace.IsContinuous ↥(circleSub L c r p D hLC) Circle
      (ConvergenceSpace.subspace (circleSub L c r p D hLC))
      (ConvergenceSpace.ofTopologicalSpace Circle) (circleSubEquivCircle hLC D hr) := by
  rw [@ConvergenceSpace.isContinuous_iff _ _
    (ConvergenceSpace.subspace (circleSub L c r p D hLC))
    (ConvergenceSpace.ofTopologicalSpace Circle)]
  intro F x hFx
  rcases eq_or_neBot F with rfl | hF
  · simp
  · rw [ConvergenceSpace.converges_subspace_iff] at hFx
    have hmap : (Filter.map Subtype.val F).NeBot := Filter.map_neBot
    have hval :=
      ((converges_of_neBot_iff L c r p D hLC (Filter.map Subtype.val F) x.1).mp hFx).1
    rw [Filter.map_map] at hval
    let hx' : x.1.val ∈ Papers.arxiv_2412_11011.circleSub L c r :=
      (mem_circleSub_iff L c r p D hLC).mp x.2
    let toCar : ↥(circleSub L c r p D hLC) → ↥(Papers.arxiv_2412_11011.circleSub L c r) :=
      fun z ↦ ⟨z.1.val, (mem_circleSub_iff L c r p D hLC).mp z.2⟩
    have hcar : Filter.map toCar F ≤ 𝓝 ⟨x.1.val, hx'⟩ := by
      rw [nhds_subtype_eq_comap (x := x.1.val) (h := hx'), ← Filter.map_le_iff_le_comap,
        Filter.map_map]
      exact hval
    have hhom := (circleSubHomeomorphCircle L c hr).continuous.tendsto ⟨x.1.val, hx'⟩
    change Filter.map ((circleSubHomeomorphCircle L c hr) ∘ toCar) F ≤ _
    rw [← Filter.map_map]
    exact (Filter.map_mono hcar).trans hhom

/-- `(circleSubEquivCircle).symm` is continuous from `Circle` into
`ConvergenceSpace.subspace circleSub`. -/
theorem isContinuous_circleSubEquivCircle_symm (D : Set Plane) (hr : 0 < r) :
    @ConvergenceSpace.IsContinuous Circle ↥(circleSub L c r p D hLC)
      (ConvergenceSpace.ofTopologicalSpace Circle)
      (ConvergenceSpace.subspace (circleSub L c r p D hLC))
      (circleSubEquivCircle hLC D hr).symm := by
  rw [@ConvergenceSpace.isContinuous_iff _ _
    (ConvergenceSpace.ofTopologicalSpace Circle)
    (ConvergenceSpace.subspace (circleSub L c r p D hLC))]
  intro F z hFz
  rcases eq_or_neBot F with rfl | hF
  · rw [Filter.map_bot]; exact @ConvergenceSpace.converges_bot _ (ConvergenceSpace.subspace _) _
  · rw [ConvergenceSpace.converges_subspace_iff]
    have hmap1 : (Filter.map Subtype.val
      (Filter.map (circleSubEquivCircle hLC D hr).symm F)).NeBot := Filter.map_neBot
    rw [converges_of_neBot_iff, Filter.map_map, Filter.map_map]
    have hhom := (circleSubHomeomorphCircle L c hr).symm.continuous.tendsto z
    have hnhds : Filter.map (Subtype.val ∘ (circleSubHomeomorphCircle L c hr).symm) F ≤
        𝓝 ((circleSubHomeomorphCircle L c hr).symm z).1 := by
      have h1 : Filter.map (circleSubHomeomorphCircle L c hr).symm F ≤
          𝓝 ((circleSubHomeomorphCircle L c hr).symm z) := (Filter.map_mono hFz).trans hhom
      rw [← Filter.map_map]
      exact (Filter.map_mono h1).trans (continuous_subtype_val.tendsto _)
    refine ⟨hnhds, fun _ ↦ Filter.mem_map.mpr ?_⟩
    exact Filter.mem_of_superset Filter.univ_mem fun w _ ↦
      Or.inl ((circleSubHomeomorphCircle L c hr).symm w).2

end ConfinementAndCircle

end LollipopSpace

end Papers.arxiv_2412_11011

end
