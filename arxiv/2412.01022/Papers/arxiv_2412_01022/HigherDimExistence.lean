module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tetiana M. Osipchuk, "On weakly $1$-convex
   and weakly $1$-semiconvex sets", arXiv:2412.01022, https://arxiv.org/abs/2412.01022. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01022.Defs

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Papers.arxiv_2412_01022.Counterexamples3D

/-!
# Inductive Higher-Dimensional Existence Step

Formalizes the inductive cylinder-cap dimension-lifting construction $E^{n-1} \mapsto E^n$
($n \ge 4$, i.e. $m \ge 3$ with $n = m + 1$) from Section 2 (Theorem 5) of Tetiana M. Osipchuk,
*On weakly $1$-convex and weakly $1$-semiconvex sets*.

Given an open set $E \subset \mathbb{R}^m$ ($m \ge 3$) with $D := \mathrm{conv} E$, the
lifted open set $E' \subset \mathbb{R}^{m+1}$ is defined as
$$E' := \bigl(D \times (-3/2, -1)\bigr) \cup \bigl(E \times (-1, 1)\bigr) \cup
  \bigl(D \times (1, 3/2)\bigr).$$
When $E \in (\mathbf{WS}^m_1 \setminus \mathbf{S}^m_1) \cap
(\mathbf{WC}^m_1 \setminus \mathbf{C}^m_1)$ has connected, non-convex
$E^\diamondsuit = E^\triangle$, the lifted set $E'$ inherits all of these properties in
$\mathbb{R}^{m+1}$ and preserves boundedness/unboundedness of the nonconvexity-point set.

## Main declarations

- `Papers.arxiv_2412_01022.initVec`: orthogonal coordinate projection
  $\mathbb{R}^{m+1} \to \mathbb{R}^m$ dropping the last coordinate.
- `Papers.arxiv_2412_01022.liftCylinderSet`: inductive cylinder-cap set
  $E' \subset \mathbb{R}^{m+1}$ built from $E \subset \mathbb{R}^m$ and $\mathrm{conv} E$.
- `Papers.arxiv_2412_01022.nonconvexityPoints_liftCylinderSet`: characterization
  $(E')^\triangle = E^\triangle \times (-1, 1)$.
- `Papers.arxiv_2412_01022.nonsemiconvexityPoints_liftCylinderSet`: characterization
  $(E')^\diamondsuit = E^\triangle \times (-1, 1)$.
- `Papers.arxiv_2412_01022.inductive_step_existence`: full inductive dimension step for
  Theorem 5.

## Source correspondence

- Section 2 (`Osipchuk_arxiv_2024.tex`, `arXiv:2412.01022`,
  lines 483–519): Theorem 5 inductive step $E^{n-1} \mapsto E^n$ with $n = m + 1 \ge 4$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_01022

/-- Orthogonal coordinate projection $\mathbb{R}^{m+1} \to \mathbb{R}^m$ retaining the first $m$
coordinates. -/
@[expose] noncomputable def initVec {m : ℕ} (z : Euc (m + 1)) : Euc m :=
  WithLp.toLp 2 (Fin.init (WithLp.ofLp z))

theorem initVec_def {m : ℕ} :
    (initVec : Euc (m + 1) → Euc m) = fun z ↦ WithLp.toLp 2 (Fin.init (WithLp.ofLp z)) := rfl

@[simp]
theorem initVec_apply {m : ℕ} (z : Euc (m + 1)) (i : Fin m) :
    initVec z i = z (Fin.castSucc i) := rfl

/-- Inductive cylinder-cap lift of $E \subset \mathbb{R}^m$ into $\mathbb{R}^{m+1}$:
$E' = (D \times (-3/2, -1)) \cup (E \times (-1, 1)) \cup (D \times (1, 3/2))$ where
$D = \mathrm{conv} E$. -/
@[expose] def liftCylinderSet {m : ℕ} (E : Set (Euc m)) : Set (Euc (m + 1)) :=
  let D := convexHull ℝ E
  {z : Euc (m + 1) |
    (z (Fin.last m) ∈ Set.Ioo (-1 : ℝ) 1 ∧ initVec z ∈ E) ∨
    (z (Fin.last m) ∈ Set.Ioo (-3 / 2 : ℝ) (-1) ∧ initVec z ∈ D) ∨
    (z (Fin.last m) ∈ Set.Ioo (1 : ℝ) (3 / 2) ∧ initVec z ∈ D)}

theorem liftCylinderSet_def {m : ℕ} (E : Set (Euc m)) :
    liftCylinderSet E =
      {z : Euc (m + 1) |
        (z (Fin.last m) ∈ Set.Ioo (-1 : ℝ) 1 ∧ initVec z ∈ E) ∨
        (z (Fin.last m) ∈ Set.Ioo (-3 / 2 : ℝ) (-1) ∧ initVec z ∈ convexHull ℝ E) ∨
        (z (Fin.last m) ∈ Set.Ioo (1 : ℝ) (3 / 2) ∧ initVec z ∈ convexHull ℝ E)} := rfl

@[simp]
theorem mem_liftCylinderSet_iff {m : ℕ} {E : Set (Euc m)} {z : Euc (m + 1)} :
    z ∈ liftCylinderSet E ↔
      (z (Fin.last m) ∈ Set.Ioo (-1 : ℝ) 1 ∧ initVec z ∈ E) ∨
      (z (Fin.last m) ∈ Set.Ioo (-3 / 2 : ℝ) (-1) ∧ initVec z ∈ convexHull ℝ E) ∨
      (z (Fin.last m) ∈ Set.Ioo (1 : ℝ) (3 / 2) ∧ initVec z ∈ convexHull ℝ E) := Iff.rfl

/-! ### Private Coordinate & Geometry Helpers -/

private noncomputable def appendVec {m : ℕ} (x : Euc m) (t : ℝ) : Euc (m + 1) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp x) t)

private theorem appendVec_last {m : ℕ} (x : Euc m) (t : ℝ) :
    appendVec x t (Fin.last m) = t := by
  simp [appendVec]

private theorem initVec_appendVec {m : ℕ} (x : Euc m) (t : ℝ) :
    initVec (appendVec x t) = x := by
  ext i
  simp [appendVec]

private theorem appendVec_initVec_last {m : ℕ} (z : Euc (m + 1)) :
    appendVec (initVec z) (z (Fin.last m)) = z := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [appendVec]
  · intro j
    simp [appendVec]

private theorem initVec_add {m : ℕ} (z₁ z₂ : Euc (m + 1)) :
    initVec (z₁ + z₂) = initVec z₁ + initVec z₂ := rfl

private theorem initVec_smul {m : ℕ} (c : ℝ) (z : Euc (m + 1)) :
    initVec (c • z) = c • initVec z := rfl

private theorem smul_add_last {m : ℕ} (c : ℝ) (α z : Euc (m + 1)) :
    (c • α + z) (Fin.last m) = c * α (Fin.last m) + z (Fin.last m) := rfl

private noncomputable def negLast {m : ℕ} (z : Euc (m + 1)) : Euc (m + 1) :=
  appendVec (initVec z) (-z (Fin.last m))

private theorem initVec_negLast {m : ℕ} (z : Euc (m + 1)) :
    initVec (negLast z) = initVec z :=
  initVec_appendVec _ _

private theorem negLast_last {m : ℕ} (z : Euc (m + 1)) :
    negLast z (Fin.last m) = -z (Fin.last m) :=
  appendVec_last _ _

private theorem negLast_negLast {m : ℕ} (z : Euc (m + 1)) :
    negLast (negLast z) = z := by
  rw [negLast, initVec_negLast, negLast_last, neg_neg, appendVec_initVec_last]

private theorem negLast_smul_add {m : ℕ} (c : ℝ) (α z : Euc (m + 1)) :
    negLast (c • α + z) = c • negLast α + negLast z := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp only [negLast, appendVec, WithLp.ofLp_toLp, Fin.snoc_last, smul_add_last]
    ring
  · intro j
    simp only [negLast, appendVec, WithLp.ofLp_toLp, Fin.snoc_castSucc, initVec_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private theorem negLast_mem_liftCylinderSet {m : ℕ} {E : Set (Euc m)} {z : Euc (m + 1)} :
    negLast z ∈ liftCylinderSet E ↔ z ∈ liftCylinderSet E := by
  simp only [mem_liftCylinderSet_iff, negLast_last, initVec_negLast, Set.mem_Ioo]
  constructor
  · rintro (⟨⟨h1, h2⟩, hE⟩ | ⟨⟨h1, h2⟩, hD⟩ | ⟨⟨h1, h2⟩, hD⟩)
    · exact Or.inl ⟨⟨by linarith, by linarith⟩, hE⟩
    · exact Or.inr (Or.inr ⟨⟨by linarith, by linarith⟩, hD⟩)
    · exact Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, hD⟩)
  · rintro (⟨⟨h1, h2⟩, hE⟩ | ⟨⟨h1, h2⟩, hD⟩ | ⟨⟨h1, h2⟩, hD⟩)
    · exact Or.inl ⟨⟨by linarith, by linarith⟩, hE⟩
    · exact Or.inr (Or.inr ⟨⟨by linarith, by linarith⟩, hD⟩)
    · exact Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, hD⟩)

private theorem norm_initVec_le {m : ℕ} (z : Euc (m + 1)) : ‖initVec z‖ ≤ ‖z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [initVec_apply, Real.norm_eq_abs, sq_abs]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem norm_appendVec_zero {m : ℕ} (x : Euc m) : ‖appendVec x 0‖ = ‖x‖ := by
  refine le_antisymm ?_ ?_
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp [appendVec]
  · simpa [initVec_appendVec] using norm_initVec_le (appendVec x 0)

private theorem norm_le_norm_initVec_add_abs_last {m : ℕ} (z : Euc (m + 1)) :
    ‖z‖ ≤ ‖initVec z‖ + |z (Fin.last m)| := by
  have hinit_sq : ‖initVec z‖ ^ 2 = ∑ i : Fin m, ‖z (Fin.castSucc i)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  have hsq : ‖z‖ ^ 2 ≤ (‖initVec z‖ + |z (Fin.last m)|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, ← hinit_sq]
    simp only [Real.norm_eq_abs, sq_abs]
    have hnonneg : 0 ≤ 2 * ‖initVec z‖ * |z (Fin.last m)| := by positivity
    linarith [sq_abs (z (Fin.last m))]
  nlinarith [norm_nonneg z, norm_nonneg (initVec z), abs_nonneg (z (Fin.last m))]

private theorem norm_appendVec_eq_one {m : ℕ} {β : Euc m} (hβ : β ∈ unitSphere m) :
    appendVec β 0 ∈ unitSphere (m + 1) := by
  rw [mem_unitSphere_iff] at hβ ⊢
  rw [norm_appendVec_zero, hβ]

private theorem continuous_initVec {m : ℕ} : Continuous (@initVec m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦
      (continuous_apply (Fin.castSucc i)).comp (EuclideanSpace.equiv (Fin (m + 1)) ℝ).continuous)

private theorem continuous_coord_last {m : ℕ} :
    Continuous (fun z : Euc (m + 1) ↦ z (Fin.last m)) :=
  (continuous_apply (Fin.last m)).comp (EuclideanSpace.equiv (Fin (m + 1)) ℝ).continuous

private theorem continuous_appendVec {m : ℕ} :
    Continuous (fun p : Euc m × ℝ ↦ appendVec p.1 p.2) := by
  refine (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.snoc_last]
    exact continuous_snd
  · intro j
    simp only [Fin.snoc_castSucc]
    exact (continuous_apply j).comp
      ((EuclideanSpace.equiv (Fin m) ℝ).continuous.comp continuous_fst)

private noncomputable def eucSuccHomeomorph (m : ℕ) : Euc (m + 1) ≃ₜ Euc m × ℝ where
  toFun z := (initVec z, z (Fin.last m))
  invFun p := appendVec p.1 p.2
  left_inv := appendVec_initVec_last
  right_inv p := Prod.ext (initVec_appendVec p.1 p.2) (appendVec_last p.1 p.2)
  continuous_toFun := continuous_initVec.prodMk continuous_coord_last
  continuous_invFun := continuous_appendVec

private theorem exists_unitSphere_nonempty {m : ℕ} (hm : 1 ≤ m) :
    (unitSphere m).Nonempty := by
  let i₀ : Fin m := ⟨0, hm⟩
  refine ⟨EuclideanSpace.single i₀ 1, ?_⟩
  rw [mem_unitSphere_iff]
  simp

private theorem exists_line_disjoint_of_not_mem_open_convex {m : ℕ} (hm : 3 ≤ m)
    {D : Set (Euc m)} (hD_conv : Convex ℝ D) (hD_open : IsOpen D) {x : Euc m} (hx : x ∉ D) :
    ∃ α ∈ unitSphere m, Disjoint (line x α) D := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hD_conv hD_open hx
  have hrank :
      Module.finrank ℝ (LinearMap.range f.toLinearMap) +
        Module.finrank ℝ (LinearMap.ker f.toLinearMap) = Module.finrank ℝ (Euc m) :=
    LinearMap.finrank_range_add_finrank_ker f.toLinearMap
  have hfin_euc : Module.finrank ℝ (Euc m) = m := finrank_euclideanSpace_fin
  have hfin_range : Module.finrank ℝ (LinearMap.range f.toLinearMap) ≤ 1 := by
    have hle := (LinearMap.range f.toLinearMap).finrank_le
    rwa [Module.finrank_self] at hle
  have hfin_ker_pos : 0 < Module.finrank ℝ (LinearMap.ker f.toLinearMap) := by omega
  have hnt : Nontrivial (LinearMap.ker f.toLinearMap) :=
    Module.finrank_pos_iff.mp hfin_ker_pos
  obtain ⟨⟨v, hv⟩, hv_ne⟩ := exists_ne (0 : LinearMap.ker f.toLinearMap)
  have hv0 : v ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let α : Euc m := ‖v‖⁻¹ • v
  have hα_sphere : α ∈ unitSphere m := by
    rw [mem_unitSphere_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hnorm_pos.ne']
  have hfα : f α = 0 := by
    have hfv : f v = 0 := LinearMap.mem_ker.mp hv
    simp [α, map_smul, hfv]
  refine ⟨α, hα_sphere, Set.disjoint_left.mpr fun y hy_line hyD ↦ ?_⟩
  rw [mem_line_iff] at hy_line
  rcases hy_line with ⟨t, rfl⟩
  have hfy : f (t • α + x) = f x := by
    simp [map_add, map_smul, hfα]
  linarith [hf (t • α + x) hyD]

private theorem nonconvexityPoints_subset_convexHull {m : ℕ} (hm : 3 ≤ m)
    {E : Set (Euc m)} (hE : IsOpen E) :
    nonconvexityPoints E ⊆ convexHull ℝ E := by
  intro x hx
  by_contra hxD
  obtain ⟨α, hα, hdisj⟩ :=
    exists_line_disjoint_of_not_mem_open_convex hm (convex_convexHull ℝ E) hE.convexHull hxD
  rw [mem_nonconvexityPoints_iff] at hx
  obtain ⟨y, hy_line, hyE⟩ := hx.2 α hα
  exact Set.disjoint_left.mp hdisj hy_line (subset_convexHull ℝ E hyE)

private theorem isOpen_nonconvexityPoints {m : ℕ} {E : Set (Euc m)}
    (hwc : IsWeaklyMConvexOpen 1 E) :
    IsOpen (nonconvexityPoints E) := by
  rw [isWeaklyMConvexOpen_one_iff] at hwc
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hx_not_E : x ∉ E := nonconvexityPoints_subset_compl E hx
  have hx_not_fr : x ∉ frontier E := by
    intro hfr
    obtain ⟨α, hα, hdisj⟩ := hwc.2 x hfr
    rw [mem_nonconvexityPoints_iff] at hx
    obtain ⟨y, hy_line, hyE⟩ := hx.2 α hα
    exact Set.disjoint_left.mp hdisj hy_line hyE
  have hx_not_cl : x ∉ closure E := by
    rw [closure_eq_self_union_frontier]
    exact fun h ↦ h.elim hx_not_E hx_not_fr
  have hx_comp : IsCompact ({x} : Set (Euc m)) := isCompact_singleton
  have hS_comp : IsCompact (unitSphere m) := by
    rw [unitSphere_def]
    exact isCompact_sphere (0 : Euc m) 1
  have hopen_set : IsOpen {p : Euc m × Euc m | ∃ t : ℝ, t • p.2 + p.1 ∈ E} := by
    have heq : {p : Euc m × Euc m | ∃ t : ℝ, t • p.2 + p.1 ∈ E} =
        ⋃ t : ℝ, (fun p : Euc m × Euc m ↦ t • p.2 + p.1) ⁻¹' E := by
      ext p
      simp
    rw [heq]
    refine isOpen_iUnion fun t ↦ hwc.1.preimage ?_
    have hsnd : Continuous (fun p : Euc m × Euc m ↦ p.2) := continuous_snd
    exact ((continuous_const (y := t)).smul hsnd).add continuous_fst
  have hsub_open : ({x} : Set (Euc m)) ×ˢ unitSphere m ⊆
      {p : Euc m × Euc m | ∃ t : ℝ, t • p.2 + p.1 ∈ E} := by
    rintro ⟨y, α⟩ ⟨hy, hα⟩
    rw [Set.mem_singleton_iff] at hy
    subst hy
    rw [mem_nonconvexityPoints_iff] at hx
    obtain ⟨z, hz_line, hzE⟩ := hx.2 α hα
    rw [mem_line_iff] at hz_line
    rcases hz_line with ⟨t, rfl⟩
    exact ⟨t, hzE⟩
  obtain ⟨U, V, hU_open, _, hxU, hsphV, hUV⟩ :=
    generalized_tube_lemma (X := Euc m) (Y := Euc m) hx_comp hS_comp hopen_set hsub_open
  refine Filter.mem_of_superset ((hU_open.inter isClosed_closure.isOpen_compl).mem_nhds
    ⟨hxU (Set.mem_singleton x), hx_not_cl⟩) ?_
  rintro y ⟨hyU, hy_not_cl⟩
  rw [mem_nonconvexityPoints_iff]
  refine ⟨fun hyE ↦ hy_not_cl (subset_closure hyE), fun α hα ↦ ?_⟩
  have hmem_UV : (y, α) ∈ U ×ˢ V := ⟨hyU, hsphV hα⟩
  obtain ⟨t, htE⟩ := hUV hmem_UV
  exact ⟨t • α + y, add_smul_mem_line y α t, htE⟩

/-- The lifted cylinder-cap set $E' \subset \mathbb{R}^{m+1}$ is open whenever $E$ is open. -/
theorem isOpen_liftCylinderSet {m : ℕ} {E : Set (Euc m)} (hE : IsOpen E) :
    IsOpen (liftCylinderSet E) := by
  have h1 : IsOpen {z : Euc (m + 1) | z (Fin.last m) ∈ Set.Ioo (-1 : ℝ) 1 ∧ initVec z ∈ E} :=
    (isOpen_Ioo.preimage continuous_coord_last).inter (hE.preimage continuous_initVec)
  have h2 : IsOpen {z : Euc (m + 1) |
      z (Fin.last m) ∈ Set.Ioo (-3 / 2 : ℝ) (-1) ∧ initVec z ∈ convexHull ℝ E} :=
    (isOpen_Ioo.preimage continuous_coord_last).inter (hE.convexHull.preimage continuous_initVec)
  have h3 : IsOpen {z : Euc (m + 1) |
      z (Fin.last m) ∈ Set.Ioo (1 : ℝ) (3 / 2) ∧ initVec z ∈ convexHull ℝ E} :=
    (isOpen_Ioo.preimage continuous_coord_last).inter (hE.convexHull.preimage continuous_initVec)
  have hunion :
      liftCylinderSet E =
        {z : Euc (m + 1) | z (Fin.last m) ∈ Set.Ioo (-1 : ℝ) 1 ∧ initVec z ∈ E} ∪
        ({z : Euc (m + 1) |
            z (Fin.last m) ∈ Set.Ioo (-3 / 2 : ℝ) (-1) ∧ initVec z ∈ convexHull ℝ E} ∪
          {z : Euc (m + 1) |
            z (Fin.last m) ∈ Set.Ioo (1 : ℝ) (3 / 2) ∧ initVec z ∈ convexHull ℝ E}) := by
    ext z
    simp [mem_liftCylinderSet_iff]
  rw [hunion]
  exact h1.union (h2.union h3)

private theorem ray_hits_liftCylinderSet_of_top_crossing {m : ℕ} {E : Set (Euc m)}
    (hE : IsOpen E) {z α : Euc (m + 1)} (ht₀ : z (Fin.last m) ∈ Set.Ioo (-1 : ℝ) 1)
    (hx₀_D : initVec z ∈ convexHull ℝ E) (hv_pos : 0 < ‖initVec α‖)
    {s : ℝ} (hs : 0 ≤ s) (hxsE : s • initVec α + initVec z ∈ E)
    (ht₁_ge : 1 ≤ s * α (Fin.last m) + z (Fin.last m)) :
    (ray z α ∩ liftCylinderSet E).Nonempty := by
  let t₁ : ℝ := s * α (Fin.last m) + z (Fin.last m)
  have hw_pos : 0 < α (Fin.last m) := by
    have : 0 < s * α (Fin.last m) := by linarith [ht₀.2]
    exact pos_of_mul_pos_right this hs
  by_cases ht₁_eq : t₁ = 1
  · obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hE (s • initVec α + initVec z) hxsE
    let δ : ℝ := min (ε / (2 * ‖initVec α‖)) (1 / (4 * α (Fin.last m)))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    let τ : ℝ := s + δ
    have hτ_nonneg : 0 ≤ τ := by linarith
    have hτ_mem_E : τ • initVec α + initVec z ∈ E := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : τ • initVec α + initVec z - (s • initVec α + initVec z) = δ • initVec α := by
        simp [τ, add_smul]
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
      calc δ * ‖initVec α‖ ≤ (ε / (2 * ‖initVec α‖)) * ‖initVec α‖ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hv_pos.le
        _ = ε / 2 := by field_simp [hv_pos.ne']
        _ < ε := half_lt_self hε_pos
    refine ⟨τ • α + z, add_smul_mem_ray z α hτ_nonneg, ?_⟩
    rw [mem_liftCylinderSet_iff]
    right; right
    refine ⟨⟨?_, ?_⟩, subset_convexHull ℝ E hτ_mem_E⟩
    · rw [smul_add_last]
      have hcoord : τ * α (Fin.last m) + z (Fin.last m) = t₁ + δ * α (Fin.last m) := by
        dsimp [τ, t₁]; ring
      have hpos_prod : 0 < δ * α (Fin.last m) := mul_pos hδ_pos hw_pos
      linarith
    · rw [smul_add_last]
      have hprod : δ * α (Fin.last m) ≤ 1 / 4 := by
        calc δ * α (Fin.last m) ≤ (1 / (4 * α (Fin.last m))) * α (Fin.last m) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hw_pos.le
          _ = 1 / 4 := by field_simp [hw_pos.ne']
      have hcoord : τ * α (Fin.last m) + z (Fin.last m) = t₁ + δ * α (Fin.last m) := by
        dsimp [τ, t₁]; ring
      linarith
  · have ht₁_gt_one : 1 < t₁ := lt_of_le_of_ne ht₁_ge (Ne.symm ht₁_eq)
    by_cases ht₁_lt : t₁ < 3 / 2
    · refine ⟨s • α + z, add_smul_mem_ray z α hs, ?_⟩
      rw [mem_liftCylinderSet_iff]
      right; right
      refine ⟨⟨?_, ?_⟩, subset_convexHull ℝ E hxsE⟩
      · rw [smul_add_last]; exact ht₁_gt_one
      · rw [smul_add_last]; exact ht₁_lt
    · push Not at ht₁_lt
      let τ : ℝ := (5 / 4 - z (Fin.last m)) / α (Fin.last m)
      have hτ_pos : 0 < τ := div_pos (by linarith [ht₀.2]) hw_pos
      have hτ_lt_s : τ < s := by
        rw [div_lt_iff₀ hw_pos]
        dsimp [t₁] at ht₁_lt
        linarith
      have hτ_coord : τ * α (Fin.last m) + z (Fin.last m) = 5 / 4 := by
        dsimp [τ]; rw [div_mul_cancel₀ _ hw_pos.ne']; ring
      have hτ_D : τ • initVec α + initVec z ∈ convexHull ℝ E := by
        have hs_pos : 0 < s := lt_trans hτ_pos hτ_lt_s
        let a : ℝ := 1 - τ / s
        let b : ℝ := τ / s
        have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_one hs_pos).mpr hτ_lt_s.le)
        have hb : 0 ≤ b := div_nonneg hτ_pos.le hs_pos.le
        have hab : a + b = 1 := sub_add_cancel 1 (τ / s)
        have hcomb : a • initVec z + b • (s • initVec α + initVec z) =
            τ • initVec α + initVec z := by
          dsimp [a, b]
          rw [smul_add, smul_smul, div_mul_cancel₀ _ hs_pos.ne', sub_smul, one_smul]
          abel
        rw [← hcomb]
        exact (convex_convexHull ℝ E) hx₀_D (subset_convexHull ℝ E hxsE) ha hb hab
      refine ⟨τ • α + z, add_smul_mem_ray z α hτ_pos.le, ?_⟩
      rw [mem_liftCylinderSet_iff]
      right; right
      refine ⟨⟨?_, ?_⟩, hτ_D⟩ <;> · rw [smul_add_last]; linarith

private theorem prod_slice_subset_nonsemiconvexityPoints {m : ℕ} (hm : 3 ≤ m)
    {E : Set (Euc m)} (hE : IsOpen E)
    (heq : nonsemiconvexityPoints E = nonconvexityPoints E) :
    {z : Euc (m + 1) | z (Fin.last m) ∈ Set.Ioo (-1 : ℝ) 1 ∧
      initVec z ∈ nonconvexityPoints E} ⊆ nonsemiconvexityPoints (liftCylinderSet E) := by
  rintro z ⟨ht₀, hx₀⟩
  have hx₀_not_E : initVec z ∉ E := nonconvexityPoints_subset_compl E hx₀
  have hx₀_D : initVec z ∈ convexHull ℝ E := nonconvexityPoints_subset_convexHull hm hE hx₀
  have hx₀_semi : initVec z ∈ nonsemiconvexityPoints E := by rw [heq]; exact hx₀
  rw [mem_nonsemiconvexityPoints_iff]
  refine ⟨?_, fun α hα ↦ ?_⟩
  · rw [mem_liftCylinderSet_iff]
    rintro (⟨_, hxE⟩ | ⟨ht, _⟩ | ⟨ht, _⟩)
    · exact hx₀_not_E hxE
    · linarith [ht₀.1, ht.2]
    · linarith [ht₀.2, ht.1]
  by_cases hv : initVec α = 0
  · have hα_eq : α = appendVec 0 (α (Fin.last m)) := by
      simpa [hv] using (appendVec_initVec_last α).symm
    have hw_cases : α (Fin.last m) = 1 ∨ α (Fin.last m) = -1 := by
      have h1 : ‖α‖ ^ 2 = 1 := by rw [mem_unitSphere_iff.mp hα, one_pow]
      have h0 : ‖appendVec (0 : Euc m) (α (Fin.last m))‖ ^ 2 = α (Fin.last m) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
        simp [appendVec]
      rw [hα_eq, h0] at h1
      exact sq_eq_one_iff.mp h1
    rcases hw_cases with hw | hw
    · let s : ℝ := 5 / 4 - z (Fin.last m)
      have hs : 0 ≤ s := by dsimp [s]; linarith [ht₀.2]
      refine ⟨s • α + z, add_smul_mem_ray z α hs, ?_⟩
      rw [mem_liftCylinderSet_iff]; right; right
      refine ⟨?_, ?_⟩
      · simp [s, hw]; constructor <;> linarith [ht₀.1, ht₀.2]
      · simpa [initVec_add, initVec_smul, hv] using hx₀_D
    · let s : ℝ := z (Fin.last m) - (-5 / 4)
      have hs : 0 ≤ s := by dsimp [s]; linarith [ht₀.1]
      refine ⟨s • α + z, add_smul_mem_ray z α hs, ?_⟩
      rw [mem_liftCylinderSet_iff]; right; left
      refine ⟨?_, ?_⟩
      · simp [s, hw]; constructor <;> linarith [ht₀.1, ht₀.2]
      · simpa [initVec_add, initVec_smul, hv] using hx₀_D
  · have hv_pos : 0 < ‖initVec α‖ := norm_pos_iff.mpr hv
    let β : Euc m := ‖initVec α‖⁻¹ • initVec α
    have hβ_sphere : β ∈ unitSphere m := by
      rw [mem_unitSphere_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hv_pos.ne']
    rw [mem_nonsemiconvexityPoints_iff] at hx₀_semi
    obtain ⟨x₁, hx₁_ray, hx₁E⟩ := hx₀_semi.2 β hβ_sphere
    rw [mem_ray_iff] at hx₁_ray
    rcases hx₁_ray with ⟨r, hr, rfl⟩
    let s : ℝ := r * ‖initVec α‖⁻¹
    have hs : 0 ≤ s := mul_nonneg hr (inv_nonneg.mpr hv_pos.le)
    have hxs_eq : s • initVec α + initVec z = r • β + initVec z := by simp [s, β, mul_smul]
    have hxsE : s • initVec α + initVec z ∈ E := by rwa [hxs_eq]
    let t₁ : ℝ := s * α (Fin.last m) + z (Fin.last m)
    by_cases ht₁_in : t₁ ∈ Set.Ioo (-1 : ℝ) 1
    · refine ⟨s • α + z, add_smul_mem_ray z α hs, ?_⟩
      rw [mem_liftCylinderSet_iff]
      exact Or.inl ⟨ht₁_in, hxsE⟩
    · rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht₁_in
      rcases ht₁_in with ht₁_le | ht₁_ge
      · have ht₀_neg : negLast z (Fin.last m) ∈ Set.Ioo (-1 : ℝ) 1 := by
          rw [negLast_last, Set.mem_Ioo]
          exact ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩
        have hx₀_D_neg : initVec (negLast z) ∈ convexHull ℝ E := by
          rwa [initVec_negLast]
        have hv_pos_neg : 0 < ‖initVec (negLast α)‖ := by
          rwa [initVec_negLast]
        have hxsE_neg : s • initVec (negLast α) + initVec (negLast z) ∈ E := by
          rwa [initVec_negLast, initVec_negLast]
        have ht₁_ge_neg : 1 ≤ s * negLast α (Fin.last m) + negLast z (Fin.last m) := by
          rw [negLast_last, negLast_last]
          dsimp [t₁] at ht₁_le
          linarith
        obtain ⟨y, hy_ray, hyE'⟩ := ray_hits_liftCylinderSet_of_top_crossing hE ht₀_neg
          hx₀_D_neg hv_pos_neg hs hxsE_neg ht₁_ge_neg
        rw [mem_ray_iff] at hy_ray
        rcases hy_ray with ⟨τ, hτ, rfl⟩
        refine ⟨τ • α + z, add_smul_mem_ray z α hτ, ?_⟩
        rw [← negLast_mem_liftCylinderSet, negLast_smul_add]
        exact hyE'
      · exact ray_hits_liftCylinderSet_of_top_crossing hE ht₀ hx₀_D hv_pos hs hxsE ht₁_ge

private theorem exists_horizontal_line_disjoint {m : ℕ} (hm : 3 ≤ m)
    {E : Set (Euc m)} (hE : IsOpen E) {z : Euc (m + 1)}
    (hz : z ∉ liftCylinderSet E ∪
      {w : Euc (m + 1) | w (Fin.last m) ∈ Set.Ioo (-1 : ℝ) 1 ∧
        initVec w ∈ nonconvexityPoints E}) :
    ∃ α ∈ unitSphere (m + 1), Disjoint (line z α) (liftCylinderSet E) := by
  rw [Set.mem_union, not_or, mem_liftCylinderSet_iff, Set.mem_ofPred_eq] at hz
  rcases hz with ⟨hz_not_E', hz_not_P'⟩
  by_cases ht_mid : z (Fin.last m) ∈ Set.Ioo (-1 : ℝ) 1
  · have hz₀_not_E : initVec z ∉ E := fun h ↦ hz_not_E' (Or.inl ⟨ht_mid, h⟩)
    have hz₀_not_P : initVec z ∉ nonconvexityPoints E := fun h ↦ hz_not_P' ⟨ht_mid, h⟩
    rw [mem_nonconvexityPoints_iff] at hz₀_not_P
    push Not at hz₀_not_P
    obtain ⟨β, hβ_sphere, h_empty⟩ := hz₀_not_P hz₀_not_E
    refine ⟨appendVec β 0, norm_appendVec_eq_one hβ_sphere, ?_⟩
    rw [Set.disjoint_left]
    intro y hy_line hyE'
    rw [mem_line_iff] at hy_line
    rcases hy_line with ⟨r, rfl⟩
    have hy_last : (r • appendVec β 0 + z) (Fin.last m) = z (Fin.last m) := by
      simp [appendVec]
    have hy_init : initVec (r • appendVec β 0 + z) = r • β + initVec z := by
      rw [initVec_add, initVec_smul, initVec_appendVec]
    rw [mem_liftCylinderSet_iff, hy_last, hy_init] at hyE'
    rcases hyE' with ⟨_, h_in⟩ | ⟨ht_lo, _⟩ | ⟨ht_hi, _⟩
    · have : r • β + initVec z ∈ line (initVec z) β ∩ E := ⟨add_smul_mem_line _ _ r, h_in⟩
      rw [h_empty] at this
      exact this
    · linarith [ht_mid.1, ht_lo.2]
    · linarith [ht_mid.2, ht_hi.1]
  · by_cases ht_cap :
        z (Fin.last m) ∈ Set.Ioo (-3 / 2 : ℝ) (-1) ∨ z (Fin.last m) ∈ Set.Ioo (1 : ℝ) (3 / 2)
    · have hz₀_not_D : initVec z ∉ convexHull ℝ E := by
        intro hz₀D
        rcases ht_cap with ht_lo | ht_hi
        · exact hz_not_E' (Or.inr (Or.inl ⟨ht_lo, hz₀D⟩))
        · exact hz_not_E' (Or.inr (Or.inr ⟨ht_hi, hz₀D⟩))
      obtain ⟨β, hβ_sphere, hdisj_D⟩ := exists_line_disjoint_of_not_mem_open_convex hm
        (convex_convexHull ℝ E) hE.convexHull hz₀_not_D
      refine ⟨appendVec β 0, norm_appendVec_eq_one hβ_sphere, ?_⟩
      rw [Set.disjoint_left]
      intro y hy_line hyE'
      rw [mem_line_iff] at hy_line
      rcases hy_line with ⟨r, rfl⟩
      have hy_init : initVec (r • appendVec β 0 + z) = r • β + initVec z := by
        rw [initVec_add, initVec_smul, initVec_appendVec]
      rw [mem_liftCylinderSet_iff, hy_init] at hyE'
      rcases hyE' with ⟨_, h_in⟩ | ⟨_, h_in⟩ | ⟨_, h_in⟩
      · exact Set.disjoint_left.mp hdisj_D (add_smul_mem_line _ _ r) (subset_convexHull ℝ E h_in)
      · exact Set.disjoint_left.mp hdisj_D (add_smul_mem_line _ _ r) h_in
      · exact Set.disjoint_left.mp hdisj_D (add_smul_mem_line _ _ r) h_in
    · obtain ⟨β, hβ_sphere⟩ := exists_unitSphere_nonempty (by omega : 1 ≤ m)
      refine ⟨appendVec β 0, norm_appendVec_eq_one hβ_sphere, ?_⟩
      rw [Set.disjoint_left]
      intro y hy_line hyE'
      rw [mem_line_iff] at hy_line
      rcases hy_line with ⟨r, rfl⟩
      have hy_last : (r • appendVec β 0 + z) (Fin.last m) = z (Fin.last m) := by
        simp [appendVec]
      rw [mem_liftCylinderSet_iff, hy_last] at hyE'
      rcases hyE' with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
      · exact ht_mid h1
      · exact ht_cap (Or.inl h2)
      · exact ht_cap (Or.inr h3)

/-- Characterization of the $1$-nonconvexity-point set of the lifted cylinder-cap set:
$(E')^\triangle = E^\triangle \times (-1, 1)$. -/
theorem nonconvexityPoints_liftCylinderSet {m : ℕ} (hm : 3 ≤ m) {E : Set (Euc m)}
    (hE : IsOpen E) (heq : nonsemiconvexityPoints E = nonconvexityPoints E) :
    nonconvexityPoints (liftCylinderSet E) =
      {z : Euc (m + 1) | z (Fin.last m) ∈ Set.Ioo (-1 : ℝ) 1 ∧
        initVec z ∈ nonconvexityPoints E} := by
  apply Set.Subset.antisymm
  · intro z hz
    by_contra hz_not_P'
    have hz_not_E' : z ∉ liftCylinderSet E := nonconvexityPoints_subset_compl _ hz
    obtain ⟨α, hα, hdisj⟩ :=
      exists_horizontal_line_disjoint hm hE (fun h ↦ h.elim hz_not_E' hz_not_P')
    rw [mem_nonconvexityPoints_iff] at hz
    obtain ⟨y, hy_line, hyE'⟩ := hz.2 α hα
    exact Set.disjoint_left.mp hdisj hy_line hyE'
  · exact (prod_slice_subset_nonsemiconvexityPoints hm hE heq).trans
      (nonsemiconvexityPoints_subset_nonconvexityPoints (liftCylinderSet E))

/-- Characterization of the $1$-nonsemiconvexity-point set of the lifted cylinder-cap set:
$(E')^\diamondsuit = E^\triangle \times (-1, 1)$. -/
theorem nonsemiconvexityPoints_liftCylinderSet {m : ℕ} (hm : 3 ≤ m) {E : Set (Euc m)}
    (hE : IsOpen E) (heq : nonsemiconvexityPoints E = nonconvexityPoints E) :
    nonsemiconvexityPoints (liftCylinderSet E) =
      {z : Euc (m + 1) | z (Fin.last m) ∈ Set.Ioo (-1 : ℝ) 1 ∧
        initVec z ∈ nonconvexityPoints E} := by
  apply Set.Subset.antisymm
  · exact (nonsemiconvexityPoints_subset_nonconvexityPoints (liftCylinderSet E)).trans
      (nonconvexityPoints_liftCylinderSet hm hE heq).subset
  · exact prod_slice_subset_nonsemiconvexityPoints hm hE heq

/-- Inductive dimension step for Theorem 5 (`arXiv:2412.01022`, lines 483–519): given an open
set $E \subset \mathbb{R}^m$ ($m \ge 3$) in $(\mathbf{WS}^m_1 \setminus \mathbf{S}^m_1) \cap
(\mathbf{WC}^m_1 \setminus \mathbf{C}^m_1)$ whose nonconvexity-point set $E^\diamondsuit =
E^\triangle$ is connected and non-convex, the lifted set $E' = \mathrm{liftCylinderSet} E
\subset \mathbb{R}^{m+1}$ satisfies the same properties and preserves boundedness/unboundedness
of the nonconvexity-point set. -/
theorem inductive_step_existence {m : ℕ} (hm : 3 ≤ m) {E : Set (Euc m)}
    (hws : IsWeaklyMSemiconvexOpen 1 E)
    (hwc : IsWeaklyMConvexOpen 1 E)
    (heq : nonsemiconvexityPoints E = nonconvexityPoints E)
    (hconn : IsConnected (nonconvexityPoints E))
    (hnconv : ¬ Convex ℝ (nonconvexityPoints E)) :
    let E' := liftCylinderSet E
    IsWeaklyMSemiconvexOpen 1 E' ∧ (nonsemiconvexityPoints E').Nonempty ∧
    IsWeaklyMConvexOpen 1 E' ∧ (nonconvexityPoints E').Nonempty ∧
    nonsemiconvexityPoints E' = nonconvexityPoints E' ∧
    (Bornology.IsBounded (nonconvexityPoints E) ↔ Bornology.IsBounded (nonconvexityPoints E')) ∧
    IsConnected (nonconvexityPoints E') ∧
    ¬ Convex ℝ (nonconvexityPoints E') := by
  dsimp only
  rw [isWeaklyMSemiconvexOpen_one_iff] at hws
  let E' := liftCylinderSet E
  let P' : Set (Euc (m + 1)) :=
    {z : Euc (m + 1) | z (Fin.last m) ∈ Set.Ioo (-1 : ℝ) 1 ∧ initVec z ∈ nonconvexityPoints E}
  have hE'_open : IsOpen E' := isOpen_liftCylinderSet hws.1
  have hP_open : IsOpen (nonconvexityPoints E) := isOpen_nonconvexityPoints hwc
  have hP'_open : IsOpen P' :=
    (isOpen_Ioo.preimage continuous_coord_last).inter (hP_open.preimage continuous_initVec)
  have hsemi_eq : nonsemiconvexityPoints E' = P' :=
    nonsemiconvexityPoints_liftCylinderSet hm hws.1 heq
  have hconv_eq : nonconvexityPoints E' = P' :=
    nonconvexityPoints_liftCylinderSet hm hws.1 heq
  have hwc' : IsWeaklyMConvexOpen 1 E' := by
    rw [isWeaklyMConvexOpen_one_iff]
    refine ⟨hE'_open, fun z hz ↦ ?_⟩
    have hz_not_E' : z ∉ E' := by
      rw [frontier_eq_closure_inter_closure, hE'_open.isClosed_compl.closure_eq] at hz
      exact hz.2
    have hdisj_E'_P' : E' ⊆ P'ᶜ := by
      intro w hwE' hwP'
      rw [← hconv_eq] at hwP'
      exact nonconvexityPoints_subset_compl E' hwP' hwE'
    have hz_not_P' : z ∉ P' := by
      have hz_cl : z ∈ closure E' := frontier_subset_closure hz
      exact closure_minimal hdisj_E'_P' hP'_open.isClosed_compl hz_cl
    exact exists_horizontal_line_disjoint hm hws.1 (fun h ↦ h.elim hz_not_E' hz_not_P')
  have hws' : IsWeaklyMSemiconvexOpen 1 E' := isWeaklyMConvexOpen_one_imp_semiconvex hwc'
  have hP'_ne : P'.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hconn.nonempty
    refine ⟨appendVec x₀ 0, ?_⟩
    simp [P', appendVec_last, initVec_appendVec, hx₀]
  have hbdd :
      Bornology.IsBounded (nonconvexityPoints E) ↔ Bornology.IsBounded (nonconvexityPoints E') := by
    rw [hconv_eq]
    constructor
    · intro hb
      rw [isBounded_iff_forall_norm_le] at hb ⊢
      obtain ⟨R, hR⟩ := hb
      refine ⟨max R 0 + 1, fun z hz ↦ ?_⟩
      have h1 : ‖initVec z‖ ≤ max R 0 := le_trans (hR (initVec z) hz.2) (le_max_left R 0)
      have h2 : |z (Fin.last m)| ≤ 1 := by
        rw [abs_le]
        exact ⟨hz.1.1.le, hz.1.2.le⟩
      linarith [norm_le_norm_initVec_add_abs_last z]
    · intro hb
      rw [isBounded_iff_forall_norm_le] at hb ⊢
      obtain ⟨R, hR⟩ := hb
      refine ⟨R, fun x hx ↦ ?_⟩
      have hmem : appendVec x 0 ∈ P' := by
        simp [P', appendVec_last, initVec_appendVec, hx]
      calc ‖x‖ = ‖initVec (appendVec x 0)‖ := by rw [initVec_appendVec]
        _ ≤ ‖appendVec x 0‖ := norm_initVec_le _
        _ ≤ R := hR (appendVec x 0) hmem
  have hconn' : IsConnected (nonconvexityPoints E') := by
    have hpre : (eucSuccHomeomorph m) ⁻¹' (nonconvexityPoints E ×ˢ Set.Ioo (-1 : ℝ) 1) = P' := by
      ext z
      simp [P', eucSuccHomeomorph, and_comm]
    rw [hconv_eq, ← hpre, (eucSuccHomeomorph m).isConnected_preimage]
    exact hconn.prod (isConnected_Ioo (by norm_num : (-1 : ℝ) < 1))
  have hnconv' : ¬ Convex ℝ (nonconvexityPoints E') := by
    rw [hconv_eq]
    intro hconv
    apply hnconv
    intro x hx y hy a b ha hb hab
    have hx' : appendVec x 0 ∈ P' := by
      simp [P', appendVec_last, initVec_appendVec, hx]
    have hy' : appendVec y 0 ∈ P' := by
      simp [P', appendVec_last, initVec_appendVec, hy]
    have hcomb := hconv hx' hy' ha hb hab
    have hinit : initVec (a • appendVec x 0 + b • appendVec y 0) = a • x + b • y := by
      rw [initVec_add, initVec_smul, initVec_smul, initVec_appendVec, initVec_appendVec]
    rw [Set.mem_ofPred_eq, hinit] at hcomb
    exact hcomb.2
  refine ⟨hws', ?_, hwc', ?_, ?_, hbdd, hconn', hnconv'⟩
  · rwa [hsemi_eq]
  · rwa [hconv_eq]
  · rw [hsemi_eq, hconv_eq]

/-- Theorem 5 (`Osipchuk_arxiv_2024.tex`, Section 2, lines 483–485, bounded case): for every
dimension $n \ge 3$, there exists an open set
$E^n \in (\mathbf{WS}^n_1 \setminus \mathbf{S}^n_1) \cap
(\mathbf{WC}^n_1 \setminus \mathbf{C}^n_1)$
whose $1$-nonsemiconvexity-point set and $1$-nonconvexity-point set coincide and are bounded,
connected, and non-convex. -/
theorem theor_main_bounded {n : ℕ} (hn : 3 ≤ n) :
    ∃ E : Set (Euc n),
      IsWeaklyMSemiconvexOpen 1 E ∧ (nonsemiconvexityPoints E).Nonempty ∧
      IsWeaklyMConvexOpen 1 E ∧ (nonconvexityPoints E).Nonempty ∧
      nonsemiconvexityPoints E = nonconvexityPoints E ∧
      Bornology.IsBounded (nonconvexityPoints E) ∧
      IsConnected (nonconvexityPoints E) ∧
      ¬ Convex ℝ (nonconvexityPoints E) := by
  induction n, hn using Nat.le_induction with
  | base => exact lemm2
  | succ m hm ih =>
    rcases ih with ⟨E, hws, _, hwc, _, heq, hbdd, hconn, hnconv⟩
    have hstep := inductive_step_existence hm hws hwc heq hconn hnconv
    exact ⟨liftCylinderSet E, hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1,
      hstep.2.2.2.2.1, hstep.2.2.2.2.2.1.mp hbdd, hstep.2.2.2.2.2.2.1, hstep.2.2.2.2.2.2.2⟩

/-- Theorem 5 (`Osipchuk_arxiv_2024.tex`, Section 2, lines 483–485, unbounded case): for every
dimension $n \ge 3$, there exists an open set
$E^n \in (\mathbf{WS}^n_1 \setminus \mathbf{S}^n_1) \cap
(\mathbf{WC}^n_1 \setminus \mathbf{C}^n_1)$
whose $1$-nonsemiconvexity-point set and $1$-nonconvexity-point set coincide and are unbounded,
connected, and non-convex. -/
theorem theor_main_unbounded {n : ℕ} (hn : 3 ≤ n) :
    ∃ E : Set (Euc n),
      IsWeaklyMSemiconvexOpen 1 E ∧ (nonsemiconvexityPoints E).Nonempty ∧
      IsWeaklyMConvexOpen 1 E ∧ (nonconvexityPoints E).Nonempty ∧
      nonsemiconvexityPoints E = nonconvexityPoints E ∧
      ¬ Bornology.IsBounded (nonconvexityPoints E) ∧
      IsConnected (nonconvexityPoints E) ∧
      ¬ Convex ℝ (nonconvexityPoints E) := by
  induction n, hn using Nat.le_induction with
  | base => exact lemm7
  | succ m hm ih =>
    rcases ih with ⟨E, hws, _, hwc, _, heq, hubdd, hconn, hnconv⟩
    have hstep := inductive_step_existence hm hws hwc heq hconn hnconv
    exact ⟨liftCylinderSet E, hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1,
      hstep.2.2.2.2.1, fun hb ↦ hubdd (hstep.2.2.2.2.2.1.mpr hb),
      hstep.2.2.2.2.2.2.1, hstep.2.2.2.2.2.2.2⟩

end Papers.arxiv_2412_01022
