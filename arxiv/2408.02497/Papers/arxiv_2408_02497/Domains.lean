module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan-Esteban Suarez Cardona, Shashank
   Reddy, Michael Hecht, "Hybrid Surrogate Models: Circumventing Gibbs Phenomenon for Partial
   Differential Equations with Finite Shock-Type Discontinuities", arXiv:2408.02497 (v1),
   https://arxiv.org/abs/2408.02497. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_02497/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.BoundedVariation.Space

/-!
# Hybrid Surrogate Models: Space-Time Domains, Shock Surfaces, and Jump Spaces

This module formalizes the geometric domains, $C^1$ shock hypergraphs, level-set regularity,
Heaviside jump functions, subdomain partitions, multi-jump bounded-variation spaces
$M_l(\mathcal{B})$, and stitching map $\Phi$ from Sections 1.1, 1.2, and 3 of
`arXiv:2408.02497v1`.

## Main declarations

* `Papers.arxiv_2408_02497.openCube`, `closedCube`, `timeOpen`, `spaceTimeBox`,
  `closedSpaceTimeBox`: spatial hypercube $\Omega = (-1, 1)^d$, temporal interval $(0, T)$,
  and space-time cylinder $\mathcal{B} = \Omega \times (0, T)$ on canonical `EuclideanSpace`
  carriers.
* `Papers.arxiv_2408_02497.IsShockSurface`, `shockLevelFun`, `shockGraph`,
  `fderiv_shockLevelFun_ne_zero`: $C^1$ shock hypergraphs $S_i = \{(x, t) \in
  \overline{\mathcal{B}} : t = s_i(x)\}$ and automatic non-vanishing of the level-set gradient
  $\nabla_{x,t}(s_i(x) - t) \neq 0$.
* `Papers.arxiv_2408_02497.heavisideShock`, `heavisideSum`, `subDomainMinus`, `subDomainPlus`:
  hypergraph Heaviside function $H_{s_i}(x, t)$, multi-shock linear combination
  $\mathfrak{h}^T H_{\mathbb{S}}$, and subdomain partition $\mathcal{B} = U_-(s) \sqcup U_+(s)$.
* `Papers.arxiv_2408_02497.MemJumpSpaceWith`, `MemJumpSpace`, `stitchMap`: space
  $M_l(\mathcal{B}) \subseteq BV(\mathcal{B})$ (built on `TauCeti.MemBV`) and stitching map
  $\Phi$ subtracting jump discontinuities.

## Source correspondence

* `Main.tex`, lines 194–210.
* `Main.tex`, line 247 (stitching map $\Phi$).
* `Main.tex`, lines 312–315 ($U_-(s)$ and $U_+(s)$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02497

open MeasureTheory Set TopologicalSpace
open scoped ContDiff

/-! ### Space-time coordinates and domain geometry -/

/-- Continuous linear projection from space-time $\mathbb{R}^{d+1}$ onto the spatial coordinates
$\mathbb{R}^d$. -/
noncomputable def spaceProj (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin d ↦
      (EuclideanSpace.proj i.castSucc : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ))

theorem spaceProj_def (d : ℕ) :
    spaceProj d =
      (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin d ↦
          (EuclideanSpace.proj i.castSucc : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ)) := by
  rfl

@[simp]
theorem spaceProj_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    spaceProj d z i = z i.castSucc := by
  rfl

/-- Continuous linear projection from space-time $\mathbb{R}^{d+1}$ onto the temporal coordinate
$t \in \mathbb{R}$ (indexed at `Fin.last d`). -/
noncomputable def timeProj (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ :=
  EuclideanSpace.proj (Fin.last d)

theorem timeProj_def (d : ℕ) :
    timeProj d = (EuclideanSpace.proj (Fin.last d) : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ) := by
  rfl

theorem timeProj_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) :
    timeProj d z = z (Fin.last d) := by
  rfl

/-- Space-time point $(x, t) \in \mathbb{R}^{d+1}$ assembled from $x \in \mathbb{R}^d$ and
$t \in \mathbb{R}$. -/
noncomputable def spaceTimePoint {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  (WithLp.equiv 2 (Fin (d + 1) → ℝ)).symm (Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ x i) t)

theorem spaceTimePoint_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    spaceTimePoint x t =
      (WithLp.equiv 2 (Fin (d + 1) → ℝ)).symm (Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ x i) t) := by
  rfl

@[simp]
theorem spaceTimePoint_castSucc {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (i : Fin d) :
    spaceTimePoint x t i.castSucc = x i := by
  simp [spaceTimePoint]

@[simp]
theorem spaceTimePoint_last {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    spaceTimePoint x t (Fin.last d) = t := by
  simp [spaceTimePoint]

@[simp]
theorem spaceProj_spaceTimePoint {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    spaceProj d (spaceTimePoint x t) = x := by
  ext i
  simp

@[simp]
theorem timeProj_spaceTimePoint {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    timeProj d (spaceTimePoint x t) = t := by
  rw [timeProj_apply, spaceTimePoint_last]

@[simp]
theorem spaceTimePoint_spaceProj_timeProj {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) :
    spaceTimePoint (spaceProj d z) (timeProj d z) = z := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp [timeProj_apply]
  · intro i
    simp

theorem contDiff_spaceTimePoint {d : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ spaceTimePoint p.1 p.2) := by
  rw [← (EuclideanSpace.equiv (Fin (d + 1)) ℝ).comp_contDiff_iff]
  rw [contDiff_pi]
  intro j
  refine Fin.lastCases ?_ ?_ j
  · simpa [EuclideanSpace.equiv] using (contDiff_snd : ContDiff ℝ n Prod.snd)
  · intro i
    have hi : ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff
    have hcomp : ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.1 i) :=
      hi.comp contDiff_fst
    simpa [EuclideanSpace.equiv] using hcomp

theorem continuous_spaceTimePoint {d : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ spaceTimePoint p.1 p.2) :=
  (contDiff_spaceTimePoint (n := 0)).continuous

/-- Point in 1D Euclidean space $\mathbb{R}^1$ corresponding to scalar $x \in \mathbb{R}$. -/
noncomputable def point1D (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 x

theorem point1D_def (x : ℝ) : point1D x = EuclideanSpace.single 0 x := by
  rfl

@[simp]
theorem point1D_apply_zero (x : ℝ) : point1D x 0 = x := by
  simp [point1D]

/-- Point $(x, t)$ in 2D space-time $\mathbb{R}^2$ for the $d = 1$ setting. -/
noncomputable def spaceTime1D (x t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  spaceTimePoint (point1D x) t

theorem spaceTime1D_def (x t : ℝ) : spaceTime1D x t = spaceTimePoint (point1D x) t := by
  rfl

@[simp]
theorem spaceTime1D_zero (x t : ℝ) : spaceTime1D x t 0 = x := by
  simpa [spaceTime1D] using spaceTimePoint_castSucc (point1D x) t 0

@[simp]
theorem spaceTime1D_one (x t : ℝ) : spaceTime1D x t 1 = t := by
  change spaceTimePoint (point1D x) t (Fin.last 1) = t
  exact spaceTimePoint_last (point1D x) t

@[simp]
theorem spaceProj_spaceTime1D (x t : ℝ) : spaceProj 1 (spaceTime1D x t) = point1D x := by
  simp [spaceTime1D]

@[simp]
theorem timeProj_spaceTime1D (x t : ℝ) : timeProj 1 (spaceTime1D x t) = t := by
  rw [spaceTime1D_def, timeProj_spaceTimePoint]

/-- Unit spatial basis vector $e_x = (1, 0)$ in 2D space-time. -/
noncomputable def eSpace1D : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 1

theorem eSpace1D_def : eSpace1D = EuclideanSpace.single 0 1 := by
  rfl

/-- Unit temporal basis vector $e_t = (0, 1)$ in 2D space-time. -/
noncomputable def eTime1D : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 1 1

theorem eTime1D_def : eTime1D = EuclideanSpace.single 1 1 := by
  rfl

/-- Open spatial hypercube $\Omega = (-1, 1)^d \subseteq \mathbb{R}^d$. -/
def openCube (d : ℕ) : Opens (EuclideanSpace ℝ (Fin d)) where
  carrier := {x | ∀ i : Fin d, x i ∈ Ioo (-1 : ℝ) 1}
  is_open' := by
    have heq :
        {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Ioo (-1 : ℝ) 1} =
          ⋂ i : Fin d,
            (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ⁻¹' Ioo (-1 : ℝ) 1 := by
      ext x
      simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Ioo.preimage (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous

@[simp]
theorem mem_openCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ openCube d ↔ ∀ i : Fin d, x i ∈ Ioo (-1 : ℝ) 1 := by
  rfl

/-- Closed spatial hypercube $\overline{\Omega} = [-1, 1]^d \subseteq \mathbb{R}^d$. -/
def closedCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Icc (-1 : ℝ) 1}

theorem closedCube_def (d : ℕ) :
    closedCube d = {x | ∀ i : Fin d, x i ∈ Icc (-1 : ℝ) 1} := by
  rfl

@[simp]
theorem mem_closedCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedCube d ↔ ∀ i : Fin d, x i ∈ Icc (-1 : ℝ) 1 := by
  rfl

theorem openCube_subset_closedCube (d : ℕ) : (openCube d : Set _) ⊆ closedCube d :=
  fun _ hx i ↦ Ioo_subset_Icc_self (hx i)

theorem isClosed_closedCube (d : ℕ) : IsClosed (closedCube d) := by
  have heq :
      closedCube d =
        ⋂ i : Fin d,
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ⁻¹' Icc (-1 : ℝ) 1 := by
    ext x
    simp [closedCube]
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_Icc.preimage (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous

theorem isCompact_closedCube (d : ℕ) : IsCompact (closedCube d) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_closedCube d) ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Real.sqrt d, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc
    ∑ i : Fin d, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi : |x i| ≤ 1 := abs_le.mpr (hx i)
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (x i)]
    _ = d := by simp

/-- Open temporal interval $(0, T) \subseteq \mathbb{R}$. -/
def timeOpen (T : ℝ) : Opens ℝ :=
  ⟨Ioo 0 T, isOpen_Ioo⟩

@[simp]
theorem mem_timeOpen_iff {T t : ℝ} : t ∈ timeOpen T ↔ t ∈ Ioo 0 T := by
  rfl

/-- Open space-time cylinder $\mathcal{B} = \Omega \times (0, T) \subseteq \mathbb{R}^{d+1}$. -/
def spaceTimeBox (d : ℕ) (T : ℝ) : Opens (EuclideanSpace ℝ (Fin (d + 1))) where
  carrier := {z | spaceProj d z ∈ openCube d ∧ timeProj d z ∈ Ioo 0 T}
  is_open' :=
    ((openCube d).isOpen.preimage (spaceProj d).continuous).inter
      (isOpen_Ioo.preimage (timeProj d).continuous)

@[simp]
theorem mem_spaceTimeBox_iff {d : ℕ} {T : ℝ} {z : EuclideanSpace ℝ (Fin (d + 1))} :
    z ∈ spaceTimeBox d T ↔ spaceProj d z ∈ openCube d ∧ timeProj d z ∈ Ioo 0 T := by
  rfl

theorem spaceTimePoint_mem_spaceTimeBox_iff {d : ℕ} {T : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {t : ℝ} :
    spaceTimePoint x t ∈ spaceTimeBox d T ↔ x ∈ openCube d ∧ t ∈ Ioo 0 T := by
  simp

/-- Closed space-time cylinder $\overline{\mathcal{B}} = [-1, 1]^d \times [0, T] \subseteq
\mathbb{R}^{d+1}$. -/
def closedSpaceTimeBox (d : ℕ) (T : ℝ) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {z | spaceProj d z ∈ closedCube d ∧ timeProj d z ∈ Icc 0 T}

theorem closedSpaceTimeBox_def (d : ℕ) (T : ℝ) :
    closedSpaceTimeBox d T = {z | spaceProj d z ∈ closedCube d ∧ timeProj d z ∈ Icc 0 T} := by
  rfl

@[simp]
theorem mem_closedSpaceTimeBox_iff {d : ℕ} {T : ℝ} {z : EuclideanSpace ℝ (Fin (d + 1))} :
    z ∈ closedSpaceTimeBox d T ↔ spaceProj d z ∈ closedCube d ∧ timeProj d z ∈ Icc 0 T := by
  rfl

theorem spaceTimePoint_mem_closedSpaceTimeBox_iff {d : ℕ} {T : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {t : ℝ} :
    spaceTimePoint x t ∈ closedSpaceTimeBox d T ↔ x ∈ closedCube d ∧ t ∈ Icc 0 T := by
  simp

theorem spaceTimeBox_subset_closedSpaceTimeBox (d : ℕ) (T : ℝ) :
    (spaceTimeBox d T : Set _) ⊆ closedSpaceTimeBox d T :=
  fun _ hz ↦ ⟨openCube_subset_closedCube d hz.1, Ioo_subset_Icc_self hz.2⟩

theorem isClosed_closedSpaceTimeBox (d : ℕ) (T : ℝ) : IsClosed (closedSpaceTimeBox d T) :=
  ((isClosed_closedCube d).preimage (spaceProj d).continuous).inter
    (isClosed_Icc.preimage (timeProj d).continuous)

theorem isCompact_closedSpaceTimeBox (d : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    IsCompact (closedSpaceTimeBox d T) := by
  have heq : closedSpaceTimeBox d T =
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ spaceTimePoint p.1 p.2) ''
        (closedCube d ×ˢ Icc 0 T) := by
    ext z
    constructor
    · intro hz
      exact ⟨(spaceProj d z, timeProj d z), hz, spaceTimePoint_spaceProj_timeProj z⟩
    · rintro ⟨⟨x, t⟩, hxt, rfl⟩
      simpa using hxt
  rw [heq]
  have _ : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, left_mem_Icc.mpr hT⟩⟩
  exact ((isCompact_closedCube d).prod isCompact_Icc).image continuous_spaceTimePoint

/-! ### Shock surfaces, level sets, Heaviside jumps, and stitching map -/

/-- A $C^1$ shock surface parametrization $s : \overline{\Omega} \to [0, T]$ in the sense of
Section 1.1 (`Main.tex`, line 198). -/
def IsShockSurface (d : ℕ) (T : ℝ) (s : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiffOn ℝ 1 s (closedCube d) ∧ MapsTo s (closedCube d) (Icc 0 T)

theorem isShockSurface_def (d : ℕ) (T : ℝ) (s : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsShockSurface d T s =
      (ContDiffOn ℝ 1 s (closedCube d) ∧ MapsTo s (closedCube d) (Icc 0 T)) := by
  rfl

@[simp]
theorem isShockSurface_iff {d : ℕ} {T : ℝ} {s : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsShockSurface d T s ↔
      ContDiffOn ℝ 1 s (closedCube d) ∧ MapsTo s (closedCube d) (Icc 0 T) := by
  rfl

/-- Level-set function $L(x, t) = s(x) - t$ defining the shock hypergraph (`Main.tex`, line 198). -/
noncomputable def shockLevelFun {d : ℕ} (s : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  s (spaceProj d z) - timeProj d z

theorem shockLevelFun_def {d : ℕ} (s : EuclideanSpace ℝ (Fin d) → ℝ) :
    shockLevelFun s = fun z ↦ s (spaceProj d z) - timeProj d z := by
  rfl

@[simp]
theorem shockLevelFun_apply {d : ℕ} (s : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) :
    shockLevelFun s z = s (spaceProj d z) - timeProj d z := by
  rfl

/-- Shock hypergraph $S = \{(x, t) \in \overline{\mathcal{B}} : t = s(x)\}$ (`Main.tex`,
line 198). -/
def shockGraph (d : ℕ) (T : ℝ) (s : EuclideanSpace ℝ (Fin d) → ℝ) :
    Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {z ∈ closedSpaceTimeBox d T | timeProj d z = s (spaceProj d z)}

theorem shockGraph_def (d : ℕ) (T : ℝ) (s : EuclideanSpace ℝ (Fin d) → ℝ) :
    shockGraph d T s = {z ∈ closedSpaceTimeBox d T | timeProj d z = s (spaceProj d z)} := by
  rfl

@[simp]
theorem mem_shockGraph_iff {d : ℕ} {T : ℝ} {s : EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin (d + 1))} :
    z ∈ shockGraph d T s ↔ z ∈ closedSpaceTimeBox d T ∧ timeProj d z = s (spaceProj d z) := by
  rfl

/-- The shock hypergraph $S$ is the zero level set $L^{-1}(0) \cap \overline{\mathcal{B}}$ of
`shockLevelFun s` (`Main.tex`, line 198). -/
theorem shockGraph_eq_levelZero (d : ℕ) (T : ℝ) (s : EuclideanSpace ℝ (Fin d) → ℝ) :
    shockGraph d T s = closedSpaceTimeBox d T ∩ shockLevelFun s ⁻¹' {0} := by
  ext z
  simp only [mem_shockGraph_iff, mem_inter_iff, mem_preimage, mem_singleton_iff,
    shockLevelFun_apply]
  exact ⟨fun ⟨hz, h⟩ ↦ ⟨hz, by linarith⟩, fun ⟨hz, h⟩ ↦ ⟨hz, by linarith⟩⟩

/-- Regularity of the graph level-set function (`Main.tex`, line 198): whenever $s$ is
differentiable at the spatial projection of $z$, the space-time Fréchet derivative of
$L(x, t) = s(x) - t$ at $z$ is nonzero because its temporal directional derivative is $-1$. -/
theorem fderiv_shockLevelFun_ne_zero {d : ℕ} {s : EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin (d + 1))} (hs : DifferentiableAt ℝ s (spaceProj d z)) :
    fderiv ℝ (shockLevelFun s) z ≠ 0 := by
  have hcomp : HasFDerivAt (fun w ↦ s (spaceProj d w))
      ((fderiv ℝ s (spaceProj d z)).comp (spaceProj d)) z :=
    hs.hasFDerivAt.comp z (spaceProj d).hasFDerivAt
  have hL : HasFDerivAt (shockLevelFun s)
      ((fderiv ℝ s (spaceProj d z)).comp (spaceProj d) - timeProj d) z :=
    hcomp.sub (timeProj d).hasFDerivAt
  intro hzero
  have eval_et := congrArg (fun L : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ ↦
    L (spaceTimePoint (0 : EuclideanSpace ℝ (Fin d)) 1)) (hL.fderiv.symm.trans hzero)
  simp [timeProj_apply] at eval_et

/-- Hypergraph Heaviside function $H_s(x, t) = 1$ if $t \le s(x)$ and $0$ if $t > s(x)$
(`\label{eq:HS}`, `Main.tex`, lines 201–206). -/
noncomputable def heavisideShock {d : ℕ} (s : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  if timeProj d z ≤ s (spaceProj d z) then 1 else 0

theorem heavisideShock_def {d : ℕ} (s : EuclideanSpace ℝ (Fin d) → ℝ) :
    heavisideShock s = fun z ↦ if timeProj d z ≤ s (spaceProj d z) then 1 else 0 := by
  rfl

theorem heavisideShock_apply {d : ℕ} (s : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) :
    heavisideShock s z = if timeProj d z ≤ s (spaceProj d z) then 1 else 0 := by
  rfl

@[simp]
theorem heavisideShock_of_le {d : ℕ} {s : EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin (d + 1))} (h : timeProj d z ≤ s (spaceProj d z)) :
    heavisideShock s z = 1 := by
  rw [heavisideShock_apply]
  split_ifs
  rfl

@[simp]
theorem heavisideShock_of_gt {d : ℕ} {s : EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin (d + 1))} (h : s (spaceProj d z) < timeProj d z) :
    heavisideShock s z = 0 := by
  rw [heavisideShock_apply]
  split_ifs with hle
  · exact absurd h (not_lt_of_ge hle)
  · rfl

theorem heavisideShock_nonneg {d : ℕ} (s : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) : 0 ≤ heavisideShock s z := by
  rw [heavisideShock_apply]
  split_ifs <;> norm_num

theorem heavisideShock_le_one {d : ℕ} (s : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) : heavisideShock s z ≤ 1 := by
  rw [heavisideShock_apply]
  split_ifs <;> norm_num

theorem abs_heavisideShock_le_one {d : ℕ} (s : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) : |heavisideShock s z| ≤ 1 :=
  abs_le.mpr ⟨by linarith [heavisideShock_nonneg s z], heavisideShock_le_one s z⟩

/-- Lower space-time subdomain $U_-(s) = \{(x, t) \in \mathcal{B} : t \le s(x)\}$ (`Main.tex`,
line 313). -/
def subDomainMinus (d : ℕ) (T : ℝ) (s : EuclideanSpace ℝ (Fin d) → ℝ) :
    Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {z ∈ (spaceTimeBox d T : Set _) | timeProj d z ≤ s (spaceProj d z)}

@[simp]
theorem mem_subDomainMinus_iff {d : ℕ} {T : ℝ} {s : EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin (d + 1))} :
    z ∈ subDomainMinus d T s ↔ z ∈ spaceTimeBox d T ∧ timeProj d z ≤ s (spaceProj d z) := by
  rfl

/-- Upper space-time subdomain $U_+(s) = \{(x, t) \in \mathcal{B} : t > s(x)\}$ (`Main.tex`,
line 314). -/
def subDomainPlus (d : ℕ) (T : ℝ) (s : EuclideanSpace ℝ (Fin d) → ℝ) :
    Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {z ∈ (spaceTimeBox d T : Set _) | s (spaceProj d z) < timeProj d z}

@[simp]
theorem mem_subDomainPlus_iff {d : ℕ} {T : ℝ} {s : EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin (d + 1))} :
    z ∈ subDomainPlus d T s ↔ z ∈ spaceTimeBox d T ∧ s (spaceProj d z) < timeProj d z := by
  rfl

/-- The subdomains $U_-(s)$ and $U_+(s)$ partition $\mathcal{B}$. -/
theorem subDomainMinus_union_subDomainPlus (d : ℕ) (T : ℝ) (s : EuclideanSpace ℝ (Fin d) → ℝ) :
    subDomainMinus d T s ∪ subDomainPlus d T s = (spaceTimeBox d T : Set _) := by
  ext z
  simp only [mem_union, mem_subDomainMinus_iff, mem_subDomainPlus_iff, SetLike.mem_coe]
  exact ⟨fun h ↦ h.elim And.left And.left,
    fun hz ↦ (le_or_gt (timeProj d z) (s (spaceProj d z))).imp (fun h ↦ ⟨hz, h⟩)
      (fun h ↦ ⟨hz, h⟩)⟩

/-- The subdomains $U_-(s)$ and $U_+(s)$ are disjoint. -/
theorem disjoint_subDomainMinus_subDomainPlus (d : ℕ) (T : ℝ) (s : EuclideanSpace ℝ (Fin d) → ℝ) :
    Disjoint (subDomainMinus d T s) (subDomainPlus d T s) :=
  Set.disjoint_left.mpr fun _ hz₁ hz₂ ↦ not_lt_of_ge hz₁.2 hz₂.2

/-- Union $\mathbf{S} = \bigcup_{i=1}^l S_i$ of $l$ shock hypergraphs (`Main.tex`, line 207). -/
def shockUnion (d : ℕ) (T : ℝ) {l : ℕ} (S : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) :
    Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  ⋃ i : Fin l, shockGraph d T (S i)

theorem shockUnion_def (d : ℕ) (T : ℝ) {l : ℕ} (S : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) :
    shockUnion d T S = ⋃ i : Fin l, shockGraph d T (S i) := by
  rfl

/-- Weighted linear combination $\mathfrak{h}^T H_{\mathbb{S}} = \sum_{i=1}^l h_i H_{s_i}$ of
Heaviside shock functions (`Main.tex`, line 207). -/
noncomputable def heavisideSum {d l : ℕ} (S : Fin l → EuclideanSpace ℝ (Fin d) → ℝ)
    (h : Fin l → ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  ∑ i : Fin l, h i * heavisideShock (S i) z

theorem heavisideSum_def {d l : ℕ} (S : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (h : Fin l → ℝ) :
    heavisideSum S h = fun z ↦ ∑ i : Fin l, h i * heavisideShock (S i) z := by
  rfl

@[simp]
theorem heavisideSum_apply {d l : ℕ} (S : Fin l → EuclideanSpace ℝ (Fin d) → ℝ)
    (h : Fin l → ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    heavisideSum S h z = ∑ i : Fin l, h i * heavisideShock (S i) z := by
  rfl

@[simp]
theorem heavisideSum_zero_shocks {d : ℕ} (S : Fin 0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (h : Fin 0 → ℝ) : heavisideSum S h = 0 := by
  ext z
  simp

theorem measurable_heavisideShock {d : ℕ} {s : EuclideanSpace ℝ (Fin d) → ℝ} (hs : Measurable s) :
    Measurable (heavisideShock s) := by
  rw [heavisideShock_def]
  exact Measurable.ite
    (measurableSet_le (timeProj d).continuous.measurable
      (hs.comp (spaceProj d).continuous.measurable))
    measurable_const measurable_const

theorem measurableSet_subDomainMinus {d : ℕ} (T : ℝ) {s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : Measurable s) :
    MeasurableSet (subDomainMinus d T s) :=
  (spaceTimeBox d T).isOpen.measurableSet.inter
    (measurableSet_le (timeProj d).continuous.measurable
      (hs.comp (spaceProj d).continuous.measurable))

theorem measurableSet_subDomainPlus {d : ℕ} (T : ℝ) {s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : Measurable s) :
    MeasurableSet (subDomainPlus d T s) :=
  (spaceTimeBox d T).isOpen.measurableSet.inter
    (measurableSet_lt (hs.comp (spaceProj d).continuous.measurable)
      (timeProj d).continuous.measurable)

theorem heavisideSum_single {d : ℕ} (s : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) :
    heavisideSum (fun _ : Fin 1 ↦ s) (fun _ : Fin 1 ↦ h) z = h * heavisideShock s z := by
  simp

/-- Membership in $M_l(\mathcal{B})$ with prescribed shock surfaces $\mathbb{S}$ (`Main.tex`,
lines 208–210): $f \in BV(\mathcal{B})$ and $f = g + \mathfrak{h}^T H_{\mathbb{S}}$ on
$\mathcal{B}$ for some $g \in C^0(\mathcal{B})$ and heights $\mathfrak{h} \in \mathbb{R}^l$. -/
def MemJumpSpaceWith (d : ℕ) (T : ℝ) {l : ℕ} (S : Fin l → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) : Prop :=
  TauCeti.MemBV volume (spaceTimeBox d T) f ∧
    ∃ (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (h : Fin l → ℝ),
      ContinuousOn g (spaceTimeBox d T) ∧ EqOn f (g + heavisideSum S h) (spaceTimeBox d T)

theorem memJumpSpaceWith_def (d : ℕ) (T : ℝ) {l : ℕ} (S : Fin l → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    MemJumpSpaceWith d T S f =
      (TauCeti.MemBV volume (spaceTimeBox d T) f ∧
        ∃ (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (h : Fin l → ℝ),
          ContinuousOn g (spaceTimeBox d T) ∧
            EqOn f (g + heavisideSum S h) (spaceTimeBox d T)) := by
  rfl

@[simp]
theorem memJumpSpaceWith_iff {d : ℕ} {T : ℝ} {l : ℕ} {S : Fin l → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} :
    MemJumpSpaceWith d T S f ↔
      TauCeti.MemBV volume (spaceTimeBox d T) f ∧
        ∃ (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (h : Fin l → ℝ),
          ContinuousOn g (spaceTimeBox d T) ∧
            EqOn f (g + heavisideSum S h) (spaceTimeBox d T) := by
  rfl

/-- Space $M_l(\mathcal{B})$ of bounded-variation functions on $\mathcal{B}$ with $l$ jump
discontinuities along $C^1$ shock hypergraphs (`Main.tex`, lines 208–210). -/
def MemJumpSpace (d : ℕ) (T : ℝ) (l : ℕ) (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) : Prop :=
  ∃ S : Fin l → EuclideanSpace ℝ (Fin d) → ℝ,
    (∀ i, IsShockSurface d T (S i)) ∧ MemJumpSpaceWith d T S f

theorem memJumpSpace_def (d : ℕ) (T : ℝ) (l : ℕ) (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    MemJumpSpace d T l f =
      (∃ S : Fin l → EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ i, IsShockSurface d T (S i)) ∧ MemJumpSpaceWith d T S f) := by
  rfl

@[simp]
theorem memJumpSpace_iff {d : ℕ} {T : ℝ} {l : ℕ} {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} :
    MemJumpSpace d T l f ↔
      ∃ S : Fin l → EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ i, IsShockSurface d T (S i)) ∧ MemJumpSpaceWith d T S f := by
  rfl

/-- Stitching map $\Phi_{\mathbb{S}, \mathfrak{h}}(f) = f - \mathfrak{h}^T H_{\mathbb{S}}$
subtracting the jump discontinuities to recover the continuous component (`Main.tex`, line 247). -/
noncomputable def stitchMap {d l : ℕ} (S : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (h : Fin l → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) : EuclideanSpace ℝ (Fin (d + 1)) → ℝ :=
  f - heavisideSum S h

theorem stitchMap_def {d l : ℕ} (S : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (h : Fin l → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    stitchMap S h f = f - heavisideSum S h := by
  rfl

@[simp]
theorem stitchMap_apply {d l : ℕ} (S : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (h : Fin l → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    stitchMap S h f z = f z - heavisideSum S h z := by
  rfl

@[simp]
theorem stitchMap_add_heavisideSum {d l : ℕ} (S : Fin l → EuclideanSpace ℝ (Fin d) → ℝ)
    (h : Fin l → ℝ) (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    stitchMap S h (g + heavisideSum S h) = g := by
  rw [stitchMap_def]
  exact add_sub_cancel_right g (heavisideSum S h)

/-- Subtracting matching jump discontinuities via `stitchMap` produces a continuous function on
$\mathcal{B}$ (`Main.tex`, line 247). -/
theorem continuousOn_stitchMap {d l : ℕ} {T : ℝ} {S : Fin l → EuclideanSpace ℝ (Fin d) → ℝ}
    {h : Fin l → ℝ} {f g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hg : ContinuousOn g (spaceTimeBox d T))
    (hf : EqOn f (g + heavisideSum S h) (spaceTimeBox d T)) :
    ContinuousOn (stitchMap S h f) (spaceTimeBox d T) := by
  refine hg.congr fun z hz ↦ ?_
  simp [hf hz]

end Papers.arxiv_2408_02497

end
