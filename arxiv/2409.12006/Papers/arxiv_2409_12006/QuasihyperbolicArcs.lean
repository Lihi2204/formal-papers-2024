module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongjun Liu, Ling Xia, Shasha Yan,
   "Quasihyperbolic metric and Gromov hyperbolic spaces I", arXiv:2409.12006,
   https://arxiv.org/abs/2409.12006. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GromovHyperbolicDomains.QuasihyperbolicSpace
public import PaperLib.Topology.MetricSpace.GromovBoundary.Compactification
public import PaperLib.Topology.MetricSpace.GromovBoundary.VisualMetric

/-!
# Quasihyperbolic Gromov Hyperbolic Spaces, Short Arcs, and Length Maps

This module formalizes Sections 1 and 2 of Hongjun Liu, Ling Xia, and Shasha Yan,
*Quasihyperbolic metric and Gromov hyperbolic spaces I* (`arXiv:2409.12006`), on canonical
quasihyperbolic and Gromov-hyperbolic carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Quasihyperbolic domain points (`QuasihyperbolicPoint`)**: points of an open connected proper
  subset $s \subsetneq E$ of a real normed space $E$, equipped via
  `Metric.quasihyperbolicMetricSpace` with the quasihyperbolic metric $k_s(x, y)$ so that
  `Metric.gromovProduct`, `Metric.IsGromovHyperbolicWith`, `Metric.IsGromovHyperbolic`,
  `Metric.GromovBoundary`, `Metric.GromovCompactification`, `Metric.boundaryGromovProduct`, and
  `Metric.extGromovProduct` apply directly.
- **Gromov sequences and boundary equivalence**: equivalence between single-index convergence
  $(x_i \mid y_i)_\omega \to \infty$ and double-index convergence `Metric.GromovSeqEquiv`,
  basepoint independence of Gromov sequences, and `Setoid` equivalence on Gromov sequences.
- **Quasihyperbolic arcs (`QuasihyperbolicArc`), $h$-short arcs (`IsQuasihyperbolicShortArc`), and
  length maps (`IsLengthMap`)**: injective piecewise-$C^1$ arcs parametrized by quasihyperbolic
  arc length on $[0, L]$, closed subarcs $\alpha|_{[u, v]}$, subarc length additivity, forward and
  orientation-reversing length maps, and endpoint uniqueness.
- **Short-arc Gromov product estimate and subarc inheritance**:
  $k_s(x, z) - h / 2 \le (z \mid y)_x \le k_s(x, z)$ for every point $z$ on a quasihyperbolic
  $h$-short arc $\gamma : x \curvearrowright y$, and preservation of $h$-shortness on every
  subarc $\gamma|_{[y_1, y_2]}$.

## Main declarations

- `Papers.arxiv_2409_12006.QuasihyperbolicPoint`: point wrapper on an open connected proper
  domain $s \subsetneq E$ carrying the scoped quasihyperbolic `MetricSpace` instance.
- `Papers.arxiv_2409_12006.gromovSeqEquiv_iff_tendsto_diag`: equivalence of single-index and
  double-index Gromov sequence equivalence in Gromov hyperbolic spaces.
- `Papers.arxiv_2409_12006.QuasihyperbolicArc`,
  `Papers.arxiv_2409_12006.QuasihyperbolicArc.carrier`,
  `Papers.arxiv_2409_12006.QuasihyperbolicArc.coord`,
  `Papers.arxiv_2409_12006.QuasihyperbolicArc.pointAt`,
  `Papers.arxiv_2409_12006.QuasihyperbolicArc.subarc`,
  `Papers.arxiv_2409_12006.QuasihyperbolicArc.subarcLength`: quasihyperbolic arc-length
  parametrized simple arcs, subarcs, and subarc length API.
- `Papers.arxiv_2409_12006.IsQuasihyperbolicShortArc`: quasihyperbolic $h$-shortness predicate
  $l_{k_s}(\gamma) \le k_s(x, y) + h$.
- `Papers.arxiv_2409_12006.IsLengthMap`,
  `Papers.arxiv_2409_12006.QuasihyperbolicArc.forwardLengthMap`,
  `Papers.arxiv_2409_12006.QuasihyperbolicArc.reverseLengthMap`: length-preserving maps between
  quasihyperbolic arcs.
- `Papers.arxiv_2409_12006.IsQuasihyperbolicShortArc.dist_sub_half_le_gromovProduct`,
  `Papers.arxiv_2409_12006.IsQuasihyperbolicShortArc.gromovProduct_le_dist`: Gromov product
  sandwich along a quasihyperbolic $h$-short arc.
- `Papers.arxiv_2409_12006.IsQuasihyperbolicShortArc.subarc`: every subarc of a quasihyperbolic
  $h$-short arc is quasihyperbolic $h$-short.

## Source correspondence

Read against `main.tex` (`arXiv:2409.12006`):

- Section 1, Definition 1.1 & Definition 1.2 (lines 185–239):
  `QuasihyperbolicPoint`, `Metric.gromovProduct`, `Metric.IsGromovHyperbolicWith`,
  `Metric.IsGromovHyperbolic`, `Metric.IsGromovSeq`, `Metric.GromovSeqEquiv`,
  `Metric.GromovBoundary`, `Metric.GromovCompactification`, `Metric.boundaryGromovProduct`,
  `Metric.extGromovProduct`, `gromovSeqEquiv_iff_tendsto_diag`.
- Section 1, Remark 1.3 (`\label{G-r}`, lines 241–245):
  `isGromovSeq_changeBasepoint_iff`, `gromovSeqEquiv_changeBasepoint_iff`,
  `Metric.equivalence_gromovSeqEquiv`.
- Section 2.1–2.2, Definitions 2.1 & 2.3 (lines 299–399):
  `QuasihyperbolicArc`, `IsQuasihyperbolicShortArc`, `IsLengthMap`,
  `QuasihyperbolicArc.forwardLengthMap`, `QuasihyperbolicArc.reverseLengthMap`.
- Section 2.2, Theorem 2.4 (`\label{qc-1}`, lines 401–441):
  `IsQuasihyperbolicShortArc.dist_sub_half_le_gromovProduct`,
  `IsQuasihyperbolicShortArc.gromovProduct_le_dist`.
- Section 2.2, Theorem 2.5 (`\label{qc-2}`, lines 443–469):
  `IsQuasihyperbolicShortArc.subarc`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_12006

open Filter MeasureTheory Set TauCeti Topology
open scoped ENNReal

/-! ### Quasihyperbolic domain carrier and Gromov boundary remarks -/

section QuasihyperbolicDomain

/-- A point of a domain $s \subseteq E$ viewed as a carrier for the intrinsic quasihyperbolic
metric $k_s$. -/
@[ext]
structure QuasihyperbolicPoint {E : Type*} (s : Set E) where
  /-- The underlying point in the ambient normed space $E$. -/
  val : E
  /-- Membership of the point in the domain $s$. -/
  property : val ∈ s

/-- Canonical equivalence between `QuasihyperbolicPoint s` and the subtype `s`. -/
def QuasihyperbolicPoint.equivSubtype {E : Type*} (s : Set E) :
    QuasihyperbolicPoint s ≃ s where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The intrinsic quasihyperbolic metric space structure on `QuasihyperbolicPoint s` induced
from `Metric.quasihyperbolicMetricSpace hs hconn hne` on an open connected proper subset
$s \subsetneq E$ of a real normed space $E$. -/
@[instance_reducible]
noncomputable def quasihyperbolicPointMetricSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} (hs : IsOpen s) (hconn : IsConnected s)
    (hne : sᶜ.Nonempty) : MetricSpace (QuasihyperbolicPoint s) :=
  (Metric.quasihyperbolicMetricSpace hs hconn hne).induced
    (QuasihyperbolicPoint.equivSubtype s)
    (QuasihyperbolicPoint.equivSubtype s).injective

/-- Scoped quasihyperbolic `MetricSpace` instance on `QuasihyperbolicPoint s` when the open,
connected, proper domain hypotheses `hs`, `hconn`, and `hne` are in context. -/
noncomputable scoped instance instMetricSpaceQuasihyperbolicPoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} [hs : Fact (IsOpen s)] [hconn : Fact (IsConnected s)]
    [hne : Fact sᶜ.Nonempty] : MetricSpace (QuasihyperbolicPoint s) :=
  quasihyperbolicPointMetricSpace hs.out hconn.out hne.out

/-- Evaluation of the distance in `instMetricSpaceQuasihyperbolicPoint` as
`Metric.quasihyperbolicDist`. -/
@[simp]
theorem dist_quasihyperbolicPoint_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} [hs : Fact (IsOpen s)] [hconn : Fact (IsConnected s)] [hne : Fact sᶜ.Nonempty]
    (x y : QuasihyperbolicPoint s) :
    dist x y = Metric.quasihyperbolicDist s x.val y.val :=
  rfl

/-- `QuasihyperbolicPoint s` is Hausdorff under the quasihyperbolic metric. -/
theorem t2Space_quasihyperbolicPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} [hs : Fact (IsOpen s)] [hconn : Fact (IsConnected s)] [hne : Fact sᶜ.Nonempty] :
    T2Space (QuasihyperbolicPoint s) :=
  inferInstance

end QuasihyperbolicDomain

section GromovBoundaryRemarks

variable {X : Type*} [PseudoMetricSpace X]

/-- Single-index vs double-index equivalence of Gromov sequences in a Gromov hyperbolic
pseudometric space (Section 1, Definition 1.2(2)). -/
theorem gromovSeqEquiv_iff_tendsto_diag [Metric.IsGromovHyperbolic X] {o : X} {u v : ℕ → X}
    (hu : Metric.IsGromovSeq o u) (hv : Metric.IsGromovSeq o v) :
    Metric.GromovSeqEquiv o u v ↔
      Tendsto (fun i : ℕ ↦ Metric.gromovProduct o (u i) (v i)) atTop atTop := by
  refine ⟨fun heq ↦ tendsto_atTop_atTop.mpr fun M ↦ ?_, fun hdiag M ↦ ?_⟩
  · obtain ⟨N, hN⟩ := heq M
    exact ⟨N, fun i hi ↦ hN i hi i hi⟩
  · obtain ⟨δ, hδ⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
    obtain ⟨N₁, hN₁⟩ := hu (M + 2 * δ)
    obtain ⟨N₂, hN₂⟩ := hv (M + 2 * δ)
    obtain ⟨N₃, hN₃⟩ := tendsto_atTop_atTop.mp hdiag (M + 2 * δ)
    let N := max N₁ (max N₂ N₃)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm₁ : N₁ ≤ m := (le_max_left _ _).trans hm
    have hN₁' : N₁ ≤ N := le_max_left _ _
    have hn₂ : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hN₂' : N₂ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
    have hN₃' : N₃ ≤ N := (le_max_right _ _).trans (le_max_right _ _)
    have h1 := hN₁ m hm₁ N hN₁'
    have h2 := hN₃ N hN₃'
    have h3 := hN₂ N hN₂' n hn₂
    have g1 := hδ.le_gromovProduct o (u m) (u N) (v N)
    have g2 := hδ.le_gromovProduct o (u m) (v N) (v n)
    have hm_vN : M + δ ≤ Metric.gromovProduct o (u m) (v N) := by linarith [le_min h1 h2]
    have hvN_vn : M + δ ≤ Metric.gromovProduct o (v N) (v n) := by linarith [hδ.nonneg]
    linarith [le_min hm_vN hvN_vn]

/-- Basepoint independence of `Metric.IsGromovSeq` (Section 1, Remark 1.3 / `\label{G-r}`). -/
theorem isGromovSeq_changeBasepoint_iff (o o' : X) (u : ℕ → X) :
    Metric.IsGromovSeq o u ↔ Metric.IsGromovSeq o' u :=
  ⟨fun h ↦ h.changeBasepoint o', fun h ↦ h.changeBasepoint o⟩

/-- Basepoint independence of `Metric.GromovSeqEquiv` (Section 1, Remark 1.3 / `\label{G-r}`). -/
theorem gromovSeqEquiv_changeBasepoint_iff (o o' : X) (u v : ℕ → X) :
    Metric.GromovSeqEquiv o u v ↔ Metric.GromovSeqEquiv o' u v :=
  ⟨fun h ↦ h.changeBasepoint o', fun h ↦ h.changeBasepoint o⟩

end GromovBoundaryRemarks

/-! ### Quasihyperbolic arcs, subarcs, $h$-shortness, and length maps -/

section QuasihyperbolicArcs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A rectifiable topological arc $\alpha : x \curvearrowright y$ in an open connected proper
subset $s \subsetneq E$, parametrized by quasihyperbolic arc length on $[0, \mathrm{length}]$ via
an injective piecewise-$C^1$ embedding into $s$ (Section 2.1–2.2). -/
structure QuasihyperbolicArc (s : Set E) (x y : QuasihyperbolicPoint s) where
  /-- Total quasihyperbolic length $l_{k_s}(\alpha) \ge 0$ of the arc. -/
  length : ℝ
  /-- Nonnegativity of the quasihyperbolic length. -/
  length_nonneg : 0 ≤ length
  /-- Quasihyperbolic arc-length parametrization $\gamma : \mathbb{R} \to E$ on
  $[0, \mathrm{length}]$. -/
  param : ℝ → E
  /-- Piecewise-$C^1$ regularity of the parametrization on $[0, \mathrm{length}]$. -/
  piecewiseC1 : TauCeti.IsPiecewiseC1On param 0 length
  /-- Containment of the arc inside the domain $s$. -/
  mapsTo : MapsTo param (Icc 0 length) s
  /-- Initial endpoint condition $\gamma(0) = x$. -/
  param_zero : param 0 = x.val
  /-- Terminal endpoint condition $\gamma(\mathrm{length}) = y$. -/
  param_length : param length = y.val
  /-- Injectivity on $[0, \mathrm{length}]$, making the image homeomorphic to
  $[0, \mathrm{length}]$. -/
  injOn : InjOn param (Icc 0 length)
  /-- Arc-length parametrization property: quasihyperbolic length on $[a, b] \subseteq [0, L]$
  equals $b - a$. -/
  length_Icc : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ length →
    Metric.quasihyperbolicLength s param a b = b - a

namespace QuasihyperbolicArc

variable {s : Set E} {x y : QuasihyperbolicPoint s}

/-- The underlying geometric point set of a quasihyperbolic arc $\alpha : x \curvearrowright y$
in `QuasihyperbolicPoint s`. -/
def carrier (α : QuasihyperbolicArc s x y) : Set (QuasihyperbolicPoint s) :=
  {p | p.val ∈ α.param '' Icc 0 α.length}

/-- Membership characterization for `QuasihyperbolicArc.carrier`. -/
@[simp]
theorem mem_carrier_iff {α : QuasihyperbolicArc s x y} {p : QuasihyperbolicPoint s} :
    p ∈ α.carrier ↔ ∃ t ∈ Icc 0 α.length, α.param t = p.val :=
  Iff.rfl

/-- The initial endpoint $x$ belongs to `α.carrier`. -/
theorem start_mem_carrier (α : QuasihyperbolicArc s x y) : x ∈ α.carrier :=
  ⟨0, left_mem_Icc.mpr α.length_nonneg, α.param_zero⟩

/-- The terminal endpoint $y$ belongs to `α.carrier`. -/
theorem end_mem_carrier (α : QuasihyperbolicArc s x y) : y ∈ α.carrier :=
  ⟨α.length, right_mem_Icc.mpr α.length_nonneg, α.param_length⟩

/-- The point of `α.carrier` at quasihyperbolic arc-length parameter
$t \in [0, \alpha.\mathrm{length}]$. -/
def pointAt (α : QuasihyperbolicArc s x y) (t : ℝ) (ht : t ∈ Icc 0 α.length) :
    α.carrier :=
  ⟨⟨α.param t, α.mapsTo ht⟩, ⟨t, ht, rfl⟩⟩

@[simp]
theorem pointAt_val (α : QuasihyperbolicArc s x y) (t : ℝ) (ht : t ∈ Icc 0 α.length) :
    (α.pointAt t ht).1.val = α.param t :=
  rfl

/-- The point at parameter $0$ is the initial endpoint $x$. -/
@[simp]
theorem pointAt_zero (α : QuasihyperbolicArc s x y) :
    (α.pointAt 0 (left_mem_Icc.mpr α.length_nonneg)).1 = x :=
  QuasihyperbolicPoint.ext α.param_zero

/-- The point at parameter `α.length` is the terminal endpoint $y$. -/
@[simp]
theorem pointAt_length (α : QuasihyperbolicArc s x y) :
    (α.pointAt α.length (right_mem_Icc.mpr α.length_nonneg)).1 = y :=
  QuasihyperbolicPoint.ext α.param_length

/-- The unique quasihyperbolic arc-length parameter $t \in [0, \alpha.\mathrm{length}]$ of a point
$u \in \alpha.\mathrm{carrier}$. -/
noncomputable def coord (α : QuasihyperbolicArc s x y) (u : α.carrier) : ℝ :=
  Classical.choose u.2

/-- Specification of `QuasihyperbolicArc.coord`: membership in $[0, \alpha.\mathrm{length}]$ and
evaluation back to `u.1.val`. -/
theorem coord_spec (α : QuasihyperbolicArc s x y) (u : α.carrier) :
    α.coord u ∈ Icc 0 α.length ∧ α.param (α.coord u) = u.1.val :=
  Classical.choose_spec u.2

theorem coord_nonneg (α : QuasihyperbolicArc s x y) (u : α.carrier) :
    0 ≤ α.coord u :=
  (α.coord_spec u).1.1

theorem coord_le_length (α : QuasihyperbolicArc s x y) (u : α.carrier) :
    α.coord u ≤ α.length :=
  (α.coord_spec u).1.2

@[simp]
theorem param_coord (α : QuasihyperbolicArc s x y) (u : α.carrier) :
    α.param (α.coord u) = u.1.val :=
  (α.coord_spec u).2

@[simp]
theorem pointAt_coord (α : QuasihyperbolicArc s x y) (u : α.carrier) :
    α.pointAt (α.coord u) (α.coord_spec u).1 = u :=
  Subtype.ext (QuasihyperbolicPoint.ext (α.param_coord u))

/-- Uniqueness of the quasihyperbolic arc-length parameter on $[0, \alpha.\mathrm{length}]$. -/
theorem coord_eq_of_param_eq (α : QuasihyperbolicArc s x y) {u : α.carrier} {t : ℝ}
    (ht : t ∈ Icc 0 α.length) (hparam : α.param t = u.1.val) :
    α.coord u = t :=
  α.injOn (α.coord_spec u).1 ht ((α.param_coord u).trans hparam.symm)

@[simp]
theorem coord_pointAt (α : QuasihyperbolicArc s x y) (t : ℝ) (ht : t ∈ Icc 0 α.length) :
    α.coord (α.pointAt t ht) = t :=
  α.coord_eq_of_param_eq ht rfl

@[simp]
theorem coord_start (α : QuasihyperbolicArc s x y) :
    α.coord ⟨x, α.start_mem_carrier⟩ = 0 :=
  α.coord_eq_of_param_eq (left_mem_Icc.mpr α.length_nonneg) α.param_zero

@[simp]
theorem coord_end (α : QuasihyperbolicArc s x y) :
    α.coord ⟨y, α.end_mem_carrier⟩ = α.length :=
  α.coord_eq_of_param_eq (right_mem_Icc.mpr α.length_nonneg) α.param_length

/-- Injectivity of `QuasihyperbolicArc.coord`. -/
theorem coord_injective (α : QuasihyperbolicArc s x y) : Function.Injective α.coord := by
  intro u v huv
  have h1 := α.pointAt_coord u
  have h2 := α.pointAt_coord v
  rw [← h1, ← h2]
  simp only [huv]

/-- Canonical homeomorphism $[0, \alpha.\mathrm{length}] \simeq_t \alpha.\mathrm{carrier}$
witnessing that $\alpha.\mathrm{carrier}$ is a topological arc in
`(QuasihyperbolicPoint s, k_s)`. -/
noncomputable def intervalHomeomorph [hs : Fact (IsOpen s)] [hconn : Fact (IsConnected s)]
    [hne : Fact sᶜ.Nonempty] (α : QuasihyperbolicArc s x y) :
    Icc 0 α.length ≃ₜ α.carrier :=
  have hcont : Continuous fun t : Icc 0 α.length ↦ α.pointAt t.1 t.2 := by
    refine Continuous.subtype_mk ?_ _
    have hind : Topology.IsInducing (QuasihyperbolicPoint.equivSubtype s) := ⟨rfl⟩
    refine hind.continuous_iff.mpr (Continuous.subtype_mk ?_ _)
    have hcont0 : ContinuousOn α.param (uIcc 0 α.length) := α.piecewiseC1.continuousOn
    rw [uIcc_of_le α.length_nonneg] at hcont0
    exact hcont0.comp_continuous continuous_subtype_val fun t ↦ t.2
  have hbij : Function.Bijective fun t : Icc 0 α.length ↦ α.pointAt t.1 t.2 :=
    ⟨fun t₁ t₂ h ↦ Subtype.ext <| by
      have := congrArg α.coord h
      simpa using this,
     fun u ↦ ⟨⟨α.coord u, (α.coord_spec u).1⟩, α.pointAt_coord u⟩⟩
  hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)

/-- Quasihyperbolic length $l_{k_s}(\alpha|_{[u, v]})$ of the closed subarc of $\alpha$ between
two points $u, v \in \alpha.\mathrm{carrier}$. -/
noncomputable def subarcLength (α : QuasihyperbolicArc s x y) (u v : α.carrier) : ℝ :=
  |α.coord v - α.coord u|

/-- Definitional unfolding of `QuasihyperbolicArc.subarcLength`. -/
theorem subarcLength_def (α : QuasihyperbolicArc s x y) (u v : α.carrier) :
    α.subarcLength u v = |α.coord v - α.coord u| :=
  rfl

@[simp]
theorem subarcLength_self (α : QuasihyperbolicArc s x y) (u : α.carrier) :
    α.subarcLength u u = 0 := by
  simp [subarcLength_def]

theorem subarcLength_nonneg (α : QuasihyperbolicArc s x y) (u v : α.carrier) :
    0 ≤ α.subarcLength u v :=
  abs_nonneg _

theorem subarcLength_comm (α : QuasihyperbolicArc s x y) (u v : α.carrier) :
    α.subarcLength u v = α.subarcLength v u :=
  abs_sub_comm _ _

theorem subarcLength_start_end (α : QuasihyperbolicArc s x y) :
    α.subarcLength ⟨x, α.start_mem_carrier⟩ ⟨y, α.end_mem_carrier⟩ = α.length := by
  simp [subarcLength_def, abs_of_nonneg α.length_nonneg]

@[simp]
theorem subarcLength_start_left (α : QuasihyperbolicArc s x y) (u : α.carrier) :
    α.subarcLength ⟨x, α.start_mem_carrier⟩ u = α.coord u := by
  simp [subarcLength_def, abs_of_nonneg (α.coord_nonneg u)]

@[simp]
theorem subarcLength_end_right (α : QuasihyperbolicArc s x y) (u : α.carrier) :
    α.subarcLength u ⟨y, α.end_mem_carrier⟩ = α.length - α.coord u := by
  simp [subarcLength_def, abs_of_nonneg (sub_nonneg.mpr (α.coord_le_length u))]

/-- Difference formula for subarc lengths measured from a common base point $u$:
when $v, w$ lie on the same side of $u$ along $\alpha$,
$l_{k_s}(\alpha|_{[v, w]}) = |l_{k_s}(\alpha|_{[u, v]}) - l_{k_s}(\alpha|_{[u, w]})|$. -/
theorem subarcLength_eq_abs_sub_of_le (α : QuasihyperbolicArc s x y) {u v w : α.carrier}
    (hv : α.coord u ≤ α.coord v) (hw : α.coord u ≤ α.coord w) :
    α.subarcLength v w = |α.subarcLength u v - α.subarcLength u w| := by
  rw [subarcLength_def, subarcLength_def, subarcLength_def,
    abs_of_nonneg (sub_nonneg.mpr hv), abs_of_nonneg (sub_nonneg.mpr hw), abs_sub_comm]
  congr 1
  ring

/-- Additivity of subarc length along an intermediate point $w$ between $u$ and $v$. -/
theorem subarcLength_add_of_between (α : QuasihyperbolicArc s x y) {u w v : α.carrier}
    (hw : α.coord w ∈ uIcc (α.coord u) (α.coord v)) :
    α.subarcLength u w + α.subarcLength w v = α.subarcLength u v := by
  rw [subarcLength_def, subarcLength_def, subarcLength_def]
  rcases le_total (α.coord u) (α.coord v) with huv | hvu
  · rw [uIcc_of_le huv] at hw
    rw [abs_of_nonneg (sub_nonneg.mpr hw.1), abs_of_nonneg (sub_nonneg.mpr hw.2),
      abs_of_nonneg (sub_nonneg.mpr huv)]
    ring
  · rw [uIcc_of_ge hvu] at hw
    rw [abs_sub_comm (α.coord w), abs_of_nonneg (sub_nonneg.mpr hw.2),
      abs_sub_comm (α.coord v), abs_of_nonneg (sub_nonneg.mpr hw.1),
      abs_sub_comm (α.coord v), abs_of_nonneg (sub_nonneg.mpr hvu)]
    ring

/-- The closed subarc $\alpha|_{[u, v]} : u \curvearrowright v$ between two points
$u, v \in \alpha.\mathrm{carrier}$. -/
noncomputable def subarc (α : QuasihyperbolicArc s x y) (u v : α.carrier) :
    QuasihyperbolicArc s u.1 v.1 where
  length := α.subarcLength u v
  length_nonneg := α.subarcLength_nonneg u v
  param := fun τ ↦
    if α.coord u ≤ α.coord v then α.param (α.coord u + τ) else α.param (α.coord u - τ)
  piecewiseC1 := by
    by_cases huv : α.coord u ≤ α.coord v
    · have hlen : α.subarcLength u v = α.coord v - α.coord u := by
        simp [subarcLength_def, abs_of_nonneg (sub_nonneg.mpr huv)]
      have hcongr : EqOn
          (fun τ ↦ if α.coord u ≤ α.coord v then α.param (α.coord u + τ)
            else α.param (α.coord u - τ))
          (fun τ ↦ α.param (τ + α.coord u)) (uIcc 0 (α.subarcLength u v)) := fun τ _ ↦ by
        simp [huv, add_comm]
      have hsub : uIcc (α.coord u) (α.coord v) ⊆ uIcc 0 α.length := by
        rw [uIcc_of_le huv, uIcc_of_le α.length_nonneg]
        exact Icc_subset_Icc (α.coord_nonneg u) (α.coord_le_length v)
      have hshift := (α.piecewiseC1.mono hsub).comp_add_const (α.coord u)
      have ha : α.coord u - α.coord u = 0 := sub_self _
      have hb : α.coord v - α.coord u = α.subarcLength u v := hlen.symm
      rw [ha, hb] at hshift
      exact hshift.congr hcongr
    · push Not at huv
      have hlen : α.subarcLength u v = α.coord u - α.coord v := by
        simp [subarcLength_def, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv.le)]
      have hcongr : EqOn
          (fun τ ↦ if α.coord u ≤ α.coord v then α.param (α.coord u + τ)
            else α.param (α.coord u - τ))
          (fun τ ↦ α.param (α.coord u - τ)) (uIcc 0 (α.subarcLength u v)) := fun τ _ ↦ by
        simp [not_le.mpr huv]
      have hsub : uIcc (α.coord v) (α.coord u) ⊆ uIcc 0 α.length := by
        rw [uIcc_of_le huv.le, uIcc_of_le α.length_nonneg]
        exact Icc_subset_Icc (α.coord_nonneg v) (α.coord_le_length u)
      have hrev := (α.piecewiseC1.mono hsub).symm.comp_const_sub (α.coord u)
      have ha : α.coord u - α.coord u = 0 := sub_self _
      have hb : α.coord u - α.coord v = α.subarcLength u v := hlen.symm
      rw [ha, hb] at hrev
      exact hrev.congr hcongr
  mapsTo := by
    intro τ hτ
    by_cases huv : α.coord u ≤ α.coord v
    · have hlen : α.subarcLength u v = α.coord v - α.coord u := by
        simp [subarcLength_def, abs_of_nonneg (sub_nonneg.mpr huv)]
      simp only [huv, ↓reduceIte]
      refine α.mapsTo ⟨by linarith [α.coord_nonneg u, hτ.1], ?_⟩
      have hτ2 : τ ≤ α.coord v - α.coord u := hlen ▸ hτ.2
      linarith [α.coord_le_length v]
    · push Not at huv
      have hlen : α.subarcLength u v = α.coord u - α.coord v := by
        simp [subarcLength_def, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv.le)]
      simp only [not_le.mpr huv, ↓reduceIte]
      have hτ2 : τ ≤ α.coord u - α.coord v := hlen ▸ hτ.2
      refine α.mapsTo ⟨by linarith [α.coord_nonneg v], by linarith [α.coord_le_length u, hτ.1]⟩
  param_zero := by
    split_ifs <;> simp
  param_length := by
    by_cases huv : α.coord u ≤ α.coord v
    · have hlen : α.subarcLength u v = α.coord v - α.coord u := by
        simp [subarcLength_def, abs_of_nonneg (sub_nonneg.mpr huv)]
      simp [huv, hlen]
    · push Not at huv
      have hlen : α.subarcLength u v = α.coord u - α.coord v := by
        simp [subarcLength_def, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv.le)]
      simp [not_le.mpr huv, hlen]
  injOn := by
    intro τ₁ hτ₁ τ₂ hτ₂ heq
    by_cases huv : α.coord u ≤ α.coord v
    · have hlen : α.subarcLength u v = α.coord v - α.coord u := by
        simp [subarcLength_def, abs_of_nonneg (sub_nonneg.mpr huv)]
      simp only [huv, ↓reduceIte] at heq
      have h1 : α.coord u + τ₁ ∈ Icc 0 α.length :=
        ⟨by linarith [α.coord_nonneg u, hτ₁.1], by linarith [α.coord_le_length v, hlen ▸ hτ₁.2]⟩
      have h2 : α.coord u + τ₂ ∈ Icc 0 α.length :=
        ⟨by linarith [α.coord_nonneg u, hτ₂.1], by linarith [α.coord_le_length v, hlen ▸ hτ₂.2]⟩
      linarith [α.injOn h1 h2 heq]
    · push Not at huv
      have hlen : α.subarcLength u v = α.coord u - α.coord v := by
        simp [subarcLength_def, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv.le)]
      simp only [not_le.mpr huv, ↓reduceIte] at heq
      have h1 : α.coord u - τ₁ ∈ Icc 0 α.length :=
        ⟨by linarith [α.coord_nonneg v, hlen ▸ hτ₁.2], by linarith [α.coord_le_length u, hτ₁.1]⟩
      have h2 : α.coord u - τ₂ ∈ Icc 0 α.length :=
        ⟨by linarith [α.coord_nonneg v, hlen ▸ hτ₂.2], by linarith [α.coord_le_length u, hτ₂.1]⟩
      linarith [α.injOn h1 h2 heq]
  length_Icc := by
    intro a b ha hab hb
    by_cases huv : α.coord u ≤ α.coord v
    · have hlen : α.subarcLength u v = α.coord v - α.coord u := by
        simp [subarcLength_def, abs_of_nonneg (sub_nonneg.mpr huv)]
      have hcongr : (fun τ ↦ if α.coord u ≤ α.coord v then α.param (α.coord u + τ)
          else α.param (α.coord u - τ)) = fun τ ↦ α.param (1 * τ + α.coord u) := by
        ext τ; simp [huv, add_comm]
      rw [hcongr, Metric.quasihyperbolicLength_comp_mul_add, one_mul, one_mul]
      have hb'' : b + α.coord u ≤ α.length := by
        have := hlen ▸ hb
        linarith [α.coord_le_length v]
      rw [α.length_Icc (by linarith [α.coord_nonneg u]) (by linarith) hb'']
      linarith
    · push Not at huv
      have hlen : α.subarcLength u v = α.coord u - α.coord v := by
        simp [subarcLength_def, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv.le)]
      have hcongr : (fun τ ↦ if α.coord u ≤ α.coord v then α.param (α.coord u + τ)
          else α.param (α.coord u - τ)) = fun τ ↦ α.param (-1 * τ + α.coord u) := by
        ext τ; simp only [not_le.mpr huv, ↓reduceIte]; congr 1; ring
      rw [hcongr, Metric.quasihyperbolicLength_comp_mul_add, Metric.quasihyperbolicLength_symm]
      have ha' : 0 ≤ -1 * b + α.coord u := by
        have := hlen ▸ hb
        linarith [α.coord_nonneg v]
      rw [α.length_Icc ha' (by linarith) (by linarith [α.coord_le_length u])]
      linarith

@[simp]
theorem length_subarc (α : QuasihyperbolicArc s x y) (u v : α.carrier) :
    (α.subarc u v).length = α.subarcLength u v :=
  rfl

theorem param_subarc (α : QuasihyperbolicArc s x y) (u v : α.carrier) (τ : ℝ) :
    (α.subarc u v).param τ =
      if α.coord u ≤ α.coord v then α.param (α.coord u + τ) else α.param (α.coord u - τ) :=
  rfl

/-- The quasihyperbolic distance between the endpoints of any arc $\alpha : x \curvearrowright y$
is bounded above by $\alpha.\mathrm{length}$. -/
theorem dist_endpoints_le_length [hs : Fact (IsOpen s)] [hconn : Fact (IsConnected s)]
    [hne : Fact sᶜ.Nonempty] (α : QuasihyperbolicArc s x y) :
    dist x y ≤ α.length := by
  rw [dist_quasihyperbolicPoint_eq]
  let γ : ℝ → E := fun t ↦ α.param (α.length * t + 0)
  have hγ : TauCeti.IsPiecewiseC1On γ 0 1 := by
    have hcomp : γ = α.param ∘ fun t : ℝ ↦ α.length * t := by ext t; simp [γ]
    rw [hcomp]
    have hlin : ContDiffOn ℝ 1 (fun t : ℝ ↦ α.length * t) (uIcc 0 1) :=
      (contDiff_const.mul contDiff_id).contDiffOn
    rcases eq_or_lt_of_le α.length_nonneg with h0 | hpos
    · have hconst : (α.param ∘ fun t : ℝ ↦ α.length * t) = fun _ ↦ α.param 0 := by
        ext t; simp [← h0]
      rw [hconst]
      exact TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const
    · obtain ⟨p, hp, hC1⟩ := α.piecewiseC1.exists_breakpoints
      rw [min_eq_left α.length_nonneg, max_eq_right α.length_nonneg] at hp
      rw [uIcc_of_le α.length_nonneg] at hC1
      have hcont : ContinuousOn (α.param ∘ fun t : ℝ ↦ α.length * t) (uIcc 0 1) := by
        have hc := α.piecewiseC1.continuousOn
        rw [uIcc_of_le α.length_nonneg] at hc
        exact hc.comp hlin.continuousOn fun t ht ↦ by
          rw [uIcc_of_le (zero_le_one' ℝ)] at ht
          exact ⟨mul_nonneg α.length_nonneg ht.1, mul_le_of_le_one_right α.length_nonneg ht.2⟩
      refine TauCeti.IsPiecewiseC1On.of_breakpoints hcont (p.image (· / α.length)) ?_
        fun c d hcd hdisj ↦ ?_
      · intro u hu
        simp only [Finset.coe_image, mem_image, Finset.mem_coe] at hu
        obtain ⟨v, hv, rfl⟩ := hu
        obtain ⟨hv0, hvL⟩ := hp hv
        rw [min_eq_left (zero_le_one' ℝ), max_eq_right (zero_le_one' ℝ)]
        exact ⟨div_pos hv0 hpos, (div_lt_one hpos).mpr hvL⟩
      · rw [uIcc_of_le (zero_le_one' ℝ)] at hcd
        have hsub : Icc (α.length * c) (α.length * d) ⊆ Icc 0 α.length := by
          intro u hu
          have hcd_le : c ≤ d := le_of_mul_le_mul_left (hu.1.trans hu.2) hpos
          have hc0 : 0 ≤ c := (hcd ⟨le_rfl, hcd_le⟩).1
          have hd1 : d ≤ 1 := (hcd ⟨hcd_le, le_rfl⟩).2
          exact ⟨(mul_nonneg α.length_nonneg hc0).trans hu.1,
            hu.2.trans (mul_le_of_le_one_right α.length_nonneg hd1)⟩
        have hdisj' : Disjoint (↑p : Set ℝ) (Ioo (α.length * c) (α.length * d)) := by
          rw [Set.disjoint_left] at hdisj ⊢
          intro v hvp hv
          exact hdisj (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hvp))
            ⟨(lt_div_iff₀ hpos).mpr (by linarith [hv.1]),
              (div_lt_iff₀ hpos).mpr (by linarith [hv.2])⟩
        exact (hC1 _ _ hsub hdisj').comp (hlin.mono (uIcc_of_le (zero_le_one' ℝ) ▸ hcd)) fun t ht ↦
          ⟨mul_le_mul_of_nonneg_left ht.1 α.length_nonneg,
            mul_le_mul_of_nonneg_left ht.2 α.length_nonneg⟩
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ s := fun t ht ↦
    α.mapsTo ⟨by nlinarith [α.length_nonneg, ht.1], by nlinarith [α.length_nonneg, ht.2]⟩
  have hlen : Metric.quasihyperbolicLength s γ 0 1 = α.length := by
    dsimp [γ]
    rw [Metric.quasihyperbolicLength_comp_mul_add, mul_zero, zero_add, mul_one, add_zero,
      α.length_Icc le_rfl α.length_nonneg le_rfl, sub_zero]
  exact (Metric.quasihyperbolicDist_le_quasihyperbolicLength
    (by simp [γ, α.param_zero]) (by simp [γ, α.param_length]) hγ hmem).trans_eq hlen

/-- The quasihyperbolic distance between any two points $u, v \in \alpha.\mathrm{carrier}$ is
bounded above by the subarc length $l_{k_s}(\alpha|_{[u, v]})$. -/
theorem dist_le_subarcLength [hs : Fact (IsOpen s)] [hconn : Fact (IsConnected s)]
    [hne : Fact sᶜ.Nonempty] (α : QuasihyperbolicArc s x y) (u v : α.carrier) :
    dist u.1 v.1 ≤ α.subarcLength u v :=
  (α.subarc u v).dist_endpoints_le_length

end QuasihyperbolicArc

end QuasihyperbolicArcs

/-! ### Quasihyperbolic $h$-short arcs and length maps (Definitions 2.1 & 2.3) -/

section ShortArcsAndLengthMaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s : Set E}

/-- An arc $\gamma : x \curvearrowright y$ is a **quasihyperbolic $h$-short arc** ($h \ge 0$) if
$l_{k_s}(\gamma) \le k_s(x, y) + h$ (Section 2.2, Definition 2.1). -/
def IsQuasihyperbolicShortArc [hs : Fact (IsOpen s)] [hconn : Fact (IsConnected s)]
    [hne : Fact sᶜ.Nonempty] {x y : QuasihyperbolicPoint s}
    (γ : QuasihyperbolicArc s x y) (h : ℝ) : Prop :=
  0 ≤ h ∧ γ.length ≤ dist x y + h

/-- Definitional unfolding of `IsQuasihyperbolicShortArc`. -/
theorem isQuasihyperbolicShortArc_def [hs : Fact (IsOpen s)] [hconn : Fact (IsConnected s)]
    [hne : Fact sᶜ.Nonempty] {x y : QuasihyperbolicPoint s}
    (γ : QuasihyperbolicArc s x y) (h : ℝ) :
    IsQuasihyperbolicShortArc γ h = (0 ≤ h ∧ γ.length ≤ dist x y + h) :=
  rfl

/-- Characterization of `IsQuasihyperbolicShortArc`. -/
@[simp]
theorem isQuasihyperbolicShortArc_iff [hs : Fact (IsOpen s)] [hconn : Fact (IsConnected s)]
    [hne : Fact sᶜ.Nonempty] {x y : QuasihyperbolicPoint s}
    {γ : QuasihyperbolicArc s x y} {h : ℝ} :
    IsQuasihyperbolicShortArc γ h ↔ 0 ≤ h ∧ γ.length ≤ dist x y + h :=
  Iff.rfl

theorem IsQuasihyperbolicShortArc.nonneg [hs : Fact (IsOpen s)] [hconn : Fact (IsConnected s)]
    [hne : Fact sᶜ.Nonempty] {x y : QuasihyperbolicPoint s}
    {γ : QuasihyperbolicArc s x y} {h : ℝ} (hγ : IsQuasihyperbolicShortArc γ h) :
    0 ≤ h :=
  hγ.1

theorem IsQuasihyperbolicShortArc.length_le [hs : Fact (IsOpen s)] [hconn : Fact (IsConnected s)]
    [hne : Fact sᶜ.Nonempty] {x y : QuasihyperbolicPoint s}
    {γ : QuasihyperbolicArc s x y} {h : ℝ} (hγ : IsQuasihyperbolicShortArc γ h) :
    γ.length ≤ dist x y + h :=
  hγ.2

/-- A map $f : \alpha \to \beta$ between rectifiable arcs is a **length map** if
$l_{k_s}(\beta|_{[f(u), f(v)]}) = l_{k_s}(\alpha|_{[u, v]})$ for all $u, v \in \alpha$
(Section 2.2, Definition 2.3). -/
def IsLengthMap {x₁ y₁ x₂ y₂ : QuasihyperbolicPoint s}
    (α : QuasihyperbolicArc s x₁ y₁) (β : QuasihyperbolicArc s x₂ y₂)
    (f : α.carrier → β.carrier) : Prop :=
  ∀ u v : α.carrier, β.subarcLength (f u) (f v) = α.subarcLength u v

/-- Definitional unfolding of `IsLengthMap`. -/
theorem isLengthMap_def {x₁ y₁ x₂ y₂ : QuasihyperbolicPoint s}
    (α : QuasihyperbolicArc s x₁ y₁) (β : QuasihyperbolicArc s x₂ y₂)
    (f : α.carrier → β.carrier) :
    IsLengthMap α β f = ∀ u v : α.carrier, β.subarcLength (f u) (f v) = α.subarcLength u v :=
  rfl

/-- The identity map on an arc is a length map. -/
theorem IsLengthMap.id {x y : QuasihyperbolicPoint s} (α : QuasihyperbolicArc s x y) :
    IsLengthMap α α id :=
  fun _ _ ↦ rfl

/-- Composition of length maps is a length map. -/
theorem IsLengthMap.comp {x₁ y₁ x₂ y₂ x₃ y₃ : QuasihyperbolicPoint s}
    {α : QuasihyperbolicArc s x₁ y₁} {β : QuasihyperbolicArc s x₂ y₂}
    {γ : QuasihyperbolicArc s x₃ y₃} {f : α.carrier → β.carrier} {g : β.carrier → γ.carrier}
    (hf : IsLengthMap α β f) (hg : IsLengthMap β γ g) :
    IsLengthMap α γ (g ∘ f) :=
  fun u v ↦ (hg (f u) (f v)).trans (hf u v)

/-- Canonical orientation-preserving length map $f : \alpha \to \beta$ fixing initial endpoints
when $\alpha.\mathrm{length} \le \beta.\mathrm{length}$. -/
noncomputable def QuasihyperbolicArc.forwardLengthMap {x₁ y₁ x₂ y₂ : QuasihyperbolicPoint s}
    (α : QuasihyperbolicArc s x₁ y₁) (β : QuasihyperbolicArc s x₂ y₂)
    (hlen : α.length ≤ β.length) (u : α.carrier) : β.carrier :=
  β.pointAt (α.coord u) ⟨α.coord_nonneg u, (α.coord_le_length u).trans hlen⟩

@[simp]
theorem QuasihyperbolicArc.coord_forwardLengthMap {x₁ y₁ x₂ y₂ : QuasihyperbolicPoint s}
    (α : QuasihyperbolicArc s x₁ y₁) (β : QuasihyperbolicArc s x₂ y₂)
    (hlen : α.length ≤ β.length) (u : α.carrier) :
    β.coord (α.forwardLengthMap β hlen u) = α.coord u :=
  β.coord_pointAt _ _

@[simp]
theorem QuasihyperbolicArc.forwardLengthMap_start {x₁ y₁ x₂ y₂ : QuasihyperbolicPoint s}
    (α : QuasihyperbolicArc s x₁ y₁) (β : QuasihyperbolicArc s x₂ y₂)
    (hlen : α.length ≤ β.length) :
    (α.forwardLengthMap β hlen ⟨x₁, α.start_mem_carrier⟩).1 = x₂ := by
  apply QuasihyperbolicPoint.ext
  simp [QuasihyperbolicArc.forwardLengthMap]

@[simp]
theorem QuasihyperbolicArc.forwardLengthMap_end_of_eq {x₁ y₁ x₂ y₂ : QuasihyperbolicPoint s}
    (α : QuasihyperbolicArc s x₁ y₁) (β : QuasihyperbolicArc s x₂ y₂)
    (hlen : α.length = β.length) :
    (α.forwardLengthMap β hlen.le ⟨y₁, α.end_mem_carrier⟩).1 = y₂ := by
  apply QuasihyperbolicPoint.ext
  simp [QuasihyperbolicArc.forwardLengthMap, hlen]

theorem QuasihyperbolicArc.isLengthMap_forwardLengthMap {x₁ y₁ x₂ y₂ : QuasihyperbolicPoint s}
    (α : QuasihyperbolicArc s x₁ y₁) (β : QuasihyperbolicArc s x₂ y₂)
    (hlen : α.length ≤ β.length) :
    IsLengthMap α β (α.forwardLengthMap β hlen) := by
  intro u v
  simp [QuasihyperbolicArc.subarcLength_def]

/-- Canonical orientation-reversing length map $\psi : \alpha \to \beta$ between arcs of equal
length $\alpha.\mathrm{length} = \beta.\mathrm{length}$, sending $x_1 \mapsto y_2$ and
$y_1 \mapsto x_2$. -/
noncomputable def QuasihyperbolicArc.reverseLengthMap {x₁ y₁ x₂ y₂ : QuasihyperbolicPoint s}
    (α : QuasihyperbolicArc s x₁ y₁) (β : QuasihyperbolicArc s x₂ y₂)
    (hlen : α.length = β.length) (u : α.carrier) : β.carrier :=
  β.pointAt (β.length - α.coord u)
    ⟨sub_nonneg.mpr (hlen ▸ α.coord_le_length u), sub_le_self _ (α.coord_nonneg u)⟩

@[simp]
theorem QuasihyperbolicArc.coord_reverseLengthMap {x₁ y₁ x₂ y₂ : QuasihyperbolicPoint s}
    (α : QuasihyperbolicArc s x₁ y₁) (β : QuasihyperbolicArc s x₂ y₂)
    (hlen : α.length = β.length) (u : α.carrier) :
    β.coord (α.reverseLengthMap β hlen u) = β.length - α.coord u :=
  β.coord_pointAt _ _

@[simp]
theorem QuasihyperbolicArc.reverseLengthMap_start {x₁ y₁ x₂ y₂ : QuasihyperbolicPoint s}
    (α : QuasihyperbolicArc s x₁ y₁) (β : QuasihyperbolicArc s x₂ y₂)
    (hlen : α.length = β.length) :
    (α.reverseLengthMap β hlen ⟨x₁, α.start_mem_carrier⟩).1 = y₂ := by
  apply QuasihyperbolicPoint.ext
  simp [QuasihyperbolicArc.reverseLengthMap]

@[simp]
theorem QuasihyperbolicArc.reverseLengthMap_end {x₁ y₁ x₂ y₂ : QuasihyperbolicPoint s}
    (α : QuasihyperbolicArc s x₁ y₁) (β : QuasihyperbolicArc s x₂ y₂)
    (hlen : α.length = β.length) :
    (α.reverseLengthMap β hlen ⟨y₁, α.end_mem_carrier⟩).1 = x₂ := by
  apply QuasihyperbolicPoint.ext
  simp [QuasihyperbolicArc.reverseLengthMap, hlen]

theorem QuasihyperbolicArc.isLengthMap_reverseLengthMap {x₁ y₁ x₂ y₂ : QuasihyperbolicPoint s}
    (α : QuasihyperbolicArc s x₁ y₁) (β : QuasihyperbolicArc s x₂ y₂)
    (hlen : α.length = β.length) :
    IsLengthMap α β (α.reverseLengthMap β hlen) := by
  intro u v
  simp only [QuasihyperbolicArc.subarcLength_def, QuasihyperbolicArc.coord_reverseLengthMap]
  rw [abs_sub_comm]
  congr 1
  ring

/-- Any length map $f : \alpha \to \beta$ sending the initial endpoint $x_1$ of $\alpha$ to the
initial endpoint $x_2$ of $\beta$ preserves arc-length coordinates (`β.coord (f u) = α.coord u`). -/
theorem IsLengthMap.coord_eq_of_map_start {x₁ y₁ x₂ y₂ : QuasihyperbolicPoint s}
    {α : QuasihyperbolicArc s x₁ y₁} {β : QuasihyperbolicArc s x₂ y₂}
    {f : α.carrier → β.carrier} (hf : IsLengthMap α β f)
    (hf0 : (f ⟨x₁, α.start_mem_carrier⟩).1 = x₂) (u : α.carrier) :
    β.coord (f u) = α.coord u := by
  have h0 : f ⟨x₁, α.start_mem_carrier⟩ = ⟨x₂, β.start_mem_carrier⟩ := Subtype.ext hf0
  have hlen := hf ⟨x₁, α.start_mem_carrier⟩ u
  rw [h0, β.subarcLength_start_left, α.subarcLength_start_left] at hlen
  exact hlen

/-- Any length map $f : \alpha \to \beta$ sending the terminal endpoint $y_1$ of $\alpha$ to the
terminal endpoint $y_2$ of $\beta$ preserves complementary arc-length coordinates
`β.length - β.coord (f u) = α.length - α.coord u`. -/
theorem IsLengthMap.length_sub_coord_eq_of_map_end {x₁ y₁ x₂ y₂ : QuasihyperbolicPoint s}
    {α : QuasihyperbolicArc s x₁ y₁} {β : QuasihyperbolicArc s x₂ y₂}
    {f : α.carrier → β.carrier} (hf : IsLengthMap α β f)
    (hf1 : (f ⟨y₁, α.end_mem_carrier⟩).1 = y₂) (u : α.carrier) :
    β.length - β.coord (f u) = α.length - α.coord u := by
  have h1 : f ⟨y₁, α.end_mem_carrier⟩ = ⟨y₂, β.end_mem_carrier⟩ := Subtype.ext hf1
  have hlen := hf u ⟨y₁, α.end_mem_carrier⟩
  rw [h1, β.subarcLength_end_right, α.subarcLength_end_right] at hlen
  exact hlen

end ShortArcsAndLengthMaps

/-! ### Theorems 2.4 and 2.5 (`\label{qc-1}` and `\label{qc-2}`) -/

section ShortArcProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s : Set E} [hs : Fact (IsOpen s)] [hconn : Fact (IsConnected s)] [hne : Fact sᶜ.Nonempty]

/-- **Theorem 2.4 (`\label{qc-1}`, lower bound)**: for every point $z$ on a quasihyperbolic
$h$-short arc $\gamma : x \curvearrowright y$,
$k_s(x, z) - h / 2 \le (z \mid y)_x$. -/
theorem IsQuasihyperbolicShortArc.dist_sub_half_le_gromovProduct
    {x y : QuasihyperbolicPoint s} {γ : QuasihyperbolicArc s x y} {h : ℝ}
    (hγ : IsQuasihyperbolicShortArc γ h) (z : γ.carrier) :
    dist x z.1 - h / 2 ≤ Metric.gromovProduct x z.1 y := by
  have h1 : dist x z.1 ≤ γ.subarcLength ⟨x, γ.start_mem_carrier⟩ z :=
    γ.dist_le_subarcLength ⟨x, γ.start_mem_carrier⟩ z
  have h2 : dist z.1 y ≤ γ.subarcLength z ⟨y, γ.end_mem_carrier⟩ :=
    γ.dist_le_subarcLength z ⟨y, γ.end_mem_carrier⟩
  have hadd : γ.subarcLength ⟨x, γ.start_mem_carrier⟩ z +
      γ.subarcLength z ⟨y, γ.end_mem_carrier⟩ = γ.length := by
    rw [γ.subarcLength_start_left, γ.subarcLength_end_right]
    ring
  rw [Metric.gromovProduct_eq]
  linarith [hγ.length_le]

/-- **Theorem 2.4 (`\label{qc-1}`, upper bound)**: for every point $z$ on an arc
$\gamma : x \curvearrowright y$, $(z \mid y)_x \le k_s(x, z)$. -/
theorem QuasihyperbolicArc.gromovProduct_le_dist
    {x y : QuasihyperbolicPoint s} (γ : QuasihyperbolicArc s x y) (z : γ.carrier) :
    Metric.gromovProduct x z.1 y ≤ dist x z.1 :=
  Metric.gromovProduct_le_dist_left x z.1 y

/-- **Theorem 2.5**: every closed subarc $\gamma|_{[y_1, y_2]}$ of a
quasihyperbolic $h$-short arc $\gamma : p \curvearrowright q$ is a quasihyperbolic $h$-short
arc. -/
theorem IsQuasihyperbolicShortArc.subarc
    {p q : QuasihyperbolicPoint s} {γ : QuasihyperbolicArc s p q} {h : ℝ}
    (hγ : IsQuasihyperbolicShortArc γ h) (y₁ y₂ : γ.carrier) :
    IsQuasihyperbolicShortArc (γ.subarc y₁ y₂) h := by
  refine ⟨hγ.nonneg, ?_⟩
  change γ.subarcLength y₁ y₂ ≤ dist y₁.1 y₂.1 + h
  wlog h12 : γ.coord y₁ ≤ γ.coord y₂ generalizing y₁ y₂
  · rw [γ.subarcLength_comm, dist_comm]
    exact this y₂ y₁ (le_of_not_ge h12)
  have hsplit : γ.subarcLength ⟨p, γ.start_mem_carrier⟩ y₁ +
      γ.subarcLength y₁ y₂ + γ.subarcLength y₂ ⟨q, γ.end_mem_carrier⟩ = γ.length := by
    rw [γ.subarcLength_start_left, γ.subarcLength_end_right, QuasihyperbolicArc.subarcLength_def,
      abs_of_nonneg (sub_nonneg.mpr h12)]
    ring
  have hd1 : dist p y₁.1 ≤ γ.subarcLength ⟨p, γ.start_mem_carrier⟩ y₁ :=
    γ.dist_le_subarcLength ⟨p, γ.start_mem_carrier⟩ y₁
  have hd2 : dist y₂.1 q ≤ γ.subarcLength y₂ ⟨q, γ.end_mem_carrier⟩ :=
    γ.dist_le_subarcLength y₂ ⟨q, γ.end_mem_carrier⟩
  linarith [hγ.length_le, dist_triangle p y₁.1 q, dist_triangle y₁.1 y₂.1 q]

end ShortArcProperties

end Papers.arxiv_2409_12006
