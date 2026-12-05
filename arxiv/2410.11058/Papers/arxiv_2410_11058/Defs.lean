module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "Improving Cauchy's
   Theorem in Constructive Analysis", arXiv:2410.11058, https://arxiv.org/abs/2410.11058.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.WellContained
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Metric Well-Containment, Paths, Homotopy, and Supremum Norms

Formalizes the core metric, path, homotopy, and uniform-norm definitions from Douglas S. Bridges,
*Improving Cauchy's Integral Theorem in Constructive Analysis* (`arXiv:2410.11058`, 2024-10-14),
using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Metric.cthickening`,
`Metric.infDist`, `Metric.IsWellContained`, `IsCompact`, `TotallyBounded`, `ContinuousOn`).

## Main declarations

- `WellContained`: compact/totally bounded well-containment $K \subset\subset U$ combining
  `TotallyBounded`, `IsOpen`, and `Metric.IsWellContained`.
- `literal_inf_ambient_sublevel_not_compact`: counterexample to the literal typographical formula
  $\rho(z, K) = \inf \{ |z - \zeta| : \zeta \in \mathbb{F} \}$ in `main.tex:113-114`.
- `pathCarrier`, `PathIn`, `IsClosedPath`: carrier $\mathsf{car}(\gamma)$, paths in compact or
  open sets, and closed paths on proper compact intervals $[a, b]$.
- `HomotopicClosedPathsIn`, `HomotopicClosedPathsInOpen`, `HomotopicClosedPaths`,
  `IsNullHomotopicInOpen`, `IsNullHomotopic`: free homotopy of closed paths in compact $K$ and
  open $U$, and null-homotopy.
- `supNormOnSet`, `supNormOn`: supremum norm $\|f\| = \sup \{ \|f(x)\| : x \in K \}$ on a set $K$
  and its specialization to intervals $[a, b]$.

## Source correspondence

- `main.tex:105-120`: $K_r$ (`Metric.cthickening`), `isCompact_cthickening_of_totallyBounded`, and
  `WellContained` ($K \subset\subset U$).
- `main.tex:129-140`: `pathCarrier` ($\mathsf{car}(\gamma)$), `PathIn`, and `IsClosedPath`.
- `main.tex:141-152`: `HomotopicClosedPathsIn`, `HomotopicClosedPathsInOpen`,
  `HomotopicClosedPaths`, `IsNullHomotopicInOpen`, and `IsNullHomotopic`.
- `main.tex:186-191`: `supNormOnSet` and `supNormOn`.

## Formalization Notes

In `arXiv:2410.11058`, `main.tex:113-114` prints the distance from $z$ to $K$ as
$\rho(z, K) \equiv \inf \{ |z - \zeta| : \zeta \in \mathbb{F} \}$ with $\zeta \in \mathbb{F}$
instead of $\zeta \in K$; `literal_inf_ambient_sublevel_not_compact` shows that the literal formula
makes $K_r = \mathbb{C}$ non-compact for $K = \{0\}$ and $r = 1$, whereas quantifying over
$\zeta \in K$ (`Metric.infDist z K` / `Metric.cthickening r K`) yields compactness. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2410_11058

noncomputable section

open Metric Set Topology

section ThickeningAndWellContained

variable {E : Type*}

/-- For any totally bounded subset `K` of a proper metric space (such as `ℝ` or `ℂ`) and any
`r : ℝ`, the closed `r`-thickening `Metric.cthickening r K` is compact (`main.tex:116-117`). -/
theorem isCompact_cthickening_of_totallyBounded [MetricSpace E] [ProperSpace E] {K : Set E}
    (hK : TotallyBounded K) (r : ℝ) : IsCompact (Metric.cthickening r K) :=
  Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening hK.isBounded.cthickening

/-- A set `K` is *well contained* in `U` (`K ⊂⊂ U`, `main.tex:117-120`) if `K` is totally bounded,
`U` is open, and `Metric.IsWellContained K U` (equivalently `Metric.cthickening r K ⊆ U` for some
`r > 0`). -/
def WellContained [PseudoMetricSpace E] (K U : Set E) : Prop :=
  TotallyBounded K ∧ IsOpen U ∧ Metric.IsWellContained K U

/-- Defining characterization of `WellContained`. -/
theorem wellContained_def [PseudoMetricSpace E] {K U : Set E} :
    WellContained K U ↔ TotallyBounded K ∧ IsOpen U ∧ Metric.IsWellContained K U :=
  Iff.rfl

/-- Characterization of `WellContained` in terms of closed thickenings `Metric.cthickening r K`
(`main.tex:117-120`). -/
theorem wellContained_iff_exists_cthickening_subset [PseudoMetricSpace E] {K U : Set E} :
    WellContained K U ↔
      TotallyBounded K ∧ IsOpen U ∧ ∃ r : ℝ, 0 < r ∧ Metric.cthickening r K ⊆ U := by
  simp only [wellContained_def, Metric.isWellContained_iff_exists_cthickening_subset]

/-- A well-contained set satisfies `Metric.IsWellContained`. -/
theorem WellContained.isWellContained [PseudoMetricSpace E] {K U : Set E}
    (h : WellContained K U) : Metric.IsWellContained K U :=
  h.2.2

/-- A well-contained set is totally bounded. -/
theorem WellContained.totallyBounded [PseudoMetricSpace E] {K U : Set E}
    (h : WellContained K U) : TotallyBounded K :=
  h.1

/-- The ambient set of a well-containment is open. -/
theorem WellContained.isOpen [PseudoMetricSpace E] {K U : Set E}
    (h : WellContained K U) : IsOpen U :=
  h.2.1

/-- A well-contained set has a positive closed thickening inside `U`. -/
theorem WellContained.exists_cthickening_subset [PseudoMetricSpace E] {K U : Set E}
    (h : WellContained K U) : ∃ r : ℝ, 0 < r ∧ Metric.cthickening r K ⊆ U :=
  Metric.isWellContained_iff_exists_cthickening_subset.mp h.isWellContained

/-- A well-contained set is a subset of `U`. -/
theorem WellContained.subset [PseudoMetricSpace E] {K U : Set E} (h : WellContained K U) :
    K ⊆ U :=
  h.isWellContained.subset

/-- A compact subset of an open set is well contained in it, and conversely. -/
theorem wellContained_iff_subset_of_isCompact [PseudoMetricSpace E] {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) : WellContained K U ↔ K ⊆ U :=
  ⟨WellContained.subset,
    fun hKU ↦ ⟨hK.totallyBounded, hU, hK.isWellContained_of_subset_open hU hKU⟩⟩

/-- In a proper metric space, any well-contained set `K ⊂⊂ U` admits a small positive thickening
`K_ε` that is still well contained in `U`. -/
theorem WellContained.exists_cthickening_wellContained [MetricSpace E] [ProperSpace E]
    {K U : Set E} (h : WellContained K U) :
    ∃ ε : ℝ, 0 < ε ∧ WellContained (Metric.cthickening ε K) U := by
  obtain ⟨r, hr, hsub⟩ := h.exists_cthickening_subset
  refine ⟨r / 2, half_pos hr, wellContained_iff_exists_cthickening_subset.mpr
    ⟨(isCompact_cthickening_of_totallyBounded h.totallyBounded (r / 2)).totallyBounded, h.isOpen,
      r / 2, half_pos hr, ?_⟩⟩
  exact (Metric.cthickening_cthickening_subset (half_pos hr).le (half_pos hr).le K).trans
    (by simpa [add_halves] using hsub)

/-- Counterexample for `main.tex:113-114` (`README.md#formalization-notes`): for the nonempty
compact (hence totally
bounded and located) set `K = {0} ⊂ ℂ` and `r = 1 > 0`, the literal printed formula
`ρ(z, K) = inf { ‖z - ζ‖ : ζ ∈ ℂ }` evaluates to `0` for every `z ∈ ℂ`, making its `r`-sublevel set
equal to `Set.univ : Set ℂ`, which is not compact (whereas `Metric.cthickening 1 {0}` is compact by
`isCompact_cthickening_of_totallyBounded`). -/
theorem literal_inf_ambient_sublevel_not_compact :
    IsCompact ({(0 : ℂ)} : Set ℂ) ∧ TotallyBounded ({(0 : ℂ)} : Set ℂ) ∧
    ({(0 : ℂ)} : Set ℂ).Nonempty ∧ (0 : ℝ) < 1 ∧
    (∀ z : ℂ, BddBelow ((fun ζ : ℂ ↦ ‖z - ζ‖) '' (Set.univ : Set ℂ)) ∧
      ((fun ζ : ℂ ↦ ‖z - ζ‖) '' (Set.univ : Set ℂ)).Nonempty ∧
      sInf ((fun ζ : ℂ ↦ ‖z - ζ‖) '' (Set.univ : Set ℂ)) = 0) ∧
    ¬ IsCompact {z : ℂ | sInf ((fun ζ : ℂ ↦ ‖z - ζ‖) '' (Set.univ : Set ℂ)) ≤ 1} ∧
    IsCompact (Metric.cthickening 1 ({(0 : ℂ)} : Set ℂ)) := by
  have hbdd : ∀ z : ℂ, BddBelow ((fun ζ : ℂ ↦ ‖z - ζ‖) '' (Set.univ : Set ℂ)) := fun z ↦
    ⟨0, by rintro _ ⟨ζ, -, rfl⟩; exact norm_nonneg _⟩
  have hne : ∀ z : ℂ, ((fun ζ : ℂ ↦ ‖z - ζ‖) '' (Set.univ : Set ℂ)).Nonempty := fun z ↦
    ⟨0, z, Set.mem_univ z, by simp⟩
  have hinf : ∀ z : ℂ, sInf ((fun ζ : ℂ ↦ ‖z - ζ‖) '' (Set.univ : Set ℂ)) = 0 := fun z ↦
    le_antisymm (csInf_le (hbdd z) ⟨z, Set.mem_univ z, by simp⟩)
      (le_csInf (hne z) (by rintro _ ⟨ζ, -, rfl⟩; exact norm_nonneg _))
  refine ⟨isCompact_singleton, isCompact_singleton.totallyBounded, Set.singleton_nonempty 0,
    zero_lt_one, fun z ↦ ⟨hbdd z, hne z, hinf z⟩, ?_,
    isCompact_cthickening_of_totallyBounded isCompact_singleton.totallyBounded 1⟩
  have huniv : {z : ℂ | sInf ((fun ζ : ℂ ↦ ‖z - ζ‖) '' (Set.univ : Set ℂ)) ≤ 1} = Set.univ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_univ, hinf z, zero_le_one]
  rw [huniv]
  intro hc
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : ℂ)
  have hmem : ((max R 0 + 1 : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) R :=
    hR (Set.mem_univ _)
  rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)] at hmem
  linarith [le_max_left R 0]

end ThickeningAndWellContained

section Paths

/-- The *carrier* of `γ : ℝ → ℂ` on `[a, b]` (`\mathsf{car}(\gamma)`, `main.tex:133-134`):
the closure of `γ '' Set.Icc a b`. -/
def pathCarrier (γ : ℝ → ℂ) (a b : ℝ) : Set ℂ :=
  closure (γ '' Set.Icc a b)

/-- Defining characterization of `pathCarrier`. -/
theorem pathCarrier_def (γ : ℝ → ℂ) (a b : ℝ) :
    pathCarrier γ a b = closure (γ '' Set.Icc a b) :=
  (rfl)

/-- The image `γ '' Set.Icc a b` is contained in `pathCarrier γ a b`. -/
theorem image_subset_pathCarrier (γ : ℝ → ℂ) (a b : ℝ) :
    γ '' Set.Icc a b ⊆ pathCarrier γ a b :=
  subset_closure

/-- Every point `γ t` for `t ∈ Set.Icc a b` lies in `pathCarrier γ a b`. -/
theorem mem_pathCarrier_of_mem {γ : ℝ → ℂ} {a b t : ℝ} (ht : t ∈ Set.Icc a b) :
    γ t ∈ pathCarrier γ a b :=
  image_subset_pathCarrier γ a b ⟨t, ht, rfl⟩

/-- When `γ` is continuous on `[a, b]`, its carrier equals its exact image `γ '' Set.Icc a b`. -/
@[simp]
theorem pathCarrier_eq_image {γ : ℝ → ℂ} {a b : ℝ} (hγ : ContinuousOn γ (Set.Icc a b)) :
    pathCarrier γ a b = γ '' Set.Icc a b :=
  (isCompact_Icc.image_of_continuousOn hγ).isClosed.closure_eq

/-- The carrier of a continuous path on `[a, b]` is compact (`main.tex:135`). -/
theorem isCompact_pathCarrier {γ : ℝ → ℂ} {a b : ℝ} (hγ : ContinuousOn γ (Set.Icc a b)) :
    IsCompact (pathCarrier γ a b) := by
  rw [pathCarrier_eq_image hγ]
  exact isCompact_Icc.image_of_continuousOn hγ

/-- The carrier of a continuous path on `[a, b]` is totally bounded (`main.tex:134-135`). -/
theorem totallyBounded_pathCarrier {γ : ℝ → ℂ} {a b : ℝ} (hγ : ContinuousOn γ (Set.Icc a b)) :
    TotallyBounded (pathCarrier γ a b) :=
  (isCompact_pathCarrier hγ).totallyBounded

/-- The carrier of a path on a nonempty interval `a ≤ b` is nonempty. -/
theorem pathCarrier_nonempty {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) :
    (pathCarrier γ a b).Nonempty :=
  ⟨γ a, mem_pathCarrier_of_mem (left_mem_Icc.mpr hab)⟩

/-- `γ` *lies in* (is a *path in*) `S ⊂ ℂ` with proper compact parameter interval `[a, b]`
(`main.tex:129-138`): `a < b`, `γ` is continuous on `[a, b]`, and either `S` is compact with
`pathCarrier γ a b ⊆ S` or `WellContained (pathCarrier γ a b) S`. -/
def PathIn (γ : ℝ → ℂ) (a b : ℝ) (S : Set ℂ) : Prop :=
  a < b ∧ ContinuousOn γ (Set.Icc a b) ∧
    ((IsCompact S ∧ pathCarrier γ a b ⊆ S) ∨ WellContained (pathCarrier γ a b) S)

/-- Defining characterization of `PathIn`. -/
theorem pathIn_def {γ : ℝ → ℂ} {a b : ℝ} {S : Set ℂ} :
    PathIn γ a b S ↔ a < b ∧ ContinuousOn γ (Set.Icc a b) ∧
      ((IsCompact S ∧ pathCarrier γ a b ⊆ S) ∨ WellContained (pathCarrier γ a b) S) :=
  Iff.rfl

/-- Endpoint ordering `a < b` of a path in `S`. -/
theorem PathIn.lt {γ : ℝ → ℂ} {a b : ℝ} {S : Set ℂ} (h : PathIn γ a b S) : a < b :=
  h.1

/-- Continuity on `[a, b]` of a path in `S`. -/
theorem PathIn.continuousOn {γ : ℝ → ℂ} {a b : ℝ} {S : Set ℂ} (h : PathIn γ a b S) :
    ContinuousOn γ (Set.Icc a b) :=
  h.2.1

/-- Carrier containment `pathCarrier γ a b ⊆ S` for a path in `S`. -/
theorem PathIn.pathCarrier_subset {γ : ℝ → ℂ} {a b : ℝ} {S : Set ℂ} (h : PathIn γ a b S) :
    pathCarrier γ a b ⊆ S := by
  rcases h.2.2 with ⟨_, hsub⟩ | hwc
  · exact hsub
  · exact hwc.subset

/-- Parameter-interval mapping property for a path in `S`. -/
theorem PathIn.mapsTo {γ : ℝ → ℂ} {a b : ℝ} {S : Set ℂ} (h : PathIn γ a b S) :
    Set.MapsTo γ (Set.Icc a b) S :=
  fun _ ht ↦ h.pathCarrier_subset (mem_pathCarrier_of_mem ht)

/-- Parameter-interval mapping on `Set.uIcc a b` for a path in `S`. -/
theorem PathIn.mapsTo_uIcc {γ : ℝ → ℂ} {a b : ℝ} {S : Set ℂ} (h : PathIn γ a b S) :
    Set.MapsTo γ (Set.uIcc a b) S := by
  rw [Set.uIcc_of_le h.lt.le]
  exact h.mapsTo

/-- For an open set `U ⊆ ℂ`, `PathIn γ a b U` is equivalent to `a < b`, continuity on `[a, b]`,
and mapping `[a, b]` into `U`. -/
theorem pathIn_open_iff {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} (hU : IsOpen U) :
    PathIn γ a b U ↔ a < b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) U := by
  refine ⟨fun h ↦ ⟨h.lt, h.continuousOn, h.mapsTo⟩, fun ⟨hab, hcont, hmap⟩ ↦ ⟨hab, hcont, ?_⟩⟩
  refine Or.inr ((wellContained_iff_subset_of_isCompact (isCompact_pathCarrier hcont) hU).mpr ?_)
  rw [pathCarrier_eq_image hcont]
  exact image_subset_iff.mpr hmap

/-- For a compact set `K ⊆ ℂ`, `PathIn γ a b K` is equivalent to `a < b`, continuity on `[a, b]`,
and mapping `[a, b]` into `K`. -/
theorem pathIn_compact_iff {γ : ℝ → ℂ} {a b : ℝ} {K : Set ℂ} (hK : IsCompact K) :
    PathIn γ a b K ↔ a < b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) K := by
  refine ⟨fun h ↦ ⟨h.lt, h.continuousOn, h.mapsTo⟩, fun ⟨hab, hcont, hmap⟩ ↦ ⟨hab, hcont, ?_⟩⟩
  refine Or.inl ⟨hK, ?_⟩
  rw [pathCarrier_eq_image hcont]
  exact image_subset_iff.mpr hmap

/-- A path in a compact set `K` well contained in `U` is a path in `U`. -/
theorem PathIn.mono_wellContained {γ : ℝ → ℂ} {a b : ℝ} {K U : Set ℂ}
    (hγ : PathIn γ a b K) (hKU : WellContained K U) : PathIn γ a b U :=
  (pathIn_open_iff hKU.isOpen).mpr
    ⟨hγ.lt, hγ.continuousOn, hγ.mapsTo.mono_right hKU.subset⟩

/-- A path in `K` lies in any compact superset `K'`. -/
theorem PathIn.mono_compact {γ : ℝ → ℂ} {a b : ℝ} {K K' : Set ℂ}
    (hγ : PathIn γ a b K) (hK' : IsCompact K') (hsub : K ⊆ K') : PathIn γ a b K' :=
  (pathIn_compact_iff hK').mpr ⟨hγ.lt, hγ.continuousOn, hγ.mapsTo.mono_right hsub⟩

/-- Closed path condition `γ a = γ b` (`main.tex:138-139`). -/
def IsClosedPath (γ : ℝ → ℂ) (a b : ℝ) : Prop :=
  γ a = γ b

@[simp]
theorem isClosedPath_iff {γ : ℝ → ℂ} {a b : ℝ} : IsClosedPath γ a b ↔ γ a = γ b :=
  Iff.rfl

/-- Affine reparametrization of a path from `[a, b]` (`a < b`) to `[0, 1]`. -/
theorem PathIn.comp_affine {γ : ℝ → ℂ} {a b : ℝ} {S : Set ℂ} (hγ : PathIn γ a b S) :
    PathIn (fun u : ℝ ↦ γ (a + (b - a) * u)) 0 1 S := by
  have hdiff : 0 < b - a := sub_pos.mpr hγ.lt
  have himg : (fun u : ℝ ↦ a + (b - a) * u) '' Set.Icc 0 1 = Set.Icc a b := by
    ext t
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · intro ⟨hta, htb⟩
      refine ⟨(t - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hta) hdiff.le,
        (div_le_one hdiff).mpr (by linarith)⟩, ?_⟩
      field_simp [hdiff.ne']
      ring
  have hmaps : Set.MapsTo (fun u : ℝ ↦ a + (b - a) * u) (Set.Icc 0 1) (Set.Icc a b) := by
    intro u hu
    rw [← himg]
    exact ⟨u, hu, rfl⟩
  have hcont : ContinuousOn (fun u : ℝ ↦ γ (a + (b - a) * u)) (Set.Icc 0 1) :=
    hγ.continuousOn.comp (Continuous.continuousOn (by fun_prop)) hmaps
  have hcar : pathCarrier (fun u : ℝ ↦ γ (a + (b - a) * u)) 0 1 = pathCarrier γ a b := by
    rw [pathCarrier_eq_image hcont, pathCarrier_eq_image hγ.continuousOn, ← himg, Set.image_image]
  refine ⟨zero_lt_one, hcont, ?_⟩
  rw [hcar]
  exact hγ.2.2

end Paths

section Homotopy

/-- Free homotopy of closed paths `γ₀` and `γ₁` on `[a, b]` in a compact set `K ⊂ ℂ`
(`main.tex:141-149`). Each intermediate slice `hom(t, ·)` is a closed path in `K`, `hom(0, ·) = γ₀`,
and `hom(1, ·) = γ₁` on `[a, b]`. -/
def HomotopicClosedPathsIn (K : Set ℂ) (a b : ℝ) (γ₀ γ₁ : ℝ → ℂ) : Prop :=
  IsCompact K ∧ PathIn γ₀ a b K ∧ PathIn γ₁ a b K ∧ γ₀ a = γ₀ b ∧ γ₁ a = γ₁ b ∧
    ∃ hom : ℝ × ℝ → ℂ,
      ContinuousOn hom (Set.Icc 0 1 ×ˢ Set.Icc a b) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc a b, hom (t, x) ∈ K) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, hom (t, a) = hom (t, b)) ∧
      (∀ x ∈ Set.Icc a b, hom (0, x) = γ₀ x) ∧
      (∀ x ∈ Set.Icc a b, hom (1, x) = γ₁ x)

/-- Defining characterization of `HomotopicClosedPathsIn`. -/
theorem homotopicClosedPathsIn_def {K : Set ℂ} {a b : ℝ} {γ₀ γ₁ : ℝ → ℂ} :
    HomotopicClosedPathsIn K a b γ₀ γ₁ ↔
      IsCompact K ∧ PathIn γ₀ a b K ∧ PathIn γ₁ a b K ∧ γ₀ a = γ₀ b ∧ γ₁ a = γ₁ b ∧
        ∃ hom : ℝ × ℝ → ℂ,
          ContinuousOn hom (Set.Icc 0 1 ×ˢ Set.Icc a b) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc a b, hom (t, x) ∈ K) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, hom (t, a) = hom (t, b)) ∧
          (∀ x ∈ Set.Icc a b, hom (0, x) = γ₀ x) ∧
          (∀ x ∈ Set.Icc a b, hom (1, x) = γ₁ x) :=
  Iff.rfl

/-- Free homotopy of closed paths `γ₀` and `γ₁` in an open set `U ⊂ ℂ` (`main.tex:149-151`):
there exists a compact set `K ⊂⊂ U` in which `γ₀` and `γ₁` are homotopic. -/
def HomotopicClosedPathsInOpen (U : Set ℂ) (a b : ℝ) (γ₀ γ₁ : ℝ → ℂ) : Prop :=
  ∃ K : Set ℂ, WellContained K U ∧ HomotopicClosedPathsIn K a b γ₀ γ₁

/-- Defining characterization of `HomotopicClosedPathsInOpen`. -/
theorem homotopicClosedPathsInOpen_def {U : Set ℂ} {a b : ℝ} {γ₀ γ₁ : ℝ → ℂ} :
    HomotopicClosedPathsInOpen U a b γ₀ γ₁ ↔
      ∃ K : Set ℂ, WellContained K U ∧ HomotopicClosedPathsIn K a b γ₀ γ₁ :=
  Iff.rfl

/-- Null-homotopy of a closed path `γ` in an open set `U ⊂ ℂ` (`main.tex:151-152`): `γ` is
homotopic in `U` to a constant path. -/
def IsNullHomotopicInOpen (U : Set ℂ) (a b : ℝ) (γ : ℝ → ℂ) : Prop :=
  ∃ c : ℂ, HomotopicClosedPathsInOpen U a b γ (fun _ ↦ c)

/-- Defining characterization of `IsNullHomotopicInOpen`. -/
theorem isNullHomotopicInOpen_def {U : Set ℂ} {a b : ℝ} {γ : ℝ → ℂ} :
    IsNullHomotopicInOpen U a b γ ↔ ∃ c : ℂ, HomotopicClosedPathsInOpen U a b γ (fun _ ↦ c) :=
  Iff.rfl

/-- Characterization of homotopy in an open set `U`: equivalent to existence of a continuous
free closed-path homotopy taking values directly in `U`. -/
theorem homotopicClosedPathsInOpen_iff_exists_homotopy {U : Set ℂ} (hU : IsOpen U) {a b : ℝ}
    (hab : a < b) {γ₀ γ₁ : ℝ → ℂ} :
    HomotopicClosedPathsInOpen U a b γ₀ γ₁ ↔
      ContinuousOn γ₀ (Set.Icc a b) ∧ ContinuousOn γ₁ (Set.Icc a b) ∧
      γ₀ a = γ₀ b ∧ γ₁ a = γ₁ b ∧
      ∃ hom : ℝ × ℝ → ℂ,
        ContinuousOn hom (Set.Icc 0 1 ×ˢ Set.Icc a b) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc a b, hom (t, x) ∈ U) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, hom (t, a) = hom (t, b)) ∧
        (∀ x ∈ Set.Icc a b, hom (0, x) = γ₀ x) ∧
        (∀ x ∈ Set.Icc a b, hom (1, x) = γ₁ x) := by
  constructor
  · rintro ⟨K, hKU, -, hγ₀, hγ₁, hcl₀, hcl₁, hom, hhc, hhK, hhcl, hh₀, hh₁⟩
    exact ⟨hγ₀.continuousOn, hγ₁.continuousOn, hcl₀, hcl₁, hom, hhc,
      fun t ht x hx ↦ hKU.subset (hhK t ht x hx), hhcl, hh₀, hh₁⟩
  · rintro ⟨hγ₀c, hγ₁c, hcl₀, hcl₁, hom, hhc, hhU, hhcl, hh₀, hh₁⟩
    let K : Set ℂ := hom '' (Set.Icc 0 1 ×ˢ Set.Icc a b)
    have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hhc
    have hKU : K ⊆ U := by
      rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
      exact hhU t ht x hx
    have hγ₀K : PathIn γ₀ a b K := (pathIn_compact_iff hKc).mpr
      ⟨hab, hγ₀c, fun x hx ↦ ⟨(0, x), ⟨left_mem_Icc.mpr zero_le_one, hx⟩, hh₀ x hx⟩⟩
    have hγ₁K : PathIn γ₁ a b K := (pathIn_compact_iff hKc).mpr
      ⟨hab, hγ₁c, fun x hx ↦ ⟨(1, x), ⟨right_mem_Icc.mpr zero_le_one, hx⟩, hh₁ x hx⟩⟩
    exact ⟨K, (wellContained_iff_subset_of_isCompact hKc hU).mpr hKU, hKc, hγ₀K, hγ₁K, hcl₀, hcl₁,
      hom, hhc, fun t ht x hx ↦ ⟨(t, x), ⟨ht, hx⟩, rfl⟩, hhcl, hh₀, hh₁⟩

/-- Reparametrizing a homotopy from `[a, b]` to `[0, 1]` preserves `HomotopicClosedPathsIn`. -/
theorem HomotopicClosedPathsIn.comp_affine {K : Set ℂ} {a b : ℝ} {γ₀ γ₁ : ℝ → ℂ}
    (h : HomotopicClosedPathsIn K a b γ₀ γ₁) :
    HomotopicClosedPathsIn K 0 1
      (fun u : ℝ ↦ γ₀ (a + (b - a) * u)) (fun u : ℝ ↦ γ₁ (a + (b - a) * u)) := by
  rcases h with ⟨hK, hγ₀, hγ₁, hcl₀, hcl₁, hom, hhc, hhK, hhcl, hh₀, hh₁⟩
  have hba : 0 < b - a := sub_pos.mpr hγ₀.lt
  have hcl₀' : γ₀ (a + (b - a) * 0) = γ₀ (a + (b - a) * 1) := by
    simpa only [mul_zero, add_zero, mul_one, add_sub_cancel] using hcl₀
  have hcl₁' : γ₁ (a + (b - a) * 0) = γ₁ (a + (b - a) * 1) := by
    simpa only [mul_zero, add_zero, mul_one, add_sub_cancel] using hcl₁
  let hom' : ℝ × ℝ → ℂ := fun p ↦ hom (p.1, a + (b - a) * p.2)
  have hmap : Set.MapsTo (fun p : ℝ × ℝ ↦ (p.1, a + (b - a) * p.2))
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (Set.Icc 0 1 ×ˢ Set.Icc a b) := by
    rintro ⟨t, u⟩ ⟨ht, hu⟩
    exact ⟨ht, by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
  refine ⟨hK, hγ₀.comp_affine, hγ₁.comp_affine, hcl₀', hcl₁', hom',
    hhc.comp (Continuous.continuousOn (by fun_prop)) hmap, ?_, ?_, ?_, ?_⟩
  · intro t ht u hu
    exact hhK t ht (a + (b - a) * u) ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
  · intro t ht
    simpa only [hom', mul_zero, add_zero, mul_one, add_sub_cancel] using hhcl t ht
  · intro u hu
    exact hh₀ (a + (b - a) * u) ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
  · intro u hu
    exact hh₁ (a + (b - a) * u) ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩

/-- Reparametrizing a homotopy in `U` from `[a, b]` to `[0, 1]` preserves
`HomotopicClosedPathsInOpen`. -/
theorem HomotopicClosedPathsInOpen.comp_affine {U : Set ℂ} {a b : ℝ} {γ₀ γ₁ : ℝ → ℂ}
    (h : HomotopicClosedPathsInOpen U a b γ₀ γ₁) :
    HomotopicClosedPathsInOpen U 0 1
      (fun u : ℝ ↦ γ₀ (a + (b - a) * u)) (fun u : ℝ ↦ γ₁ (a + (b - a) * u)) := by
  obtain ⟨K, hKU, hK⟩ := h
  exact ⟨K, hKU, hK.comp_affine⟩

/-- Monotonicity of `HomotopicClosedPathsIn` in the ambient compact set. -/
theorem HomotopicClosedPathsIn.mono_compact {K K' : Set ℂ} {a b : ℝ} {γ₀ γ₁ : ℝ → ℂ}
    (h : HomotopicClosedPathsIn K a b γ₀ γ₁) (hK' : IsCompact K') (hsub : K ⊆ K') :
    HomotopicClosedPathsIn K' a b γ₀ γ₁ := by
  rcases h with ⟨-, hγ₀, hγ₁, hcl₀, hcl₁, hom, hhc, hhK, hhcl, hh₀, hh₁⟩
  exact ⟨hK', hγ₀.mono_compact hK' hsub, hγ₁.mono_compact hK' hsub, hcl₀, hcl₁, hom, hhc,
    fun t ht x hx ↦ hsub (hhK t ht x hx), hhcl, hh₀, hh₁⟩

/-- Unified closed-path homotopy in a compact or open subset `S ⊂ ℂ` (`main.tex:141-151`, parallel
to `PathIn`). -/
def HomotopicClosedPaths (S : Set ℂ) (a b : ℝ) (γ₀ γ₁ : ℝ → ℂ) : Prop :=
  HomotopicClosedPathsIn S a b γ₀ γ₁ ∨ HomotopicClosedPathsInOpen S a b γ₀ γ₁

/-- Defining characterization of `HomotopicClosedPaths`. -/
theorem homotopicClosedPaths_def {S : Set ℂ} {a b : ℝ} {γ₀ γ₁ : ℝ → ℂ} :
    HomotopicClosedPaths S a b γ₀ γ₁ ↔
      HomotopicClosedPathsIn S a b γ₀ γ₁ ∨ HomotopicClosedPathsInOpen S a b γ₀ γ₁ :=
  Iff.rfl

/-- On an open set `U ⊆ ℂ`, `HomotopicClosedPaths` coincides with `HomotopicClosedPathsInOpen`. -/
theorem homotopicClosedPaths_open_iff {U : Set ℂ} (hU : IsOpen U) {a b : ℝ} {γ₀ γ₁ : ℝ → ℂ} :
    HomotopicClosedPaths U a b γ₀ γ₁ ↔ HomotopicClosedPathsInOpen U a b γ₀ γ₁ := by
  refine ⟨?_, Or.inr⟩
  rintro (hK | hOpen)
  · exact ⟨U, (wellContained_iff_subset_of_isCompact hK.1 hU).mpr Subset.rfl, hK⟩
  · exact hOpen

/-- On a compact set `K ⊆ ℂ`, `HomotopicClosedPaths` coincides with `HomotopicClosedPathsIn`. -/
theorem homotopicClosedPaths_compact_iff {K : Set ℂ} (hK : IsCompact K) {a b : ℝ}
    {γ₀ γ₁ : ℝ → ℂ} :
    HomotopicClosedPaths K a b γ₀ γ₁ ↔ HomotopicClosedPathsIn K a b γ₀ γ₁ := by
  refine ⟨?_, Or.inl⟩
  rintro (hIn | ⟨K₀, hK₀K, hIn₀⟩)
  · exact hIn
  · exact hIn₀.mono_compact hK hK₀K.subset

/-- Unified null-homotopy of a closed path `γ` in a compact or open subset `S ⊂ ℂ`
(`main.tex:151-152`): `γ` is homotopic in `S` to a constant path. -/
def IsNullHomotopic (S : Set ℂ) (a b : ℝ) (γ : ℝ → ℂ) : Prop :=
  ∃ c : ℂ, HomotopicClosedPaths S a b γ (fun _ ↦ c)

/-- Defining characterization of `IsNullHomotopic`. -/
theorem isNullHomotopic_def {S : Set ℂ} {a b : ℝ} {γ : ℝ → ℂ} :
    IsNullHomotopic S a b γ ↔ ∃ c : ℂ, HomotopicClosedPaths S a b γ (fun _ ↦ c) :=
  Iff.rfl

/-- On an open set `U ⊆ ℂ`, `IsNullHomotopic` coincides with `IsNullHomotopicInOpen`. -/
theorem isNullHomotopic_open_iff {U : Set ℂ} (hU : IsOpen U) {a b : ℝ} {γ : ℝ → ℂ} :
    IsNullHomotopic U a b γ ↔ IsNullHomotopicInOpen U a b γ :=
  exists_congr fun _ ↦ homotopicClosedPaths_open_iff hU

/-- On a compact set `K ⊆ ℂ`, `IsNullHomotopic` characterizes homotopy in `K` to a constant path. -/
theorem isNullHomotopic_compact_iff {K : Set ℂ} (hK : IsCompact K) {a b : ℝ} {γ : ℝ → ℂ} :
    IsNullHomotopic K a b γ ↔ ∃ c : ℂ, HomotopicClosedPathsIn K a b γ (fun _ ↦ c) :=
  exists_congr fun _ ↦ homotopicClosedPaths_compact_iff hK

end Homotopy

section SupNorm

/-- The supremum norm `‖f‖ = sup { ‖f x‖ : x ∈ K }` of `f : X → ℂ` on a set `K`
(`main.tex:186-191`, covering compact subsets `K ⊂ ℂ` as well as parameter intervals). -/
def supNormOnSet {X : Type*} (f : X → ℂ) (K : Set X) : ℝ :=
  sSup ((fun x : X ↦ ‖f x‖) '' K)

/-- Defining characterization of `supNormOnSet`. -/
theorem supNormOnSet_def {X : Type*} (f : X → ℂ) (K : Set X) :
    supNormOnSet f K = sSup ((fun x : X ↦ ‖f x‖) '' K) :=
  (rfl)

/-- `supNormOnSet f K` is nonnegative whenever `K` is nonempty. -/
theorem supNormOnSet_nonneg {X : Type*} {f : X → ℂ} {K : Set X} (hK : K.Nonempty) :
    0 ≤ supNormOnSet f K := by
  obtain ⟨x₀, hx₀⟩ := hK
  by_cases hbdd : BddAbove ((fun x : X ↦ ‖f x‖) '' K)
  · exact le_csSup_of_le hbdd ⟨x₀, hx₀, rfl⟩ (norm_nonneg (f x₀))
  · simp [supNormOnSet, Real.sSup_of_not_bddAbove hbdd]

/-- Pointwise bound by `supNormOnSet` when `K` is compact and `f` is continuous on `K`. -/
theorem norm_le_supNormOnSet {X : Type*} [TopologicalSpace X] {f : X → ℂ} {K : Set X} {x : X}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hx : x ∈ K) :
    ‖f x‖ ≤ supNormOnSet f K :=
  le_csSup (hK.image_of_continuousOn hf.norm).bddAbove ⟨x, hx, rfl⟩

/-- Equivalence characterizing `supNormOnSet f K ≤ M` on a nonempty compact set `K`. -/
theorem supNormOnSet_le_iff {X : Type*} [TopologicalSpace X] {f : X → ℂ} {K : Set X} {M : ℝ}
    (hK : IsCompact K) (hne : K.Nonempty) (hf : ContinuousOn f K) :
    supNormOnSet f K ≤ M ↔ ∀ x ∈ K, ‖f x‖ ≤ M := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨fun h _ hx ↦ (norm_le_supNormOnSet hK hf hx).trans h, fun hM ↦ ?_⟩
  exact csSup_le ⟨‖f x₀‖, x₀, hx₀, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hM x hx)

/-- The supremum norm `‖f‖ = sup { ‖f x‖ : x ∈ [a, b] }` of `f : ℝ → ℂ` on `[a, b]`
(`main.tex:189-190`). -/
def supNormOn (f : ℝ → ℂ) (a b : ℝ) : ℝ :=
  supNormOnSet f (Set.Icc a b)

/-- Defining characterization of `supNormOn`. -/
theorem supNormOn_def (f : ℝ → ℂ) (a b : ℝ) :
    supNormOn f a b = sSup ((fun x : ℝ ↦ ‖f x‖) '' Set.Icc a b) :=
  (rfl)

/-- `supNormOn` as `supNormOnSet` on `Set.Icc a b`. -/
@[simp]
theorem supNormOn_eq_supNormOnSet (f : ℝ → ℂ) (a b : ℝ) :
    supNormOn f a b = supNormOnSet f (Set.Icc a b) :=
  (rfl)

/-- `supNormOn f a b` is nonnegative whenever `a ≤ b`. -/
theorem supNormOn_nonneg {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) : 0 ≤ supNormOn f a b :=
  supNormOnSet_nonneg ⟨a, left_mem_Icc.mpr hab⟩

/-- Pointwise bound by `supNormOn` when `f` is continuous on `[a, b]`. -/
theorem norm_le_supNormOn {f : ℝ → ℂ} {a b x : ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hx : x ∈ Set.Icc a b) : ‖f x‖ ≤ supNormOn f a b :=
  norm_le_supNormOnSet isCompact_Icc hf hx

/-- Upper bound on `supNormOn` from a uniform pointwise bound on `[a, b]`. -/
theorem supNormOn_le_of_forall_norm_le {f : ℝ → ℂ} {a b M : ℝ} (hab : a ≤ b)
    (hM : ∀ x ∈ Set.Icc a b, ‖f x‖ ≤ M) : supNormOn f a b ≤ M :=
  csSup_le ⟨‖f a‖, a, left_mem_Icc.mpr hab, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hM x hx)

/-- Equivalence characterizing `supNormOn f a b ≤ M` for continuous `f` on nonempty `[a, b]`. -/
theorem supNormOn_le_iff {f : ℝ → ℂ} {a b M : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    supNormOn f a b ≤ M ↔ ∀ x ∈ Set.Icc a b, ‖f x‖ ≤ M :=
  supNormOnSet_le_iff isCompact_Icc ⟨a, left_mem_Icc.mpr hab⟩ hf

end SupNorm

end

end Papers.arxiv_2410_11058
