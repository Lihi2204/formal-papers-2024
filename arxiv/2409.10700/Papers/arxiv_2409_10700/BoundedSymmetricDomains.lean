module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Włodzimierz Zwonek, "Burns-Krantz rigidity
   in non-smooth domains", arXiv:2409.10700, https://arxiv.org/abs/2409.10700, DOI:
   https://doi.org/10.4153/S0008439525000311. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.BoundedSymmetricDomain.HarishChandra
public import PaperLib.Geometry.BoundedSymmetricDomain.HarishChandraPolydisk
public import PaperLib.Geometry.BoundedSymmetricDomain.RectangularMatrixBall
public import Papers.arxiv_2409_10700.DiscRigidity
public import Papers.arxiv_2409_10700.Polydisc

import PaperLib.Analysis.Complex.InnerFunction.Radial
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Bounded Symmetric Domains: Polydisc Projection Reduction and Classical Matrix Balls

This module formalizes Section 4 (Remarks 4.1 and 4.2) of Włodzimierz Zwonek's *Burns-Krantz
rigidity in non-smooth domains* (`arXiv:2409.10700`) under standard Lean axioms.

## Main declarations

- `polydiscProj`, `polydiscSlice`, `polydiscEmbed`, `polydiscDrop`,
  `IsPolydiscBoundaryProjected`: polydisc projection setup and boundary projection condition.
- `polydiscProj_comp_eq_on_polydiscSlice`,
  `remark_bounded_symmetric_domain_burns_krantz_on_geodesic`,
  `remark_bounded_symmetric_domain_burns_krantz_at_origin`,
  `remark_bounded_symmetric_domain_burns_krantz`: polydisc projection rigidity step, geodesic and
  origin fixing, and global Burns–Krantz rigidity via boundary-Lipschitz biholomorphisms.
- `matrixTwoBall_eq_matrixBall`, `diagProj`, `diagCoords`, `diagPolydisc`,
  `matrixTwoBall_diagProj_boundary`, `matrixTwoEquivFin4`,
  `isPolydiscBoundaryProjected_matrixTwoHarishChandraDomain`,
  `matrixTwoBall_burns_krantz_at_origin`, `matrixTwoBall_burns_krantz`: verification of the
  diagonal projection condition and global Burns–Krantz rigidity on
  `Complex.matrixTwoHarishChandraDomain`.
- `matrixBall_diagProj_boundary_not_of_three_le`, `matrixBall_diagProj_boundary_iff`,
  `diagFirstEquiv`, `matrixDiagFirstCLE`, `isPolydiscBoundaryProjected_matrixBall_iff`,
  `matrixTwoBall_witnesses`: explicit boundary counterexample for `n ≥ 3`, sharp `n ≤ 2`
  equivalence on both `Complex.matrixBall n n` and `IsPolydiscBoundaryProjected`, and concrete
  positive/negative witnesses.

## Source correspondence

- `main.tex` (`arXiv:2409.10700`): Section 4, Remark 4.1
  (`\label{ref:assumption}`, lines 486–499) and Remark 4.2 (lines 501–507).
-/

namespace Papers.arxiv_2409_10700

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Matrix

/-! ### Section 1: Polydisc projection assumption and Remark 4.1 -/

section PolydiscProjection

/-- Orthogonal coordinate projection `π : ℂⁿ → ℂʳ × {0}^{n-r}` keeping the first `r` coordinates. -/
def polydiscProj (n r : ℕ) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦ if (i : ℕ) < r then z i else 0

/-- Defining formula for `polydiscProj`. -/
theorem polydiscProj_def (n r : ℕ) (z : Fin n → ℂ) :
    polydiscProj n r z = fun i : Fin n ↦ if (i : ℕ) < r then z i else 0 := rfl

/-- Coordinate evaluation of `polydiscProj`. -/
@[simp, grind =]
theorem polydiscProj_apply (n r : ℕ) (z : Fin n → ℂ) (i : Fin n) :
    polydiscProj n r z i = if (i : ℕ) < r then z i else 0 := rfl

/-- Embedded `r`-dimensional unit polydisc `𝔻ʳ × {0}^{n-r}` inside `Fin n → ℂ`. -/
def polydiscSlice (n r : ℕ) : Set (Fin n → ℂ) :=
  {w | (∀ i : Fin n, (i : ℕ) < r → ‖w i‖ < 1) ∧ (∀ i : Fin n, r ≤ (i : ℕ) → w i = 0)}

/-- Defining formula for `polydiscSlice`. -/
theorem polydiscSlice_def (n r : ℕ) :
    polydiscSlice n r =
      {w | (∀ i : Fin n, (i : ℕ) < r → ‖w i‖ < 1) ∧ (∀ i : Fin n, r ≤ (i : ℕ) → w i = 0)} := rfl

/-- Membership characterization for `polydiscSlice`. -/
@[simp]
theorem mem_polydiscSlice_iff {n r : ℕ} {w : Fin n → ℂ} :
    w ∈ polydiscSlice n r ↔
      (∀ i : Fin n, (i : ℕ) < r → ‖w i‖ < 1) ∧ (∀ i : Fin n, r ≤ (i : ℕ) → w i = 0) := Iff.rfl

/-- Canonical embedding `(Fin r → ℂ) → (Fin n → ℂ)` padding by zeros beyond index `r`. -/
def polydiscEmbed (n r : ℕ) (w : Fin r → ℂ) : Fin n → ℂ :=
  fun i ↦ if h : (i : ℕ) < r then w ⟨i.1, h⟩ else 0

/-- Defining formula for `polydiscEmbed`. -/
theorem polydiscEmbed_def (n r : ℕ) (w : Fin r → ℂ) :
    polydiscEmbed n r w = fun i : Fin n ↦ if h : (i : ℕ) < r then w ⟨i.1, h⟩ else 0 := rfl

/-- Coordinate evaluation of `polydiscEmbed`. -/
@[simp, grind =]
theorem polydiscEmbed_apply (n r : ℕ) (w : Fin r → ℂ) (i : Fin n) :
    polydiscEmbed n r w i = if h : (i : ℕ) < r then w ⟨i.1, h⟩ else 0 := rfl

/-- Canonical coordinate restriction `(Fin n → ℂ) → (Fin r → ℂ)` keeping the first `r` entries. -/
def polydiscDrop (n r : ℕ) (hr : r ≤ n) (z : Fin n → ℂ) : Fin r → ℂ :=
  fun j ↦ z ⟨j.1, lt_of_lt_of_le j.isLt hr⟩

/-- Defining formula for `polydiscDrop`. -/
theorem polydiscDrop_def (n r : ℕ) (hr : r ≤ n) (z : Fin n → ℂ) :
    polydiscDrop n r hr z = fun j : Fin r ↦ z ⟨j.1, lt_of_lt_of_le j.isLt hr⟩ := rfl

/-- Coordinate evaluation of `polydiscDrop`. -/
@[simp, grind =]
theorem polydiscDrop_apply (n r : ℕ) (hr : r ≤ n) (z : Fin n → ℂ) (j : Fin r) :
    polydiscDrop n r hr z j = z ⟨j.1, lt_of_lt_of_le j.isLt hr⟩ := rfl

private lemma polydiscDrop_polydiscEmbed {n r : ℕ} (hr : r ≤ n) (w : Fin r → ℂ) :
    polydiscDrop n r hr (polydiscEmbed n r w) = w := by
  ext j; simp [j.isLt]

private lemma polydiscEmbed_polydiscDrop {n r : ℕ} (hr : r ≤ n) (z : Fin n → ℂ) :
    polydiscEmbed n r (polydiscDrop n r hr z) = polydiscProj n r z := by
  ext i; by_cases hi : (i : ℕ) < r <;> simp [hi]

private lemma polydiscProj_eq_self_of_mem_polydiscSlice {n r : ℕ} {w : Fin n → ℂ}
    (hw : w ∈ polydiscSlice n r) : polydiscProj n r w = w := by
  ext i
  by_cases hi : (i : ℕ) < r
  · simp [hi]
  · simp [hi, hw.2 i (not_lt.mp hi)]

/-- Identification of `polydiscSlice n r` with `polydiscEmbed n r '' Metric.ball 0 1`. -/
theorem polydiscSlice_eq_image {n r : ℕ} (hr : r ≤ n) :
    polydiscSlice n r = polydiscEmbed n r '' Metric.ball (0 : Fin r → ℂ) 1 := by
  ext w; refine ⟨fun hw ↦ ?_, ?_⟩
  · refine ⟨polydiscDrop n r hr w, mem_polydisc_iff.mpr fun j ↦ hw.1 _ j.isLt, ?_⟩
    rw [polydiscEmbed_polydiscDrop hr, polydiscProj_eq_self_of_mem_polydiscSlice hw]
  · rintro ⟨u, hu, rfl⟩
    exact ⟨fun i hi ↦ by simpa [hi] using mem_polydisc_iff.mp hu ⟨i.1, hi⟩,
      fun i hi ↦ by simp [not_lt.mpr hi]⟩

/-- Characterization of `closure (polydiscSlice n r)` in `Fin n → ℂ`. -/
theorem closure_polydiscSlice (n r : ℕ) :
    closure (polydiscSlice n r) =
      {w | (∀ i : Fin n, (i : ℕ) < r → ‖w i‖ ≤ 1) ∧ (∀ i : Fin n, r ≤ (i : ℕ) → w i = 0)} := by
  refine Subset.antisymm ?_ ?_
  · refine closure_minimal (fun w hw ↦ ⟨fun i hi ↦ (hw.1 i hi).le, hw.2⟩) ?_
    have h1 : IsClosed {w : Fin n → ℂ | ∀ i : Fin n, (i : ℕ) < r → ‖w i‖ ≤ 1} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
        isClosed_le (continuous_apply i).norm continuous_const
    have h2 : IsClosed {w : Fin n → ℂ | ∀ i : Fin n, r ≤ (i : ℕ) → w i = 0} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_apply i) continuous_const
    exact h1.inter h2
  · intro w hw
    have htend : Tendsto (fun t : ℝ ↦ (t : ℂ) • w) (𝓝[<] (1 : ℝ)) (𝓝 w) := by
      have h1 : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
        simpa using (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa using h1.smul (tendsto_const_nhds (x := w))
    refine mem_closure_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ⟨ht0, ht1⟩
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ by simp [hw.2 i hi]⟩
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht0.le]
    exact (mul_le_of_le_one_right ht0.le (hw.1 i hi)).trans_lt ht1

private noncomputable def polydiscEmbedCLM (n r : ℕ) : (Fin r → ℂ) →L[ℂ] (Fin n → ℂ) :=
  LinearMap.mkContinuous
    { toFun := polydiscEmbed n r
      map_add' := fun _ _ ↦ by ext i; by_cases hi : (i : ℕ) < r <;> simp [hi]
      map_smul' := fun _ _ ↦ by ext i; by_cases hi : (i : ℕ) < r <;> simp [hi] }
    1 fun x ↦ by
      rw [one_mul]; refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i ↦ ?_
      by_cases hi : (i : ℕ) < r; · simpa [hi] using norm_le_pi_norm x ⟨i.1, hi⟩
      · simp [hi]

private lemma polydiscEmbedCLM_apply (n r : ℕ) (x : Fin r → ℂ) :
    polydiscEmbedCLM n r x = polydiscEmbed n r x := rfl

private noncomputable def polydiscDropCLM (n r : ℕ) (hr : r ≤ n) :
    (Fin n → ℂ) →L[ℂ] (Fin r → ℂ) :=
  LinearMap.mkContinuous
    { toFun := polydiscDrop n r hr, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun z ↦ by
      rw [one_mul]; exact (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun j ↦ norm_le_pi_norm z _

private lemma polydiscDropCLM_apply (n r : ℕ) (hr : r ≤ n) (z : Fin n → ℂ) :
    polydiscDropCLM n r hr z = polydiscDrop n r hr z := rfl

/-- **Polydisc boundary projection property** (`main.tex`, Section 4, Remark 4.1
`\label{ref:assumption}`): `D ⊂ ℂⁿ` contains `polydiscSlice n r`, `polydiscProj n r` maps `D` into
`polydiscSlice n r`, and every `z ∈ frontier D` whose projection leaves `polydiscSlice n r` belongs
to `closure (polydiscSlice n r) \ polydiscSlice n r`. -/
def IsPolydiscBoundaryProjected {n : ℕ} (D : Set (Fin n → ℂ)) (r : ℕ) : Prop :=
  polydiscSlice n r ⊆ D ∧
    Set.MapsTo (polydiscProj n r) D (polydiscSlice n r) ∧
    ∀ z ∈ frontier D, polydiscProj n r z ∉ polydiscSlice n r →
      z ∈ closure (polydiscSlice n r) \ polydiscSlice n r

/-- Defining formula for `IsPolydiscBoundaryProjected`. -/
theorem isPolydiscBoundaryProjected_def {n : ℕ} (D : Set (Fin n → ℂ)) (r : ℕ) :
    IsPolydiscBoundaryProjected D r =
      (polydiscSlice n r ⊆ D ∧
        Set.MapsTo (polydiscProj n r) D (polydiscSlice n r) ∧
        ∀ z ∈ frontier D, polydiscProj n r z ∉ polydiscSlice n r →
          z ∈ closure (polydiscSlice n r) \ polydiscSlice n r) := rfl

/-- Characterization of `IsPolydiscBoundaryProjected`. -/
@[simp]
theorem isPolydiscBoundaryProjected_iff {n : ℕ} {D : Set (Fin n → ℂ)} {r : ℕ} :
    IsPolydiscBoundaryProjected D r ↔
      polydiscSlice n r ⊆ D ∧
        Set.MapsTo (polydiscProj n r) D (polydiscSlice n r) ∧
        ∀ z ∈ frontier D, polydiscProj n r z ∉ polydiscSlice n r →
          z ∈ closure (polydiscSlice n r) \ polydiscSlice n r := Iff.rfl

/-- **Polydisc projection rigidity step**: if `polydiscSlice n r ⊆ D`, `polydiscProj n r` maps `D`
into `polydiscSlice n r`, and `F` satisfies `IsBurnsKrantzAt` at
`p ∈ closure (polydiscSlice n r) \ polydiscSlice n r`, then `polydiscProj n r (F w) = w` for all
`w ∈ polydiscSlice n r`. -/
theorem polydiscProj_comp_eq_on_polydiscSlice {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    {D : Set (Fin n → ℂ)} {p : Fin n → ℂ} {F : (Fin n → ℂ) → (Fin n → ℂ)}
    (hsub : polydiscSlice n r ⊆ D)
    (hproj : Set.MapsTo (polydiscProj n r) D (polydiscSlice n r))
    (hp_slice : p ∈ closure (polydiscSlice n r) \ polydiscSlice n r)
    (hF : IsBurnsKrantzAt D p F) :
    ∀ w ∈ polydiscSlice n r, polydiscProj n r (F w) = w := by
  have hp_cl := hp_slice.1; rw [closure_polydiscSlice] at hp_cl
  let ι : (Fin r → ℂ) →L[ℂ] (Fin n → ℂ) := polydiscEmbedCLM n r
  let π : (Fin n → ℂ) →L[ℂ] (Fin r → ℂ) := polydiscDropCLM n r hrn
  let q : Fin r → ℂ := π p
  have hιq : ι q = p := by
    ext i; dsimp only [ι, π, q]; rw [polydiscEmbedCLM_apply, polydiscDropCLM_apply]
    by_cases hi : (i : ℕ) < r
    · simp [hi]
    · simp [hi, hp_cl.2 i (not_lt.mp hi)]
  have hq_front : q ∈ frontier (Metric.ball (0 : Fin r → ℂ) 1) := by
    refine (mem_frontier_polydisc_iff hr1).mpr ⟨fun j ↦ hp_cl.1 _ j.isLt, ?_⟩
    by_contra hlt; push Not at hlt
    exact hp_slice.2 ⟨fun i hi ↦ (hp_cl.1 i hi).lt_of_ne (hlt ⟨i.1, hi⟩), hp_cl.2⟩
  have hι_maps : Set.MapsTo ι (Metric.ball (0 : Fin r → ℂ) 1) D := fun u hu ↦
    hsub ((polydiscSlice_eq_image hrn).symm ▸ Set.mem_image_of_mem _ hu)
  let G : (Fin r → ℂ) → (Fin r → ℂ) := fun u ↦ π (F (ι u))
  have hG_maps : Set.MapsTo G (Metric.ball (0 : Fin r → ℂ) 1) (Metric.ball (0 : Fin r → ℂ) 1) := by
    intro u hu
    have hmem := hproj (hF.2.2.1 (hι_maps hu))
    refine mem_polydisc_iff.mpr fun j ↦ ?_
    dsimp only [G, π]; rw [polydiscDropCLM_apply, polydiscDrop_apply]
    simpa [j.isLt] using hmem.1 ⟨j.1, lt_of_lt_of_le j.isLt hrn⟩ j.isLt
  have hG_cond : IsBurnsKrantzAt (Metric.ball (0 : Fin r → ℂ) 1) q G := by
    refine ⟨hq_front, π.differentiable.differentiableOn.comp
      (hF.2.1.comp ι.differentiable.differentiableOn hι_maps) (hF.2.2.1.comp hι_maps),
      hG_maps, ?_⟩
    have hι_lip : IsLipschitzAtBoundaryPt (Metric.ball (0 : Fin r → ℂ) 1) q ι p :=
      hιq ▸ IsLipschitzAtBoundaryPt.of_continuousLinearMap _ q ι
    have hι_tend : Tendsto ι (𝓝[Metric.ball (0 : Fin r → ℂ) 1] q) (𝓝[D] p) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hι_lip.tendsto, eventually_nhdsWithin_of_forall fun _ hu ↦ hι_maps hu⟩
    have hι_bigO : (fun u ↦ ‖ι u - p‖ ^ 3) =O[𝓝[Metric.ball (0 : Fin r → ℂ) 1] q]
        (fun u ↦ ‖u - q‖ ^ 3) := by
      simpa [Real.norm_of_nonneg (norm_nonneg _)] using (hι_lip.isBigO_sub.norm_left).pow 3
    have hπ_bigO : (fun u ↦ π (F (ι u)) - π (ι u)) =O[𝓝[Metric.ball (0 : Fin r → ℂ) 1] q]
        (fun u ↦ F (ι u) - ι u) :=
      Asymptotics.IsBigO.of_bound ‖π‖
        (Eventually.of_forall fun u ↦ by rw [← map_sub]; exact π.le_opNorm _)
    exact (hπ_bigO.trans_isLittleO ((hF.2.2.2.comp_tendsto hι_tend).trans_isBigO hι_bigO)).congr'
      (Eventually.of_forall fun u ↦ by
        simp only [G, show π (ι u) = u from polydiscDrop_polydiscEmbed hrn u])
      (Eventually.of_forall fun _ ↦ rfl)
  have hG_id := (theorem_burns_krantz_polydisc hq_front).2 G hG_cond
  intro w hw
  have hu_mem : π w ∈ Metric.ball (0 : Fin r → ℂ) 1 := mem_polydisc_iff.mpr fun j ↦ hw.1 _ j.isLt
  have hιπw : ι (π w) = w :=
    (polydiscEmbed_polydiscDrop hrn w).trans (polydiscProj_eq_self_of_mem_polydiscSlice hw)
  have heq : π (F w) = π w := by simpa [G, hιπw] using hG_id hu_mem
  calc
    polydiscProj n r (F w) = ι (π (F w)) := (polydiscEmbed_polydiscDrop hrn (F w)).symm
    _ = ι (π w) := congrArg ι heq
    _ = w := hιπw

/-- **Geodesic invariance and origin fixing under `IsPolydiscBoundaryProjected`**: if a bounded
domain `D ⊂ ℂⁿ` satisfies `IsPolydiscBoundaryProjected D r` (`1 ≤ r ≤ n`) and `F` satisfies
`IsBurnsKrantzAt` at `p ∈ closure (polydiscSlice n r) \ polydiscSlice n r`, then for every
holomorphic disc `f : 𝔻 → polydiscSlice n r` with `f 0 = 0` and first coordinate `f λ 0 = λ`, `F`
fixes the image of `f` pointwise and in particular satisfies `F 0 = 0`. -/
theorem remark_bounded_symmetric_domain_burns_krantz_on_geodesic {n r : ℕ} (hr1 : 1 ≤ r)
    (hrn : r ≤ n) {D : Set (Fin n → ℂ)} (hD_bdd : Bornology.IsBounded D)
    (hAssump : IsPolydiscBoundaryProjected D r)
    {p : Fin n → ℂ} (hp_slice : p ∈ closure (polydiscSlice n r) \ polydiscSlice n r)
    {F : (Fin n → ℂ) → (Fin n → ℂ)} (hF : IsBurnsKrantzAt D p F)
    {f : ℂ → (Fin n → ℂ)} (hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hf_maps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) (polydiscSlice n r))
    (hf0 : f 0 = 0)
    (hf_coord0 : ∀ lam ∈ Metric.ball (0 : ℂ) 1, f lam ⟨0, lt_of_lt_of_le hr1 hrn⟩ = lam) :
    (∀ lam ∈ Metric.ball (0 : ℂ) 1, F (f lam) = f lam) ∧ F 0 = 0 := by
  have hproj_id : ∀ w ∈ polydiscSlice n r, polydiscProj n r (F w) = w :=
    polydiscProj_comp_eq_on_polydiscSlice hr1 hrn hAssump.1 hAssump.2.1 hp_slice hF
  obtain ⟨R, hR⟩ := hD_bdd.subset_closedBall (0 : Fin n → ℂ)
  let g : Fin n → ℂ → ℂ := fun i lam ↦ F (f lam) i
  have hg_bdd : ∀ i : Fin n, Complex.IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) (g i) := by
    intro i; rw [Complex.isBoundedHolomorphicOn_iff]
    refine ⟨(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).differentiable
      |>.comp_differentiableOn (hF.2.1.comp hf_diff (hf_maps.mono_right hAssump.1)),
      max R 0, le_max_right R 0, fun lam hlam ↦ ?_⟩
    have hnorm : ‖F (f lam)‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR (hF.2.2.1 (hAssump.1 (hf_maps hlam)))
    exact (norm_le_pi_norm (F (f lam)) i).trans (hnorm.trans (le_max_left R 0))
  have hae_all : ∀ᵐ ξ ∂Complex.unitCircleMeasure,
      ξ ∈ Complex.unitCircleSet ∧
        ∀ i : Fin n, Tendsto (fun t : ℝ ↦ g i ((t : ℂ) * ξ)) (𝓝[<] (1 : ℝ))
          (𝓝 (Complex.innerRadialMap (g i) ξ)) :=
    Complex.ae_mem_unitCircleSet.and
      (ae_all_iff.mpr fun i ↦ Complex.ae_exists_radial_limit_of_isBoundedHolomorphicOn (hg_bdd i))
  have hae_zero : ∀ j : Fin n, r ≤ (j : ℕ) →
      ∀ᵐ ξ ∂Complex.unitCircleMeasure, Complex.innerRadialMap (g j) ξ = 0 := by
    intro j hj
    filter_upwards [hae_all] with ξ ⟨hξ_circ, hξ_lim⟩
    let L : Fin n → ℂ := fun i ↦ Complex.innerRadialMap (g i) ξ
    have hball_mem : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (t : ℂ) * ξ ∈ Metric.ball (0 : ℂ) 1 := by
      intro t ⟨ht0, ht1⟩
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht0.le, Complex.mem_unitCircleSet_iff.mp hξ_circ, mul_one]; exact ht1
    have hL_cl : L ∈ closure D := mem_closure_of_tendsto (tendsto_pi_nhds.mpr hξ_lim) <| by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      exact hF.2.2.1 (hAssump.1 (hf_maps (hball_mem t ht)))
    let i₀ : Fin n := ⟨0, lt_of_lt_of_le hr1 hrn⟩
    have hL0 : L i₀ = ξ := by
      have hlin : Tendsto (fun t : ℝ ↦ (t : ℂ) * ξ) (𝓝[<] (1 : ℝ)) (𝓝 ξ) := by
        simpa using ((Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))).mul_const ξ
      have hcongr : Tendsto (fun t : ℝ ↦ g i₀ ((t : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 ξ) := by
        refine hlin.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
        have hmem := hball_mem t ht
        have hp_eq := congrFun (hproj_id (f ((t : ℂ) * ξ)) (hf_maps hmem)) i₀
        simp only [polydiscProj_apply, i₀, show (0 : ℕ) < r from hr1, ↓reduceIte] at hp_eq
        exact (hf_coord0 _ hmem).symm.trans hp_eq.symm
      exact tendsto_nhds_unique (hξ_lim i₀) hcongr
    have hL_not_proj : polydiscProj n r L ∉ polydiscSlice n r := fun hmem ↦ by
      have hlt := hmem.1 i₀ hr1
      simp only [polydiscProj_apply, i₀, show (0 : ℕ) < r from hr1, ↓reduceIte, hL0,
        Complex.mem_unitCircleSet_iff.mp hξ_circ] at hlt
      exact lt_irrefl 1 hlt
    have hL_front : L ∈ frontier D :=
      ⟨hL_cl, fun hint ↦ hL_not_proj (hAssump.2.1 (interior_subset hint))⟩
    have hL_slice_cl := (hAssump.2.2 L hL_front hL_not_proj).1
    rw [closure_polydiscSlice] at hL_slice_cl
    exact hL_slice_cl.2 j hj
  have hFf_eq : ∀ lam ∈ Metric.ball (0 : ℂ) 1, F (f lam) = f lam := by
    intro lam hlam; ext j
    by_cases hj : (j : ℕ) < r
    · simpa [polydiscProj_apply, hj] using congrFun (hproj_id (f lam) (hf_maps hlam)) j
    · push Not at hj
      have hgj : g j lam = 0 := by
        rw [Complex.eq_integral_poissonKernel_innerRadialMap_of_isBoundedHolomorphicOn
          (hg_bdd j) hlam]
        have hzero : (fun ξ ↦ poissonKernel 0 lam ξ • Complex.innerRadialMap (g j) ξ) =ᵐ[
            Complex.unitCircleMeasure] fun _ ↦ (0 : ℂ) := by
          filter_upwards [hae_zero j hj] with ξ hξ; simp [hξ]
        rw [integral_congr_ae hzero, integral_zero]
      exact hgj.trans ((hf_maps hlam).2 j hj).symm
  exact ⟨hFf_eq, by simpa [hf0] using hFf_eq 0 (Metric.mem_ball_self one_pos)⟩

/-- **Origin fixing under `IsPolydiscBoundaryProjected`**: if `D ⊂ ℂⁿ` is bounded and satisfies
`IsPolydiscBoundaryProjected D r` (`1 ≤ r ≤ n`), and `F` satisfies `IsBurnsKrantzAt` at
`p ∈ closure (polydiscSlice n r) \ polydiscSlice n r`, then `F 0 = 0`. -/
theorem remark_bounded_symmetric_domain_burns_krantz_at_origin {n r : ℕ} (hr1 : 1 ≤ r)
    (hrn : r ≤ n) {D : Set (Fin n → ℂ)} (hD_bdd : Bornology.IsBounded D)
    (hAssump : IsPolydiscBoundaryProjected D r)
    {p : Fin n → ℂ} (hp_slice : p ∈ closure (polydiscSlice n r) \ polydiscSlice n r)
    {F : (Fin n → ℂ) → (Fin n → ℂ)} (hF : IsBurnsKrantzAt D p F) :
    F 0 = 0 := by
  let i₀ : Fin n := ⟨0, lt_of_lt_of_le hr1 hrn⟩
  let f : ℂ → (Fin n → ℂ) := fun lam ↦ Pi.single i₀ lam
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) :=
    (differentiable_pi.mpr fun j ↦ by
      by_cases hj : j = i₀; · subst hj; simp [f]
      · simp [f, hj, differentiable_const]).differentiableOn
  have hf_maps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) (polydiscSlice n r) := fun lam hlam ↦
    ⟨fun j _ ↦ by
      by_cases hji : j = i₀
      · subst hji; simpa [f, Metric.mem_ball, dist_zero_right] using hlam
      · simp [f, hji],
     fun j hj ↦ by
      have hne : j ≠ i₀ := fun h ↦ by subst h; dsimp [i₀] at hj; omega
      simp [f, hne]⟩
  exact (remark_bounded_symmetric_domain_burns_krantz_on_geodesic hr1 hrn hD_bdd hAssump
    hp_slice hF hf_diff hf_maps (by ext j; by_cases hj : j = i₀ <;> simp [f, hj])
    (fun _ _ ↦ by simp [f, i₀])).2

/-- **Global Burns–Krantz rigidity via automorphism reduction**: at a boundary point
`p ∈ frontier D`, if for every `z ∈ D`, there is a boundary-Lipschitz biholomorphism `(Φ, Φinv)`
sending `(D, p, z)` to a bounded normalized model `(D', p', 0)` in `Fin n → ℂ` satisfying
`IsPolydiscBoundaryProjected D' r` with `p' ∈ closure (polydiscSlice n r) \ polydiscSlice n r`,
then `HasBurnsKrantzRigidityAt D p`. -/
theorem remark_bounded_symmetric_domain_burns_krantz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) {D : Set E} {p : E}
    (hp : p ∈ frontier D)
    (hred : ∀ z ∈ D, ∃ (D' : Set (Fin n → ℂ)) (p' : Fin n → ℂ)
      (Φ : E → (Fin n → ℂ)) (Φinv : (Fin n → ℂ) → E),
      Bornology.IsBounded D' ∧ IsPolydiscBoundaryProjected D' r ∧
      p' ∈ frontier D' ∧ p' ∈ closure (polydiscSlice n r) \ polydiscSlice n r ∧
      DifferentiableOn ℂ Φ D ∧ Set.MapsTo Φ D D' ∧
      DifferentiableOn ℂ Φinv D' ∧ Set.MapsTo Φinv D' D ∧
      Set.LeftInvOn Φinv Φ D ∧ Set.RightInvOn Φinv Φ D' ∧
      IsLipschitzAtBoundaryPt D p Φ p' ∧ IsLipschitzAtBoundaryPt D' p' Φinv p ∧ Φ z = 0) :
    HasBurnsKrantzRigidityAt D p := by
  refine ⟨hp, fun F hF z hz ↦ ?_⟩
  obtain ⟨D', p', Φ, Φinv, hD'_bdd, hAssump, hp'_front, hp'_slice, hΦ_diff, hΦ_maps,
    hΦinv_diff, hΦinv_maps, hleft, hright, hΦ_lip, hΦinv_lip, hΦz⟩ := hred z hz
  have hG : IsBurnsKrantzAt D' p' (Φ ∘ F ∘ Φinv) :=
    hF.comp_biholomorphic_at hp'_front hΦ_diff hΦ_maps hΦinv_diff hΦinv_maps hright
      hΦ_lip hΦinv_lip
  have hG0 : (Φ ∘ F ∘ Φinv) 0 = 0 :=
    remark_bounded_symmetric_domain_burns_krantz_at_origin hr1 hrn hD'_bdd hAssump hp'_slice hG
  have hΦinv0 : Φinv 0 = z := by rw [← hΦz, hleft hz]
  simp only [Function.comp_apply, hΦinv0] at hG0
  calc F z = Φinv (Φ (F z)) := (hleft (hF.2.2.1 hz)).symm
    _ = Φinv 0 := congrArg Φinv hG0
    _ = z := hΦinv0

end PolydiscProjection

/-! ### Section 2: Remark 4.2 for `D^{\mathrm{I}}_{2,2}` and `matrixTwoHarishChandraDomain` -/

section MatrixBallTwo

private lemma toMatrixTwo_eq_toMatrix (Z : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    Complex.toMatrixTwo Z = Complex.toMatrix 2 2 Z :=
  Matrix.ext fun i j ↦ by rw [Complex.toMatrixTwo_apply, Complex.toMatrix_apply]

/-- The rank-2 classical domain `Complex.matrixTwoBall` coincides with `Complex.matrixBall 2 2`. -/
theorem matrixTwoBall_eq_matrixBall : Complex.matrixTwoBall = Complex.matrixBall 2 2 := by
  ext Z
  rw [Complex.mem_matrixTwoBall_iff_norm_toEuclideanLin_lt_one,
    Complex.mem_matrixBall_iff_norm_toEuclideanLin_lt_one, toMatrixTwo_eq_toMatrix]

/-- The domain of `Complex.matrixTwoHarishChandraDomain` equals `Complex.matrixBall 2 2`. -/
theorem matrixTwoHarishChandraDomain_domain_eq_matrixBall :
    Complex.matrixTwoHarishChandraDomain.domain = Complex.matrixBall 2 2 := by
  rw [Complex.matrixTwoHarishChandraDomain_domain, matrixTwoBall_eq_matrixBall]

/-- Diagonal projection on `EuclideanSpace ℂ (Fin n × Fin n)` zeroing off-diagonal entries. -/
noncomputable def diagProj (n : ℕ) (A : EuclideanSpace ℂ (Fin n × Fin n)) :
    EuclideanSpace ℂ (Fin n × Fin n) :=
  (Complex.toMatrix n n).symm (Matrix.diagonal fun i ↦ Complex.toMatrix n n A i i)

/-- Defining formula for `diagProj`. -/
theorem diagProj_def (n : ℕ) (A : EuclideanSpace ℂ (Fin n × Fin n)) :
    diagProj n A =
      (Complex.toMatrix n n).symm (Matrix.diagonal fun i ↦ Complex.toMatrix n n A i i) := rfl

/-- Matrix-level formula for `diagProj`. -/
@[simp, grind =]
theorem toMatrix_diagProj (n : ℕ) (A : EuclideanSpace ℂ (Fin n × Fin n)) :
    Complex.toMatrix n n (diagProj n A) = Matrix.diagonal fun i ↦ Complex.toMatrix n n A i i :=
  Complex.toMatrix_toMatrix_symm n n _

/-- Diagonal coordinate tuple `A ↦ (a₁₁, …, aₙₙ)` on `EuclideanSpace ℂ (Fin n × Fin n)`. -/
noncomputable def diagCoords (n : ℕ) (A : EuclideanSpace ℂ (Fin n × Fin n)) : Fin n → ℂ :=
  fun i ↦ Complex.toMatrix n n A i i

/-- Defining formula for `diagCoords`. -/
theorem diagCoords_def (n : ℕ) (A : EuclideanSpace ℂ (Fin n × Fin n)) :
    diagCoords n A = fun i ↦ Complex.toMatrix n n A i i := rfl

/-- Coordinate evaluation of `diagCoords`. -/
@[simp, grind =]
theorem diagCoords_apply (n : ℕ) (A : EuclideanSpace ℂ (Fin n × Fin n)) (i : Fin n) :
    diagCoords n A i = Complex.toMatrix n n A i i := rfl

/-- Embedded diagonal polydisc `diag(𝔻ⁿ)` inside `EuclideanSpace ℂ (Fin n × Fin n)`. -/
def diagPolydisc (n : ℕ) : Set (EuclideanSpace ℂ (Fin n × Fin n)) :=
  {A | (∀ i : Fin n, ‖Complex.toMatrix n n A i i‖ < 1) ∧
    (∀ i j : Fin n, i ≠ j → Complex.toMatrix n n A i j = 0)}

/-- Defining formula for `diagPolydisc`. -/
theorem diagPolydisc_def (n : ℕ) :
    diagPolydisc n =
      {A | (∀ i : Fin n, ‖Complex.toMatrix n n A i i‖ < 1) ∧
        (∀ i j : Fin n, i ≠ j → Complex.toMatrix n n A i j = 0)} := rfl

/-- Membership characterization for `diagPolydisc`. -/
@[simp]
theorem mem_diagPolydisc_iff {n : ℕ} {A : EuclideanSpace ℂ (Fin n × Fin n)} :
    A ∈ diagPolydisc n ↔
      (∀ i : Fin n, ‖Complex.toMatrix n n A i i‖ < 1) ∧
        (∀ i j : Fin n, i ≠ j → Complex.toMatrix n n A i j = 0) := Iff.rfl

/-- The diagonal polydisc `diagPolydisc n` is contained in `Complex.matrixBall n n`. -/
theorem diagPolydisc_subset_matrixBall (n : ℕ) : diagPolydisc n ⊆ Complex.matrixBall n n := by
  intro A hA; rw [Complex.mem_matrixBall_iff_norm_toEuclideanLin_lt]; intro x hx
  have hmul : ∀ i : Fin n,
      ((Complex.toMatrix n n A).toEuclideanLin x).ofLp i =
        Complex.toMatrix n n A i i * x.ofLp i := fun i ↦ by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_single i (fun j _ hji ↦ by rw [hA.2 i j hji.symm, zero_mul])
      (fun h ↦ (h (Finset.mem_univ i)).elim)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, x.ofLp i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (WithLp.ofLp_injective 2 (funext hall))
  have hsq : ‖(Complex.toMatrix n n A).toEuclideanLin x‖ ^ 2 < ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · rw [hmul i, norm_mul, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (by nlinarith [hA.1 i, norm_nonneg (Complex.toMatrix n n A i i)])
    · rw [hmul i₀, norm_mul, mul_pow]
      have h1 : ‖Complex.toMatrix n n A i₀ i₀‖ ^ 2 < 1 := by
        nlinarith [hA.1 i₀, norm_nonneg (Complex.toMatrix n n A i₀ i₀)]
      nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hi₀)]
  nlinarith [norm_nonneg ((Complex.toMatrix n n A).toEuclideanLin x), norm_nonneg x]

/-- The diagonal projection `diagProj n` maps `Complex.matrixBall n n` into `diagPolydisc n`. -/
theorem diagProj_mapsTo_diagPolydisc (n : ℕ) :
    Set.MapsTo (diagProj n) (Complex.matrixBall n n) (diagPolydisc n) := by
  intro A hA
  refine ⟨fun i ↦ ?_, fun i j hij ↦ by rw [toMatrix_diagProj, Matrix.diagonal_apply_ne _ hij]⟩
  rw [toMatrix_diagProj, Matrix.diagonal_apply_eq]
  let e : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single i (1 : ℂ)
  have hlt := Complex.mem_matrixBall_iff_norm_toEuclideanLin_lt_one.mp hA e (by simp [e])
  have hcoord : ((Complex.toMatrix n n A).toEuclideanLin e).ofLp i =
      Complex.toMatrix n n A i i := by simp [e, Matrix.toLpLin_apply]
  calc ‖Complex.toMatrix n n A i i‖
      = ‖((Complex.toMatrix n n A).toEuclideanLin e).ofLp i‖ := by rw [hcoord]
    _ ≤ ‖(Complex.toMatrix n n A).toEuclideanLin e‖ := PiLp.norm_apply_le _ i
    _ < 1 := hlt

/-- Characterization of the closure `closure (diagPolydisc n)`. -/
theorem closure_diagPolydisc (n : ℕ) :
    closure (diagPolydisc n) =
      {A | (∀ i : Fin n, ‖Complex.toMatrix n n A i i‖ ≤ 1) ∧
        (∀ i j : Fin n, i ≠ j → Complex.toMatrix n n A i j = 0)} := by
  refine Subset.antisymm ?_ ?_
  · refine closure_minimal (fun A hA ↦ ⟨fun i ↦ (hA.1 i).le, hA.2⟩) ?_
    have hcont : ∀ i j : Fin n, Continuous fun A : EuclideanSpace ℂ (Fin n × Fin n) ↦
        Complex.toMatrix n n A i j := fun i j ↦ by
      simp_rw [Complex.toMatrix_apply]; exact (EuclideanSpace.proj (𝕜 := ℂ) (i, j)).continuous
    have h1 : IsClosed {A : EuclideanSpace ℂ (Fin n × Fin n) |
        ∀ i : Fin n, ‖Complex.toMatrix n n A i i‖ ≤ 1} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_le (hcont i i).norm continuous_const
    have h2 : IsClosed {A : EuclideanSpace ℂ (Fin n × Fin n) |
        ∀ i j : Fin n, i ≠ j → Complex.toMatrix n n A i j = 0} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_eq (hcont i j) continuous_const
    exact h1.inter h2
  · intro A hA
    have htend : Tendsto (fun t : ℝ ↦ (t : ℂ) • A) (𝓝[<] (1 : ℝ)) (𝓝 A) := by
      have h1 : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
        simpa using (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa using h1.smul (tendsto_const_nhds (x := A))
    refine mem_closure_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ⟨ht0, ht1⟩
    refine ⟨fun i ↦ ?_, fun i j hij ↦ by
      rw [map_smul, Matrix.smul_apply, hA.2 i j hij, smul_zero]⟩
    rw [map_smul, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht0.le]
    exact (mul_le_of_le_one_right ht0.le (hA.1 i)).trans_lt ht1

private lemma norm_toEuclideanLin_le_of_mem_closure_matrixBall {p q : ℕ}
    {A : EuclideanSpace ℂ (Fin p × Fin q)} (hA : A ∈ closure (Complex.matrixBall p q))
    (x : EuclideanSpace ℂ (Fin q)) :
    ‖(Complex.toMatrix p q A).toEuclideanLin x‖ ≤ ‖x‖ := by
  let L : EuclideanSpace ℂ (Fin p × Fin q) →ₗ[ℂ] EuclideanSpace ℂ (Fin p) :=
    { toFun := fun W ↦ (Complex.toMatrix p q W).toEuclideanLin x
      map_add' := fun _ _ ↦ by ext i; simp [Matrix.toLpLin_apply]
      map_smul' := fun _ _ ↦ by ext i; simp [Matrix.toLpLin_apply] }
  have hsub : Complex.matrixBall p q ⊆ {W | ‖L W‖ ≤ ‖x‖} := fun W hW ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [L]
    · exact (Complex.mem_matrixBall_iff_norm_toEuclideanLin_lt.mp hW x hx).le
  exact closure_minimal hsub
    (isClosed_le L.continuous_of_finiteDimensional.norm continuous_const) hA

private lemma conjTranspose_mem_matrixBall {p q : ℕ} {W : EuclideanSpace ℂ (Fin p × Fin q)}
    (hW : W ∈ Complex.matrixBall p q) :
    (Complex.toMatrix q p).symm (Complex.toMatrix p q W)ᴴ ∈ Complex.matrixBall q p := by
  rw [Complex.mem_matrixBall_iff, Complex.toMatrix_toMatrix_symm,
    Matrix.conjTranspose_conjTranspose]
  exact Complex.mem_matrixBall_iff_posDef_conjTranspose_mul.mp hW

private lemma norm_conjTranspose_toEuclideanLin_le_of_mem_closure_matrixBall {p q : ℕ}
    {A : EuclideanSpace ℂ (Fin p × Fin q)} (hA : A ∈ closure (Complex.matrixBall p q))
    (y : EuclideanSpace ℂ (Fin p)) :
    ‖(Complex.toMatrix p q A)ᴴ.toEuclideanLin y‖ ≤ ‖y‖ := by
  let L : EuclideanSpace ℂ (Fin p × Fin q) →ₗ[ℝ] EuclideanSpace ℂ (Fin q) :=
    { toFun := fun W ↦ (Complex.toMatrix p q W)ᴴ.toEuclideanLin y
      map_add' := fun _ _ ↦ by ext j; simp [Matrix.toLpLin_apply, Matrix.conjTranspose_add]
      map_smul' := fun _ _ ↦ by
        ext j; simp [Matrix.toLpLin_apply, ← Complex.coe_smul, Matrix.conjTranspose_smul] }
  have hsub : Complex.matrixBall p q ⊆ {W | ‖L W‖ ≤ ‖y‖} := fun W hW ↦ by
    rcases eq_or_ne y 0 with rfl | hy
    · simp [L]
    · simpa [L, Complex.toMatrix_toMatrix_symm] using
        (Complex.mem_matrixBall_iff_norm_toEuclideanLin_lt.mp
          (conjTranspose_mem_matrixBall hW) y hy).le
  exact closure_minimal hsub
    (isClosed_le L.continuous_of_finiteDimensional.norm continuous_const) hA

/-- The Cartan domain `D^{\mathrm{I}}_{2,2}` (`Complex.matrixBall 2 2 =
Complex.matrixTwoHarishChandraDomain.domain`) satisfies the diagonal polydisc projection
boundary condition. -/
theorem matrixTwoBall_diagProj_boundary :
    ∀ A ∈ frontier (Complex.matrixBall 2 2),
      diagProj 2 A ∉ diagPolydisc 2 → A ∈ closure (diagPolydisc 2) \ diagPolydisc 2 := by
  intro A hA_front hproj_not
  have hA_cl : A ∈ closure (Complex.matrixBall 2 2) := frontier_subset_closure hA_front
  let M : Matrix (Fin 2) (Fin 2) ℂ := Complex.toMatrix 2 2 A
  have hcol : ∀ j : Fin 2, ‖M 0 j‖ ^ 2 + ‖M 1 j‖ ^ 2 ≤ 1 := fun j ↦ by
    let e : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single j (1 : ℂ)
    have hle := norm_toEuclideanLin_le_of_mem_closure_matrixBall hA_cl e
    have hsq : ‖M.toEuclideanLin e‖ ^ 2 ≤ 1 := by
      have he1 : ‖e‖ = 1 := by simp [e]
      rw [he1] at hle; nlinarith [norm_nonneg (M.toEuclideanLin e)]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    simpa [M, e, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hsq
  have hrow : ∀ i : Fin 2, ‖M i 0‖ ^ 2 + ‖M i 1‖ ^ 2 ≤ 1 := fun i ↦ by
    let e : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single i (1 : ℂ)
    have hle := norm_conjTranspose_toEuclideanLin_le_of_mem_closure_matrixBall hA_cl e
    have hsq : ‖Mᴴ.toEuclideanLin e‖ ^ 2 ≤ 1 := by
      have he1 : ‖e‖ = 1 := by simp [e]
      rw [he1] at hle; nlinarith [norm_nonneg (Mᴴ.toEuclideanLin e)]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    simpa [M, e, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hsq
  have h00_le : ‖M 0 0‖ ≤ 1 := by nlinarith [hcol 0, norm_nonneg (M 0 0), sq_nonneg ‖M 1 0‖]
  have h11_le : ‖M 1 1‖ ≤ 1 := by nlinarith [hcol 1, norm_nonneg (M 1 1), sq_nonneg ‖M 0 1‖]
  have hdiag_one : ‖M 0 0‖ = 1 ∨ ‖M 1 1‖ = 1 := by
    by_contra hneither; push Not at hneither
    refine hproj_not ⟨fun i ↦ ?_, fun i j hij ↦ by
      rw [toMatrix_diagProj, Matrix.diagonal_apply_ne _ hij]⟩
    rw [toMatrix_diagProj, Matrix.diagonal_apply_eq]
    fin_cases i
    · exact h00_le.lt_of_ne hneither.1
    · exact h11_le.lt_of_ne hneither.2
  have hoff : M 0 1 = 0 ∧ M 1 0 = 0 := by
    rcases hdiag_one with h00 | h11
    · exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith [hrow 0, h00])
        (sq_nonneg _))), norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
        (by nlinarith [hcol 0, h00]) (sq_nonneg _)))⟩
    · exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith [hcol 1, h11])
        (sq_nonneg _))), norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
        (by nlinarith [hrow 1, h11]) (sq_nonneg _)))⟩
  have hA_cl_diag : A ∈ closure (diagPolydisc 2) := by
    rw [closure_diagPolydisc]
    refine ⟨fun i ↦ by fin_cases i; exacts [h00_le, h11_le], fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact hoff.1 | exact hoff.2
  exact ⟨hA_cl_diag, fun hmem ↦ hA_front.2
    ((Complex.isOpen_matrixBall 2 2).interior_eq.symm ▸ diagPolydisc_subset_matrixBall 2 hmem)⟩

/-- Explicit `ℂ`-linear coordinate equivalence `EuclideanSpace ℂ (Fin 2 × Fin 2) ≃L[ℂ] (Fin 4 → ℂ)`
listing diagonal entries `((0,0), (1,1))` first and off-diagonal entries `((0,1), (1,0))` last. -/
noncomputable def matrixTwoEquivFin4 : EuclideanSpace ℂ (Fin 2 × Fin 2) ≃L[ℂ] (Fin 4 → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun A ↦ ![A.ofLp (0, 0), A.ofLp (1, 1), A.ofLp (0, 1), A.ofLp (1, 0)]
      invFun := fun v ↦ WithLp.toLp 2 fun p ↦
        if p = (0, 0) then v 0 else if p = (1, 1) then v 1 else if p = (0, 1) then v 2 else v 3
      left_inv := fun A ↦ by
        ext ⟨i, j⟩
        fin_cases i
        · fin_cases j <;> simp
        · fin_cases j <;> simp
      right_inv := fun v ↦ by
        ext k
        fin_cases k <;> simp
      map_add' := fun _ _ ↦ by
        ext k
        fin_cases k <;> simp
      map_smul' := fun _ _ ↦ by
        ext k
        fin_cases k <;> simp }

private lemma matrixTwoEquivFin4_diagProj (A : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    matrixTwoEquivFin4 (diagProj 2 A) = polydiscProj 4 2 (matrixTwoEquivFin4 A) := by
  ext k; fin_cases k <;> simp [matrixTwoEquivFin4, diagProj_def]

private lemma matrixTwoEquivFin4_image_diagPolydisc :
    matrixTwoEquivFin4 '' diagPolydisc 2 = polydiscSlice 4 2 := by
  ext v; constructor
  · rintro ⟨A, hA, rfl⟩
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · fin_cases k
      · simpa [matrixTwoEquivFin4] using hA.1 0
      · simpa [matrixTwoEquivFin4] using hA.1 1
      · simp at hk
      · simp at hk
    · fin_cases k
      · simp at hk
      · simp at hk
      · simpa [matrixTwoEquivFin4] using hA.2 0 1 (by decide)
      · simpa [matrixTwoEquivFin4] using hA.2 1 0 (by decide)
  · intro hv
    refine ⟨matrixTwoEquivFin4.symm v, ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩,
      matrixTwoEquivFin4.apply_symm_apply v⟩
    · fin_cases i
      · simpa [matrixTwoEquivFin4] using hv.1 0 (by decide)
      · simpa [matrixTwoEquivFin4] using hv.1 1 (by decide)
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simpa [matrixTwoEquivFin4] using hv.2 2 (by decide)
      · simpa [matrixTwoEquivFin4] using hv.2 3 (by decide)
      · exact absurd rfl hij

/-- The image of `Complex.matrixTwoHarishChandraDomain.domain` under `matrixTwoEquivFin4` satisfies
`IsPolydiscBoundaryProjected · 2` in `Fin 4 → ℂ`. -/
theorem isPolydiscBoundaryProjected_matrixTwoHarishChandraDomain :
    IsPolydiscBoundaryProjected
      (matrixTwoEquivFin4 '' Complex.matrixTwoHarishChandraDomain.domain) 2 := by
  rw [matrixTwoHarishChandraDomain_domain_eq_matrixBall]
  refine ⟨by rw [← matrixTwoEquivFin4_image_diagPolydisc]
             exact Set.image_mono (diagPolydisc_subset_matrixBall 2),
    by rintro _ ⟨A, hA, rfl⟩
       rw [← matrixTwoEquivFin4_diagProj, ← matrixTwoEquivFin4_image_diagPolydisc]
       exact Set.mem_image_of_mem _ (diagProj_mapsTo_diagPolydisc 2 hA),
    fun z hz hproj_not ↦ ?_⟩
  have hfront_eq := matrixTwoEquivFin4.toHomeomorph.image_frontier (Complex.matrixBall 2 2)
  change matrixTwoEquivFin4 '' frontier (Complex.matrixBall 2 2) =
    frontier (matrixTwoEquivFin4 '' Complex.matrixBall 2 2) at hfront_eq
  rw [← hfront_eq] at hz; obtain ⟨A, hA_front, rfl⟩ := hz
  have hA_diff := matrixTwoBall_diagProj_boundary A hA_front fun hmem ↦ hproj_not <| by
    rw [← matrixTwoEquivFin4_diagProj, ← matrixTwoEquivFin4_image_diagPolydisc]
    exact Set.mem_image_of_mem _ hmem
  have hcl_eq : matrixTwoEquivFin4 '' closure (diagPolydisc 2) = closure (polydiscSlice 4 2) := by
    rw [← matrixTwoEquivFin4_image_diagPolydisc]
    exact matrixTwoEquivFin4.toHomeomorph.image_closure (diagPolydisc 2)
  refine ⟨hcl_eq ▸ Set.mem_image_of_mem _ hA_diff.1, fun hmem ↦ ?_⟩
  rw [← matrixTwoEquivFin4_image_diagPolydisc] at hmem
  obtain ⟨B, hB, hBA⟩ := hmem; exact hA_diff.2 (matrixTwoEquivFin4.injective hBA ▸ hB)

/-- **Origin fixing on `Complex.matrixTwoHarishChandraDomain`**: at the diagonal boundary point
`e₀₀ = Matrix.single 0 0 1`, any holomorphic self-map `F` of
`Complex.matrixTwoHarishChandraDomain.domain` satisfying `IsBurnsKrantzAt` fixes `0`. -/
theorem matrixTwoBall_burns_krantz_at_origin
    {F : EuclideanSpace ℂ (Fin 2 × Fin 2) → EuclideanSpace ℂ (Fin 2 × Fin 2)}
    (hF : IsBurnsKrantzAt Complex.matrixTwoHarishChandraDomain.domain
      ((Complex.toMatrix 2 2).symm (Matrix.single 0 0 (1 : ℂ))) F) :
    F 0 = 0 := by
  let p : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
    (Complex.toMatrix 2 2).symm (Matrix.single 0 0 (1 : ℂ))
  have hp_cl : p ∈ closure (diagPolydisc 2) := by
    rw [closure_diagPolydisc]
    exact ⟨fun i ↦ by fin_cases i <;> simp [p, Matrix.single],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [p, Matrix.single] at hij ⊢⟩
  have hp_not : p ∉ diagPolydisc 2 := fun hmem ↦ by
    have hlt := hmem.1 0; simp [p, Matrix.single] at hlt
  have hcl_eq : matrixTwoEquivFin4 '' closure (diagPolydisc 2) = closure (polydiscSlice 4 2) := by
    rw [← matrixTwoEquivFin4_image_diagPolydisc]
    exact matrixTwoEquivFin4.toHomeomorph.image_closure (diagPolydisc 2)
  have hp'_slice : matrixTwoEquivFin4 p ∈ closure (polydiscSlice 4 2) \ polydiscSlice 4 2 := by
    refine ⟨hcl_eq ▸ Set.mem_image_of_mem _ hp_cl, fun hmem ↦ ?_⟩
    rw [← matrixTwoEquivFin4_image_diagPolydisc] at hmem
    obtain ⟨B, hB, hBp⟩ := hmem; exact hp_not (matrixTwoEquivFin4.injective hBp ▸ hB)
  have hD'_bdd :
      Bornology.IsBounded (matrixTwoEquivFin4 '' Complex.matrixTwoHarishChandraDomain.domain) :=
    matrixTwoEquivFin4.toContinuousLinearMap.lipschitzWith.isBounded_image
      Complex.matrixTwoHarishChandraDomain.isBounded_domain
  have hF' := (isBurnsKrantzAt_continuousLinearEquiv_iff matrixTwoEquivFin4
    Complex.matrixTwoHarishChandraDomain.domain p F).mpr hF
  have h0' := remark_bounded_symmetric_domain_burns_krantz_at_origin (by decide : 1 ≤ 2)
    (by decide : 2 ≤ 4) hD'_bdd
    isPolydiscBoundaryProjected_matrixTwoHarishChandraDomain hp'_slice hF'
  exact matrixTwoEquivFin4.injective (by simpa using h0')

private lemma det_one_sub_conjTranspose_mul_ne_zero_of_mem_closure
    {A Z : EuclideanSpace ℂ (Fin 2 × Fin 2)}
    (hA : A ∈ Complex.matrixTwoBall) (hZ : Z ∈ closure Complex.matrixTwoBall) :
    (1 - (Complex.toMatrixTwo A)ᴴ * Complex.toMatrixTwo Z).det ≠ 0 := by
  intro h0; obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 v
  have hx_ne : x ≠ 0 := fun h ↦ hv_ne (congrArg WithLp.ofLp h)
  let M_A := Complex.toMatrix 2 2 A; let M_Z := Complex.toMatrix 2 2 Z
  have hA' := conjTranspose_mem_matrixBall (matrixTwoBall_eq_matrixBall ▸ hA)
  let y : EuclideanSpace ℂ (Fin 2) := M_Z.toEuclideanLin x
  have hAx : M_Aᴴ.toEuclideanLin y = x := by
    ext i; have hi := congrFun hv0 i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hi
    simpa [M_A, M_Z, x, y, toMatrixTwo_eq_toMatrix, Matrix.toLpLin_apply,
      Matrix.mulVec_mulVec] using hi.symm
  have hy_ne : y ≠ 0 := fun hy0 ↦ by rw [hy0, map_zero] at hAx; exact hx_ne hAx.symm
  have hy_le := norm_toEuclideanLin_le_of_mem_closure_matrixBall
    (matrixTwoBall_eq_matrixBall ▸ hZ) x
  have hlt := Complex.mem_matrixBall_iff_norm_toEuclideanLin_lt.mp hA' y hy_ne
  rw [Complex.toMatrix_toMatrix_symm, hAx] at hlt; linarith

private lemma differentiableOn_matrixTwoMobius_det_ne_zero
    {A : EuclideanSpace ℂ (Fin 2 × Fin 2)} :
    DifferentiableOn ℂ (Complex.matrixTwoMobius A)
      {W | (1 - (Complex.toMatrixTwo A)ᴴ * Complex.toMatrixTwo W).det ≠ 0} := by
  let a := Complex.toMatrixTwo A
  let DL := Complex.posHermSqrt2 (1 - a * aᴴ); let DR := Complex.posHermSqrt2 (1 - aᴴ * a)
  let M : EuclideanSpace ℂ (Fin 2 × Fin 2) → Matrix (Fin 2) (Fin 2) ℂ :=
    fun W ↦ 1 - aᴴ * Complex.toMatrixTwo W
  have hM (i j : Fin 2) : Differentiable ℂ (fun W ↦ M W i j) := by
    simp only [M, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Complex.toMatrixTwo_apply]
    exact (differentiable_const _).sub
      (((differentiable_const _).mul (EuclideanSpace.proj (𝕜 := ℂ) (0, j)).differentiable).add
        ((differentiable_const _).mul (EuclideanSpace.proj (𝕜 := ℂ) (1, j)).differentiable))
  have hdet : Differentiable ℂ (fun W ↦ (M W).det) := by
    rw [show (fun W ↦ (M W).det) = fun W ↦ M W 0 0 * M W 1 1 - M W 0 1 * M W 1 0 from
      funext fun _ ↦ Matrix.det_fin_two _]
    exact ((hM 0 0).mul (hM 1 1)).sub ((hM 0 1).mul (hM 1 0))
  have hadj (i j : Fin 2) : Differentiable ℂ (fun W ↦ (M W).adjugate i j) := by
    fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_two, Matrix.of_apply]
    exacts [hM 1 1, (hM 0 1).neg, (hM 1 0).neg, hM 0 0]
  have hmul (F₁ F₂ : EuclideanSpace ℂ (Fin 2 × Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
      (hF₁ : ∀ i j, Differentiable ℂ (fun W ↦ F₁ W i j))
      (hF₂ : ∀ i j, Differentiable ℂ (fun W ↦ F₂ W i j)) (i j : Fin 2) :
      Differentiable ℂ (fun W ↦ (F₁ W * F₂ W) i j) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact ((hF₁ i 0).mul (hF₂ 0 j)).add ((hF₁ i 1).mul (hF₂ 1 j))
  have hN := hmul _ (fun _ ↦ DR) (hmul _ (fun W ↦ (M W).adjugate)
    (hmul (fun _ ↦ DL⁻¹) (fun W ↦ a - Complex.toMatrixTwo W) (fun _ _ ↦ differentiable_const _)
      fun i j ↦ by
        simp only [Matrix.sub_apply, Complex.toMatrixTwo_apply]
        exact (differentiable_const _).sub
          (EuclideanSpace.proj (𝕜 := ℂ) (i, j)).differentiable) hadj)
    (fun _ _ ↦ differentiable_const _)
  rw [show Complex.matrixTwoMobius A = fun W ↦ ((M W).det)⁻¹ •
      Complex.toMatrixTwo.symm (DL⁻¹ * (a - Complex.toMatrixTwo W) * (M W).adjugate * DR) by
    ext W ⟨i, j⟩; rw [Complex.matrixTwoMobius_def, Matrix.inv_def (M W), Ring.inverse_eq_inv']
    simp [DL, DR, M, a]]
  let e : (Fin 2 × Fin 2) → EuclideanSpace ℂ (Fin 2 × Fin 2) :=
    fun p ↦ EuclideanSpace.single p (1 : ℂ)
  have hN_diff : Differentiable ℂ (fun W ↦ Complex.toMatrixTwo.symm
      (DL⁻¹ * (a - Complex.toMatrixTwo W) * (M W).adjugate * DR)) := by
    rw [show (fun W ↦ Complex.toMatrixTwo.symm
        (DL⁻¹ * (a - Complex.toMatrixTwo W) * (M W).adjugate * DR)) = fun W ↦ ∑ p : Fin 2 × Fin 2,
        ((DL⁻¹ * (a - Complex.toMatrixTwo W) * (M W).adjugate * DR) p.1 p.2) • e p by
      ext W ⟨i, j⟩
      fin_cases i
      · fin_cases j <;> simp [e, Fintype.sum_prod_type, Fin.sum_univ_two]
      · fin_cases j <;> simp [e, Fintype.sum_prod_type, Fin.sum_univ_two]]
    exact Differentiable.fun_sum fun p _ ↦ (hN p.1 p.2).smul_const (e p)
  exact (hdet.differentiableOn.inv fun _ hW ↦ hW).smul hN_diff.differentiableOn

private lemma exists_unitary_diag_fin2 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ U V : Matrix (Fin 2) (Fin 2) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      ∀ i j : Fin 2, i ≠ j → (Uᴴ * M * V) i j = 0 := by
  have hH : (Mᴴ * M).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self M
  let b := hH.eigenvectorBasis; let V : Matrix (Fin 2) (Fin 2) ℂ := hH.eigenvectorUnitary
  have hVH_V : Vᴴ * V = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hV_VH : V * Vᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  let w₀ := M.toEuclideanLin (b 0); let w₁ := M.toEuclideanLin (b 1)
  have hw_orth : inner ℂ w₀ w₁ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm,
      show star w₀.ofLp ⬝ᵥ w₁.ofLp = star (b 0).ofLp ⬝ᵥ ((Mᴴ * M) *ᵥ (b 1).ofLp) by
        simp [w₀, w₁, Matrix.toLpLin_apply, Matrix.star_mulVec, Matrix.dotProduct_mulVec],
      hH.mulVec_eigenvectorBasis 1, dotProduct_smul, dotProduct_comm,
      ← EuclideanSpace.inner_eq_star_dotProduct, b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1),
      smul_zero]
  let perp (u : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 ![-conj (u.ofLp 1), conj (u.ofLp 0)]
  have hperp {u : EuclideanSpace ℂ (Fin 2)} (hu : ‖u‖ = 1) :
      ‖perp u‖ = 1 ∧ inner ℂ u (perp u) = 0 := by
    have hu2 : ‖u.ofLp 0‖ ^ 2 + ‖u.ofLp 1‖ ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq u; rw [hu, Fin.sum_univ_two] at h; linarith
    have hsq : ‖perp u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [perp]; linarith
    refine ⟨by nlinarith [norm_nonneg (perp u)], ?_⟩
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [perp, RCLike.inner_apply]; ring
  have hunit {w : EuclideanSpace ℂ (Fin 2)} (hw : w ≠ 0) :
      ‖((‖w‖⁻¹ : ℝ) : ℂ) • w‖ = 1 ∧ w = (‖w‖ : ℂ) • (((‖w‖⁻¹ : ℝ) : ℂ) • w) := by
    have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    refine ⟨by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
      inv_mul_cancel₀ hn.ne'], ?_⟩
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn.ne', Complex.ofReal_one, one_smul]
  have horth_pair : ∃ u₀ u₁ : EuclideanSpace ℂ (Fin 2),
      ‖u₀‖ = 1 ∧ ‖u₁‖ = 1 ∧ inner ℂ u₀ u₁ = 0 ∧
        w₀ = (‖w₀‖ : ℂ) • u₀ ∧ w₁ = (‖w₁‖ : ℂ) • u₁ := by
    by_cases h0 : w₀ = 0 <;> by_cases h1 : w₁ = 0
    · let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
      obtain ⟨hp, ho⟩ := hperp (show ‖e₀‖ = 1 by simp [e₀])
      exact ⟨e₀, perp e₀, by simp [e₀], hp, ho, by simp [h0], by simp [h1]⟩
    · obtain ⟨hu₁, hw₁⟩ := hunit h1; obtain ⟨hp, ho⟩ := hperp hu₁
      exact ⟨perp _, _, hp, hu₁, by rw [← inner_conj_symm, ho, map_zero], by simp [h0], hw₁⟩
    · obtain ⟨hu₀, hw₀⟩ := hunit h0; obtain ⟨hp, ho⟩ := hperp hu₀
      exact ⟨_, perp _, hu₀, hp, ho, hw₀, by simp [h1]⟩
    · obtain ⟨hu₀, hw₀⟩ := hunit h0; obtain ⟨hu₁, hw₁⟩ := hunit h1
      exact ⟨_, _, hu₀, hu₁, by rw [inner_smul_left, inner_smul_right, hw_orth]; simp, hw₀, hw₁⟩
  obtain ⟨u₀, u₁, hu₀, hu₁, hu_orth, hw₀_eq, hw₁_eq⟩ := horth_pair
  let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if j = 0 then u₀.ofLp i else u₁.ofLp i
  have hUH_U : Uᴴ * U = 1 := by
    have hdot (x y : EuclideanSpace ℂ (Fin 2)) :
        conj (x.ofLp 0) * y.ofLp 0 + conj (x.ofLp 1) * y.ofLp 1 = inner ℂ x y := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, mul_comm]
    have hu_orth' : inner ℂ u₁ u₀ = 0 := by rw [← inner_conj_symm, hu_orth, map_zero]
    ext i j
    fin_cases i
    · fin_cases j <;>
        simp [U, Matrix.mul_apply, Fin.sum_univ_two, hdot, inner_self_eq_norm_sq_to_K, hu₀, hu_orth]
    · fin_cases j <;>
        simp [U, Matrix.mul_apply, Fin.sum_univ_two, hdot, inner_self_eq_norm_sq_to_K, hu₁,
          hu_orth']
  have hU_u : IsUnit U.det :=
    isUnit_iff_exists_inv'.mpr ⟨Uᴴ.det, by rw [← Matrix.det_mul, hUH_U, Matrix.det_one]⟩
  have hU_UH : U * Uᴴ = 1 := by
    calc U * Uᴴ = U * (Uᴴ * U) * U⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU_u, mul_one]
      _ = 1 := by rw [hUH_U, mul_one, Matrix.mul_nonsing_inv _ hU_u]
  have hMV : M * V = U * Matrix.diagonal ![(‖w₀‖ : ℂ), (‖w₁‖ : ℂ)] := by
    ext i j
    rw [show (M * V) i j = (M.toEuclideanLin (b j)).ofLp i by
      simp [Matrix.mul_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, V, b,
        Matrix.IsHermitian.eigenvectorUnitary_apply]]
    fin_cases j
    · simpa [w₀, U, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using congrArg (·.ofLp i) hw₀_eq
    · simpa [w₁, U, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using congrArg (·.ofLp i) hw₁_eq
  exact ⟨U, V, hUH_U, hU_UH, hVH_V, hV_VH, fun i j hij ↦ by
    rw [Matrix.mul_assoc, hMV, ← Matrix.mul_assoc, hUH_U, one_mul, Matrix.diagonal_apply_ne _ hij]⟩

/-- **Global Burns–Krantz rigidity for `D^{\mathrm{I}}_{2,2}`**: the irreducible rank-2
Harish-Chandra bounded symmetric domain `Complex.matrixTwoHarishChandraDomain` has Burns–Krantz
rigidity at every boundary point `p ∈ frontier Complex.matrixTwoHarishChandraDomain.domain`. -/
theorem matrixTwoBall_burns_krantz {p : EuclideanSpace ℂ (Fin 2 × Fin 2)}
    (hp : p ∈ frontier Complex.matrixTwoHarishChandraDomain.domain) :
    HasBurnsKrantzRigidityAt Complex.matrixTwoHarishChandraDomain.domain p := by
  rw [Complex.matrixTwoHarishChandraDomain_domain] at hp ⊢
  refine remark_bounded_symmetric_domain_burns_krantz (by decide : 1 ≤ 2) (by decide : 2 ≤ 4) hp ?_
  intro A hA
  let U_A : Set (EuclideanSpace ℂ (Fin 2 × Fin 2)) :=
    {W | (1 - (Complex.toMatrixTwo A)ᴴ * Complex.toMatrixTwo W).det ≠ 0}
  have hU_open : IsOpen U_A := by
    have hentry (i j : Fin 2) : Continuous fun W : EuclideanSpace ℂ (Fin 2 × Fin 2) ↦
        (1 - (Complex.toMatrixTwo A)ᴴ * Complex.toMatrixTwo W) i j := by
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Complex.toMatrixTwo_apply]
      exact continuous_const.sub
        ((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℂ) (0, j)).continuous).add
          (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℂ) (1, j)).continuous))
    refine isOpen_ne.preimage ?_
    rw [show (fun W ↦ (1 - (Complex.toMatrixTwo A)ᴴ * Complex.toMatrixTwo W).det) = fun W ↦
        (1 - (Complex.toMatrixTwo A)ᴴ * Complex.toMatrixTwo W) 0 0 *
          (1 - (Complex.toMatrixTwo A)ᴴ * Complex.toMatrixTwo W) 1 1 -
        (1 - (Complex.toMatrixTwo A)ᴴ * Complex.toMatrixTwo W) 0 1 *
          (1 - (Complex.toMatrixTwo A)ᴴ * Complex.toMatrixTwo W) 1 0 from
      funext fun _ ↦ Matrix.det_fin_two _]
    exact ((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0))
  have hcl_sub : closure Complex.matrixTwoBall ⊆ U_A := fun W hW ↦
    det_one_sub_conjTranspose_mul_ne_zero_of_mem_closure hA hW
  have hmob_cont : ContinuousOn (Complex.matrixTwoMobius A) U_A :=
    differentiableOn_matrixTwoMobius_det_ne_zero.continuousOn
  have hmob_cl : Set.MapsTo (Complex.matrixTwoMobius A)
      (closure Complex.matrixTwoBall) (closure Complex.matrixTwoBall) := fun W hW ↦
    closure_mono (Set.mapsTo_iff_image_subset.mp (Complex.mapsTo_matrixTwoMobius hA))
      ((hmob_cont.mono hcl_sub).image_closure ⟨W, hW, rfl⟩)
  let p₁ := Complex.matrixTwoMobius A p
  have hp_cl : p ∈ closure Complex.matrixTwoBall := frontier_subset_closure hp
  have hp₁_cl : p₁ ∈ closure Complex.matrixTwoBall := hmob_cl hp_cl
  have hp₁_invol : Complex.matrixTwoMobius A p₁ = p := by
    have hcomp_cont : ContinuousOn (Complex.matrixTwoMobius A ∘ Complex.matrixTwoMobius A)
        (closure Complex.matrixTwoBall) :=
      (hmob_cont.mono hcl_sub).comp (hmob_cont.mono hcl_sub) hmob_cl
    have h1 : Tendsto (Complex.matrixTwoMobius A ∘ Complex.matrixTwoMobius A)
        (𝓝[Complex.matrixTwoBall] p) (𝓝 (Complex.matrixTwoMobius A p₁)) :=
      (hcomp_cont p hp_cl).mono_left (nhdsWithin_mono p subset_closure)
    have h2 : Tendsto (Complex.matrixTwoMobius A ∘ Complex.matrixTwoMobius A)
        (𝓝[Complex.matrixTwoBall] p) (𝓝 p) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun W hW ↦
          (Complex.matrixTwoMobius_matrixTwoMobius hA hW).symm)
    have : (𝓝[Complex.matrixTwoBall] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hp_cl
    exact tendsto_nhds_unique h1 h2
  have hp₁_front : p₁ ∈ frontier Complex.matrixTwoBall :=
    ⟨hp₁_cl, fun hint ↦ hp.2 (Complex.isOpen_matrixTwoBall.interior_eq.symm ▸
      (hp₁_invol ▸ Complex.mapsTo_matrixTwoMobius hA (interior_subset hint)))⟩
  obtain ⟨U, V, hUH_U, hU_UH, hVH_V, hV_VH, hdiag_p₁⟩ :=
    exists_unitary_diag_fin2 (Complex.toMatrix 2 2 p₁)
  let L_UV : EuclideanSpace ℂ (Fin 2 × Fin 2) ≃L[ℂ] EuclideanSpace ℂ (Fin 2 × Fin 2) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun W ↦ (Complex.toMatrix 2 2).symm (Uᴴ * Complex.toMatrix 2 2 W * V)
        invFun := fun W ↦ (Complex.toMatrix 2 2).symm (U * Complex.toMatrix 2 2 W * Vᴴ)
        left_inv := fun W ↦ (Complex.toMatrix 2 2).injective <| by
          simp only [Complex.toMatrix_toMatrix_symm, Matrix.mul_assoc]
          rw [hV_VH, Matrix.mul_one, ← Matrix.mul_assoc U, hU_UH, Matrix.one_mul]
        right_inv := fun W ↦ (Complex.toMatrix 2 2).injective <| by
          simp only [Complex.toMatrix_toMatrix_symm, Matrix.mul_assoc]
          rw [hVH_V, Matrix.mul_one, ← Matrix.mul_assoc Uᴴ, hUH_U, Matrix.one_mul]
        map_add' := fun _ _ ↦ by simp [map_add, Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun _ _ ↦ by simp [map_smul] }
  have hunitary_norm {Q : Matrix (Fin 2) (Fin 2) ℂ} (hQ : Qᴴ * Q = 1)
      (x : EuclideanSpace ℂ (Fin 2)) : ‖Q.toEuclideanLin x‖ = ‖x‖ := by
    have hinner : inner ℂ (Q.toEuclideanLin x) (Q.toEuclideanLin x) = inner ℂ x x := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct_comm, dotProduct_comm _ (star _)]
      simp [Matrix.toLpLin_apply, Matrix.star_mulVec, Matrix.dotProduct_mulVec, hQ]
    have hsq : ‖Q.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), hinner]
    nlinarith [norm_nonneg (Q.toEuclideanLin x), norm_nonneg x]
  have hVH_norm : ∀ x : EuclideanSpace ℂ (Fin 2), ‖Vᴴ.toEuclideanLin x‖ = ‖x‖ :=
    hunitary_norm (Q := Vᴴ) (by simpa [Matrix.conjTranspose_conjTranspose] using hV_VH)
  have hUH_norm : ∀ x : EuclideanSpace ℂ (Fin 2), ‖Uᴴ.toEuclideanLin x‖ = ‖x‖ :=
    hunitary_norm (Q := Uᴴ) (by simpa [Matrix.conjTranspose_conjTranspose] using hU_UH)
  have hV_norm : ∀ x : EuclideanSpace ℂ (Fin 2), ‖V.toEuclideanLin x‖ = ‖x‖ :=
    hunitary_norm hVH_V
  have hL_UV_img : L_UV '' Complex.matrixTwoBall = Complex.matrixTwoBall := by
    have hmem (W : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
        L_UV W ∈ Complex.matrixTwoBall ↔ W ∈ Complex.matrixTwoBall := by
      rw [matrixTwoBall_eq_matrixBall, Complex.mem_matrixBall_iff_norm_toEuclideanLin_lt,
        Complex.mem_matrixBall_iff_norm_toEuclideanLin_lt]
      have hnorm (x : EuclideanSpace ℂ (Fin 2)) :
          ‖(Complex.toMatrix 2 2 (L_UV W)).toEuclideanLin x‖ =
            ‖(Complex.toMatrix 2 2 W).toEuclideanLin (V.toEuclideanLin x)‖ := by
        have h1 : (Complex.toMatrix 2 2 (L_UV W)).toEuclideanLin x =
            Uᴴ.toEuclideanLin ((Complex.toMatrix 2 2 W).toEuclideanLin (V.toEuclideanLin x)) := by
          ext i; simp [L_UV, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [h1, hUH_norm]
      refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
      · have hVx : Vᴴ.toEuclideanLin x ≠ 0 := fun h0 ↦
          hx (by rw [← norm_eq_zero, ← hVH_norm x, h0, norm_zero])
        have hlt := h (Vᴴ.toEuclideanLin x) hVx
        rw [hnorm, hVH_norm,
          show V.toEuclideanLin (Vᴴ.toEuclideanLin x) = x by
            ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hV_VH]] at hlt
        exact hlt
      · have hVx : V.toEuclideanLin x ≠ 0 := fun h0 ↦
          hx (by rw [← norm_eq_zero, ← hV_norm x, h0, norm_zero])
        rw [hnorm, ← hV_norm x]; exact h _ hVx
    ext W
    exact ⟨fun ⟨X, hX, hXW⟩ ↦ hXW ▸ (hmem X).mpr hX,
      fun hW ↦ ⟨L_UV.symm W, (hmem _).mp (by simpa using hW), L_UV.apply_symm_apply W⟩⟩
  let Ψ : EuclideanSpace ℂ (Fin 2 × Fin 2) ≃L[ℂ] (Fin 4 → ℂ) := L_UV.trans matrixTwoEquivFin4
  let D' : Set (Fin 4 → ℂ) := matrixTwoEquivFin4 '' Complex.matrixTwoBall
  have hΨ_img : Ψ '' Complex.matrixTwoBall = D' := by
    have hcomp : (Ψ : EuclideanSpace ℂ (Fin 2 × Fin 2) → (Fin 4 → ℂ)) =
        matrixTwoEquivFin4 ∘ L_UV := rfl
    rw [hcomp, Set.image_comp, hL_UV_img]
  let Φ := fun W ↦ Ψ (Complex.matrixTwoMobius A W)
  let Φinv := fun v ↦ Complex.matrixTwoMobius A (Ψ.symm v)
  let p' : Fin 4 → ℂ := Ψ p₁
  have hLp₁_front : L_UV p₁ ∈ frontier (Complex.matrixBall 2 2) := by
    have h := L_UV.toHomeomorph.image_frontier Complex.matrixTwoBall
    change L_UV '' frontier Complex.matrixTwoBall = frontier (L_UV '' Complex.matrixTwoBall) at h
    rw [hL_UV_img, matrixTwoBall_eq_matrixBall] at h
    exact h ▸ Set.mem_image_of_mem _ (matrixTwoBall_eq_matrixBall ▸ hp₁_front)
  have hLp₁_cl : L_UV p₁ ∈ closure (diagPolydisc 2) := by
    rw [closure_diagPolydisc]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ by simpa [L_UV] using hdiag_p₁ i j hij⟩
    let e : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single i (1 : ℂ)
    have hcoord : ((Complex.toMatrix 2 2 (L_UV p₁)).toEuclideanLin e).ofLp i =
        Complex.toMatrix 2 2 (L_UV p₁) i i := by simp [e, Matrix.toLpLin_apply]
    calc ‖Complex.toMatrix 2 2 (L_UV p₁) i i‖
        = ‖((Complex.toMatrix 2 2 (L_UV p₁)).toEuclideanLin e).ofLp i‖ := by rw [hcoord]
      _ ≤ ‖(Complex.toMatrix 2 2 (L_UV p₁)).toEuclideanLin e‖ := PiLp.norm_apply_le _ i
      _ ≤ ‖e‖ := norm_toEuclideanLin_le_of_mem_closure_matrixBall
          (frontier_subset_closure hLp₁_front) e
      _ = 1 := by simp [e]
  have hLp₁_not : L_UV p₁ ∉ diagPolydisc 2 := fun hmem ↦
    hLp₁_front.2 ((Complex.isOpen_matrixBall 2 2).interior_eq.symm ▸
      diagPolydisc_subset_matrixBall 2 hmem)
  have hcl_eq : matrixTwoEquivFin4 '' closure (diagPolydisc 2) = closure (polydiscSlice 4 2) := by
    rw [← matrixTwoEquivFin4_image_diagPolydisc]
    exact matrixTwoEquivFin4.toHomeomorph.image_closure (diagPolydisc 2)
  have hp'_slice : p' ∈ closure (polydiscSlice 4 2) \ polydiscSlice 4 2 := by
    refine ⟨hcl_eq ▸ Set.mem_image_of_mem _ hLp₁_cl, fun hmem ↦ ?_⟩
    rw [← matrixTwoEquivFin4_image_diagPolydisc] at hmem
    obtain ⟨B, hB, hBeq⟩ := hmem; exact hLp₁_not (matrixTwoEquivFin4.injective hBeq ▸ hB)
  have hp'_front : p' ∈ frontier D' := by
    have h := Ψ.toHomeomorph.image_frontier Complex.matrixTwoBall
    change Ψ '' frontier Complex.matrixTwoBall = frontier (Ψ '' Complex.matrixTwoBall) at h
    rw [hΨ_img] at h; exact h ▸ Set.mem_image_of_mem _ hp₁_front
  have hΨsymm_maps : Set.MapsTo Ψ.symm D' Complex.matrixTwoBall := by
    rintro v hv; rw [← hΨ_img] at hv; obtain ⟨W, hW, rfl⟩ := hv; simpa using hW
  have hΦ_lip : IsLipschitzAtBoundaryPt Complex.matrixTwoBall p Φ p' :=
    IsLipschitzAtBoundaryPt.of_analyticAt Complex.matrixTwoBall
      ((Ψ.differentiable.comp_differentiableOn
        differentiableOn_matrixTwoMobius_det_ne_zero).analyticAt_of_finiteDimensional
          (hU_open.mem_nhds (hcl_sub hp_cl)))
  have hΦinv_lip : IsLipschitzAtBoundaryPt D' p' Φinv p := by
    have hval : Φinv p' = p := by simp [Φinv, p', hp₁_invol]
    have hΨU_open : IsOpen (Ψ '' U_A) := Ψ.toHomeomorph.isOpenMap U_A hU_open
    have hmaps_U : Set.MapsTo Ψ.symm (Ψ '' U_A) U_A := by
      rintro _ ⟨W, hW, rfl⟩; simpa using hW
    exact hval ▸ IsLipschitzAtBoundaryPt.of_analyticAt D'
      ((differentiableOn_matrixTwoMobius_det_ne_zero.comp Ψ.symm.differentiable.differentiableOn
        hmaps_U).analyticAt_of_finiteDimensional
          (hΨU_open.mem_nhds (Set.mem_image_of_mem _ (hcl_sub hp₁_cl))))
  have hD'_assump : IsPolydiscBoundaryProjected D' 2 := by
    have h := isPolydiscBoundaryProjected_matrixTwoHarishChandraDomain
    rwa [Complex.matrixTwoHarishChandraDomain_domain] at h
  refine ⟨D', p', Φ, Φinv,
    matrixTwoEquivFin4.toContinuousLinearMap.lipschitzWith.isBounded_image
      Complex.isBounded_matrixTwoBall,
    hD'_assump,
    hp'_front, hp'_slice,
    Ψ.differentiable.comp_differentiableOn (Complex.differentiableOn_matrixTwoMobius hA),
    fun W hW ↦ hΨ_img ▸ Set.mem_image_of_mem _ (Complex.mapsTo_matrixTwoMobius hA hW),
    (Complex.differentiableOn_matrixTwoMobius hA).comp Ψ.symm.differentiable.differentiableOn
      hΨsymm_maps,
    fun v hv ↦ Complex.mapsTo_matrixTwoMobius hA (hΨsymm_maps hv),
    fun W hW ↦ by simp [Φ, Φinv, Complex.matrixTwoMobius_matrixTwoMobius hA hW],
    fun v hv ↦ by simp [Φ, Φinv, Complex.matrixTwoMobius_matrixTwoMobius hA (hΨsymm_maps hv)],
    hΦ_lip, hΦinv_lip, by simp [Φ]⟩

end MatrixBallTwo

/-! ### Sharp `n ≤ 2` characterization for `D^{\mathrm{I}}_{n,n}` and non-vacuity witnesses -/

section MatrixBallGeThree

/-- For every `n ≥ 3`, the Cartan domain `D^{\mathrm{I}}_{n,n}` (`Complex.matrixBall n n`) fails
the diagonal polydisc projection boundary condition: there exists a boundary matrix
`A₀ ∈ frontier (Complex.matrixBall n n)` whose diagonal projection leaves `diagPolydisc n` yet
`A₀ ∉ closure (diagPolydisc n)`. -/
theorem matrixBall_diagProj_boundary_not_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ∃ A ∈ frontier (Complex.matrixBall n n),
      diagProj n A ∉ diagPolydisc n ∧ A ∉ closure (diagPolydisc n) := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩; let i₂ : Fin n := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by dsimp [i₀, i₁]; omega)
  have h02 : i₀ ≠ i₂ := Fin.ne_of_val_ne (by dsimp [i₀, i₂]; omega)
  have h12 : i₁ ≠ i₂ := Fin.ne_of_val_ne (by dsimp [i₁, i₂]; omega)
  let M₀ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦
    if (i = i₀ ∧ j = i₀) ∨ (i = i₁ ∧ j = i₂) ∨ (i = i₂ ∧ j = i₁) then (1 : ℂ) else 0
  let A₀ : EuclideanSpace ℂ (Fin n × Fin n) := (Complex.toMatrix n n).symm M₀
  have hM₀_eq : Complex.toMatrix n n A₀ = M₀ := Complex.toMatrix_toMatrix_symm n n M₀
  let τ : Equiv.Perm (Fin n) := Equiv.swap i₁ i₂
  have hM₀_mulVec (x : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
      ‖(M₀.toEuclideanLin x).ofLp i‖ ^ 2 ≤ ‖x.ofLp (τ i)‖ ^ 2 := by
    have hrow : (M₀.toEuclideanLin x).ofLp i =
        if i = i₀ then x.ofLp i₀ else if i = i₁ then x.ofLp i₂
        else if i = i₂ then x.ofLp i₁ else 0 := by
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      by_cases hi0 : i = i₀
      · subst hi0; rw [Finset.sum_eq_single i₀]
        · simp [M₀]
        · intro j _ hj; simp [M₀, hj, h01, h02]
        · exact fun h ↦ (h (Finset.mem_univ _)).elim
      · by_cases hi1 : i = i₁
        · subst hi1; rw [Finset.sum_eq_single i₂]
          · simp [M₀, hi0]
          · intro j _ hj; simp [M₀, hi0, hj, h12]
          · exact fun h ↦ (h (Finset.mem_univ _)).elim
        · by_cases hi2 : i = i₂
          · subst hi2; rw [Finset.sum_eq_single i₁]
            · simp [M₀, hi0, hi1]
            · intro j _ hj; simp [M₀, hi0, hi1, hj]
            · exact fun h ↦ (h (Finset.mem_univ _)).elim
          · simp [M₀, hi0, hi1, hi2]
    rw [hrow]
    by_cases hi0 : i = i₀
    · subst hi0; simp [Equiv.swap_apply_of_ne_of_ne h01 h02, τ]
    · by_cases hi1 : i = i₁; · subst hi1; simp [hi0, τ]
      · by_cases hi2 : i = i₂; · subst hi2; simp [hi0, hi1, τ]
        · simp [hi0, hi1, hi2]
  have hM₀_contr (x : EuclideanSpace ℂ (Fin n)) : ‖M₀.toEuclideanLin x‖ ≤ ‖x‖ := by
    have hsq : ‖M₀.toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin n, ‖(M₀.toEuclideanLin x).ofLp i‖ ^ 2
          ≤ ∑ i : Fin n, ‖x.ofLp (τ i)‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hM₀_mulVec x i
        _ = ∑ i : Fin n, ‖x.ofLp i‖ ^ 2 := Equiv.sum_comp τ fun i ↦ ‖x.ofLp i‖ ^ 2
    nlinarith [norm_nonneg (M₀.toEuclideanLin x), norm_nonneg x]
  have hA₀_cl : A₀ ∈ closure (Complex.matrixBall n n) := by
    have htend : Tendsto (fun t : ℝ ↦ (t : ℂ) • A₀) (𝓝[<] (1 : ℝ)) (𝓝 A₀) := by
      have h1 : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
        simpa using (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa using h1.smul (tendsto_const_nhds (x := A₀))
    refine mem_closure_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ⟨ht0, ht1⟩
    rw [Complex.mem_matrixBall_iff_norm_toEuclideanLin_lt]; intro x hx
    have hsmul : (Complex.toMatrix n n ((t : ℂ) • A₀)).toEuclideanLin x =
        (t : ℂ) • M₀.toEuclideanLin x := by
      rw [map_smul, hM₀_eq]; ext i; simp [Matrix.toLpLin_apply, Matrix.smul_mulVec]
    rw [hsmul, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    calc t * ‖M₀.toEuclideanLin x‖ ≤ t * ‖x‖ := by gcongr; exact hM₀_contr x
      _ < 1 * ‖x‖ := by gcongr
      _ = ‖x‖ := one_mul _
  have hA₀_not_ball : A₀ ∉ Complex.matrixBall n n := fun hmem ↦ by
    let e₀ : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single i₀ (1 : ℂ)
    have hlt := Complex.mem_matrixBall_iff_norm_toEuclideanLin_lt_one.mp hmem e₀ (by simp [e₀])
    have heval : ((Complex.toMatrix n n A₀).toEuclideanLin e₀).ofLp i₀ = 1 := by
      rw [hM₀_eq]; simp [e₀, M₀, Matrix.toLpLin_apply]
    have hle : (1 : ℝ) ≤ ‖(Complex.toMatrix n n A₀).toEuclideanLin e₀‖ := by
      simpa [heval] using PiLp.norm_apply_le ((Complex.toMatrix n n A₀).toEuclideanLin e₀) i₀
    linarith
  have hproj_not : diagProj n A₀ ∉ diagPolydisc n := fun hmem ↦ by
    have hlt := hmem.1 i₀
    rw [toMatrix_diagProj, Matrix.diagonal_apply_eq, hM₀_eq] at hlt
    simp [M₀] at hlt
  have hnot_cl : A₀ ∉ closure (diagPolydisc n) := fun hmem ↦ by
    rw [closure_diagPolydisc] at hmem
    have h0 := hmem.2 i₁ i₂ h12
    rw [hM₀_eq] at h0; simp [M₀] at h0
  exact ⟨A₀, ⟨hA₀_cl, fun hint ↦ hA₀_not_ball (interior_subset hint)⟩, hproj_not, hnot_cl⟩

/-- **Sharp Remark 4.2 characterization on `Complex.matrixBall n n`**: the diagonal polydisc
boundary condition holds on `Complex.matrixBall n n` if and only if `n ≤ 2`. -/
theorem matrixBall_diagProj_boundary_iff {n : ℕ} :
    (∀ A ∈ frontier (Complex.matrixBall n n),
        diagProj n A ∉ diagPolydisc n → A ∈ closure (diagPolydisc n) \ diagPolydisc n) ↔
      n ≤ 2 := by
  refine ⟨fun h ↦ ?_, fun hn A hA hnot ↦ ?_⟩
  · by_contra hgt
    obtain ⟨A, hA_front, hproj_not, hnot_cl⟩ :=
      matrixBall_diagProj_boundary_not_of_three_le (n := n) (by omega)
    exact hnot_cl (h A hA_front hproj_not).1
  · interval_cases n
    · exfalso
      have huniv : Complex.matrixBall 0 0 = Set.univ := by
        ext W
        simp only [Set.mem_univ, iff_true]
        rw [Complex.mem_matrixBall_iff_norm_toEuclideanLin_lt]
        intro x hx
        exact (hx (Subsingleton.elim x 0)).elim
      rw [huniv, frontier_univ] at hA
      exact hA
    · have heq : diagPolydisc 1 = Complex.matrixBall 1 1 := by
        refine Subset.antisymm (diagPolydisc_subset_matrixBall 1) fun W hW ↦ ?_
        have hproj : diagProj 1 W = W := by
          apply (Complex.toMatrix 1 1).injective
          rw [toMatrix_diagProj]
          ext i j
          fin_cases i
          fin_cases j
          simp
        exact hproj ▸ diagProj_mapsTo_diagPolydisc 1 hW
      rw [heq]
      exact ⟨frontier_subset_closure hA, fun hmem ↦
        hA.2 ((Complex.isOpen_matrixBall 1 1).interior_eq.symm ▸ hmem)⟩
    · exact matrixTwoBall_diagProj_boundary A hA hnot

/-- Canonical index equivalence `Fin n × Fin n ≃ Fin (n * n)` placing every diagonal index `(i, i)`
at `i.1 < n` and every off-diagonal index `(i, j)` (`i ≠ j`) in `{k | n ≤ k.1}`. -/
def diagFirstEquiv (n : ℕ) : Fin n × Fin n ≃ Fin (n * n) where
  toFun p :=
    let a := Equiv.swap p.2 ⟨0, Nat.zero_lt_of_lt p.2.isLt⟩ p.1
    ⟨p.2.1 + n * a.1, by nlinarith [p.2.isLt, a.isLt]⟩
  invFun k :=
    have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
      subst h0
      exact Fin.elim0 k
    let j : Fin n := ⟨k.1 % n, Nat.mod_lt k.1 hn⟩
    let a : Fin n := ⟨k.1 / n, Nat.div_lt_of_lt_mul (by linarith [k.isLt])⟩
    (Equiv.swap j ⟨0, hn⟩ a, j)
  left_inv := fun ⟨i, j⟩ ↦ by
    have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
    let z₀ : Fin n := ⟨0, hn⟩
    let a : Fin n := Equiv.swap j z₀ i
    set m : ℕ := j.1 + n * a.1 with hm
    have hdm := Nat.div_add_mod m n
    have hmod_lt : m % n < n := Nat.mod_lt m hn
    have hdiv_eq : m / n = a.1 := by
      by_cases hlt : m / n < a.1
      · have hle : m / n + 1 ≤ a.1 := hlt
        have hmul : n * (m / n + 1) ≤ n * a.1 := Nat.mul_le_mul_left n hle
        rw [Nat.mul_add, Nat.mul_one] at hmul
        have hj_lt := j.isLt
        omega
      · by_cases hgt : a.1 < m / n
        · have hle : a.1 + 1 ≤ m / n := hgt
          have hmul : n * (a.1 + 1) ≤ n * (m / n) := Nat.mul_le_mul_left n hle
          rw [Nat.mul_add, Nat.mul_one] at hmul
          have hj_lt := j.isLt
          omega
        · omega
    have hmod_eq : m % n = j.1 := by
      rw [hdiv_eq] at hdm
      omega
    apply Prod.ext
    · apply Fin.ext
      dsimp only
      have hj_eq : (⟨m % n, hmod_lt⟩ : Fin n) = j := Fin.ext hmod_eq
      have ha_eq : (⟨m / n, Nat.div_lt_of_lt_mul (by rw [hm]; nlinarith [j.isLt, a.isLt])⟩ :
          Fin n) = a := Fin.ext hdiv_eq
      rw [hj_eq, ha_eq]
      exact congrArg Fin.val (Equiv.swap_apply_self j z₀ i)
    · exact Fin.ext hmod_eq
  right_inv k := by
    have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
      subst h0
      exact Fin.elim0 k
    apply Fin.ext
    dsimp only
    let j : Fin n := ⟨k.1 % n, Nat.mod_lt k.1 hn⟩
    let a : Fin n := ⟨k.1 / n, Nat.div_lt_of_lt_mul (by linarith [k.isLt])⟩
    have hswap : Equiv.swap j ⟨0, hn⟩ (Equiv.swap j ⟨0, hn⟩ a) = a :=
      Equiv.swap_apply_self j ⟨0, hn⟩ a
    rw [hswap]
    have hdm := Nat.div_add_mod k.1 n
    dsimp only [j, a]
    linarith

@[simp]
theorem diagFirstEquiv_lt_iff {n : ℕ} (p : Fin n × Fin n) :
    (diagFirstEquiv n p : ℕ) < n ↔ p.1 = p.2 := by
  rcases p with ⟨i, j⟩
  let z₀ : Fin n := ⟨0, Nat.zero_lt_of_lt j.isLt⟩
  change j.1 + n * (Equiv.swap j z₀ i).1 < n ↔ i = j
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_⟩
  · have ha0 : (Equiv.swap j z₀ i).1 = 0 := by
      by_contra hne
      have h1 : 1 ≤ (Equiv.swap j z₀ i).1 := Nat.one_le_iff_ne_zero.mpr hne
      have hmul : n * 1 ≤ n * (Equiv.swap j z₀ i).1 := Nat.mul_le_mul_left n h1
      omega
    have ha_eq : Equiv.swap j z₀ i = z₀ := Fin.ext ha0
    have hi := congrArg (Equiv.swap j z₀) ha_eq
    rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at hi
    exact hi
  · subst heq
    rw [Equiv.swap_apply_left]
    simp [z₀]

/-- Canonical `ℂ`-linear topological equivalence
`EuclideanSpace ℂ (Fin n × Fin n) ≃L[ℂ] (Fin (n * n) → ℂ)` placing the `n` diagonal entries first
and the off-diagonal entries in indices `≥ n`. -/
noncomputable def matrixDiagFirstCLE (n : ℕ) :
    EuclideanSpace ℂ (Fin n × Fin n) ≃L[ℂ] (Fin (n * n) → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun A k ↦ A.ofLp ((diagFirstEquiv n).symm k)
      invFun := fun v ↦ WithLp.toLp 2 fun p ↦ v (diagFirstEquiv n p)
      left_inv := fun A ↦ by
        ext p
        simp
      right_inv := fun v ↦ by
        ext k
        simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma matrixDiagFirstCLE_diagProj (n : ℕ) (A : EuclideanSpace ℂ (Fin n × Fin n)) :
    matrixDiagFirstCLE n (diagProj n A) = polydiscProj (n * n) n (matrixDiagFirstCLE n A) := by
  ext k
  let p : Fin n × Fin n := (diagFirstEquiv n).symm k
  have hp : diagFirstEquiv n p = k := (diagFirstEquiv n).apply_symm_apply k
  have hlt_iff : (k : ℕ) < n ↔ p.1 = p.2 := by
    rw [← hp]
    exact diagFirstEquiv_lt_iff p
  change (diagProj n A).ofLp p = if (k : ℕ) < n then A.ofLp p else 0
  have hdiag : (diagProj n A).ofLp p = if p.1 = p.2 then A.ofLp p else 0 := by
    have htm : (diagProj n A).ofLp p = Complex.toMatrix n n (diagProj n A) p.1 p.2 :=
      (Complex.toMatrix_apply n n (diagProj n A) p.1 p.2).symm
    rw [htm, toMatrix_diagProj]
    by_cases hij : p.1 = p.2
    · simp only [hij, ↓reduceIte]
      rw [Matrix.diagonal_apply_eq, Complex.toMatrix_apply]
      exact congrArg A.ofLp (Prod.ext hij.symm rfl)
    · simp only [hij, ↓reduceIte]
      exact Matrix.diagonal_apply_ne _ hij
  rw [hdiag]
  by_cases hk : (k : ℕ) < n
  · simp only [hk, hlt_iff.mp hk, ↓reduceIte]
  · simp only [hk, mt hlt_iff.mpr hk, ↓reduceIte]

private lemma matrixDiagFirstCLE_image_diagPolydisc (n : ℕ) :
    matrixDiagFirstCLE n '' diagPolydisc n = polydiscSlice (n * n) n := by
  ext v
  constructor
  · rintro ⟨A, hA, rfl⟩
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · let p := (diagFirstEquiv n).symm k
      have hp : p.1 = p.2 :=
        (diagFirstEquiv_lt_iff p).mp (by simpa [p] using hk)
      change ‖A.ofLp p‖ < 1
      rw [← Complex.toMatrix_apply, hp]
      exact hA.1 p.2
    · let p := (diagFirstEquiv n).symm k
      have hp : p.1 ≠ p.2 := fun heq ↦
        (not_lt.mpr hk) (by simpa [p] using (diagFirstEquiv_lt_iff p).mpr heq)
      change A.ofLp p = 0
      rw [← Complex.toMatrix_apply]
      exact hA.2 p.1 p.2 hp
  · intro hv
    refine ⟨(matrixDiagFirstCLE n).symm v, ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩,
      (matrixDiagFirstCLE n).apply_symm_apply v⟩
    · rw [Complex.toMatrix_apply]
      exact hv.1 (diagFirstEquiv n (i, i)) ((diagFirstEquiv_lt_iff (i, i)).mpr rfl)
    · rw [Complex.toMatrix_apply]
      exact hv.2 (diagFirstEquiv n (i, j))
        (not_lt.mp (mt (diagFirstEquiv_lt_iff (i, j)).mp hij))

/-- **Sharp Remark 4.2 characterization on `IsPolydiscBoundaryProjected`** (`main.tex`, Section 4,
lines 501–507): under the canonical diagonal-first coordinate equivalence `matrixDiagFirstCLE n`,
the classical matrix ball `Complex.matrixBall n n` satisfies `IsPolydiscBoundaryProjected · n` if
and only if `n ≤ 2`. -/
theorem isPolydiscBoundaryProjected_matrixBall_iff {n : ℕ} :
    IsPolydiscBoundaryProjected (matrixDiagFirstCLE n '' Complex.matrixBall n n) n ↔ n ≤ 2 := by
  rw [← matrixBall_diagProj_boundary_iff, isPolydiscBoundaryProjected_iff]
  have hsub : polydiscSlice (n * n) n ⊆ matrixDiagFirstCLE n '' Complex.matrixBall n n := by
    rw [← matrixDiagFirstCLE_image_diagPolydisc n]
    exact Set.image_mono (diagPolydisc_subset_matrixBall n)
  have hmaps : Set.MapsTo (polydiscProj (n * n) n)
      (matrixDiagFirstCLE n '' Complex.matrixBall n n) (polydiscSlice (n * n) n) := by
    rintro _ ⟨A, hA, rfl⟩
    rw [← matrixDiagFirstCLE_diagProj n A, ← matrixDiagFirstCLE_image_diagPolydisc n]
    exact Set.mem_image_of_mem _ (diagProj_mapsTo_diagPolydisc n hA)
  have hfront_eq : matrixDiagFirstCLE n '' frontier (Complex.matrixBall n n) =
      frontier (matrixDiagFirstCLE n '' Complex.matrixBall n n) :=
    (matrixDiagFirstCLE n).toHomeomorph.image_frontier (Complex.matrixBall n n)
  have hcl_eq : matrixDiagFirstCLE n '' closure (diagPolydisc n) =
      closure (polydiscSlice (n * n) n) := by
    rw [← matrixDiagFirstCLE_image_diagPolydisc n]
    exact (matrixDiagFirstCLE n).toHomeomorph.image_closure (diagPolydisc n)
  refine ⟨fun ⟨_, _, hfront⟩ A hA hnot ↦ ?_, fun h ↦ ⟨hsub, hmaps, fun z hz hnot ↦ ?_⟩⟩
  · have hz_front : matrixDiagFirstCLE n A ∈
        frontier (matrixDiagFirstCLE n '' Complex.matrixBall n n) :=
      hfront_eq ▸ Set.mem_image_of_mem _ hA
    have hz_not : polydiscProj (n * n) n (matrixDiagFirstCLE n A) ∉ polydiscSlice (n * n) n := by
      rw [← matrixDiagFirstCLE_diagProj n A, ← matrixDiagFirstCLE_image_diagPolydisc n]
      rintro ⟨B, hB, hBeq⟩
      exact hnot ((matrixDiagFirstCLE n).injective hBeq ▸ hB)
    obtain ⟨hz_cl, hz_nmem⟩ := hfront _ hz_front hz_not
    rw [← hcl_eq] at hz_cl
    obtain ⟨B, hB_cl, hBA⟩ := hz_cl
    refine ⟨(matrixDiagFirstCLE n).injective hBA ▸ hB_cl, fun hmem ↦ hz_nmem ?_⟩
    rw [← matrixDiagFirstCLE_image_diagPolydisc n]
    exact Set.mem_image_of_mem _ hmem
  · rw [← hfront_eq] at hz
    obtain ⟨A, hA_front, rfl⟩ := hz
    have hA_diff := h A hA_front fun hmem ↦ hnot <| by
      rw [← matrixDiagFirstCLE_diagProj n A, ← matrixDiagFirstCLE_image_diagPolydisc n]
      exact Set.mem_image_of_mem _ hmem
    refine ⟨hcl_eq ▸ Set.mem_image_of_mem _ hA_diff.1, fun hmem ↦ ?_⟩
    rw [← matrixDiagFirstCLE_image_diagPolydisc n] at hmem
    obtain ⟨B, hB, hBA⟩ := hmem
    exact hA_diff.2 ((matrixDiagFirstCLE n).injective hBA ▸ hB)

/-- Concrete positive and negative Burns–Krantz witnesses on
`Complex.matrixTwoHarishChandraDomain.domain`:
1. `id` satisfies `IsBurnsKrantzAt` at `e₀₀ = (Complex.toMatrix 2 2).symm (Matrix.single 0 0 1)`;
2. `Complex.matrixTwoHarishChandraDomain.domain` has Burns–Krantz rigidity at `e₀₀`;
3. `W ↦ -W` does not satisfy `IsBurnsKrantzAt` at `e₀₀`;
4. `Complex.matrixTwoHarishChandraDomain.domain` does not have Burns–Krantz rigidity at `0`. -/
theorem matrixTwoBall_witnesses :
    let e₀₀ := (Complex.toMatrix 2 2).symm (Matrix.single 0 0 (1 : ℂ))
    IsBurnsKrantzAt Complex.matrixTwoHarishChandraDomain.domain e₀₀ id ∧
      HasBurnsKrantzRigidityAt Complex.matrixTwoHarishChandraDomain.domain e₀₀ ∧
      ¬ IsBurnsKrantzAt Complex.matrixTwoHarishChandraDomain.domain e₀₀ (fun W ↦ -W) ∧
      ¬ HasBurnsKrantzRigidityAt Complex.matrixTwoHarishChandraDomain.domain 0 := by
  intro e₀₀
  have hoff (i j : Fin 2) (hij : i ≠ j) :
      Complex.toMatrix 2 2 e₀₀ i j = 0 := by
    have hne : ¬ ((0 : Fin 2) = i ∧ (0 : Fin 2) = j) :=
      fun ⟨hi, hj⟩ ↦ hij (hi.symm.trans hj)
    simp [e₀₀, Matrix.single, hne]
  have he_cl_diag : e₀₀ ∈ closure (diagPolydisc 2) := by
    rw [closure_diagPolydisc]
    refine ⟨fun i ↦ ?_, hoff⟩
    fin_cases i
    · simp [e₀₀, Matrix.single]
    · simp [e₀₀, Matrix.single]
  have he_cl : e₀₀ ∈ closure (Complex.matrixBall 2 2) :=
    closure_mono (diagPolydisc_subset_matrixBall 2) he_cl_diag
  have he_not_ball : e₀₀ ∉ Complex.matrixBall 2 2 := fun hmem ↦ by
    have hlt := (diagProj_mapsTo_diagPolydisc 2 hmem).1 0
    rw [toMatrix_diagProj, Matrix.diagonal_apply_eq] at hlt
    simp [e₀₀, Matrix.single] at hlt
  have he_front : e₀₀ ∈ frontier Complex.matrixTwoHarishChandraDomain.domain := by
    rw [matrixTwoHarishChandraDomain_domain_eq_matrixBall]
    exact ⟨he_cl, fun hint ↦ he_not_ball (interior_subset hint)⟩
  have hrig := matrixTwoBall_burns_krantz he_front
  refine ⟨isBurnsKrantzAt_id he_front, hrig, fun hneg ↦ ?_, fun h0 ↦ ?_⟩
  · have hhalf : ((1 / 2 : ℂ) • e₀₀) ∈ Complex.matrixTwoHarishChandraDomain.domain := by
      rw [matrixTwoHarishChandraDomain_domain_eq_matrixBall]
      refine diagPolydisc_subset_matrixBall 2 ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · fin_cases i
        · simp [e₀₀, Matrix.single]
          norm_num
        · simp [e₀₀, Matrix.single]
      · rw [map_smul, Matrix.smul_apply, hoff i j hij, smul_zero]
    have heq := congrArg (fun W ↦ Complex.toMatrix 2 2 W 0 0) (hrig.2 _ hneg hhalf)
    simp [e₀₀, Matrix.single] at heq
    norm_num at heq
  · have h0_int : (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) ∈
        interior Complex.matrixTwoHarishChandraDomain.domain := by
      rw [matrixTwoHarishChandraDomain_domain_eq_matrixBall,
        (Complex.isOpen_matrixBall 2 2).interior_eq]
      exact diagPolydisc_subset_matrixBall 2 ⟨fun _ ↦ by simp, fun _ _ _ ↦ by simp⟩
    exact h0.1.2 h0_int

end MatrixBallGeThree

end

end Papers.arxiv_2409_10700
