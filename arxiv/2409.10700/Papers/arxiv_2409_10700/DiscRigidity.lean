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

public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import PaperLib.Geometry.Complex.KobayashiMetric
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import PaperLib.Analysis.Complex.AngularDerivative
import PaperLib.Analysis.Complex.InnerFunction.Radial
import PaperLib.Analysis.Complex.PositiveRealPart
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Operator.Asymptotics
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Burns–Krantz Condition, Disc Rigidity, Huang's Lemma, and Left-Inverse Invariance

This module formalizes Section 1 of Włodzimierz Zwonek's *Burns-Krantz rigidity in non-smooth
domains* (`arXiv:2409.10700`) under standard Lean axioms.

## Main declarations

- `IsBurnsKrantzAt`, `HasBurnsKrantzRigidityAt`: Burns–Krantz boundary condition and rigidity
  property on domains in complex normed spaces, with transport along continuous `ℂ`-linear
  equivalences and boundary-regular biholomorphisms.
- `IsLeftInverse`, `IsLeftInverseUpToAut`, `IsComplexGeodesic`, `IsLipschitzAtBoundaryPt`:
  complex geodesics, strict and up-to-automorphism left inverses, Kobayashi/Lempert isometric
  embedding properties (`IsComplexGeodesic.kobayashiDistOn_eq`,
  `IsComplexGeodesic.lempertDistOn_eq`), and boundary Lipschitz regularity.
- `unitDisc_burns_krantz_at_one`, `unitDisc_burns_krantz`, `unitDisc_huang_lemma`: one-dimensional
  Burns–Krantz rigidity on the open unit disc and Huang's boundary Schwarz lemma.
- `IsLeftInverse.boundary_value_eq_one`, `proposition_invariance_left_inverse`,
  `proposition_invariance_left_inverse_upToAut`, `remark_eqOn_geodesic_of_boundary_preimage`:
  Proposition 1.1 (deducing `G p = 1` automatically), up-to-automorphism left-inverse invariance,
  and Remark 1.2's geodesic identity under boundary preimage regularity.
- `unitDisc_witnesses`, `exists_non_id_isBurnsKrantzAt_witness`,
  `not_isBurnsKrantzAt_neg_unitDisc`, `not_isComplexGeodesic_zero_unitDisc`,
  `not_isLipschitzAtBoundaryPt_step_unitDisc`: positive and negative non-vacuity witnesses.

## Source correspondence

- `main.tex` (`arXiv:2409.10700`): Section 1 definitions
  (lines 263–284), Proposition 1.1 (`\label{proposition:invariance-left-inverse}`, lines
  285–297), and Remark 1.2 (lines 299–303), together with the cited one-dimensional Burns–Krantz
  theorem (Burns–Krantz 1994) and Huang's lemma (Huang 1995, Lemma 2.1).
-/

namespace Papers.arxiv_2409_10700

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped Asymptotics ComplexConjugate ENNReal NNReal

/-! ### Section 1: Burns–Krantz condition, complex geodesics, and boundary Lipschitzness -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A self-map `F : E → E` satisfies the **Burns–Krantz condition** at a boundary point
`p ∈ frontier D` if `F` is complex differentiable on `D`, maps `D` into `D`, and satisfies
`F z = z + o(‖z - p‖^3)` as `z → p` within `D`. -/
def IsBurnsKrantzAt (D : Set E) (p : E) (F : E → E) : Prop :=
  p ∈ frontier D ∧ DifferentiableOn ℂ F D ∧ Set.MapsTo F D D ∧
    (fun z ↦ F z - z) =o[𝓝[D] p] (fun z ↦ ‖z - p‖ ^ 3)

/-- Defining formula for `IsBurnsKrantzAt`. -/
theorem isBurnsKrantzAt_def (D : Set E) (p : E) (F : E → E) :
    IsBurnsKrantzAt D p F =
      (p ∈ frontier D ∧ DifferentiableOn ℂ F D ∧ Set.MapsTo F D D ∧
        (fun z ↦ F z - z) =o[𝓝[D] p] (fun z ↦ ‖z - p‖ ^ 3)) := rfl

/-- Characterization of `IsBurnsKrantzAt`. -/
@[simp]
theorem isBurnsKrantzAt_iff {D : Set E} {p : E} {F : E → E} :
    IsBurnsKrantzAt D p F ↔
      p ∈ frontier D ∧ DifferentiableOn ℂ F D ∧ Set.MapsTo F D D ∧
        (fun z ↦ F z - z) =o[𝓝[D] p] (fun z ↦ ‖z - p‖ ^ 3) := Iff.rfl

/-- Positive witness: the identity map satisfies the Burns–Krantz condition at every
boundary point `p ∈ frontier D`. -/
theorem isBurnsKrantzAt_id {D : Set E} {p : E} (hp : p ∈ frontier D) :
    IsBurnsKrantzAt D p id := by
  refine ⟨hp, differentiableOn_id, Set.mapsTo_id D, ?_⟩
  simp [sub_self]

/-- A pair `(D, p)` has the **Burns–Krantz rigidity property** if `p ∈ frontier D` and every
self-map `F : E → E` satisfying `IsBurnsKrantzAt D p F` coincides with `id` on `D`. -/
def HasBurnsKrantzRigidityAt (D : Set E) (p : E) : Prop :=
  p ∈ frontier D ∧ ∀ F : E → E, IsBurnsKrantzAt D p F → Set.EqOn F id D

/-- Defining formula for `HasBurnsKrantzRigidityAt`. -/
theorem hasBurnsKrantzRigidityAt_def (D : Set E) (p : E) :
    HasBurnsKrantzRigidityAt D p =
      (p ∈ frontier D ∧ ∀ F : E → E, IsBurnsKrantzAt D p F → Set.EqOn F id D) := rfl

/-- Characterization of `HasBurnsKrantzRigidityAt`. -/
@[simp]
theorem hasBurnsKrantzRigidityAt_iff {D : Set E} {p : E} :
    HasBurnsKrantzRigidityAt D p ↔
      p ∈ frontier D ∧ ∀ F : E → E, IsBurnsKrantzAt D p F → Set.EqOn F id D := Iff.rfl

/-- Applying `HasBurnsKrantzRigidityAt` to a Burns–Krantz self-map yields equality with `id`
on `D`. -/
theorem HasBurnsKrantzRigidityAt.eqOn_id {D : Set E} {p : E}
    (hRig : HasBurnsKrantzRigidityAt D p) {F : E → E} (hF : IsBurnsKrantzAt D p F) :
    Set.EqOn F id D :=
  hRig.2 F hF

/-- A holomorphic map `G : E → ℂ` is a **left inverse** on `D` to `f : ℂ → E` if `G` maps
`D` into `Metric.ball (0 : ℂ) 1` and `G (f z) = z` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
def IsLeftInverse (D : Set E) (f : ℂ → E) (G : E → ℂ) : Prop :=
  DifferentiableOn ℂ G D ∧ Set.MapsTo G D (Metric.ball (0 : ℂ) 1) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, G (f z) = z

/-- Defining formula for `IsLeftInverse`. -/
theorem isLeftInverse_def (D : Set E) (f : ℂ → E) (G : E → ℂ) :
    IsLeftInverse D f G =
      (DifferentiableOn ℂ G D ∧ Set.MapsTo G D (Metric.ball (0 : ℂ) 1) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, G (f z) = z) := rfl

/-- Characterization of `IsLeftInverse`. -/
@[simp]
theorem isLeftInverse_iff {D : Set E} {f : ℂ → E} {G : E → ℂ} :
    IsLeftInverse D f G ↔
      DifferentiableOn ℂ G D ∧ Set.MapsTo G D (Metric.ball (0 : ℂ) 1) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, G (f z) = z := Iff.rfl

/-- A holomorphic map `G : E → ℂ` is a **left inverse up to disc automorphism** on `D` to
`f : ℂ → E` if `G` maps `D` into `Metric.ball (0 : ℂ) 1` and `G ∘ f` is a biholomorphism of
`Metric.ball (0 : ℂ) 1` onto itself. -/
def IsLeftInverseUpToAut (D : Set E) (f : ℂ → E) (G : E → ℂ) : Prop :=
  DifferentiableOn ℂ G D ∧ Set.MapsTo G D (Metric.ball (0 : ℂ) 1) ∧
    Complex.IsBiholomorphicOn (G ∘ f) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)

/-- Defining formula for `IsLeftInverseUpToAut`. -/
theorem isLeftInverseUpToAut_def (D : Set E) (f : ℂ → E) (G : E → ℂ) :
    IsLeftInverseUpToAut D f G =
      (DifferentiableOn ℂ G D ∧ Set.MapsTo G D (Metric.ball (0 : ℂ) 1) ∧
        Complex.IsBiholomorphicOn (G ∘ f) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) := rfl

/-- Characterization of `IsLeftInverseUpToAut`. -/
@[simp]
theorem isLeftInverseUpToAut_iff {D : Set E} {f : ℂ → E} {G : E → ℂ} :
    IsLeftInverseUpToAut D f G ↔
      DifferentiableOn ℂ G D ∧ Set.MapsTo G D (Metric.ball (0 : ℂ) 1) ∧
        Complex.IsBiholomorphicOn (G ∘ f) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
  Iff.rfl

/-- Every strict left inverse is also a left inverse up to disc automorphism. -/
theorem IsLeftInverse.isLeftInverseUpToAut {D : Set E} {f : ℂ → E} {G : E → ℂ}
    (hG : IsLeftInverse D f G) : IsLeftInverseUpToAut D f G := by
  refine ⟨hG.1, hG.2.1, ?_⟩
  refine Complex.IsBiholomorphicOn.of_inv ?_ differentiableOn_id ?_ (Set.mapsTo_id _) ?_ ?_
  · exact differentiableOn_id.congr fun z hz ↦ hG.2.2 z hz
  · intro z hz
    rw [Function.comp_apply, hG.2.2 z hz]
    exact hz
  · intro z hz
    exact hG.2.2 z hz
  · intro z hz
    exact hG.2.2 z hz

/-- A holomorphic map `f : ℂ → E` from `Metric.ball (0 : ℂ) 1` into `D` is a
**complex geodesic** in `D` if it admits a holomorphic left inverse `G : E → ℂ` into
`Metric.ball (0 : ℂ) 1`. -/
def IsComplexGeodesic (D : Set E) (f : ℂ → E) : Prop :=
  DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧ Set.MapsTo f (Metric.ball (0 : ℂ) 1) D ∧
    ∃ G : E → ℂ, IsLeftInverse D f G

/-- Defining formula for `IsComplexGeodesic`. -/
theorem isComplexGeodesic_def (D : Set E) (f : ℂ → E) :
    IsComplexGeodesic D f =
      (DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧ Set.MapsTo f (Metric.ball (0 : ℂ) 1) D ∧
        ∃ G : E → ℂ, IsLeftInverse D f G) := rfl

/-- Characterization of `IsComplexGeodesic`. -/
@[simp]
theorem isComplexGeodesic_iff {D : Set E} {f : ℂ → E} :
    IsComplexGeodesic D f ↔
      DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧ Set.MapsTo f (Metric.ball (0 : ℂ) 1) D ∧
        ∃ G : E → ℂ, IsLeftInverse D f G := Iff.rfl

/-- Equivalence between admitting a strict left inverse and admitting a left inverse up to disc
automorphism (`main.tex`, Section 1.1, line 277 and Section 3, line 407). -/
theorem isComplexGeodesic_iff_exists_isLeftInverseUpToAut {D : Set E} {f : ℂ → E} :
    IsComplexGeodesic D f ↔
      DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧ Set.MapsTo f (Metric.ball (0 : ℂ) 1) D ∧
        ∃ G : E → ℂ, IsLeftInverseUpToAut D f G := by
  refine ⟨fun ⟨hf_diff, hf_maps, G, hG⟩ ↦ ⟨hf_diff, hf_maps, G, hG.isLeftInverseUpToAut⟩, ?_⟩
  rintro ⟨hf_diff, hf_maps, G, hG_diff, hG_maps, hG_bih⟩
  obtain ⟨m, hm_bih, hleft, _⟩ := hG_bih.exists_symm
  rw [Complex.isBiholomorphicOn_iff] at hm_bih
  exact ⟨hf_diff, hf_maps, m ∘ G, hm_bih.1.comp hG_diff hG_maps, hm_bih.2.1.mapsTo.comp hG_maps,
    fun z hz ↦ hleft hz⟩

/-- Every complex geodesic `f : 𝔻 → D` is an isometric embedding from
`(Metric.ball (0 : ℂ) 1, hyperbolicDist)` into `(D, Complex.kobayashiDistOn D)`. -/
theorem IsComplexGeodesic.kobayashiDistOn_eq {D : Set E} {f : ℂ → E}
    (hf : IsComplexGeodesic D f) {z w : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    Complex.kobayashiDistOn D (f z) (f w) = TauCeti.hyperbolicDist z w := by
  obtain ⟨hf_diff, hf_maps, G, hG_diff, hG_maps, hG_inv⟩ := hf
  obtain ⟨c₀, _⟩ := Complex.exists_kobayashiChain_unitDisc hz hw
  have hle : Complex.kobayashiDistOn D (f z) (f w) ≤ TauCeti.hyperbolicDist z w :=
    (Complex.kobayashiDistOn_map_le hf_diff hf_maps ⟨c₀⟩).trans_eq
      (Complex.kobayashiDistOn_unitDisc hz hw)
  have hge : TauCeti.hyperbolicDist z w ≤ Complex.kobayashiDistOn D (f z) (f w) := by
    have h1 := Complex.kobayashiDistOn_map_le hG_diff hG_maps ⟨c₀.map hf_diff hf_maps⟩
    rwa [hG_inv z hz, hG_inv w hw, Complex.kobayashiDistOn_unitDisc hz hw] at h1
  exact le_antisymm hle hge

/-- Every complex geodesic `f : 𝔻 → D` realizes the Lempert function `Complex.lempertDistOn D`
isometrically on `Metric.ball (0 : ℂ) 1`. -/
theorem IsComplexGeodesic.lempertDistOn_eq {D : Set E} {f : ℂ → E}
    (hf : IsComplexGeodesic D f) {z w : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    Complex.lempertDistOn D (f z) (f w) = TauCeti.hyperbolicDist z w := by
  have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hnz_lt : ‖-z‖ < 1 := by simpa using hz_lt
  let m : ℂ → ℂ := fun ζ ↦ (ζ - (-z)) / (1 - starRingEnd ℂ (-z) * ζ)
  let ζ₀ : ℂ := (w - z) / (1 - starRingEnd ℂ z * w)
  have hm_diff := TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hnz_lt
  have hm_maps := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hnz_lt
  have hζ₀_ball : ζ₀ ∈ Metric.ball (0 : ℂ) 1 :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hz_lt hw
  have hm0 : m 0 = z := by simp [m]
  have hmζ₀ : m ζ₀ = w := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hz_lt hw
  have hdisc : Complex.IsHolomorphicDisc D (f ∘ m) :=
    ⟨hf.1.comp hm_diff hm_maps, hf.2.1.comp hm_maps⟩
  have hd_eq : TauCeti.hyperbolicDist 0 ζ₀ = TauCeti.hyperbolicDist z w := by
    rw [TauCeti.hyperbolicDist_comm 0 ζ₀, TauCeti.hyperbolicDist_zero_right,
      show ‖ζ₀‖ = TauCeti.pseudoHyperbolicExpr w z from (TauCeti.pseudoHyperbolicExpr_def w z).symm,
      TauCeti.pseudoHyperbolicExpr_comm w z, TauCeti.hyperbolicDist_def]
  have hmem_set : TauCeti.hyperbolicDist z w ∈
      {d : ℝ | ∃ (φ : ℂ → E) (ζ : ℂ), Complex.IsHolomorphicDisc D φ ∧
        ζ ∈ Metric.ball (0 : ℂ) 1 ∧ φ 0 = f z ∧ φ ζ = f w ∧ d = TauCeti.hyperbolicDist 0 ζ} :=
    ⟨f ∘ m, ζ₀, hdisc, hζ₀_ball, by simp [hm0], by simp [hmζ₀], hd_eq.symm⟩
  have hle : Complex.lempertDistOn D (f z) (f w) ≤ TauCeti.hyperbolicDist z w := by
    rw [Complex.lempertDistOn_eq_sInf_hyperbolicDist]
    refine csInf_le ⟨0, ?_⟩ hmem_set
    rintro _ ⟨_, _, _, _, _, _, rfl⟩
    exact TauCeti.hyperbolicDist_nonneg _ _
  have hex_disc : ∃ (φ : ℂ → E) (r : ℝ), Complex.IsHolomorphicDisc D φ ∧
      r ∈ Set.Ico (0 : ℝ) 1 ∧ φ 0 = f z ∧ φ (r : ℂ) = f w := by
    have hex : {d : ℝ | ∃ (φ : ℂ → E) (r : ℝ), Complex.IsHolomorphicDisc D φ ∧
        r ∈ Set.Ico (0 : ℝ) 1 ∧ φ 0 = f z ∧ φ (r : ℂ) = f w ∧ d = Real.artanh r}.Nonempty := by
      by_cases hζ0 : ζ₀ = 0
      · have hzw : z = w := by
          have hn : TauCeti.pseudoHyperbolicExpr w z = 0 := by
            rw [TauCeti.pseudoHyperbolicExpr_def]
            change ‖ζ₀‖ = 0
            rw [hζ0, norm_zero]
          exact ((TauCeti.pseudoHyperbolicExpr_eq_zero_iff_of_mem_ball hw hz).mp hn).symm
        subst hzw
        exact ⟨0, f ∘ m, 0, hdisc, ⟨le_rfl, one_pos⟩, by simp [hm0], by simp [hm0], by simp⟩
      · let u : ℂ := ζ₀ / (‖ζ₀‖ : ℂ)
        have hpos : 0 < ‖ζ₀‖ := norm_pos_iff.mpr hζ0
        have hne : (‖ζ₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
        have hu : ‖u‖ = 1 := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']
        have hrot_diff : DifferentiableOn ℂ (fun ξ : ℂ ↦ u * ξ) (Metric.ball (0 : ℂ) 1) :=
          ((differentiable_const u).mul differentiable_id).differentiableOn
        have hrot_maps : Set.MapsTo (fun ξ : ℂ ↦ u * ξ) (Metric.ball (0 : ℂ) 1)
            (Metric.ball (0 : ℂ) 1) := fun ξ hξ ↦ by
          simpa [Metric.mem_ball, dist_zero_right, norm_mul, hu] using hξ
        refine ⟨Real.artanh ‖ζ₀‖, (f ∘ m) ∘ (fun ξ ↦ u * ξ), ‖ζ₀‖,
          hdisc.comp_unitDisc hrot_diff hrot_maps,
          ⟨norm_nonneg _, by simpa [Metric.mem_ball, dist_zero_right] using hζ₀_ball⟩,
          by simp [hm0], ?_, rfl⟩
        simp only [Function.comp_apply, u, div_mul_cancel₀ _ hne, hmζ₀]
    rcases hex with ⟨_, φ, r, hφ, hr, h0, hrw, _⟩
    exact ⟨φ, r, hφ, hr, h0, hrw⟩
  have hge : TauCeti.hyperbolicDist z w ≤ Complex.lempertDistOn D (f z) (f w) :=
    (hf.kobayashiDistOn_eq hz hw).symm.trans_le (Complex.kobayashiDistOn_le_lempertDistOn hex_disc)
  exact le_antisymm hle hge

end Definitions

section BoundaryLipschitz

/-- A map `h : E₁ → E₂` is **Lipschitz continuous at the boundary point** `p` relative to
`S : Set E₁` with boundary value `hp : E₂` if `h p = hp` and `h` is Lipschitz on `U ∩ insert p S`
for some open neighborhood `U` of `p`. -/
def IsLipschitzAtBoundaryPt {E₁ E₂ : Type*} [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
    (S : Set E₁) (p : E₁) (h : E₁ → E₂) (hp : E₂) : Prop :=
  ∃ U : Set E₁, IsOpen U ∧ p ∈ U ∧ h p = hp ∧ ∃ K : ℝ≥0, LipschitzOnWith K h (U ∩ insert p S)

/-- Defining formula for `IsLipschitzAtBoundaryPt`. -/
theorem isLipschitzAtBoundaryPt_def {E₁ E₂ : Type*} [PseudoMetricSpace E₁]
    [PseudoMetricSpace E₂] (S : Set E₁) (p : E₁) (h : E₁ → E₂) (hp : E₂) :
    IsLipschitzAtBoundaryPt S p h hp =
      (∃ U : Set E₁, IsOpen U ∧ p ∈ U ∧ h p = hp ∧
        ∃ K : ℝ≥0, LipschitzOnWith K h (U ∩ insert p S)) := rfl

/-- Characterization of `IsLipschitzAtBoundaryPt`. -/
@[simp]
theorem isLipschitzAtBoundaryPt_iff {E₁ E₂ : Type*} [PseudoMetricSpace E₁]
    [PseudoMetricSpace E₂] {S : Set E₁} {p : E₁} {h : E₁ → E₂} {hp : E₂} :
    IsLipschitzAtBoundaryPt S p h hp ↔
      ∃ U : Set E₁, IsOpen U ∧ p ∈ U ∧ h p = hp ∧
        ∃ K : ℝ≥0, LipschitzOnWith K h (U ∩ insert p S) := Iff.rfl

/-- A boundary-Lipschitz map `h` tends to its boundary value `hp` along `𝓝[S] p`. -/
theorem IsLipschitzAtBoundaryPt.tendsto {E₁ E₂ : Type*} [PseudoMetricSpace E₁]
    [PseudoMetricSpace E₂] {S : Set E₁} {p : E₁} {h : E₁ → E₂} {hp : E₂}
    (hh : IsLipschitzAtBoundaryPt S p h hp) : Tendsto h (𝓝[S] p) (𝓝 hp) := by
  obtain ⟨U, hU, hpU, hpeq, K, hK⟩ := hh
  have hcont : ContinuousWithinAt h (U ∩ insert p S) p :=
    hK.continuousOn.continuousWithinAt ⟨hpU, Set.mem_insert p S⟩
  rw [← hpeq]
  exact hcont.tendsto.mono_left <| nhdsWithin_le_iff.mpr
    (Filter.inter_mem (nhdsWithin_le_nhds (hU.mem_nhds hpU))
      (nhdsWithin_mono p (Set.subset_insert p S) self_mem_nhdsWithin))

/-- A boundary-Lipschitz map between normed groups satisfies `h z - hp = O(‖z - p‖)` along
`𝓝[S] p`. -/
theorem IsLipschitzAtBoundaryPt.isBigO_sub {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] {S : Set E₁} {p : E₁} {h : E₁ → E₂} {hp : E₂}
    (hh : IsLipschitzAtBoundaryPt S p h hp) :
    (fun z ↦ h z - hp) =O[𝓝[S] p] (fun z ↦ ‖z - p‖) := by
  obtain ⟨U, hU, hpU, hpeq, K, hK⟩ := hh
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hpU), self_mem_nhdsWithin] with z hzU hzS
  have hle := hK.dist_le_mul z ⟨hzU, Set.mem_insert_of_mem p hzS⟩ p ⟨hpU, Set.mem_insert p S⟩
  simpa [dist_eq_norm, hpeq] using hle

/-- A globally Lipschitz map is Lipschitz at every boundary point. -/
theorem IsLipschitzAtBoundaryPt.of_lipschitzWith {E₁ E₂ : Type*} [PseudoMetricSpace E₁]
    [PseudoMetricSpace E₂] (S : Set E₁) {p : E₁} {h : E₁ → E₂} {K : ℝ≥0}
    (hh : LipschitzWith K h) : IsLipschitzAtBoundaryPt S p h (h p) :=
  ⟨Set.univ, isOpen_univ, Set.mem_univ p, rfl, K, hh.lipschitzOnWith⟩

/-- Every continuous linear map is Lipschitz at every boundary point. -/
theorem IsLipschitzAtBoundaryPt.of_continuousLinearMap {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] (S : Set E₁) (p : E₁)
    (L : E₁ →L[ℂ] E₂) : IsLipschitzAtBoundaryPt S p L (L p) :=
  .of_lipschitzWith S L.lipschitzWith

/-- A map with a strict Fréchet derivative at `p` is Lipschitz at `p` relative to any set `S`. -/
theorem IsLipschitzAtBoundaryPt.of_hasStrictFDerivAt {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] (S : Set E₁) {p : E₁}
    {h : E₁ → E₂} {h' : E₁ →L[ℂ] E₂} (hh : HasStrictFDerivAt h h' p) :
    IsLipschitzAtBoundaryPt S p h (h p) := by
  obtain ⟨K, s, hs, hK⟩ := hh.exists_lipschitzOnWith
  obtain ⟨U, hUs, hUopen, hpU⟩ := _root_.mem_nhds_iff.mp hs
  exact ⟨U, hUopen, hpU, rfl, K, hK.mono (Set.inter_subset_left.trans hUs)⟩

/-- A map analytic at `p` is Lipschitz at `p` relative to any set `S`. -/
theorem IsLipschitzAtBoundaryPt.of_analyticAt {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] (S : Set E₁) {p : E₁}
    {h : E₁ → E₂} (hh : AnalyticAt ℂ h p) : IsLipschitzAtBoundaryPt S p h (h p) :=
  .of_hasStrictFDerivAt S hh.hasStrictFDerivAt

/-- A one-variable map `h : ℂ → E₂` that is complex differentiable on a neighborhood of `p`
is Lipschitz at `p` relative to any set `S`. -/
theorem IsLipschitzAtBoundaryPt.of_differentiableOn_nhds {E₂ : Type*} [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] [CompleteSpace E₂] (S : Set ℂ) {p : ℂ} {U : Set ℂ} {h : ℂ → E₂}
    (hh : DifferentiableOn ℂ h U) (hU : U ∈ 𝓝 p) : IsLipschitzAtBoundaryPt S p h (h p) :=
  .of_analyticAt S (hh.analyticAt hU)

/-- Composition of maps that are Lipschitz at their respective boundary points. -/
theorem isLipschitzAtBoundaryPt_comp {E₁ E₂ E₃ : Type*} [PseudoMetricSpace E₁]
    [PseudoMetricSpace E₂] [PseudoMetricSpace E₃]
    {S₁ : Set E₁} {S₂ : Set E₂} {p₁ : E₁} {p₂ : E₂} {p₃ : E₃}
    {f : E₁ → E₂} {g : E₂ → E₃}
    (hf_maps : Set.MapsTo f S₁ S₂)
    (hf_lip : IsLipschitzAtBoundaryPt S₁ p₁ f p₂)
    (hg_lip : IsLipschitzAtBoundaryPt S₂ p₂ g p₃) :
    IsLipschitzAtBoundaryPt S₁ p₁ (g ∘ f) p₃ := by
  obtain ⟨U₁, hU₁, hp₁U, hfp₁, K₁, hK₁⟩ := hf_lip
  obtain ⟨V, hV, hp₂V, hgp₂, K₂, hK₂⟩ := hg_lip
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV p₂ hp₂V
  let δ : ℝ := r / ((K₁ : ℝ) + 1)
  have hδ_pos : 0 < δ := div_pos hr_pos (by positivity)
  let U : Set E₁ := U₁ ∩ Metric.ball p₁ δ
  refine ⟨U, hU₁.inter Metric.isOpen_ball, ⟨hp₁U, Metric.mem_ball_self hδ_pos⟩,
    by simp [hfp₁, hgp₂], K₂ * K₁, ?_⟩
  have hf_in : ∀ z ∈ U ∩ insert p₁ S₁, f z ∈ V ∩ insert p₂ S₂ := by
    rintro z ⟨⟨hzU₁, hzδ⟩, hzS₁⟩
    refine ⟨hr_sub ?_, hzS₁.elim (fun h ↦ h ▸ hfp₁ ▸ Set.mem_insert p₂ S₂)
      (fun h ↦ Set.mem_insert_of_mem p₂ (hf_maps h))⟩
    rw [Metric.mem_ball, ← hfp₁]
    have hdist := hK₁.dist_le_mul z ⟨hzU₁, hzS₁⟩ p₁ ⟨hp₁U, Set.mem_insert p₁ S₁⟩
    have hlt : dist z p₁ < δ := by simpa using hzδ
    have hK1_lt : (K₁ : ℝ) * dist z p₁ < ((K₁ : ℝ) + 1) * δ :=
      (mul_le_mul_of_nonneg_left hlt.le K₁.coe_nonneg).trans_lt (by nlinarith)
    have hr_eq : ((K₁ : ℝ) + 1) * δ = r := by
      have hden : (K₁ : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [δ]
      field_simp [hden]
    exact hdist.trans_lt (hr_eq ▸ hK1_lt)
  intro x hx y hy
  calc
    edist (g (f x)) (g (f y)) ≤ (K₂ : ℝ≥0∞) * edist (f x) (f y) :=
      hK₂ (hf_in x hx) (hf_in y hy)
    _ ≤ (K₂ : ℝ≥0∞) * ((K₁ : ℝ≥0∞) * edist x y) :=
      mul_le_mul_of_nonneg_left (hK₁ ⟨hx.1.1, hx.2⟩ ⟨hy.1.1, hy.2⟩) zero_le
    _ = ((K₂ * K₁ : ℝ≥0) : ℝ≥0∞) * edist x y := by
      push_cast
      rw [mul_assoc]

end BoundaryLipschitz

/-! ### Section 2: Boundary-regular composition and linear/biholomorphic transport -/

section Transport

private lemma isLittleO_comp_lipschitz_cube {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedAddCommGroup E₃]
    {S : Set E₁} {D : Set E₂} {z₀ : E₁} {p : E₂} {hp : E₃}
    {F : E₂ → E₂} {g : E₁ → E₂} {h : E₂ → E₃}
    (hF_maps : Set.MapsTo F D D)
    (hF_o : (fun w ↦ F w - w) =o[𝓝[D] p] (fun w ↦ ‖w - p‖ ^ 3))
    (hg_maps : Set.MapsTo g S D) (hg_lip : IsLipschitzAtBoundaryPt S z₀ g p)
    (hh_lip : IsLipschitzAtBoundaryPt D p h hp) :
    (fun z ↦ h (F (g z)) - h (g z)) =o[𝓝[S] z₀] (fun z ↦ ‖z - z₀‖ ^ 3) := by
  have hg_tend : Tendsto g (𝓝[S] z₀) (𝓝[D] p) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hg_lip.tendsto, eventually_nhdsWithin_of_forall fun _ hz ↦ hg_maps hz⟩
  have hFg_o1 : (fun z ↦ F (g z) - g z) =o[𝓝[S] z₀] (fun z ↦ ‖g z - p‖ ^ 3) :=
    hF_o.comp_tendsto hg_tend
  have hg_bigO_cube : (fun z ↦ ‖g z - p‖ ^ 3) =O[𝓝[S] z₀] (fun z ↦ ‖z - z₀‖ ^ 3) := by
    have h1 := (hg_lip.isBigO_sub.norm_left).pow 3
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using h1
  have hFg_o : (fun z ↦ F (g z) - g z) =o[𝓝[S] z₀] (fun z ↦ ‖z - z₀‖ ^ 3) :=
    hFg_o1.trans_isBigO hg_bigO_cube
  have hFg_zero : Tendsto (fun z ↦ F (g z) - g z) (𝓝[S] z₀) (𝓝 0) :=
    hFg_o.trans_tendsto <| by
      have hsub : Tendsto (fun z : E₁ ↦ ‖z - z₀‖) (𝓝[S] z₀) (𝓝 0) := by
        simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := S)
          (tendsto_id (x := 𝓝 z₀))).sub (tendsto_const_nhds (x := z₀)) |>.norm
      simpa using hsub.pow 3
  have hFg_tend : Tendsto (fun z ↦ F (g z)) (𝓝[S] z₀) (𝓝 p) := by
    simpa using hFg_zero.add hg_lip.tendsto
  obtain ⟨V, hV_open, hpV, _, K, hK⟩ := hh_lip
  have hK_bound : (fun z ↦ h (F (g z)) - h (g z)) =O[𝓝[S] z₀] (fun z ↦ F (g z) - g z) := by
    refine Asymptotics.IsBigO.of_bound K ?_
    filter_upwards [hg_lip.tendsto (hV_open.mem_nhds hpV),
      hFg_tend (hV_open.mem_nhds hpV), self_mem_nhdsWithin] with z hgV hFgV hzS
    have hgD : g z ∈ D := hg_maps hzS
    have hFgD : F (g z) ∈ D := hF_maps hgD
    simpa [dist_eq_norm] using hK.dist_le_mul (F (g z)) ⟨hFgV, Set.mem_insert_of_mem p hFgD⟩
      (g z) ⟨hgV, Set.mem_insert_of_mem p hgD⟩
  exact hK_bound.trans_isLittleO hFg_o

/-- Transport of `IsBurnsKrantzAt` along a biholomorphism `(T, Tinv)` that is
Lipschitz at the boundary points `p₁` and `p₂`. -/
theorem IsBurnsKrantzAt.comp_biholomorphic_at {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    {D₁ : Set E₁} {D₂ : Set E₂} {p₁ : E₁} {p₂ : E₂} {T : E₁ → E₂} {Tinv : E₂ → E₁} {F : E₁ → E₁}
    (hp₂ : p₂ ∈ frontier D₂)
    (hT_diff : DifferentiableOn ℂ T D₁) (hT_maps : Set.MapsTo T D₁ D₂)
    (hTinv_diff : DifferentiableOn ℂ Tinv D₂) (hTinv_maps : Set.MapsTo Tinv D₂ D₁)
    (hright : Set.RightInvOn Tinv T D₂)
    (hT_lip : IsLipschitzAtBoundaryPt D₁ p₁ T p₂)
    (hTinv_lip : IsLipschitzAtBoundaryPt D₂ p₂ Tinv p₁)
    (hF : IsBurnsKrantzAt D₁ p₁ F) :
    IsBurnsKrantzAt D₂ p₂ (T ∘ F ∘ Tinv) := by
  refine ⟨hp₂, ?_, ?_, ?_⟩
  · exact hT_diff.comp (hF.2.1.comp hTinv_diff hTinv_maps) (hF.2.2.1.comp hTinv_maps)
  · exact hT_maps.comp (hF.2.2.1.comp hTinv_maps)
  · have ho := isLittleO_comp_lipschitz_cube hF.2.2.1 hF.2.2.2 hTinv_maps hTinv_lip hT_lip
    refine ho.congr'
      (eventually_nhdsWithin_of_forall fun y hy ↦ by simp only [Function.comp_apply, hright hy])
      (Eventually.of_forall fun _ ↦ rfl)

/-- Transport of `HasBurnsKrantzRigidityAt` along a boundary-Lipschitz biholomorphism
`(T, Tinv)`. -/
theorem hasBurnsKrantzRigidityAt_of_biholomorphism {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    {D₁ : Set E₁} {D₂ : Set E₂} {p₁ : E₁} {p₂ : E₂} {T : E₁ → E₂} {Tinv : E₂ → E₁}
    (hp₁ : p₁ ∈ frontier D₁) (hp₂ : p₂ ∈ frontier D₂)
    (hT_diff : DifferentiableOn ℂ T D₁) (hT_maps : Set.MapsTo T D₁ D₂)
    (hTinv_diff : DifferentiableOn ℂ Tinv D₂) (hTinv_maps : Set.MapsTo Tinv D₂ D₁)
    (hleft : Set.LeftInvOn Tinv T D₁) (hright : Set.RightInvOn Tinv T D₂)
    (hT_lip : IsLipschitzAtBoundaryPt D₁ p₁ T p₂)
    (hTinv_lip : IsLipschitzAtBoundaryPt D₂ p₂ Tinv p₁)
    (hRig₂ : HasBurnsKrantzRigidityAt D₂ p₂) :
    HasBurnsKrantzRigidityAt D₁ p₁ := by
  refine ⟨hp₁, fun F hF z hz ↦ ?_⟩
  have hconj : IsBurnsKrantzAt D₂ p₂ (T ∘ F ∘ Tinv) :=
    hF.comp_biholomorphic_at hp₂ hT_diff hT_maps hTinv_diff hTinv_maps hright hT_lip hTinv_lip
  have heq := hRig₂.2 _ hconj (hT_maps hz)
  simp only [Function.comp_apply, id_eq, hleft hz] at heq
  calc
    F z = Tinv (T (F z)) := (hleft (hF.2.2.1 hz)).symm
    _ = Tinv (T z) := congrArg Tinv heq
    _ = z := hleft hz

/-- Invariance of `IsBurnsKrantzAt` under continuous `ℂ`-linear equivalences. -/
theorem isBurnsKrantzAt_continuousLinearEquiv_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (L : E₁ ≃L[ℂ] E₂) (D : Set E₁) (p : E₁) (F : E₁ → E₁) :
    IsBurnsKrantzAt (L '' D) (L p) (fun y ↦ L (F (L.symm y))) ↔
      IsBurnsKrantzAt D p F := by
  have hfront : L p ∈ frontier (L '' D) ↔ p ∈ frontier D := by
    have himg := L.toHomeomorph.image_frontier D
    change L.toHomeomorph '' frontier D = frontier (L.toHomeomorph '' D) at himg
    rw [show (L '' D : Set E₂) = (L.toHomeomorph '' D) from rfl, ← himg]
    exact L.injective.mem_set_image
  have hLsymm_maps : Set.MapsTo L.symm (L '' D) D := by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [L.symm_apply_apply] using hx
  have hL_lip : IsLipschitzAtBoundaryPt D p L (L p) :=
    IsLipschitzAtBoundaryPt.of_continuousLinearMap D p (L : E₁ →L[ℂ] E₂)
  have hLsymm_lip : IsLipschitzAtBoundaryPt (L '' D) (L p) L.symm p := by
    simpa [L.symm_apply_apply] using
      IsLipschitzAtBoundaryPt.of_continuousLinearMap (L '' D) (L p) (L.symm : E₂ →L[ℂ] E₁)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcomp := h.comp_biholomorphic_at (hfront.mp h.1)
      L.symm.differentiable.differentiableOn hLsymm_maps
      L.differentiable.differentiableOn (Set.mapsTo_image L D)
      (fun x _ ↦ L.symm_apply_apply x) hLsymm_lip hL_lip
    simpa [Function.comp_def, L.symm_apply_apply] using hcomp
  · exact h.comp_biholomorphic_at (hfront.mpr h.1)
      L.differentiable.differentiableOn (Set.mapsTo_image L D)
      L.symm.differentiable.differentiableOn hLsymm_maps
      (fun y _ ↦ L.apply_symm_apply y) hL_lip hLsymm_lip

/-- Invariance of `HasBurnsKrantzRigidityAt` under continuous `ℂ`-linear equivalences. -/
theorem hasBurnsKrantzRigidityAt_continuousLinearEquiv_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (L : E₁ ≃L[ℂ] E₂) (D : Set E₁) (p : E₁) :
    HasBurnsKrantzRigidityAt (L '' D) (L p) ↔ HasBurnsKrantzRigidityAt D p := by
  have hfront : L p ∈ frontier (L '' D) ↔ p ∈ frontier D := by
    have himg := L.toHomeomorph.image_frontier D
    change L.toHomeomorph '' frontier D = frontier (L.toHomeomorph '' D) at himg
    rw [show (L '' D : Set E₂) = (L.toHomeomorph '' D) from rfl, ← himg]
    exact L.injective.mem_set_image
  refine ⟨fun hRig ↦ ⟨hfront.mp hRig.1, ?_⟩, fun hRig ↦ ⟨hfront.mpr hRig.1, ?_⟩⟩
  · intro F hF z hz
    have hcomp := (isBurnsKrantzAt_continuousLinearEquiv_iff L D p F).mpr hF
    have heq := hRig.2 _ hcomp (Set.mem_image_of_mem L hz)
    simpa [L.symm_apply_apply] using congrArg L.symm heq
  · intro G hG y hy
    rcases hy with ⟨z, hz, rfl⟩
    let F : E₁ → E₁ := fun x ↦ L.symm (G (L x))
    have hF_cond : IsBurnsKrantzAt D p F := by
      have hG_cond :
          IsBurnsKrantzAt (L '' D) (L p) (fun w ↦ L (F (L.symm w))) := by
        simpa [F, L.apply_symm_apply] using hG
      exact (isBurnsKrantzAt_continuousLinearEquiv_iff L D p F).mp hG_cond
    have heq := hRig.2 F hF_cond hz
    simpa [F, L.apply_symm_apply] using congrArg L heq

end Transport

/-! ### Section 3: One-dimensional Burns–Krantz rigidity and Huang's lemma -/

section UnitDisc

private lemma one_sub_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ≠ 0 := by
  intro h0
  have h1 : z = 1 := (sub_eq_zero.mp h0).symm
  have hlt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  rw [h1, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma hasAngularDerivAt_one_of_isLittleO_sub {φ : ℂ → ℂ}
    (ho : (fun z ↦ φ z - z) =o[𝓝[Metric.ball (0 : ℂ) 1] 1] (fun z ↦ ‖z - 1‖)) :
    Complex.HasAngularDerivAt φ 1 1 1 := by
  rw [Complex.hasAngularDerivAt_iff, Complex.hasNontangentialLimit_iff]
  refine ⟨norm_one, norm_one, fun M _ ↦ ?_⟩
  have hquot : Tendsto (fun z : ℂ ↦ (z - φ z) / (1 - z)) (𝓝[Metric.ball (0 : ℂ) 1] 1) (𝓝 0) := by
    have hneg : (fun z : ℂ ↦ z - φ z) =o[𝓝[Metric.ball (0 : ℂ) 1] 1] (fun z ↦ 1 - z) := by
      have ho_neg : (fun z : ℂ ↦ -(φ z - z)) =o[𝓝[Metric.ball (0 : ℂ) 1] 1] (fun z ↦ -(z - 1)) :=
        ho.neg_left.trans_isBigO
          ((Asymptotics.isBigO_refl (fun z : ℂ ↦ z - 1) _).norm_left.neg_right)
      refine ho_neg.congr (fun z ↦ by ring) (fun z ↦ by ring)
    exact hneg.tendsto_div_nhds_zero
  have hadd := (hquot.mono_left (nhdsWithin_mono 1 (Complex.stolzRegion_subset_ball 1 M))).add
    (tendsto_const_nhds (x := (1 : ℂ)))
  rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [Complex.mem_stolzRegion_iff] at hz
  have hne : 1 - z ≠ 0 := one_sub_ne_zero_of_mem_ball hz.1
  field_simp [hne]
  ring

private lemma radial_tendsto_nhdsWithin_ball_one :
    Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[<] 1) (𝓝[Metric.ball (0 : ℂ) 1] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact hr1

/-- **One-dimensional Burns–Krantz theorem at `1`**: any holomorphic self-map `φ` of the open
unit disc `Metric.ball (0 : ℂ) 1` satisfying `φ z = z + o(|z - 1|^3)` along `𝓝[ball 0 1] 1`
equals the identity on `ball 0 1`. -/
theorem unitDisc_burns_krantz_at_one :
    HasBurnsKrantzRigidityAt (Metric.ball (0 : ℂ) 1) 1 := by
  refine ⟨by
    rw [frontier_ball (0 : ℂ) one_ne_zero]
    simp, ?_⟩
  intro φ ⟨_, hφ_diff, hφ_maps, hφ_o⟩
  have hφ_o1 : (fun z ↦ φ z - z) =o[𝓝[Metric.ball (0 : ℂ) 1] 1] (fun z ↦ ‖z - 1‖) := by
    refine hφ_o.trans_isBigO ?_
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (1 : ℂ) one_pos)] with z hz
    have hle : ‖z - 1‖ ≤ 1 := (by simpa [Metric.mem_ball, dist_eq_norm] using hz : ‖z - 1‖ < 1).le
    have hn : 0 ≤ ‖z - 1‖ := norm_nonneg _
    simpa [Real.norm_of_nonneg (pow_nonneg hn 3), Real.norm_of_nonneg hn] using
      calc
        ‖z - 1‖ ^ 3 = ‖z - 1‖ * ‖z - 1‖ ^ 2 := by ring
        _ ≤ ‖z - 1‖ * 1 ^ 2 := by gcongr
        _ = ‖z - 1‖ := by ring
  have hang : Complex.HasAngularDerivAt φ 1 1 1 := hasAngularDerivAt_one_of_isLittleO_sub hφ_o1
  have hjulia : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖1 - φ z‖ ^ 2 / (1 - ‖φ z‖ ^ 2) ≤ 1 * (‖1 - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) := by
    simpa using Complex.julia_lemma_of_hasAngularDerivAt hφ_diff hφ_maps hang
  let H : ℂ → ℂ := fun z ↦ (1 + φ z) / (1 - φ z) - (1 + z) / (1 - z)
  have hH_car : Complex.IsCaratheodoryOnDisc H := by
    rw [Complex.isCaratheodoryOnDisc_iff]
    refine ⟨?_, fun z hz ↦ ?_⟩
    · refine ((differentiableOn_const 1).add hφ_diff).div ((differentiableOn_const 1).sub hφ_diff)
        (fun w hw ↦ one_sub_ne_zero_of_mem_ball (hφ_maps hw)) |>.sub ?_
      exact ((differentiableOn_const 1).add differentiableOn_id).div
        ((differentiableOn_const 1).sub differentiableOn_id)
        (fun w hw ↦ one_sub_ne_zero_of_mem_ball hw)
    · have hre_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
          ((1 + w) / (1 - w)).re = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := fun w _ ↦ by
        rw [Complex.div_re, Complex.normSq_eq_norm_sq, ← add_div]
        congr 1
        have hw2 := Complex.normSq_apply w
        rw [Complex.normSq_eq_norm_sq] at hw2
        simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
          Complex.sub_re, Complex.sub_im]
        nlinarith
      dsimp only [H]
      rw [Complex.sub_re, hre_eq (φ z) (hφ_maps hz), hre_eq z hz, sub_nonneg]
      have hz1 : 0 < 1 - ‖z‖ ^ 2 := by
        have h : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
        nlinarith [norm_nonneg z]
      have hfz1 : 0 < 1 - ‖φ z‖ ^ 2 := by
        have h : ‖φ z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hφ_maps hz
        nlinarith [norm_nonneg (φ z)]
      have hd1 : 0 < ‖1 - z‖ ^ 2 :=
        pow_pos (norm_pos_iff.mpr (one_sub_ne_zero_of_mem_ball hz)) 2
      have hd2 : 0 < ‖1 - φ z‖ ^ 2 :=
        pow_pos (norm_pos_iff.mpr (one_sub_ne_zero_of_mem_ball (hφ_maps hz))) 2
      have hj := hjulia z hz
      rw [one_mul, div_le_div_iff₀ hfz1 hz1] at hj
      rw [div_le_div_iff₀ hd1 hd2]
      linarith
  have hquot_rad : Tendsto (fun r : ℝ ↦ (1 - φ (r : ℂ)) / (1 - (r : ℂ))) (𝓝[<] 1) (𝓝 1) := by
    simpa using hang.tendsto_radial_div
  have hH_div_rad_zero : Tendsto (fun r : ℝ ↦ ‖H (r : ℂ)‖ / (1 - r)) (𝓝[<] 1) (𝓝 0) := by
    have hdiff_o : (fun r : ℝ ↦ φ (r : ℂ) - (r : ℂ)) =o[𝓝[<] 1] (fun r : ℝ ↦ ‖(r : ℂ) - 1‖ ^ 3) :=
      hφ_o.comp_tendsto radial_tendsto_nhdsWithin_ball_one
    have hdiff_div3 : Tendsto (fun r : ℝ ↦ ‖φ (r : ℂ) - (r : ℂ)‖ / (1 - r) ^ 3)
        (𝓝[<] 1) (𝓝 0) := by
      have hdiff_norm : (fun r : ℝ ↦ ‖φ (r : ℂ) - (r : ℂ)‖) =o[𝓝[<] 1] (fun r : ℝ ↦ (1 - r) ^ 3) :=
        hdiff_o.norm_left.congr' (Eventually.of_forall fun _ ↦ rfl) (by
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨_, hr1⟩
          rw [show (r : ℂ) - 1 = ((r - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
            Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hr1), neg_sub])
      exact hdiff_norm.tendsto_div_nhds_zero
    have hinv_quot : Tendsto (fun r : ℝ ↦ ‖(1 - (r : ℂ)) / (1 - φ (r : ℂ))‖) (𝓝[<] 1) (𝓝 1) := by
      have h := (hquot_rad.inv₀ one_ne_zero).norm
      rw [inv_one, norm_one] at h
      exact h.congr fun r ↦ by simp
    have hlim := ((tendsto_const_nhds (x := (2 : ℝ))).mul hinv_quot).mul hdiff_div3
    rw [mul_one, mul_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hmem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact hr1
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
    have h1r_c : 1 - (r : ℂ) ≠ 0 := one_sub_ne_zero_of_mem_ball hmem
    have h1fr_c : 1 - φ (r : ℂ) ≠ 0 := one_sub_ne_zero_of_mem_ball (hφ_maps hmem)
    have hnorm1r : ‖1 - (r : ℂ)‖ = 1 - r := by
      rw [show 1 - (r : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg h1r_pos.le]
    have hH_id : H (r : ℂ) = (2 * (φ (r : ℂ) - (r : ℂ))) / ((1 - φ (r : ℂ)) * (1 - (r : ℂ))) := by
      dsimp only [H]
      field_simp [h1r_c, h1fr_c]
      ring
    simp only [hH_id, norm_div, norm_mul, Complex.norm_ofNat, hnorm1r]
    have hden : ‖1 - φ (r : ℂ)‖ ≠ 0 := (norm_pos_iff.mpr h1fr_c).ne'
    have h1r_ne : 1 - r ≠ 0 := h1r_pos.ne'
    field_simp [hden, h1r_ne]
  have hH_rad_zero : Tendsto (fun r : ℝ ↦ H (r : ℂ)) (𝓝[<] 1) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have h := hH_div_rad_zero.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_id.mono_left nhdsWithin_le_nhds))
    rw [sub_self, mul_zero] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨_, hr1⟩
    exact div_mul_cancel₀ _ (sub_pos.mpr hr1).ne'
  have hH0_re : (H 0).re = 0 := by
    have h0_nn : 0 ≤ (H 0).re :=
      (Complex.isCaratheodoryOnDisc_iff.mp hH_car).2 0 (Metric.mem_ball_self one_pos)
    have hle_zero : (H 0).re ≤ 0 := by
      have hbound : Tendsto (fun r : ℝ ↦ (1 + r) * (‖H (r : ℂ)‖ / (1 - r))) (𝓝[<] 1) (𝓝 0) := by
        have h := ((tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_id.mono_left nhdsWithin_le_nhds)).mul hH_div_rad_zero
        simpa using h
      refine ge_of_tendsto hbound ?_
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
        have hmem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]
          exact hr1
        have harn := hH_car.re_zero_mul_one_sub_div_one_add_le_re hmem
        rw [Complex.norm_real, Real.norm_of_nonneg hr0.le] at harn
        have h1r : 0 < 1 - r := sub_pos.mpr hr1
        have h1add : 0 < 1 + r := by linarith
        have hre_le : (H (r : ℂ)).re ≤ ‖H (r : ℂ)‖ := Complex.re_le_norm _
        have hmul : (H 0).re * ((1 - r) / (1 + r)) ≤ ‖H (r : ℂ)‖ := harn.trans hre_le
        calc
          (H 0).re = ((H 0).re * ((1 - r) / (1 + r))) * ((1 + r) / (1 - r)) := by
            field_simp [h1r.ne', h1add.ne']
          _ ≤ ‖H (r : ℂ)‖ * ((1 + r) / (1 - r)) := by gcongr
          _ = (1 + r) * (‖H (r : ℂ)‖ / (1 - r)) := by ring
    exact le_antisymm hle_zero h0_nn
  have hH_zero : ∀ z ∈ Metric.ball (0 : ℂ) 1, H z = 0 := by
    rcases hH_car.re_pos_or_eq_im_mul_I with hpos | ⟨b, hb⟩
    · exfalso
      have := hpos 0 (Metric.mem_ball_self one_pos)
      linarith
    · have hb_lim : Tendsto (fun r : ℝ ↦ H (r : ℂ)) (𝓝[<] 1) (𝓝 ((b : ℂ) * Complex.I)) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
          refine (hb (r : ℂ) ?_).symm
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]
          exact hr1)
      have hb0 : (b : ℂ) * Complex.I = 0 := tendsto_nhds_unique hb_lim hH_rad_zero
      intro z hz
      exact (hb z hz).trans hb0
  intro z hz
  have hHz := hH_zero z hz
  dsimp only [H] at hHz
  rw [sub_eq_zero, div_eq_div_iff (one_sub_ne_zero_of_mem_ball (hφ_maps hz))
    (one_sub_ne_zero_of_mem_ball hz)] at hHz
  have h2 : 2 * (φ z - z) = 0 := by linear_combination hHz
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- **One-dimensional Burns–Krantz theorem at any boundary point `ω` (`‖ω‖ = 1`)** of the open
unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem unitDisc_burns_krantz {ω : ℂ} (hω : ‖ω‖ = 1) :
    HasBurnsKrantzRigidityAt (Metric.ball (0 : ℂ) 1) ω := by
  have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero)
  let L : ℂ ≃L[ℂ] ℂ :=
    { toFun := fun z ↦ ω * z
      invFun := fun z ↦ ω⁻¹ * z
      left_inv := fun z ↦ by simp [hω_ne]
      right_inv := fun z ↦ by simp [hω_ne]
      map_add' := fun x y ↦ mul_add ω x y
      map_smul' := fun c x ↦ by simp [mul_left_comm]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have himg : L '' Metric.ball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
    ext z
    simp only [Set.mem_image, Metric.mem_ball, dist_zero_right]
    refine ⟨?_, fun hz ↦ ⟨ω⁻¹ * z, ?_, by simp [L, hω_ne]⟩⟩
    · rintro ⟨w, hw, rfl⟩
      simpa [L, norm_mul, hω] using hw
    · simpa [norm_mul, norm_inv, hω] using hz
  have hrig := (hasBurnsKrantzRigidityAt_continuousLinearEquiv_iff L (Metric.ball (0 : ℂ) 1) 1).mpr
    unitDisc_burns_krantz_at_one
  rw [himg] at hrig
  simpa [L] using hrig

/-- **Huang's boundary Schwarz lemma on the unit disc**: a holomorphic self-map `φ` of
`Metric.ball (0 : ℂ) 1` with `φ 0 = 0` and `φ z = z + o(|z - 1|^2)` along `𝓝[ball 0 1] 1`
is the identity on `Metric.ball (0 : ℂ) 1`. -/
theorem unitDisc_huang_lemma {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hφ_maps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hφ0 : φ 0 = 0)
    (hφ_o : (fun z ↦ φ z - z) =o[𝓝[Metric.ball (0 : ℂ) 1] 1] (fun z ↦ ‖z - 1‖ ^ 2)) :
    Set.EqOn φ id (Metric.ball (0 : ℂ) 1) := by
  let g : ℂ → ℂ := dslope φ 0
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).mpr
      hφ_diff
  have hmaps_cl : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.closedBall (φ 0) 1) :=
    hφ0.symm ▸ fun _ hz ↦ Metric.ball_subset_closedBall (hφ_maps hz)
  have hg_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ 1 := fun z hz ↦ by
    simpa using Complex.norm_dslope_le_div_of_mapsTo_ball hφ_diff hmaps_cl hz
  have hrad_lim : Tendsto (fun r : ℝ ↦ g (r : ℂ)) (𝓝[<] 1) (𝓝 1) := by
    have hdiff_rad : (fun r : ℝ ↦ φ (r : ℂ) - (r : ℂ)) =o[𝓝[<] 1]
        (fun r : ℝ ↦ ‖(r : ℂ) - 1‖ ^ 2) :=
      hφ_o.comp_tendsto radial_tendsto_nhdsWithin_ball_one
    have hsub_zero : Tendsto (fun r : ℝ ↦ (φ (r : ℂ) - (r : ℂ)) / (r : ℂ)) (𝓝[<] 1) (𝓝 0) := by
      have hdiv_r : (fun r : ℝ ↦ (r : ℂ)) =Θ[𝓝[<] 1] (fun _ : ℝ ↦ (1 : ℝ)) := by
        refine (ContinuousAt.isTheta (f := fun r : ℝ ↦ (r : ℂ))
          (Complex.continuous_ofReal.continuousAt) one_ne_zero).mono nhdsWithin_le_nhds
      have hpow_bigO : (fun r : ℝ ↦ ‖(r : ℂ) - 1‖ ^ 2) =O[𝓝[<] 1] (fun r : ℝ ↦ (r : ℂ)) := by
        refine Asymptotics.IsBigO.trans ?_ hdiv_r.symm.isBigO
        exact (((Complex.continuous_ofReal.continuousAt.sub
          continuousAt_const).norm.pow 2).isBigO).mono nhdsWithin_le_nhds
      exact (hdiff_rad.trans_isBigO hpow_bigO).tendsto_div_nhds_zero
    have h1 := hsub_zero.add (tendsto_const_nhds (x := (1 : ℂ)))
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r ⟨hr0, _⟩
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    simp only [g, dslope_of_ne _ hr_ne, slope_def_field, hφ0, sub_zero]
    rw [sub_div, div_self hr_ne, sub_add_cancel]
  by_cases hmax : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, ‖g z₀‖ = 1
  · obtain ⟨z₀, hz₀, hg0⟩ := hmax
    obtain ⟨c, hc, haff⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div'
      hφ_diff hmaps_cl ⟨z₀, hz₀, by simpa [g] using hg0⟩
    have hc1 : c = 1 := by
      have hgc : Tendsto (fun r : ℝ ↦ g (r : ℂ)) (𝓝[<] 1) (𝓝 c) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
          have hr_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
            rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]
            exact hr1
          have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
          have hfr := haff hr_mem
          simp only [hφ0, zero_add, sub_zero, smul_eq_mul] at hfr
          simp only [g, dslope_of_ne _ hr_ne, slope_def_field, hφ0, sub_zero, hfr,
            mul_div_cancel_left₀ _ hr_ne])
      exact tendsto_nhds_unique hgc hrad_lim
    intro z hz
    have hfz := haff hz
    simpa [hφ0, hc1] using hfz
  · push Not at hmax
    have hg_maps : Set.MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
      fun z hz ↦ by
        rw [Metric.mem_ball, dist_zero_right]
        exact (hg_le z hz).lt_of_ne (hmax z hz)
    have hg_o1 : (fun z ↦ g z - 1) =o[𝓝[Metric.ball (0 : ℂ) 1] 1] (fun z ↦ ‖z - 1‖) := by
      have hφ_o1 : (fun z ↦ φ z - z) =o[𝓝[Metric.ball (0 : ℂ) 1] 1] (fun z ↦ ‖z - 1‖) := by
        refine hφ_o.trans_isBigO (Asymptotics.IsBigO.of_bound 1 ?_)
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (1 : ℂ) one_pos)] with z hz
        have hle : ‖z - 1‖ ≤ 1 :=
          (by simpa [Metric.mem_ball, dist_eq_norm] using hz : ‖z - 1‖ < 1).le
        have hn : 0 ≤ ‖z - 1‖ := norm_nonneg _
        simpa [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hn] using
          calc
            ‖z - 1‖ ^ 2 = ‖z - 1‖ * ‖z - 1‖ := sq _
            _ ≤ ‖z - 1‖ * 1 := by gcongr
            _ = ‖z - 1‖ := mul_one _
      have hball_nhds : Metric.ball (1 : ℂ) (1 / 2) ∈ 𝓝 (1 : ℂ) :=
        Metric.ball_mem_nhds 1 (by norm_num)
      have hinv_O : (fun z : ℂ ↦ z⁻¹) =O[𝓝[Metric.ball (0 : ℂ) 1] 1] (fun _ : ℂ ↦ (1 : ℝ)) := by
        refine Asymptotics.IsBigO.of_bound 2 ?_
        filter_upwards [nhdsWithin_le_nhds hball_nhds] with z hz
        have hlt : ‖z - 1‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have hge : 1 / 2 ≤ ‖z‖ := by
          have := norm_sub_norm_le (1 : ℂ) z
          rw [norm_one, norm_sub_rev] at this
          linarith
        rw [norm_inv, norm_one, mul_one]
        simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hge
      have hmul := hinv_O.mul_isLittleO hφ_o1
      refine hmul.congr' ?_ (Eventually.of_forall fun _ ↦ one_mul _)
      filter_upwards [nhdsWithin_le_nhds hball_nhds] with z hz
      have hz_ne : z ≠ 0 := by
        intro h0
        have hlt : ‖z - 1‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        rw [h0, zero_sub, norm_neg, norm_one] at hlt
        norm_num at hlt
      simp only [g, dslope_of_ne _ hz_ne, slope_def_field, hφ0, sub_zero, inv_mul_eq_div]
      rw [sub_div, div_self hz_ne]
    have hang_g : Complex.HasAngularDerivAt g 1 1 0 := by
      rw [Complex.hasAngularDerivAt_iff, Complex.hasNontangentialLimit_iff]
      refine ⟨norm_one, norm_one, fun M _ ↦ ?_⟩
      have hneg : (fun z : ℂ ↦ 1 - g z) =o[𝓝[Metric.ball (0 : ℂ) 1] 1] (fun z ↦ 1 - z) := by
        have h1 := hg_o1.neg_left.trans_isBigO
          ((Asymptotics.isBigO_refl (fun z : ℂ ↦ z - 1) _).norm_left.neg_right)
        exact h1.congr (fun z ↦ by ring) (fun z ↦ by ring)
      exact hneg.tendsto_div_nhds_zero.mono_left
        (nhdsWithin_mono 1 (Complex.stolzRegion_subset_ball 1 M))
    exfalso
    have hpos := (hang_g.eq_real_of_fixedPt hg_diff hg_maps).1
    rw [norm_zero] at hpos
    exact lt_irrefl 0 hpos

end UnitDisc

/-! ### Invariance of left inverses and non-vacuity witnesses -/

section PropositionInvariance

/-- Automatic boundary normalization (`main.tex`, Section 1.1, line 280): if `f` maps
`Metric.ball (0 : ℂ) 1` into `D` and is Lipschitz at `1` with value `p`, and `G` is a left inverse
to `f` on `D` that is Lipschitz at `p` with boundary value `gp`, then `gp = 1` and `G p = 1`. -/
theorem IsLeftInverse.boundary_value_eq_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {D : Set E} {p : E} {f : ℂ → E} {G : E → ℂ} {gp : ℂ}
    (hf_maps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) D)
    (hf_lip : IsLipschitzAtBoundaryPt (Metric.ball (0 : ℂ) 1) 1 f p)
    (hG_inv : IsLeftInverse D f G)
    (hG_lip : IsLipschitzAtBoundaryPt D p G gp) :
    gp = 1 ∧ G p = 1 := by
  have hf_tend : Tendsto f (𝓝[Metric.ball (0 : ℂ) 1] 1) (𝓝[D] p) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hf_lip.tendsto, eventually_nhdsWithin_of_forall fun _ hz ↦ hf_maps hz⟩
  have hcomp_gp : Tendsto (fun r : ℝ ↦ G (f (r : ℂ))) (𝓝[<] 1) (𝓝 gp) :=
    (hG_lip.tendsto.comp hf_tend).comp radial_tendsto_nhdsWithin_ball_one
  have hcomp_one : Tendsto (fun r : ℝ ↦ G (f (r : ℂ))) (𝓝[<] 1) (𝓝 1) := by
    have hlin : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[<] 1) (𝓝 1) := by
      simpa using (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    refine hlin.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    refine (hG_inv.2.2 (r : ℂ) ?_).symm
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact hr1
  have hgp : gp = 1 := tendsto_nhds_unique hcomp_gp hcomp_one
  obtain ⟨_, _, _, hGp, _⟩ := hG_lip
  exact ⟨hgp, hGp.trans hgp⟩

/-- **Proposition 1.1 (Invariance of complex geodesics and left inverses under Burns–Krantz
self-maps)**: if `F : E → E` satisfies `IsBurnsKrantzAt D p F`, `f : ℂ → E` is a holomorphic map
into `D` that is Lipschitz at `1` with `f 1 = p`, and `G : E → ℂ` is a left inverse to `f` that
is Lipschitz at `p` (with boundary value `gp`, automatically equal to `1`), then `G` is also a
left inverse to `F ∘ f` and `F ∘ f` is a complex geodesic in `D`. -/
theorem proposition_invariance_left_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set E} {p : E} {F : E → E} {f : ℂ → E} {G : E → ℂ} {gp : ℂ}
    (hF : IsBurnsKrantzAt D p F)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hf_maps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) D)
    (hf_lip : IsLipschitzAtBoundaryPt (Metric.ball (0 : ℂ) 1) 1 f p)
    (hG_inv : IsLeftInverse D f G)
    (hG_lip : IsLipschitzAtBoundaryPt D p G gp) :
    IsLeftInverse D (F ∘ f) G ∧ IsComplexGeodesic D (F ∘ f) := by
  have hGFf_diff : DifferentiableOn ℂ (G ∘ F ∘ f) (Metric.ball (0 : ℂ) 1) :=
    hG_inv.1.comp (hF.2.1.comp hf_diff hf_maps) (hF.2.2.1.comp hf_maps)
  have hGFf_maps : Set.MapsTo (G ∘ F ∘ f) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    hG_inv.2.1.comp (hF.2.2.1.comp hf_maps)
  have ho_diff : (fun z ↦ G (F (f z)) - G (f z)) =o[𝓝[Metric.ball (0 : ℂ) 1] 1]
      (fun z ↦ ‖z - 1‖ ^ 3) :=
    isLittleO_comp_lipschitz_cube hF.2.2.1 hF.2.2.2 hf_maps hf_lip hG_lip
  have ho : (fun z ↦ (G ∘ F ∘ f) z - z) =o[𝓝[Metric.ball (0 : ℂ) 1] 1]
      (fun z ↦ ‖z - 1‖ ^ 3) := by
    refine ho_diff.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    simp only [Function.comp_apply, hG_inv.2.2 z hz]
  have hfront : (1 : ℂ) ∈ frontier (Metric.ball (0 : ℂ) 1) := by
    rw [frontier_ball (0 : ℂ) one_ne_zero]
    simp
  have hGFf_cond : IsBurnsKrantzAt (Metric.ball (0 : ℂ) 1) 1 (G ∘ F ∘ f) :=
    ⟨hfront, hGFf_diff, hGFf_maps, ho⟩
  have heq : Set.EqOn (G ∘ F ∘ f) id (Metric.ball (0 : ℂ) 1) :=
    unitDisc_burns_krantz_at_one.2 (G ∘ F ∘ f) hGFf_cond
  have hleft : IsLeftInverse D (F ∘ f) G :=
    ⟨hG_inv.1, hG_inv.2.1, fun z hz ↦ heq hz⟩
  exact ⟨hleft, hF.2.1.comp hf_diff hf_maps, hF.2.2.1.comp hf_maps, G, hleft⟩

/-- **Up-to-automorphism version of Proposition 1.1**: if `G : E → ℂ` is a left inverse up to
disc automorphism to `f` (`IsLeftInverseUpToAut D f G`) and is Lipschitz at `p`, then
`G (F (f z)) = G (f z)` for all `z ∈ Metric.ball (0 : ℂ) 1` and `G` is a left inverse up to disc
automorphism to `F ∘ f`. -/
theorem proposition_invariance_left_inverse_upToAut {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {D : Set E} {p : E} {F : E → E} {f : ℂ → E} {G : E → ℂ} {gp : ℂ}
    (hF : IsBurnsKrantzAt D p F)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hf_maps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) D)
    (hf_lip : IsLipschitzAtBoundaryPt (Metric.ball (0 : ℂ) 1) 1 f p)
    (hG_aut : IsLeftInverseUpToAut D f G)
    (hG_lip : IsLipschitzAtBoundaryPt D p G gp) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, G (F (f z)) = G (f z)) ∧
      IsLeftInverseUpToAut D (F ∘ f) G := by
  let φ : ℂ → ℂ := G ∘ f
  have hbih : Complex.IsBiholomorphicOn φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    hG_aut.2.2
  rw [Complex.isBiholomorphicOn_iff] at hbih
  obtain ⟨hφ_diff, hφ_bij, ψ, hψ_diff, hleft_ψ, hright_ψ⟩ := hbih
  have hψ_maps : Set.MapsTo ψ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hφ_bij.surjOn hw
    rw [hleft_ψ hz]
    exact hz
  let a : ℂ := ψ 0
  have ha_ball : a ∈ Metric.ball (0 : ℂ) 1 := hψ_maps (Metric.mem_ball_self one_pos)
  have ha_lt : ‖a‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using ha_ball
  have hna_lt : ‖-a‖ < 1 := by simpa using ha_lt
  have hφa : φ a = 0 := hright_ψ (Metric.mem_ball_self one_pos)
  let ma : ℂ → ℂ := fun z ↦ (z - a) / (1 - starRingEnd ℂ a * z)
  let mna : ℂ → ℂ := fun w ↦ (w - (-a)) / (1 - starRingEnd ℂ (-a) * w)
  have hma_maps := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
  have hmna_maps := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hna_lt
  have hmna_diff := TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hna_lt
  have hma_diff := TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
  let h : ℂ → ℂ := φ ∘ mna
  let hinv : ℂ → ℂ := ma ∘ ψ
  have hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1) := hφ_diff.comp hmna_diff hmna_maps
  have hh_maps : Set.MapsTo h (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    hφ_bij.mapsTo.comp hmna_maps
  have hhinv_diff : DifferentiableOn ℂ hinv (Metric.ball (0 : ℂ) 1) :=
    hma_diff.comp hψ_diff hψ_maps
  have hhinv_maps : Set.MapsTo hinv (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    hma_maps.comp hψ_maps
  have hh0 : h 0 = 0 := by simpa [h, mna] using hφa
  have hhinv0 : hinv 0 = 0 := by simp [hinv, ma, a]
  have hh_left : ∀ w ∈ Metric.ball (0 : ℂ) 1, hinv (h w) = w := by
    intro w hw
    dsimp only [h, hinv, Function.comp_apply]
    rw [hleft_ψ (hmna_maps hw)]
    simpa [ma, mna] using TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hna_lt hw
  have hh_cl : Set.MapsTo h (Metric.ball (0 : ℂ) 1) (Metric.closedBall (h 0) 1) :=
    hh0.symm ▸ fun _ hw ↦ Metric.ball_subset_closedBall (hh_maps hw)
  have hhinv_cl : Set.MapsTo hinv (Metric.ball (0 : ℂ) 1) (Metric.closedBall (hinv 0) 1) :=
    hhinv0.symm ▸ fun _ hw ↦ Metric.ball_subset_closedBall (hhinv_maps hw)
  have hdh_le : ‖deriv h 0‖ ≤ 1 :=
    Complex.norm_deriv_le_one_of_mapsTo_ball hh_diff hh_cl one_pos
  have hdhinv_le : ‖deriv hinv 0‖ ≤ 1 :=
    Complex.norm_deriv_le_one_of_mapsTo_ball hhinv_diff hhinv_cl one_pos
  have hd_prod : deriv hinv 0 * deriv h 0 = 1 := by
    have h0_nhds := isOpen_ball.mem_nhds (Metric.mem_ball_self (x := (0 : ℂ)) one_pos)
    have hd1 := (hh_diff.differentiableAt h0_nhds).hasDerivAt
    have hd2 : HasDerivAt hinv (deriv hinv 0) (h 0) :=
      hh0.symm ▸ (hhinv_diff.differentiableAt h0_nhds).hasDerivAt
    have hcomp := (hd2.comp 0 hd1).congr_of_eventuallyEq
      (Filter.eventually_of_mem h0_nhds fun w hw ↦ (hh_left w hw).symm)
    exact hcomp.unique (hasDerivAt_id 0)
  have hdh_eq1 : ‖deriv h 0‖ = 1 := by
    have h1 : (1 : ℝ) = ‖deriv hinv 0‖ * ‖deriv h 0‖ := by
      rw [← norm_mul, hd_prod, norm_one]
    nlinarith [norm_nonneg (deriv h 0), norm_nonneg (deriv hinv 0)]
  obtain ⟨c, hc_norm_raw, hc_aff⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div'
    hh_diff hh_cl ⟨0, Metric.mem_ball_self one_pos, by simpa [dslope_same] using hdh_eq1⟩
  have hc_norm : ‖c‖ = 1 := by simpa using hc_norm_raw
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc_norm]; exact one_ne_zero)
  have hφ_form : ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = c * ma z := by
    intro z hz
    have hm_inv : mna (ma z) = z :=
      TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt hz
    have hval := hc_aff (hma_maps hz)
    simp only [hh0, zero_add, sub_zero, smul_eq_mul] at hval
    calc
      φ z = h (ma z) := by simp [h, hm_inv]
      _ = ma z * c := hval
      _ = c * ma z := mul_comm _ _
  let minv : ℂ → ℂ := fun w ↦ mna (c⁻¹ * w)
  have hrot_maps : Set.MapsTo (fun w : ℂ ↦ c⁻¹ * w) (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    simpa [Metric.mem_ball, dist_zero_right, norm_mul, norm_inv, hc_norm] using hw
  have hminv_diff : DifferentiableOn ℂ minv (Metric.ball (0 : ℂ) 1) :=
    hmna_diff.comp ((differentiable_const c⁻¹).mul differentiable_id).differentiableOn hrot_maps
  have hminv_maps : Set.MapsTo minv (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    hmna_maps.comp hrot_maps
  have hminv_φ : ∀ z ∈ Metric.ball (0 : ℂ) 1, minv (φ z) = z := by
    intro z hz
    dsimp only [minv]
    rw [hφ_form z hz, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
    exact TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt hz
  have hφ_minv : ∀ w ∈ Metric.ball (0 : ℂ) 1, φ (minv w) = w := by
    intro w hw
    dsimp only [minv]
    rw [hφ_form (mna (c⁻¹ * w)) (hminv_maps hw)]
    have hinv : ma (mna (c⁻¹ * w)) = c⁻¹ * w := by
      simpa [ma, mna] using
        TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hna_lt (hrot_maps hw)
    rw [hinv, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
  have hgp_le : ‖gp‖ ≤ 1 := by
    have hf_tend : Tendsto f (𝓝[Metric.ball (0 : ℂ) 1] 1) (𝓝[D] p) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hf_lip.tendsto, eventually_nhdsWithin_of_forall fun _ hz ↦ hf_maps hz⟩
    have hrad := (hG_lip.tendsto.comp hf_tend).comp radial_tendsto_nhdsWithin_ball_one
    refine le_of_tendsto hrad.norm ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hr_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact hr1
    have hmem := hG_aut.2.1 (hf_maps hr_mem)
    rw [Metric.mem_ball, dist_zero_right] at hmem
    exact hmem.le
  let U_m : Set ℂ := {w : ℂ | 1 - starRingEnd ℂ (-a) * (c⁻¹ * w) ≠ 0}
  have hUm_open : IsOpen U_m :=
    isOpen_ne.preimage (continuous_const.sub (continuous_const.mul
      (continuous_const.mul continuous_id)))
  have hgp_Um : gp ∈ U_m := by
    have hnorm_cw : ‖c⁻¹ * gp‖ ≤ 1 := by
      rw [norm_mul, norm_inv, hc_norm, inv_one, one_mul]
      exact hgp_le
    exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hnorm_cw hna_lt
  have hminv_U : DifferentiableOn ℂ minv U_m :=
    (((differentiableOn_const c⁻¹).mul differentiableOn_id).sub
      (differentiableOn_const (-a))).div
      ((differentiableOn_const 1).sub ((differentiableOn_const (starRingEnd ℂ (-a))).mul
        ((differentiableOn_const c⁻¹).mul differentiableOn_id)))
      fun _ hw ↦ hw
  have hminv_lip : IsLipschitzAtBoundaryPt (Metric.ball (0 : ℂ) 1) gp minv (minv gp) :=
    .of_differentiableOn_nhds (Metric.ball (0 : ℂ) 1) hminv_U (hUm_open.mem_nhds hgp_Um)
  have hstrict_inv : IsLeftInverse D f (minv ∘ G) :=
    ⟨hminv_diff.comp hG_aut.1 hG_aut.2.1, hminv_maps.comp hG_aut.2.1,
      fun z hz ↦ hminv_φ z hz⟩
  have hcomp_lip : IsLipschitzAtBoundaryPt D p (minv ∘ G) (minv gp) :=
    isLipschitzAtBoundaryPt_comp hG_aut.2.1 hG_lip hminv_lip
  have hres := (proposition_invariance_left_inverse hF hf_diff hf_maps hf_lip
    hstrict_inv hcomp_lip).1
  have heq_G : ∀ z ∈ Metric.ball (0 : ℂ) 1, G (F (f z)) = G (f z) := by
    intro z hz
    have h1 : minv (G (F (f z))) = z := hres.2.2 z hz
    have hGF_mem : G (F (f z)) ∈ Metric.ball (0 : ℂ) 1 :=
      hG_aut.2.1 (hF.2.2.1 (hf_maps hz))
    calc
      G (F (f z)) = φ (minv (G (F (f z)))) := (hφ_minv _ hGF_mem).symm
      _ = φ z := congrArg φ h1
      _ = G (f z) := rfl
  refine ⟨heq_G, hG_aut.1, hG_aut.2.1, ?_⟩
  rw [Complex.isBiholomorphicOn_iff]
  exact ⟨hG_aut.1.comp (hF.2.1.comp hf_diff hf_maps) (hF.2.2.1.comp hf_maps),
    hφ_bij.congr fun z hz ↦ (heq_G z hz).symm,
    ψ, hψ_diff,
    fun z hz ↦ by
      change ψ (G (F (f z))) = z
      rw [heq_G z hz]
      exact hleft_ψ hz,
    fun w hw ↦ by
      change G (F (f (ψ w))) = w
      rw [heq_G (ψ w) (hψ_maps hw)]
      exact hright_ψ hw⟩

/-- **Remark 1.2 (Pointwise identity on geodesics whose left inverse has clean boundary
preimage)**: on a bounded domain `D ⊂ Fin n → ℂ`, if `f : closedBall 0 1 → closure D` is
continuous, holomorphic on `ball 0 1` into `D`, and Lipschitz at `1` with `f 1 = p`, and
`G : closure D → ℂ` is continuous on `closure D`, a left inverse to `f` on `D`, Lipschitz at `p`,
and assumes unimodular values on `closure D` only along `f '' sphere 0 1`, then any Burns–Krantz
self-map `F` at `p` fixes `f` pointwise on `Metric.ball (0 : ℂ) 1`. -/
theorem remark_eqOn_geodesic_of_boundary_preimage {n : ℕ}
    {D : Set (Fin n → ℂ)} (hD_bdd : Bornology.IsBounded D)
    {p : Fin n → ℂ} {F : (Fin n → ℂ) → (Fin n → ℂ)}
    (hF : IsBurnsKrantzAt D p F)
    {f : ℂ → (Fin n → ℂ)} {G : (Fin n → ℂ) → ℂ} {gp : ℂ}
    (hf_cont : ContinuousOn f (Metric.closedBall (0 : ℂ) 1))
    (hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hf_maps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) D)
    (hf_lip : IsLipschitzAtBoundaryPt (Metric.ball (0 : ℂ) 1) 1 f p)
    (hG_cont : ContinuousOn G (closure D))
    (hG_inv : IsLeftInverse D f G)
    (hG_lip : IsLipschitzAtBoundaryPt D p G gp)
    (hG_bdry : ∀ w ∈ closure D, ‖G w‖ = 1 → w ∈ f '' Metric.sphere (0 : ℂ) 1) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, F (f z) = f z := by
  have hGFf : IsLeftInverse D (F ∘ f) G :=
    (proposition_invariance_left_inverse hF hf_diff hf_maps hf_lip hG_inv hG_lip).1
  have hf_cl_maps : Set.MapsTo f (Metric.closedBall (0 : ℂ) 1) (closure D) := by
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    intro z hz
    exact closure_mono (Set.mapsTo_iff_image_subset.mp hf_maps)
      ((hf_cont.mono (closure_ball (0 : ℂ) one_ne_zero).subset).image_closure ⟨z, hz, rfl⟩)
  have hGf_sphere : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, G (f ζ) = ζ := by
    intro ζ hζ
    have hζ_norm : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    have hlin : Tendsto (fun t : ℝ ↦ (t : ℂ) * ζ) (𝓝[<] (1 : ℝ)) (𝓝 ζ) := by
      simpa using ((Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
        nhdsWithin_le_nhds).mul_const ζ
    have ht_cl : Tendsto (fun t : ℝ ↦ (t : ℂ) * ζ) (𝓝[<] (1 : ℝ))
        (𝓝[Metric.closedBall (0 : ℂ) 1] ζ) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hlin, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ⟨ht0, ht1⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht0.le, hζ_norm, mul_one]
      exact ht1.le
    have hcomp_cont : ContinuousOn (G ∘ f) (Metric.closedBall (0 : ℂ) 1) :=
      hG_cont.comp hf_cont hf_cl_maps
    have hlim1 : Tendsto (fun t : ℝ ↦ G (f ((t : ℂ) * ζ))) (𝓝[<] (1 : ℝ)) (𝓝 (G (f ζ))) :=
      (hcomp_cont ζ (Metric.sphere_subset_closedBall hζ)).tendsto.comp ht_cl
    have hlim2 : Tendsto (fun t : ℝ ↦ G (f ((t : ℂ) * ζ))) (𝓝[<] (1 : ℝ)) (𝓝 ζ) := by
      refine hlin.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ⟨ht0, ht1⟩
      refine (hG_inv.2.2 ((t : ℂ) * ζ) ?_).symm
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht0.le, hζ_norm, mul_one]
      exact ht1
    exact tendsto_nhds_unique hlim1 hlim2
  obtain ⟨R, hR⟩ := hD_bdd.subset_closedBall (0 : Fin n → ℂ)
  let g : Fin n → ℂ → ℂ := fun i z ↦ F (f z) i
  let d : Fin n → ℂ → ℂ := fun i z ↦ F (f z) i - f z i
  have hg_bdd : ∀ i : Fin n, Complex.IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) (g i) := by
    intro i
    rw [Complex.isBoundedHolomorphicOn_iff]
    refine ⟨(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).differentiable
      |>.comp_differentiableOn (hF.2.1.comp hf_diff hf_maps),
      max R 0, le_max_right R 0, fun z hz ↦ ?_⟩
    have hnorm : ‖F (f z)‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR (hF.2.2.1 (hf_maps hz))
    exact (norm_le_pi_norm (F (f z)) i).trans (hnorm.trans (le_max_left R 0))
  have hd_bdd : ∀ i : Fin n, Complex.IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) (d i) := by
    intro i
    rw [Complex.isBoundedHolomorphicOn_iff]
    refine ⟨((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).differentiable
      |>.comp_differentiableOn (hF.2.1.comp hf_diff hf_maps)).sub
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).differentiable
        |>.comp_differentiableOn hf_diff),
      2 * max R 0, by positivity, fun z hz ↦ ?_⟩
    have h1 : ‖F (f z)‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR (hF.2.2.1 (hf_maps hz))
    have h2 : ‖f z‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR (hf_maps hz)
    calc
      ‖F (f z) i - f z i‖ ≤ ‖F (f z) i‖ + ‖f z i‖ := norm_sub_le _ _
      _ ≤ ‖F (f z)‖ + ‖f z‖ := add_le_add (norm_le_pi_norm _ i) (norm_le_pi_norm _ i)
      _ ≤ max R 0 + max R 0 :=
          add_le_add (h1.trans (le_max_left R 0)) (h2.trans (le_max_left R 0))
      _ = 2 * max R 0 := (two_mul _).symm
  have hae : ∀ᵐ ξ ∂Complex.unitCircleMeasure,
      ξ ∈ Complex.unitCircleSet ∧
        (∀ i : Fin n, Tendsto (fun t : ℝ ↦ g i ((t : ℂ) * ξ)) (𝓝[<] (1 : ℝ))
          (𝓝 (Complex.innerRadialMap (g i) ξ))) ∧
        (∀ i : Fin n, Tendsto (fun t : ℝ ↦ d i ((t : ℂ) * ξ)) (𝓝[<] (1 : ℝ))
          (𝓝 (Complex.innerRadialMap (d i) ξ))) :=
    Complex.ae_mem_unitCircleSet.and <|
      (ae_all_iff.mpr fun i ↦
        Complex.ae_exists_radial_limit_of_isBoundedHolomorphicOn (hg_bdd i)).and
      (ae_all_iff.mpr fun i ↦
        Complex.ae_exists_radial_limit_of_isBoundedHolomorphicOn (hd_bdd i))
  have hae_zero : ∀ i : Fin n,
      ∀ᵐ ξ ∂Complex.unitCircleMeasure, Complex.innerRadialMap (d i) ξ = 0 := by
    intro i
    filter_upwards [hae] with ξ ⟨hξ_circ, hg_lim, hd_lim⟩
    have hξ_norm : ‖ξ‖ = 1 := Complex.mem_unitCircleSet_iff.mp hξ_circ
    have hξ_sph : ξ ∈ Metric.sphere (0 : ℂ) 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hξ_norm
    have hball_mem : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (t : ℂ) * ξ ∈ Metric.ball (0 : ℂ) 1 := by
      intro t ⟨ht0, ht1⟩
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht0.le, hξ_norm, mul_one]
      exact ht1
    let L : Fin n → ℂ := fun j ↦ Complex.innerRadialMap (g j) ξ
    have hFf_tend : Tendsto (fun t : ℝ ↦ F (f ((t : ℂ) * ξ))) (𝓝[<] (1 : ℝ)) (𝓝 L) :=
      tendsto_pi_nhds.mpr hg_lim
    have hL_cl : L ∈ closure D := mem_closure_of_tendsto hFf_tend <| by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      exact hF.2.2.1 (hf_maps (hball_mem t ht))
    have hFf_cl_tend : Tendsto (fun t : ℝ ↦ F (f ((t : ℂ) * ξ))) (𝓝[<] (1 : ℝ))
        (𝓝[closure D] L) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hFf_tend, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      exact subset_closure (hF.2.2.1 (hf_maps (hball_mem t ht)))
    have hGL_lim1 : Tendsto (fun t : ℝ ↦ G (F (f ((t : ℂ) * ξ)))) (𝓝[<] (1 : ℝ)) (𝓝 (G L)) :=
      (hG_cont L hL_cl).tendsto.comp hFf_cl_tend
    have hlin : Tendsto (fun t : ℝ ↦ (t : ℂ) * ξ) (𝓝[<] (1 : ℝ)) (𝓝 ξ) := by
      simpa using ((Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
        nhdsWithin_le_nhds).mul_const ξ
    have hGL_lim2 : Tendsto (fun t : ℝ ↦ G (F (f ((t : ℂ) * ξ)))) (𝓝[<] (1 : ℝ)) (𝓝 ξ) := by
      refine hlin.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      exact (hGFf.2.2 _ (hball_mem t ht)).symm
    have hGL_eq : G L = ξ := tendsto_nhds_unique hGL_lim1 hGL_lim2
    obtain ⟨ζ, hζ_sph, hζ_eq⟩ := hG_bdry L hL_cl (by rw [hGL_eq, hξ_norm])
    have hζ_ξ : ζ = ξ := by
      rw [← hGf_sphere ζ hζ_sph, hζ_eq, hGL_eq]
    have hL_eq : L = f ξ := hζ_eq.symm.trans (congrArg f hζ_ξ)
    have hf_lim : Tendsto (fun t : ℝ ↦ f ((t : ℂ) * ξ) i) (𝓝[<] (1 : ℝ)) (𝓝 (f ξ i)) := by
      have ht_cl : Tendsto (fun t : ℝ ↦ (t : ℂ) * ξ) (𝓝[<] (1 : ℝ))
          (𝓝[Metric.closedBall (0 : ℂ) 1] ξ) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨hlin, ?_⟩
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
        exact Metric.ball_subset_closedBall (hball_mem t ht)
      exact ((continuous_apply i).tendsto _).comp
        ((hf_cont ξ (Metric.sphere_subset_closedBall hξ_sph)).tendsto.comp ht_cl)
    have hd_zero : Tendsto (fun t : ℝ ↦ d i ((t : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hsub := (hg_lim i).sub hf_lim
      rwa [show Complex.innerRadialMap (g i) ξ = L i from rfl, hL_eq, sub_self] at hsub
    exact tendsto_nhds_unique (hd_lim i) hd_zero
  intro z hz
  ext i
  rw [← sub_eq_zero]
  change d i z = 0
  rw [Complex.eq_integral_poissonKernel_innerRadialMap_of_isBoundedHolomorphicOn (hd_bdd i) hz]
  have hzero : (fun ξ ↦ poissonKernel 0 z ξ • Complex.innerRadialMap (d i) ξ) =ᵐ[
      Complex.unitCircleMeasure] fun _ ↦ (0 : ℂ) := by
    filter_upwards [hae_zero i] with ξ hξ
    simp [hξ]
  rw [integral_congr_ae hzero, integral_zero]

end PropositionInvariance

section Witnesses

/-- Positive witnesses on `Metric.ball (0 : ℂ) 1`: `id` satisfies `IsBurnsKrantzAt`,
`HasBurnsKrantzRigidityAt` holds at `1`, and `id` is a boundary-Lipschitz complex geodesic with
strict and up-to-automorphism left inverse `id`. -/
theorem unitDisc_witnesses :
    IsBurnsKrantzAt (Metric.ball (0 : ℂ) 1) 1 id ∧
      HasBurnsKrantzRigidityAt (Metric.ball (0 : ℂ) 1) 1 ∧
      IsLeftInverse (Metric.ball (0 : ℂ) 1) id id ∧
      IsLeftInverseUpToAut (Metric.ball (0 : ℂ) 1) id id ∧
      IsComplexGeodesic (Metric.ball (0 : ℂ) 1) id ∧
      IsLipschitzAtBoundaryPt (Metric.ball (0 : ℂ) 1) 1 id 1 := by
  have hfront : (1 : ℂ) ∈ frontier (Metric.ball (0 : ℂ) 1) := by
    rw [frontier_ball (0 : ℂ) one_ne_zero]
    simp
  have hleft : IsLeftInverse (Metric.ball (0 : ℂ) 1) id id :=
    ⟨differentiableOn_id, Set.mapsTo_id _, fun _ _ ↦ rfl⟩
  exact ⟨isBurnsKrantzAt_id hfront,
    unitDisc_burns_krantz_at_one,
    hleft,
    hleft.isLeftInverseUpToAut,
    ⟨differentiableOn_id, Set.mapsTo_id _, id, hleft⟩,
    IsLipschitzAtBoundaryPt.of_lipschitzWith (Metric.ball (0 : ℂ) 1) LipschitzWith.id⟩

/-- Non-identity positive witness for `IsBurnsKrantzAt` and boundary negative witness for
`HasBurnsKrantzRigidityAt`: on the open union `D = ball 0 1 ∪ ball 3 1`, `1 ∈ frontier D` admits
a holomorphic self-map `F` satisfying `IsBurnsKrantzAt D 1 F` with `¬ Set.EqOn F id D`, so
`¬ HasBurnsKrantzRigidityAt D 1`. -/
theorem exists_non_id_isBurnsKrantzAt_witness :
    let D : Set ℂ := Metric.ball (0 : ℂ) 1 ∪ Metric.ball (3 : ℂ) 1
    (1 : ℂ) ∈ frontier D ∧
      (∃ F : ℂ → ℂ, IsBurnsKrantzAt D 1 F ∧ ¬ Set.EqOn F id D) ∧
      ¬ HasBurnsKrantzRigidityAt D 1 := by
  let D : Set ℂ := Metric.ball (0 : ℂ) 1 ∪ Metric.ball (3 : ℂ) 1
  have hD_open : IsOpen D := isOpen_ball.union isOpen_ball
  have h1_not_D : (1 : ℂ) ∉ D := by
    rintro (h0 | h3)
    · rw [Metric.mem_ball, dist_zero_right, norm_one] at h0
      exact lt_irrefl 1 h0
    · rw [Metric.mem_ball, dist_eq_norm] at h3
      norm_num at h3
  have h1_cl : (1 : ℂ) ∈ closure D := by
    refine closure_mono Set.subset_union_left ?_
    rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right, norm_one]
  have h1_front : (1 : ℂ) ∈ frontier D := by
    rw [hD_open.frontier_eq]
    exact ⟨h1_cl, h1_not_D⟩
  let F : ℂ → ℂ := fun z ↦ if z.re < 3 / 2 then z else 3
  have hU₁ : IsOpen {z : ℂ | z.re < 3 / 2} := isOpen_lt Complex.continuous_re continuous_const
  have hU₂ : IsOpen {z : ℂ | 3 / 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hball0_sub : Metric.ball (0 : ℂ) 1 ⊆ {z : ℂ | z.re < 3 / 2} := by
    intro z hz
    have hlt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    exact (Complex.re_le_norm z).trans_lt (by linarith)
  have hball3_sub : Metric.ball (3 : ℂ) 1 ⊆ {z : ℂ | 3 / 2 < z.re} := by
    intro z hz
    have hlt : ‖3 - z‖ < 1 := by
      rw [norm_sub_rev]
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hre : (3 - z).re ≤ ‖3 - z‖ := Complex.re_le_norm (3 - z)
    simp only [Complex.sub_re, Complex.re_ofNat] at hre
    change 3 / 2 < z.re
    linarith
  have hF_diff : DifferentiableOn ℂ F D := by
    intro z hz
    rcases hz with hz0 | hz3
    · have hd : DifferentiableAt ℂ F z :=
        differentiableAt_id.congr_of_eventuallyEq
          (Filter.eventually_of_mem (hU₁.mem_nhds (hball0_sub hz0)) fun w hw ↦ by
            have hw' : w.re < 3 / 2 := hw
            simp [F, hw'])
      exact hd.differentiableWithinAt
    · have hd : DifferentiableAt ℂ F z :=
        (differentiableAt_const (3 : ℂ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hU₂.mem_nhds (hball3_sub hz3)) fun w hw ↦ by
            have hw' : ¬ w.re < 3 / 2 := not_lt_of_gt hw
            simp [F, hw'])
      exact hd.differentiableWithinAt
  have hF_maps : Set.MapsTo F D D := by
    intro z hz
    rcases hz with hz0 | hz3
    · have hz' : z.re < 3 / 2 := hball0_sub hz0
      simp only [F, hz', ↓reduceIte]
      exact Or.inl hz0
    · have hz' : ¬ z.re < 3 / 2 := not_lt_of_gt (hball3_sub hz3)
      simp only [F, hz', ↓reduceIte]
      exact Or.inr (Metric.mem_ball_self one_pos)
  have hF_o : (fun z ↦ F z - z) =o[𝓝[D] 1] (fun z ↦ ‖z - 1‖ ^ 3) := by
    have h1_U₁ : (1 : ℂ) ∈ {z : ℂ | z.re < 3 / 2} := by
      change (1 : ℂ).re < 3 / 2
      norm_num
    refine (Asymptotics.isLittleO_zero (fun z : ℂ ↦ ‖z - 1‖ ^ 3) (𝓝[D] 1)).congr' ?_
      (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [nhdsWithin_le_nhds (hU₁.mem_nhds h1_U₁)] with z hz
    simp [F, hz]
  have hF_bk : IsBurnsKrantzAt D 1 F := ⟨h1_front, hF_diff, hF_maps, hF_o⟩
  have hnot_eq : ¬ Set.EqOn F id D := by
    intro heq
    have hmem : (7 / 2 : ℂ) ∈ D := by
      refine Or.inr ?_
      rw [Metric.mem_ball, dist_eq_norm]
      norm_num
    have hval := heq hmem
    have hre : ¬ ((7 / 2 : ℂ).re < 3 / 2) := by norm_num
    simp only [F, hre, ↓reduceIte, id_eq] at hval
    norm_num at hval
  exact ⟨h1_front, ⟨F, hF_bk, hnot_eq⟩, fun hrig ↦ hnot_eq (hrig.2 F hF_bk)⟩

/-- Negative witness: `0` is an interior point of `Metric.ball (0 : ℂ) 1`, so
`HasBurnsKrantzRigidityAt (Metric.ball (0 : ℂ) 1) 0` does not hold. -/
theorem not_hasBurnsKrantzRigidityAt_zero_unitDisc :
    ¬ HasBurnsKrantzRigidityAt (Metric.ball (0 : ℂ) 1) 0 := by
  rintro ⟨hfront, _⟩
  rw [frontier_ball (0 : ℂ) one_ne_zero, Metric.mem_sphere, dist_self] at hfront
  norm_num at hfront

/-- Negative witness: `z ↦ -z` does not satisfy the Burns–Krantz condition at `1` on
`Metric.ball (0 : ℂ) 1`. -/
theorem not_isBurnsKrantzAt_neg_unitDisc :
    ¬ IsBurnsKrantzAt (Metric.ball (0 : ℂ) 1) 1 (fun z : ℂ ↦ -z) := by
  intro h
  have hhalf : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    norm_num
  have heq := unitDisc_burns_krantz_at_one.2 _ h hhalf
  dsimp only [id_eq] at heq
  norm_num at heq

/-- Negative witness: the zero map is neither a complex geodesic nor admits a left inverse up to
automorphism in `Metric.ball (0 : ℂ) 1`. -/
theorem not_isComplexGeodesic_zero_unitDisc :
    ¬ IsComplexGeodesic (Metric.ball (0 : ℂ) 1) (fun _ : ℂ ↦ (0 : ℂ)) ∧
      ¬ IsLeftInverseUpToAut (Metric.ball (0 : ℂ) 1) id (fun _ : ℂ ↦ (0 : ℂ)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, G, _, _, hinv⟩
    have h0 := hinv 0 (Metric.mem_ball_self one_pos)
    have hhalf : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      norm_num
    have h1 := hinv (1 / 2 : ℂ) hhalf
    dsimp only at h0 h1
    rw [h0] at h1
    norm_num at h1
  · rintro ⟨_, _, hbih⟩
    rw [Complex.isBiholomorphicOn_iff] at hbih
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
    have hhalf : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      norm_num
    have heq := hbih.2.1.injOn h0 hhalf rfl
    norm_num at heq

/-- Negative witness: the discontinuous boundary jump `z ↦ if z = 1 then 1 else 0` is not
Lipschitz at `1` relative to `Metric.ball (0 : ℂ) 1`. -/
theorem not_isLipschitzAtBoundaryPt_step_unitDisc :
    ¬ IsLipschitzAtBoundaryPt (Metric.ball (0 : ℂ) 1) 1
        (fun z : ℂ ↦ if z = 1 then (1 : ℂ) else 0) 1 := by
  intro hlip
  have htend := hlip.tendsto.comp radial_tendsto_nhdsWithin_ball_one
  have hzero : Tendsto (fun r : ℝ ↦ (if (r : ℂ) = 1 then (1 : ℂ) else 0)) (𝓝[<] 1) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨_, hr1⟩
    have hne : (r : ℂ) ≠ 1 := fun h ↦ hr1.ne (by simpa using congrArg Complex.re h)
    simp [hne]
  have h10 : (1 : ℂ) = 0 := tendsto_nhds_unique htend hzero
  exact one_ne_zero h10

end Witnesses

end

end Papers.arxiv_2409_10700
