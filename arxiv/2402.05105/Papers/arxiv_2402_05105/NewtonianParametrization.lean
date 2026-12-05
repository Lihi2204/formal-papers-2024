module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian L. von Blanckenburg, Philip K.
   Schwartz, "On gauge transformations in twistless-torsional Newton--Cartan geometry",
   arXiv:2402.05105 (v1), https://arxiv.org/abs/2402.05105v1, DOI:
   https://doi.org/10.1088/1361-6382/ae1801. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05105.ExtendedTorsionEquivalence

import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction

/-!
# Parametrisation of Standard Newton--Cartan Geometry

This module formalizes Subsection 4.3 (Corollary 4, Eq. 4.9, Theorem 5, and the unlabelled
Theorem 6; lines 1016–1105) of von Blanckenburg and Schwartz (`arXiv:2402.05105v1`) under standard
Lean axioms:

1. **Corollary 4 (`thm_boost_NC_form_zero`)**: on any boundaryless
   Galilei manifold `(M, τ, h)` with a Newtonian connection `cov` (automatically having absolute
   time `dτ = 0`), locally around every point `x₀ ∈ M` there exists a smooth unit timelike vector
   field `v` whose Newton--Coriolis two-form `Ω_v` vanishes.
2. **Absolute-time condition in terms of `(h, v)` (`IsAbsoluteTimeSpaceMetric`,
   `hasAbsoluteTime_iff_isAbsoluteTimeSpaceMetric`, Eq. 4.9 `\label{eq:AT_via_h_and_v}`)**:
   `d((γ⁻¹)(v, ·)) = 0` for `γ = h + v ⊗ v` is equivalent to `dτ = 0`.
3. **Theorem 5 (`thm_param_ATNC_forward`, `thm_param_ATNC_converse`)**:
   local parametrisation of absolute-time Galilei manifolds with Newtonian connections in terms of
   `(h, v)` satisfying `γ = h + v ⊗ v` non-degenerate and Eq. (4.9), with the unique torsion-free
   Galilei connection having `Ω_v = 0`.
4. **Theorem 6 (`thm_param_ATNC_Sigma_forward`, `thm_param_ATNC_Sigma_of_distribution`,
   `thm_param_ATNC_Sigma_converse`, lines 1090–1104)**: local parametrisation of absolute-time
   Galilei manifolds with Newtonian connections in terms of an integrable hyperplane distribution
   `Σ` and a positive-definite cometric `γ` whose unit-conorm annihilating `1`-form `τ` (Eq. 4.3)
   is closed.
5. **Non-flat witness instantiation (`newtonianGravityConnection_exists_zero_newtonCoriolisForm`)**:
   instantiates Corollary 4 on the curved Newtonian gravity connection `newtonianGravityConnection`
   (`R(∂_1, ∂_t) ∂_t = ∂_1 ≠ 0`).

## Main declarations

- `Papers.arxiv_2402_05105.thm_boost_NC_form_zero`
- `Papers.arxiv_2402_05105.IsAbsoluteTimeSpaceMetric`
- `Papers.arxiv_2402_05105.hasAbsoluteTime_iff_isAbsoluteTimeSpaceMetric`
- `Papers.arxiv_2402_05105.thm_param_ATNC_forward`
- `Papers.arxiv_2402_05105.thm_param_ATNC_converse`
- `Papers.arxiv_2402_05105.thm_param_ATNC_Sigma_forward`
- `Papers.arxiv_2402_05105.thm_param_ATNC_Sigma_of_distribution`
- `Papers.arxiv_2402_05105.thm_param_ATNC_Sigma_converse`
- `Papers.arxiv_2402_05105.newtonianGravityConnection_exists_zero_newtonCoriolisForm`

## Source correspondence

- `Gauge_trafo_Newton--Cartan.tex`:
  - `\label{thm:boost_NC_form_zero}` (Corollary 4, lines 1022–1039): `thm_boost_NC_form_zero`
  - `\label{eq:AT_via_h_and_v}` (Eq. 4.9, lines 1066–1069): `IsAbsoluteTimeSpaceMetric`,
    `hasAbsoluteTime_iff_isAbsoluteTimeSpaceMetric`
  - `\label{thm:param_ATNC}` (Theorem 5, lines 1070–1085): `thm_param_ATNC_forward`,
    `thm_param_ATNC_converse`
  - Unlabelled Theorem 6 (lines 1090–1104): `thm_param_ATNC_Sigma_forward`,
    `thm_param_ATNC_Sigma_of_distribution`, `thm_param_ATNC_Sigma_converse`

## Formalization Notes

None (all Subsection 4.3 statements verified directly as stated).
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti VectorField
open scoped ContDiff Manifold Topology BigOperators

namespace Papers.arxiv_2402_05105

private def bargmannFormOfFormTop1' {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] [T2Space N] [IsManifold I ∞ N] {n : ℕ}
    (G₁ : GalileiManifold I N ((⊤ : ℕ∞) + 1) n) (v₀ : ∀ x : N, TangentSpace I x)
    (hv₀ : G₁.IsUnitTimelike v₀) (hv₀s : CMDiff ∞ (T% v₀))
    (α : RoughForm I N ℝ 1) (hα : IsSmoothForm I ∞ α) :
    BargmannForm (r := ⊤) G₁ :=
  (zeroBargmannForm G₁ le_top v₀ hv₀ hv₀s).addSmoothForm α hα

private lemma bargmannFormOfFormTop1'_rep {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] [T2Space N] [IsManifold I ∞ N] {n : ℕ}
    (G₁ : GalileiManifold I N ((⊤ : ℕ∞) + 1) n) (v₀ : ∀ x : N, TangentSpace I x)
    (hv₀ : G₁.IsUnitTimelike v₀) (hv₀s : CMDiff ∞ (T% v₀))
    (α : RoughForm I N ℝ 1) (hα : IsSmoothForm I ∞ α) :
    (bargmannFormOfFormTop1' G₁ v₀ hv₀ hv₀s α hα).rep univ v₀ = α := by
  dsimp only [bargmannFormOfFormTop1']
  rw [BargmannForm.addSmoothForm_rep, zeroBargmannForm_rep_self, zero_add]

private def bargmannFormOfFormTop' {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] [T2Space N] [IsManifold I ∞ N] {n : ℕ}
    (G₀ : GalileiManifold I N ⊤ n) (v₀ : ∀ x : N, TangentSpace I x)
    (hv₀ : G₀.IsUnitTimelike v₀) (hv₀s : CMDiff ∞ (T% v₀))
    (α : RoughForm I N ℝ 1) (hα : IsSmoothForm I ∞ α) :
    BargmannForm (r := ⊤) G₀ :=
  bargmannFormOfFormTop1' G₀ v₀ hv₀ hv₀s α hα

private lemma bargmannFormOfFormTop'_rep {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] [T2Space N] [IsManifold I ∞ N] {n : ℕ}
    (G₀ : GalileiManifold I N ⊤ n) (v₀ : ∀ x : N, TangentSpace I x)
    (hv₀ : G₀.IsUnitTimelike v₀) (hv₀s : CMDiff ∞ (T% v₀))
    (α : RoughForm I N ℝ 1) (hα : IsSmoothForm I ∞ α) :
    (bargmannFormOfFormTop' G₀ v₀ hv₀ hv₀s α hα).rep univ v₀ = α :=
  bargmannFormOfFormTop1'_rep G₀ v₀ hv₀ hv₀s α hα

section Corollary4

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private lemma boundarylessManifold_opens [BoundarylessManifold I M]
    (W : TopologicalSpace.Opens M) : BoundarylessManifold I W := by
  refine ⟨fun x ↦ ?_⟩
  change extChartAt I x x ∈ interior (range I)
  have hx : extChartAt I x.1 x.1 ∈ interior (range I) :=
    BoundarylessManifold.isInteriorPoint (I := I) (x := x.1)
  simpa [extChartAt, TopologicalSpace.Opens.chartAt_eq] using hx

private lemma mpullback_inclusion_bargmann_rep {n : ℕ}
    {G : GalileiManifold I M ⊤ n} {V W : TopologicalSpace.Opens M} (hVW : V ≤ W)
    (BW : BargmannForm (r := ⊤) (G.pullbackOpen W))
    {uW : ∀ y : W, TangentSpace I y} (huW : (G.pullbackOpen W).IsUnitTimelike uW)
    (huWs : CMDiff ∞ (T% uW))
    {V_set : Set W} (hV_open : IsOpen V_set)
    (hVV : ∀ z : V, TopologicalSpace.Opens.inclusion hVW z ∈ V_set)
    {v_W : ∀ y : W, TangentSpace I y}
    (hv_W : (G.pullbackOpen W).IsUnitTimelikeOn v_W V_set)
    (hv_Ws : ContMDiffOn I I.tangent ∞ (fun y : W ↦ (v_W y : TangentBundle I W)) V_set) :
    let ιVW := TopologicalSpace.Opens.inclusion hVW
    let GV := G.pullbackOpen V
    let uV : ∀ z : V, TangentSpace I z := fun z ↦
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) z).symm
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (ιVW z) (uW (ιVW z)))
    let vV : ∀ z : V, TangentSpace I z := fun z ↦
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) z).symm
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (ιVW z) (v_W (ιVW z)))
    let αV : RoughForm I V ℝ 1 := TauCeti.mpullback I I ιVW (BW.rep univ uW)
    have huV : GV.IsUnitTimelike uV := fun z _ ↦ by
      have h1 := huW (ιVW z) trivial
      rw [GalileiManifold.pullbackOpen_clockForm, TauCeti.mpullback_apply] at h1 ⊢
      convert h1 using 2; ext i; fin_cases i
      simp only [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, uV]
      exact ContinuousLinearEquiv.apply_symm_apply _ _
    have huVs : CMDiff ∞ (T% uV) :=
      contMDiff_pullbackInclusionVectorField hVW isOpen_univ (fun _ ↦ trivial) huWs.contMDiffOn
    have hαV_sm : IsSmoothForm I ∞ αV := by
      have hrep_sm : IsSmoothForm I ∞ (BW.rep univ uW) :=
        (isSmoothForm_def ∞ _).mpr
          (contMDiffOn_univ.mp (BW.rep_smooth isOpen_univ huW huWs.contMDiffOn))
      exact (isSmoothForm_def ∞ αV).mpr fun z ↦
        ((isSmoothForm_def ∞ _).mp hrep_sm).contMDiffAt.mpullback_form
          ((contMDiff_inclusion hVW).contMDiffAt (x := z)) le_top
    let BV : BargmannForm (r := ⊤) GV := bargmannFormOfFormTop' GV uV huV huVs αV hαV_sm
    BV.rep univ vV = TauCeti.mpullback I I ιVW (BW.rep V_set v_W) := by
  classical
  intro ιVW GV uV vV αV huV huVs hαV_sm BV
  have hvV : GV.IsUnitTimelike vV := fun z _ ↦ by
    have h1 := hv_W (ιVW z) (hVV z)
    rw [GalileiManifold.pullbackOpen_clockForm, TauCeti.mpullback_apply] at h1 ⊢
    convert h1 using 2; ext i; fin_cases i
    simp only [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, vV]
    exact ContinuousLinearEquiv.apply_symm_apply _ _
  have hvVs : CMDiff ∞ (T% vV) :=
    contMDiff_pullbackInclusionVectorField hVW hV_open hVV hv_Ws
  have hmf (z : V) (w : TangentSpace I z) :
      mfderiv I I ιVW z w =
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (ιVW z)).symm
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) z w) := by
    rw [TauCeti.Manifold.mfderiv_inclusion_apply,
      TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply,
      TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  ext z A
  have hA : A = ![A 0] := by ext i; fin_cases i; rfl
  rw [hA]
  let GW := G.pullbackOpen W
  let eV := TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) z
  let eW := TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (ιVW z)
  let t : TangentSpace I z ≃L[ℝ] TangentSpace I (ιVW z) := eV.trans eW.symm
  have ht_eq (w : TangentSpace I z) : mfderiv I I ιVW z w = t w := hmf z w
  have ht_u : t (uV z) = uW (ιVW z) := by
    change eW.symm (eV (eV.symm (eW (uW (ιVW z))))) = uW (ιVW z)
    rw [eV.apply_symm_apply, eW.symm_apply_apply]
  have ht_v : t (vV z) = v_W (ιVW z) := by
    change eW.symm (eV (eV.symm (eW (v_W (ιVW z))))) = v_W (ιVW z)
    rw [eV.apply_symm_apply, eW.symm_apply_apply]
  have hτ_t (w : TangentSpace I z) : GW.clockForm (ιVW z) ![t w] = GV.clockForm z ![w] := by
    rw [GalileiManifold.pullbackOpen_clockForm, GalileiManifold.pullbackOpen_clockForm,
      TauCeti.mpullback_apply, TauCeti.mpullback_apply]
    congr 1; ext i; fin_cases i
    simp only [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
    change eW (eW.symm (eV w)) = eV w
    exact eW.apply_symm_apply _
  have hspace_t (η₁ η₂ : TangentSpace I (ιVW z) →L[ℝ] ℝ) :
      GV.spaceMetric z (η₁ ∘L t.toContinuousLinearMap) (η₂ ∘L t.toContinuousLinearMap) =
        GW.spaceMetric (ιVW z) η₁ η₂ := by
    rw [GalileiManifold.pullbackOpen_spaceMetric, GalileiManifold.pullbackOpen_spaceMetric]
    have hcomp (η : TangentSpace I (ιVW z) →L[ℝ] ℝ) :
        (η ∘L t.toContinuousLinearMap) ∘L eV.symm.toContinuousLinearMap =
          η ∘L eW.symm.toContinuousLinearMap := by
      ext w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      congr 1
      change eW.symm (eV (eV.symm w)) = eW.symm w
      rw [eV.apply_symm_apply]
    change G.spaceMetric z.1 ((η₁ ∘L t.toContinuousLinearMap) ∘L eV.symm.toContinuousLinearMap)
        ((η₂ ∘L t.toContinuousLinearMap) ∘L eV.symm.toContinuousLinearMap) =
      G.spaceMetric (ιVW z).1 (η₁ ∘L eW.symm.toContinuousLinearMap)
        (η₂ ∘L eW.symm.toContinuousLinearMap)
    rw [hcomp η₁, hcomp η₂]
  have hsharp_t (η : TangentSpace I (ιVW z) →L[ℝ] ℝ) :
      t (GV.sharp z (η ∘L t.toContinuousLinearMap)) = GW.sharp (ιVW z) η := by
    change eW.symm (eV (GV.sharp z (η ∘L t.toContinuousLinearMap))) = GW.sharp (ιVW z) η
    rw [GalileiManifold.pullbackOpen_sharp, GalileiManifold.pullbackOpen_sharp,
      eV.apply_symm_apply]
    refine congrArg (fun γ : TangentSpace I z.1 →L[ℝ] ℝ ↦ eW.symm (G.sharp z.1 γ)) ?_
    ext w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    congr 1
    change eW.symm (eV (eV.symm w)) = eW.symm w
    rw [eV.apply_symm_apply]
  have hdiffW : GW.clockForm (ιVW z) ![uW (ιVW z) - v_W (ιVW z)] = 0 := by
    rw [← covectorAt_apply, map_sub, covectorAt_apply, covectorAt_apply,
      huW (ιVW z) trivial, hv_W (ιVW z) (hVV z), sub_self]
  let βW_cov : TangentSpace I (ιVW z) →L[ℝ] ℝ :=
    (GW.timelikeSharpEquiv (huW (ιVW z) trivial)).symm (uW (ιVW z) - v_W (ιVW z))
  have hβW_u : βW_cov (uW (ιVW z)) = 0 :=
    (GW.timelikeSharpEquiv_symm_spacelike (huW (ιVW z) trivial) hdiffW).1
  have hβW_sh : GW.sharp (ιVW z) βW_cov = uW (ιVW z) - v_W (ιVW z) :=
    (GW.timelikeSharpEquiv_symm_spacelike (huW (ιVW z) trivial) hdiffW).2
  let βW : RoughForm I W ℝ 1 := fun y ↦
    if hy : y = ιVW z then hy ▸ ofCovectorAt βW_cov else 0
  have hβW_at : βW (ιVW z) = ofCovectorAt βW_cov := dite_eq_left rfl
  have hβW_cov_eq : covectorAt βW (ιVW z) = βW_cov := by
    ext w; rw [covectorAt_apply, hβW_at, ofCovectorAt_apply, Matrix.cons_val_zero]
  have hBW_boost := BW.milne_boost_law (U := V_set) (v := uW) (v' := v_W) (β := βW)
    (x := ιVW z) hV_open (hVV z) (fun y _ ↦ huW y trivial) hv_W huWs.contMDiffOn hv_Ws
    (by rw [← covectorAt_apply, hβW_cov_eq]; exact hβW_u)
    (by rw [hβW_cov_eq]; exact hβW_sh)
  have hBW_u_congr : BW.rep V_set uW (ιVW z) = BW.rep univ uW (ιVW z) :=
    BW.rep_congr_at hV_open isOpen_univ (hVV z) trivial (fun y _ ↦ huW y trivial) huW
      huWs.contMDiffOn huWs.contMDiffOn rfl
  let βV_cov : TangentSpace I z →L[ℝ] ℝ := βW_cov ∘L t.toContinuousLinearMap
  let βV : RoughForm I V ℝ 1 := fun y ↦
    if hy : y = z then hy ▸ ofCovectorAt βV_cov else 0
  have hβV_at : βV z = ofCovectorAt βV_cov := dite_eq_left rfl
  have hβV_cov_eq : covectorAt βV z = βV_cov := by
    ext w; rw [covectorAt_apply, hβV_at, ofCovectorAt_apply, Matrix.cons_val_zero]
  have hβV_u : βV z ![uV z] = 0 := by
    rw [← covectorAt_apply, hβV_cov_eq]
    change βW_cov (t (uV z)) = 0
    rw [ht_u, hβW_u]
  have hβV_sh : GV.sharp z (covectorAt βV z) = uV z - vV z := by
    apply t.injective
    rw [hβV_cov_eq, hsharp_t βW_cov, hβW_sh, map_sub, ht_u, ht_v]
  have hBV_boost := BV.milne_boost_law (U := univ) (v := uV) (v' := vV) (β := βV) (x := z)
    isOpen_univ trivial huV hvV huVs.contMDiffOn hvVs.contMDiffOn hβV_u hβV_sh
  have hBV_u : BV.rep univ uV = αV := bargmannFormOfFormTop'_rep GV uV huV huVs αV hαV_sm
  rw [hBV_boost, hBV_u, TauCeti.mpullback_apply]
  have hfin : (fun i ↦ mfderiv I I ιVW z (![A 0] i)) = ![t (A 0)] := by
    ext i; fin_cases i; exact ht_eq (A 0)
  rw [hfin, hBW_boost, hBW_u_congr]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have hαV_eq : αV z ![A 0] = BW.rep univ uW (ιVW z) ![t (A 0)] := by
    dsimp only [αV]
    rw [TauCeti.mpullback_apply, hfin]
  have hβ_eq : βV z ![A 0] = βW (ιVW z) ![t (A 0)] := by
    rw [← covectorAt_apply, hβV_cov_eq, ← covectorAt_apply, hβW_cov_eq]; rfl
  have hmet_eq : GV.spaceMetric z (covectorAt βV z) (covectorAt βV z) =
      GW.spaceMetric (ιVW z) (covectorAt βW (ιVW z)) (covectorAt βW (ιVW z)) := by
    rw [hβV_cov_eq, hβW_cov_eq, hspace_t]
  rw [hαV_eq, hβ_eq, hmet_eq, hτ_t]

/-- **Corollary 4 (`\label{thm:boost_NC_form_zero}`, lines 1022–1039)**:
let `(M, τ, h)` be a boundaryless smooth Galilei manifold and `cov` a Newtonian connection on it
(which automatically implies absolute time `dτ = 0`). Then locally around every point `x₀ ∈ M`
there exist an open neighborhood `V` of `x₀` and a smooth unit timelike vector field `vV` on `V`
such that the Newton--Coriolis two-form of `cov|_V` with respect to `vV` vanishes. -/
theorem thm_boost_NC_form_zero [BoundarylessManifold I M] {n : ℕ}
    {G : GalileiManifold I M ⊤ n}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hnewt : IsNewtonianConnection G cov) (x₀ : M) :
    ∃ (V : TopologicalSpace.Opens M) (vV : ∀ z : V, TangentSpace I z)
      (hvV : (G.pullbackOpen V).IsUnitTimelike vV) (hvVs : CMDiff ∞ (T% vV)),
      x₀ ∈ V ∧
      newtonCoriolisForm (G.pullbackOpen V) hvV hvVs (pullbackOpenCovariantDerivative cov V) =
        0 := by
  obtain ⟨W, BW, uW, huW, huWs, hx₀W, _hconnW, _hTW, hmW⟩ :=
    isNewtonianConnection_iff_exists_open_extendedTorsion_eq_zero.mp hnewt x₀
  have : BoundarylessManifold I W := boundarylessManifold_opens W
  have hGW_abs : (G.pullbackOpen W).HasAbsoluteTime :=
    G.hasAbsoluteTime_pullbackOpen W hnewt.hasAbsoluteTime
  have hGW_tt : (G.pullbackOpen W).IsTwistlessTorsional :=
    GalileiManifold.IsTwistlessTorsional.of_hasAbsoluteTime (G.pullbackOpen W) hGW_abs
  obtain ⟨V_set, v_W, hV_open, hx₀V_W, hv_W_ofLe, hv_Ws, hclosed_W⟩ :=
    thm_Bargmann_gauge_v_0_typeI_closed (r := (⊤ : ℕ∞)) hGW_tt BW (le_top : (3 : ℕ∞) ≤ ⊤)
      ⟨x₀, hx₀W⟩
  have hv_W : (G.pullbackOpen W).IsUnitTimelikeOn v_W V_set :=
    (GalileiManifold.isUnitTimelikeOn_ofLe _ _ _ _ _).mp hv_W_ofLe
  have hv_Ws' : ContMDiffOn I I.tangent ∞ (fun y : W ↦ (v_W y : TangentBundle I W)) V_set :=
    hv_Ws
  let V : TopologicalSpace.Opens M :=
    ⟨Subtype.val '' V_set, W.isOpen.isOpenEmbedding_subtypeVal.isOpenMap V_set hV_open⟩
  have hx₀V : x₀ ∈ V := ⟨⟨x₀, hx₀W⟩, hx₀V_W, rfl⟩
  have hVW : V ≤ W := by rintro _ ⟨y, _, rfl⟩; exact y.2
  let ιVW := TopologicalSpace.Opens.inclusion hVW
  have hVV : ∀ z : V, ιVW z ∈ V_set := fun z ↦ by
    obtain ⟨y, hyV, hyz⟩ := z.2
    have hy_eq : y = ιVW z := Subtype.ext hyz
    rw [← hy_eq]; exact hyV
  let GV := G.pullbackOpen V
  let covV := pullbackOpenCovariantDerivative cov V
  let uV : ∀ z : V, TangentSpace I z := fun z ↦
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) z).symm
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (ιVW z) (uW (ιVW z)))
  let vV : ∀ z : V, TangentSpace I z := fun z ↦
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) z).symm
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (ιVW z) (v_W (ιVW z)))
  have huV : GV.IsUnitTimelike uV := fun z _ ↦ by
    have h1 := huW (ιVW z) trivial
    rw [GalileiManifold.pullbackOpen_clockForm, TauCeti.mpullback_apply] at h1 ⊢
    convert h1 using 2; ext i; fin_cases i
    simp only [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, uV]
    exact ContinuousLinearEquiv.apply_symm_apply _ _
  have hvV : GV.IsUnitTimelike vV := fun z _ ↦ by
    have h1 := hv_W (ιVW z) (hVV z)
    rw [GalileiManifold.pullbackOpen_clockForm, TauCeti.mpullback_apply] at h1 ⊢
    convert h1 using 2; ext i; fin_cases i
    simp only [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, vV]
    exact ContinuousLinearEquiv.apply_symm_apply _ _
  have huVs : CMDiff ∞ (T% uV) :=
    contMDiff_pullbackInclusionVectorField hVW isOpen_univ (fun _ ↦ trivial) huWs.contMDiffOn
  have hvVs : CMDiff ∞ (T% vV) :=
    contMDiff_pullbackInclusionVectorField hVW hV_open hVV hv_Ws'
  let αV : RoughForm I V ℝ 1 := TauCeti.mpullback I I ιVW (BW.rep univ uW)
  have hαV_sm : IsSmoothForm I ∞ αV := by
    have hrep_sm : IsSmoothForm I ∞ (BW.rep univ uW) :=
      (isSmoothForm_def ∞ _).mpr
        (contMDiffOn_univ.mp (BW.rep_smooth isOpen_univ huW huWs.contMDiffOn))
    exact (isSmoothForm_def ∞ αV).mpr fun z ↦
      ((isSmoothForm_def ∞ _).mp hrep_sm).contMDiffAt.mpullback_form
        ((contMDiff_inclusion hVW).contMDiffAt (x := z)) le_top
  let BV : BargmannForm (r := ⊤) GV := bargmannFormOfFormTop' GV uV huV huVs αV hαV_sm
  have hBV_u : BV.rep univ uV = αV := bargmannFormOfFormTop'_rep GV uV huV huVs αV hαV_sm
  have hBV_v : BV.rep univ vV = TauCeti.mpullback I I ιVW (BW.rep V_set v_W) :=
    mpullback_inclusion_bargmann_rep hVW BW huW huWs hV_open hVV hv_W hv_Ws'
  have hdBV_v : mextDeriv (BV.rep univ vV) = 0 := by
    rw [hBV_v, ← TauCeti.mpullback_inclusion_mextDeriv hVW (BW.rep V_set v_W)]
    ext z A
    rw [TauCeti.mpullback_inclusion_apply]
    have hev : ∀ᶠ y in 𝓝 (ιVW z),
        (BW.ofLe (three_le_reg_arith (le_top : (3 : ℕ∞) ≤ ⊤)).1
          (three_le_reg_arith (le_top : (3 : ℕ∞) ≤ ⊤)).2.1).rep V_set v_W y =
        BW.rep V_set v_W y := by
      filter_upwards [hV_open.mem_nhds (hVV z)] with y hy
      exact BargmannForm.ofLe_rep_eq BW (three_le_reg_arith (le_top : (3 : ℕ∞) ≤ ⊤)).1
        (three_le_reg_arith (le_top : (3 : ℕ∞) ≤ ⊤)).2.1 hV_open hv_W hv_Ws' hy
    have hcl := hclosed_W (ιVW z) (hVV z)
    rw [mextDeriv_congr_of_eventuallyEq hev] at hcl
    rw [hcl]; rfl
  have hu_eq (z : V) :
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) z (uV z) =
        TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (ιVW z) (uW (ιVW z)) := by
    dsimp only [uV]
    exact ContinuousLinearEquiv.apply_symm_apply _ _
  have hΩ_pull : newtonCoriolisForm GV huV huVs covV =
      TauCeti.mpullback I I ιVW
        (newtonCoriolisForm (G.pullbackOpen W) huW huWs (pullbackOpenCovariantDerivative cov W)) :=
    newtonCoriolisForm_pullbackInclusion G cov hVW huV huVs huW huWs hu_eq
  have hmV_u : massTorsion GV BV huV huVs covV = 0 := by
    rw [massTorsion_def, hBV_u, hΩ_pull]
    dsimp only [αV]
    rw [← TauCeti.mpullback_inclusion_mextDeriv hVW (BW.rep univ uW)]
    ext z A
    have h1 : (TauCeti.mpullback I I ιVW (mextDeriv (BW.rep univ uW)) +
        TauCeti.mpullback I I ιVW
          (newtonCoriolisForm (G.pullbackOpen W) huW huWs
            (pullbackOpenCovariantDerivative cov W))) z A =
        (mextDeriv (BW.rep univ uW) (ιVW z)) (fun i ↦ mfderiv I I ιVW z (A i)) +
        (newtonCoriolisForm (G.pullbackOpen W) huW huWs
          (pullbackOpenCovariantDerivative cov W) (ιVW z)) (fun i ↦ mfderiv I I ιVW z (A i)) := by
      simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, TauCeti.mpullback_apply]
    rw [h1]
    have h0 := congrArg (fun φ : RoughForm I W ℝ 2 ↦ φ (ιVW z)
      (fun i ↦ mfderiv I I ιVW z (A i))) hmW
    simpa only [massTorsion_apply, Pi.zero_apply, ContinuousAlternatingMap.coe_zero] using h0
  have hnewtV : IsNewtonianConnection GV covV := isNewtonianConnection_pullbackOpen hnewt V
  have hmV_v : massTorsion GV BV hvV hvVs covV = 0 := by
    rw [massTorsion_eq_of_torsion_eq_zero GV BV huV huVs hvV hvVs hnewtV.isGalilei
      hnewtV.torsion_eq_zero, hmV_u]
  refine ⟨V, vV, hvV, hvVs, hx₀V, ?_⟩
  rw [massTorsion_def, hdBV_v, zero_add] at hmV_v
  exact hmV_v

end Corollary4

section AbsoluteTimeCondition

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- **Equation 4.9**: the absolute-time condition `dτ = 0` expressed
directly in terms of the space metric `h` and unit timelike vector field `v` via the inverse of
the cometric `γ = h + v ⊗ v`: `d((γ⁻¹)(v, ·)) = 0` (in coordinates,
`∂_{[μ} ((γ⁻¹)_{ν]ρ} v^ρ) = 0`). -/
def IsAbsoluteTimeSpaceMetric
    (h : ContravariantTwoTensor I M) (v : ∀ x : M, TangentSpace I x) : Prop :=
  mextDeriv (cometricFlat (cometricAdd h (rankOneTensor v)) v) = 0

theorem isAbsoluteTimeSpaceMetric_iff
    (h : ContravariantTwoTensor I M) (v : ∀ x : M, TangentSpace I x) :
    IsAbsoluteTimeSpaceMetric (I := I) h v ↔
      mextDeriv (cometricFlat (cometricAdd h (rankOneTensor v)) v) = 0 :=
  Iff.rfl

/-- On any Galilei manifold `(M, τ, h)` with unit timelike vector field `v`, absolute time
(`dτ = 0`) is equivalent to Equation (4.9) (`IsAbsoluteTimeSpaceMetric h v`). -/
theorem hasAbsoluteTime_iff_isAbsoluteTimeSpaceMetric [IsManifold I 2 M] {r : ℕ∞} {n : ℕ}
    (G : GalileiManifold I M r n) {v : ∀ x : M, TangentSpace I x}
    (hv : G.IsUnitTimelike v) :
    G.HasAbsoluteTime ↔ IsAbsoluteTimeSpaceMetric (I := I) G.spaceMetric v := by
  have hflat : cometricFlat (cometricAdd G.spaceMetric (rankOneTensor v)) v = G.clockForm := by
    funext x
    rw [← ofCovectorAt_covectorAt G.clockForm x,
      ← ofCovectorAt_covectorAt (cometricFlat (cometricAdd G.spaceMetric (rankOneTensor v)) v) x]
    congr 1; symm
    refine cometricFlat_unique (isRiemannianCometric_cometricOfSpaceMetric G hv) v trivial
      fun β ↦ ?_
    simp [G.spaceMetric_clockForm x β, covectorAt_apply, hv x trivial]
  rw [G.hasAbsoluteTime_iff, isAbsoluteTimeSpaceMetric_iff, hflat]

end AbsoluteTimeCondition

section Theorem5

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

/-- **Theorem 5 forward (`\label{thm:param_ATNC}`, lines 1070–1081)**:
given an `(n + 1)`-dimensional Hausdorff smooth manifold `M` (`1 ≤ n`), a smooth symmetric
positive-semidefinite contravariant `2`-tensor `h` of rank `n`, and a smooth vector field `v` such
that (i) `γ = h + v ⊗ v` is a Riemannian cometric and (ii) Eq. (4.9) (`IsAbsoluteTimeSpaceMetric`)
holds, the unique `1`-form `τ` solving Eq. (4.1) equips `(M, τ, h)` with a Galilei manifold
structure with absolute time (`dτ = 0`) and unit timelike `v`, and there exists a unique smooth
Newtonian connection `cov` on `(M, τ, h)` whose torsion and Newton--Coriolis form with respect to
`v` both vanish (`T = 0`, `Ω_v = 0`). -/
theorem thm_param_ATNC_forward {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) (hn : 1 ≤ n)
    {h : ContravariantTwoTensor I M} (hhs : IsContMDiffContravariantTwoTensor I ⊤ h)
    (hhsymm : ∀ x α β, h x α β = h x β α) (hhnonneg : ∀ x α, 0 ≤ h x α α)
    (hhrank : ∀ x, Module.finrank ℝ (LinearMap.range (sharpOfTensorₗ h x)) = n)
    {v : ∀ x : M, TangentSpace I x} (hvs : CMDiff ∞ (T% v))
    (hγ : IsRiemannianCometricOn (cometricAdd h (rankOneTensor v)) univ)
    (hat : IsAbsoluteTimeSpaceMetric (I := I) h v) :
    ∃ (G : GalileiManifold I M ⊤ n) (hv : G.IsUnitTimelike v)
      (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
      (_ : CovariantDerivative.ContMDiffCovariantDerivative cov ∞),
      G.clockForm = clockFormOfSpaceMetricTimelike h v ∧
      G.spaceMetric = h ∧
      G.HasAbsoluteTime ∧
      IsNewtonianConnection G cov ∧
      cov.torsion = 0 ∧
      newtonCoriolisForm G hv hvs cov = 0 ∧
      ∀ (cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)),
        IsGalileiConnection G cov' → cov'.torsion = 0 →
        newtonCoriolisForm G hv hvs cov' = 0 →
        ∀ ⦃Y : ∀ x : M, TangentSpace I x⦄ ⦃x : M⦄, MDiffAt (T% Y) x → cov' Y x = cov Y x := by
  let G := galileiManifoldOfSpaceMetricTimelike hdim hn (le_top : (2 : ℕ∞) ≤ ⊤)
    hhs hhsymm hhnonneg hhrank hvs hγ
  have hv : G.IsUnitTimelike v :=
    galileiManifoldOfSpaceMetricTimelike_isUnitTimelike hdim hn (le_top : (2 : ℕ∞) ≤ ⊤)
      hhs hhsymm hhnonneg hhrank hvs hγ
  have habs : G.HasAbsoluteTime := (hasAbsoluteTime_iff_isAbsoluteTimeSpaceMetric G hv).mpr hat
  have hzero_sm : IsSmoothForm I (⊤ : ℕ∞) (0 : RoughForm I M ℝ 2) :=
    (isSmoothForm_def (⊤ : ℕ∞) _).mpr (contMDiff_zeroSection ℝ _)
  obtain ⟨cov, hcd, hconn, hT, hΩ⟩ :=
    exists_torsionFree_isGalileiConnection_of_newtonCoriolisForm G habs hv hvs 0 hzero_sm
  let _ := hcd
  have hdΩ : mextDeriv (newtonCoriolisForm G hv hvs cov) = 0 := by
    rw [hΩ]; exact mextDeriv_zero
  have hnewt : IsNewtonianConnection G cov :=
    (isNewtonianConnection_iff_mextDeriv_newtonCoriolisForm_eq_zero hv hvs hconn hT).mpr hdΩ
  refine ⟨G, hv, cov, hcd, rfl, rfl, habs, hnewt, hT, hΩ,
    fun cov' hconn' hT' hΩ' ↦ eq_of_isGalileiConnection_of_torsion_eq_of_newtonCoriolisForm_eq
      hv hvs hconn' hconn (hT'.trans hT.symm) (hΩ'.trans hΩ.symm)⟩

/-- **Theorem 5 converse (`\label{thm:param_ATNC}`, lines 1083–1084)**:
locally around any point `x₀ ∈ M`, every boundaryless smooth Galilei manifold `(M, τ, h)` with
absolute time and a Newtonian connection `cov` is of the form of `thm_param_ATNC_forward`: on an
open neighborhood `W` of `x₀` there exists a smooth vector field `vW` such that
`hW + vW ⊗ vW` is a Riemannian cometric, Eq. (4.9) holds, `τ|_W` is recovered from `(hW, vW)` via
Eq. (4.1), and `cov|_W` is the unique torsion-free Galilei connection with `Ω_{vW} = 0`. -/
theorem thm_param_ATNC_converse [BoundarylessManifold I M] {n : ℕ}
    {G : GalileiManifold I M ⊤ n}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hnewt : IsNewtonianConnection G cov) (x₀ : M) :
    ∃ (W : TopologicalSpace.Opens M) (vW : ∀ x : W, TangentSpace I x)
      (hvWs : CMDiff ∞ (T% vW)),
      x₀ ∈ W ∧
      let GW := G.pullbackOpen W
      let hW := GW.spaceMetric
      let covW := pullbackOpenCovariantDerivative cov W
      IsRiemannianCometricOn (cometricAdd hW (rankOneTensor vW)) univ ∧
      IsAbsoluteTimeSpaceMetric (I := I) hW vW ∧
      GW.clockForm = clockFormOfSpaceMetricTimelike hW vW ∧
      GW.HasAbsoluteTime ∧
      ∃ (hvW : GW.IsUnitTimelike vW),
        IsNewtonianConnection GW covW ∧
        covW.torsion = 0 ∧
        newtonCoriolisForm GW hvW hvWs covW = 0 := by
  obtain ⟨W, vW, hvW, hvWs, hx₀W, hΩ0⟩ := thm_boost_NC_form_zero hnewt x₀
  let GW := G.pullbackOpen W
  let covW := pullbackOpenCovariantDerivative cov W
  have hnewtW : IsNewtonianConnection GW covW := isNewtonianConnection_pullbackOpen hnewt W
  have habsW : GW.HasAbsoluteTime := hnewtW.hasAbsoluteTime
  have hγ : IsRiemannianCometricOn (cometricAdd GW.spaceMetric (rankOneTensor vW)) univ := by
    have heq : cometricAdd GW.spaceMetric (rankOneTensor vW) = cometricOfSpaceMetric GW vW := by
      ext x α β; simp
    rw [heq]; exact isRiemannianCometric_cometricOfSpaceMetric GW hvW
  have hclock : GW.clockForm = clockFormOfSpaceMetricTimelike GW.spaceMetric vW := by
    funext x
    rw [← ofCovectorAt_covectorAt GW.clockForm x,
      ← ofCovectorAt_covectorAt (clockFormOfSpaceMetricTimelike GW.spaceMetric vW) x]
    congr 1
    exact cometricFlat_unique (isRiemannianCometric_cometricOfSpaceMetric GW hvW) vW trivial
      fun β ↦ by
        have hvWx : GW.clockForm x ![vW x] = 1 := hvW x trivial
        simp [GW.spaceMetric_clockForm x β, covectorAt_apply, hvWx]
  exact ⟨W, vW, hvWs, hx₀W, hγ, (hasAbsoluteTime_iff_isAbsoluteTimeSpaceMetric GW hvW).mp habsW,
    hclock, habsW, hvW, hnewtW, hnewtW.torsion_eq_zero, hΩ0⟩

end Theorem5

section Theorem6

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

/-- **Theorem 6 forward (unlabelled Theorem in Subsection 4.3, lines 1090–1101)**:
on an open submanifold `U : TopologicalSpace.Opens M` carrying a smooth Riemannian cometric `γ`
and a nowhere-vanishing closed smooth `1`-form `τ` with `γ(τ, τ) = 1` on `U`, setting
`v := γ^♯(τ)` and `h := γ - v ⊗ v` (Eq. 4.4) equips `U` with a smooth Galilei manifold structure
`(U, τ, h)` with absolute time (`dτ = 0`), unit timelike `v`, and a unique smooth Newtonian
connection `covU` whose torsion and Newton--Coriolis form with respect to `v` vanish (`Ω = 0`). -/
theorem thm_param_ATNC_Sigma_forward {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) (hn : 1 ≤ n)
    (U : TopologicalSpace.Opens M)
    {γ : ContravariantTwoTensor I M}
    (hγs : IsContMDiffContravariantTwoTensor I ⊤ γ)
    (hγr : IsRiemannianCometricOn γ U)
    {τ : RoughForm I M ℝ 1}
    (hτs : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (τ y)) U)
    (hτne : ∀ y ∈ U, τ y ≠ 0)
    (hτnorm : ∀ y ∈ U, γ y (covectorAt τ y) (covectorAt τ y) = 1)
    (hτclosed : ∀ y ∈ U, mextDeriv τ y = 0) :
    let τU : RoughForm I U ℝ 1 := TauCeti.mpullback I I (Subtype.val : U → M) τ
    let γU : ContravariantTwoTensor I U := pullbackOpenCometric U γ
    let vU : ∀ x : U, TangentSpace I x := fun x ↦ sharpOfTensor γU x (covectorAt τU x)
    let hU : ContravariantTwoTensor I U := cometricSub γU (rankOneTensor vU)
    ∃ (GU : GalileiManifold I U ⊤ n) (hvU : GU.IsUnitTimelike vU) (hvUs : CMDiff ∞ (T% vU))
      (covU : CovariantDerivative I E (fun x : U ↦ TangentSpace I x))
      (_ : CovariantDerivative.ContMDiffCovariantDerivative covU ∞),
      GU.clockForm = τU ∧
      GU.spaceMetric = hU ∧
      GU.HasAbsoluteTime ∧
      IsNewtonianConnection GU covU ∧
      covU.torsion = 0 ∧
      newtonCoriolisForm GU hvU hvUs covU = 0 ∧
      ∀ (cov' : CovariantDerivative I E (fun x : U ↦ TangentSpace I x)),
        IsGalileiConnection GU cov' → cov'.torsion = 0 →
        newtonCoriolisForm GU hvU hvUs cov' = 0 →
        ∀ ⦃Y : ∀ x : U, TangentSpace I x⦄ ⦃x : U⦄, MDiffAt (T% Y) x → cov' Y x = covU Y x := by
  intro τU γU vU hU
  have hτtt : ∀ y ∈ U, (τ.wedge (mextDeriv τ)) y = 0 := fun y hy ↦ by
    ext A
    simp [RoughForm.wedge_def, RoughForm.wedgeWith_apply', hτclosed y hy]
  obtain ⟨GU, _BU, hclock, hspace, hvU, _htt, _hrep0⟩ :=
    thm_param_TTNC_Sigma_forward (r := (⊤ : ℕ∞)) hdim hn le_top U hγs hγr hτs hτne hτnorm hτtt
  have habsU : GU.HasAbsoluteTime := by
    rw [GU.hasAbsoluteTime_iff, hclock]
    ext x A
    have hτ1 : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (τ y)) x.1 :=
      (hτs.contMDiffAt (U.isOpen.mem_nhds x.2)).of_le (by simp)
    have hd := mpullback_mextDeriv_at (contMDiff_subtype_val.contMDiffAt (x := x)) hτ1
    have hval := congrArg (fun φ : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ ↦ φ A) hd.symm
    rw [hval, TauCeti.mpullback_apply, hτclosed x.1 x.2]; rfl
  have hvUs : CMDiff ∞ (T% vU) := by
    have hτUs_sm : IsSmoothForm I (⊤ : ℕ∞) τU := by
      dsimp only [τU]; rw [← hclock]; exact GU.clockForm_smooth
    have hτUs : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
        (fun x : U ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) x (τU x)) univ :=
      ((isSmoothForm_def (⊤ : ℕ∞) τU).mp hτUs_sm).contMDiffOn
    have hγUs : IsContMDiffContravariantTwoTensor I ⊤ γU := by
      intro α β hα hβ x₀ _
      let sec : M → U := by
        classical exact fun y ↦ if hy : y ∈ (U : Set M) then ⟨y, hy⟩ else x₀
      have hsec_at : ∀ y ∈ (U : Set M), ContMDiffAt I I ⊤ sec y := by
        intro y hy
        have hyeq : Subtype.val ∘ sec =ᶠ[𝓝 y] id := by
          filter_upwards [U.isOpen.mem_nhds hy] with z hz
          exact congrArg Subtype.val (dite_eq_left hz)
        have hcont : ContinuousAt sec y :=
          (U.isOpen.isOpenEmbedding_subtypeVal.isEmbedding.continuousAt_iff).mpr
            (continuousAt_id.congr_of_eventuallyEq hyeq)
        rw [contMDiffAt_iff]
        have hsec_y : sec y = ⟨y, hy⟩ := dite_eq_left hy
        refine ⟨hcont, contDiffWithinAt_id.congr_of_eventuallyEq ?_ (by
          simp [hsec_y, TopologicalSpace.Opens.chartAt_eq])⟩
        have hmem1 : (extChartAt I y).symm ⁻¹' (U : Set M) ∈ 𝓝[range I] extChartAt I y y :=
          (continuousAt_extChartAt_symm y).continuousWithinAt.preimage_mem_nhdsWithin
            (by rw [extChartAt_to_inv]; exact U.isOpen.mem_nhds hy)
        filter_upwards [hmem1, extChartAt_target_mem_nhdsWithin y, self_mem_nhdsWithin] with
          z hzU hzT _
        have hsecz : sec ((extChartAt I y).symm z) = ⟨(extChartAt I y).symm z, hzU⟩ :=
          dite_eq_left hzU
        dsimp only [writtenInExtChartAt, Function.comp_apply]
        rw [hsec_y, hsecz]
        simp only [extChartAt, OpenPartialHomeomorph.extend_coe,
          OpenPartialHomeomorph.extend_coe_symm, TopologicalSpace.Opens.chartAt_eq, id_eq]
        exact (extChartAt I y).right_inv hzT
      have hsec_on : ContMDiffOn I I ⊤ sec (U : Set M) :=
        fun y hy ↦ (hsec_at y hy).contMDiffWithinAt
      have hmf_sec : ∀ (y : M) (hy : y ∈ (U : Set M)),
          mfderiv I I sec y =
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I)
              ⟨y, hy⟩).symm.toContinuousLinearMap := by
        intro y hy
        have hyeq : Subtype.val ∘ sec =ᶠ[𝓝 y] id := by
          filter_upwards [U.isOpen.mem_nhds hy] with z hz
          exact congrArg Subtype.val (dite_eq_left hz)
        have hsec_y : sec y = ⟨y, hy⟩ := dite_eq_left hy
        have hy_val : (Subtype.val ∘ sec) y = y := congrArg Subtype.val hsec_y
        have hsub_md : MDifferentiableAt I I (Subtype.val : U → M) (sec y) := by
          rw [hsec_y]
          exact ((contMDiff_subtype_val (I := I) (U := U)).contMDiffAt
            (x := ⟨y, hy⟩)).mdifferentiableAt one_ne_zero
        have hcomp := mfderiv_comp y hsub_md ((hsec_at y hy).mdifferentiableAt (by simp))
        rw [hsec_y, hyeq.mfderiv_eq, mfderiv_id, TauCeti.Manifold.mfderiv_subtype_val] at hcomp
        generalize (Subtype.val ∘ sec) y = y' at hy_val hcomp
        subst y'; ext w
        exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨y, hy⟩).eq_symm_apply.mpr
          (DFunLike.congr_fun hcomp w).symm
      let liftForm (φ : RoughForm I U ℝ 1) : RoughForm I M ℝ 1 :=
        TauCeti.mpullbackWithin I I sec (U : Set M) φ
      have hlift_cov (φ : RoughForm I U ℝ 1) (y : U) :
          covectorAt (liftForm φ) y.1 =
            covectorAt φ y ∘L
              (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).symm.toContinuousLinearMap := by
        ext w; dsimp only [liftForm]
        rw [ContinuousLinearMap.comp_apply, covectorAt_apply, TauCeti.mpullbackWithin_apply,
          mfderivWithin_of_isOpen U.isOpen y.2, covectorAt_apply]
        have hsec_y : sec y.1 = y := dite_eq_left y.2
        have hgoal (z : U) (hz : z = y) (T : TangentSpace I y.1 →L[ℝ] TangentSpace I z)
            (hT : T = (hz ▸
              (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).symm.toContinuousLinearMap :
                TangentSpace I y.1 →L[ℝ] TangentSpace I z)) :
            (φ z) (fun i ↦ T (![w] i)) =
              (φ y) ![(TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).symm w] := by
          subst z; rw [hT]; congr 1; ext i; fin_cases i; rfl
        refine hgoal (sec y.1) hsec_y (mfderiv I I sec y.1) ?_
        rw [hmf_sec y.1 y.2]; generalize sec y.1 = z at hsec_y ⊢; subst z; rfl
      have hpair := contMDiffAt_pair_local_forms hγs U.isOpen x₀.2
        (hα.mpullbackWithin_form hsec_on le_top (mapsTo_univ _ _) U.isOpen.uniqueMDiffOn)
        (hβ.mpullbackWithin_form hsec_on le_top (mapsTo_univ _ _) U.isOpen.uniqueMDiffOn)
      have hpt (y : U) : γU y (covectorAt α y) (covectorAt β y) =
          γ y.1 (covectorAt (liftForm α) y.1) (covectorAt (liftForm β) y.1) := by
        rw [hlift_cov α y, hlift_cov β y]; rfl
      have hc := (hpair.comp x₀ contMDiff_subtype_val.contMDiffAt).contMDiffWithinAt (s := univ)
      exact hc.congr_of_eventuallyEq (Eventually.of_forall hpt) (hpt x₀)
    exact contMDiffOn_univ.mp (contMDiffOn_sharpOfTensor isOpen_univ hγUs hτUs)
  have hzero_sm : IsSmoothForm I (⊤ : ℕ∞) (0 : RoughForm I U ℝ 2) :=
    (isSmoothForm_def (⊤ : ℕ∞) _).mpr (contMDiff_zeroSection ℝ _)
  obtain ⟨covU, hcdU, hconnU, hTU, hΩU⟩ :=
    exists_torsionFree_isGalileiConnection_of_newtonCoriolisForm GU habsU hvU hvUs 0 hzero_sm
  let _ := hcdU
  have hdΩU : mextDeriv (newtonCoriolisForm GU hvU hvUs covU) = 0 := by
    rw [hΩU]; exact mextDeriv_zero
  have hnewtU : IsNewtonianConnection GU covU :=
    (isNewtonianConnection_iff_mextDeriv_newtonCoriolisForm_eq_zero hvU hvUs hconnU hTU).mpr hdΩU
  exact ⟨GU, hvU, hvUs, covU, hcdU, hclock, hspace, habsU, hnewtU, hTU, hΩU,
    fun cov' hconn' hT' hΩ' ↦ eq_of_isGalileiConnection_of_torsion_eq_of_newtonCoriolisForm_eq
      hvU hvUs hconn' hconnU (hT'.trans hTU.symm) (hΩ'.trans hΩU.symm)⟩

/-- **Theorem 6 forward from an integrable distribution `Σ` and cometric `γ` (lines 1090–1101)**:
given a smooth integrable rank-`n` distribution `D` on an `(n + 1)`-dimensional manifold `M`, a
smooth Riemannian cometric `γ`, a coorientation `(x₀, u₀ ∉ D x₀)`, and closedness (`dτ = 0`) of
the unique local unit-conorm annihilating `1`-form `τ` (Eq. 4.3) on an open neighborhood `U` of
`x₀`, constructs on `U` the absolute-time Galilei manifold `(U, τ|_U, h_U)` with `v_U = γ_U^♯(τ_U)`,
`h_U = γ_U - v_U ⊗ v_U` (Eq. 4.4) and the unique smooth Newtonian connection with `T = 0`,
`Ω_{v_U} = 0`. -/
theorem thm_param_ATNC_Sigma_of_distribution {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) (hn : 1 ≤ n)
    {D : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hD : IsContMDiffDistribution I ∞ n D) (hDi : IsInvolutiveDistribution I D)
    {γ : ContravariantTwoTensor I M}
    (hγs : IsContMDiffContravariantTwoTensor I ⊤ γ)
    (hγr : IsRiemannianCometricOn γ univ)
    (x₀ : M) {u₀ : TangentSpace I x₀} (hu₀ : u₀ ∉ D x₀)
    (hclosed : ∀ (U : TopologicalSpace.Opens M) (τ : RoughForm I M ℝ 1),
      x₀ ∈ U →
      ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (τ y)) U →
      (∀ y ∈ U, τ.ker y = D y) →
      (∀ y ∈ U, γ y (covectorAt τ y) (covectorAt τ y) = 1) →
      0 < τ x₀ ![u₀] →
      ∀ y ∈ U, mextDeriv τ y = 0) :
    ∃ (U : TopologicalSpace.Opens M) (τ : RoughForm I M ℝ 1),
      x₀ ∈ U ∧ (∀ y ∈ U, τ.ker y = D y) ∧
      (∀ y ∈ U, γ y (covectorAt τ y) (covectorAt τ y) = 1) ∧
      (∀ y ∈ U, mextDeriv τ y = 0) ∧
      let τU : RoughForm I U ℝ 1 := TauCeti.mpullback I I (Subtype.val : U → M) τ
      let γU : ContravariantTwoTensor I U := pullbackOpenCometric U γ
      let vU : ∀ x : U, TangentSpace I x := fun x ↦ sharpOfTensor γU x (covectorAt τU x)
      let hU : ContravariantTwoTensor I U := cometricSub γU (rankOneTensor vU)
      ∃ (GU : GalileiManifold I U ⊤ n) (hvU : GU.IsUnitTimelike vU) (hvUs : CMDiff ∞ (T% vU))
        (covU : CovariantDerivative I E (fun x : U ↦ TangentSpace I x))
        (_ : CovariantDerivative.ContMDiffCovariantDerivative covU ∞),
        GU.clockForm = τU ∧ GU.spaceMetric = hU ∧ GU.HasAbsoluteTime ∧
        IsNewtonianConnection GU covU ∧ covU.torsion = 0 ∧
        newtonCoriolisForm GU hvU hvUs covU = 0 := by
  obtain ⟨U, τ, hx₀U, _hUconn, hτs, hτne, hτker, hτnorm, hτu₀, _hτtt, _huniq⟩ :=
    existsUnique_clockForm_of_integrableDistribution (r := (⊤ : ℕ∞)) hdim hD hDi hγs hγr hu₀
  have hτcl : ∀ y ∈ U, mextDeriv τ y = 0 := hclosed U τ hx₀U hτs hτker hτnorm hτu₀
  have hγrU : IsRiemannianCometricOn γ U :=
    ⟨fun x _ α β ↦ hγr.1 x trivial α β, fun x _ α ↦ hγr.2.1 x trivial α,
     fun x _ α hα ↦ hγr.2.2 x trivial α hα⟩
  obtain ⟨GU, hvU, hvUs, covU, hcdU, hclock, hspace, habsU, hnewtU, hTU, hΩU, _⟩ :=
    thm_param_ATNC_Sigma_forward hdim hn U hγs hγrU hτs hτne hτnorm hτcl
  exact ⟨U, τ, hx₀U, hτker, hτnorm, hτcl, GU, hvU, hvUs, covU, hcdU, hclock, hspace, habsU,
    hnewtU, hTU, hΩU⟩

/-- **Theorem 6 converse (unlabelled Theorem in Subsection 4.3, lines 1102–1104)**:
locally around any point `x₀ ∈ M`, every boundaryless smooth Galilei manifold `(M, τ, h)` with
absolute time and a Newtonian connection `cov` is of the form of `thm_param_ATNC_Sigma_forward`:
on an open neighborhood `W` of `x₀` with `ΣW := (G.pullbackOpen W).clockForm.ker` and
`γW := cometricOfSpaceMetric (G.pullbackOpen W) vW`, `ΣW` is a smooth involutive rank-`n`
distribution, `γW` is a smooth Riemannian cometric, `τ|_W` is closed with `ker τ|_W = ΣW` and
`γW(τ|_W, τ|_W) = 1`, `vW` and `h|_W` are recovered via Eq. (4.4), and `cov|_W` is the unique
torsion-free Galilei connection with `Ω_{vW} = 0`. -/
theorem thm_param_ATNC_Sigma_converse [BoundarylessManifold I M] {n : ℕ}
    {G : GalileiManifold I M ⊤ n}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hnewt : IsNewtonianConnection G cov) (x₀ : M) :
    ∃ (W : TopologicalSpace.Opens M) (vW : ∀ x : W, TangentSpace I x)
      (hvWs : CMDiff ∞ (T% vW)),
      x₀ ∈ W ∧
      let GW := G.pullbackOpen W
      let kerW := GW.clockForm.ker
      let γW := cometricOfSpaceMetric GW vW
      let covW := pullbackOpenCovariantDerivative cov W
      IsContMDiffDistribution I ∞ n kerW ∧
      IsInvolutiveDistribution I kerW ∧
      IsRiemannianCometricOn γW univ ∧
      IsContMDiffContravariantTwoTensor I ⊤ γW ∧
      GW.HasAbsoluteTime ∧
      GW.clockForm.ker = kerW ∧
      (∀ x : W, γW x (covectorAt GW.clockForm x) (covectorAt GW.clockForm x) = 1) ∧
      (∀ x : W, vW x = sharpOfTensor γW x (covectorAt GW.clockForm x)) ∧
      GW.spaceMetric = cometricSub γW (rankOneTensor vW) ∧
      ∃ (hvW : GW.IsUnitTimelike vW),
        IsNewtonianConnection GW covW ∧
        covW.torsion = 0 ∧
        newtonCoriolisForm GW hvW hvWs covW = 0 := by
  obtain ⟨W, vW, hvWs, hx₀W, _hγ, _hat, _hclock, habsW, hvW, hnewtW, hTW, hΩ0⟩ :=
    thm_param_ATNC_converse hnewt x₀
  let GW := G.pullbackOpen W
  let kerW := GW.clockForm.ker
  let γW := cometricOfSpaceMetric GW vW
  have hGW_tt : GW.IsTwistlessTorsional :=
    GalileiManifold.IsTwistlessTorsional.of_hasAbsoluteTime GW habsW
  have hγW_eq : γW = cometricAdd GW.spaceMetric (rankOneTensor vW) := by
    ext x α β; simp [γW]
  have hγW_sm : IsContMDiffContravariantTwoTensor I ⊤ γW := by
    rw [hγW_eq]
    exact isContMDiffOn_cometricAdd GW.spaceMetric_smooth
      (isContMDiffOn_rankOneTensor isOpen_univ hvWs.contMDiffOn)
  refine ⟨W, vW, hvWs, hx₀W,
    GW.isContMDiffDistribution_ker (le_top : (1 : ℕ∞) ≤ ⊤) le_rfl,
    GW.isInvolutiveDistribution_ker hGW_tt,
    isRiemannianCometric_cometricOfSpaceMetric GW hvW,
    hγW_sm, habsW, rfl, fun x ↦ ?_, fun x ↦ ?_, ?_, hvW, hnewtW, hTW, hΩ0⟩
  · rw [cometricOfSpaceMetric_apply, GW.spaceMetric_clockForm, zero_add, covectorAt_apply,
      hvW x trivial, mul_one]
  · exact sharpOfTensor_ext fun β ↦ by
      rw [apply_sharpOfTensor, cometricOfSpaceMetric_apply, GW.spaceMetric_clockForm, zero_add,
        covectorAt_apply, hvW x trivial, one_mul]
  · ext x α β
    simp [cometricSub_apply, cometricOfSpaceMetric_apply, rankOneTensor_apply]

end Theorem6

section NonVacuityInstantiation

/-- Non-vacuity instantiation of Corollary 4 (`thm_boost_NC_form_zero`) on the non-flat Newtonian
gravity connection `newtonianGravityConnection hn` (`1 ≤ n`, curvature
`R(∂_1, ∂_t) ∂_t = ∂_1 ≠ 0`): around `0 : GalileiModelSpacetime n`, there exists an open
neighborhood `V` and a smooth unit timelike vector field `vV` whose Newton--Coriolis two-form
vanishes. -/
theorem newtonianGravityConnection_exists_zero_newtonCoriolisForm {n : ℕ} (hn : 1 ≤ n) :
    ∃ (V : TopologicalSpace.Opens (GalileiModelSpacetime n))
      (vV : ∀ z : V, TangentSpace 𝓘(ℝ, GalileiModelSpacetime n) z)
      (hvV : ((flatGalileiManifold hn).pullbackOpen V).IsUnitTimelike vV)
      (hvVs : ContMDiff 𝓘(ℝ, GalileiModelSpacetime n)
        𝓘(ℝ, GalileiModelSpacetime n).tangent ∞
        (fun z : V ↦ (vV z : TangentBundle 𝓘(ℝ, GalileiModelSpacetime n) V))),
      (0 : GalileiModelSpacetime n) ∈ V ∧
      newtonCoriolisForm ((flatGalileiManifold hn).pullbackOpen V) hvV hvVs
        (pullbackOpenCovariantDerivative (newtonianGravityConnection hn) V) = 0 :=
  thm_boost_NC_form_zero (isNewtonianConnection_newtonianGravityConnection hn) 0

end NonVacuityInstantiation

end Papers.arxiv_2402_05105
