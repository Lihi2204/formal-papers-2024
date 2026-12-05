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

public import Papers.arxiv_2402_05105.NewtonCoriolis
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor

import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Newtonian Connections, Curvature Symmetry, and Closed Newton--Coriolis Form

This module formalizes the curvature-symmetry and closedness characterization of Newtonian
connections from Subsection 4.2 (`\label{sec:comp_conn}`, lines 967–975) of von Blanckenburg and
Schwartz (`arXiv:2402.05105v1`) under standard Lean axioms:

1. **Newtonian connections (`IsNewtonianConnection`)**: torsion-free Galilei connections satisfying
   the Trautman curvature symmetry `R^μ_ρ{}^ν_σ = R^ν_σ{}^μ_ρ` (`α (R(h^♯ β, u) z) =
   β (R(h^♯ α, z) u)`), necessarily on a Galilei manifold with absolute time.
2. **Curvature identities**: `τ(R(u, w) z) = 0`, skew-adjointness on `ker τ`, and the first
   Bianchi pair-swap identity `h_♭(R(a, b) c, d) = h_♭(R(c, d) a, b)` for `a, b, c, d ∈ ker τ`.
3. **Closedness of the Newton--Coriolis two-form**: computes `dΩ` in terms of `R(·, ·)v`
   (`mextDeriv_newtonCoriolisForm_apply`) and proves `IsNewtonianConnection G cov ↔ dΩ_v = 0`
   (`isNewtonianConnection_iff_mextDeriv_newtonCoriolisForm_eq_zero`).
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti VectorField
open scoped ContDiff Manifold Topology BigOperators

namespace Papers.arxiv_2402_05105

section NewtonianHelpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

private lemma contMDiffAt_of_trivial_sec {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun y : M ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y (f y)) x) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x := by
  rw [contMDiffAt_section_iff] at hf
  simpa [Bundle.Trivial.eq_trivialization M ℝ (trivializationAt ℝ (Trivial M ℝ) x)] using hf

private lemma mvfderiv_add_at {f g : M → ℝ} {x : M}
    (hf : MDiffAt f x) (hg : MDiffAt g x) (u : TangentSpace I x) :
    mvfderiv I (f + g) x u = mvfderiv I f x u + mvfderiv I g x u := by
  have h := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L u) (mvfderiv_add hf hg)
  simpa only [add_apply] using h

private lemma mvfderiv_sub_at {f g : M → ℝ} {x : M}
    (hf : MDiffAt f x) (hg : MDiffAt g x) (u : TangentSpace I x) :
    mvfderiv I (f - g) x u = mvfderiv I f x u - mvfderiv I g x u := by
  have h := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L u) (mvfderiv_sub hf hg)
  simpa only [sub_apply] using h

private lemma mvfderiv_mul_at {f g : M → ℝ} {x : M}
    (hf : MDiffAt f x) (hg : MDiffAt g x) (u : TangentSpace I x) :
    mvfderiv I (f * g) x u = f x * mvfderiv I g x u + mvfderiv I f x u * g x := by
  have h := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L u) (mvfderiv_mul hf hg)
  simpa only [add_apply, smul_apply, smul_eq_mul, mul_comm (g x)] using h

private lemma eval_oneForm_cmdiff [IsManifold I ∞ M] (α : RoughForm I M ℝ 1)
    (hα : IsSmoothForm I (⊤ : ℕ∞) α) {Y : ∀ y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y ↦ α y ![Y y]) := by
  simpa only [covectorAt_apply] using contMDiffOn_univ.mp (contMDiffOn_eval_oneForm (r := ⊤)
    isOpen_univ (((isSmoothForm_def (⊤ : ℕ∞) _).mp hα).contMDiffOn) hY.contMDiffOn)

end NewtonianHelpers

section NewtonianConnectionDef

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

/-- A **Newtonian connection** on a Galilei manifold `(M, τ, h)` (Section 4.2, lines 967–972):
a smooth torsion-free Galilei connection satisfying the curvature symmetry
`R^μ_ρ{}^ν_σ = R^ν_σ{}^μ_ρ` (`α (R(h^♯ β, u) z) = β (R(h^♯ α, z) u)`). -/
structure IsNewtonianConnection {n : ℕ} (G : GalileiManifold I M ⊤ n)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] : Prop where
  /-- Compatibility with `τ` and `h`. -/
  isGalilei : IsGalileiConnection G cov
  /-- Vanishing torsion `T = 0`. -/
  torsion_eq_zero : cov.torsion = 0
  /-- Curvature symmetry `R^μ_ρ{}^ν_σ = R^ν_σ{}^μ_ρ` with third index raised by `h`. -/
  curvature_symm : ∀ (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) (z u : TangentSpace I x),
    α (cov.curvatureTensor x (G.sharp x β) u z) =
      β (cov.curvatureTensor x (G.sharp x α) z u)

theorem isNewtonianConnection_iff {n : ℕ} (G : GalileiManifold I M ⊤ n)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] :
    IsNewtonianConnection G cov ↔
      IsGalileiConnection G cov ∧ cov.torsion = 0 ∧
        ∀ (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) (z u : TangentSpace I x),
          α (cov.curvatureTensor x (G.sharp x β) u z) =
            β (cov.curvatureTensor x (G.sharp x α) z u) :=
  ⟨fun h ↦ ⟨h.isGalilei, h.torsion_eq_zero, h.curvature_symm⟩,
   fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Every manifold admitting a Newtonian connection has absolute time (`dτ = 0`). -/
theorem IsNewtonianConnection.hasAbsoluteTime {n : ℕ} {G : GalileiManifold I M ⊤ n}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hnewt : IsNewtonianConnection G cov) : G.HasAbsoluteTime :=
  hnewt.isGalilei.hasAbsoluteTime_of_torsion_eq_zero hnewt.torsion_eq_zero

end NewtonianConnectionDef

section CurvatureAndClosedNewtonCoriolis

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] {n : ℕ}

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma cov_smooth_eval_mdiff {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {X Y : ∀ y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    MDiffAt (T% (fun y ↦ cov Y y (X y))) x :=
  (cov.contMDiff_apply hX hY x).mdifferentiableAt (by simp)

private lemma covariantSpaceMetric_eval_smooth (G : GalileiManifold I M ⊤ n)
    {v : ∀ y : M, TangentSpace I y} (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    {A B : ∀ y : M, TangentSpace I y} (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y ↦ covariantSpaceMetric G hv hvs y (A y) (B y)) := fun x ↦
  contMDiffAt_of_trivial_sec
    (((contMDiff_covariantSpaceMetric G hv hvs x).clm_bundle_apply (hA x)).clm_bundle_apply (hB x))

/-- For any smooth Galilei connection `cov`, `τ(R(u, w) z) = 0`. -/
theorem clockForm_curvatureTensor_eq_zero {G : GalileiManifold I M ⊤ n}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hconn : IsGalileiConnection G cov) (x : M) (u w z : TangentSpace I x) :
    G.clockForm x ![cov.curvatureTensor x u w z] = 0 := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨U, hU, hu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨W, hW, hw⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  obtain ⟨Z, hZ, hz⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ z
  rw [← hu, ← hw, ← hz, cov.curvatureTensor_apply x hU hW hZ, cov.curvatureOperator_apply]
  have h1 := covectorAt_apply G.clockForm x
    (cov (fun y ↦ cov Z y (W y)) x (U x) - cov (fun y ↦ cov Z y (U y)) x (W x) -
      cov Z x (mlieBracket I U W x))
  rw [map_sub, map_sub, covectorAt_apply, covectorAt_apply, covectorAt_apply] at h1
  rw [← hconn.clockForm_compat (cov_smooth_eval_mdiff hW hZ x) (U x),
    ← hconn.clockForm_compat (cov_smooth_eval_mdiff hU hZ x) (W x),
    ← hconn.clockForm_compat (hZ.mdifferentiable (by simp) x) (mlieBracket I U W x)] at h1
  let f : M → ℝ := fun y ↦ G.clockForm y ![Z y]
  have hf_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := eval_oneForm_cmdiff G.clockForm G.clockForm_smooth hZ
  have hcomm := mvfderiv_mlieBracket (hf_sm x) (by simp) (hU.mdifferentiable (by simp) x)
    (hW.mdifferentiable (by simp) x)
  have heqU : (fun y ↦ mvfderiv I f y (U y)) = fun y ↦ G.clockForm y ![cov Z y (U y)] :=
    funext fun y ↦ hconn.clockForm_compat (hZ.mdifferentiable (by simp) y) (U y)
  have heqW : (fun y ↦ mvfderiv I f y (W y)) = fun y ↦ G.clockForm y ![cov Z y (W y)] :=
    funext fun y ↦ hconn.clockForm_compat (hZ.mdifferentiable (by simp) y) (W y)
  rw [heqU, heqW] at hcomm
  linarith

/-- Pairing `h_♭` with `h^♯ α` evaluates `α` on `R(u, w) z` because `τ(R(u, w) z) = 0`. -/
theorem covariantSpaceMetric_curvatureTensor_sharp {G : GalileiManifold I M ⊤ n}
    {v : ∀ y : M, TangentSpace I y} (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hconn : IsGalileiConnection G cov) (x : M) (u w z : TangentSpace I x)
    (α : TangentSpace I x →L[ℝ] ℝ) :
    covariantSpaceMetric G hv hvs x (cov.curvatureTensor x u w z) (G.sharp x α) =
      α (cov.curvatureTensor x u w z) := by
  rw [covariantSpaceMetric_sharp, clockForm_curvatureTensor_eq_zero hconn, mul_zero, sub_zero]

/-- For any smooth Galilei connection `cov`, `R(u, w)` is skew-adjoint with respect to `h_♭` on
`ker(τ_x)`: `h_♭(R(u, w) y, z) = -h_♭(y, R(u, w) z)` whenever `y, z ∈ G.clockForm.ker x`. -/
theorem covariantSpaceMetric_curvatureTensor_skew {G : GalileiManifold I M ⊤ n}
    {v : ∀ y : M, TangentSpace I y} (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hconn : IsGalileiConnection G cov) {x : M} (u w : TangentSpace I x)
    {y z : TangentSpace I x} (hy : y ∈ G.clockForm.ker x) (hz : z ∈ G.clockForm.ker x) :
    covariantSpaceMetric G hv hvs x (cov.curvatureTensor x u w y) z =
      -covariantSpaceMetric G hv hvs x y (cov.curvatureTensor x u w z) := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨U, hU, hu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨W, hW, hw⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  obtain ⟨Y, hY, hy_eq⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ y
  obtain ⟨Z, hZ, hz_eq⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ z
  rw [← hu, ← hw, ← hy_eq, ← hz_eq, cov.curvatureTensor_apply x hU hW hY,
    cov.curvatureTensor_apply x hU hW hZ, cov.curvatureOperator_apply, cov.curvatureOperator_apply]
  have hy0 : G.clockForm x ![Y x] = 0 := by rw [hy_eq]; exact RoughForm.mem_ker.mp hy
  have hz0 : G.clockForm x ![Z x] = 0 := by rw [hz_eq]; exact RoughForm.mem_ker.mp hz
  let h := covariantSpaceMetric G hv hvs
  let f : M → ℝ := fun p ↦ h p (Y p) (Z p)
  have hf_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := covariantSpaceMetric_eval_smooth G hv hvs hY hZ
  have hcomm := mvfderiv_mlieBracket (hf_sm x) (by simp) (hU.mdifferentiable (by simp) x)
    (hW.mdifferentiable (by simp) x)
  have hbr : mvfderiv I f x (mlieBracket I U W x) =
      h x (cov Y x (mlieBracket I U W x)) (Z x) + h x (Y x) (cov Z x (mlieBracket I U W x)) :=
    hconn.mvfderiv_covariantSpaceMetric_of_mem_ker hv hvs
      (by rw [hy_eq]; exact hy) (by rw [hz_eq]; exact hz)
      (hY.mdifferentiable (by simp) x) (hZ.mdifferentiable (by simp) x) (mlieBracket I U W x)
  have hstep (A B : ∀ p : M, TangentSpace I p) (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
      mvfderiv I (fun p ↦ mvfderiv I f p (B p)) x (A x) =
        h x (cov (fun p ↦ cov Y p (B p)) x (A x)) (Z x) +
        h x (cov Y x (B x)) (cov Z x (A x)) +
        h x (cov Y x (A x)) (cov Z x (B x)) +
        h x (Y x) (cov (fun p ↦ cov Z p (B p)) x (A x)) -
        G.clockForm x ![cov Y x (A x)] * h x (cov v x (B x)) (Z x) -
        G.clockForm x ![cov Y x (B x)] * h x (cov v x (A x)) (Z x) -
        G.clockForm x ![cov Z x (A x)] * h x (cov v x (B x)) (Y x) -
        G.clockForm x ![cov Z x (B x)] * h x (cov v x (A x)) (Y x) := by
    have hBY := cov.contMDiff_apply hB hY
    have hBZ := cov.contMDiff_apply hB hZ
    have hBv := cov.contMDiff_apply hB hvs
    let f1 : M → ℝ := fun p ↦ h p (cov Y p (B p)) (Z p)
    let f2 : M → ℝ := fun p ↦ h p (Y p) (cov Z p (B p))
    let f3 : M → ℝ := fun p ↦ G.clockForm p ![Y p]
    let f4 : M → ℝ := fun p ↦ h p (cov v p (B p)) (Z p)
    let f5 : M → ℝ := fun p ↦ G.clockForm p ![Z p]
    let f6 : M → ℝ := fun p ↦ h p (cov v p (B p)) (Y p)
    have h1 := covariantSpaceMetric_eval_smooth G hv hvs hBY hZ
    have h2 := covariantSpaceMetric_eval_smooth G hv hvs hY hBZ
    have h3 := eval_oneForm_cmdiff G.clockForm G.clockForm_smooth hY
    have h4 := covariantSpaceMetric_eval_smooth G hv hvs hBv hZ
    have h5 := eval_oneForm_cmdiff G.clockForm G.clockForm_smooth hZ
    have h6 := covariantSpaceMetric_eval_smooth G hv hvs hBv hY
    have hm1 : MDiffAt f1 x := (h1 x).mdifferentiableAt (by simp)
    have hm2 : MDiffAt f2 x := (h2 x).mdifferentiableAt (by simp)
    have hm3 : MDiffAt f3 x := (h3 x).mdifferentiableAt (by simp)
    have hm4 : MDiffAt f4 x := (h4 x).mdifferentiableAt (by simp)
    have hm5 : MDiffAt f5 x := (h5 x).mdifferentiableAt (by simp)
    have hm6 : MDiffAt f6 x := (h6 x).mdifferentiableAt (by simp)
    have heq : (fun p ↦ mvfderiv I f p (B p)) = (f1 + f2) - (f3 * f4 + f5 * f6) :=
      funext fun p ↦ by
        change mvfderiv I f p (B p) = (f1 p + f2 p) - (f3 p * f4 p + f5 p * f6 p)
        rw [show mvfderiv I f p (B p) = _ from hconn.mvfderiv_covariantSpaceMetric hv hvs
          (hY.mdifferentiable (by simp) p) (hZ.mdifferentiable (by simp) p) (B p)]
        dsimp only [f1, f2, f3, f4, f5, f6, h]; ring
    rw [heq, mvfderiv_sub_at (hm1.add hm2) ((hm3.mul hm4).add (hm5.mul hm6)) (A x),
      mvfderiv_add_at hm1 hm2 (A x), mvfderiv_add_at (hm3.mul hm4) (hm5.mul hm6) (A x),
      mvfderiv_mul_at hm3 hm4 (A x), mvfderiv_mul_at hm5 hm6 (A x)]
    change (mvfderiv I (fun p ↦ h p (cov Y p (B p)) (Z p)) x (A x) +
        mvfderiv I (fun p ↦ h p (Y p) (cov Z p (B p))) x (A x)) -
        ((f3 x * mvfderiv I f4 x (A x) +
            mvfderiv I (fun p ↦ G.clockForm p ![Y p]) x (A x) * f4 x) +
          (f5 x * mvfderiv I f6 x (A x) +
            mvfderiv I (fun p ↦ G.clockForm p ![Z p]) x (A x) * f6 x)) = _
    rw [hconn.mvfderiv_covariantSpaceMetric hv hvs
        (hBY.mdifferentiable (by simp) x) (hZ.mdifferentiable (by simp) x) (A x),
      hconn.mvfderiv_covariantSpaceMetric hv hvs
        (hY.mdifferentiable (by simp) x) (hBZ.mdifferentiable (by simp) x) (A x),
      hconn.clockForm_compat (hY.mdifferentiable (by simp) x) (A x),
      hconn.clockForm_compat (hZ.mdifferentiable (by simp) x) (A x)]
    dsimp only [f3, f4, f5, f6, h]
    rw [hy0, hz0]
    simp only [zero_mul, sub_zero]
    ring
  rw [hstep U W hU hW, hstep W U hW hU, hbr] at hcomm
  simp only [map_sub, sub_apply]
  dsimp only [h] at hcomm
  linarith

/-- For a smooth torsion-free Galilei connection, `h_♭(R(a, b) c, d) = h_♭(R(c, d) a, b)` for all
`a, b, c, d ∈ ker(τ_x)` via the first Bianchi identity and skew-adjointness on `ker(τ_x)`. -/
theorem covariantSpaceMetric_curvatureTensor_swap_pairs {G : GalileiManifold I M ⊤ n}
    {v : ∀ y : M, TangentSpace I y} (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hconn : IsGalileiConnection G cov) (hT : cov.torsion = 0) {x : M}
    {a b c d : TangentSpace I x} (ha : a ∈ G.clockForm.ker x) (hb : b ∈ G.clockForm.ker x)
    (hc : c ∈ G.clockForm.ker x) (hd : d ∈ G.clockForm.ker x) :
    covariantSpaceMetric G hv hvs x (cov.curvatureTensor x a b c) d =
      covariantSpaceMetric G hv hvs x (cov.curvatureTensor x c d a) b := by
  let Q (p q r s : TangentSpace I x) : ℝ :=
    covariantSpaceMetric G hv hvs x (cov.curvatureTensor x p q r) s
  have h1 (p q r s : TangentSpace I x) : Q p q r s = -Q q p r s := by
    simp only [Q, cov.curvatureTensor_antisymm x p q, LinearMap.neg_apply, map_neg, neg_apply]
  have h2 {p q r s : TangentSpace I x} (hr : r ∈ G.clockForm.ker x) (hs : s ∈ G.clockForm.ker x) :
      Q p q r s = -Q p q s r := by
    dsimp only [Q]
    rw [covariantSpaceMetric_curvatureTensor_skew hv hvs hconn p q hr hs,
      covariantSpaceMetric_symm G hv hvs x r]
  have hbianchi (p q r s : TangentSpace I x) : Q p q r s + Q q r p s + Q r p q s = 0 := by
    have hc0 := congrArg (fun t ↦ covariantSpaceMetric G hv hvs x t s)
      (cov.curvatureTensor_cyclic_eq_zero hT x p q r)
    simpa only [Q, map_add, add_apply, map_zero, zero_apply] using hc0
  have hb1 := hbianchi a b c d
  have hb2 := hbianchi b c d a
  have hb3 := hbianchi c d a b
  have hb4 := hbianchi d a b c
  rw [h2 hd ha, h2 hb ha] at hb2
  rw [h1 a c d b, h2 hd hb] at hb3
  rw [h2 hb hc, h2 hd hc, h1 b d a c, h2 ha hc] at hb4
  dsimp only [Q] at hb1 hb2 hb3 hb4 ⊢
  linarith

/-- **Exterior derivative of the Newton--Coriolis two-form**:
for any smooth torsion-free Galilei connection `cov` and unit timelike vector field `v`,
`dΩ_v(u, w, z) = h_♭(R(u, w) v_x, z) + h_♭(R(w, z) v_x, u) + h_♭(R(z, u) v_x, w)`. -/
theorem mextDeriv_newtonCoriolisForm_apply {G : GalileiManifold I M ⊤ n}
    {v : ∀ y : M, TangentSpace I y} (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hconn : IsGalileiConnection G cov) (hT : cov.torsion = 0)
    (x : M) (u w z : TangentSpace I x) :
    mextDeriv (newtonCoriolisForm G hv hvs cov) x ![u, w, z] =
      covariantSpaceMetric G hv hvs x (cov.curvatureTensor x u w (v x)) z +
        covariantSpaceMetric G hv hvs x (cov.curvatureTensor x w z (v x)) u +
        covariantSpaceMetric G hv hvs x (cov.curvatureTensor x z u (v x)) w := by
  obtain ⟨U, hU, hu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨W, hW, hw⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  obtain ⟨Z, hZ, hz⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ z
  rw [← hu, ← hw, ← hz,
    cov.curvatureTensor_apply x hU hW hvs, cov.curvatureTensor_apply x hW hZ hvs,
    cov.curvatureTensor_apply x hZ hU hvs,
    cov.curvatureOperator_apply, cov.curvatureOperator_apply, cov.curvatureOperator_apply]
  have hΩ_sm := ((isSmoothForm_def (⊤ : ℕ∞) _).mp
    (isSmoothForm_newtonCoriolisForm G hv hvs cov) x).mdifferentiableAt (by simp)
  have hext := mextDeriv_apply_two hΩ_sm
    (hU.mdifferentiable (by simp) x) (hW.mdifferentiable (by simp) x)
    (hZ.mdifferentiable (by simp) x)
  have hdΩ {A B C : ∀ y : M, TangentSpace I y}
      (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) (hC : CMDiff ∞ (T% C)) :
      mvfderiv I (fun y ↦ newtonCoriolisForm G hv hvs cov y ![B y, C y]) x (A x) =
        covariantSpaceMetric G hv hvs x (cov (fun y ↦ cov v y (B y)) x (A x)) (C x) +
        covariantSpaceMetric G hv hvs x (cov v x (B x)) (cov C x (A x)) -
        G.clockForm x ![C x] * covariantSpaceMetric G hv hvs x (cov v x (A x)) (cov v x (B x)) -
        (covariantSpaceMetric G hv hvs x (cov (fun y ↦ cov v y (C y)) x (A x)) (B x) +
        covariantSpaceMetric G hv hvs x (cov v x (C x)) (cov B x (A x)) -
        G.clockForm x ![B x] *
          covariantSpaceMetric G hv hvs x (cov v x (A x)) (cov v x (C x))) := by
    let f1 : M → ℝ := fun y ↦ covariantSpaceMetric G hv hvs y (cov v y (B y)) (C y)
    let f2 : M → ℝ := fun y ↦ covariantSpaceMetric G hv hvs y (cov v y (C y)) (B y)
    have hBv := cov.contMDiff_apply hB hvs
    have hCv := cov.contMDiff_apply hC hvs
    have h1 := covariantSpaceMetric_eval_smooth G hv hvs hBv hC
    have h2 := covariantSpaceMetric_eval_smooth G hv hvs hCv hB
    have heq : (fun y ↦ newtonCoriolisForm G hv hvs cov y ![B y, C y]) = f1 - f2 :=
      funext fun y ↦ newtonCoriolisForm_apply G hv hvs cov y (B y) (C y)
    rw [heq, mvfderiv_sub_at ((h1 x).mdifferentiableAt (by simp))
        ((h2 x).mdifferentiableAt (by simp)) (A x)]
    change mvfderiv I (fun y ↦ covariantSpaceMetric G hv hvs y (cov v y (B y)) (C y)) x (A x) -
        mvfderiv I (fun y ↦ covariantSpaceMetric G hv hvs y (cov v y (C y)) (B y)) x (A x) = _
    rw [hconn.mvfderiv_covariantSpaceMetric hv hvs (hBv.mdifferentiable (by simp) x)
        (hC.mdifferentiable (by simp) x) (A x),
      hconn.mvfderiv_covariantSpaceMetric hv hvs (hCv.mdifferentiable (by simp) x)
        (hB.mdifferentiable (by simp) x) (A x),
      hconn.clockForm_cov_of_isUnitTimelike hv (hvs.mdifferentiable (by simp) x) (B x),
      hconn.clockForm_cov_of_isUnitTimelike hv (hvs.mdifferentiable (by simp) x) (C x)]
    simp only [zero_mul, sub_zero]
  have hT_sub {A B : ∀ y : M, TangentSpace I y}
      (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
      cov B x (A x) - cov A x (B x) = mlieBracket I A B x := by
    have ht0 := congrArg (fun S : ∀ y, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ]
        TangentSpace I y ↦ S x (A x) (B x)) hT
    rw [cov.torsion_apply (hA.mdifferentiable (by simp) x) (hB.mdifferentiable (by simp) x)] at ht0
    exact sub_eq_zero.mp ht0
  rw [hdΩ hU hW hZ, hdΩ hW hU hZ, hdΩ hZ hU hW,
    newtonCoriolisForm_apply, newtonCoriolisForm_apply, newtonCoriolisForm_apply] at hext
  have hZU : mlieBracket I Z U x = -mlieBracket I U Z x := congrFun mlieBracket_swap x
  have hUW := hT_sub hU hW
  have hUZ := hT_sub hU hZ
  have hWZ := hT_sub hW hZ
  have hcUW : cov W x (U x) = cov U x (W x) + mlieBracket I U W x := by
    rw [← hUW]; abel
  have hcUZ : cov Z x (U x) = cov U x (Z x) + mlieBracket I U Z x := by
    rw [← hUZ]; abel
  have hcWZ : cov Z x (W x) = cov W x (Z x) + mlieBracket I W Z x := by
    rw [← hWZ]; abel
  simp only [hext, hZU, map_neg, neg_apply,
    covariantSpaceMetric_symm G hv hvs x (cov v x (U x)) (cov v x (W x)),
    covariantSpaceMetric_symm G hv hvs x (cov v x (U x)) (cov v x (Z x)),
    covariantSpaceMetric_symm G hv hvs x (cov v x (W x)) (cov v x (Z x)),
    hcUW, hcUZ, hcWZ, map_add, map_sub, sub_apply]
  ring

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma decomp_unit {G : GalileiManifold I M ⊤ n} {v : ∀ y : M, TangentSpace I y}
    (_hv : G.IsUnitTimelike v) (x : M) (u : TangentSpace I x) :
    u = G.clockForm x ![u] • v x + (u - G.clockForm x ![u] • v x) := by abel

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma mem_ker_proj_pt {G : GalileiManifold I M ⊤ n} {v : ∀ y : M, TangentSpace I y}
    (hv : G.IsUnitTimelike v) (x : M) (u : TangentSpace I x) :
    u - G.clockForm x ![u] • v x ∈ G.clockForm.ker x := by
  rw [RoughForm.mem_ker, ← covectorAt_apply, map_sub, map_smul, smul_eq_mul, covectorAt_apply,
    covectorAt_apply, hv x trivial, mul_one, sub_self]

/-- **Equivalence between Newtonian curvature symmetry and closedness of `Ω_v`** (lines 972–975):
a smooth torsion-free Galilei connection `cov` is Newtonian if and only if its Newton--Coriolis
`2`-form `Ω_v` with respect to any smooth unit timelike vector field `v` is closed (`dΩ_v = 0`). -/
theorem isNewtonianConnection_iff_mextDeriv_newtonCoriolisForm_eq_zero
    {G : GalileiManifold I M ⊤ n} {v : ∀ y : M, TangentSpace I y}
    (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hconn : IsGalileiConnection G cov) (hT : cov.torsion = 0) :
    IsNewtonianConnection G cov ↔ mextDeriv (newtonCoriolisForm G hv hvs cov) = 0 := by
  let Q (x : M) (a b c d : TangentSpace I x) : ℝ :=
    covariantSpaceMetric G hv hvs x (cov.curvatureTensor x a b c) d
  have hQ_anti (x a b c d) : Q x a b c d = -Q x b a c d := by
    simp only [Q, cov.curvatureTensor_antisymm x a b, LinearMap.neg_apply, map_neg, neg_apply]
  have hQ_v (x a b c) : Q x a b c (v x) = 0 := covariantSpaceMetric_timelike_right G hv hvs x _
  have hQ_skew {x a b c d} (hc : c ∈ G.clockForm.ker x) (hd : d ∈ G.clockForm.ker x) :
      Q x a b c d = -Q x a b d c := by
    dsimp only [Q]
    rw [covariantSpaceMetric_curvatureTensor_skew hv hvs hconn a b hc hd,
      covariantSpaceMetric_symm G hv hvs x c]
  have hQ_bianchi (x a b c d) : Q x a b c d + Q x b c a d + Q x c a b d = 0 := by
    have h0 := congrArg (fun t ↦ covariantSpaceMetric G hv hvs x t d)
      (cov.curvatureTensor_cyclic_eq_zero hT x a b c)
    simpa only [Q, map_add, add_apply, map_zero, zero_apply] using h0
  have hQ_swap {x} {a b c d : TangentSpace I x} (ha : a ∈ G.clockForm.ker x)
      (hb : b ∈ G.clockForm.ker x) (hc : c ∈ G.clockForm.ker x) (hd : d ∈ G.clockForm.ker x) :
      Q x a b c d = Q x c d a b :=
    covariantSpaceMetric_curvatureTensor_swap_pairs hv hvs hconn hT ha hb hc hd
  have hT_eq {x} {a b c : TangentSpace I x} :
      Q x a b (v x) c = Q x (v x) b a c - Q x (v x) a b c := by
    have hb1 := hQ_bianchi x a b (v x) c
    rw [hQ_anti x b (v x) a c] at hb1; linarith
  have hd_ker3 {x} {a b c : TangentSpace I x} (ha : a ∈ G.clockForm.ker x)
      (hb : b ∈ G.clockForm.ker x) (hc : c ∈ G.clockForm.ker x) :
      mextDeriv (newtonCoriolisForm G hv hvs cov) x ![a, b, c] =
        -2 * (Q x (v x) a b c + Q x (v x) b c a + Q x (v x) c a b) := by
    rw [mextDeriv_newtonCoriolisForm_apply hv hvs hconn hT]
    change Q x a b (v x) c + Q x b c (v x) a + Q x c a (v x) b = _
    rw [hT_eq, hT_eq, hT_eq, hQ_skew ha hc, hQ_skew hb ha, hQ_skew hc hb]; ring
  have hsymm_ker_iff (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) :
      (∀ z u : TangentSpace I x,
        α (cov.curvatureTensor x (G.sharp x β) u z) =
          β (cov.curvatureTensor x (G.sharp x α) z u)) ↔
        (Q x (v x) (G.sharp x α) (v x) (G.sharp x β) =
          Q x (v x) (G.sharp x β) (v x) (G.sharp x α)) ∧
        (∀ z₀ ∈ G.clockForm.ker x,
          Q x (G.sharp x β) (v x) z₀ (G.sharp x α) =
            Q x (G.sharp x α) z₀ (v x) (G.sharp x β)) := by
    let x' := G.sharp x α; let y' := G.sharp x β
    have hx' : x' ∈ G.clockForm.ker x := RoughForm.mem_ker.mpr (G.clockForm_sharp x α)
    have hy' : y' ∈ G.clockForm.ker x := RoughForm.mem_ker.mpr (G.clockForm_sharp x β)
    have hmain (z u : TangentSpace I x) :
        α (cov.curvatureTensor x (G.sharp x β) u z) =
          β (cov.curvatureTensor x (G.sharp x α) z u) ↔ Q x y' u z x' = Q x x' z u y' := by
      rw [← covariantSpaceMetric_curvatureTensor_sharp hv hvs hconn,
        ← covariantSpaceMetric_curvatureTensor_sharp hv hvs hconn]
    constructor
    · intro h
      refine ⟨?_, fun z₀ _ ↦ (hmain z₀ (v x)).mp (h z₀ (v x))⟩
      have hvv := (hmain (v x) (v x)).mp (h (v x) (v x))
      rw [hQ_anti x y' (v x), hQ_anti x x' (v x)] at hvv; linarith
    · rintro ⟨hvv, hvz⟩ z u
      rw [hmain z u]
      let u₀ := u - G.clockForm x ![u] • v x; let z₀ := z - G.clockForm x ![z] • v x
      have hu₀ : u₀ ∈ G.clockForm.ker x := mem_ker_proj_pt hv x u
      have hz₀ : z₀ ∈ G.clockForm.ker x := mem_ker_proj_pt hv x z
      have huv1 := hvz z₀ hz₀
      have huv2 : Q x y' u₀ (v x) x' = Q x x' (v x) u₀ y' := by
        have hz1 := hvz u₀ hu₀
        rw [hT_eq, hQ_anti x y' (v x) u₀ x', hQ_skew hx' hy'] at hz1
        have h2 : Q x y' u₀ (v x) x' = Q x (v x) u₀ y' x' - Q x (v x) y' u₀ x' := hT_eq
        rw [h2, hQ_anti x x' (v x) u₀ y']; linarith
      have huv3 : Q x y' u₀ z₀ x' = Q x x' z₀ u₀ y' := by
        rw [hQ_swap hy' hu₀ hz₀ hx', hQ_anti x z₀ x' y' u₀, hQ_skew hy' hu₀, neg_neg]
      have hl : Q x y' u z x' =
          G.clockForm x ![u] * (G.clockForm x ![z] * Q x y' (v x) (v x) x') +
            G.clockForm x ![u] * Q x y' (v x) z₀ x' + G.clockForm x ![z] * Q x y' u₀ (v x) x' +
            Q x y' u₀ z₀ x' := by
        conv_lhs =>
          rw [decomp_unit hv x u, decomp_unit hv x z]
          change Q x y' (G.clockForm x ![u] • v x + u₀) (G.clockForm x ![z] • v x + z₀) x'
        dsimp only [Q]
        simp only [map_add, LinearMap.add_apply, add_apply, map_smul, LinearMap.smul_apply,
          smul_apply, smul_eq_mul]
        ring
      have hr : Q x x' z u y' =
          G.clockForm x ![u] * (G.clockForm x ![z] * Q x x' (v x) (v x) y') +
            G.clockForm x ![u] * Q x x' z₀ (v x) y' + G.clockForm x ![z] * Q x x' (v x) u₀ y' +
            Q x x' z₀ u₀ y' := by
        conv_lhs =>
          rw [decomp_unit hv x z, decomp_unit hv x u]
          change Q x x' (G.clockForm x ![z] • v x + z₀) (G.clockForm x ![u] • v x + u₀) y'
        dsimp only [Q]
        simp only [map_add, LinearMap.add_apply, add_apply, map_smul, LinearMap.smul_apply,
          smul_apply, smul_eq_mul]
        ring
      have hvv' : Q x y' (v x) (v x) x' = Q x x' (v x) (v x) y' := by
        rw [hQ_anti x y' (v x), hQ_anti x x' (v x)]; linarith
      rw [hl, hr, hvv', huv1, huv2, huv3]
  constructor
  · intro hnewt
    ext x V
    rw [show V = ![V 0, V 1, V 2] from by ext i; fin_cases i <;> rfl,
      mextDeriv_newtonCoriolisForm_apply hv hvs hnewt.isGalilei hnewt.torsion_eq_zero]
    let a := V 0; let b := V 1; let c := V 2
    let a₀ := a - G.clockForm x ![a] • v x
    let b₀ := b - G.clockForm x ![b] • v x
    let c₀ := c - G.clockForm x ![c] • v x
    have ha₀ := mem_ker_proj_pt hv x a
    have hb₀ := mem_ker_proj_pt hv x b
    have hc₀ := mem_ker_proj_pt hv x c
    rw [← G.range_sharp_eq_ker x] at ha₀ hb₀ hc₀
    obtain ⟨α, hα⟩ := ha₀; obtain ⟨β, hβ⟩ := hb₀; obtain ⟨γ, hγ⟩ := hc₀
    change G.sharp x α = a₀ at hα
    change G.sharp x β = b₀ at hβ
    change G.sharp x γ = c₀ at hγ
    have ha_eq : a = G.clockForm x ![a] • v x + G.sharp x α := by
      rw [hα]; exact decomp_unit hv x a
    have hb_eq : b = G.clockForm x ![b] • v x + G.sharp x β := by
      rw [hβ]; exact decomp_unit hv x b
    have hc_eq : c = G.clockForm x ![c] • v x + G.sharp x γ := by
      rw [hγ]; exact decomp_unit hv x c
    have h123 (p q : TangentSpace I x →L[ℝ] ℝ) :
        Q x (v x) (G.sharp x p) (v x) (G.sharp x q) =
          Q x (v x) (G.sharp x q) (v x) (G.sharp x p) :=
      ((hsymm_ker_iff x p q).mp (hnewt.curvature_symm x p q)).1
    have hker3 (p q r : TangentSpace I x →L[ℝ] ℝ) :
        Q x (G.sharp x p) (G.sharp x q) (v x) (G.sharp x r) +
          Q x (G.sharp x q) (G.sharp x r) (v x) (G.sharp x p) +
          Q x (G.sharp x r) (G.sharp x p) (v x) (G.sharp x q) = 0 := by
      have hr_ker : G.sharp x r ∈ G.clockForm.ker x := RoughForm.mem_ker.mpr (G.clockForm_sharp x r)
      have hp_ker : G.sharp x p ∈ G.clockForm.ker x := RoughForm.mem_ker.mpr (G.clockForm_sharp x p)
      have hq_ker : G.sharp x q ∈ G.clockForm.ker x := RoughForm.mem_ker.mpr (G.clockForm_sharp x q)
      have hsym := ((hsymm_ker_iff x p q).mp (hnewt.curvature_symm x p q)).2 (G.sharp x r) hr_ker
      rw [hT_eq, hQ_anti x (G.sharp x q) (v x) (G.sharp x r) (G.sharp x p),
        hQ_skew hr_ker hq_ker] at hsym
      have hsum : Q x (v x) (G.sharp x p) (G.sharp x q) (G.sharp x r) +
          Q x (v x) (G.sharp x q) (G.sharp x r) (G.sharp x p) +
          Q x (v x) (G.sharp x r) (G.sharp x p) (G.sharp x q) = 0 := by linarith
      rw [hT_eq, hT_eq, hT_eq, hQ_skew hp_ker hr_ker, hQ_skew hq_ker hp_ker, hQ_skew hr_ker hq_ker]
      linarith
    change Q x a b (v x) c + Q x b c (v x) a + Q x c a (v x) b = 0
    rw [ha_eq, hb_eq, hc_eq]
    dsimp only [Q]
    simp only [map_add, LinearMap.add_apply, add_apply, map_smul, LinearMap.smul_apply, smul_apply,
      smul_eq_mul, cov.curvatureTensor_self, LinearMap.zero_apply, map_zero, zero_apply,
      mul_zero, zero_add]
    have hs1 := hQ_anti x (G.sharp x α) (v x) (v x) (G.sharp x γ)
    have hs2 := hQ_anti x (G.sharp x β) (v x) (v x) (G.sharp x α)
    have hs3 := hQ_anti x (G.sharp x γ) (v x) (v x) (G.sharp x β)
    have hv1 := hQ_v x (G.sharp x β) (G.sharp x γ) (v x)
    have hv2 := hQ_v x (G.sharp x γ) (G.sharp x α) (v x)
    have hv3 := hQ_v x (G.sharp x α) (G.sharp x β) (v x)
    have hv4 := hQ_v x (v x) (G.sharp x α) (v x)
    have hv5 := hQ_v x (v x) (G.sharp x β) (v x)
    have hv6 := hQ_v x (v x) (G.sharp x γ) (v x)
    have hv7 := hQ_v x (G.sharp x α) (v x) (v x)
    have hv8 := hQ_v x (G.sharp x β) (v x) (v x)
    have hv9 := hQ_v x (G.sharp x γ) (v x) (v x)
    dsimp only [Q] at h123 hker3 hs1 hs2 hs3 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8 hv9
    rw [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9,
      hs1, hs2, hs3, h123 α β, h123 β γ, h123 γ α]
    have hk := hker3 α β γ
    linarith
  · intro hd0
    refine ⟨hconn, hT, fun x α β ↦ (hsymm_ker_iff x α β).mpr ⟨?_, fun z₀ hz₀ ↦ ?_⟩⟩
    · have hm := DFunLike.congr_fun (congrArg (fun φ : RoughForm I M ℝ 3 ↦ φ x) hd0)
        ![v x, G.sharp x α, G.sharp x β]
      rw [mextDeriv_newtonCoriolisForm_apply hv hvs hconn hT] at hm
      change Q x (v x) (G.sharp x α) (v x) (G.sharp x β) +
        Q x (G.sharp x α) (G.sharp x β) (v x) (v x) +
        Q x (G.sharp x β) (v x) (v x) (G.sharp x α) = 0 at hm
      rw [hQ_v, hQ_anti x (G.sharp x β) (v x)] at hm; linarith
    · have hx'_ker : G.sharp x α ∈ G.clockForm.ker x :=
        RoughForm.mem_ker.mpr (G.clockForm_sharp x α)
      have hy'_ker : G.sharp x β ∈ G.clockForm.ker x :=
        RoughForm.mem_ker.mpr (G.clockForm_sharp x β)
      have hm := DFunLike.congr_fun (congrArg (fun φ : RoughForm I M ℝ 3 ↦ φ x) hd0)
        ![G.sharp x α, G.sharp x β, z₀]
      rw [hd_ker3 hx'_ker hy'_ker hz₀] at hm
      have hz0 : Q x (v x) (G.sharp x α) (G.sharp x β) z₀ +
          Q x (v x) (G.sharp x β) z₀ (G.sharp x α) +
          Q x (v x) z₀ (G.sharp x α) (G.sharp x β) = 0 := by
        change (-2 : ℝ) * _ = 0 at hm; linarith
      rw [hT_eq, hQ_anti x (G.sharp x β) (v x) z₀ (G.sharp x α), hQ_skew hz₀ hy'_ker]
      linarith

end CurvatureAndClosedNewtonCoriolis

end Papers.arxiv_2402_05105
