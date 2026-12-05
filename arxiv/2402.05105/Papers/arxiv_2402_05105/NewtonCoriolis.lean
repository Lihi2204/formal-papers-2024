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

public import Papers.arxiv_2402_05105.Connections

import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Newton--Coriolis Form, `(T, v, Ω)` Parametrisation, and Mass Torsion

Formalizes Subsection 4.2 (`\label{sec:comp_conn}`, Eqs. 4.6–4.8) of von Blanckenburg and Schwartz
(`arXiv:2402.05105v1`) under standard Lean axioms:
1. `newtonCoriolisForm` (Eq. 4.6), smoothness (`isSmoothForm_newtonCoriolisForm`), and local
   Galilei frame expansion `Ω = ∑_a ϖ^a ∧ e^a` (`newtonCoriolisForm_eq_sum_boost_wedge`, Eq. 4.7).
2. Uniqueness (`eq_of_isGalileiConnection_of_torsion_eq_of_newtonCoriolisForm_eq`) and existence
   (`exists_isGalileiConnection_of_torsion_newtonCoriolisForm`,
   `exists_torsionFree_isGalileiConnection_of_newtonCoriolisForm`) from `(T, v, Ω)`.
3. Milne boosts (`covariantSpaceMetric_milneBoost`, `newtonCoriolisForm_milneBoost`), mass torsion
   `massTorsion` (Eq. 4.8), boost invariance (`massTorsion_eq_of_torsion_eq_zero`), and uniqueness
   from extended torsion (`eq_of_isGalileiConnection_of_extendedTorsion_eq`).
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti VectorField
open scoped ContDiff Manifold Topology BigOperators

namespace Papers.arxiv_2402_05105

section Helpers

private lemma upd0 {F : Type*} (a b x : F) : ![x, b] = Function.update ![a, b] 0 x := by
  ext i; fin_cases i <;> rfl
private lemma upd1 {F : Type*} (a b x : F) : ![a, x] = Function.update ![a, b] 1 x := by
  ext i; fin_cases i <;> rfl

section Alt₂
variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  (α : F [⋀^Fin 2]→L[ℝ] ℝ)

private lemma alt₂_add_left (a b c : F) : α ![a + b, c] = α ![a, c] + α ![b, c] := by
  rw [upd0 a c (a + b), α.map_update_add, ← upd0 a c a, ← upd0 a c b]
private lemma alt₂_add_right (a b c : F) : α ![a, b + c] = α ![a, b] + α ![a, c] := by
  rw [upd1 a b (b + c), α.map_update_add, ← upd1 a b b, ← upd1 a b c]
private lemma alt₂_smul_left (c : ℝ) (a b : F) : α ![c • a, b] = c * α ![a, b] := by
  rw [upd0 a b (c • a), α.map_update_smul, smul_eq_mul, ← upd0 a b a]
private lemma alt₂_smul_right (c : ℝ) (a b : F) : α ![a, c • b] = c * α ![a, b] := by
  rw [upd1 a b (c • b), α.map_update_smul, smul_eq_mul, ← upd1 a b b]
private lemma alt₂_sub_right (a b c : F) : α ![a, b - c] = α ![a, b] - α ![a, c] := by
  rw [sub_eq_add_neg, alt₂_add_right, ← neg_one_smul ℝ c, alt₂_smul_right]; ring
private lemma alt₂_swap (a b : F) : α ![a, b] = -α ![b, a] := by
  simpa using α.toAlternatingMap.map_swap ![b, a] (Fin.zero_ne_one (n := 0))
private lemma alt₂_self (a : F) : α ![a, a] = 0 :=
  α.map_eq_zero_of_eq ![a, a] (i := 0) (j := 1) rfl (Fin.zero_ne_one (n := 0))
end Alt₂

section ManifoldHelpers
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

private lemma contMDiffAt_of_trivial_section {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun y : M ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y (f y)) x) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x := by
  rw [contMDiffAt_section_iff] at hf
  simpa [Bundle.Trivial.eq_trivialization M ℝ (trivializationAt ℝ (Trivial M ℝ) x)] using hf

variable [IsManifold I ∞ M]
private lemma eval_oneForm_smooth (α : RoughForm I M ℝ 1) (hα : IsSmoothForm I (⊤ : ℕ∞) α)
    {Y : ∀ y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y ↦ α y ![Y y]) := by
  simpa only [covectorAt_apply] using contMDiffOn_univ.mp (contMDiffOn_eval_oneForm (r := ⊤)
    isOpen_univ (((isSmoothForm_def (⊤ : ℕ∞) _).mp hα).contMDiffOn) hY.contMDiffOn)
private lemma mextDeriv_sub_of_isSmoothForm {k : ℕ} {φ η : RoughForm I M ℝ k}
    (hφ : IsSmoothForm I 1 φ) (hη : IsSmoothForm I 1 η) (x : M) :
    mextDeriv (φ - η) x = mextDeriv φ x - mextDeriv η x := by
  rw [sub_eq_add_neg,
    mextDeriv_add ((hφ.contDiffWithinAt_inChartAt_self x).differentiableWithinAt one_ne_zero)
      ((hη.neg.contDiffWithinAt_inChartAt_self x).differentiableWithinAt one_ne_zero),
    mextDeriv_neg]; rfl

section GalileiHelpers
variable {r : ℕ∞} {m : ℕ} [FiniteDimensional ℝ E] (G : GalileiManifold I M r m) (x : M)
omit [FiniteDimensional ℝ E] in
private lemma tau_add (a b : TangentSpace I x) :
    G.clockForm x ![a + b] = G.clockForm x ![a] + G.clockForm x ![b] := by
  rw [← covectorAt_apply, map_add, covectorAt_apply, covectorAt_apply]
omit [FiniteDimensional ℝ E] in
private lemma tau_smul (c : ℝ) (a : TangentSpace I x) :
    G.clockForm x ![c • a] = c * G.clockForm x ![a] := by
  rw [← covectorAt_apply, map_smul, smul_eq_mul, covectorAt_apply]
omit [FiniteDimensional ℝ E] in
private lemma tau_zero : G.clockForm x ![0] = 0 := by rw [← covectorAt_apply, map_zero]
end GalileiHelpers

private lemma mem_ker_proj {n : ℕ} (G : GalileiManifold I M ⊤ n)
    {v : ∀ y : M, TangentSpace I y} (hv : G.IsUnitTimelike v) (x : M) (z : TangentSpace I x) :
    z - G.clockForm x ![z] • v x ∈ G.clockForm.ker x := by
  rw [RoughForm.mem_ker, ← covectorAt_apply, map_sub, map_smul, smul_eq_mul, covectorAt_apply,
    covectorAt_apply, hv x trivial, mul_one, sub_self]
end ManifoldHelpers

end Helpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

section NewtonCoriolisForm

/-- The **Newton--Coriolis two-form** `Ω_v` of a covariant derivative `cov` with respect to a
smooth unit timelike vector field `v` (Eq. 4.6):
`Ω_v(x)(![u, w]) = h_♭(∇_u v, w) - h_♭(∇_w v, u)`. -/
def newtonCoriolisForm (G : GalileiManifold I M ⊤ n) {v : ∀ x : M, TangentSpace I x}
    (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) : RoughForm I M ℝ 2 :=
  fun x ↦
    let L : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ := (ContinuousAlternatingMap.ofSubsingletonLIE
      (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap ∘L
      ((covariantSpaceMetric G hv hvs x : E →L[ℝ] E →L[ℝ] ℝ) ∘L (cov v x : E →L[ℝ] E))
    (ContinuousAlternatingMap.alternatizeUncurryFin L : E [⋀^Fin 2]→L[ℝ] ℝ)

theorem newtonCoriolisForm_def (G : GalileiManifold I M ⊤ n) {v : ∀ x : M, TangentSpace I x}
    (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    newtonCoriolisForm G hv hvs cov = fun x ↦
      let L : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ := (ContinuousAlternatingMap.ofSubsingletonLIE
        (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap ∘L
        ((covariantSpaceMetric G hv hvs x : E →L[ℝ] E →L[ℝ] ℝ) ∘L (cov v x : E →L[ℝ] E))
      (ContinuousAlternatingMap.alternatizeUncurryFin L : E [⋀^Fin 2]→L[ℝ] ℝ) := by rfl

@[simp]
theorem newtonCoriolisForm_apply (G : GalileiManifold I M ⊤ n) {v : ∀ x : M, TangentSpace I x}
    (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (x : M) (u w : TangentSpace I x) :
    newtonCoriolisForm G hv hvs cov x ![u, w] =
      covariantSpaceMetric G hv hvs x (cov v x u) w -
        covariantSpaceMetric G hv hvs x (cov v x w) u := by
  let f : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap ∘L
    ((covariantSpaceMetric G hv hvs x : E →L[ℝ] E →L[ℝ] ℝ) ∘L (cov v x : E →L[ℝ] E))
  rw [newtonCoriolisForm_def]; change (ContinuousAlternatingMap.alternatizeUncurryFin f) ![u, w] = _
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp [f, Fin.sum_univ_two, sub_eq_add_neg]; rfl

/-- Smoothness of `newtonCoriolisForm G hv hvs cov` when `cov` is a smooth covariant derivative. -/
theorem isSmoothForm_newtonCoriolisForm [T2Space M] (G : GalileiManifold I M ⊤ n)
    {v : ∀ x : M, TangentSpace I x} (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] :
    IsSmoothForm I (⊤ : ℕ∞) (newtonCoriolisForm G hv hvs cov) := by
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]; intro x₀ w
  let T := trivializationAt E (TangentSpace I) x₀
  let W : Fin 2 → ∀ y : M, TangentSpace I y := fun i y ↦ T.symmL ℝ y (w i)
  have : IsManifold I ((⊤ : ℕ∞) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hW (i) : ContMDiffAt I I.tangent ∞ (fun y ↦ (W i y : TangentBundle I M)) x₀ :=
    (symmL_contMDiffOn (I := I) (r := ⊤) x₀ (w i)).contMDiffAt
      (T.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I) x₀))
  have hcov_v : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (cov v y)) := contMDiffOn_univ.mp
    ((CovariantDerivative.ContMDiffCovariantDerivative.contMDiff (cov := cov) (k := ∞)).contMDiff
      hvs.contMDiffOn)
  have hterm (i j : Fin 2) : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y ↦ covariantSpaceMetric G hv hvs y (cov v y (W i y)) (W j y)) x₀ :=
    contMDiffAt_of_trivial_section (((contMDiff_covariantSpaceMetric G hv hvs x₀).clm_bundle_apply
      ((hcov_v x₀).clm_bundle_apply (hW i))).clm_bundle_apply (hW j))
  refine ((hterm 0 1).sub (hterm 1 0)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ ?_)
  change newtonCoriolisForm G hv hvs cov y (fun i ↦ T.symmL ℝ y (w i)) = _
  rw [show (fun i ↦ T.symmL ℝ y (w i)) = ![W 0 y, W 1 y] from by ext i; fin_cases i <;> rfl,
    newtonCoriolisForm_apply]

end NewtonCoriolisForm

section LocalFrameBoostForm

/-- The boost connection `1`-form components `ϖ^a(u) = e^a(∇_u v)` of a covariant derivative `cov`
with respect to a local Galilei frame `F = (v, e_a)` on `U` at `x ∈ U`. -/
def boostConnectionFormAt {r : ℕ∞} {G : GalileiManifold I M r n} {U : Set M}
    (F : LocalGalileiFrame G U) {x : M} (hx : x ∈ U)
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y)) (a : Fin n) :
    TangentSpace I x →L[ℝ] ℝ := F.dualCovectorAt hx a ∘L cov F.timelike x

theorem boostConnectionFormAt_def {r : ℕ∞} {G : GalileiManifold I M r n} {U : Set M}
    (F : LocalGalileiFrame G U) {x : M} (hx : x ∈ U)
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y)) (a : Fin n) :
    boostConnectionFormAt F hx cov a = F.dualCovectorAt hx a ∘L cov F.timelike x := by rfl

@[simp]
theorem boostConnectionFormAt_apply {r : ℕ∞} {G : GalileiManifold I M r n} {U : Set M}
    (F : LocalGalileiFrame G U) {x : M} (hx : x ∈ U)
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y)) (a : Fin n)
    (u : TangentSpace I x) :
    boostConnectionFormAt F hx cov a u = F.dualCovectorAt hx a (cov F.timelike x u) := by rfl

theorem boostConnectionFormAt_eq_of_eqOn {r : ℕ∞} {G : GalileiManifold I M r n} {U : Set M}
    (F : LocalGalileiFrame G U) {v : ∀ y : M, TangentSpace I y} (hvs : CMDiff ∞ (T% v))
    (hFv : ∀ y ∈ U, F.timelike y = v y)
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    {x : M} (hx : x ∈ U) (a : Fin n) (u : TangentSpace I x) :
    boostConnectionFormAt F hx cov a u = F.dualCovectorAt hx a (cov v x u) := by
  rw [boostConnectionFormAt_apply, (cov.isCovariantDerivativeOn (s := U)).congr_of_eqOn
    ((F.timelike_smooth.contMDiffAt (F.isOpen.mem_nhds hx)).mdifferentiableAt
      (by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℕ∞) < 2) G.two_le_reg).ne'))
    (hvs.mdifferentiable (by simp) x) (F.isOpen.mem_nhds hx) hFv]

/-- Decomposition of the covariant space metric `h_♭` in a local Galilei frame `(v, e_a)`:
`h_♭(u, w) = ∑_a e^a(u) e^a(w)`. -/
theorem covariantSpaceMetric_eq_sum_dualCovectorAt {U : Set M} {G : GalileiManifold I M ⊤ n}
    (F : LocalGalileiFrame G U) {v : ∀ y : M, TangentSpace I y}
    (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    {x : M} (hx : x ∈ U) (hFx : F.timelike x = v x) (u w : TangentSpace I x) :
    covariantSpaceMetric G hv hvs x u w =
      ∑ a : Fin n, F.dualCovectorAt hx a u * F.dualCovectorAt hx a w := by
  let B := ∑ a : Fin n, (F.dualCovectorAt hx a).smulRight (F.dualCovectorAt hx a)
  have hB (p q : TangentSpace I x) :
      B p q = ∑ a : Fin n, F.dualCovectorAt hx a p * F.dualCovectorAt hx a q := by simp [B]
  have hBv (p) : B p (v x) = 0 := by
    rw [hB, ← hFx]
    exact Finset.sum_eq_zero fun a _ ↦ by rw [F.dualCovectorAt_timelike hx a, mul_zero]
  have hBsharp (p) (β : TangentSpace I x →L[ℝ] ℝ) :
      B p (G.sharp x β) = β p - β (v x) * G.clockForm x ![p] := by
    have hp_basis : ((F.frameBasis hx).repr p none) • F.timelike x +
        ∑ a : Fin n, ((F.frameBasis hx).repr p (some a)) • F.spacelike a x = p := by
      simpa only [Fintype.sum_option, LocalGalileiFrame.frameBasis_none,
        LocalGalileiFrame.frameBasis_some] using (F.frameBasis hx).sum_repr p
    have hcoord (b : Fin n) : (F.frameBasis hx).repr p (some b) = F.dualCovectorAt hx b p := by
      simpa [map_add, map_sum, map_smul, smul_eq_mul, F.dualCovectorAt_timelike hx b,
        F.dualCovectorAt_spacelike hx b] using congrArg (F.dualCovectorAt hx b) hp_basis
    have hτp : ((F.frameBasis hx).repr p none) = G.clockForm x ![p] := by
      simpa [map_add, map_sum, map_smul, smul_eq_mul, covectorAt_apply, F.timelike_unit x hx,
        F.clockForm_spacelike hx] using congrArg (covectorAt G.clockForm x) hp_basis
    have hdual (a : Fin n) : F.dualCovectorAt hx a (G.sharp x β) = β (F.spacelike a x) := by
      rw [← F.sharp_dualCovectorAt hx a, G.apply_sharp, G.spaceMetric_symm, G.apply_sharp]
    rw [hB]; simp_rw [hdual, ← smul_eq_mul, ← map_smul, ← map_sum, show ∑ a : Fin n,
        F.dualCovectorAt hx a p • F.spacelike a x = p - G.clockForm x ![p] • v x from by
      simp_rw [← hcoord]; rw [← hτp, ← hFx]; exact eq_sub_of_add_eq' hp_basis,
      map_sub, map_smul, smul_eq_mul, mul_comm (G.clockForm x ![p]) (β (v x))]
  rw [← covariantSpaceMetric_unique G hv hvs x B hBv hBsharp, hB]

/-- **Local Galilei frame formula for the Newton--Coriolis form** (Eq. 4.7):
`Ω = ∑_a ϖ^a ∧ e^a` where `ϖ^a(u) = e^a(∇_u v)`. -/
theorem newtonCoriolisForm_eq_sum_boost_wedge {U : Set M} {G : GalileiManifold I M ⊤ n}
    (F : LocalGalileiFrame G U) {v : ∀ y : M, TangentSpace I y}
    (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v)) (hFv : ∀ y ∈ U, F.timelike y = v y)
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    {x : M} (hx : x ∈ U) (u w : TangentSpace I x) :
    newtonCoriolisForm G hv hvs cov x ![u, w] =
      ∑ a : Fin n, (boostConnectionFormAt F hx cov a u * F.dualCovectorAt hx a w -
        boostConnectionFormAt F hx cov a w * F.dualCovectorAt hx a u) := by
  rw [newtonCoriolisForm_apply, covariantSpaceMetric_eq_sum_dualCovectorAt F hv hvs hx (hFv x hx),
    covariantSpaceMetric_eq_sum_dualCovectorAt F hv hvs hx (hFv x hx), ← Finset.sum_sub_distrib]
  simp only [boostConnectionFormAt_eq_of_eqOn F hvs hFv cov hx]

/-- Expanded local Galilei frame formula for `Ω` in terms of `F.dualCovectorAt hx a (cov v x ·)`.
-/
theorem newtonCoriolisForm_eq_sum_dualCovectorAt {U : Set M} {G : GalileiManifold I M ⊤ n}
    (F : LocalGalileiFrame G U) {v : ∀ y : M, TangentSpace I y}
    (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v)) (hFv : ∀ y ∈ U, F.timelike y = v y)
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    {x : M} (hx : x ∈ U) (u w : TangentSpace I x) :
    newtonCoriolisForm G hv hvs cov x ![u, w] =
      ∑ a : Fin n, (F.dualCovectorAt hx a (cov v x u) * F.dualCovectorAt hx a w -
        F.dualCovectorAt hx a (cov v x w) * F.dualCovectorAt hx a u) := by
  rw [newtonCoriolisForm_eq_sum_boost_wedge F hv hvs hFv cov hx u w]
  simp only [boostConnectionFormAt_eq_of_eqOn F hvs hFv cov hx]

end LocalFrameBoostForm

section ConnectionParametrization

/-- **Uniqueness of Galilei connections from `(T, v, Ω)` (lines 924–927)**:
two Galilei connections with the same torsion and Newton--Coriolis form have zero difference. -/
theorem difference_eq_zero_of_isGalileiConnection_of_torsion_eq_of_newtonCoriolisForm_eq
    [T2Space M] {G : GalileiManifold I M ⊤ n} {v : ∀ y : M, TangentSpace I y}
    (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    {cov₁ cov₂ : CovariantDerivative I E (fun y : M ↦ TangentSpace I y)}
    (hconn₁ : IsGalileiConnection G cov₁) (hconn₂ : IsGalileiConnection G cov₂)
    (hT : cov₁.torsion = cov₂.torsion)
    (hΩ : newtonCoriolisForm G hv hvs cov₁ = newtonCoriolisForm G hv hvs cov₂) :
    cov₁.difference cov₂ = 0 := by
  ext x y u; simp only [Pi.zero_apply, zero_apply]
  let D := cov₁.difference cov₂ x; let h := covariantSpaceMetric G hv hvs x
  have hτ (w c : TangentSpace I x) : G.clockForm x ![D w c] = 0 := by
    change G.clockForm x ![cov₁.difference cov₂ x w c] = 0
    rw [cov₁.difference_apply_eq_extend cov₂ x w, sub_apply, ← covectorAt_apply, map_sub,
      covectorAt_apply, covectorAt_apply,
      ← hconn₁.clockForm_compat (FiberBundle.mdifferentiableAt_extend I E w) c,
      ← hconn₂.clockForm_compat (FiberBundle.mdifferentiableAt_extend I E w) c, sub_self]
  have hsymm (a b : TangentSpace I x) : D a b = D b a := by
    have hT_pt : cov₁.torsion x b a = cov₂.torsion x b a := by rw [hT]
    rw [cov₁.torsion_apply_eq_extend b a, cov₂.torsion_apply_eq_extend b a,
      FiberBundle.extend_apply_self, FiberBundle.extend_apply_self] at hT_pt
    change cov₁.difference cov₂ x a b = cov₁.difference cov₂ x b a
    rw [cov₁.difference_apply_eq_extend cov₂ x a, cov₁.difference_apply_eq_extend cov₂ x b,
      sub_apply, sub_apply]; exact sub_eq_zero.mp (by rw [← sub_eq_zero.mpr hT_pt]; module)
  have hmet {a b : TangentSpace I x} (ha : a ∈ G.clockForm.ker x) (hb : b ∈ G.clockForm.ker x)
      (c : TangentSpace I x) : h (D a c) b = -h (D b c) a := by
    have hm {cov} (hc : IsGalileiConnection G cov) : h (cov (FiberBundle.extend E a) x c) b +
        h a (cov (FiberBundle.extend E b) x c) =
        mvfderiv I (fun y ↦ covariantSpaceMetric G hv hvs y
          (FiberBundle.extend E a y) (FiberBundle.extend E b y)) x c := by
      simpa only [FiberBundle.extend_apply_self] using (hc.mvfderiv_covariantSpaceMetric_of_mem_ker
        hv hvs (by simpa using ha) (by simpa using hb) (FiberBundle.mdifferentiableAt_extend I E a)
        (FiberBundle.mdifferentiableAt_extend I E b) c).symm
    have h12 := (hm hconn₁).trans (hm hconn₂).symm
    dsimp only [h, D] at h12 ⊢
    simp only [covariantSpaceMetric_symm G hv hvs x a] at h12
    rw [cov₁.difference_apply_eq_extend cov₂ x a,
      cov₁.difference_apply_eq_extend cov₂ x b, sub_apply, sub_apply]
    simp only [map_sub, sub_apply]; linarith
  have hΩ' (a b : TangentSpace I x) : h (D (v x) a) b = h (D (v x) b) a := by
    have h1 := DFunLike.congr_fun (congrArg (fun φ : RoughForm I M ℝ 2 ↦ φ x) hΩ) ![a, b]
    simp only [newtonCoriolisForm_apply] at h1; dsimp only [h, D]
    rw [cov₁.difference_apply cov₂ (hvs.mdifferentiable (by simp) x), sub_apply, sub_apply,
      map_sub, map_sub, sub_apply, sub_apply]; linarith
  have hker3 {a b c : TangentSpace I x} (ha : a ∈ G.clockForm.ker x) (hb : b ∈ G.clockForm.ker x)
      (hc : c ∈ G.clockForm.ker x) : h (D a b) c = 0 := by
    have h1 := hmet ha hc b; have h2 := hmet hb ha c; have h3 := hmet hc hb a
    rw [hsymm c b] at h1; rw [hsymm a c] at h2; rw [hsymm b a] at h3; linarith
  have hker2v {a b : TangentSpace I x} (ha : a ∈ G.clockForm.ker x)
      (hb : b ∈ G.clockForm.ker x) : h (D a (v x)) b = 0 := by
    have h1 := hΩ' a b; have h2 := hmet hb ha (v x)
    rw [hsymm (v x) a] at h1; rw [hsymm b (v x)] at h2; linarith
  have hvv {b : TangentSpace I x} : h (D (v x) (v x)) b = 0 := by
    refine (hΩ' (v x) b).trans ?_
    dsimp only [h]; exact covariantSpaceMetric_timelike_right G hv hvs x _
  have hall_h (a b c : TangentSpace I x) : h (D a b) c = 0 := by
    have decomp (z : TangentSpace I x) :
        z = G.clockForm x ![z] • v x + (z - G.clockForm x ![z] • v x) := by abel
    have hvb : h (D (v x) (b - G.clockForm x ![b] • v x)) (c - G.clockForm x ![c] • v x) = 0 := by
      rw [hsymm (v x)]; exact hker2v (mem_ker_proj G hv x b) (mem_ker_proj G hv x c)
    rw [decomp a, decomp b, decomp c]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hvv, hvb,
      hker2v (mem_ker_proj G hv x a) (mem_ker_proj G hv x c),
      hker3 (mem_ker_proj G hv x a) (mem_ker_proj G hv x b) (mem_ker_proj G hv x c),
      mul_zero, zero_add, add_zero]
    dsimp only [h]
    simp only [covariantSpaceMetric_timelike_right, mul_zero, add_zero]
  refine ((timelikeRiemannianMetric G hv hvs).nondegenerate x).1 (D y u) fun z ↦ ?_
  have hsub := covariantSpaceMetric_apply G hv hvs x (D y u) z
  rw [hall_h y u z, hτ y u, zero_mul, sub_zero] at hsub; exact hsub.symm

/-- **Uniqueness of Galilei connections from `(T, v, Ω)`**: two Galilei connections with equal
torsion and equal Newton--Coriolis form with respect to `v` agree on all differentiable vector
fields. -/
theorem eq_of_isGalileiConnection_of_torsion_eq_of_newtonCoriolisForm_eq [T2Space M]
    {G : GalileiManifold I M ⊤ n} {v : ∀ y : M, TangentSpace I y}
    (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    {cov₁ cov₂ : CovariantDerivative I E (fun y : M ↦ TangentSpace I y)}
    (hconn₁ : IsGalileiConnection G cov₁) (hconn₂ : IsGalileiConnection G cov₂)
    (hT : cov₁.torsion = cov₂.torsion)
    (hΩ : newtonCoriolisForm G hv hvs cov₁ = newtonCoriolisForm G hv hvs cov₂) :
    ∀ ⦃Y : ∀ y : M, TangentSpace I y⦄ ⦃x : M⦄, MDiffAt (T% Y) x → cov₁ Y x = cov₂ Y x := by
  intro Y x hY
  have hpt : cov₁.difference cov₂ x (Y x) = 0 := by
    rw [difference_eq_zero_of_isGalileiConnection_of_torsion_eq_of_newtonCoriolisForm_eq
      hv hvs hconn₁ hconn₂ hT hΩ]; rfl
  rw [cov₁.difference_apply cov₂ hY] at hpt; exact sub_eq_zero.mp hpt

section PerturbationHelpers

private lemma leviCivita_clockForm_mvfderiv [T2Space M] (G : GalileiManifold I M ⊤ n)
    {v : ∀ y : M, TangentSpace I y} (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    {Y : ∀ y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    let g := timelikeRiemannianMetric G hv hvs
    mvfderiv I (fun y ↦ G.clockForm y ![Y y]) x u =
      G.clockForm x ![g.leviCivitaConnection Y x u] +
        g x (Y x) (g.leviCivitaConnection v x u) := by
  intro g; rw [show (fun y ↦ G.clockForm y ![Y y]) = fun y ↦ g y (Y y) (v y) from
      funext fun y ↦ (timelikeRiemannianMetric_timelike_right G hv hvs y (Y y)).symm,
    g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hY
      (hvs.mdifferentiable (by simp) x) u, timelikeRiemannianMetric_timelike_right]

private lemma leviCivita_mextDeriv_clockForm [T2Space M] (G : GalileiManifold I M ⊤ n)
    {v : ∀ y : M, TangentSpace I y} (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    (x : M) (u w : TangentSpace I x) :
    let g := timelikeRiemannianMetric G hv hvs
    mextDeriv G.clockForm x ![u, w] =
      g x w (g.leviCivitaConnection v x u) - g x u (g.leviCivitaConnection v x w) := by
  intro g; let nablag := g.leviCivitaConnection
  let U := FiberBundle.extend E u; let W := FiberBundle.extend E w
  have hext := mextDeriv_apply_one (G.clockForm_smooth.contMDiff.mdifferentiable (by simp) x)
    (FiberBundle.mdifferentiableAt_extend I E u) (FiberBundle.mdifferentiableAt_extend I E w)
  have htors := congrArg (fun S : ∀ y, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ]
      TangentSpace I y ↦ G.clockForm x ![S x u w])
    g.isLeviCivitaConnection_leviCivitaConnection.torsion
  rw [nablag.torsion_apply_eq_extend u w, FiberBundle.extend_apply_self,
    FiberBundle.extend_apply_self] at htors
  simp only [Pi.zero_apply, zero_apply] at htors
  rw [tau_zero G x, ← covectorAt_apply, map_sub, map_sub, covectorAt_apply, covectorAt_apply,
    covectorAt_apply] at htors
  simp only [FiberBundle.extend_apply_self] at hext
  rw [hext, show G.clockForm x ![mlieBracket I U W x] =
      G.clockForm x ![nablag W x u] - G.clockForm x ![nablag U x w] from by linarith,
    leviCivita_clockForm_mvfderiv G hv hvs (FiberBundle.mdifferentiableAt_extend I E w) u,
    leviCivita_clockForm_mvfderiv G hv hvs (FiberBundle.mdifferentiableAt_extend I E u) w]
  simp only [U, W, FiberBundle.extend_apply_self]; ring

private lemma leviCivita_timelike_self_orthog [T2Space M] (G : GalileiManifold I M ⊤ n)
    {v : ∀ y : M, TangentSpace I y} (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    (x : M) (u : TangentSpace I x) :
    timelikeRiemannianMetric G hv hvs x
      ((timelikeRiemannianMetric G hv hvs).leviCivitaConnection v x u) (v x) = 0 := by
  let g := timelikeRiemannianMetric G hv hvs; have hv_md := hvs.mdifferentiable (by simp) x
  have h0 : mvfderiv I (fun y ↦ g y (v y) (v y)) x u = 0 := by
    rw [show (fun y ↦ g y (v y) (v y)) = fun _ ↦ (1 : ℝ) from
        funext fun y ↦ by rw [timelikeRiemannianMetric_timelike_right, hv y trivial],
      mvfderiv_const (1 : ℝ), zero_apply]
  rw [g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hv_md hv_md u,
    g.apply_comm x (v x)] at h0; linarith

private lemma mdifferentiableAt_sharp_covectorAt [T2Space M] (G : GalileiManifold I M ⊤ n)
    {v : ∀ y : M, TangentSpace I y} (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    {α : RoughForm I M ℝ 1} {x : M}
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) x) :
    MDiffAt (T% (fun y ↦ G.sharp y (covectorAt α y))) x := by
  let g := timelikeRiemannianMetric G hv hvs
  have hcov_md := (TauCeti.mdifferentiableAt_ofSubsingleton_iff (I := I) (F := ℝ)
    (V := Bundle.Trivial M ℝ)
    (α := fun y ↦ (covectorAt α y : TangentSpace I y →L[ℝ] Bundle.Trivial M ℝ y))
    (x₀ := x)).mp (by simpa only [show (∀ y : M, ContinuousAlternatingMap.ofSubsingleton ℝ
      (TangentSpace I y) (Bundle.Trivial M ℝ y) 0 (covectorAt α y) = α y) from
      fun y ↦ ofCovectorAt_covectorAt α y] using hα)
  have hv_md := hvs.mdifferentiable (by simp) x
  have hval_md : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ covectorAt α y (v y)) x := by
    have hsec := hcov_md.clm_bundle_apply hv_md; rw [mdifferentiableAt_section] at hsec
    simpa [Bundle.Trivial.eq_trivialization M ℝ (trivializationAt ℝ (Trivial M ℝ) x)] using hsec
  refine (mdifferentiableAt_add_section
    ((g.contMDiff_inverse.mdifferentiable (by simp) x).clm_bundle_apply hcov_md)
    (mdifferentiableAt_neg_section (hval_md.smul_section hv_md))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ TotalSpace.ext rfl (heq_of_eq ?_))
  change G.sharp y (covectorAt α y) = (g y).inverse (covectorAt α y) + -(covectorAt α y (v y) • v y)
  rw [← sub_eq_add_neg]; exact eq_sub_of_add_eq (by
    rw [g.inverse_apply, timelikeRiemannianMetric_sharp_apply])

variable [T2Space M] (G : GalileiManifold I M ⊤ n) {v : ∀ y : M, TangentSpace I y}
  (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
  (T : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
  (Ω : RoughForm I M ℝ 2)

private def pertVal (x : M) (w u z : TangentSpace I x) : ℝ :=
  let g := timelikeRiemannianMetric G hv hvs; let h := covariantSpaceMetric G hv hvs x
  let dτ : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ := mextDeriv G.clockForm x
  let z₀ := z - G.clockForm x ![z] • v x
  G.clockForm x ![z] * g x w (g.leviCivitaConnection v x u) +
    (1 / 2 : ℝ) * (h (T x u w) z₀ - h (T x u z₀) w - h (T x w z₀) u +
      G.clockForm x ![u] * (Ω x ![w, z₀] - dτ ![w, z₀]) +
      G.clockForm x ![w] * (Ω x ![u, z₀] - dτ ![u, z₀]))

private def connectionPerturbationCovector (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ LinearMap.toContinuousLinearMap
        { toFun := fun u ↦ LinearMap.toContinuousLinearMap
            { toFun := fun z ↦ pertVal G hv hvs T Ω x w u z
              map_add' := fun z₁ z₂ ↦ by
                dsimp only [pertVal]; rw [show (z₁ + z₂) - G.clockForm x ![z₁ + z₂] • v x =
                    (z₁ - G.clockForm x ![z₁] • v x) + (z₂ - G.clockForm x ![z₂] • v x) by
                  rw [tau_add G x, add_smul]; abel, tau_add G x]
                simp only [map_add, add_apply, alt₂_add_right]; ring
              map_smul' := fun c z ↦ by
                dsimp only [pertVal]; rw [show (c • z) - G.clockForm x ![c • z] • v x =
                    c • (z - G.clockForm x ![z] • v x) by
                  rw [tau_smul G x, mul_smul, smul_sub], tau_smul G x, RingHom.id_apply]
                simp only [map_smul, smul_apply, smul_eq_mul, alt₂_smul_right]; ring }
          map_add' := fun _ _ ↦ by ext z; simp [pertVal, tau_add G x, alt₂_add_left]; ring
          map_smul' := fun _ _ ↦ by ext z; simp [pertVal, tau_smul G x, alt₂_smul_left]; ring }
      map_add' := fun _ _ ↦ by ext u z; simp [pertVal, tau_add G x, alt₂_add_left]; ring
      map_smul' := fun _ _ ↦ by ext u z; simp [pertVal, tau_smul G x, alt₂_smul_left]; ring }

private def connectionPerturbation (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ (timelikeRiemannianMetric G hv hvs x).inverse ∘L
        connectionPerturbationCovector G hv hvs T Ω x w
      map_add' := fun _ _ ↦ by ext u; simp
      map_smul' := fun _ _ ↦ by ext u; simp }

private lemma g_connectionPerturbation_apply (x : M) (w u z : TangentSpace I x) :
    timelikeRiemannianMetric G hv hvs x (connectionPerturbation G hv hvs T Ω x w u) z =
      pertVal G hv hvs T Ω x w u z := by
  let g := timelikeRiemannianMetric G hv hvs
  change g x ((g x).inverse (connectionPerturbationCovector G hv hvs T Ω x w u)) z = _
  rw [(g.isInvertible x).self_apply_inverse]; rfl

private lemma g_connectionPerturbation_timelike (x : M) (w u : TangentSpace I x) :
    timelikeRiemannianMetric G hv hvs x (connectionPerturbation G hv hvs T Ω x w u) (v x) =
      timelikeRiemannianMetric G hv hvs x w
        ((timelikeRiemannianMetric G hv hvs).leviCivitaConnection v x u) := by
  rw [g_connectionPerturbation_apply]; dsimp only [pertVal]
  have hz0 (α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (a) : α ![a, 0] = 0 := α.map_coord_zero 1 rfl
  rw [hv x trivial, one_mul, one_smul, sub_self, hz0, hz0, hz0, hz0]
  simp only [map_zero, zero_apply, sub_zero, mul_zero, add_zero]

private lemma two_g_connectionPerturbation_ker (x : M) (w u z : TangentSpace I x)
    (hz : G.clockForm x ![z] = 0) :
    2 * timelikeRiemannianMetric G hv hvs x (connectionPerturbation G hv hvs T Ω x w u) z =
      covariantSpaceMetric G hv hvs x (T x u w) z - covariantSpaceMetric G hv hvs x (T x u z) w -
        covariantSpaceMetric G hv hvs x (T x w z) u +
        G.clockForm x ![u] * (Ω x ![w, z] - mextDeriv G.clockForm x ![w, z]) +
        G.clockForm x ![w] * (Ω x ![u, z] - mextDeriv G.clockForm x ![u, z]) := by
  rw [g_connectionPerturbation_apply]; dsimp only [pertVal]
  rw [show z - G.clockForm x ![z] • v x = z by rw [hz, zero_smul, sub_zero], hz, zero_mul,
    zero_add]; ring

private lemma contMDiffCovariantDerivative_add_perturbation
    (hTs : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y) x (T x)))
    (hΩ : IsSmoothForm I (⊤ : ℕ∞) Ω) :
    CovariantDerivative.ContMDiffCovariantDerivative
      ((timelikeRiemannianMetric G hv hvs).leviCivitaConnection.addOneForm
        (connectionPerturbation G hv hvs T Ω)) ∞ := by
  let g := timelikeRiemannianMetric G hv hvs; let nablag := g.leviCivitaConnection
  have hlc_cd :=
    g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  let _ := hlc_cd
  have hnablagv : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (nablag v y)) :=
    contMDiffOn_univ.mp (hlc_cd.contMDiff.contMDiff hvs.contMDiffOn)
  let Ωs : SmoothForm I M ℝ 2 := ⟨Ω, hΩ.mem_smoothBundleForms⟩
  let dτs : SmoothForm I M ℝ 2 := ⟨mextDeriv G.clockForm,
    (isSmoothForm_mextDeriv G.clockForm_smooth le_rfl).mem_smoothBundleForms⟩
  have hpair (A C : ∀ y : M, TangentSpace I y) (hA : CMDiff ∞ (T% A)) (hC : CMDiff ∞ (T% C)) :
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y ↦ covariantSpaceMetric G hv hvs y (A y) (C y)) := fun x ↦
    contMDiffAt_of_trivial_section
      (((contMDiff_covariantSpaceMetric G hv hvs x).clm_bundle_apply (hA x)).clm_bundle_apply
        (hC x))
  have hBW (W : ∀ y : M, TangentSpace I y) (hW : CMDiff ∞ (T% W)) :
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
        (connectionPerturbation G hv hvs T Ω y (W y))) := by
    rw [Manifold.contMDiff_hom_iff]; intro U hU
    have hΦ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y
          (connectionPerturbationCovector G hv hvs T Ω y (W y) (U y))) := by
      rw [Manifold.contMDiff_hom_iff]; intro Z hZ
      have hτ (A : ∀ y : M, TangentSpace I y) (hA : CMDiff ∞ (T% A)) :=
        eval_oneForm_smooth G.clockForm G.clockForm_smooth hA
      have hZPerp : CMDiff ∞ (T% (fun y ↦ Z y - G.clockForm y ![Z y] • v y)) :=
        hZ.sub_section ((hτ Z hZ).smul_section hvs)
      have hg1 : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y ↦ g y (W y) (nablag v y (U y))) := fun x ↦
        contMDiffAt_of_trivial_section
          (((g.contMDiff.clm_bundle_apply hW).clm_bundle_apply (hnablagv.clm_bundle_apply hU)) x)
      have hform (φ : SmoothForm I M ℝ 2) (A : ∀ y : M, TangentSpace I y) (hA : CMDiff ∞ (T% A)) :
          ContMDiff I 𝓘(ℝ, ℝ) ∞
            (fun y ↦ (φ : RoughForm I M ℝ 2) y ![A y, Z y - G.clockForm y ![Z y] • v y]) :=
        (φ.contMDiff_apply hA hZPerp).congr fun y ↦ by rw [SmoothBundleForm.eval₂_apply]
      have hterm : ContMDiff I 𝓘(ℝ, ℝ) ∞
          (fun y ↦ connectionPerturbationCovector G hv hvs T Ω y (W y) (U y) (Z y)) :=
        (((hτ Z hZ).smul hg1).add ((contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := (1 / 2 : ℝ))).smul
          ((((hpair _ _ ((hTs.clm_bundle_apply hU).clm_bundle_apply hW) hZPerp).sub
            (hpair _ _ ((hTs.clm_bundle_apply hU).clm_bundle_apply hZPerp) hW)).sub
            (hpair _ _ ((hTs.clm_bundle_apply hW).clm_bundle_apply hZPerp) hU)).add
            ((hτ U hU).smul ((hform Ωs W hW).sub (hform dτs W hW))) |>.add
            ((hτ W hW).smul ((hform Ωs U hU).sub (hform dτs U hU)))))).congr fun _ ↦ rfl
      intro x; rw [contMDiffAt_section_iff]
      simpa [Bundle.Trivial.eq_trivialization M ℝ (trivializationAt ℝ (Trivial M ℝ) x)]
        using hterm x
    exact g.contMDiff_inverse.clm_bundle_apply hΦ
  refine ⟨⟨fun {σ} hσ ↦ ?_⟩⟩
  exact ((hlc_cd.contMDiff.contMDiff hσ).add_section
    (hBW σ (contMDiffOn_univ.mp (by simpa using hσ))).contMDiffOn).congr
    fun y _ ↦ by simp only [CovariantDerivative.addOneForm_apply]; rfl

end PerturbationHelpers

/-- **Existence of Galilei connections from `(T, v, Ω)` (lines 940–946)**:
given a smooth unit timelike vector field `v`, a smooth alternating `(1, 2)`-tensor `T` satisfying
`τ(T(u, w)) = dτ(u, w)`, and a smooth `2`-form `Ω`, there exists a smooth Galilei connection `∇`
with torsion `T` and Newton--Coriolis form `Ω` with respect to `v`. -/
theorem exists_isGalileiConnection_of_torsion_newtonCoriolisForm [T2Space M]
    (G : GalileiManifold I M ⊤ n) {v : ∀ y : M, TangentSpace I y}
    (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    (T : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (hTs : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y) x (T x)))
    (hTalt : ∀ x u, T x u u = 0)
    (hTτ : ∀ x u w, G.clockForm x ![T x u w] = mextDeriv G.clockForm x ![u, w])
    (Ω : RoughForm I M ℝ 2) (hΩ : IsSmoothForm I (⊤ : ℕ∞) Ω) :
    ∃ cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x),
      CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧ IsGalileiConnection G cov ∧
        (∀ x u w, cov.torsion x u w = T x u w) ∧ newtonCoriolisForm G hv hvs cov = Ω := by
  let g := timelikeRiemannianMetric G hv hvs; let nablag := g.leviCivitaConnection
  let B := connectionPerturbation G hv hvs T Ω; let cov := nablag.addOneForm B
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  have hcd := contMDiffCovariantDerivative_add_perturbation G hv hvs T Ω hTs hΩ
  have hT_antisymm (x) (u w : TangentSpace I x) : T x u w = -T x w u :=
    eq_neg_of_add_eq_zero_right (by simpa [map_add, add_apply, hTalt] using hTalt x (u + w))
  have hτ_conn ⦃x : M⦄ ⦃Y : ∀ y : M, TangentSpace I y⦄ (hY : MDiffAt (T% Y) x)
      (u : TangentSpace I x) :
      mvfderiv I (fun y ↦ G.clockForm y ![Y y]) x u = G.clockForm x ![cov Y x u] := by
    rw [leviCivita_clockForm_mvfderiv G hv hvs hY u,
      show G.clockForm x ![cov Y x u] = G.clockForm x ![nablag Y x u] + G.clockForm x ![B x (Y x) u]
        from by simp only [cov, CovariantDerivative.addOneForm_apply, add_apply, tau_add G x],
      ← timelikeRiemannianMetric_timelike_right G hv hvs x (B x (Y x) u),
      g_connectionPerturbation_timelike]
  have hT_eq (x : M) (u w : TangentSpace I x) : cov.torsion x u w = T x u w := by
    have ht0 := congrArg (fun S : ∀ y, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ]
      TangentSpace I y ↦ S x u w) hlc.torsion
    rw [nablag.torsion_apply_eq_extend u w, FiberBundle.extend_apply_self,
      FiberBundle.extend_apply_self] at ht0
    have hd : cov.torsion x u w = B x w u - B x u w := by
      rw [cov.torsion_apply_eq_extend u w]; simp only [cov, CovariantDerivative.addOneForm_apply,
        add_apply, FiberBundle.extend_apply_self]
      exact sub_eq_zero.mp (by rw [← sub_eq_zero.mpr (by simpa using ht0)]; abel)
    rw [hd, ← sub_eq_zero]; refine (g.nondegenerate x).1 (B x w u - B x u w - T x u w) fun z ↦ ?_
    change g x (B x w u - B x u w - T x u w) z = 0
    rw [(g.toContMDiffSection x).map_sub (B x w u - B x u w) (T x u w), sub_apply, sub_eq_zero]
    let z₀ := z - G.clockForm x ![z] • v x
    have hτz₀ : G.clockForm x ![z₀] = 0 := RoughForm.mem_ker.mp (mem_ker_proj G hv x z)
    have h_v : g x (B x w u - B x u w) (v x) = g x (T x u w) (v x) := by
      rw [(g.toContMDiffSection x).map_sub (B x w u) (B x u w), sub_apply,
        g_connectionPerturbation_timelike, g_connectionPerturbation_timelike,
        ← leviCivita_mextDeriv_clockForm G hv hvs x u w, ← hTτ x u w,
        timelikeRiemannianMetric_timelike_right]
    have h_z₀ : g x (B x w u - B x u w) z₀ = g x (T x u w) z₀ := by
      have h1 := two_g_connectionPerturbation_ker G hv hvs T Ω x w u z₀ hτz₀
      have h2 := two_g_connectionPerturbation_ker G hv hvs T Ω x u w z₀ hτz₀
      have hT_sub : covariantSpaceMetric G hv hvs x (T x u w) z₀ -
          covariantSpaceMetric G hv hvs x (T x w u) z₀ = 2 * g x (T x u w) z₀ := by
        rw [hT_antisymm x w u, map_neg, neg_apply, sub_neg_eq_add, covariantSpaceMetric_apply,
          hτz₀, mul_zero, sub_zero]; ring
      rw [(g.toContMDiffSection x).map_sub (B x w u) (B x u w), sub_apply]
      dsimp only [B, g] at *; linarith
    rw [show z = G.clockForm x ![z] • v x + z₀ from by dsimp [z₀]; abel, map_add, map_smul,
      map_add, map_smul, smul_eq_mul, smul_eq_mul, h_v, h_z₀]
  have hh_compat ⦃x : M⦄ ⦃α β : RoughForm I M ℝ 1⦄
      (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) x)
      (hβ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (β y)) x)
      (u : TangentSpace I x) :
      mvfderiv I (fun y ↦ G.spaceMetric y (covectorAt α y) (covectorAt β y)) x u =
        covectorAt α x (cov (fun y ↦ G.sharp y (covectorAt β y)) x u) +
          covectorAt β x (cov (fun y ↦ G.sharp y (covectorAt α y)) x u) := by
    let Y : ∀ y, TangentSpace I y := fun y ↦ G.sharp y (covectorAt α y)
    let Z : ∀ y, TangentSpace I y := fun y ↦ G.sharp y (covectorAt β y)
    have hY_md := mdifferentiableAt_sharp_covectorAt G hv hvs hα
    have hZ_md := mdifferentiableAt_sharp_covectorAt G hv hvs hβ
    rw [show (fun y ↦ G.spaceMetric y (covectorAt α y) (covectorAt β y)) = fun y ↦ g y (Y y) (Z y)
      from funext fun y ↦ (timelikeRiemannianMetric_sharp_spaceMetric G hv hvs y _ _).symm,
      hlc.isMetricCompatible.mvfderiv_eq hY_md hZ_md u]
    have heval {γ : RoughForm I M ℝ 1} {W : ∀ y, TangentSpace I y}
        (hW : MDiffAt (T% W) x) (h0 : ∀ y, G.clockForm y ![W y] = 0) :
        covectorAt γ x (cov W x u) = g x (cov W x u) (G.sharp x (covectorAt γ x)) := by
      rw [timelikeRiemannianMetric_apply, timelikeMetricAt_sharp_right, show G.clockForm x
        ![cov W x u] = 0 from by rw [← hτ_conn hW u, show (fun y ↦ G.clockForm y ![W y]) =
        fun _ ↦ (0 : ℝ) from funext h0, mvfderiv_const (0 : ℝ), zero_apply], mul_zero, sub_zero]
    have hB_anti : g x (B x (Z x) u) (Y x) + g x (B x (Y x) u) (Z x) = 0 := by
      have h1 :=
        two_g_connectionPerturbation_ker G hv hvs T Ω x (Z x) u (Y x) (G.clockForm_sharp x _)
      have h2 :=
        two_g_connectionPerturbation_ker G hv hvs T Ω x (Y x) u (Z x) (G.clockForm_sharp x _)
      rw [G.clockForm_sharp, zero_mul, add_zero] at h1 h2
      have hT_swap : covariantSpaceMetric G hv hvs x (T x (Z x) (Y x)) u +
          covariantSpaceMetric G hv hvs x (T x (Y x) (Z x)) u = 0 := by
        rw [hT_antisymm x (Z x) (Y x), map_neg, neg_apply, neg_add_cancel]
      have hΩ_mul := congrArg (G.clockForm x ![u] * ·) (show
        (Ω x ![Z x, Y x] - mextDeriv G.clockForm x ![Z x, Y x]) +
          (Ω x ![Y x, Z x] - mextDeriv G.clockForm x ![Y x, Z x]) = 0 by
        rw [alt₂_swap (Ω x), mextDeriv_apply_swap]; ring)
      dsimp only [B, g] at *; linarith
    rw [heval hZ_md (fun y ↦ G.clockForm_sharp y _), heval hY_md (fun y ↦ G.clockForm_sharp y _)]
    simp only [cov, CovariantDerivative.addOneForm_apply, add_apply, map_add]
    rw [g.apply_comm x (nablag Z x u) (Y x), g.apply_comm x (Y x) (nablag Z x u)]; linarith
  have hΩ_eq : newtonCoriolisForm G hv hvs cov = Ω := by
    ext x V; rw [show V = ![V 0, V 1] from by ext i; fin_cases i <;> rfl, newtonCoriolisForm_apply]
    set u := V 0; set w := V 1
    let u₀ := u - G.clockForm x ![u] • v x; let w₀ := w - G.clockForm x ![w] • v x
    have hcov_pair (a b : TangentSpace I x) : covariantSpaceMetric G hv hvs x (cov v x a) b =
        g x (nablag v x a) b + g x (B x (v x) a) (b - G.clockForm x ![b] • v x) := by
      rw [covariantSpaceMetric_apply, show G.clockForm x ![cov v x a] = 0 from by
          rw [← hτ_conn (hvs.mdifferentiable (by simp) x) a, show (fun y ↦ G.clockForm y ![v y]) =
            fun _ ↦ (1 : ℝ) from funext fun y ↦ hv y trivial, mvfderiv_const (1 : ℝ), zero_apply],
        zero_mul, sub_zero]
      simp only [cov, CovariantDerivative.addOneForm_apply, add_apply, map_add]; congr 1
      conv_lhs => rw [show b = G.clockForm x ![b] • v x + (b - G.clockForm x ![b] • v x) by abel]
      rw [map_add, map_smul, smul_eq_mul, g_connectionPerturbation_timelike,
        g.apply_comm x (v x) (nablag v x a), leviCivita_timelike_self_orthog, mul_zero, zero_add]
    rw [hcov_pair u w, hcov_pair w u]
    have h1 := two_g_connectionPerturbation_ker G hv hvs T Ω x (v x) u w₀
      (RoughForm.mem_ker.mp (mem_ker_proj G hv x w))
    have h2 := two_g_connectionPerturbation_ker G hv hvs T Ω x (v x) w u₀
      (RoughForm.mem_ker.mp (mem_ker_proj G hv x u))
    rw [hv x trivial, covariantSpaceMetric_timelike_right] at h1 h2
    have hT_cancel : (covariantSpaceMetric G hv hvs x (T x u (v x)) w₀ -
          covariantSpaceMetric G hv hvs x (T x (v x) w₀) u) -
        (covariantSpaceMetric G hv hvs x (T x w (v x)) u₀ -
          covariantSpaceMetric G hv hvs x (T x (v x) u₀) w) = 0 := by
      dsimp [u₀, w₀]; simp only [map_sub, map_smul, hTalt x (v x), smul_zero, sub_zero,
        covariantSpaceMetric_timelike_right]
      rw [hT_antisymm x u (v x), hT_antisymm x w (v x)]; simp only [map_neg, neg_apply]; ring
    have hΩ_diff :
        (G.clockForm x ![u] * (Ω x ![v x, w₀] - mextDeriv G.clockForm x ![v x, w₀]) +
            1 * (Ω x ![u, w₀] - mextDeriv G.clockForm x ![u, w₀])) -
          (G.clockForm x ![w] * (Ω x ![v x, u₀] - mextDeriv G.clockForm x ![v x, u₀]) +
            1 * (Ω x ![w, u₀] - mextDeriv G.clockForm x ![w, u₀])) =
          2 * (Ω x ![u, w] - mextDeriv G.clockForm x ![u, w]) := by
      dsimp [u₀, w₀]; simp only [alt₂_sub_right, alt₂_smul_right, alt₂_self]
      rw [alt₂_swap (Ω x) w u, alt₂_swap (Ω x) u (v x), alt₂_swap (Ω x) w (v x),
        mextDeriv_apply_swap G.clockForm x w u, mextDeriv_apply_swap G.clockForm x u (v x),
        mextDeriv_apply_swap G.clockForm x w (v x)]; ring
    have hdτ_eq :
        g x (nablag v x u) w - g x (nablag v x w) u = mextDeriv G.clockForm x ![u, w] := by
      rw [leviCivita_mextDeriv_clockForm G hv hvs x u w, g.apply_comm x w, g.apply_comm x u]
    dsimp only [B, g] at *; linarith
  exact ⟨cov, hcd, ⟨hτ_conn, hh_compat⟩, hT_eq, hΩ_eq⟩

/-- **Existence of torsion-free Galilei connections under absolute time**: when `dτ = 0`, any
smooth `2`-form `Ω` and smooth unit timelike vector field `v` determine a smooth torsion-free
Galilei connection with Newton--Coriolis form `Ω` with respect to `v`. -/
theorem exists_torsionFree_isGalileiConnection_of_newtonCoriolisForm [T2Space M]
    (G : GalileiManifold I M ⊤ n) (habs : G.HasAbsoluteTime)
    {v : ∀ y : M, TangentSpace I y} (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    (Ω : RoughForm I M ℝ 2) (hΩ : IsSmoothForm I (⊤ : ℕ∞) Ω) :
    ∃ cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x),
      CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧
        IsGalileiConnection G cov ∧ cov.torsion = 0 ∧ newtonCoriolisForm G hv hvs cov = Ω := by
  let V := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y
  obtain ⟨cov, hcd, hconn, hT, hΩ'⟩ :=
    exists_isGalileiConnection_of_torsion_newtonCoriolisForm G hv hvs 0 (contMDiff_zeroSection ℝ V)
      (fun _ _ ↦ rfl) (fun x u w ↦ by simp [show mextDeriv G.clockForm = 0 from habs, tau_zero])
      Ω hΩ
  exact ⟨cov, hcd, hconn, by ext x u w; exact hT x u w, hΩ'⟩

end ConnectionParametrization

section MassTorsionAndMilneBoost

omit [FiniteDimensional ℝ E] in
private lemma clockForm_sub_unit (G : GalileiManifold I M ⊤ n)
    {v v' : ∀ x : M, TangentSpace I x} (hv : G.IsUnitTimelike v) (hv' : G.IsUnitTimelike v')
    (x : M) : G.clockForm x ![v' x - v x] = 0 := by
  rw [← covectorAt_apply, map_sub, covectorAt_apply, covectorAt_apply, hv' x trivial,
    hv x trivial, sub_self]

/-- The **mass torsion** `da_v + Ω_v` of a Galilei connection `cov` with respect to a Bargmann form
`a` and unit timelike vector field `v` (Eq. 4.8). -/
def massTorsion (G : GalileiManifold I M ⊤ n) (a : BargmannForm (r := ⊤) G)
    {v : ∀ x : M, TangentSpace I x} (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) : RoughForm I M ℝ 2 :=
  mextDeriv (a.rep univ v) + newtonCoriolisForm G hv hvs cov

theorem massTorsion_def (G : GalileiManifold I M ⊤ n) (a : BargmannForm (r := ⊤) G)
    {v : ∀ x : M, TangentSpace I x} (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    massTorsion G a hv hvs cov = mextDeriv (a.rep univ v) + newtonCoriolisForm G hv hvs cov :=
  by rfl

@[simp]
theorem massTorsion_apply (G : GalileiManifold I M ⊤ n) (a : BargmannForm (r := ⊤) G)
    {v : ∀ x : M, TangentSpace I x} (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (x : M) (V : Fin 2 → TangentSpace I x) :
    massTorsion G a hv hvs cov x V =
      mextDeriv (a.rep univ v) x V + newtonCoriolisForm G hv hvs cov x V := by rfl

/-- **Milne-boost transformation of the covariant space metric `h_♭`**:
for `k := v' - v`, `h'_♭(u, w) = h_♭(u - τ(u) k, w - τ(w) k)`. -/
theorem covariantSpaceMetric_milneBoost (G : GalileiManifold I M ⊤ n)
    {v v' : ∀ x : M, TangentSpace I x} (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    (hv' : G.IsUnitTimelike v') (hv's : CMDiff ∞ (T% v')) (x : M) (u w : TangentSpace I x) :
    covariantSpaceMetric G hv' hv's x u w = covariantSpaceMetric G hv hvs x
      (u - G.clockForm x ![u] • (v' x - v x)) (w - G.clockForm x ![w] • (v' x - v x)) := by
  let k : TangentSpace I x := v' x - v x
  let P := ContinuousLinearMap.id ℝ (TangentSpace I x) - (covectorAt G.clockForm x).smulRight k
  have hP (z : TangentSpace I x) : P z = z - G.clockForm x ![z] • k := by simp [P]
  let B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ (covariantSpaceMetric G hv hvs x (P p)).comp P
      map_add' := fun _ _ ↦ by ext q; simp [map_add, add_apply]
      map_smul' := fun _ _ ↦ by ext q; simp [map_smul, smul_apply] }
  have hBv (p) : B p (v' x) = 0 := by
    change covariantSpaceMetric G hv hvs x (P p) (P (v' x)) = 0
    rw [hP (v' x), hv' x trivial, one_smul, show v' x - k = v x from by dsimp [k]; abel,
      covariantSpaceMetric_timelike_right]
  have hBsharp (p) (β : TangentSpace I x →L[ℝ] ℝ) :
      B p (G.sharp x β) = β p - β (v' x) * G.clockForm x ![p] := by
    change covariantSpaceMetric G hv hvs x (P p) (P (G.sharp x β)) = _
    rw [hP (G.sharp x β), G.clockForm_sharp, zero_smul, sub_zero, covariantSpaceMetric_sharp,
      show G.clockForm x ![P p] = G.clockForm x ![p] from by
        rw [hP, ← covectorAt_apply, map_sub, map_smul, smul_eq_mul, covectorAt_apply,
          covectorAt_apply, clockForm_sub_unit G hv hv' x, mul_zero, sub_zero],
      hP p, map_sub, map_smul, smul_eq_mul, show v' x = v x + k from by dsimp [k]; abel,
      map_add]; ring
  rw [← covariantSpaceMetric_unique G hv' hv's x B hBv hBsharp]
  change covariantSpaceMetric G hv hvs x (P u) (P w) = _; rw [hP, hP]

private lemma milneBoost_forms_smooth [T2Space M] (G : GalileiManifold I M ⊤ n)
    {v v' : ∀ x : M, TangentSpace I x} (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    (hv's : CMDiff ∞ (T% v')) :
    let k : ∀ y : M, TangentSpace I y := fun y ↦ v' y - v y
    let kFlat : RoughForm I M ℝ 1 := fun y ↦ ofCovectorAt (covariantSpaceMetric G hv hvs y (k y))
    let kNormSq : M → ℝ := fun y ↦ covariantSpaceMetric G hv hvs y (k y) (k y)
    IsSmoothForm I ∞ kFlat ∧ ContMDiff I 𝓘(ℝ, ℝ) ∞ kNormSq ∧
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y ↦ (1 / 2 : ℝ) * kNormSq y) ∧
      IsSmoothForm I ∞ (fun y ↦ kFlat y - ((1 / 2 : ℝ) * kNormSq y) • G.clockForm y) := by
  intro k kFlat kNormSq
  have hk_cov : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (covariantSpaceMetric G hv hvs y (k y))) :=
    (contMDiff_covariantSpaceMetric G hv hvs).clm_bundle_apply (hv's.sub_section hvs)
  have hkFlat_sm : IsSmoothForm I ∞ kFlat :=
    (isSmoothForm_ofSubsingleton_iff (I := I) (F := ℝ)).mpr hk_cov
  have hkNorm_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ kNormSq := fun x ↦
    contMDiffAt_of_trivial_section ((hk_cov.clm_bundle_apply (hv's.sub_section hvs)) x)
  have hhalf_fn := (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := (1 / 2 : ℝ))).mul hkNorm_sm
  exact ⟨hkFlat_sm, hkNorm_sm, hhalf_fn, hkFlat_sm.add (G.clockForm_smooth.fun_smul hhalf_fn).neg⟩

/-- **Milne-boost transformation of the Newton--Coriolis two-form**:
for any Galilei connection `cov` and smooth unit timelike vector fields `v, v'` with `k := v' - v`,
`Ω_{v'}(u, w) - Ω_v(u, w) = d(k_♭ - (1/2) h_♭(k, k) τ)(u, w) + (1/2) h_♭(k, k) dτ(u, w)`
`- h_♭(k, T(u, w))`. -/
theorem newtonCoriolisForm_milneBoost [T2Space M] (G : GalileiManifold I M ⊤ n)
    {v v' : ∀ x : M, TangentSpace I x} (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    (hv' : G.IsUnitTimelike v') (hv's : CMDiff ∞ (T% v'))
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hconn : IsGalileiConnection G cov) (x : M) (u w : TangentSpace I x) :
    let k : ∀ y : M, TangentSpace I y := fun y ↦ v' y - v y
    let kFlat : RoughForm I M ℝ 1 := fun y ↦ ofCovectorAt (covariantSpaceMetric G hv hvs y (k y))
    let kNormSq : M → ℝ := fun y ↦ covariantSpaceMetric G hv hvs y (k y) (k y)
    newtonCoriolisForm G hv' hv's cov x ![u, w] - newtonCoriolisForm G hv hvs cov x ![u, w] =
      mextDeriv (fun y ↦ kFlat y - ((1 / 2 : ℝ) * kNormSq y) • G.clockForm y) x ![u, w] +
        (1 / 2 : ℝ) * kNormSq x * mextDeriv G.clockForm x ![u, w] -
        covariantSpaceMetric G hv hvs x (k x) (cov.torsion x u w) := by
  intro k kFlat kNormSq
  obtain ⟨hkFlat_sm, hkNorm_sm, hhalf_fn, _⟩ := milneBoost_forms_smooth G hv hvs hv's
  have hk_md : MDiffAt (T% k) x := (hv's.sub_section hvs).mdifferentiable (by simp) x
  have hk_ker (y) : k y ∈ G.clockForm.ker y := RoughForm.mem_ker.mpr (clockForm_sub_unit G hv hv' y)
  let U := FiberBundle.extend E u; let W := FiberBundle.extend E w
  have hU_md := FiberBundle.mdifferentiableAt_extend I E u
  have hW_md := FiberBundle.mdifferentiableAt_extend I E w
  let h := covariantSpaceMetric G hv hvs
  have hboost (a b : TangentSpace I x) : covariantSpaceMetric G hv' hv's x (cov v' x a) b =
      h x (cov v x a) b + h x (cov k x a) b - G.clockForm x ![b] * h x (cov v x a) (k x) -
        G.clockForm x ![b] * h x (cov k x a) (k x) := by
    rw [covariantSpaceMetric_milneBoost G hv hvs hv' hv's x (cov v' x a) b,
      hconn.clockForm_cov_of_isUnitTimelike hv' (hv's.mdifferentiable (by simp) x) a,
      zero_smul, sub_zero, show cov v' x a = cov v x a + cov k x a from by
        rw [show v' = v + k from by ext y; dsimp [k]; abel,
          cov.isCovariantDerivativeOnUniv.add (hvs.mdifferentiable (by simp) x) hk_md, add_apply]]
    simp only [map_add, add_apply, map_sub, smul_eq_mul, map_smul, h]; dsimp [k]
    simp only [map_sub]; ring
  have hdk {Z : ∀ y : M, TangentSpace I y} (z : TangentSpace I x) (hz : Z x = z)
      (hZ : MDiffAt (T% Z) x) (a : TangentSpace I x) : mvfderiv I (fun y ↦ kFlat y ![Z y]) x a =
      h x (cov k x a) z + h x (k x) (cov Z x a) - G.clockForm x ![z] * h x (cov v x a) (k x) := by
    rw [show (fun y ↦ kFlat y ![Z y]) = fun y ↦ h y (k y) (Z y) from rfl,
      hconn.mvfderiv_covariantSpaceMetric hv hvs hk_md hZ a, RoughForm.mem_ker.mp (hk_ker x),
      zero_mul, sub_zero, hz, covariantSpaceMetric_symm G hv hvs x (cov v x a) (k x)]
  have hnorm_deriv (a : TangentSpace I x) :
      mvfderiv I (fun y ↦ (1 / 2 : ℝ) * kNormSq y) x a = h x (cov k x a) (k x) := by
    have hk2 := hconn.mvfderiv_covariantSpaceMetric_of_mem_ker hv hvs
      (hk_ker x) (hk_ker x) hk_md hk_md a
    rw [covariantSpaceMetric_symm G hv hvs x (k x) (cov k x a)] at hk2
    rw [show (fun y ↦ (1 / 2 : ℝ) * kNormSq y) = fun y ↦ (1 / 2 : ℝ) • kNormSq y from rfl,
      mvfderiv_const_smul (hkNorm_sm.mdifferentiable (by simp) x) (1 / 2 : ℝ), smul_apply,
      smul_eq_mul]; dsimp [kNormSq]; linarith
  have hd_half := mextDeriv_fun_smul_apply (hhalf_fn.mdifferentiable (by simp) x)
    (G.clockForm_smooth.contMDiff.mdifferentiable (by simp) x) u w
  rw [hnorm_deriv u, hnorm_deriv w] at hd_half
  have hdkFlat : mextDeriv kFlat x ![u, w] =
      mvfderiv I (fun y ↦ kFlat y ![W y]) x u - mvfderiv I (fun y ↦ kFlat y ![U y]) x w -
        h x (k x) (mlieBracket I U W x) := by
    have hm := mextDeriv_apply_one (hkFlat_sm.contMDiff.mdifferentiable (by simp) x) hU_md hW_md
    simp only [FiberBundle.extend_apply_self] at hm; exact hm
  have hT_uw : cov.torsion x u w = cov W x u - cov U x w - mlieBracket I U W x := by
    simpa only [U, W, FiberBundle.extend_apply_self] using cov.torsion_apply hU_md hW_md
  rw [show (fun y ↦ kFlat y - ((1 / 2 : ℝ) * kNormSq y) • G.clockForm y) =
      kFlat - fun y ↦ ((1 / 2 : ℝ) * kNormSq y) • G.clockForm y from rfl,
    newtonCoriolisForm_apply, newtonCoriolisForm_apply, hboost u w, hboost w u, DFunLike.congr_fun
      (mextDeriv_sub_of_isSmoothForm (hkFlat_sm.of_le (by simp))
        ((G.clockForm_smooth.fun_smul hhalf_fn).of_le (by simp)) x) ![u, w],
    ContinuousAlternatingMap.sub_apply, hdkFlat, hd_half,
    hdk w (FiberBundle.extend_apply_self E w) hW_md u,
    hdk u (FiberBundle.extend_apply_self E u) hU_md w, hT_uw,
    (covariantSpaceMetric G hv hvs x (k x)).map_sub,
    (covariantSpaceMetric G hv hvs x (k x)).map_sub]
  dsimp only [h, U, W, kNormSq, k]; ring

/-- **Boost invariance of mass torsion for torsion-free Galilei connections**: if `cov` is a
torsion-free Galilei connection, then `da_v + Ω_v` is independent of the choice of smooth unit
timelike vector field `v`. -/
theorem massTorsion_eq_of_torsion_eq_zero [T2Space M] (G : GalileiManifold I M ⊤ n)
    (a : BargmannForm (r := ⊤) G) {v v' : ∀ x : M, TangentSpace I x}
    (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    (hv' : G.IsUnitTimelike v') (hv's : CMDiff ∞ (T% v'))
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hconn : IsGalileiConnection G cov) (hT : cov.torsion = 0) :
    massTorsion G a hv' hv's cov = massTorsion G a hv hvs cov := by
  have ha_sm : IsSmoothForm I ∞ (a.rep univ v) := (isSmoothForm_def _ _).mpr
    (contMDiffOn_univ.mp (a.rep_smooth isOpen_univ (fun x _ ↦ hv x trivial) hvs.contMDiffOn))
  let k : ∀ y : M, TangentSpace I y := fun y ↦ v' y - v y
  let kFlat : RoughForm I M ℝ 1 := fun y ↦ ofCovectorAt (covariantSpaceMetric G hv hvs y (k y))
  let kNormSq : M → ℝ := fun y ↦ covariantSpaceMetric G hv hvs y (k y) (k y)
  obtain ⟨_, _, _, hdiff_sm⟩ := milneBoost_forms_smooth G hv hvs hv's
  have ha_law : a.rep univ v' =
      a.rep univ v - (fun y ↦ kFlat y - ((1 / 2 : ℝ) * kNormSq y) • G.clockForm y) := by
    ext x w
    let β : RoughForm I M ℝ 1 := fun y ↦ ofCovectorAt (-covariantSpaceMetric G hv hvs y (k y))
    have hβcov : covectorAt β x = -covariantSpaceMetric G hv hvs x (k x) := by ext z; simp [β]
    have hβs : G.sharp x (covectorAt β x) = v x - v' x := by
      apply (Module.evalEquiv ℝ (TangentSpace I x)).injective; ext α
      change α.toContinuousLinearMap (G.sharp x (covectorAt β x)) =
        α.toContinuousLinearMap (v x - v' x)
      rw [G.apply_sharp, G.spaceMetric_symm, ← G.apply_sharp, hβcov, neg_apply,
        covariantSpaceMetric_sharp, clockForm_sub_unit G hv hv' x, mul_zero, sub_zero]
      dsimp [k]; simp only [map_sub]; ring
    have hβv : β x ![v x] = 0 := by
      dsimp only [β]; rw [ofCovectorAt_apply]
      change -(covariantSpaceMetric G hv hvs x (k x) (v x)) = 0
      rw [covariantSpaceMetric_timelike_right, neg_zero]
    have hlaw := a.milne_boost_law isOpen_univ (mem_univ x) (fun y _ ↦ hv y trivial)
      (fun y _ ↦ hv' y trivial) hvs.contMDiffOn hv's.contMDiffOn hβv hβs
    rw [show G.spaceMetric x (covectorAt β x) (covectorAt β x) = kNormSq x from by
        rw [← G.apply_sharp, hβs, hβcov, neg_apply, show v x - v' x = -k x from by dsimp [k]; abel,
          map_neg, neg_neg]] at hlaw
    rw [hlaw, show w = ![w 0] from by ext i; fin_cases i; rfl]
    simp only [Pi.sub_apply, ContinuousAlternatingMap.coe_add, ContinuousAlternatingMap.coe_sub,
      ContinuousAlternatingMap.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      β, ofCovectorAt_apply, neg_apply, kFlat]; ring
  ext x V; rw [show V = ![V 0, V 1] from by ext i; fin_cases i <;> rfl,
    massTorsion_apply, massTorsion_apply]
  have hmb := newtonCoriolisForm_milneBoost G hv hvs hv' hv's hconn x (V 0) (V 1)
  rw [hconn.hasAbsoluteTime_of_torsion_eq_zero hT, hT] at hmb
  simp only [Pi.zero_apply, ContinuousAlternatingMap.coe_zero, zero_apply, mul_zero, add_zero,
    map_zero, sub_zero] at hmb
  have hda := DFunLike.congr_fun
    (mextDeriv_sub_of_isSmoothForm (ha_sm.of_le (by simp)) (hdiff_sm.of_le (by simp)) x) ![V 0, V 1]
  rw [← ha_law, ContinuousAlternatingMap.sub_apply] at hda; dsimp only [kFlat, kNormSq, k] at hda
  linarith

/-- **Uniqueness of Galilei connections from extended torsion (lines 961–965)**:
fixing a Bargmann form `a` (and smooth unit timelike field `v`), two Galilei connections with the
same torsion and the same mass torsion `da_v + Ω_v` agree on all differentiable vector fields. -/
theorem eq_of_isGalileiConnection_of_extendedTorsion_eq [T2Space M]
    (G : GalileiManifold I M ⊤ n) (a : BargmannForm (r := ⊤) G)
    {v : ∀ y : M, TangentSpace I y} (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    {cov₁ cov₂ : CovariantDerivative I E (fun y : M ↦ TangentSpace I y)}
    (hconn₁ : IsGalileiConnection G cov₁) (hconn₂ : IsGalileiConnection G cov₂)
    (hT : cov₁.torsion = cov₂.torsion)
    (hm : massTorsion G a hv hvs cov₁ = massTorsion G a hv hvs cov₂) :
    ∀ ⦃Y : ∀ y : M, TangentSpace I y⦄ ⦃x : M⦄, MDiffAt (T% Y) x → cov₁ Y x = cov₂ Y x :=
  eq_of_isGalileiConnection_of_torsion_eq_of_newtonCoriolisForm_eq hv hvs hconn₁ hconn₂ hT
    (add_left_cancel hm)

/-- **Vanishing difference from extended torsion**: two Galilei connections with the same torsion
and the same mass torsion have `cov₁.difference cov₂ = 0`. -/
theorem difference_eq_zero_of_isGalileiConnection_of_extendedTorsion_eq [T2Space M]
    (G : GalileiManifold I M ⊤ n) (a : BargmannForm (r := ⊤) G)
    {v : ∀ y : M, TangentSpace I y} (hv : G.IsUnitTimelike v) (hvs : CMDiff ∞ (T% v))
    {cov₁ cov₂ : CovariantDerivative I E (fun y : M ↦ TangentSpace I y)}
    (hconn₁ : IsGalileiConnection G cov₁) (hconn₂ : IsGalileiConnection G cov₂)
    (hT : cov₁.torsion = cov₂.torsion)
    (hm : massTorsion G a hv hvs cov₁ = massTorsion G a hv hvs cov₂) :
    cov₁.difference cov₂ = 0 :=
  difference_eq_zero_of_isGalileiConnection_of_torsion_eq_of_newtonCoriolisForm_eq hv hvs
    hconn₁ hconn₂ hT (add_left_cancel hm)

end MassTorsionAndMilneBoost

end Papers.arxiv_2402_05105
