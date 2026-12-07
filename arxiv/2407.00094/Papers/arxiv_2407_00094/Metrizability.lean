module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sjors Heefer, "Berwald m-Kropina spaces of
   arbitrary signature: Metrizability and Ricci-flatness", arXiv:2407.00094,
   https://arxiv.org/abs/2407.00094, DOI: https://doi.org/10.1063/5.0227285. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Finsler.BerwaldRicci
public import PaperLib.Geometry.Finsler.MKropinaBerwald
public import PaperLib.Geometry.PseudoRiemannian.ConformalMetric
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Data.List.TFAE
public import TauCeti.Geometry.Manifold.DeRham.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Geometry.Manifold.DeRham.SimplyConnected
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.DifferentialForm.LocalPrimitive
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction

/-!
# Metrizability of Berwald $m$-Kropina Spaces

This module formalizes Sections 2–4 of Sjors Heefer, *Berwald $m$-Kropina spaces of arbitrary
signature: Metrizability and Ricci-flatness* (`arXiv:2407.00094v2`), under standard Lean axioms.

## Formalized Results

1. **Lemma 3** (`lem:RicciTensors`, `lemma3_finslerRicciTensor_eq_symmetrization`): the
   Finsler-Ricci tensor of a Berwald space is the symmetrization of its affine Ricci tensor.
2. **Section 3.1 Berwald Condition** (Eqs. (15)–(16),
   `berwald_mKropina_iff_existsUnique_berwaldOneForm`): an $m$-Kropina space with $\dim M > 2$,
   $m \neq 0$, and nowhere-vanishing $b$ is Berwald iff there is a unique smooth $1$-form $f$
   satisfying the Berwald condition, with connection shift $\Delta\Gamma = -m\,C_g(f)$.
3. **Lemma 6** (`lem:ricci_general`, `lemma6_skewAffineRicci_eq`): the skew-symmetric part of the
   affine Ricci tensor equals $-\frac{mn}{2}\,\mathrm{d}f$.
4. **Proposition 8** (`prop:ab_cc_pre`, `prop8_alphaBeta_berwald_of_parallel`): an
   $(\alpha,\beta)$-metric with parallel $1$-form $b$ is Berwald and its affine connection
   coincides with the Levi-Civita connection of $g$.
5. **Theorem 7** (`theor:metrizability_main`, `theorem7_localMetrizability_tfae`,
   `theorem7_localMetrizability_explicit`): equivalence of local metrizability, symmetry of the
   affine Ricci tensor, and closedness of $f$, together with the explicit local metrization
   $\tilde a = e^{-2m\psi} a$ and parallel $1$-form $\tilde b = e^{-(1+m)\psi} b$.
6. **Corollary 9** (`prop:non-nullmetrizable`, `cor9_locallyMetrizable_of_nowhereNull`): every
   Berwald $m$-Kropina space with nowhere-null $b$ is locally metrizable.
7. **Corollary 10** (`prop:posdefmetrizable`, `cor10_locallyMetrizable_of_posDef`): every Berwald
   $m$-Kropina space with positive definite $g$ is locally metrizable.
8. **Proposition 13** (`prop:globmetr`, `prop13_globallyMetrizable_of_exact`): global exactness
   $f = \mathrm{d}\psi$ implies global metrizability via $\tilde a = e^{-2m\psi} a$ and
   $\tilde a$-parallel $\tilde b = e^{-(1+m)\psi} b$.
9. **Corollary 14** (`prop:non-nullmetrizable_global`, `cor14_globallyMetrizable_of_nowhereNull`):
   every Berwald $m$-Kropina space with nowhere-null $b$ is globally metrizable.
10. **Corollary 15** (`prop:posdefmetrizable_global`, `cor15_globallyMetrizable_of_posDef`): every
    Berwald $m$-Kropina space with positive definite $g$ is globally metrizable.
11. **Theorem 16** (`theor:metrizability_global`, `theorem16_globalMetrizability_tfae`,
    `theorem16_globalMetrizability_explicit`): when $H^1_{\mathrm{dR}}(M) = 0$, global
    metrizability, local metrizability, affine Ricci symmetry, and closedness of $f$ are
    equivalent, with global metrization $\tilde a = e^{-2m\psi} a$ and parallel
    $\tilde b = e^{-(1+m)\psi} b$.
12. **Corollary 17** (`cor17_simplyConnected_metrizability_tfae`): on a simply connected manifold
    $M$, $H^1_{\mathrm{dR}}(M) = 0$ and the four conditions of Theorem 16 are equivalent.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_00094

open Bundle CovariantDerivative FiberBundle FinslerGeometry Manifold Module Set TopologicalSpace
open TauCeti.Manifold (ContMDiffNondegenerateMetric christoffelMap contMDiffOn_symm_baseSet
  covariantDerivative_symm_apply_symm tangentSpaceOpenEquiv)
open scoped ContDiff Manifold Topology

/-! ### Internal Helpers for Conformal Rescaling, Open Restriction, and Exactness -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma mvfderiv_exp_const_mul {ψ : M → ℝ} {x : M} (hψ : MDiffAt ψ x) (r : ℝ)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ Real.exp (r * ψ y)) x u = r * Real.exp (r * ψ x) * mvfderiv I ψ x u := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (r * t)) (Real.exp (r * ψ x) * r) (ψ x) := by
    simpa using ((hasDerivAt_id (ψ x)).const_mul r).exp
  have hm := TauCeti.mvfderiv_comp_apply_of_differentiableAt
    (φ := fun t : ℝ ↦ Real.exp (r * t)) hd.differentiableAt hψ u
  change mvfderiv I ((fun t : ℝ ↦ Real.exp (r * t)) ∘ ψ) x u = _
  rw [hm, hd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
private lemma mKropinaMetric_rescale_exp
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (b : (x : M) → TangentSpace I x →L[ℝ] ℝ) (m : ℝ)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    {p : TangentBundle I M} (hb : 0 ≤ b p.proj p.snd) :
    let hφ : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Real.exp (-2 * m * ψ x)) :=
      Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hψ)
    let gT := g.rescale (fun x ↦ Real.exp (-2 * m * ψ x)) hφ (fun _ ↦ (Real.exp_pos _).ne')
    let bT : (x : M) → TangentSpace I x →L[ℝ] ℝ := fun x ↦ Real.exp (-(1 + m) * ψ x) • b x
    mKropinaMetric gT bT m p = mKropinaMetric g b m p := by
  intro hφ gT bT
  rw [mKropinaMetric_apply, mKropinaMetric_apply, manifoldAlpha_apply, manifoldAlpha_apply,
    manifoldBeta_apply, manifoldBeta_apply]
  simp only [gT, bT, ContMDiffNondegenerateMetric.rescale_apply, smul_apply, smul_eq_mul]
  have hexp_pos : 0 < Real.exp (-2 * m * ψ p.proj) := Real.exp_pos _
  have hsq : Real.sqrt (Real.exp (-2 * m * ψ p.proj)) = Real.exp (-m * ψ p.proj) := by
    rw [← Real.exp_half]; congr 1; ring
  rw [abs_mul, abs_of_pos hexp_pos, Real.sqrt_mul hexp_pos.le, hsq,
    Real.mul_rpow (Real.exp_pos _).le (Real.sqrt_nonneg _),
    Real.mul_rpow (Real.exp_pos _).le hb, ← Real.exp_mul, ← Real.exp_mul]
  have hcancel :
      Real.exp (-m * ψ p.proj * (1 + m)) * Real.exp (-(1 + m) * ψ p.proj * -m) = 1 := by
    rw [← Real.exp_add]
    have h0 : -m * ψ p.proj * (1 + m) + -(1 + m) * ψ p.proj * -m = 0 := by ring
    rw [h0, Real.exp_zero]
  calc
    Real.exp (-m * ψ p.proj * (1 + m)) * Real.sqrt |g p.proj p.snd p.snd| ^ (1 + m) *
        (Real.exp (-(1 + m) * ψ p.proj * -m) * b p.proj p.snd ^ (-m))
      = (Real.exp (-m * ψ p.proj * (1 + m)) * Real.exp (-(1 + m) * ψ p.proj * -m)) *
          (Real.sqrt |g p.proj p.snd p.snd| ^ (1 + m) * b p.proj p.snd ^ (-m)) := by ring
    _ = Real.sqrt |g p.proj p.snd p.snd| ^ (1 + m) * b p.proj p.snd ^ (-m) := by
        rw [hcancel, one_mul]

private lemma isLeviCivitaConnection_rescale_neg_two_mul
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : g.IsLeviCivitaConnection cov)
    {f : (x : M) → TangentSpace I x →L[ℝ] ℝ} (m : ℝ)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hdψ : ∀ x : M, mvfderiv I ψ x = f x) :
    let hφ : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Real.exp (-2 * m * ψ x)) :=
      Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hψ)
    (g.rescale (fun x ↦ Real.exp (-2 * m * ψ x)) hφ
        (fun _ ↦ (Real.exp_pos _).ne')).IsLeviCivitaConnection
      (cov.addOneForm ((-m) • g.conformalTwistForm f)) := by
  intro hφ
  have hψm : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ (-m) * ψ y) := contMDiff_const.mul hψ
  have hlc := hcov.rescale_exp hψm
  have hmet :
      g.rescale (fun y ↦ Real.exp (2 * ((-m) * ψ y)))
          (Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hψm))
          (fun _ ↦ (Real.exp_pos _).ne') =
        g.rescale (fun x ↦ Real.exp (-2 * m * ψ x)) hφ (fun _ ↦ (Real.exp_pos _).ne') := by
    ext x v w
    simp only [ContMDiffNondegenerateMetric.rescale_apply]
    congr 2; ring
  have htw : g.conformalTwistForm (mvfderiv I (fun y ↦ (-m) * ψ y)) =
      (-m) • g.conformalTwistForm f := by
    ext x u v
    have hd : mvfderiv I (fun y ↦ (-m) * ψ y) x = (-m) • f x := by
      have hm_eq : (fun y ↦ (-m) * ψ y) = (-m) • ψ := rfl
      rw [hm_eq, TauCeti.mvfderiv_const_smul_field, hdψ x]
    have hsm := g.conformalTwistForm_smul (fun _ : M ↦ -m) f x
    have harg : g.conformalTwistForm (mvfderiv I (fun y ↦ (-m) * ψ y)) x =
        g.conformalTwistForm ((fun _ : M ↦ -m) • f) x := by
      ext a c
      simp only [ContMDiffNondegenerateMetric.conformalTwistForm_apply, hd]
      rfl
    rw [harg, hsm]; rfl
  rwa [hmet, htw] at hlc

private lemma hom_conformalTwist_exp_smul_eq_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {b f : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    {m : ℝ} (hmkb : IsMKropinaBerwaldOneForm g cov b m f)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hdψ : ∀ x : M, mvfderiv I ψ x = f x) (x : M) :
    (cov.addOneForm ((-m) • g.conformalTwistForm f)).hom (CovariantDerivative.trivial ℝ)
      (fun y ↦ Real.exp (-(1 + m) * ψ y) • b y) x = 0 := by
  ext u v
  have hψ_at : MDiffAt ψ x := (hψ.mdifferentiable (by simp)) x
  have hexp_sm : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ Real.exp (-(1 + m) * ψ y)) :=
    Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hψ)
  rw [PseudoRiemannian.hom_trivial_smul_apply (cov.addOneForm ((-m) • g.conformalTwistForm f))
      ((hexp_sm.mdifferentiable (by simp)) x) ((hb.mdifferentiable (by simp)) x) u v,
    mvfderiv_exp_const_mul hψ_at (-(1 + m)) u, hdψ x,
    PseudoRiemannian.hom_addOneForm_conformalTwistForm_apply g cov f (-m)
      ((hb.mdifferentiable (by simp)) x) u v, isMKropinaBerwaldOneForm_iff.1 hmkb x u v]
  simp only [zero_apply]
  ring

private lemma hom_eq_of_covariantDerivative_eq
    {cov₁ cov₂ : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (heq : ∀ (σ : Π y : M, TangentSpace I y) (x : M), MDiffAt (T% σ) x → cov₁ σ x = cov₂ σ x)
    {β : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hβ : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] Bundle.Trivial M ℝ z) y (β y)) x) :
    cov₁.hom (CovariantDerivative.trivial ℝ) β x =
      cov₂.hom (CovariantDerivative.trivial ℝ) β x := by
  ext u v
  let V : Π y : M, TangentSpace I y := FiberBundle.extend E v
  have hV : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I E v
  rw [← FiberBundle.extend_apply_self E v,
    cov₁.hom_apply (CovariantDerivative.trivial ℝ) hβ hV u,
    cov₂.hom_apply (CovariantDerivative.trivial ℝ) hβ hV u, heq V x hV]

private lemma isLeviCivitaConnection_of_covariantDerivative_eq
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov₁ cov₂ : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (h₁ : g.IsLeviCivitaConnection cov₁) (ht₂ : cov₂.torsion = 0)
    (heq : ∀ (σ : Π y : M, TangentSpace I y) (x : M), MDiffAt (T% σ) x → cov₁ σ x = cov₂ σ x) :
    g.IsLeviCivitaConnection cov₂ := by
  refine ⟨?_, ht₂⟩
  rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
  intro x Y Z hY hZ v
  rw [← heq Y x hY, ← heq Z x hZ]
  exact h₁.isMetricCompatible.mvfderiv_eq hY hZ v

private lemma isBerwaldConnection_of_covariantDerivative_eq
    {A : Set (TangentBundle I M)} {F : TangentBundle I M → ℝ}
    {cov₁ cov₂ : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (h₁ : IsBerwaldConnection I A F cov₁) (ht₂ : cov₂.torsion = 0)
    (heq : ∀ (σ : Π y : M, TangentSpace I y) (x : M), MDiffAt (T% σ) x → cov₁ σ x = cov₂ σ x) :
    IsBerwaldConnection I A F cov₂ := by
  refine (isBerwaldConnection_iff I).2 ⟨ht₂, fun x₀ z y hz hy u ↦ ?_⟩
  rw [((isBerwaldConnection_iff I).1 h₁).2 x₀ z y hz hy u]
  let e := trivializationAt E (TangentSpace I) x₀
  let x := (extChartAt I x₀).symm z
  have hx : x ∈ e.baseSet :=
    TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet (interior_subset hz)
  have hσ : MDiffAt (T% (fun p : M ↦ e.symm p y)) x :=
    ((contMDiffOn_symm_baseSet (I := I) (n := 1) y).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e.open_baseSet.mem_nhds hx)
  have h1 := covariantDerivative_symm_apply_symm (Module.finBasis ℝ E)
    (cov₁.isCovariantDerivativeOn (s := e.baseSet)) hx y u
  have h2 := covariantDerivative_symm_apply_symm (Module.finBasis ℝ E)
    (cov₂.isCovariantDerivativeOn (s := e.baseSet)) hx y u
  have h3 := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L (e.symm x u))
    (heq (fun p ↦ e.symm p y) x hσ)
  have hsymm : e.symm x (christoffelMap (Module.finBasis ℝ E)
        (cov₁.isCovariantDerivativeOn (s := e.baseSet)) x y u) =
      e.symm x (christoffelMap (Module.finBasis ℝ E)
        (cov₂.isCovariantDerivativeOn (s := e.baseSet)) x y u) :=
    h1.symm.trans (h3.trans h2)
  simpa only [e.apply_mk_symm hx] using congrArg (fun w : TangentSpace I x ↦ (e ⟨x, w⟩).2) hsymm

omit [FiniteDimensional ℝ E] in
private lemma exists_local_ambient_extension_section (U : Opens M)
    {Y : Π y : U, TangentSpace I y} {x : U} (hY : MDiffAt (T% Y) x) :
    ∃ Z : Π z : M, TangentSpace I z, MDiffAt (T% Z) (x : M) ∧
      ∀ᶠ y in 𝓝 x, tangentSpaceOpenEquiv (I := I) y (Y y) = Z (y : M) := by
  classical
  let eU := trivializationAt E (TangentSpace I : U → Type _) x
  let eM := trivializationAt E (TangentSpace I : M → Type _) (x : M)
  let f₀ : U → E := fun y ↦ (eU ⟨y, Y y⟩).2
  let f : M → E := fun z ↦ if hz : z ∈ U then f₀ ⟨z, hz⟩ else 0
  have hf : MDiffAt f (x : M) := TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff.1 <| by
    rw [show f ∘ (Subtype.val : U → M) = f₀ from funext fun y ↦ dite_eq_left y.2]
    simpa only [mdifferentiableAt_section] using hY
  have hZ : MDiffAt (T% (fun z ↦ eM.symm z (f z))) (x : M) := by
    rw [mdifferentiableAt_section]
    refine hf.congr_of_eventuallyEq ?_
    filter_upwards [eM.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ (x : M))] with z hz
    exact congrArg Prod.snd (eM.apply_mk_symm hz (f z))
  refine ⟨fun z ↦ eM.symm z (f z), hZ, ?_⟩
  filter_upwards [eU.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ x),
    continuousAt_subtype_val.eventually (eM.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E _ (x : M))),
    TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) x]
    with y hyU hyM hs
  have hYeq : eU.symmL ℝ y (f₀ y) = Y y := by
    simpa only [f₀, eU.symmL_apply hyU] using eU.symm_apply_apply_mk hyU (Y y)
  dsimp only [f]; rw [← hYeq, hs (f₀ y), dite_eq_left y.2, eM.symmL_apply hyM]

private lemma isLeviCivitaConnection_restrict
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hg : g.IsLeviCivitaConnection cov) (U : Opens M) :
    (g.restrictOpenTangentSpace U).IsLeviCivitaConnection
      (PseudoRiemannian.restrictCovariantDerivative cov U) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine ⟨?_, PseudoRiemannian.restrictCovariantDerivative_torsion_eq_zero hg.torsion U⟩
  rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
  intro x Y Z hY hZ v
  obtain ⟨YM, hYM, hevY⟩ := exists_local_ambient_extension_section U hY
  obtain ⟨ZM, hZM, hevZ⟩ := exists_local_ambient_extension_section U hZ
  have hev_g : (fun y : U ↦ g.restrictOpenTangentSpace U y (Y y) (Z y)) =ᶠ[𝓝 x]
      (fun z ↦ g z (YM z) (ZM z)) ∘ (Subtype.val : U → M) := by
    filter_upwards [hevY, hevZ] with y hy hz; simp [hy, hz]
  have hlhs : mvfderiv I (fun y : U ↦ g.restrictOpenTangentSpace U y (Y y) (Z y)) x v =
      mvfderiv I (fun z ↦ g z (YM z) (ZM z)) (x : M) (tangentSpaceOpenEquiv (I := I) x v) := by
    rw [DFunLike.congr_fun hev_g.mvfderiv_eq v, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
    exact TauCeti.Manifold.mfderiv_comp_subtype_val_apply (I := 𝓘(ℝ))
      (f := fun z ↦ g z (YM z) (ZM z)) v
  rw [hlhs, hg.isMetricCompatible.mvfderiv_eq hYM hZM (tangentSpaceOpenEquiv (I := I) x v),
    ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
    ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
    PseudoRiemannian.restrictCovariantDerivative_apply_of_eventuallyEq cov U hY hYM hevY v,
    PseudoRiemannian.restrictCovariantDerivative_apply_of_eventuallyEq cov U hZ hZM hevZ v,
    hevY.self_of_nhds, hevZ.self_of_nhds, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] in
private lemma contMDiff_restrictOneForm
    {α : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (α y)))
    (U : Opens M) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y : U ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : U ↦ TangentSpace I z →L[ℝ] ℝ) y
        ((α (y : M)).comp (tangentSpaceOpenEquiv (I := I) y).toContinuousLinearMap)) := by
  let η : TauCeti.SmoothForm I M ℝ 1 :=
    ⟨fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1) (α x),
      (TauCeti.isSmoothForm_ofSubsingleton_iff.2 hα).mem_smoothBundleForms⟩
  have hpb : TauCeti.IsSmoothForm I ∞
      (TauCeti.SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val η).1 :=
    (TauCeti.SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val η).isSmoothForm
  have heq : (TauCeti.SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val η).1 =
      fun y : U ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1)
        ((α (y : M)).comp (tangentSpaceOpenEquiv (I := I) y).toContinuousLinearMap) := by
    ext y v
    simp only [TauCeti.SmoothForm.coe_mpullback, TauCeti.mpullback_apply, η,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
    have hval : (mfderiv% (Subtype.val : U → M) y) (v 0) = v 0 := by
      have h := TauCeti.Manifold.mfderiv_comp_subtype_val_apply (I := I) (f := id) (x := y) (v 0)
      rw [Function.id_comp, mfderiv_id] at h
      exact h
    rw [hval]
  rw [heq] at hpb
  exact TauCeti.isSmoothForm_ofSubsingleton_iff.1 hpb

private lemma sharp_restrictOneForm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (U : Opens M)
    (α : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : U) :
    (g.restrictOpenTangentSpace U).sharp x
        ((α (x : M)).comp (tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap) =
      (tangentSpaceOpenEquiv (I := I) x).symm (g.sharp (x : M) (α (x : M))) := by
  rw [eq_comm, (g.restrictOpenTangentSpace U).eq_sharp_iff]
  intro w
  rw [ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
    ContinuousLinearEquiv.apply_symm_apply, g.apply_sharp_apply]
  rfl

private lemma isMKropinaBerwaldOneForm_restrict
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {b f : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    {m : ℝ} (hmkb : IsMKropinaBerwaldOneForm g cov b m f) (U : Opens M) :
    IsMKropinaBerwaldOneForm (g.restrictOpenTangentSpace U)
      (PseudoRiemannian.restrictCovariantDerivative cov U)
      (fun y : U ↦ (b (y : M)).comp (tangentSpaceOpenEquiv (I := I) y).toContinuousLinearMap) m
      (fun y : U ↦ (f (y : M)).comp (tangentSpaceOpenEquiv (I := I) y).toContinuousLinearMap) := by
  rw [isMKropinaBerwaldOneForm_iff]
  intro x u v
  let bU : (y : U) → TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ (b (y : M)).comp (tangentSpaceOpenEquiv (I := I) y).toContinuousLinearMap
  have hbU : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y : U ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : U ↦ TangentSpace I z →L[ℝ] ℝ) y (bU y)) :=
    contMDiff_restrictOneForm hb U
  let V : Π y : U, TangentSpace I y := FiberBundle.extend E v
  have hV : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I E v
  have hVx : V x = v := FiberBundle.extend_apply_self E v
  obtain ⟨VM, hVM, hevV⟩ := exists_local_ambient_extension_section U hV
  have hev_b : (fun y : U ↦ bU y (V y)) =ᶠ[𝓝 x]
      (fun z : M ↦ b z (VM z)) ∘ (Subtype.val : U → M) := by
    filter_upwards [hevV] with y hy
    simp only [bU, Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, hy]
  have hmvf : mvfderiv I (fun y : U ↦ bU y (V y)) x u =
      mvfderiv I (fun z : M ↦ b z (VM z)) (x : M) (tangentSpaceOpenEquiv (I := I) x u) := by
    rw [DFunLike.congr_fun hev_b.mvfderiv_eq u, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
    exact TauCeti.Manifold.mfderiv_comp_subtype_val_apply (I := 𝓘(ℝ))
      (f := fun z : M ↦ b z (VM z)) u
  have hhomU : (PseudoRiemannian.restrictCovariantDerivative cov U).hom
        (CovariantDerivative.trivial ℝ) bU x u v =
      cov.hom (CovariantDerivative.trivial ℝ) b (x : M)
        (tangentSpaceOpenEquiv (I := I) x u) (tangentSpaceOpenEquiv (I := I) x v) := by
    rw [← hVx, (PseudoRiemannian.restrictCovariantDerivative cov U).hom_apply
        (CovariantDerivative.trivial ℝ) ((hbU.mdifferentiable (by simp)) x) hV u,
      CovariantDerivative.trivial_apply, hmvf,
      PseudoRiemannian.restrictCovariantDerivative_apply_of_eventuallyEq cov U hV hVM hevV u]
    have hVMx : VM (x : M) = tangentSpaceOpenEquiv (I := I) x (V x) := hevV.self_of_nhds.symm
    rw [← hVMx, cov.hom_apply (CovariantDerivative.trivial ℝ)
        ((hb.mdifferentiable (by simp)) (x : M)) hVM (tangentSpaceOpenEquiv (I := I) x u),
      CovariantDerivative.trivial_apply]
    simp only [bU, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  change (PseudoRiemannian.restrictCovariantDerivative cov U).hom
      (CovariantDerivative.trivial ℝ) bU x u v = _
  rw [hhomU, isMKropinaBerwaldOneForm_iff.1 hmkb (x : M) (tangentSpaceOpenEquiv (I := I) x u)
      (tangentSpaceOpenEquiv (I := I) x v),
    sharp_restrictOneForm, sharp_restrictOneForm,
    ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
    ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  rfl

private lemma restrictCovariantDerivative_conformalTwist_eq
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {f : (x : M) → TangentSpace I x →L[ℝ] ℝ} {m : ℝ}
    (hcov'_eq : ∀ (σ : Π y : M, TangentSpace I y) (x : M), MDiffAt (T% σ) x →
      cov' σ x = (cov.addOneForm ((-m) • g.conformalTwistForm f)) σ x)
    (U : Opens M) (Y : Π y : U, TangentSpace I y) (x : U) (hY : MDiffAt (T% Y) x) :
    let gU := g.restrictOpenTangentSpace U
    let fU : (y : U) → TangentSpace I y →L[ℝ] ℝ :=
      fun y ↦ (f (y : M)).comp (tangentSpaceOpenEquiv (I := I) y).toContinuousLinearMap
    let covU := PseudoRiemannian.restrictCovariantDerivative cov U
    PseudoRiemannian.restrictCovariantDerivative cov' U Y x =
      (covU.addOneForm ((-m) • gU.conformalTwistForm fU)) Y x := by
  intro gU fU covU
  obtain ⟨YM, hYM, hevY⟩ := exists_local_ambient_extension_section U hY
  ext u
  rw [PseudoRiemannian.restrictCovariantDerivative_apply_of_eventuallyEq cov' U hY hYM hevY u,
    hcov'_eq YM (x : M) hYM, CovariantDerivative.addOneForm_apply, add_apply, map_add,
    ← PseudoRiemannian.restrictCovariantDerivative_apply_of_eventuallyEq cov U hY hYM hevY u,
    CovariantDerivative.addOneForm_apply, add_apply]
  congr 1
  simp only [Pi.smul_apply, smul_apply, ContMDiffNondegenerateMetric.conformalTwistForm_apply,
    map_smul, map_sub, map_add, hevY.self_of_nhds.symm, ContinuousLinearEquiv.symm_apply_apply,
    sharp_restrictOneForm, gU, fU, ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply]
  rfl

private lemma covectorNormSqManifold_ne_zero_of_posDef
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb₀ : ∀ x : M, b x ≠ 0)
    (hpos : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < g x v v) :
    ∀ x : M, covectorNormSqManifold g b x ≠ 0 := fun x ↦ by
  have hsh : g.sharp x (b x) ≠ 0 := fun h0 ↦ hb₀ x <| ContinuousLinearMap.ext fun w ↦ by
    have h1 := g.apply_sharp_apply x (b x) w
    rw [h0, map_zero, zero_apply] at h1
    exact h1.symm
  rw [covectorNormSqManifold_apply]
  exact (hpos x (g.sharp x (b x)) hsh).ne'

private lemma contMDiff_log_sqrt_abs_covectorNormSq
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hν : ∀ x : M, covectorNormSqManifold g b x ≠ 0) :
    ContMDiff I 𝓘(ℝ) ∞
      (fun y ↦ Real.log (Real.sqrt |covectorNormSqManifold g b y|)) := by
  have hfun : (fun y ↦ Real.log (Real.sqrt |covectorNormSqManifold g b y|)) =
      (fun t : ℝ ↦ Real.log t / 2) ∘ covectorNormSqManifold g b := by
    ext y; simp only [Function.comp_apply, Real.log_sqrt (abs_nonneg _), Real.log_abs]
  rw [hfun]
  intro x
  have hlog : ContDiffAt ℝ ∞ (fun t : ℝ ↦ Real.log t / 2) (covectorNormSqManifold g b x) :=
    (Real.contDiffAt_log.2 (hν x)).div_const 2
  exact hlog.contMDiffAt.comp x (contMDiff_covectorNormSqManifold g hb x)

omit [FiniteDimensional ℝ E] in
private lemma exists_global_primitive_of_subsingleton_deRhamCohomology
    (hH1 : Subsingleton (TauCeti.deRhamCohomology I M 1))
    {f : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hf : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (f y)))
    (hclosed : ∀ x : M, TauCeti.mextDeriv (fun y ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1) (f y)) x = 0) :
    ∃ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ψ ∧ ∀ x : M, mvfderiv I ψ x = f x := by
  let η : TauCeti.SmoothForm I M ℝ 1 :=
    ⟨fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1) (f y),
      (TauCeti.isSmoothForm_ofSubsingleton_iff.2 hf).mem_smoothBundleForms⟩
  have hη_closed : η ∈ TauCeti.closedForms I M 1 :=
    (TauCeti.mem_closedForms I η).mpr (funext hclosed)
  have hη_exact : η ∈ TauCeti.exactForms I M 1 :=
    (TauCeti.deRhamCohomology.mk_eq_zero_iff I 1 ⟨η, hη_closed⟩).mp (Subsingleton.elim _ 0)
  obtain ⟨ψ, hψ, hdψ⟩ := TauCeti.exists_contMDiff_mextDeriv_eq_of_mem_exactForms I hη_exact
  refine ⟨ψ, hψ, fun x ↦ ?_⟩
  ext u
  have h1 := congrArg (fun α : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ ↦ α ![u]) (congrFun hdψ x)
  simpa only [TauCeti.mextDeriv_ofFunction, η, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    Matrix.cons_val_zero] using h1

end Helpers

/-! ### 1. Lemma 3, Berwald Condition, Lemma 6, and Proposition 8 -/

section CoreResults

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Lemma 3 (`lem:RicciTensors`)**: the Finsler-Ricci tensor of a Berwald space is the
symmetrization `2⁻¹ * (cov'.ricciTensor x u v + cov'.ricciTensor x v u)` of its affine Ricci
tensor. -/
theorem lemma3_finslerRicciTensor_eq_symmetrization [T2Space M] [I.Boundaryless]
    {A : Set (TangentBundle I M)} {F : TangentBundle I M → ℝ}
    (hA : IsConicSubbundle I A)
    {cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov' ∞]
    (hcov' : IsBerwaldConnection I A F cov')
    {x : M} {y : TangentSpace I x} (hy : (⟨x, y⟩ : TangentBundle I M) ∈ A)
    (u v : TangentSpace I x) :
    finslerRicciTensor I F x y u v =
      2⁻¹ * (cov'.ricciTensor x u v + cov'.ricciTensor x v u) := by
  simpa [one_div] using hcov'.finslerRicciTensor_eq_half_ricciTensor_add hA hy u v

/-- **Section 3.1 Berwald Condition (Eqs. (15)–(16))**: an `m`-Kropina metric with `dim M > 2`,
`m ≠ 0`, and nowhere-vanishing `b` is Berwald if and only if there exists a unique smooth `1`-form
`f` satisfying `IsMKropinaBerwaldOneForm g cov b m f`, in which case every Berwald connection
`cov'` satisfies `cov'.difference cov = (-m) • g.conformalTwistForm f`. -/
theorem berwald_mKropina_iff_existsUnique_berwaldOneForm [T2Space M] [I.Boundaryless]
    (hdim : 2 < Module.finrank ℝ E) {m : ℝ} (hm : m ≠ 0)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hb₀ : ∀ x : M, b x ≠ 0)
    {A : Set (TangentBundle I M)}
    (hA : IsManifoldFinslerMetric I A (mKropinaMetric g b m))
    (hdom : ∀ p ∈ A, g p.proj p.snd p.snd ≠ 0 ∧ 0 < b p.proj p.snd) :
    IsBerwaldMetric I A (mKropinaMetric g b m) ↔
      ∃! f : (x : M) → TangentSpace I x →L[ℝ] ℝ,
        ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (f y)) ∧
        IsMKropinaBerwaldOneForm g cov b m f ∧
        ∀ cov' : CovariantDerivative I E (TangentSpace I : M → Type _),
          IsBerwaldConnection I A (mKropinaMetric g b m) cov' →
            cov'.difference cov = (-m) • g.conformalTwistForm f := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  constructor
  · intro hB
    obtain ⟨cov₀, hcov₀_sm, hcov₀⟩ := (isBerwaldMetric_iff I).1 hB
    let _ := hcov₀_sm
    obtain ⟨f, hmkb, huniq, hf_sm, hD_eq, _⟩ :=
      existsUnique_isMKropinaBerwaldOneForm_of_isBerwaldConnection hdim hm hcov hb hb₀ hA hdom hcov₀
    refine ⟨f, ⟨hf_sm, hmkb, fun cov' hcov' ↦ ?_⟩, fun f' ⟨_, hmkb', _⟩ ↦ huniq f' hmkb'⟩
    rw [← hD_eq]
    ext x v u
    rw [CovariantDerivative.difference_apply_eq_extend,
      CovariantDerivative.difference_apply_eq_extend]
    have hV : MDiffAt (T% (FiberBundle.extend E v)) x := FiberBundle.mdifferentiableAt_extend I E v
    rw [hcov'.covariantDerivative_eq hA hcov₀ hV]
  · rintro ⟨f, ⟨hf_sm, hmkb, _⟩, _⟩
    exact isBerwaldMetric_mKropinaMetric_of_isMKropinaBerwaldOneForm hcov hb hf_sm hmkb hA hdom

/-- **Lemma 6 (`lem:ricci_general`)**: for a Berwald `m`-Kropina space with Berwald `1`-form `f`,
the skew-symmetric part of the affine Ricci tensor is `-(m * dim M / 2) * df`. -/
theorem lemma6_skewAffineRicci_eq [T2Space M] [I.Boundaryless]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {b f : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hf : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (f y)))
    {m : ℝ} (hmkb : IsMKropinaBerwaldOneForm g cov b m f)
    {A : Set (TangentBundle I M)}
    (hA : IsManifoldFinslerMetric I A (mKropinaMetric g b m))
    (hdom : ∀ p ∈ A, g p.proj p.snd p.snd ≠ 0 ∧ 0 < b p.proj p.snd)
    {cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov' ∞]
    (hcov' : IsBerwaldConnection I A (mKropinaMetric g b m) cov')
    (x : M) (u v : TangentSpace I x) :
    2⁻¹ * (cov'.ricciTensor x v u - cov'.ricciTensor x u v) =
      -(m * (Module.finrank ℝ E : ℝ) / 2) *
        TauCeti.mextDeriv (fun y ↦
          ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1) (f y))
          x ![u, v] :=
  hcov'.mKropina_skewRicci_eq hcov hb hf hmkb hA hdom x u v

/-- **Proposition 8 (`prop:ab_cc_pre`)**: an `(α, β)`-metric `manifoldAlphaBeta g b φ` whose
`1`-form `b` is parallel with respect to the Levi-Civita connection `cov` of `g` is Berwald, and
its affine connection coincides with `cov`. -/
theorem prop8_alphaBeta_berwald_of_parallel [I.Boundaryless]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hpar : ∀ x : M, cov.hom (CovariantDerivative.trivial ℝ) b x = 0)
    {A : Set (TangentBundle I M)} {φ : ℝ → ℝ}
    (hA : IsManifoldFinslerMetric I A (manifoldAlphaBeta g b φ))
    {V : Set ℝ} (hV : IsOpen V) (hφ : DifferentiableOn ℝ φ V)
    (hg₀ : ∀ p ∈ A, g p.proj p.snd p.snd ≠ 0)
    (hV₀ : ∀ p ∈ A, manifoldBeta b p / manifoldAlpha g p ∈ V) :
    IsBerwaldMetric I A (manifoldAlphaBeta g b φ) ∧
      IsBerwaldConnection I A (manifoldAlphaBeta g b φ) cov ∧
      ∀ (cov' : CovariantDerivative I E (TangentSpace I : M → Type _)),
        IsBerwaldConnection I A (manifoldAlphaBeta g b φ) cov' →
          ∀ (σ : Π y : M, TangentSpace I y) (x : M), MDiffAt (T% σ) x → cov' σ x = cov σ x := by
  have hberw : IsBerwaldConnection I A (manifoldAlphaBeta g b φ) cov :=
    isBerwaldConnection_manifoldAlphaBeta_of_isParallel hcov hb hpar hA hV hφ hg₀ hV₀
  exact ⟨(isBerwaldMetric_iff I).2 ⟨cov, inferInstance, hberw⟩, hberw,
    fun _ hcov' _ _ hσ ↦ hcov'.covariantDerivative_eq hA hberw hσ⟩

end CoreResults

/-! ### 2. Global Exactness Metrization (Proposition 13) and Local Metrizability (Theorem 7) -/

section MetrizabilityMain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- **Proposition 13 (`prop:globmetr`)**: if the Berwald `1`-form `f` of an `m`-Kropina space is
globally exact (`f = dψ`), then `F` is globally metrizable, explicitly metrized by
`gT = e^{-2mψ} g`, with `bT = e^{-(1+m)ψ} b` parallel with respect to `gT` and
`mKropinaMetric gT bT m = mKropinaMetric g b m` on `A`. -/
theorem prop13_globallyMetrizable_of_exact [I.Boundaryless]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {b f : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    {m : ℝ} (hmkb : IsMKropinaBerwaldOneForm g cov b m f)
    {A : Set (TangentBundle I M)}
    (hA : IsManifoldFinslerMetric I A (mKropinaMetric g b m))
    (hdom : ∀ p ∈ A, g p.proj p.snd p.snd ≠ 0 ∧ 0 < b p.proj p.snd)
    (hexact : ∃ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ψ ∧ ∀ x : M, mvfderiv I ψ x = f x) :
    IsMetrizableBerwald I A (mKropinaMetric g b m) ∧
      ∃ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ),
        (∀ x : M, mvfderiv I ψ x = f x) ∧
        let hφ : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Real.exp (-2 * m * ψ x)) :=
          Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hψ)
        let gT := g.rescale (fun x ↦ Real.exp (-2 * m * ψ x)) hφ (fun _ ↦ (Real.exp_pos _).ne')
        let bT : (x : M) → TangentSpace I x →L[ℝ] ℝ :=
          fun x ↦ Real.exp (-(1 + m) * ψ x) • b x
        (∀ p ∈ A, mKropinaMetric gT bT m p = mKropinaMetric g b m p) ∧
        (∀ x : M, gT.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) bT x = 0) ∧
        IsBerwaldConnection I A (mKropinaMetric g b m) gT.leviCivitaConnection ∧
        ∀ cov' : CovariantDerivative I E (TangentSpace I : M → Type _),
          IsBerwaldConnection I A (mKropinaMetric g b m) cov' → gT.IsLeviCivitaConnection cov' := by
  obtain ⟨ψ, hψ, hdψ⟩ := hexact
  have hf_sm : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (f y)) := by
    have hd := hψ.contMDiff_totalSpaceMk_mvfderiv (n := ∞)
    exact hd.congr fun y ↦ by rw [hdψ y]
  let hφ : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Real.exp (-2 * m * ψ x)) :=
    Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hψ)
  let gT := g.rescale (fun x ↦ Real.exp (-2 * m * ψ x)) hφ (fun _ ↦ (Real.exp_pos _).ne')
  let bT : (x : M) → TangentSpace I x →L[ℝ] ℝ := fun x ↦ Real.exp (-(1 + m) * ψ x) • b x
  let covT := cov.addOneForm ((-m) • g.conformalTwistForm f)
  have _ : ContMDiffCovariantDerivative covT ∞ :=
    PseudoRiemannian.contMDiffCovariantDerivative_addOneForm_conformalTwistForm g cov hf_sm (-m)
  have hberw : IsBerwaldConnection I A (mKropinaMetric g b m) covT :=
    isBerwaldConnection_mKropinaMetric_of_isMKropinaBerwaldOneForm hcov hb hmkb hA hdom
  have hlc : gT.IsLeviCivitaConnection covT :=
    isLeviCivitaConnection_rescale_neg_two_mul hcov m hψ hdψ
  have hmet : IsMetrizableBerwald I A (mKropinaMetric g b m) :=
    (isMetrizableBerwald_iff I).2
      ⟨covT, inferInstance, hberw, isMetrizableConnection_iff.2 ⟨gT, hlc⟩⟩
  have hbT_sm : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (bT y)) :=
    (Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hψ)).smul_section hb
  have hlc_eq : ∀ (σ : Π y : M, TangentSpace I y) (x : M), MDiffAt (T% σ) x →
      gT.leviCivitaConnection σ x = covT σ x := fun σ x hσ ↦
    ContinuousLinearMap.ext fun v ↦
      gT.isLeviCivitaConnection_leviCivitaConnection.uniqueness hlc hσ v
  refine ⟨hmet, ψ, hψ, hdψ, fun p hp ↦ mKropinaMetric_rescale_exp g b m hψ (hdom p hp).2.le,
    fun x ↦ ?_, ?_, fun cov' hcov' ↦ ?_⟩
  · rw [hom_eq_of_covariantDerivative_eq hlc_eq ((hbT_sm.mdifferentiable (by simp)) x)]
    exact hom_conformalTwist_exp_smul_eq_zero hb hmkb hψ hdψ x
  · exact isBerwaldConnection_of_covariantDerivative_eq hberw
      gT.isLeviCivitaConnection_leviCivitaConnection.torsion
      (fun σ x hσ ↦ (hlc_eq σ x hσ).symm)
  · exact isLeviCivitaConnection_of_covariantDerivative_eq hlc
      ((isBerwaldConnection_iff I).1 hcov').1
      (fun σ x hσ ↦ hberw.covariantDerivative_eq hA hcov' hσ)

private theorem localMetrization_of_closed [I.Boundaryless]
    (hdim : 2 < Module.finrank ℝ E) {m : ℝ} (hm : m ≠ 0)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {b f : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hb₀ : ∀ x : M, b x ≠ 0)
    (hmkb : IsMKropinaBerwaldOneForm g cov b m f)
    {A : Set (TangentBundle I M)}
    (hA : IsManifoldFinslerMetric I A (mKropinaMetric g b m))
    (hdom : ∀ p ∈ A, g p.proj p.snd p.snd ≠ 0 ∧ 0 < b p.proj p.snd)
    {cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov' ∞]
    (hcov' : IsBerwaldConnection I A (mKropinaMetric g b m) cov')
    (hclosed : ∀ x : M, TauCeti.mextDeriv (fun y ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1) (f y)) x = 0)
    (x₀ : M) :
    ∃ (U : Opens M) (_ : x₀ ∈ U) (ψ : U → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ),
      (∀ x : U, mvfderiv I ψ x =
        (f (x : M)).comp (tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap) ∧
      let hφ : ContMDiff I 𝓘(ℝ) ∞ (fun x : U ↦ Real.exp (-2 * m * ψ x)) :=
        Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hψ)
      let gT := (g.restrictOpenTangentSpace U).rescale
        (fun x : U ↦ Real.exp (-2 * m * ψ x)) hφ (fun _ ↦ (Real.exp_pos _).ne')
      let bT : (x : U) → TangentSpace I x →L[ℝ] ℝ :=
        fun x ↦ Real.exp (-(1 + m) * ψ x) •
          ((b (x : M)).comp (tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap)
      (∀ p : TangentBundle I U,
        (⟨(p.proj : M), tangentSpaceOpenEquiv (I := I) p.proj p.snd⟩ : TangentBundle I M) ∈ A →
          mKropinaMetric gT bT m p =
            mKropinaMetric g b m
              ⟨(p.proj : M), tangentSpaceOpenEquiv (I := I) p.proj p.snd⟩) ∧
      (∀ x : U, gT.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) bT x = 0) ∧
      gT.IsLeviCivitaConnection (PseudoRiemannian.restrictCovariantDerivative cov' U) ∧
      (∀ (Y : Π y : U, TangentSpace I y) (x : U), MDiffAt (T% Y) x →
        gT.leviCivitaConnection Y x =
          PseudoRiemannian.restrictCovariantDerivative cov' U Y x) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨f₀, hmkb₀, huniq₀, hf₀_sm, _, hcov'_eq₀⟩ :=
    existsUnique_isMKropinaBerwaldOneForm_of_isBerwaldConnection hdim hm hcov hb hb₀ hA hdom hcov'
  have hff₀ : f = f₀ := huniq₀ f hmkb
  subst hff₀
  have hφ_sm : TauCeti.IsSmoothForm I ∞ (fun y ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1) (f y)) :=
    TauCeti.isSmoothForm_ofSubsingleton_iff.2 hf₀_sm
  obtain ⟨ψM, hψM, U₀, hx₀U, hprim⟩ :=
    TauCeti.exists_contMDiff_isPrimitiveOn (r := ⊤) le_top hφ_sm (funext hclosed) x₀
  let U : Opens M := ⟨U₀, hprim.isOpen⟩
  let ψ : U → ℝ := ψM ∘ (Subtype.val : U → M)
  have hψ : ContMDiff I 𝓘(ℝ) ∞ ψ := hψM.comp contMDiff_subtype_val
  let fU : (x : U) → TangentSpace I x →L[ℝ] ℝ :=
    fun x ↦ (f (x : M)).comp (tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap
  let bU : (x : U) → TangentSpace I x →L[ℝ] ℝ :=
    fun x ↦ (b (x : M)).comp (tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap
  let gU := g.restrictOpenTangentSpace U
  let covU := PseudoRiemannian.restrictCovariantDerivative cov U
  let cov'U := PseudoRiemannian.restrictCovariantDerivative cov' U
  have hdψ : ∀ x : U, mvfderiv I ψ x = fU x := fun x ↦ by
    ext v
    have h1 := TauCeti.Manifold.mfderiv_comp_subtype_val_apply (I := 𝓘(ℝ)) (f := ψM) (x := x) v
    have h2 := congrArg (fun α : TangentSpace I (x : M) [⋀^Fin 1]→L[ℝ] ℝ ↦
        α ![tangentSpaceOpenEquiv (I := I) x v]) (hprim.mextDeriv_eq (x : M) x.2)
    rw [TauCeti.mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero] at h2
    simp only [fU, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [← h2, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
    exact h1
  let hφ : ContMDiff I 𝓘(ℝ) ∞ (fun x : U ↦ Real.exp (-2 * m * ψ x)) :=
    Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hψ)
  let gT := gU.rescale (fun x : U ↦ Real.exp (-2 * m * ψ x)) hφ (fun _ ↦ (Real.exp_pos _).ne')
  let bT : (x : U) → TangentSpace I x →L[ℝ] ℝ := fun x ↦ Real.exp (-(1 + m) * ψ x) • bU x
  have hcovU : gU.IsLeviCivitaConnection covU := isLeviCivitaConnection_restrict hcov U
  have hbU_sm : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y : U ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : U ↦ TangentSpace I z →L[ℝ] ℝ) y (bU y)) :=
    contMDiff_restrictOneForm hb U
  have hbT_sm : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y : U ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : U ↦ TangentSpace I z →L[ℝ] ℝ) y (bT y)) :=
    (Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hψ)).smul_section hbU_sm
  have hmkbU : IsMKropinaBerwaldOneForm gU covU bU m fU :=
    isMKropinaBerwaldOneForm_restrict hb hmkb₀ U
  let covTU := covU.addOneForm ((-m) • gU.conformalTwistForm fU)
  have hlc_covTU : gT.IsLeviCivitaConnection covTU :=
    isLeviCivitaConnection_rescale_neg_two_mul hcovU m hψ hdψ
  have hcov'U_eq : ∀ (Y : Π y : U, TangentSpace I y) (x : U), MDiffAt (T% Y) x →
      cov'U Y x = covTU Y x :=
    restrictCovariantDerivative_conformalTwist_eq hcov'_eq₀ U
  have hlc_cov'U : gT.IsLeviCivitaConnection cov'U :=
    isLeviCivitaConnection_of_covariantDerivative_eq hlc_covTU
      (PseudoRiemannian.restrictCovariantDerivative_torsion_eq_zero
        ((isBerwaldConnection_iff I).1 hcov').1 U)
      (fun Y x hY ↦ (hcov'U_eq Y x hY).symm)
  have hlc_eq : ∀ (Y : Π y : U, TangentSpace I y) (x : U), MDiffAt (T% Y) x →
      gT.leviCivitaConnection Y x = covTU Y x := fun Y x hY ↦
    ContinuousLinearMap.ext fun v ↦
      gT.isLeviCivitaConnection_leviCivitaConnection.uniqueness hlc_covTU hY v
  refine ⟨U, hx₀U, ψ, hψ, hdψ, fun p hp ↦ ?_, fun x ↦ ?_, hlc_cov'U, fun Y x hY ↦ ?_⟩
  · have hb_pos : 0 ≤ bU p.proj p.snd := (hdom _ hp).2.le
    rw [mKropinaMetric_rescale_exp gU bU m hψ hb_pos, mKropinaMetric_apply, mKropinaMetric_apply,
      manifoldAlpha_apply, manifoldAlpha_apply, manifoldBeta_apply, manifoldBeta_apply]
    simp only [gU, bU, ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  · rw [hom_eq_of_covariantDerivative_eq hlc_eq ((hbT_sm.mdifferentiable (by simp)) x)]
    exact hom_conformalTwist_exp_smul_eq_zero hbU_sm hmkbU hψ hdψ x
  · rw [hlc_eq Y x hY, ← hcov'U_eq Y x hY]

/-- **Theorem 7 (`theor:metrizability_main`, equivalence)**: for a Berwald `m`-Kropina space with
`dim M > 2`, `m ≠ 0`, and nowhere-vanishing `b`, the following are equivalent:
1. `F` is locally metrizable (`IsLocallyMetrizableBerwald`),
2. the affine Ricci tensor of `cov'` is symmetric,
3. the Berwald `1`-form `f` is closed (`df = 0`). -/
theorem theorem7_localMetrizability_tfae [I.Boundaryless]
    (hdim : 2 < Module.finrank ℝ E) {m : ℝ} (hm : m ≠ 0)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {b f : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hb₀ : ∀ x : M, b x ≠ 0)
    (hmkb : IsMKropinaBerwaldOneForm g cov b m f)
    {A : Set (TangentBundle I M)}
    (hA : IsManifoldFinslerMetric I A (mKropinaMetric g b m))
    (hdom : ∀ p ∈ A, g p.proj p.snd p.snd ≠ 0 ∧ 0 < b p.proj p.snd)
    {cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov' ∞]
    (hcov' : IsBerwaldConnection I A (mKropinaMetric g b m) cov') :
    List.TFAE
      [ IsLocallyMetrizableBerwald I A (mKropinaMetric g b m),
        ∀ (x : M) (u v : TangentSpace I x), cov'.ricciTensor x u v = cov'.ricciTensor x v u,
        ∀ x : M, TauCeti.mextDeriv (fun y ↦
          ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1) (f y))
          x = 0 ] := by
  obtain ⟨f₀, _, huniq₀, hf₀_sm, _, _⟩ :=
    existsUnique_isMKropinaBerwaldOneForm_of_isBerwaldConnection hdim hm hcov hb hb₀ hA hdom hcov'
  have hff₀ : f = f₀ := huniq₀ f hmkb
  subst hff₀
  tfae_have 1 → 2 := fun hloc x u v ↦
    ((isLocallyMetrizableBerwald_iff_of_isBerwaldConnection hA hcov').1 hloc).ricciTensor_comm x u v
  tfae_have 2 → 3 := fun hsym x ↦ by
    ext v
    have hv : v = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hv]
    have hskew := lemma6_skewAffineRicci_eq hcov hb hf₀_sm hmkb hA hdom hcov' x (v 0) (v 1)
    rw [hsym x (v 1) (v 0), sub_self, mul_zero] at hskew
    have hdim_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcoef_ne : -(m * (Module.finrank ℝ E : ℝ) / 2) ≠ 0 :=
      neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hm hdim_ne) two_ne_zero)
    exact (mul_eq_zero.mp hskew.symm).resolve_left hcoef_ne
  tfae_have 3 → 1 := fun hclosed ↦
    (isLocallyMetrizableBerwald_iff_of_isBerwaldConnection hA hcov').2 <|
      isLocallyMetrizableConnection_iff.2 fun x₀ ↦ by
        obtain ⟨U, hx₀U, ψ, hψ, _, _, _, hlc, _⟩ :=
          localMetrization_of_closed hdim hm hcov hb hb₀ hmkb hA hdom hcov' hclosed x₀
        exact ⟨U, hx₀U, _, hlc⟩
  tfae_finish

/-- **Theorem 7 (`theor:metrizability_main`, explicit local metrization)**: whenever a Berwald
`m`-Kropina space (`dim M > 2`, `m ≠ 0`, nowhere-vanishing `b`) is locally metrizable, around
every point `x₀ : M` there are an open neighborhood `U` of `x₀` and a smooth function `ψ : U → ℝ`
with `dψ = f|_U` such that `gT = e^{-2mψ} g|_U` and `bT = e^{-(1+m)ψ} b|_U` realize `F` as
`mKropinaMetric gT bT m` on `U`, with `bT` parallel for `gT` and `gT.leviCivitaConnection`
coinciding with `restrictCovariantDerivative cov' U`. -/
theorem theorem7_localMetrizability_explicit [I.Boundaryless]
    (hdim : 2 < Module.finrank ℝ E) {m : ℝ} (hm : m ≠ 0)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {b f : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hb₀ : ∀ x : M, b x ≠ 0)
    (hmkb : IsMKropinaBerwaldOneForm g cov b m f)
    {A : Set (TangentBundle I M)}
    (hA : IsManifoldFinslerMetric I A (mKropinaMetric g b m))
    (hdom : ∀ p ∈ A, g p.proj p.snd p.snd ≠ 0 ∧ 0 < b p.proj p.snd)
    {cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov' ∞]
    (hcov' : IsBerwaldConnection I A (mKropinaMetric g b m) cov')
    (hloc : IsLocallyMetrizableBerwald I A (mKropinaMetric g b m))
    (x₀ : M) :
    ∃ (U : Opens M) (_ : x₀ ∈ U) (ψ : U → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ),
      (∀ x : U, mvfderiv I ψ x =
        (f (x : M)).comp (tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap) ∧
      let hφ : ContMDiff I 𝓘(ℝ) ∞ (fun x : U ↦ Real.exp (-2 * m * ψ x)) :=
        Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hψ)
      let gT := (g.restrictOpenTangentSpace U).rescale
        (fun x : U ↦ Real.exp (-2 * m * ψ x)) hφ (fun _ ↦ (Real.exp_pos _).ne')
      let bT : (x : U) → TangentSpace I x →L[ℝ] ℝ :=
        fun x ↦ Real.exp (-(1 + m) * ψ x) •
          ((b (x : M)).comp (tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap)
      (∀ p : TangentBundle I U,
        (⟨(p.proj : M), tangentSpaceOpenEquiv (I := I) p.proj p.snd⟩ : TangentBundle I M) ∈ A →
          mKropinaMetric gT bT m p =
            mKropinaMetric g b m
              ⟨(p.proj : M), tangentSpaceOpenEquiv (I := I) p.proj p.snd⟩) ∧
      (∀ x : U, gT.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) bT x = 0) ∧
      gT.IsLeviCivitaConnection (PseudoRiemannian.restrictCovariantDerivative cov' U) ∧
      (∀ (Y : Π y : U, TangentSpace I y) (x : U), MDiffAt (T% Y) x →
        gT.leviCivitaConnection Y x =
          PseudoRiemannian.restrictCovariantDerivative cov' U Y x) := by
  have hclosed := ((theorem7_localMetrizability_tfae hdim hm hcov hb hb₀ hmkb hA hdom hcov').out
    1 3).mp hloc
  exact localMetrization_of_closed hdim hm hcov hb hb₀ hmkb hA hdom hcov' hclosed x₀

end MetrizabilityMain

/-! ### 3. Nowhere-Null and Positive-Definite Corollaries (Corollaries 9, 10, 14, 15) -/

section SpecialCorollaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- **Corollary 14 (`prop:non-nullmetrizable_global`)**: a Berwald `m`-Kropina space (`dim M > 2`,
`m ≠ 0`, nowhere-vanishing `b`) whose `1`-form `b` is nowhere null (`|b|² ≠ 0` everywhere) is
globally metrizable. -/
theorem cor14_globallyMetrizable_of_nowhereNull [I.Boundaryless]
    (hdim : 2 < Module.finrank ℝ E) {m : ℝ} (hm : m ≠ 0)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hb₀ : ∀ x : M, b x ≠ 0)
    (hν : ∀ x : M, covectorNormSqManifold g b x ≠ 0)
    {A : Set (TangentBundle I M)}
    (hA : IsManifoldFinslerMetric I A (mKropinaMetric g b m))
    (hdom : ∀ p ∈ A, g p.proj p.snd p.snd ≠ 0 ∧ 0 < b p.proj p.snd)
    (hB : IsBerwaldMetric I A (mKropinaMetric g b m)) :
    IsMetrizableBerwald I A (mKropinaMetric g b m) := by
  obtain ⟨cov', hcov'_sm, hcov'⟩ := (isBerwaldMetric_iff I).1 hB
  let _ := hcov'_sm
  obtain ⟨f, hmkb, _, _, _, _⟩ :=
    existsUnique_isMKropinaBerwaldOneForm_of_isBerwaldConnection hdim hm hcov hb hb₀ hA hdom hcov'
  have hexact : ∃ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ψ ∧ ∀ x : M, mvfderiv I ψ x = f x :=
    ⟨fun y ↦ Real.log (Real.sqrt |covectorNormSqManifold g b y|),
      contMDiff_log_sqrt_abs_covectorNormSq hb hν, fun x ↦ ContinuousLinearMap.ext fun u ↦
        (isMKropinaBerwaldOneForm_nowhereNull_eq_mvfderiv_log_sqrt hcov hb hmkb hν x u).symm⟩
  exact (prop13_globallyMetrizable_of_exact hcov hb hmkb hA hdom hexact).1

/-- **Corollary 15 (`prop:posdefmetrizable_global`)**: a Berwald `m`-Kropina space (`dim M > 2`,
`m ≠ 0`, nowhere-vanishing `b`) with positive definite `g` is globally metrizable. -/
theorem cor15_globallyMetrizable_of_posDef [I.Boundaryless]
    (hdim : 2 < Module.finrank ℝ E) {m : ℝ} (hm : m ≠ 0)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hb₀ : ∀ x : M, b x ≠ 0)
    (hpos : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < g x v v)
    {A : Set (TangentBundle I M)}
    (hA : IsManifoldFinslerMetric I A (mKropinaMetric g b m))
    (hdom : ∀ p ∈ A, g p.proj p.snd p.snd ≠ 0 ∧ 0 < b p.proj p.snd)
    (hB : IsBerwaldMetric I A (mKropinaMetric g b m)) :
    IsMetrizableBerwald I A (mKropinaMetric g b m) :=
  cor14_globallyMetrizable_of_nowhereNull hdim hm hcov hb hb₀
    (covectorNormSqManifold_ne_zero_of_posDef hb₀ hpos) hA hdom hB

/-- **Corollary 9 (`prop:non-nullmetrizable`)**: a Berwald `m`-Kropina space (`dim M > 2`,
`m ≠ 0`, nowhere-vanishing `b`) with `|b|² ≠ 0` everywhere is locally metrizable. -/
theorem cor9_locallyMetrizable_of_nowhereNull [I.Boundaryless]
    (hdim : 2 < Module.finrank ℝ E) {m : ℝ} (hm : m ≠ 0)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hb₀ : ∀ x : M, b x ≠ 0)
    (hν : ∀ x : M, covectorNormSqManifold g b x ≠ 0)
    {A : Set (TangentBundle I M)}
    (hA : IsManifoldFinslerMetric I A (mKropinaMetric g b m))
    (hdom : ∀ p ∈ A, g p.proj p.snd p.snd ≠ 0 ∧ 0 < b p.proj p.snd)
    (hB : IsBerwaldMetric I A (mKropinaMetric g b m)) :
    IsLocallyMetrizableBerwald I A (mKropinaMetric g b m) :=
  (cor14_globallyMetrizable_of_nowhereNull hdim hm hcov hb hb₀ hν hA hdom
    hB).isLocallyMetrizableBerwald

/-- **Corollary 10 (`prop:posdefmetrizable`)**: a Berwald `m`-Kropina space (`dim M > 2`,
`m ≠ 0`, nowhere-vanishing `b`) with positive definite `g` is locally metrizable. -/
theorem cor10_locallyMetrizable_of_posDef [I.Boundaryless]
    (hdim : 2 < Module.finrank ℝ E) {m : ℝ} (hm : m ≠ 0)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hb₀ : ∀ x : M, b x ≠ 0)
    (hpos : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < g x v v)
    {A : Set (TangentBundle I M)}
    (hA : IsManifoldFinslerMetric I A (mKropinaMetric g b m))
    (hdom : ∀ p ∈ A, g p.proj p.snd p.snd ≠ 0 ∧ 0 < b p.proj p.snd)
    (hB : IsBerwaldMetric I A (mKropinaMetric g b m)) :
    IsLocallyMetrizableBerwald I A (mKropinaMetric g b m) :=
  (cor15_globallyMetrizable_of_posDef hdim hm hcov hb hb₀ hpos hA hdom
    hB).isLocallyMetrizableBerwald

end SpecialCorollaries

/-! ### 4. Global Metrizability under Vanishing `H¹_dR` (Theorem 16, Corollary 17) -/

section GlobalCohomology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- **Theorem 16 (`theor:metrizability_global`, equivalence)**: if `H¹_dR(M) = 0`, then for a
Berwald `m`-Kropina space (`dim M > 2`, `m ≠ 0`, nowhere-vanishing `b`), global metrizability,
local metrizability, symmetry of the affine Ricci tensor, and closedness of `f` are equivalent. -/
theorem theorem16_globalMetrizability_tfae [I.Boundaryless]
    (hH1 : Subsingleton (TauCeti.deRhamCohomology I M 1))
    (hdim : 2 < Module.finrank ℝ E) {m : ℝ} (hm : m ≠ 0)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {b f : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hb₀ : ∀ x : M, b x ≠ 0)
    (hmkb : IsMKropinaBerwaldOneForm g cov b m f)
    {A : Set (TangentBundle I M)}
    (hA : IsManifoldFinslerMetric I A (mKropinaMetric g b m))
    (hdom : ∀ p ∈ A, g p.proj p.snd p.snd ≠ 0 ∧ 0 < b p.proj p.snd)
    {cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov' ∞]
    (hcov' : IsBerwaldConnection I A (mKropinaMetric g b m) cov') :
    List.TFAE
      [ IsMetrizableBerwald I A (mKropinaMetric g b m),
        IsLocallyMetrizableBerwald I A (mKropinaMetric g b m),
        ∀ (x : M) (u v : TangentSpace I x), cov'.ricciTensor x u v = cov'.ricciTensor x v u,
        ∀ x : M, TauCeti.mextDeriv (fun y ↦
          ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1) (f y))
          x = 0 ] := by
  obtain ⟨f₀, _, huniq₀, hf₀_sm, _, _⟩ :=
    existsUnique_isMKropinaBerwaldOneForm_of_isBerwaldConnection hdim hm hcov hb hb₀ hA hdom hcov'
  have hff₀ : f = f₀ := huniq₀ f hmkb
  subst hff₀
  have ht7 := theorem7_localMetrizability_tfae hdim hm hcov hb hb₀ hmkb hA hdom hcov'
  tfae_have 1 → 2 := IsMetrizableBerwald.isLocallyMetrizableBerwald
  tfae_have 2 → 3 := (ht7.out 1 2).mp
  tfae_have 3 → 4 := (ht7.out 2 3).mp
  tfae_have 4 → 1 := fun hclosed ↦
    (prop13_globallyMetrizable_of_exact hcov hb hmkb hA hdom
      (exists_global_primitive_of_subsingleton_deRhamCohomology hH1 hf₀_sm hclosed)).1
  tfae_finish

/-- **Theorem 16 (`theor:metrizability_global`, explicit global metrization)**: under
`H¹_dR(M) = 0`, whenever any of the four equivalent conditions holds (e.g., local metrizability),
there is a global smooth function `ψ : M → ℝ` with `dψ = f` such that `gT = e^{-2mψ} g` globally
metrizes `F`, `bT = e^{-(1+m)ψ} b` is `gT`-parallel, and `mKropinaMetric gT bT m =
mKropinaMetric g b m` on `A`. -/
theorem theorem16_globalMetrizability_explicit [I.Boundaryless]
    (hH1 : Subsingleton (TauCeti.deRhamCohomology I M 1))
    (hdim : 2 < Module.finrank ℝ E) {m : ℝ} (hm : m ≠ 0)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {b f : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hb₀ : ∀ x : M, b x ≠ 0)
    (hmkb : IsMKropinaBerwaldOneForm g cov b m f)
    {A : Set (TangentBundle I M)}
    (hA : IsManifoldFinslerMetric I A (mKropinaMetric g b m))
    (hdom : ∀ p ∈ A, g p.proj p.snd p.snd ≠ 0 ∧ 0 < b p.proj p.snd)
    {cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov' ∞]
    (hcov' : IsBerwaldConnection I A (mKropinaMetric g b m) cov')
    (hloc : IsLocallyMetrizableBerwald I A (mKropinaMetric g b m)) :
    ∃ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ),
      (∀ x : M, mvfderiv I ψ x = f x) ∧
      let hφ : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Real.exp (-2 * m * ψ x)) :=
        Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hψ)
      let gT := g.rescale (fun x ↦ Real.exp (-2 * m * ψ x)) hφ (fun _ ↦ (Real.exp_pos _).ne')
      let bT : (x : M) → TangentSpace I x →L[ℝ] ℝ :=
        fun x ↦ Real.exp (-(1 + m) * ψ x) • b x
      (∀ p ∈ A, mKropinaMetric gT bT m p = mKropinaMetric g b m p) ∧
      (∀ x : M, gT.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) bT x = 0) ∧
      IsBerwaldConnection I A (mKropinaMetric g b m) gT.leviCivitaConnection ∧
      gT.IsLeviCivitaConnection cov' := by
  obtain ⟨f₀, _, huniq₀, hf₀_sm, _, _⟩ :=
    existsUnique_isMKropinaBerwaldOneForm_of_isBerwaldConnection hdim hm hcov hb hb₀ hA hdom hcov'
  have hff₀ : f = f₀ := huniq₀ f hmkb
  subst hff₀
  have hclosed := ((theorem7_localMetrizability_tfae hdim hm hcov hb hb₀ hmkb hA hdom hcov').out
    1 3).mp hloc
  obtain ⟨_, ψ, hψ, hdψ, hmet_eq, hpar, hberw, hlc⟩ :=
    prop13_globallyMetrizable_of_exact hcov hb hmkb hA hdom
      (exists_global_primitive_of_subsingleton_deRhamCohomology hH1 hf₀_sm hclosed)
  exact ⟨ψ, hψ, hdψ, hmet_eq, hpar, hberw, hlc cov' hcov'⟩

/-- **Corollary 17 (simply connected global metrizability)**: on a simply connected manifold `M`,
the first de Rham cohomology group `H¹_dR(M)` is trivial, so the four conditions of Theorem 16
(global metrizability, local metrizability, symmetry of the affine Ricci tensor, and closedness of
`f`) are equivalent. -/
theorem cor17_simplyConnected_metrizability_tfae [SimplyConnectedSpace M] [I.Boundaryless]
    (hdim : 2 < Module.finrank ℝ E) {m : ℝ} (hm : m ≠ 0)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {b f : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hb₀ : ∀ x : M, b x ≠ 0)
    (hmkb : IsMKropinaBerwaldOneForm g cov b m f)
    {A : Set (TangentBundle I M)}
    (hA : IsManifoldFinslerMetric I A (mKropinaMetric g b m))
    (hdom : ∀ p ∈ A, g p.proj p.snd p.snd ≠ 0 ∧ 0 < b p.proj p.snd)
    {cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov' ∞]
    (hcov' : IsBerwaldConnection I A (mKropinaMetric g b m) cov') :
    Subsingleton (TauCeti.deRhamCohomology I M 1) ∧
      List.TFAE
        [ IsMetrizableBerwald I A (mKropinaMetric g b m),
          IsLocallyMetrizableBerwald I A (mKropinaMetric g b m),
          ∀ (x : M) (u v : TangentSpace I x), cov'.ricciTensor x u v = cov'.ricciTensor x v u,
          ∀ x : M, TauCeti.mextDeriv (fun y ↦
            ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1) (f y))
            x = 0 ] := by
  have hH1 : Subsingleton (TauCeti.deRhamCohomology I M 1) :=
    TauCeti.subsingleton_deRhamCohomology_one_of_simplyConnectedSpace M I
  exact ⟨hH1, theorem16_globalMetrizability_tfae hH1 hdim hm hcov hb hb₀ hmkb hA hdom hcov'⟩

end GlobalCohomology

end Papers.arxiv_2407_00094
