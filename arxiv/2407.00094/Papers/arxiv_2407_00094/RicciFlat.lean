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
public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.ConformalFlatness
public import PaperLib.Geometry.PseudoRiemannian.PpWave
public import Papers.arxiv_2407_00094.Metrizability
public import Papers.arxiv_2407_00094.NullMetrization
public import Papers.arxiv_2407_00094.RicciFlatCriteria

import PaperLib.Geometry.PseudoRiemannian.FlatCoordinates
import PaperLib.Geometry.PseudoRiemannian.ParallelRicciFlat
import PaperLib.Geometry.PseudoRiemannian.PpWaveRicci
import PaperLib.Geometry.RobertsonWalker.WarpedProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Ricci-Flatness of Berwald $(1+3)$D $m$-Kropina Spaces

This module formalizes Section 5 of Sjors Heefer, *Berwald $m$-Kropina spaces of arbitrary
signature: Metrizability and Ricci-flatness* (`arXiv:2407.00094v2`), under standard Lean axioms.

## Formalized Results

1. **Lemma 19** (`lem:EFE_sol_with_parallel_field`,
   `lemma19_flat_of_ricciFlat_lorentzian_parallel_oneForm`,
   `lemma19_flat_of_ricciFlat_lorentzian_parallel_vectorField`): any four-dimensional Ricci-flat
   Lorentzian metric admitting a smooth nowhere-null parallel $1$-form or vector field is flat.
2. **Proposition 18** (`prop:Ricci_flat_F`, `prop18_nowhereNull_ricciFlat_iff`): a Berwald
   $(1+3)$D $m$-Kropina space with $|b|^2 \neq 0$ is Ricci-flat if and only if it is locally of
   the constant-coefficient Minkowski form (Eq. (32)).
3. **Corollary 20** (`cor20_conformallyFlat_of_nowhereNull_ricciFlat`): if a Berwald $(1+3)$D
   $m$-Kropina space with $|b|^2 \neq 0$ is Ricci-flat, then its Lorentzian metric $g$ is locally
   conformally flat.
4. **Proposition 22** (`prop22_affinelyRicciFlat_iff_locallyMetrizable_and_ricciFlat`): a Berwald
   $m$-Kropina space ($\dim M > 2$, $m \neq 0$, nowhere-vanishing $b$) is affinely Ricci-flat if
   and only if it is locally metrizable and Ricci-flat.
5. **Lemma 23** (`lem:coordchange`, `lemma23_ricciFlat_brinkmann_to_harmonic_ppWave`): any
   four-dimensional Ricci-flat Lorentzian metric in Brinkmann coordinates with $b = \mathrm{d}u$
   can locally be brought into harmonic pp-wave normal form.
6. **Proposition 24** (`prop:poep`, `prop24_null_locallyMetrizable_ricciFlat_iff`): a locally
   metrizable $(1+3)$D $m$-Kropina space with $|b|^2 = 0$ is Ricci-flat if and only if it is
   locally of the harmonic pp-wave $m$-Kropina form (Eq. (39)), together with a concrete non-flat
   pp-wave witness (`prop24_ppWaveWitness4_witness`).
-/

public section

noncomputable section

namespace Papers.arxiv_2407_00094

open Bundle CovariantDerivative Filter FinslerGeometry Manifold Module Set
open TopologicalSpace
open TauCeti.Manifold (ContMDiffNondegenerateMetric IsLorentzianMetric isLorentzianMetric_iff
  tangentSpaceOpenEquiv)
open scoped ContDiff Manifold Topology

/-! ### 1. Lemma 19: Flatness of 4D Ricci-Flat Lorentzian Metrics with a Non-Null Parallel Field -/

section Lemma19

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- **Lemma 19 (`lem:EFE_sol_with_parallel_field`, 1-form form)**: any four-dimensional Ricci-flat
Lorentzian metric admitting a smooth nowhere-null parallel `1`-form is flat. -/
theorem lemma19_flat_of_ricciFlat_lorentzian_parallel_oneForm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hlor : IsLorentzianMetric 3 g)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    (hric : ∀ x : M, cov.ricciTensor x = 0)
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hb_nonnull : ∀ x : M, g x (g.sharp x (b x)) (g.sharp x (b x)) ≠ 0)
    (hb_par : ∀ x : M, cov.hom (CovariantDerivative.trivial ℝ) b x = 0) :
    ∀ x : M, cov.curvatureTensor x = 0 :=
  g.curvatureTensor_eq_zero_of_lorentzian_ricciFlat_of_parallel_oneForm
    hlor hcov hric hb hb_par hb_nonnull

/-- **Lemma 19 (`lem:EFE_sol_with_parallel_field`, vector field form)**: any four-dimensional
Ricci-flat Lorentzian metric admitting a smooth nowhere-null parallel vector field is flat. -/
theorem lemma19_flat_of_ricciFlat_lorentzian_parallel_vectorField
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hlor : IsLorentzianMetric 3 g)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    (hric : ∀ x : M, cov.ricciTensor x = 0)
    {V : Π y : M, TangentSpace I y} (hV : ContMDiff I I.tangent ∞ (T% V))
    (hV_nonnull : ∀ x : M, g x (V x) (V x) ≠ 0)
    (hV_par : ∀ x : M, cov V x = 0) :
    ∀ x : M, cov.curvatureTensor x = 0 :=
  g.curvatureTensor_eq_zero_of_lorentzian_ricciFlat_of_parallel_vectorField
    hlor hcov hric hV hV_par hV_nonnull

end Lemma19

/-! ### 2. Nowhere-Null Ricci-Flatness (Proposition 18 and Corollary 20) -/

section NowhereNull

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

omit [T2Space M] in
private lemma hb_ne_zero_of_covectorNormSq_ne_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hν : ∀ x : M, covectorNormSqManifold g b x ≠ 0) :
    ∀ x : M, b x ≠ 0 := by
  intro x hx
  have h0 : covectorNormSqManifold g b x = 0 := by
    rw [covectorNormSqManifold_eq_eval, hx, zero_apply]
  exact hν x h0

private theorem prop18_forward_flat_rescaling [I.Boundaryless]
    {m : ℝ} (hm : m ≠ 0)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hlor : IsLorentzianMetric 3 g)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hν : ∀ x : M, covectorNormSqManifold g b x ≠ 0)
    {A : Set (TangentBundle I M)}
    (hA : IsManifoldFinslerMetric I A (mKropinaMetric g b m))
    (hdom : ∀ p ∈ A, g p.proj p.snd p.snd ≠ 0 ∧ 0 < b p.proj p.snd)
    (hB : IsBerwaldMetric I A (mKropinaMetric g b m))
    (hricF : ∀ p ∈ A, finslerRicciTensor I (mKropinaMetric g b m) p.proj p.snd = 0) :
    ∃ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ),
      let hφ : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Real.exp (-2 * m * ψ x)) :=
        Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hψ)
      let gT := g.rescale (fun x ↦ Real.exp (-2 * m * ψ x)) hφ (fun _ ↦ (Real.exp_pos _).ne')
      let bT : (x : M) → TangentSpace I x →L[ℝ] ℝ :=
        fun x ↦ Real.exp (-(1 + m) * ψ x) • b x
      IsLorentzianMetric 3 gT ∧
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (bT y)) ∧
      (∀ x : M, gT x (gT.sharp x (bT x)) (gT.sharp x (bT x)) ≠ 0) ∧
      (∀ x : M, gT.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) bT x = 0) ∧
      (let _ : ContMDiffCovariantDerivative gT.leviCivitaConnection ∞ :=
         gT.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
       ∀ x : M, gT.leviCivitaConnection.curvatureTensor x = 0) ∧
      (∀ p ∈ A, gT p.proj p.snd p.snd ≠ 0 ∧ 0 < bT p.proj p.snd ∧
        mKropinaMetric gT bT m p = mKropinaMetric g b m p) := by
  by_cases hM : Nonempty M
  · obtain ⟨x_any⟩ := hM
    have hb₀ := hb_ne_zero_of_covectorNormSq_ne_zero hν
    obtain ⟨cov', hcov'_sm, hcov'⟩ := (isBerwaldMetric_iff I).1 hB
    let _ := hcov'_sm
    have hdim : 2 < Module.finrank ℝ E := by
      have h4 := g.finrank_eq_add_one_of_isLorentzianMetric hlor x_any
      omega
    obtain ⟨f, hmkb, -, -, -, -⟩ :=
      existsUnique_isMKropinaBerwaldOneForm_of_isBerwaldConnection hdim hm hcov hb hb₀ hA hdom
        hcov'
    have hexact : ∃ ψ₀ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ψ₀ ∧ ∀ x : M, mvfderiv I ψ₀ x = f x :=
      ⟨fun y ↦ Real.log (Real.sqrt |covectorNormSqManifold g b y|),
        contMDiff_log_sqrt_abs_covectorNormSq hb hν, fun x ↦ ContinuousLinearMap.ext fun u ↦
          (isMKropinaBerwaldOneForm_nowhereNull_eq_mvfderiv_log_sqrt hcov hb hmkb hν x u).symm⟩
    obtain ⟨hmetr, ψ, hψ, -, hm_eq, hbT_par, hberw_gT, -⟩ :=
      prop13_globallyMetrizable_of_exact hcov hb hmkb hA hdom hexact
    let hφ : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Real.exp (-2 * m * ψ x)) :=
      Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hψ)
    let gT := g.rescale (fun x ↦ Real.exp (-2 * m * ψ x)) hφ (fun _ ↦ (Real.exp_pos _).ne')
    let bT : (x : M) → TangentSpace I x →L[ℝ] ℝ :=
      fun x ↦ Real.exp (-(1 + m) * ψ x) • b x
    let _ : ContMDiffCovariantDerivative gT.leviCivitaConnection ∞ :=
      gT.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    have hlor_gT : IsLorentzianMetric 3 gT :=
      isLorentzianMetric_rescale_of_pos hlor hφ (fun _ ↦ Real.exp_pos _)
    have hbT_sm : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (bT y)) :=
      (Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hψ)).smul_section hb
    have hbT_nonnull : ∀ x : M, gT x (gT.sharp x (bT x)) (gT.sharp x (bT x)) ≠ 0 := fun x ↦ by
      have hsh : gT.sharp x (bT x) =
          ((Real.exp (-2 * m * ψ x))⁻¹ * Real.exp (-(1 + m) * ψ x)) • g.sharp x (b x) := by
        rw [ContMDiffNondegenerateMetric.rescale_sharp]
        dsimp only [bT]
        rw [ContinuousLinearMap.toLinearMap_smul, map_smul, smul_smul]
      have hgv (c : ℝ) (v : TangentSpace I x) :
          g x (c • v) (c • v) = c * (c * g x v v) := by
        simp [map_smul]
      rw [ContMDiffNondegenerateMetric.rescale_apply, hsh, hgv]
      refine mul_ne_zero (Real.exp_pos _).ne'
        (mul_ne_zero (mul_ne_zero (inv_ne_zero (Real.exp_pos _).ne') (Real.exp_pos _).ne')
          (mul_ne_zero (mul_ne_zero (inv_ne_zero (Real.exp_pos _).ne') (Real.exp_pos _).ne') ?_))
      simpa only [covectorNormSqManifold_apply] using hν x
    have haff_conn : IsAffinelyRicciFlatConnection gT.leviCivitaConnection :=
      (isAffinelyRicciFlatConnection_iff_finslerRicciTensor_eq_zero_of_locallyMetrizable
        hA.isConicSubbundle hberw_gT
        ((isLocallyMetrizableBerwald_iff_of_isBerwaldConnection hA hberw_gT).mp
          hmetr.isLocallyMetrizableBerwald)).mpr fun p hp u v ↦ by rw [hricF p hp]; simp
    have haff : ∀ x : M, gT.leviCivitaConnection.ricciTensor x = 0 :=
      (isAffinelyRicciFlatConnection_iff).mp haff_conn
    have hcurv : ∀ x : M, gT.leviCivitaConnection.curvatureTensor x = 0 :=
      lemma19_flat_of_ricciFlat_lorentzian_parallel_oneForm gT hlor_gT
        gT.isLeviCivitaConnection_leviCivitaConnection haff hbT_sm hbT_nonnull hbT_par
    refine ⟨ψ, hψ, hlor_gT, hbT_sm, hbT_nonnull, hbT_par, hcurv, fun p hp ↦ ?_⟩
    refine ⟨?_, ?_, hm_eq p hp⟩
    · rw [ContMDiffNondegenerateMetric.rescale_apply]
      exact mul_ne_zero (Real.exp_pos _).ne' (hdom p hp).1
    · exact mul_pos (Real.exp_pos _) (hdom p hp).2
  · refine ⟨fun _ ↦ 0, contMDiff_const, ?_, ?_, fun x ↦ (hM ⟨x⟩).elim,
      fun x ↦ (hM ⟨x⟩).elim, fun x ↦ (hM ⟨x⟩).elim, fun p ↦ (hM ⟨p.proj⟩).elim⟩
    · exact (isLorentzianMetric_iff 3 _).mpr fun x ↦ (hM ⟨x⟩).elim
    · intro x; exact (hM ⟨x⟩).elim

/-- **Proposition 18 (`prop:Ricci_flat_F`, Eq. (32))**: a Berwald `(1+3)`D `m`-Kropina space
with nowhere-null `1`-form `b` (`|b|² ≠ 0`) is Ricci-flat if and only if around every point
there are local coordinates `x : M ⇀ Fin 4 → ℝ` and constants `c : Fin 4 → ℝ` such that
`F = |η_{ij} dx^i dx^j|^((1 + m)/2) * (c_i dx^i)^(-m)` with `η = diag(-1, 1, 1, 1)`. -/
theorem prop18_nowhereNull_ricciFlat_iff [I.Boundaryless]
    {m : ℝ} (hm : m ≠ 0)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hlor : IsLorentzianMetric 3 g)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hν : ∀ x : M, covectorNormSqManifold g b x ≠ 0)
    {A : Set (TangentBundle I M)}
    (hA : IsManifoldFinslerMetric I A (mKropinaMetric g b m))
    (hdom : ∀ p ∈ A, g p.proj p.snd p.snd ≠ 0 ∧ 0 < b p.proj p.snd)
    (hB : IsBerwaldMetric I A (mKropinaMetric g b m)) :
    (∀ p ∈ A, finslerRicciTensor I (mKropinaMetric g b m) p.proj p.snd = 0) ↔
      ∀ x₀ : M, ∃ (φ : OpenPartialHomeomorph M (Fin 4 → ℝ)) (c : Fin 4 → ℝ),
        x₀ ∈ φ.source ∧
        ContMDiffOn I 𝓘(ℝ, Fin 4 → ℝ) ∞ φ φ.source ∧
        ContMDiffOn 𝓘(ℝ, Fin 4 → ℝ) I ∞ φ.symm φ.target ∧
        ∀ p ∈ A, p.proj ∈ φ.source →
          minkowski4Bilin (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) φ p.proj p.snd)
            (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) φ p.proj p.snd) ≠ 0 ∧
          0 < (∑ i : Fin 4, c i * (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) φ p.proj p.snd) i) ∧
          mKropinaMetric g b m p =
            |minkowski4Bilin (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) φ p.proj p.snd)
              (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) φ p.proj p.snd)| ^ ((1 + m) / 2) *
              (∑ i : Fin 4, c i * (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) φ p.proj p.snd) i) ^ (-m) := by
  constructor
  · intro hricF x₀
    obtain ⟨ψ, hψ, hlor_gT, hbT_sm, -, hbT_par, hcurv, hdom_T⟩ :=
      prop18_forward_flat_rescaling hm hlor hcov hb hν hA hdom hB hricF
    let hφ : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Real.exp (-2 * m * ψ x)) :=
      Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hψ)
    let gT := g.rescale (fun x ↦ Real.exp (-2 * m * ψ x)) hφ (fun _ ↦ (Real.exp_pos _).ne')
    let bT : (x : M) → TangentSpace I x →L[ℝ] ℝ :=
      fun x ↦ Real.exp (-(1 + m) * ψ x) • b x
    let _ : ContMDiffCovariantDerivative gT.leviCivitaConnection ∞ :=
      gT.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    have hdim : Module.finrank ℝ E = 4 := by
      have h4 := g.finrank_eq_add_one_of_isLorentzianMetric hlor x₀
      omega
    obtain ⟨_, r, φ, hr, -, hφ_src, hφ_tgt, hx₀φ, -, hφ_tgt_eq, hmink⟩ :=
      gT.exists_minkowskiChart_of_curvatureTensor_eq_zero
        gT.isLeviCivitaConnection_leviCivitaConnection hdim hlor_gT isOpen_univ _root_.trivial
        (fun y _ ↦ hcurv y)
    obtain ⟨c, hc⟩ := gT.parallel_oneForm_eq_sum_const_in_flatChart
      gT.isLeviCivitaConnection_leviCivitaConnection hφ_src hφ_tgt hr hφ_tgt_eq
      minkowski4Bilin (fun z hz u v ↦ by
        rw [hmink z (hφ_tgt_eq ▸ hz) u v, minkowski4Bilin_apply])
      (fun x _ ↦ (hbT_sm.mdifferentiable (by simp)) x) (fun x _ ↦ hbT_par x)
    refine ⟨φ, c, hx₀φ, hφ_src, hφ_tgt, fun p hp hpx ↦ ?_⟩
    have hinv := (isInvertible_mfderiv_chart_and_symm hφ_src hφ_tgt hpx).1
    have hmp : mfderiv 𝓘(ℝ, Fin 4 → ℝ) I φ.symm (φ p.proj)
        (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) φ p.proj p.snd) = p.snd :=
      DFunLike.congr_fun hinv p.snd
    have h_gT : gT p.proj p.snd p.snd =
        minkowski4Bilin (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) φ p.proj p.snd)
          (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) φ p.proj p.snd) := by
      have hm1 := hmink (φ p.proj) (hφ_tgt_eq ▸ φ.map_source hpx)
        (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) φ p.proj p.snd) (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) φ p.proj p.snd)
      have hpt : ∀ (y₁ y₂ : M), y₁ = y₂ → ∀ (v₁ : TangentSpace I y₁) (v₂ : TangentSpace I y₂),
          (v₁ : E) = (v₂ : E) → gT y₁ v₁ v₁ = gT y₂ v₂ v₂ := by
        rintro y₁ _ rfl v₁ v₂ hvv
        have : v₁ = v₂ := hvv
        rw [this]
      have heq := hpt (φ.symm (φ p.proj)) p.proj (φ.left_inv hpx)
        (mfderiv 𝓘(ℝ, Fin 4 → ℝ) I φ.symm (φ p.proj)
          (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) φ p.proj p.snd)) p.snd hmp
      have hmb := minkowski4Bilin_apply
        (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) φ p.proj p.snd)
        (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) φ p.proj p.snd)
      exact heq.symm.trans (hm1.trans hmb.symm)
    have h_bT : bT p.proj p.snd =
        ∑ i : Fin 4, c i * (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) φ p.proj p.snd) i := by
      have hc1 := hc (φ p.proj) (hφ_tgt_eq ▸ φ.map_source hpx)
        (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) φ p.proj p.snd)
      have hpt : ∀ (y₁ y₂ : M), y₁ = y₂ → ∀ (v₁ : TangentSpace I y₁) (v₂ : TangentSpace I y₂),
          (v₁ : E) = (v₂ : E) → bT y₁ v₁ = bT y₂ v₂ := by
        rintro y₁ _ rfl v₁ v₂ hvv
        have : v₁ = v₂ := hvv
        rw [this]
      have heq := hpt (φ.symm (φ p.proj)) p.proj (φ.left_inv hpx)
        (mfderiv 𝓘(ℝ, Fin 4 → ℝ) I φ.symm (φ p.proj)
          (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) φ p.proj p.snd)) p.snd hmp
      exact heq.symm.trans hc1
    obtain ⟨hgT_ne, hbT_pos, hm_T⟩ := hdom_T p hp
    refine ⟨h_gT ▸ hgT_ne, h_bT ▸ hbT_pos, ?_⟩
    rw [← hm_T, mKropinaMetric_apply, manifoldAlpha_apply, manifoldBeta_apply, h_gT, h_bT,
      Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg _),
      show (1 / 2 : ℝ) * (1 + m) = (1 + m) / 2 by ring]
  · intro hlocal p₀ hp₀
    rcases p₀ with ⟨x₀, y₀⟩
    obtain ⟨φ, c, hx₀, hφ_src, hφ_tgt, hcoord⟩ := hlocal x₀
    have hdim : Module.finrank ℝ E = Module.finrank ℝ (Fin 4 → ℝ) := by
      have h4 := g.finrank_eq_add_one_of_isLorentzianMetric hlor x₀
      rw [Module.finrank_pi, Fintype.card_fin]
      omega
    let U : Opens M := ⟨φ.source, φ.open_source⟩
    obtain ⟨cU, hcU_univ, hcU_tgt_eq, hcU_val, -, hcU_src, hcU_tgt, -, hmf_eq⟩ :=
      restrictChartToSource hdim hx₀ hφ_src hφ_tgt
    let gU := pullbackMetricOfChart hcU_univ hcU_src hcU_tgt
      (fun _ : Fin 4 → ℝ ↦ minkowski4Bilin) contDiffOn_const
      (fun _ _ ↦ minkowski4Bilin_isSymm) (fun _ _ ↦ minkowski4Bilin_nondegenerate)
    let α₀ : (Fin 4 → ℝ) →L[ℝ] ℝ := ∑ i : Fin 4, c i • ContinuousLinearMap.proj i
    let bU : (x : U) → TangentSpace I x →L[ℝ] ℝ :=
      fun x ↦ α₀.comp (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) cU x)
    have hbU_sm : ContMDiff I (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ))) ∞
        (fun y : U ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun z : U ↦ TangentSpace I z →L[ℝ] ℝ) y (bU y)) := by
      have hcU_md : ContMDiff I 𝓘(ℝ, Fin 4 → ℝ) ∞ cU := contMDiffOn_univ.1 (hcU_univ ▸ hcU_src)
      refine (TauCeti.Manifold.contMDiff_hom_iff _).2 fun s hs ↦ ?_
      have hts := (hcU_md.contMDiff_tangentMap (m := ∞) le_rfl).comp hs
      have htr : ContMDiff 𝓘(ℝ, Fin 4 → ℝ).tangent
          (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, Fin 4 → ℝ)) ∞
          (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin 4 → ℝ)) :=
        contMDiff_tangentBundleModelSpaceHomeomorph
      have hts' : ContMDiff I (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, Fin 4 → ℝ)) ∞
          (fun x : U ↦ tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin 4 → ℝ)
            (tangentMap I 𝓘(ℝ, Fin 4 → ℝ) cU ⟨x, s x⟩)) :=
        htr.comp hts
      have hs_val : ContMDiff I 𝓘(ℝ, Fin 4 → ℝ) ∞
          (fun x : U ↦ (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) cU x (s x) : Fin 4 → ℝ)) :=
        ((ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)).contDiff.contMDiff.comp
          hts').congr fun _ ↦ rfl
      have hval : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : U ↦ α₀ (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) cU x (s x))) :=
        α₀.contDiff.contMDiff.comp hs_val
      intro x
      rw [contMDiffAt_section_iff]
      simp only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
      exact hval x
    have hconst_gU : ∀ z ∈ cU.target, ∀ u v : Fin 4 → ℝ,
        gU (cU.symm z) (mfderiv 𝓘(ℝ, Fin 4 → ℝ) I cU.symm z u)
          (mfderiv 𝓘(ℝ, Fin 4 → ℝ) I cU.symm z v) = minkowski4Bilin u v := fun z hz u v ↦
      pullbackMetricOfChart_coord hcU_univ hcU_src hcU_tgt _ contDiffOn_const
        (fun _ _ ↦ minkowski4Bilin_isSymm) (fun _ _ ↦ minkowski4Bilin_nondegenerate) hz u v
    let _ : ContMDiffCovariantDerivative gU.leviCivitaConnection ∞ :=
      gU.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    have hcurv_gU : ∀ x : U, gU.leviCivitaConnection.curvatureTensor x = 0 := fun x ↦
      gU.curvatureTensor_eq_zero_of_const_chart gU.isLeviCivitaConnection_leviCivitaConnection
        hcU_src hcU_tgt minkowski4Bilin hconst_gU (hcU_univ ▸ Set.mem_univ x)
    have hric_gU : ∀ x : U, gU.leviCivitaConnection.ricciTensor x = 0 := fun x ↦ by
      ext u v
      have h0 : ((gU.leviCivitaConnection.curvatureTensor x).flip u).flip v = 0 := by
        ext w; simp [hcurv_gU x]
      rw [gU.leviCivitaConnection.ricciTensor_apply, h0]
      simp
    obtain ⟨hX_smooth, hX_val, -, hX_cov⟩ :=
      gU.covariantDerivative_coordVectorField_eq_zero_of_const_chart
      gU.isLeviCivitaConnection_leviCivitaConnection hcU_src hcU_tgt minkowski4Bilin hconst_gU
    let X := fun u : Fin 4 → ℝ ↦ VectorField.mpullback I 𝓘(ℝ, Fin 4 → ℝ) cU (fun _ ↦ u)
    have hbU_par : ∀ x : U, gU.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) bU x =
      0 := by
      intro x
      ext v u
      have hx : x ∈ cU.source := hcU_univ ▸ Set.mem_univ x
      let v' : Fin 4 → ℝ := mfderiv I 𝓘(ℝ, Fin 4 → ℝ) cU x v
      let u' : Fin 4 → ℝ := mfderiv I 𝓘(ℝ, Fin 4 → ℝ) cU x u
      have hv' : mfderiv 𝓘(ℝ, Fin 4 → ℝ) I cU.symm (cU x) v' = v :=
        DFunLike.congr_fun (isInvertible_mfderiv_chart_and_symm hcU_src hcU_tgt hx).1 v
      have hu' : mfderiv 𝓘(ℝ, Fin 4 → ℝ) I cU.symm (cU x) u' = u :=
        DFunLike.congr_fun (isInvertible_mfderiv_chart_and_symm hcU_src hcU_tgt hx).1 u
      have hXv : X v' x = v := (hX_val x hx v').trans hv'
      have hXu : X u' x = u := (hX_val x hx u').trans hu'
      rw [← hXv, ← hXu]
      have hXu_d : MDiffAt (T% (X u')) x :=
        ((hX_smooth u').contMDiffAt (cU.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
      rw [CovariantDerivative.hom_apply gU.leviCivitaConnection (CovariantDerivative.trivial ℝ)
        ((hbU_sm.mdifferentiable (by simp)) x) hXu_d (X v' x),
        CovariantDerivative.trivial_apply, hX_cov x hx v' u', map_zero, sub_zero]
      have hfn : (fun y : U ↦ bU y (X u' y)) = fun _ ↦ α₀ u' := funext fun y ↦ by
        have hy : y ∈ cU.source := hcU_univ ▸ Set.mem_univ y
        have h1 : mfderiv I 𝓘(ℝ, Fin 4 → ℝ) cU y (X u' y) = u' := by
          have hXy : X u' y = mfderiv 𝓘(ℝ, Fin 4 → ℝ) I cU.symm (cU y) u' := hX_val y hy u'
          exact (congrArg (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) cU y) hXy).trans
            (DFunLike.congr_fun (isInvertible_mfderiv_chart_and_symm hcU_src hcU_tgt hy).2 u')
        dsimp only [bU]
        change α₀ (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) cU y (X u' y)) = α₀ u'
        rw [h1]
      rw [hfn, mvfderiv, (hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ, ℝ)) (α₀ u') x).mfderiv]
      rfl
    have hlocal_eq : ∀ p ∈ A, (hp : p.proj ∈ U) →
        gU ⟨p.proj, hp⟩ ((tangentSpaceOpenEquiv (I := I) ⟨p.proj, hp⟩).symm p.snd)
            ((tangentSpaceOpenEquiv (I := I) ⟨p.proj, hp⟩).symm p.snd) ≠ 0 ∧
          0 < bU ⟨p.proj, hp⟩ ((tangentSpaceOpenEquiv (I := I) ⟨p.proj, hp⟩).symm p.snd) ∧
          mKropinaMetric g b m p = mKropinaMetric gU bU m
            ⟨⟨p.proj, hp⟩, (tangentSpaceOpenEquiv (I := I) ⟨p.proj, hp⟩).symm p.snd⟩ := by
      intro p hp hpx
      have hmf_cU : mfderiv I 𝓘(ℝ, Fin 4 → ℝ) cU ⟨p.proj, hpx⟩
            ((tangentSpaceOpenEquiv (I := I) ⟨p.proj, hpx⟩).symm p.snd) =
          mfderiv I 𝓘(ℝ, Fin 4 → ℝ) φ p.proj p.snd := by
        have h1 : (⇑cU) = (⇑φ) ∘ Subtype.val := funext hcU_val
        have h2 := TauCeti.Manifold.mfderiv_comp_subtype_val_apply (I := 𝓘(ℝ, Fin 4 → ℝ))
          (J := I) (f := ⇑φ) (x := (⟨p.proj, hpx⟩ : U))
          ((tangentSpaceOpenEquiv (I := I) ⟨p.proj, hpx⟩).symm p.snd)
        have h3 : mfderiv I 𝓘(ℝ, Fin 4 → ℝ) (⇑cU) ⟨p.proj, hpx⟩
            ((tangentSpaceOpenEquiv (I := I) ⟨p.proj, hpx⟩).symm p.snd) =
            mfderiv I 𝓘(ℝ, Fin 4 → ℝ) (⇑φ) p.proj
              ((tangentSpaceOpenEquiv (I := I) ⟨p.proj, hpx⟩).symm p.snd) := by
          rw [h1]; exact h2
        have hv_eq : (((tangentSpaceOpenEquiv (I := I) (U := U) ⟨p.proj, hpx⟩).symm p.snd :
            TangentSpace I (⟨p.proj, hpx⟩ : U)) : TangentSpace I p.proj) = p.snd :=
          (TauCeti.Manifold.tangentSpaceOpenEquiv_apply (I := I) (U :=
            U) ⟨p.proj, hpx⟩ _).symm.trans
            ((tangentSpaceOpenEquiv (I := I) (U := U) ⟨p.proj, hpx⟩).apply_symm_apply p.snd)
        rw [h3, hv_eq]
      have h_gU : gU ⟨p.proj, hpx⟩ ((tangentSpaceOpenEquiv (I := I) ⟨p.proj, hpx⟩).symm p.snd)
            ((tangentSpaceOpenEquiv (I := I) ⟨p.proj, hpx⟩).symm p.snd) =
          minkowski4Bilin (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) φ p.proj p.snd)
            (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) φ p.proj p.snd) := by
        rw [pullbackMetricOfChart_apply, hmf_cU]
      have h_bU : bU ⟨p.proj, hpx⟩ ((tangentSpaceOpenEquiv (I := I) ⟨p.proj, hpx⟩).symm p.snd) =
          ∑ i : Fin 4, c i * (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) φ p.proj p.snd) i := by
        dsimp only [bU, α₀]
        let w : Fin 4 → ℝ := mfderiv I 𝓘(ℝ, Fin 4 → ℝ) φ p.proj p.snd
        change (∑ i : Fin 4, c i • ContinuousLinearMap.proj i)
          (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) cU ⟨p.proj, hpx⟩
            ((tangentSpaceOpenEquiv (I := I) ⟨p.proj, hpx⟩).symm p.snd)) =
          ∑ i : Fin 4, c i * w i
        rw [hmf_cU]
        change (∑ i : Fin 4, c i • ContinuousLinearMap.proj i) w = ∑ i : Fin 4, c i * w i
        rw [sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [smul_apply, smul_eq_mul]
      obtain ⟨hmink_ne, hsum_pos, hm_eq⟩ := hcoord p hp hpx
      refine ⟨h_gU ▸ hmink_ne, h_bU ▸ hsum_pos, ?_⟩
      rw [hm_eq, mKropinaMetric_apply, manifoldAlpha_apply, manifoldBeta_apply, h_gU, h_bU,
        Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg _),
        show (1 / 2 : ℝ) * (1 + m) = (1 + m) / 2 by ring]
    ext u v
    exact finslerRicciTensor_eq_zero_of_local_parallel_ricciFlat hA U hx₀ gU hbU_sm
      hbU_par hric_gU m hlocal_eq y₀ hp₀ u v

/-- **Corollary 20**: if a Berwald `(1+3)`D `m`-Kropina space with `|b|² ≠ 0` is Ricci-flat,
then its pseudo-Riemannian metric `g` is locally conformally flat. -/
theorem cor20_conformallyFlat_of_nowhereNull_ricciFlat [I.Boundaryless]
    {m : ℝ} (hm : m ≠ 0)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hlor : IsLorentzianMetric 3 g)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hν : ∀ x : M, covectorNormSqManifold g b x ≠ 0)
    {A : Set (TangentBundle I M)}
    (hA : IsManifoldFinslerMetric I A (mKropinaMetric g b m))
    (hdom : ∀ p ∈ A, g p.proj p.snd p.snd ≠ 0 ∧ 0 < b p.proj p.snd)
    (hB : IsBerwaldMetric I A (mKropinaMetric g b m))
    (hricF : ∀ p ∈ A, finslerRicciTensor I (mKropinaMetric g b m) p.proj p.snd = 0) :
    PseudoRiemannian.IsLocallyConformallyFlat g := by
  obtain ⟨ψ, hψ, -, -, -, -, hcurv, -⟩ :=
    prop18_forward_flat_rescaling hm hlor hcov hb hν hA hdom hB hricF
  let hφ : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Real.exp (-2 * m * ψ x)) :=
    Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hψ)
  let gT := g.rescale (fun x ↦ Real.exp (-2 * m * ψ x)) hφ (fun _ ↦ (Real.exp_pos _).ne')
  let _ : ContMDiffCovariantDerivative gT.leviCivitaConnection ∞ :=
    gT.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  have hlcf_gT : PseudoRiemannian.IsLocallyConformallyFlat gT :=
    PseudoRiemannian.isLocallyConformallyFlat_of_curvatureTensor_eq_zero gT (funext hcurv)
  exact (PseudoRiemannian.isLocallyConformallyFlat_rescale_iff g hφ
    (fun _ ↦ (Real.exp_pos _).ne')).mp hlcf_gT

end NowhereNull

/-! ### 3. Affine vs Finsler Ricci-Flatness and Null pp-Waves (Propositions 22, 24 & Lemma 23) -/

section NullRicciFlat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H₀ : Type*} [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₀ M] [T2Space M] [IsManifold I ∞ M]

/-- **Proposition 22**: for a Berwald `m`-Kropina space (`dim M > 2`, `m ≠ 0`, nowhere-vanishing
`b`), being affinely Ricci-flat is equivalent to being locally metrizable and Ricci-flat. -/
theorem prop22_affinelyRicciFlat_iff_locallyMetrizable_and_ricciFlat [I.Boundaryless]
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
    IsAffinelyRicciFlatBerwald I A (mKropinaMetric g b m) ↔
      IsLocallyMetrizableBerwald I A (mKropinaMetric g b m) ∧
        (∀ p ∈ A, finslerRicciTensor I (mKropinaMetric g b m) p.proj p.snd = 0) := by
  constructor
  · intro haff
    have haff_c := (isAffinelyRicciFlatBerwald_iff_of_isBerwaldConnection hA hcov').mp haff
    have haff_ric : ∀ x : M, cov'.ricciTensor x = 0 :=
      (isAffinelyRicciFlatConnection_iff).mp haff_c
    have hsym : ∀ (x : M) (u v : TangentSpace I x),
        cov'.ricciTensor x u v = cov'.ricciTensor x v u := fun x u v ↦ by
      rw [haff_ric x]; rfl
    have hloc : IsLocallyMetrizableBerwald I A (mKropinaMetric g b m) :=
      ((theorem7_localMetrizability_tfae hdim hm hcov hb hb₀ hmkb hA hdom hcov').out 2 1).mp hsym
    have hric' :=
      (isAffinelyRicciFlatConnection_iff_finslerRicciTensor_eq_zero_of_locallyMetrizable
        hA.isConicSubbundle hcov'
        ((isLocallyMetrizableBerwald_iff_of_isBerwaldConnection hA hcov').mp hloc)).mp haff_c
    exact ⟨hloc, fun p hp ↦ by ext u v; exact hric' p hp u v⟩
  · rintro ⟨hloc, hric⟩
    have haff_c :=
      (isAffinelyRicciFlatConnection_iff_finslerRicciTensor_eq_zero_of_locallyMetrizable
        hA.isConicSubbundle hcov'
        ((isLocallyMetrizableBerwald_iff_of_isBerwaldConnection hA hcov').mp hloc)).mpr
        fun p hp u v ↦ by rw [hric p hp]; simp
    exact (isAffinelyRicciFlatBerwald_iff_of_isBerwaldConnection hA hcov').mpr haff_c

/-- **Lemma 23 (`lem:coordchange`)**: any four-dimensional Ricci-flat Lorentzian metric `g` in
Brinkmann coordinates with `b = du` can locally be brought into harmonic pp-wave normal form
`g = -2 dū dv̄ + H̄(ū, x̄, ȳ) dū² + dx̄² + dȳ²`, `b = dū`, with
`∂_{x̄}² H̄ + ∂_{ȳ}² H̄ = 0`. -/
theorem lemma23_ricciFlat_brinkmann_to_harmonic_ppWave [I.Boundaryless]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hlor : IsLorentzianMetric 3 g)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {c₀ : OpenPartialHomeomorph M (ℝ × ℝ × (Fin 2 → ℝ))}
    (hc₀_src : ContMDiffOn I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) ∞ c₀ c₀.source)
    (hc₀_tgt : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) I ∞ c₀.symm c₀.target)
    (H₀' : ℝ × (Fin 2 → ℝ) → ℝ)
    (W₀ : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ)
    (h₀ : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ)
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x₀ : M} (hx₀ : x₀ ∈ c₀.source)
    (hb_coord : ∀ z ∈ c₀.target, ∀ ξ : ℝ × ℝ × (Fin 2 → ℝ),
      b (c₀.symm z) (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) I c₀.symm z ξ) = ξ.1)
    (hg_coord : ∀ z ∈ c₀.target, ∀ ξ η : ℝ × ℝ × (Fin 2 → ℝ),
      g (c₀.symm z) (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) I c₀.symm z ξ)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) I c₀.symm z η) =
        PseudoRiemannian.brinkmannBilinForm (H₀' (z.1, z.2.2)) (W₀ (z.1, z.2.2))
          (h₀ (z.1, z.2.2)) ξ η)
    (hric : ∀ y ∈ c₀.source, cov.ricciTensor y = 0) :
    ∃ (r : ℝ) (c : OpenPartialHomeomorph M (ℝ × ℝ × (Fin 2 → ℝ))) (H : ℝ × (Fin 2 → ℝ) → ℝ),
      0 < r ∧ ContMDiffOn I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) I ∞ c.symm c.target ∧ x₀ ∈ c.source ∧ c x₀ = 0 ∧
      c.target = Metric.ball 0 r ∧ c.source ⊆ c₀.source ∧
      ContDiffOn ℝ ∞ H (Set.Ioo (-r) r ×ˢ Metric.ball (0 : Fin 2 → ℝ) r) ∧
      (∀ z ∈ Metric.ball (0 : ℝ × ℝ × (Fin 2 → ℝ)) r, ∀ ξ : ℝ × ℝ × (Fin 2 → ℝ),
        b (c.symm z) (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) I c.symm z ξ) = ξ.1) ∧
      (∀ z ∈ Metric.ball (0 : ℝ × ℝ × (Fin 2 → ℝ)) r, ∀ ξ η : ℝ × ℝ × (Fin 2 → ℝ),
        g (c.symm z) (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) I c.symm z ξ)
          (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) I c.symm z η) =
          PseudoRiemannian.ppWaveBilinForm (H (z.1, z.2.2)) ξ η) ∧
      (∀ y ∈ c.source, b y = mvfderiv I (fun y' ↦ (c y').1) y) ∧
      (∀ y ∈ c.source, ∀ u₁ u₂ : TangentSpace I y,
        g y u₁ u₂ = PseudoRiemannian.ppWaveBilinForm (H ((c y).1, (c y).2.2))
          (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) c y u₁)
          (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) c y u₂)) ∧
      (∀ u ∈ Set.Ioo (-r) r, ∀ x ∈ Metric.ball (0 : Fin 2 → ℝ) r,
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ H (u, z)) y (Pi.single 0 1)) x (Pi.single 0 1) +
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ H (u, z)) y (Pi.single 1 1))
            x (Pi.single 1 1) = 0) := by
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (ℝ × ℝ × (Fin 2 → ℝ)) := by
    have h4 := g.finrank_eq_add_one_of_isLorentzianMetric hlor x₀
    simp [Module.finrank_prod] at h4 ⊢
    omega
  have hc₀_ext : c₀.IsExtendTransChart I ∞ :=
    isExtendTransChart_of_contMDiffOn hdim hc₀_src hc₀_tgt
  obtain ⟨r, c, H, hr, -, hc_src, hc_tgt, hx₀c, hcx₀, hc_tgt_eq, hc_sub, hH, hb_c, hg_c,
      hb_pull, hg_pull, hharm⟩ :=
    PseudoRiemannian.exists_ppWaveChart_of_ricciFlat_brinkmannChart g hlor hcov hc₀_ext H₀' W₀ h₀
      hx₀ hb_coord hg_coord hric
  exact ⟨r, c, H, hr, hc_src, hc_tgt, hx₀c, hcx₀, hc_tgt_eq, hc_sub, hH, hb_c, hg_c, hb_pull,
    hg_pull, hharm⟩

/-- **Proposition 24 (`prop:poep`, Eq. (39))**: a locally metrizable Berwald `(1+3)`D
`m`-Kropina space with nowhere-vanishing null `1`-form (`|b|² = 0`) is Ricci-flat if and only if
around every point there exist local coordinates `(u, v, x¹ , x²)` and a transversely harmonic
function `H(u, x)` (`δ^{ab} ∂_a ∂_b H = 0`) such that
`F = |-2 du dv + H(u, x) du² + δ_{ab} dx^a dx^b|^((1 + m)/2) * (du)^(-m)`. -/
theorem prop24_null_locallyMetrizable_ricciFlat_iff [I.Boundaryless]
    {m : ℝ} (hm : m ≠ 0)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hlor : IsLorentzianMetric 3 g)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hb₀ : ∀ x : M, b x ≠ 0)
    (hnull : ∀ x : M, covectorNormSqManifold g b x = 0)
    {A : Set (TangentBundle I M)}
    (hA : IsManifoldFinslerMetric I A (mKropinaMetric g b m))
    (hdom : ∀ p ∈ A, g p.proj p.snd p.snd ≠ 0 ∧ 0 < b p.proj p.snd)
    (hB : IsBerwaldMetric I A (mKropinaMetric g b m))
    (hloc : IsLocallyMetrizableBerwald I A (mKropinaMetric g b m)) :
    (∀ p ∈ A, finslerRicciTensor I (mKropinaMetric g b m) p.proj p.snd = 0) ↔
      ∀ x₀ : M, ∃ (r : ℝ) (c : OpenPartialHomeomorph M (ℝ × ℝ × (Fin 2 → ℝ)))
        (H : ℝ × (Fin 2 → ℝ) → ℝ),
        0 < r ∧ ContMDiffOn I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) ∞ c c.source ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) I ∞ c.symm c.target ∧
        x₀ ∈ c.source ∧ c x₀ = 0 ∧ c.target = Metric.ball 0 r ∧
        ContDiffOn ℝ ∞ H (Set.Ioo (-r) r ×ˢ Metric.ball (0 : Fin 2 → ℝ) r) ∧
        (∀ u ∈ Set.Ioo (-r) r, ∀ x ∈ Metric.ball (0 : Fin 2 → ℝ) r,
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ H (u, z)) y (Pi.single 0 1)) x (Pi.single 0 1) +
            fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ H (u, z)) y (Pi.single 1 1))
              x (Pi.single 1 1) = 0) ∧
        (∀ p ∈ A, p.proj ∈ c.source →
          PseudoRiemannian.ppWaveBilinForm (H ((c p.proj).1, (c p.proj).2.2))
            (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) c p.proj p.snd)
            (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) c p.proj p.snd) ≠ 0 ∧
          0 < (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) c p.proj p.snd).1 ∧
          mKropinaMetric g b m p =
            |PseudoRiemannian.ppWaveBilinForm (H ((c p.proj).1, (c p.proj).2.2))
              (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) c p.proj p.snd)
              (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) c p.proj p.snd)| ^ ((1 + m) / 2) *
              ((mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) c p.proj p.snd).1) ^ (-m)) := by
  constructor
  · intro hricF x₀
    have hdim2 : Module.finrank ℝ E = 2 + 2 :=
      g.finrank_eq_add_one_of_isLorentzianMetric hlor x₀
    have hdim4 : Module.finrank ℝ E = Module.finrank ℝ (ℝ × ℝ × (Fin 2 → ℝ)) := by
      simpa [Module.finrank_prod, Module.finrank_pi] using hdim2
    obtain ⟨cov', hcov'_sm, hcov'⟩ := (isBerwaldMetric_iff I).1 hB
    let _ := hcov'_sm
    have haff_conn : IsAffinelyRicciFlatConnection cov' :=
      (isAffinelyRicciFlatConnection_iff_finslerRicciTensor_eq_zero_of_locallyMetrizable
        hA.isConicSubbundle hcov'
        ((isLocallyMetrizableBerwald_iff_of_isBerwaldConnection hA hcov').1 hloc)).mpr
          fun p hp u v ↦ by rw [hricF p hp]; simp
    have haff : ∀ x : M, cov'.ricciTensor x = 0 :=
      (isAffinelyRicciFlatConnection_iff).mp haff_conn
    obtain ⟨φ, ψ, H₀, W₀, h₀, hx₀φ, hφ_src, hφ_tgt, hψ, -, -, -, -, hg_chart, hb_chart⟩ :=
      (prop12_null_metrization_classification hdim2 (by omega) hm hcov hb hb₀ hnull hA hdom
        hB).mp hloc x₀
    let U : Opens M := ⟨φ.source, φ.open_source⟩
    obtain ⟨hF_eq, hgT_chart, hlc_cov'U, hcovU_eq⟩ :=
      prop12_null_metrization_explicit hdim2 (by omega) hm hcov hb hb₀ hA hdom hcov'
        hφ_src hφ_tgt hψ hg_chart hb_chart
    let hψU : ContMDiff I 𝓘(ℝ) ∞ (fun x : U ↦ ψ (x : M)) :=
      hψ.comp_contMDiff contMDiff_subtype_val fun x ↦ x.2
    let hφ_exp : ContMDiff I 𝓘(ℝ) ∞ (fun x : U ↦ Real.exp (-2 * m * ψ (x : M))) :=
      Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hψU)
    let gT := (g.restrictOpenTangentSpace U).rescale
      (fun x : U ↦ Real.exp (-2 * m * ψ (x : M))) hφ_exp (fun _ ↦ (Real.exp_pos _).ne')
    have hlor_gT : IsLorentzianMetric 3 gT :=
      isLorentzianMetric_rescale_of_pos (hlor.restrictOpen U) hφ_exp (fun _ ↦ Real.exp_pos _)
    let _ : ContMDiffCovariantDerivative (PseudoRiemannian.restrictCovariantDerivative cov' U) ∞ :=
      PseudoRiemannian.contMDiffCovariantDerivative_restrictCovariantDerivative cov' U
    have hric_U : ∀ y : U, (PseudoRiemannian.restrictCovariantDerivative cov' U).ricciTensor y =
      0 :=
      fun y ↦ by
        ext u v
        rw [PseudoRiemannian.restrictCovariantDerivative_ricciTensor cov' U y u v, haff (y : M)]
        rfl
    obtain ⟨c₀, hc₀_univ, hc₀_tgt_eq, hc₀_val, hc₀_symm_val, hc₀_src, hc₀_tgt, hc₀_ext, hmf₀⟩ :=
      restrictChartToSource hdim4 hx₀φ hφ_src hφ_tgt
    let b₀ : (x : U) → TangentSpace I x →L[ℝ] ℝ :=
      fun x ↦ (ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin 2 → ℝ))).comp
        (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) c₀ x)
    have hb₀_coord : ∀ z ∈ c₀.target, ∀ ξ : ℝ × ℝ × (Fin 2 → ℝ),
        b₀ (c₀.symm z) (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) I c₀.symm z ξ) = ξ.1 := by
      intro z hz ξ
      have hinv := (isInvertible_mfderiv_chart_and_symm hc₀_src hc₀_tgt
        (hc₀_univ ▸ Set.mem_univ (c₀.symm z))).2
      have h1 := DFunLike.congr_fun hinv ξ
      rw [c₀.right_inv hz] at h1
      change mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) c₀ (c₀.symm z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) I c₀.symm z ξ) =
        (ξ : ℝ × ℝ × (Fin 2 → ℝ)) at h1
      dsimp only [b₀]
      exact congrArg Prod.fst h1
    have hgT_coord : ∀ z ∈ c₀.target, ∀ ξ η : ℝ × ℝ × (Fin 2 → ℝ),
        gT (c₀.symm z) (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) I c₀.symm z ξ)
          (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) I c₀.symm z η) =
          PseudoRiemannian.brinkmannBilinForm (H₀ (z.1, z.2.2)) (W₀ (z.1, z.2.2))
            (h₀ (z.1, z.2.2)) ξ η := by
      intro z hz ξ η
      rw [hgT_chart (c₀.symm z), hmf₀ z (hc₀_tgt_eq ▸ hz) ξ, hmf₀ z (hc₀_tgt_eq ▸ hz) η,
        hc₀_symm_val z (hc₀_tgt_eq ▸ hz)]
      have hmf_φ : ∀ ζ : ℝ × ℝ × (Fin 2 → ℝ),
          mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) φ (φ.symm z)
            (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) I φ.symm z ζ) = ζ := fun ζ ↦ by
        have hinv := (isInvertible_mfderiv_chart_and_symm hφ_src hφ_tgt
          (φ.map_target (hc₀_tgt_eq ▸ hz))).2
        have h1 := DFunLike.congr_fun hinv ζ
        rwa [φ.right_inv (hc₀_tgt_eq ▸ hz)] at h1
      rw [hmf_φ ξ, hmf_φ η, φ.right_inv (hc₀_tgt_eq ▸ hz)]
    obtain ⟨r, cU, H, hr, -, hcU_src, hcU_tgt, hx₀cU, hcU_x₀, hcU_tgt_eq, -, hH, -,
        -, hb_pull, hg_pull, hharm⟩ :=
      PseudoRiemannian.exists_ppWaveChart_of_ricciFlat_brinkmannChart gT hlor_gT hlc_cov'U
        hc₀_ext H₀ W₀ h₀ (b := b₀) (x₀ := ⟨x₀, hx₀φ⟩) (hc₀_univ ▸ Set.mem_univ _) hb₀_coord
        hgT_coord (fun y _ ↦ hric_U y)
    obtain ⟨c, hc_src_eq, hc_tgt_eq, hc_val, -, hc_src, hc_tgt, -⟩ :=
      liftChartFromOpen hcU_src hcU_tgt
    have hx₀c : x₀ ∈ c.source := by rw [hc_src_eq]; exact ⟨⟨x₀, hx₀φ⟩, hx₀cU, rfl⟩
    have hcx₀ : c x₀ = 0 := by rw [hc_val ⟨x₀, hx₀φ⟩ hx₀cU, hcU_x₀]
    refine ⟨r, c, H, hr, hc_src, hc_tgt, hx₀c, hcx₀, hc_tgt_eq.trans hcU_tgt_eq, hH, hharm,
      fun p hp hpc ↦ ?_⟩
    have hpc_ex : p.proj ∈ Subtype.val '' cU.source := hc_src_eq ▸ hpc
    obtain ⟨y, hycU, hyp⟩ := hpc_ex
    rcases p with ⟨xp, yp⟩
    dsimp only at hyp hpc ⊢
    subst hyp
    have hmf_dc : mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) c (y : M) yp =
        mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) cU y
          ((tangentSpaceOpenEquiv (I := I) y).symm yp) := by
      have hev : (⇑c ∘ (Subtype.val : U → M)) =ᶠ[𝓝 y] ⇑cU :=
        Filter.eventually_of_mem (cU.open_source.mem_nhds hycU) fun y' hy' ↦ hc_val y' hy'
      have h2 := DFunLike.congr_fun
        (hev.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ))))
        ((tangentSpaceOpenEquiv (I := I) y).symm yp)
      have h2' : mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) (⇑c ∘ (Subtype.val : U → M)) y
          ((tangentSpaceOpenEquiv (I := I) y).symm yp) =
          mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) cU y
            ((tangentSpaceOpenEquiv (I := I) y).symm yp) :=
        h2.trans rfl
      have h3 := TauCeti.Manifold.mfderiv_comp_subtype_val_apply (I := 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)))
        (J := I) (f := ⇑c) (x := y) ((tangentSpaceOpenEquiv (I := I) y).symm yp)
      have hv_eq : (((tangentSpaceOpenEquiv (I := I) y).symm yp :
          TangentSpace I y) : TangentSpace I (y : M)) = yp :=
        (TauCeti.Manifold.tangentSpaceOpenEquiv_apply (I := I) y _).symm.trans
          ((tangentSpaceOpenEquiv (I := I) y).apply_symm_apply yp)
      rw [← h2', h3, hv_eq]
    have hgT_val : gT y ((tangentSpaceOpenEquiv (I := I) y).symm yp)
          ((tangentSpaceOpenEquiv (I := I) y).symm yp) =
        PseudoRiemannian.ppWaveBilinForm (H ((c (y : M)).1, (c (y : M)).2.2))
          (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) c (y : M) yp)
          (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) c (y : M) yp) := by
      rw [hg_pull y hycU, hmf_dc, hc_val y hycU]
    have hmf_dφ : (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) φ (y : M) yp).1 =
        (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) c (y : M) yp).1 := by
      have hb0_cU := hb_pull y hycU
      have hval1 := congrArg (fun L : TangentSpace I y →L[ℝ] ℝ ↦
        L ((tangentSpaceOpenEquiv (I := I) y).symm yp)) hb0_cU
      have hcU_d := (hcU_src.contMDiffAt (cU.open_source.mem_nhds hycU)).mdifferentiableAt (by simp)
      have hcomp := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin 2 → ℝ))).hasFDerivAt.hasMFDerivAt.comp
        y hcU_d.hasMFDerivAt).mfderiv
      have hrhs : mvfderiv I (fun y' ↦ (cU y').1) y ((tangentSpaceOpenEquiv (I := I) y).symm yp) =
          (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) cU y
            ((tangentSpaceOpenEquiv (I := I) y).symm yp)).1 := by
        change (mfderiv I 𝓘(ℝ) ((ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin 2 → ℝ))) ∘ cU) y)
          ((tangentSpaceOpenEquiv (I := I) y).symm yp) = _
        rw [hcomp]
        rfl
      have hlhs : b₀ y ((tangentSpaceOpenEquiv (I := I) y).symm yp) =
          (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) c₀ y
            ((tangentSpaceOpenEquiv (I := I) y).symm yp)).1 := rfl
      rw [hlhs, hrhs] at hval1
      have hmf_c₀ : mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) c₀ y
            ((tangentSpaceOpenEquiv (I := I) y).symm yp) =
          mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) φ (y : M) yp := by
        have h1 : (⇑c₀) = (⇑φ) ∘ Subtype.val := funext hc₀_val
        have h2 := TauCeti.Manifold.mfderiv_comp_subtype_val_apply (I := 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)))
          (J := I) (f := ⇑φ) (x := y) ((tangentSpaceOpenEquiv (I := I) y).symm yp)
        have h3 : mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) (⇑c₀) y
            ((tangentSpaceOpenEquiv (I := I) y).symm yp) =
            mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) (⇑φ) (y : M)
              ((tangentSpaceOpenEquiv (I := I) y).symm yp) := by
          rw [h1]; exact h2
        have hv_eq : (((tangentSpaceOpenEquiv (I := I) y).symm yp :
            TangentSpace I y) : TangentSpace I (y : M)) = yp :=
          (TauCeti.Manifold.tangentSpaceOpenEquiv_apply (I := I) y _).symm.trans
            ((tangentSpaceOpenEquiv (I := I) y).apply_symm_apply yp)
        rw [h3, hv_eq]
      rw [← hmf_c₀, hval1, hmf_dc]
    have hgT_ne : PseudoRiemannian.ppWaveBilinForm (H ((c (y : M)).1, (c (y : M)).2.2))
          (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) c (y : M) yp)
          (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) c (y : M) yp) ≠ 0 := by
      rw [← hgT_val]
      simp only [gT, ContMDiffNondegenerateMetric.rescale_apply,
        ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
        ContinuousLinearEquiv.apply_symm_apply]
      exact mul_ne_zero (Real.exp_pos _).ne' (hdom ⟨(y : M), yp⟩ hp).1
    have hdu_pos : 0 < (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) c (y : M) yp).1 := by
      rw [← hmf_dφ]
      have hbp := hb_chart (y : M) y.2 yp
      have hpos : 0 < Real.exp ((1 + m) * ψ (y : M)) *
          (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) φ (y : M) yp).1 := by
        rw [← hbp]; exact (hdom ⟨(y : M), yp⟩ hp).2
      exact pos_of_mul_pos_right hpos (Real.exp_pos _).le
    refine ⟨hgT_ne, hdu_pos, ?_⟩
    rw [hF_eq ⟨(y : M), yp⟩ hp y.2, hmf_dφ]
    have hbrink_eq : PseudoRiemannian.brinkmannBilinForm (H₀ ((φ (y : M)).1, (φ (y : M)).2.2))
          (W₀ ((φ (y : M)).1, (φ (y : M)).2.2)) (h₀ ((φ (y : M)).1, (φ (y : M)).2.2))
          (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) φ (y : M) yp)
          (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) φ (y : M) yp) =
        PseudoRiemannian.ppWaveBilinForm (H ((c (y : M)).1, (c (y : M)).2.2))
          (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) c (y : M) yp)
          (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) c (y : M) yp) := by
      rw [← hgT_val, hgT_chart y ((tangentSpaceOpenEquiv (I := I) y).symm yp)
        ((tangentSpaceOpenEquiv (I := I) y).symm yp), ContinuousLinearEquiv.apply_symm_apply]
    rw [hbrink_eq]
  · intro hlocal p₀ hp₀
    rcases p₀ with ⟨x₀, y₀⟩
    obtain ⟨r, c, H, hr, hc_src, hc_tgt, hx₀, -, hc_tgt_eq, hH_sm, hharm, hcoord⟩ := hlocal x₀
    have hdim : Module.finrank ℝ E = Module.finrank ℝ (ℝ × ℝ × (Fin 2 → ℝ)) := by
      have h4 := g.finrank_eq_add_one_of_isLorentzianMetric hlor x₀
      simp [Module.finrank_prod] at h4 ⊢
      omega
    let U : Opens M := ⟨c.source, c.open_source⟩
    obtain ⟨cU, hcU_univ, hcU_tgt_eq, hcU_val, -, hcU_src, hcU_tgt, hcU_ext, -⟩ :=
      restrictChartToSource hdim hx₀ hc_src hc_tgt
    have hK_sm : ContDiffOn ℝ ∞
        (fun z : ℝ × ℝ × (Fin 2 → ℝ) ↦ PseudoRiemannian.ppWaveBilinForm (H (z.1, z.2.2)))
        cU.target := by
      have hH_comp : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × (Fin 2 → ℝ) ↦ H (z.1, z.2.2)) cU.target := by
        refine hH_sm.comp ((contDiff_fst.prodMk contDiff_snd.snd).contDiffOn) fun z hz ↦ ?_
        have hball : z ∈ Metric.ball (0 : ℝ × ℝ × (Fin 2 → ℝ)) r := by
          rwa [← hc_tgt_eq, ← hcU_tgt_eq]
        rw [Metric.mem_ball, dist_zero_right] at hball
        refine ⟨?_, ?_⟩
        · have hz1 : ‖z.1‖ < r := (norm_fst_le z).trans_lt hball
          rw [Real.norm_eq_abs, abs_lt] at hz1
          exact hz1
        · rw [Metric.mem_ball, dist_zero_right]
          exact (norm_snd_le (z.2.1, z.2.2)).trans_lt ((norm_snd_le z).trans_lt hball)
      exact PseudoRiemannian.contDiff_ppWaveBilinForm.comp_contDiffOn hH_comp
    let gU := pullbackMetricOfChart hcU_univ hcU_src hcU_tgt
      (fun z : ℝ × ℝ × (Fin 2 → ℝ) ↦ PseudoRiemannian.ppWaveBilinForm (H (z.1, z.2.2)))
      hK_sm (fun z _ ↦ PseudoRiemannian.ppWaveBilinForm_isSymm _)
      (fun z _ ↦ PseudoRiemannian.ppWaveBilinForm_nondegenerate _)
    let bU : (x : U) → TangentSpace I x →L[ℝ] ℝ :=
      fun x ↦ (ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin 2 → ℝ))).comp
        (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) cU x)
    have hbU_coord : ∀ z ∈ cU.target, ∀ ξ : ℝ × ℝ × (Fin 2 → ℝ),
        bU (cU.symm z) (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) I cU.symm z ξ) = ξ.1 := by
      intro z hz ξ
      have hinv := (isInvertible_mfderiv_chart_and_symm hcU_src hcU_tgt
        (hcU_univ ▸ Set.mem_univ (cU.symm z))).2
      have h1 := DFunLike.congr_fun hinv ξ
      rw [cU.right_inv hz] at h1
      change mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) cU (cU.symm z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) I cU.symm z ξ) =
        (ξ : ℝ × ℝ × (Fin 2 → ℝ)) at h1
      dsimp only [bU]
      exact congrArg Prod.fst h1
    have hgU_coord : ∀ z ∈ cU.target, ∀ ξ η : ℝ × ℝ × (Fin 2 → ℝ),
        gU (cU.symm z) (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) I cU.symm z ξ)
          (mfderiv 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) I cU.symm z η) =
          PseudoRiemannian.ppWaveBilinForm (H (z.1, z.2.2)) ξ η := fun z hz ξ η ↦
      pullbackMetricOfChart_coord hcU_univ hcU_src hcU_tgt _ hK_sm
        (fun _ _ ↦ PseudoRiemannian.ppWaveBilinForm_isSymm _)
        (fun _ _ ↦ PseudoRiemannian.ppWaveBilinForm_nondegenerate _) hz ξ η
    have hH_harm : ∀ z ∈ cU.target,
        fderiv ℝ (fun y ↦ fderiv ℝ (fun t ↦ H (z.1, t)) y (Pi.single 0 1)) z.2.2
            (Pi.single 0 1) +
          fderiv ℝ (fun y ↦ fderiv ℝ (fun t ↦ H (z.1, t)) y (Pi.single 1 1)) z.2.2
            (Pi.single 1 1) = 0 := by
      intro z hz
      have hball : z ∈ Metric.ball (0 : ℝ × ℝ × (Fin 2 → ℝ)) r := by
        rwa [← hc_tgt_eq, ← hcU_tgt_eq]
      rw [Metric.mem_ball, dist_zero_right] at hball
      have hz1 : z.1 ∈ Set.Ioo (-r) r := by
        have h1 : ‖z.1‖ < r := (norm_fst_le z).trans_lt hball
        rwa [Real.norm_eq_abs, abs_lt] at h1
      have hz22 : z.2.2 ∈ Metric.ball (0 : Fin 2 → ℝ) r := by
        rw [Metric.mem_ball, dist_zero_right]
        exact (norm_snd_le (z.2.1, z.2.2)).trans_lt ((norm_snd_le z).trans_lt hball)
      exact hharm z.1 hz1 z.2.2 hz22
    let _ : ContMDiffCovariantDerivative gU.leviCivitaConnection ∞ :=
      gU.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    obtain ⟨hbU_sm_on, -, -, hbU_par, hric_gU⟩ :=
      PseudoRiemannian.ricciTensor_eq_zero_and_parallel_null_of_ppWaveChart gU
        gU.isLeviCivitaConnection_leviCivitaConnection hcU_ext H hbU_coord hgU_coord hH_harm
    rw [hcU_univ] at hbU_sm_on hbU_par hric_gU
    have hbU_sm := contMDiffOn_univ.mp hbU_sm_on
    have hlocal_eq : ∀ p ∈ A, (hp : p.proj ∈ U) →
        gU ⟨p.proj, hp⟩ ((tangentSpaceOpenEquiv (I := I) ⟨p.proj, hp⟩).symm p.snd)
            ((tangentSpaceOpenEquiv (I := I) ⟨p.proj, hp⟩).symm p.snd) ≠ 0 ∧
          0 < bU ⟨p.proj, hp⟩ ((tangentSpaceOpenEquiv (I := I) ⟨p.proj, hp⟩).symm p.snd) ∧
          mKropinaMetric g b m p = mKropinaMetric gU bU m
            ⟨⟨p.proj, hp⟩, (tangentSpaceOpenEquiv (I := I) ⟨p.proj, hp⟩).symm p.snd⟩ := by
      intro p hp hpx
      have hmf_cU : mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) cU ⟨p.proj, hpx⟩
            ((tangentSpaceOpenEquiv (I := I) ⟨p.proj, hpx⟩).symm p.snd) =
          mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) c p.proj p.snd := by
        have h1 : (⇑cU) = (⇑c) ∘ Subtype.val := funext hcU_val
        have h2 := TauCeti.Manifold.mfderiv_comp_subtype_val_apply (I := 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)))
          (J := I) (f := ⇑c) (x := (⟨p.proj, hpx⟩ : U))
          ((tangentSpaceOpenEquiv (I := I) ⟨p.proj, hpx⟩).symm p.snd)
        have h3 : mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) (⇑cU) ⟨p.proj, hpx⟩
            ((tangentSpaceOpenEquiv (I := I) ⟨p.proj, hpx⟩).symm p.snd) =
            mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) (⇑c) p.proj
              ((tangentSpaceOpenEquiv (I := I) ⟨p.proj, hpx⟩).symm p.snd) := by
          rw [h1]; exact h2
        have hv_eq : (((tangentSpaceOpenEquiv (I := I) (U := U) ⟨p.proj, hpx⟩).symm p.snd :
            TangentSpace I (⟨p.proj, hpx⟩ : U)) : TangentSpace I p.proj) = p.snd :=
          (TauCeti.Manifold.tangentSpaceOpenEquiv_apply (I := I) (U :=
            U) ⟨p.proj, hpx⟩ _).symm.trans
            ((tangentSpaceOpenEquiv (I := I) (U := U) ⟨p.proj, hpx⟩).apply_symm_apply p.snd)
        rw [h3, hv_eq]
      have hc_eq : cU ⟨p.proj, hpx⟩ = c p.proj := hcU_val ⟨p.proj, hpx⟩
      have h_gU : gU ⟨p.proj, hpx⟩ ((tangentSpaceOpenEquiv (I := I) ⟨p.proj, hpx⟩).symm p.snd)
            ((tangentSpaceOpenEquiv (I := I) ⟨p.proj, hpx⟩).symm p.snd) =
          PseudoRiemannian.ppWaveBilinForm (H ((c p.proj).1, (c p.proj).2.2))
            (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) c p.proj p.snd)
            (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) c p.proj p.snd) := by
        rw [pullbackMetricOfChart_apply, hc_eq]
        exact congrArg (fun ξ : ℝ × ℝ × (Fin 2 → ℝ) ↦
          PseudoRiemannian.ppWaveBilinForm (H ((c p.proj).1, (c p.proj).2.2)) ξ ξ) hmf_cU
      have h_bU : bU ⟨p.proj, hpx⟩ ((tangentSpaceOpenEquiv (I := I) ⟨p.proj, hpx⟩).symm p.snd) =
          (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) c p.proj p.snd).1 := by
        dsimp only [bU]
        change (mfderiv I 𝓘(ℝ, ℝ × ℝ × (Fin 2 → ℝ)) cU ⟨p.proj, hpx⟩
          ((tangentSpaceOpenEquiv (I := I) ⟨p.proj, hpx⟩).symm p.snd)).1 = _
        rw [hmf_cU]
      obtain ⟨hpp_ne, hdu_pos, hm_eq⟩ := hcoord p hp hpx
      refine ⟨h_gU ▸ hpp_ne, h_bU ▸ hdu_pos, ?_⟩
      rw [hm_eq, mKropinaMetric_apply, manifoldAlpha_apply, manifoldBeta_apply, h_gU, h_bU,
        Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg _),
        show (1 / 2 : ℝ) * (1 + m) = (1 + m) / 2 by ring]
    ext u v
    exact finslerRicciTensor_eq_zero_of_local_parallel_ricciFlat hA U hx₀ gU hbU_sm
      (fun x ↦ hbU_par x _root_.trivial) (fun x ↦ hric_gU x _root_.trivial) m hlocal_eq y₀ hp₀ u v

/-- **Concrete Non-Flat 4D Gravitational pp-Wave Witness for Proposition 24**: on
`ℝ × ℝ × (Fin 2 → ℝ)` with `ppWaveWitness4Metric`, `b = du`, `m = 2`, the conic `m`-Kropina
domain is nonempty, `(g, b)` gives a locally metrizable Berwald `(1+3)`D `m`-Kropina space with
`|b|² = 0`, `ppWaveWitness4Metric` is genuinely non-flat (`curvatureTensor ≠ 0`), and both sides
of `prop24_null_locallyMetrizable_ricciFlat_iff` hold. -/
theorem prop24_ppWaveWitness4_witness :
    let F4 := ℝ × ℝ × (Fin 2 → ℝ)
    let I4 := 𝓘(ℝ, F4)
    let g := PseudoRiemannian.ppWaveWitness4Metric
    let b : (p : F4) → TangentSpace I4 p →L[ℝ] ℝ :=
      fun _ ↦ ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin 2 → ℝ))
    let A := mKropinaConicDomain g b 2
    let _ : ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
      g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    A.Nonempty ∧
      IsLorentzianMetric 3 g ∧
      (∀ p : F4, b p ≠ 0) ∧
      (∀ p : F4, covectorNormSqManifold g b p = 0) ∧
      (∀ p : F4, g.leviCivitaConnection.curvatureTensor p ≠ 0) ∧
      IsManifoldFinslerMetric I4 A (mKropinaMetric g b 2) ∧
      IsBerwaldMetric I4 A (mKropinaMetric g b 2) ∧
      IsLocallyMetrizableBerwald I4 A (mKropinaMetric g b 2) ∧
      (∀ p ∈ A, finslerRicciTensor I4 (mKropinaMetric g b 2) p.proj p.snd = 0) := by
  intro F4 I4 g b A
  have : ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
    g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  obtain ⟨hlor, hb_sm, hb_ne, hb_null, hb_par, hric_g, hcurv_ne⟩ :=
    PseudoRiemannian.ppWaveWitness4Metric_witness
  have hcov := g.isLeviCivitaConnection_leviCivitaConnection
  have hnull : ∀ p : F4, covectorNormSqManifold g b p = 0 := fun p ↦ by
    rw [covectorNormSqManifold_apply]
    exact hb_null p
  have hA : IsManifoldFinslerMetric I4 A (mKropinaMetric g b 2) :=
    isManifoldFinslerMetric_mKropinaMetric g hb_sm (by norm_num) hb_ne
      (fun _ ↦ Or.inl (by norm_num))
  have hdom : ∀ p ∈ A, g p.proj p.snd p.snd ≠ 0 ∧ 0 < b p.proj p.snd := fun p hp ↦ by
    dsimp only [A] at hp
    rw [mKropinaConicDomain_def, Set.mem_ofPred_eq] at hp
    exact ⟨hp.1, hp.2.1⟩
  have hberw_conn : IsBerwaldConnection I4 A (mKropinaMetric g b 2) g.leviCivitaConnection :=
    isBerwaldConnection_mKropinaMetric_of_isParallel hcov hb_sm hb_par hA hdom
  have hB : IsBerwaldMetric I4 A (mKropinaMetric g b 2) :=
    (isBerwaldMetric_iff I4).mpr ⟨g.leviCivitaConnection, inferInstance, hberw_conn⟩
  have hmetr : IsMetrizableBerwald I4 A (mKropinaMetric g b 2) :=
    (isMetrizableBerwald_iff I4).mpr
      ⟨g.leviCivitaConnection, inferInstance, hberw_conn,
        (isMetrizableConnection_iff).mpr ⟨g, hcov⟩⟩
  have hloc : IsLocallyMetrizableBerwald I4 A (mKropinaMetric g b 2) :=
    hmetr.isLocallyMetrizableBerwald
  have hricF : ∀ p ∈ A, finslerRicciTensor I4 (mKropinaMetric g b 2) p.proj p.snd = 0 := by
    have haff_conn : IsAffinelyRicciFlatConnection g.leviCivitaConnection :=
      (isAffinelyRicciFlatConnection_iff).mpr hric_g
    have hric' :=
      ((isAffinelyRicciFlatConnection_iff_finslerRicciTensor_eq_zero_of_locallyMetrizable
        hA.isConicSubbundle hberw_conn
        ((isLocallyMetrizableBerwald_iff_of_isBerwaldConnection hA hberw_conn).mp hloc)).mp
          haff_conn)
    exact fun p hp ↦ by ext u v; exact hric' p hp u v
  have hne : A.Nonempty := by
    dsimp only [A]
    let y₀ : TangentSpace I4 (0 : F4) :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : F4)).symm (1, 1, 0)
    refine ⟨⟨(0 : F4), y₀⟩, ?_⟩
    rw [mKropinaConicDomain_def, Set.mem_ofPred_eq, mKropinaDetFactor_apply]
    have hg0 : g (0 : F4) y₀ y₀ = -2 := by
      dsimp only [F4, I4, g, y₀]
      refine (PseudoRiemannian.ppWaveWitness4Metric_apply 0 _ _).trans ?_
      change PseudoRiemannian.ppWaveWitness4Bilin 0 (1, 1, 0) (1, 1, 0) = -2
      rw [PseudoRiemannian.ppWaveWitness4Bilin_apply]
      norm_num
    have hb0 : b (0 : F4) y₀ = 1 := rfl
    rw [hg0, hb0, hnull 0]
    norm_num
  exact ⟨hne, hlor, hb_ne, hnull, hcurv_ne, hA, hB, hloc, hricF⟩

end NullRicciFlat

end Papers.arxiv_2407_00094

end
