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

public import Papers.arxiv_2402_05105.GaugeFixingTheorems
public import Papers.arxiv_2402_05105.Parametrization

import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction

/-!
# Type II Gauge Fixing, Open-Submanifold Restriction, and TTNC Parametrisation Converses

This module completes the formalization of Section 3.2 and Subsection 4.1 of
von Blanckenburg and Schwartz (`arXiv:2402.05105v1`), under standard Lean axioms:

1. **Type II contact Hamilton--Jacobi reduction and Theorem 1 (`frobeniusTypeIIContactHamiltonian`,
   `thm_Bargmann_gauge_v_0_typeII`)**:
   solves the contact Hamilton--Jacobi PDE (Eq. 3.6) for `ζ = -χ v₀` in a Frobenius chart
   `τ = f dt` to obtain a local Type II gauge transformation fixing `φ̂ = 0` and `a_v = 0` for
   finitely differentiable (`3 ≤ r`) and smooth (`r = ∞`) fields.
2. **Open-submanifold restriction (`GalileiManifold.pullbackOpen`, `pullbackOpenVectorField`,
   `BargmannForm.pullbackOpen`, `BargmannForm.rep_eq_zeroBargmannForm_of_rep_univ_eq_zero`)**:
   restricts Galilei manifolds, vector fields, and Bargmann forms to open submanifolds
   `U : TopologicalSpace.Opens M`, and shows any Bargmann form with `a_{v₀} = 0` coincides with
   `zeroBargmannForm`.
3. **Converse completeness of Theorems 2 and 3 (`thm_param_TTNC_converse_typeI`,
   `thm_param_TTNC_converse_typeII`, `thm_param_TTNC_Sigma_converse_typeI`,
   `thm_param_TTNC_Sigma_converse_typeII`)**:
   proves that locally around every point `x₀`, any twistless-torsional Galilei manifold with a
   Bargmann form arises up to Type I or Type II gauge transformation from `(h, v)` satisfying
   Eqs. (4.1)–(4.2) and from `(Σ, γ)` satisfying Eqs. (4.3)–(4.4).
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti
open scoped ContDiff Manifold Topology BigOperators

namespace Papers.arxiv_2402_05105

section TypeIIGaugeFixing

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 2 M] {r : ℕ∞} {n : ℕ}

/-- Coordinate contact Hamiltonian `H_II(t, x, z, p)` of Eq. (3.6) for `ζ = -χ v₀` in a Frobenius
chart `ψ` with `τ = f dt`. -/
def frobeniusTypeIIContactHamiltonian (G : GalileiManifold I M (r + 1) n)
    (ψ : M → ℝ × EuclideanSpace ℝ (Fin n)) (Φ : ℝ × EuclideanSpace ℝ (Fin n) → M)
    (f : M → ℝ) (v₀ vHat : ∀ y : M, TangentSpace I y) (phiHat : M → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  let y := Φ (q.1, q.2.1)
  let η : TangentSpace I y →L[ℝ] ℝ :=
    ∑ a : Fin n, (q.2.2.2.ofLp a) •
      (((EuclideanSpace.proj a).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))).comp
        (mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ y))
  let ιv := covectorAt ((mextDeriv G.clockForm).interior v₀) y
  frobeniusTypeIHamiltonian G ψ Φ f vHat phiHat (q.1, q.2.1, q.2.2.2) +
    q.2.2.1 * f y * (mextDeriv G.clockForm).interior v₀ y ![vHat y] +
    q.2.2.1 * f y * G.spaceMetric y ιv η +
    (q.2.2.1 ^ 2 / 2) * f y * G.spaceMetric y ιv ιv

omit [FiniteDimensional ℝ E] in
@[simp]
theorem frobeniusTypeIIContactHamiltonian_apply (G : GalileiManifold I M (r + 1) n)
    (ψ : M → ℝ × EuclideanSpace ℝ (Fin n)) (Φ : ℝ × EuclideanSpace ℝ (Fin n) → M)
    (f : M → ℝ) (v₀ vHat : ∀ y : M, TangentSpace I y) (phiHat : M → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n)) :
    frobeniusTypeIIContactHamiltonian G ψ Φ f v₀ vHat phiHat q =
      let y := Φ (q.1, q.2.1)
      let η : TangentSpace I y →L[ℝ] ℝ :=
        ∑ a : Fin n, (q.2.2.2.ofLp a) •
          (((EuclideanSpace.proj a).comp
            (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))).comp
            (mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ y))
      let ιv := covectorAt ((mextDeriv G.clockForm).interior v₀) y
      frobeniusTypeIHamiltonian G ψ Φ f vHat phiHat (q.1, q.2.1, q.2.2.2) +
        q.2.2.1 * f y * (mextDeriv G.clockForm).interior v₀ y ![vHat y] +
        q.2.2.1 * f y * G.spaceMetric y ιv η +
        (q.2.2.1 ^ 2 / 2) * f y * G.spaceMetric y ιv ιv := by
  rfl

/-- **Theorem 1 (`thm_Bargmann_gauge_v_0_typeII`, Type II case, `\label{thm:Bargmann_gauge_v_0}`
and Section 3.2)**:
on any boundaryless `C^{r+1}` twistless-torsional Galilei manifold `(M, τ, h)` (`3 ≤ r`, finite
or `r = ∞`) with a `C^r` Bargmann form `B̃`, around every point `x₀ ∈ M` there exist an open
neighborhood `W₀` of `x₀`, a global `C^{r'+1}` vector field `ζ` (`r' = r - 2`), and a `C^{r'}`
unit timelike vector field `v` on `W₀` such that the Type II gauge-transformed Bargmann form
`B := (B̃.ofLe ...).typeIIGauge ζ hζ` has vanishing invariant potential `φ̂ = 0` and vanishing
local representative `B.rep W₀ v y = 0` on `W₀`. -/
theorem thm_Bargmann_gauge_v_0_typeII [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    {G : GalileiManifold I M (r + 1) n} (htt : G.IsTwistlessTorsional)
    (B : BargmannForm G) (hr : 3 ≤ r) (x₀ : M) :
    let r' := r - 2
    have hr'1 : 1 ≤ r' := (three_le_reg_arith hr).1
    have hr'r : r' ≤ r := (three_le_reg_arith hr).2.1
    ∃ (W₀ : Set M) (ζ : ∀ y : M, TangentSpace I y)
      (hζ : ContMDiff I I.tangent (r' + 1) (fun y ↦ (ζ y : TangentBundle I M)))
      (v : ∀ y : M, TangentSpace I y),
      IsOpen W₀ ∧ x₀ ∈ W₀ ∧
      (G.ofLe (by
        have h1 : (1 : ℕ∞) + 1 ≤ r' + 1 := add_le_add_left hr'1 1
        simpa [one_add_one_eq_two] using h1) (add_le_add_left hr'r 1)).IsUnitTimelikeOn v W₀ ∧
      ContMDiffOn I I.tangent r' (fun y ↦ (v y : TangentBundle I M)) W₀ ∧
      ∀ y ∈ W₀, ((B.ofLe hr'1 hr'r).typeIIGauge ζ hζ).rep W₀ v y = 0 := by
  intro r' hr'1 hr'r
  obtain ⟨_, _, hr'm, hm1, hmr⟩ := three_le_reg_arith hr
  set m := r - 1
  have : IsManifold I ((r : WithTop ℕ∞) + 1) M :=
    IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.mpr (le_top : r + 1 ≤ ⊤))
  have : IsManifold I (((r + 1 : ℕ∞) : WithTop ℕ∞) + 1) M :=
    IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.mpr (le_top : r + 1 + 1 ≤ ⊤))
  have : IsManifold I ((r : WithTop ℕ∞) + 1 + 1) M :=
    IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.mpr (le_top : r + 1 + 1 ≤ ⊤))
  obtain ⟨U_frob, ψ, f, hx₀U, hψ0, hψcd, hψbij, hfcd, hfne, hτeq⟩ :=
    G.exists_frobeniusChart htt x₀
  have hloc : IsLocalDiffeomorphAt I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) (r + 1) ψ x₀ := by
    have : FiniteDimensional ℝ (TangentSpace I x₀) := inferInstanceAs (FiniteDimensional ℝ E)
    have : FiniteDimensional ℝ
        (TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) (ψ x₀)) :=
      inferInstanceAs (FiniteDimensional ℝ (ℝ × EuclideanSpace ℝ (Fin n)))
    let e₀ : TangentSpace I x₀ ≃L[ℝ]
        TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) (ψ x₀) :=
      (LinearEquiv.ofBijective
        (mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ x₀).toLinearMap
        (hψbij x₀ hx₀U)).toContinuousLinearEquiv
    exact TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq (e := e₀) hψcd U_frob.isOpen hx₀U
      BoundarylessManifold.isInteriorPoint
      (by exact_mod_cast le_trans (by norm_num : (1 : ℕ∞) ≤ 2) G.two_le_reg) rfl
  let Φ := hloc.localInverse
  obtain ⟨U_fr, F₀, hU_fr, hx₀U_fr⟩ := G.exists_local_smooth_frame x₀
  let v₀ := F₀.timelike
  let U_pre : Set M := (U_frob : Set M) ∩ U_fr ∩ Φ.target ∩ ψ ⁻¹' Φ.source
  have hU_pre_open : IsOpen U_pre := by
    have h1 := hψcd.continuousOn.isOpen_inter_preimage U_frob.isOpen Φ.open_source
    have heq : U_pre = ((U_frob : Set M) ∩ ψ ⁻¹' Φ.source) ∩ (U_fr ∩ Φ.target) := by
      ext y; simp only [U_pre, mem_inter_iff, mem_preimage]; tauto
    rw [heq]; exact h1.inter (hU_fr.inter Φ.open_target)
  have hx₀_pre : x₀ ∈ U_pre :=
    ⟨⟨⟨hx₀U, hx₀U_fr⟩, hloc.localInverse_mem_target⟩, by
      simpa [hψ0] using hloc.localInverse_mem_source⟩
  let V_coord : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Φ.source ∩ Φ ⁻¹' U_pre
  have hV_open : IsOpen V_coord :=
    Φ.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage Φ.open_source hU_pre_open
  have h0V : ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) ∈ V_coord := by
    refine ⟨by simpa [hψ0] using hloc.localInverse_mem_source, ?_⟩
    have hΦ0 : Φ (0, 0) = x₀ := by
      rw [← hψ0]; exact hloc.localInverse_left_inv hloc.localInverse_mem_target
    simpa [V_coord, hΦ0] using hx₀_pre
  let vHat := B.invariantVectorFieldOn U_pre v₀
  let phiHat := B.invariantPotentialOn U_pre v₀
  let H_coord : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun q ↦ frobeniusTypeIIContactHamiltonian G ψ Φ f v₀ vHat phiHat
      (q.1.1, q.1.2, q.2.1, q.2.2)
  have hU_pre_frob : U_pre ⊆ (U_frob : Set M) := fun _ hy ↦ hy.1.1.1
  have hU_pre_fr : U_pre ⊆ U_fr := fun _ hy ↦ hy.1.1.2
  have hv₀_unit : G.IsUnitTimelikeOn v₀ U_pre := fun y hy ↦ F₀.timelike_unit y (hU_pre_fr hy)
  have hv₀_sm : ContMDiffOn I I.tangent r (fun y ↦ (v₀ y : TangentBundle I M)) U_pre :=
    (F₀.timelike_smooth.mono hU_pre_fr).of_le (WithTop.coe_le_coe.mpr le_self_add)
  have hvHat_sm : ContMDiffOn I I.tangent r (fun y ↦ (vHat y : TangentBundle I M)) U_pre :=
    B.contMDiffOn_invariantVectorFieldOn hU_pre_open hv₀_unit hv₀_sm
  have hΦ_cd : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) I (r + 1) Φ V_coord :=
    Φ.contMDiffOn_toFun.mono inter_subset_left
  let D_dom : Set ((ℝ × EuclideanSpace ℝ (Fin n)) × ℝ × EuclideanSpace ℝ (Fin n)) :=
    V_coord ×ˢ ((univ : Set ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))))
  have hD_open : IsOpen D_dom := hV_open.prod (isOpen_univ.prod isOpen_univ)
  have hH_cd : ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) H_coord D_dom := by
    have hmr_coe : ((m : WithTop ℕ∞) + 1) = (r : WithTop ℕ∞) := by exact_mod_cast hmr
    rw [hmr_coe]
    have hΦ_proj : ContMDiffOn
        𝓘(ℝ, (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ × EuclideanSpace ℝ (Fin n)) I r
        (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ × EuclideanSpace ℝ (Fin n) ↦ Φ q.1)
        D_dom :=
      (hΦ_cd.of_le (WithTop.coe_le_coe.mpr le_self_add)).comp
        (contDiff_fst.contMDiff.contMDiffOn) (fun _ hq ↦ hq.1)
    have hΦ_maps : MapsTo
        (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ × EuclideanSpace ℝ (Fin n) ↦ Φ q.1)
        D_dom U_pre := fun _ hq ↦ hq.1.2
    have hf_comp : ContMDiffOn
        𝓘(ℝ, (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) r
        (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ × EuclideanSpace ℝ (Fin n) ↦ f (Φ q.1))
        D_dom :=
      ((hfcd.of_le (WithTop.coe_le_coe.mpr
        (by cases r <;> simp))).mono hU_pre_frob).comp hΦ_proj hΦ_maps
    have hz_cd : ContMDiffOn
        𝓘(ℝ, (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) r
        (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ × EuclideanSpace ℝ (Fin n) ↦ q.2.1) D_dom :=
      (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffOn
    have hp_cd : ∀ a : Fin n, ContMDiffOn
        𝓘(ℝ, (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) r
        (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ × EuclideanSpace ℝ (Fin n) ↦ q.2.2.ofLp a)
        D_dom := fun a ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) a).contDiff.comp
        (contDiff_snd.comp contDiff_snd)).contMDiff.contMDiffOn
    have hdx_form : ∀ a : Fin n, ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y
          (mextDeriv (RoughForm.ofFunction I (fun z ↦ (ψ z).2.ofLp a)) y)) U_pre := fun a ↦
      contMDiffOn_mextDeriv_ofFunction hU_pre_open
        (((EuclideanSpace.proj a).contDiff.comp contDiff_snd).contMDiff.comp_contMDiffOn
          (hψcd.mono hU_pre_frob))
    have hdx_apply (a : Fin n) (y : M) (hy : y ∈ U_pre) (u : TangentSpace I y) :
        mextDeriv (RoughForm.ofFunction I (fun z ↦ (ψ z).2.ofLp a)) y ![u] =
          (((EuclideanSpace.proj a).comp
            (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))).comp
            (mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ y)) u := by
      have hψat := ((hψcd.mono hU_pre_frob).contMDiffAt
        (hU_pre_open.mem_nhds hy)).mdifferentiableAt (by simp)
      rw [mextDeriv_ofFunction_apply]
      let L : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
        (EuclideanSpace.proj a).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))
      exact congrArg (fun T : TangentSpace I y →L[ℝ] ℝ ↦ T u)
        ((L.hasMFDerivAt (x := ψ y)).comp y hψat.hasMFDerivAt).mfderiv
    have hιv_form : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) r
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y
          ((mextDeriv G.clockForm).interior v₀ y)) U_pre := by
      have hreg : (r : WithTop ℕ∞) + 1 ≤ ((r + 1 : ℕ∞) : WithTop ℕ∞) := by
        exact_mod_cast le_refl (r + 1)
      have hdτ := isSmoothForm_mextDeriv G.clockForm_smooth hreg
      intro y hy
      exact (RoughForm.contMDiffAt_interior (hv₀_sm.contMDiffAt (hU_pre_open.mem_nhds hy))
        ((isSmoothForm_def r _).mp hdτ).contMDiffAt).contMDiffWithinAt
    have hh_reg : IsContMDiffContravariantTwoTensor I r G.spaceMetric :=
      IsContMDiffContravariantTwoTensor.of_le le_self_add G.spaceMetric_smooth
    have hh_ab (a b : Fin n) :=
      contMDiffOn_pair_local_forms hh_reg hU_pre_open (hdx_form a) (hdx_form b)
    have hh_ι_a (a : Fin n) :=
      contMDiffOn_pair_local_forms hh_reg hU_pre_open hιv_form (hdx_form a)
    have hh_ιι := contMDiffOn_pair_local_forms hh_reg hU_pre_open hιv_form hιv_form
    have hι_vHat := contMDiffOn_form_apply_vector hU_pre_open hιv_form hvHat_sm
    have hv_a (a : Fin n) := contMDiffOn_form_apply_vector hU_pre_open (hdx_form a) hvHat_sm
    have hphi_sm : ContMDiffOn I 𝓘(ℝ) r phiHat U_pre := by
      have ha_sm := B.rep_smooth hU_pre_open hv₀_unit hv₀_sm
      exact (contMDiffOn_form_apply_vector hU_pre_open ha_sm hv₀_sm).add
        (contMDiffOn_mul_real (contMDiffOn_const (c := (1 / 2 : ℝ)))
          (contMDiffOn_pair_local_forms hh_reg hU_pre_open ha_sm ha_sm))
    let H_rhs : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦
      (1 / 2 : ℝ) * f (Φ q.1) *
        (∑ a : Fin n, ∑ b : Fin n, q.2.2.ofLp a * q.2.2.ofLp b *
          G.spaceMetric (Φ q.1)
            (covectorAt (mextDeriv (RoughForm.ofFunction I (fun z ↦ (ψ z).2.ofLp a))) (Φ q.1))
            (covectorAt (mextDeriv (RoughForm.ofFunction I (fun z ↦ (ψ z).2.ofLp b))) (Φ q.1))) +
      f (Φ q.1) * (∑ a : Fin n, q.2.2.ofLp a *
        mextDeriv (RoughForm.ofFunction I (fun z ↦ (ψ z).2.ofLp a)) (Φ q.1) ![vHat (Φ q.1)]) +
      f (Φ q.1) * phiHat (Φ q.1) +
      q.2.1 * f (Φ q.1) * (mextDeriv G.clockForm).interior v₀ (Φ q.1) ![vHat (Φ q.1)] +
      q.2.1 * f (Φ q.1) * (∑ a : Fin n, q.2.2.ofLp a * G.spaceMetric (Φ q.1)
        (covectorAt ((mextDeriv G.clockForm).interior v₀) (Φ q.1))
        (covectorAt (mextDeriv (RoughForm.ofFunction I (fun z ↦ (ψ z).2.ofLp a))) (Φ q.1))) +
      (1 / 2 : ℝ) * (q.2.1 * q.2.1) * f (Φ q.1) * G.spaceMetric (Φ q.1)
        (covectorAt ((mextDeriv G.clockForm).interior v₀) (Φ q.1))
        (covectorAt ((mextDeriv G.clockForm).interior v₀) (Φ q.1))
    have hH_eq : EqOn H_coord H_rhs D_dom := by
      intro q hq
      have hy : Φ q.1 ∈ U_pre := hq.1.2
      dsimp only [H_coord, H_rhs, frobeniusTypeIIContactHamiltonian]
      rw [frobeniusTypeIHamiltonian_apply]
      dsimp only
      have hη_eq : (∑ a : Fin n, (q.2.2.ofLp a) •
          (((EuclideanSpace.proj a).comp
            (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))).comp
            (mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ (Φ q.1)))) =
          ∑ a : Fin n, (q.2.2.ofLp a) •
            covectorAt (mextDeriv (RoughForm.ofFunction I (fun z ↦ (ψ z).2.ofLp a)))
              (Φ q.1) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        congr 1; ext u; rw [covectorAt_apply, hdx_apply a (Φ q.1) hy u]
      rw [hη_eq]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum,
        covectorAt_apply]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl) rfl) ?_) ?_
      · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [G.spaceMetric_symm]
        change 1 / 2 * f (Φ q.1) * _ = 1 / 2 * f (Φ q.1) * _
        ring
      · refine Finset.sum_congr rfl fun a _ ↦ rfl
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        change q.2.1 * f (Φ q.1) * _ = q.2.1 * f (Φ q.1) * _
        ring
      · ring
    have hsum : ∀ {ι : Type} {s : Finset ι}
        {g : ι → (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ},
        (∀ i ∈ s, ContMDiffOn
          𝓘(ℝ, (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) r
          (g i) D_dom) →
        ContMDiffOn
          𝓘(ℝ, (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) r
          (fun q ↦ ∑ i ∈ s, g i q) D_dom := by
      classical
      intro ι s g hg; induction s using Finset.induction_on with
      | empty => simpa using contMDiffOn_const
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hg a (Finset.mem_insert_self a s)).add
          (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    have h_rhs : ContMDiffOn
        𝓘(ℝ, (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) r
        H_rhs D_dom := by
      have ht1 := contMDiffOn_mul_real
        (contMDiffOn_mul_real (contMDiffOn_const (c := (1 / 2 : ℝ))) hf_comp)
        (hsum (s := Finset.univ) fun a _ ↦ hsum (s := Finset.univ) fun b _ ↦
          contMDiffOn_mul_real (contMDiffOn_mul_real (hp_cd a) (hp_cd b))
            ((hh_ab a b).comp hΦ_proj hΦ_maps))
      have ht2 := contMDiffOn_mul_real hf_comp
        (hsum (s := Finset.univ) fun a _ ↦
          contMDiffOn_mul_real (hp_cd a) ((hv_a a).comp hΦ_proj hΦ_maps))
      have ht3 := contMDiffOn_mul_real hf_comp (hphi_sm.comp hΦ_proj hΦ_maps)
      have ht4 := contMDiffOn_mul_real (contMDiffOn_mul_real hz_cd hf_comp)
        (hι_vHat.comp hΦ_proj hΦ_maps)
      have ht5 := contMDiffOn_mul_real (contMDiffOn_mul_real hz_cd hf_comp)
        (hsum (s := Finset.univ) fun a _ ↦
          contMDiffOn_mul_real (hp_cd a) ((hh_ι_a a).comp hΦ_proj hΦ_maps))
      have ht6 := contMDiffOn_mul_real (contMDiffOn_mul_real (contMDiffOn_mul_real
        (contMDiffOn_const (c := (1 / 2 : ℝ))) (contMDiffOn_mul_real hz_cd hz_cd)) hf_comp)
        (hh_ιι.comp hΦ_proj hΦ_maps)
      exact ((((ht1.add ht2).add ht3).add ht4).add ht5).add ht6
    exact contMDiffOn_iff_contDiffOn.mp (h_rhs.congr hH_eq)
  let H_prod : ℝ × EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun w ↦ H_coord ((w.1, w.2.1), (w.2.2.1, w.2.2.2))
  let U_prod : Set (ℝ × EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n)) :=
    {w | ((w.1, w.2.1), (w.2.2.1, w.2.2.2)) ∈ D_dom}
  have hU_prod_open : IsOpen U_prod := hD_open.preimage (by fun_prop)
  have h0_prod : ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ),
      (0 : EuclideanSpace ℝ (Fin n))) ∈ U_prod :=
    ⟨h0V, trivial, trivial⟩
  have hH_prod : ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) H_prod U_prod :=
    hH_cd.comp (by fun_prop : ContDiff ℝ ((m : WithTop ℕ∞) + 1)
      (fun w : ℝ × EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
        ((w.1, w.2.1), (w.2.2.1, w.2.2.2)))).contDiffOn (fun _ hw ↦ hw)
  obtain ⟨W_hj, χ_tilde, hW_hj, h0_hj, hχt_cd, _, hPDE, _⟩ :=
    exists_contDiffAt_contactHamiltonJacobi hm1 hU_prod_open h0_prod hH_prod
  let U_sol : Set M := U_pre ∩ ψ ⁻¹' (V_coord ∩ W_hj)
  have hU_sol_open : IsOpen U_sol :=
    ((hψcd.continuousOn).mono hU_pre_frob).isOpen_inter_preimage
      hU_pre_open (hV_open.inter hW_hj)
  have hx₀_sol : x₀ ∈ U_sol := ⟨hx₀_pre, by simpa [hψ0] using ⟨h0V, h0_hj⟩⟩
  have hχ_pull_cd : ContMDiffOn I 𝓘(ℝ) (r' + 1) (χ_tilde ∘ ψ) U_sol := by
    have hr'm_coe : (r' : WithTop ℕ∞) + 1 = (m : WithTop ℕ∞) := by exact_mod_cast hr'm
    rw [hr'm_coe]
    exact (contMDiffOn_iff_contDiffOn.mpr (hχt_cd.mono inter_subset_right)).comp
      ((hψcd.mono (inter_subset_left.trans hU_pre_frob)).of_le
        (WithTop.coe_le_coe.mpr (le_trans (tsub_le_self : r - 1 ≤ r) le_self_add)))
      (fun _ hy ↦ hy.2)
  obtain ⟨χ, W₁, hW₁_open, hx₀W₁, hW₁_sub, hχ_glob, hχ_eq⟩ :=
    exists_bump_extension x₀ hU_sol_open hx₀_sol hχ_pull_cd
  obtain ⟨vExt, W₂, hW₂_open, hx₀W₂, hW₂_sub, hvExt_glob, hvExt_eq⟩ :=
    exists_bump_extension_vectorField x₀ hU_fr hx₀U_fr F₀.timelike_smooth
  let W₀ : Set M := W₁ ∩ W₂
  have hW₀_open : IsOpen W₀ := hW₁_open.inter hW₂_open
  have hx₀W₀ : x₀ ∈ W₀ := ⟨hx₀W₁, hx₀W₂⟩
  have hW₀_sub : W₀ ⊆ U_sol := inter_subset_left.trans hW₁_sub
  have hW₀_pre : W₀ ⊆ U_pre := hW₀_sub.trans inter_subset_left
  have hv₀_unit_W₀ : G.IsUnitTimelikeOn v₀ W₀ := fun z hz ↦ hv₀_unit z (hW₀_pre hz)
  have hv₀_sm_W₀ : ContMDiffOn I I.tangent r (fun z ↦ (v₀ z : TangentBundle I M)) W₀ :=
    hv₀_sm.mono hW₀_pre
  let ζ : ∀ y : M, TangentSpace I y := fun y ↦ (-χ y) • vExt y
  have hζ_glob : ContMDiff I I.tangent (r' + 1) (fun y ↦ (ζ y : TangentBundle I M)) :=
    hχ_glob.neg.smul_section (hvExt_glob.of_le (WithTop.coe_le_coe.mpr (add_le_add_left hr'r 1)))
  let G' := G.ofLe (by
    have h1 : (1 : ℕ∞) + 1 ≤ r' + 1 := add_le_add_left hr'1 1
    simpa [one_add_one_eq_two] using h1) (add_le_add_left hr'r 1)
  let B' := B.ofLe hr'1 hr'r
  let B_new := B'.typeIIGauge ζ hζ_glob
  have hvExt_unit_G : G.IsUnitTimelikeOn vExt W₀ := fun z hz ↦ by
    rw [hvExt_eq z hz.2]; exact F₀.timelike_unit z (hW₂_sub hz.2)
  have hvExt_unit : G'.IsUnitTimelikeOn vExt W₀ :=
    (G.isUnitTimelikeOn_ofLe _ _ _ _).mpr hvExt_unit_G
  have hvExt_sm_r : ContMDiffOn I I.tangent r (fun z ↦ (vExt z : TangentBundle I M)) W₀ :=
    hvExt_glob.contMDiffOn.of_le (WithTop.coe_le_coe.mpr le_self_add)
  have hphi_zero : ∀ y ∈ W₀, B_new.invariantPotentialOn W₀ v₀ y = 0 := by
    intro y hy
    have hy_sol : y ∈ U_sol := hW₀_sub hy
    have hy_pre : y ∈ U_pre := hy_sol.1
    have hψy_W : ψ y ∈ W_hj := hy_sol.2.2
    have hΦψy : Φ (ψ y) = y := hloc.localInverse_left_inv hy_pre.1.2
    have hphi_vExt : B_new.invariantPotentialOn W₀ v₀ y =
        B_new.invariantPotentialOn W₀ vExt y :=
      (B_new.invariantPotentialOn_congr hW₀_open
        ((G.isUnitTimelikeOn_ofLe _ _ _ _).mpr hv₀_unit_W₀)
        hvExt_unit
        (hv₀_sm_W₀.of_le (WithTop.coe_le_coe.mpr hr'r))
        (hvExt_sm_r.of_le (WithTop.coe_le_coe.mpr hr'r)) hy).symm
    rw [hphi_vExt, B'.invariantPotentialOn_typeIIGauge ζ hζ_glob W₀ vExt y]
    have hrep_y : B.rep W₀ vExt y = B.rep U_pre v₀ y :=
      B.rep_congr_at hW₀_open hU_pre_open hy hy_pre hvExt_unit_G hv₀_unit hvExt_sm_r
        hv₀_sm (hvExt_eq y hy.2)
    have hcov_y : covectorAt (B.rep W₀ vExt) y = covectorAt (B.rep U_pre v₀) y := by
      ext u; simp [covectorAt_apply, hrep_y]
    have hphi_y : B'.invariantPotentialOn W₀ vExt y = phiHat y := by
      dsimp only [B', phiHat]
      rw [B.ofLe_invariantPotentialOn_eq hr'1 hr'r hW₀_open hvExt_unit_G hvExt_sm_r hy,
        BargmannForm.invariantPotentialOn_def, BargmannForm.invariantPotentialOn_def,
        hrep_y, hcov_y, hvExt_eq y hy.2]
    have hvHat_y : B'.invariantVectorFieldOn W₀ vExt y = vHat y := by
      dsimp only [B', vHat]
      rw [B.ofLe_invariantVectorFieldOn_eq hr'1 hr'r hW₀_open hvExt_unit_G hvExt_sm_r hy,
        BargmannForm.invariantVectorFieldOn_def, BargmannForm.invariantVectorFieldOn_def,
        hcov_y, hvExt_eq y hy.2]
    have hτ1 : IsSmoothForm I 1 G.clockForm :=
      G.clockForm_smooth.of_le
        (by exact_mod_cast le_trans (by norm_num : (1 : ℕ∞) ≤ 2) G.two_le_reg)
    have hζ1 : MDifferentiable I I.tangent (fun z ↦ (ζ z : TangentBundle I M)) :=
      hζ_glob.mdifferentiable (by simp)
    have hcartan := mlieDerivForm_eq_interior_mextDeriv_add
      (((isSmoothForm_def 1 _).mp hτ1).mdifferentiable one_ne_zero) hζ1
    have hι_ev : ∀ᶠ z in 𝓝 y,
        G.clockForm.interior ζ z = (-(RoughForm.ofFunction I χ) : RoughForm I M ℝ 0) z := by
      filter_upwards [hW₂_open.mem_nhds hy.2] with z hz
      ext w
      have hw : ![ζ z] = Matrix.vecCons (ζ z) w := by ext i; fin_cases i; rfl
      rw [RoughForm.interior_apply, ← hw]
      simp only [Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
        RoughForm.ofFunction_apply, ζ, hvExt_eq z hz]
      have hlin : G.clockForm z ![(-χ z) • v₀ z] = (-χ z) * G.clockForm z ![v₀ z] := by
        rw [← covectorAt_apply, map_smul, smul_eq_mul, covectorAt_apply]
      rw [hlin, F₀.timelike_unit z (hW₂_sub hz)]
      ring
    have hL_y : mlieDerivForm ζ G'.clockForm y =
        (-χ y) • ((mextDeriv G.clockForm).interior v₀ y) -
          mextDeriv (RoughForm.ofFunction I χ) y := by
      dsimp only [G']
      rw [GalileiManifold.ofLe_clockForm, hcartan, Pi.add_apply,
        mextDeriv_congr_of_eventuallyEq hι_ev, mextDeriv_neg, Pi.neg_apply, sub_eq_add_neg]
      congr 1
      ext w
      have hcons : Matrix.vecCons ((-χ y) • v₀ y) w =
          Function.update (Matrix.vecCons (v₀ y) w) 0 ((-χ y) • v₀ y) := by
        ext i; fin_cases i <;> rfl
      have hcons0 : Function.update (Matrix.vecCons (v₀ y) w) 0 (v₀ y) =
          Matrix.vecCons (v₀ y) w := by
        ext i; fin_cases i <;> rfl
      rw [RoughForm.interior_apply, ContinuousAlternatingMap.smul_apply, RoughForm.interior_apply]
      dsimp only [ζ]; rw [hvExt_eq y hy.2, hcons, (mextDeriv G.clockForm y).map_update_smul, hcons0]
    rw [hphi_y, hvHat_y]
    set dχ := covectorAt (mextDeriv (RoughForm.ofFunction I χ)) y
    set ιv := covectorAt ((mextDeriv G.clockForm).interior v₀) y
    have hLcov : covectorAt (mlieDerivForm ζ G'.clockForm) y = (-χ y) • ιv - dχ := by
      ext w
      rw [covectorAt_apply, hL_y]
      simp [covectorAt_apply, dχ, ιv]
    have hLv : mlieDerivForm ζ G'.clockForm y ![vHat y] =
        (-χ y) * ((mextDeriv G.clockForm).interior v₀ y ![vHat y]) -
          mextDeriv (RoughForm.ofFunction I χ) y ![vHat y] := by
      rw [hL_y]
      simp
    have hmetL : G'.spaceMetric y (covectorAt (mlieDerivForm ζ G'.clockForm) y)
        (covectorAt (mlieDerivForm ζ G'.clockForm) y) =
        G.spaceMetric y dχ dχ + 2 * χ y * G.spaceMetric y ιv dχ +
          χ y ^ 2 * G.spaceMetric y ιv ιv := by
      dsimp only [G']
      rw [GalileiManifold.ofLe_spaceMetric, hLcov]
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, neg_smul, map_neg,
        neg_apply]
      rw [G.spaceMetric_symm y dχ ιv]
      ring
    rw [hLv, hmetL]
    have hχ_ev : χ =ᶠ[𝓝 y] χ_tilde ∘ ψ :=
      Filter.eventuallyEq_of_mem (hW₁_open.mem_nhds hy.1) fun z hz ↦ hχ_eq z hz
    have hψ_at : MDifferentiableAt I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ y :=
      ((hψcd.mono hU_pre_frob).contMDiffAt
        (hU_pre_open.mem_nhds hy_pre)).mdifferentiableAt (by simp)
    have hχt_at : DifferentiableAt ℝ χ_tilde (ψ y) :=
      (hχt_cd.differentiableOn (by exact_mod_cast ne_of_gt (lt_of_lt_of_le zero_lt_one hm1))
        (ψ y) hψy_W).differentiableAt (hW_hj.mem_nhds hψy_W)
    have hmf_χ : mfderiv I 𝓘(ℝ) χ y =
        (fderiv ℝ χ_tilde (ψ y)).comp (mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ y) := by
      rw [hχ_ev.mfderiv_eq]
      exact (hχt_at.hasFDerivAt.hasMFDerivAt.comp y hψ_at.hasMFDerivAt).mfderiv
    set t := (ψ y).1
    set x := (ψ y).2
    let p : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun a ↦ fderiv ℝ (fun z ↦ χ_tilde (t, z)) x (EuclideanSpace.single a 1))
    let dtΨ : TangentSpace I y →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).comp
        (mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ y)
    let η_p : TangentSpace I y →L[ℝ] ℝ :=
      ∑ a : Fin n, (p.ofLp a) •
        (((EuclideanSpace.proj a).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))).comp
          (mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ y))
    have hdχ_decomp : dχ = deriv (fun s ↦ χ_tilde (s, x)) t • dtΨ + η_p := by
      ext u
      rw [covectorAt_apply, mextDeriv_ofFunction_apply]
      have h1 : mfderiv I 𝓘(ℝ) χ y u =
          fderiv ℝ χ_tilde (t, x) (mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ y u) :=
        congrArg (fun L : TangentSpace I y →L[ℝ] ℝ ↦ L u) hmf_χ
      rw [h1]
      set w : ℝ × EuclideanSpace ℝ (Fin n) := mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ y u
      have hw : w = w.1 • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) +
          ∑ a : Fin n, w.2.ofLp a • ((0 : ℝ), EuclideanSpace.single a 1) := by
        ext i
        · simp [Prod.fst_sum]
        · simp [Prod.snd_sum, EuclideanSpace.single, Pi.single_apply]
      have ht_deriv : fderiv ℝ χ_tilde (t, x) (1, 0) = deriv (fun s ↦ χ_tilde (s, x)) t := by
        have hcomp := hχt_at.hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x)
        have hder : HasDerivAt (fun s : ℝ ↦ χ_tilde (s, x)) (fderiv ℝ χ_tilde (t, x) (1, 0)) t :=
          hcomp.hasDerivAt
        exact hder.deriv.symm
      have hx_deriv : ∀ a : Fin n,
          fderiv ℝ χ_tilde (t, x) (0, EuclideanSpace.single a 1) = p.ofLp a := fun a ↦ by
        have hcomp := hχt_at.hasFDerivAt.comp x
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
        have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
          L (EuclideanSpace.single a 1)) hcomp.fderiv
        simpa [p, Function.comp_def] using h2.symm
      conv_lhs => rw [hw, map_add, map_sum]
      simp only [map_smul, smul_eq_mul, ht_deriv, hx_deriv, add_apply, smul_apply, sum_apply,
        dtΨ, η_p]
      have hf1 : (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n)) ∘L
          mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ y) u = w.1 := rfl
      have hf2 : ∀ a : Fin n,
          (((EuclideanSpace.proj a).comp
            (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))).comp
            (mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ y)) u = w.2.ofLp a := fun _ ↦ rfl
      simp only [hf1, hf2, mul_comm]
    have hdt_vHat : f y * dtΨ (vHat y) = 1 := by
      have hv1 : G.clockForm y ![vHat y] = 1 :=
        B.isUnitTimelikeOn_invariantVectorFieldOn hv₀_unit y hy_pre
      rw [hτeq y hy_pre.1.1.1, ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hv1
      have hdt_eq : mextDeriv (RoughForm.ofFunction I (fun z ↦ (ψ z).1)) y ![vHat y] =
          dtΨ (vHat y) := by
        rw [mextDeriv_ofFunction_apply]
        have hcomp := (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).hasMFDerivAt.comp
          y hψ_at.hasMFDerivAt
        exact congrArg (fun L : TangentSpace I y →L[ℝ] ℝ ↦ L (vHat y)) hcomp.mfderiv
      rwa [hdt_eq] at hv1
    have hmet_dt : ∀ γ : TangentSpace I y →L[ℝ] ℝ, G.spaceMetric y dtΨ γ = 0 := fun γ ↦ by
      have hτcov : covectorAt G.clockForm y = f y • dtΨ := by
        ext u
        rw [covectorAt_apply, hτeq y hy_pre.1.1.1, ContinuousAlternatingMap.smul_apply,
          smul_eq_mul, mextDeriv_ofFunction_apply]
        have hcomp := (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).hasMFDerivAt.comp
          y hψ_at.hasMFDerivAt
        have heq := congrArg (fun L : TangentSpace I y →L[ℝ] ℝ ↦ L u) hcomp.mfderiv
        exact congrArg (f y * ·) heq
      have h0 := G.spaceMetric_clockForm y γ
      rw [hτcov, map_smul, smul_apply, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left (hfne y hy_pre.1.1.1)
    have hmet_dt_right : ∀ γ : TangentSpace I y →L[ℝ] ℝ, G.spaceMetric y γ dtΨ = 0 := fun γ ↦ by
      rw [G.spaceMetric_symm, hmet_dt]
    have hdχ_vHat : mextDeriv (RoughForm.ofFunction I χ) y ![vHat y] =
        deriv (fun s ↦ χ_tilde (s, x)) t * dtΨ (vHat y) + η_p (vHat y) := by
      rw [← covectorAt_apply]; change dχ (vHat y) = _; rw [hdχ_decomp]; rfl
    have hmet_dχ : G.spaceMetric y dχ dχ = G.spaceMetric y η_p η_p := by
      rw [hdχ_decomp]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hmet_dt, hmet_dt_right,
        mul_zero, zero_add, add_zero]
    have hmet_ι_dχ : G.spaceMetric y ιv dχ = G.spaceMetric y ιv η_p := by
      rw [hdχ_decomp]
      simp only [map_add, map_smul, smul_eq_mul, hmet_dt_right, mul_zero, zero_add]
    rw [hdχ_vHat, hmet_dχ, hmet_ι_dχ]
    apply mul_left_cancel₀ (hfne y hy_pre.1.1.1)
    rw [mul_zero]
    have hpde_eq := (hPDE t x hψy_W).2
    have hχy_eq : χ y = χ_tilde (t, x) := hχ_eq y hy.1
    have hH_val : H_prod (t, x, χ_tilde (t, x), p) =
        (1 / 2 : ℝ) * f y * G.spaceMetric y η_p η_p + f y * η_p (vHat y) + f y * phiHat y +
        χ y * f y * (mextDeriv G.clockForm).interior v₀ y ![vHat y] +
        χ y * f y * G.spaceMetric y ιv η_p +
        (χ y ^ 2 / 2) * f y * G.spaceMetric y ιv ιv := by
      dsimp only [H_prod, H_coord, frobeniusTypeIIContactHamiltonian]
      rw [frobeniusTypeIHamiltonian_apply]
      have htx_eq : (t, x) = ψ y := Prod.ext rfl rfl
      have hΦtx : Φ (t, x) = y := by rw [htx_eq, hΦψy]
      let F_pt (z : M) : ℝ :=
        let η_z : TangentSpace I z →L[ℝ] ℝ :=
          ∑ a : Fin n, (p.ofLp a) •
            (((EuclideanSpace.proj a).comp
              (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))).comp
              (mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ψ z))
        let ιv_z := covectorAt ((mextDeriv G.clockForm).interior v₀) z
        (1 / 2 : ℝ) * f z * G.spaceMetric z η_z η_z + f z * η_z (vHat z) + f z * phiHat z +
          χ_tilde (t, x) * f z * (mextDeriv G.clockForm).interior v₀ z ![vHat z] +
          χ_tilde (t, x) * f z * G.spaceMetric z ιv_z η_z +
          (χ_tilde (t, x) ^ 2 / 2) * f z * G.spaceMetric z ιv_z ιv_z
      change F_pt (Φ (t, x)) = _
      rw [hΦtx, hχy_eq]
    rw [hH_val] at hpde_eq
    have hmul_lhs : f y * (phiHat y -
        ((-χ y) * (mextDeriv G.clockForm).interior v₀ y ![vHat y] -
          (deriv (fun s ↦ χ_tilde (s, x)) t * dtΨ (vHat y) + η_p (vHat y))) +
        (1 / 2 : ℝ) * (G.spaceMetric y η_p η_p + 2 * χ y * G.spaceMetric y ιv η_p +
          χ y ^ 2 * G.spaceMetric y ιv ιv)) =
        deriv (fun s ↦ χ_tilde (s, x)) t * (f y * dtΨ (vHat y)) +
        ((1 / 2 : ℝ) * f y * G.spaceMetric y η_p η_p + f y * η_p (vHat y) + f y * phiHat y +
          χ y * f y * (mextDeriv G.clockForm).interior v₀ y ![vHat y] +
          χ y * f y * G.spaceMetric y ιv η_p +
          (χ y ^ 2 / 2) * f y * G.spaceMetric y ιv ιv) := by
      ring
    rw [hmul_lhs, hdt_vHat, mul_one, hpde_eq]
  have hv₀_W₀ : G'.IsUnitTimelikeOn v₀ W₀ :=
    (G.isUnitTimelikeOn_ofLe _ _ _ _).mpr hv₀_unit_W₀
  let v := B_new.invariantVectorFieldOn W₀ v₀
  have hv_unit : G'.IsUnitTimelikeOn v W₀ :=
    B_new.isUnitTimelikeOn_invariantVectorFieldOn hv₀_W₀
  have hv_sm : ContMDiffOn I I.tangent r' (fun y ↦ (v y : TangentBundle I M)) W₀ :=
    B_new.contMDiffOn_invariantVectorFieldOn hW₀_open hv₀_W₀
      (hv₀_sm_W₀.of_le (WithTop.coe_le_coe.mpr hr'r))
  refine ⟨W₀, ζ, hζ_glob, v, hW₀_open, hx₀W₀, hv_unit, hv_sm, fun y hy ↦ ?_⟩
  rw [B_new.rep_invariantVectorFieldOn_eq hW₀_open hv₀_W₀
    (hv₀_sm_W₀.of_le (WithTop.coe_le_coe.mpr hr'r)) hy, hphi_zero y hy, zero_smul]

end TypeIIGaugeFixing

section OpenSubmanifoldRestriction

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

private def openRetract (U : TopologicalSpace.Opens M) (x₀ : U) (y : M) : U := by
  classical
  exact if hy : y ∈ (U : Set M) then ⟨y, hy⟩ else x₀

private lemma openRetract_of_mem {U : TopologicalSpace.Opens M} (x₀ : U) {y : M}
    (hy : y ∈ (U : Set M)) :
    openRetract U x₀ y = ⟨y, hy⟩ := by
  simp [openRetract, hy]

omit [FiniteDimensional ℝ E] in
private lemma contMDiffAt_openRetract (U : TopologicalSpace.Opens M) (x₀ : U)
    {y : M} (hy : y ∈ (U : Set M)) :
    ContMDiffAt I I ⊤ (openRetract U x₀) y := by
  have hyeq : Subtype.val ∘ openRetract U x₀ =ᶠ[𝓝 y] id := by
    filter_upwards [U.isOpen.mem_nhds hy] with z hz
    exact congrArg Subtype.val (openRetract_of_mem x₀ hz)
  have hcont : ContinuousAt (openRetract U x₀) y :=
    (U.isOpen.isOpenEmbedding_subtypeVal.isEmbedding.continuousAt_iff).mpr
      (continuousAt_id.congr_of_eventuallyEq hyeq)
  rw [contMDiffAt_iff]
  have hsec_y : openRetract U x₀ y = ⟨y, hy⟩ := openRetract_of_mem x₀ hy
  refine ⟨hcont, contDiffWithinAt_id.congr_of_eventuallyEq ?_ (by
    simp [hsec_y, TopologicalSpace.Opens.chartAt_eq])⟩
  have hmem1 : (extChartAt I y).symm ⁻¹' (U : Set M) ∈ 𝓝[range I] extChartAt I y y :=
    (continuousAt_extChartAt_symm y).continuousWithinAt.preimage_mem_nhdsWithin
      (by rw [extChartAt_to_inv]; exact U.isOpen.mem_nhds hy)
  filter_upwards [hmem1, extChartAt_target_mem_nhdsWithin y, self_mem_nhdsWithin] with
    z hzU hzT _
  have hsecz : openRetract U x₀ ((extChartAt I y).symm z) = ⟨(extChartAt I y).symm z, hzU⟩ :=
    openRetract_of_mem x₀ hzU
  dsimp only [writtenInExtChartAt, Function.comp_apply]
  rw [hsec_y, hsecz]
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm, TopologicalSpace.Opens.chartAt_eq, id_eq]
  exact (extChartAt I y).right_inv hzT

omit [FiniteDimensional ℝ E] in
private lemma mfderiv_openRetract (U : TopologicalSpace.Opens M) (x₀ : U)
    (y : M) (hy : y ∈ (U : Set M)) :
    mfderiv I I (openRetract U x₀) y =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨y, hy⟩).symm.toContinuousLinearMap := by
  have hyeq : Subtype.val ∘ openRetract U x₀ =ᶠ[𝓝 y] id := by
    filter_upwards [U.isOpen.mem_nhds hy] with z hz
    exact congrArg Subtype.val (openRetract_of_mem x₀ hz)
  have hsec_y : openRetract U x₀ y = ⟨y, hy⟩ := openRetract_of_mem x₀ hy
  have hy_val : (Subtype.val ∘ openRetract U x₀) y = y := congrArg Subtype.val hsec_y
  have hsub_md : MDifferentiableAt I I (Subtype.val : U → M) (openRetract U x₀ y) := by
    rw [hsec_y]
    exact ((contMDiff_subtype_val (I := I) (U := U)).contMDiffAt
      (x := ⟨y, hy⟩)).mdifferentiableAt one_ne_zero
  have hcomp := mfderiv_comp y hsub_md ((contMDiffAt_openRetract U x₀ hy).mdifferentiableAt
    (by simp))
  rw [hsec_y, hyeq.mfderiv_eq, mfderiv_id, TauCeti.Manifold.mfderiv_subtype_val] at hcomp
  generalize (Subtype.val ∘ openRetract U x₀) y = y' at hy_val hcomp
  subst y'; ext w
  exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨y, hy⟩).eq_symm_apply.mpr
    (DFunLike.congr_fun hcomp w).symm

omit [FiniteDimensional ℝ E] in
private lemma covectorAt_mpullback_subtype_comp_symm
    (U : TopologicalSpace.Opens M) (α : RoughForm I M ℝ 1) (x : U) :
    covectorAt (TauCeti.mpullback I I (Subtype.val : U → M) α) x ∘L
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm.toContinuousLinearMap =
    covectorAt α x.1 := by
  ext w
  rw [ContinuousLinearMap.comp_apply, covectorAt_apply, TauCeti.mpullback_apply, covectorAt_apply]
  congr 1; ext i; fin_cases i
  simp only [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
  exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).apply_symm_apply w

omit [FiniteDimensional ℝ E] in
private lemma covectorAt_mpullbackWithin_openRetract
    (U : TopologicalSpace.Opens M) (x₀ : U) (φ : RoughForm I U ℝ 1) (y : U) :
    covectorAt (TauCeti.mpullbackWithin I I (openRetract U x₀) (U : Set M) φ) y.1 =
      covectorAt φ y ∘L
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).symm.toContinuousLinearMap := by
  ext w
  rw [ContinuousLinearMap.comp_apply, covectorAt_apply, TauCeti.mpullbackWithin_apply,
    mfderivWithin_of_isOpen U.isOpen y.2, covectorAt_apply]
  have hsec_y : openRetract U x₀ y.1 = y := openRetract_of_mem x₀ y.2
  have hgoal (z : U) (hz : z = y) (T : TangentSpace I y.1 →L[ℝ] TangentSpace I z)
      (hT : T = (hz ▸
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).symm.toContinuousLinearMap :
          TangentSpace I y.1 →L[ℝ] TangentSpace I z)) :
      (φ z) (fun i ↦ T (![w] i)) =
        (φ y) ![(TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).symm w] := by
    subst z; rw [hT]; congr 1; ext i; fin_cases i; rfl
  refine hgoal (openRetract U x₀ y.1) hsec_y (mfderiv I I (openRetract U x₀) y.1) ?_
  rw [mfderiv_openRetract U x₀ y.1 y.2]
  generalize openRetract U x₀ y.1 = z at hsec_y ⊢
  subst z; rfl

private lemma isContMDiffContravariantTwoTensor_pullbackOpenCometric
    [T2Space M] [IsManifold I ∞ M] {s : ℕ∞} (U : TopologicalSpace.Opens M)
    {γ : ContravariantTwoTensor I M} (hγs : IsContMDiffContravariantTwoTensor I s γ) :
    IsContMDiffContravariantTwoTensor I s (pullbackOpenCometric U γ) := by
  intro α β hα hβ x₀ _
  have hsec_on : ContMDiffOn I I ⊤ (openRetract U x₀) (U : Set M) :=
    fun y hy ↦ (contMDiffAt_openRetract U x₀ hy).contMDiffWithinAt
  let liftForm (φ : RoughForm I U ℝ 1) : RoughForm I M ℝ 1 :=
    TauCeti.mpullbackWithin I I (openRetract U x₀) (U : Set M) φ
  have hpair := contMDiffAt_pair_local_forms hγs U.isOpen x₀.2
    (hα.mpullbackWithin_form hsec_on le_top (mapsTo_univ _ _) U.isOpen.uniqueMDiffOn)
    (hβ.mpullbackWithin_form hsec_on le_top (mapsTo_univ _ _) U.isOpen.uniqueMDiffOn)
  have hpt (y : U) : pullbackOpenCometric U γ y (covectorAt α y) (covectorAt β y) =
      γ y.1 (covectorAt (liftForm α) y.1) (covectorAt (liftForm β) y.1) := by
    rw [pullbackOpenCometric_apply, covectorAt_mpullbackWithin_openRetract U x₀ α y,
      covectorAt_mpullbackWithin_openRetract U x₀ β y]
  exact (hpair.comp x₀ contMDiff_subtype_val.contMDiffAt).contMDiffWithinAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall hpt) (hpt x₀)

/-- Restrict a `GalileiManifold` along the open inclusion `Subtype.val : U → M`. -/
def GalileiManifold.pullbackOpen [T2Space M] [IsManifold I ∞ M] {r : ℕ∞} {n : ℕ}
    (U : TopologicalSpace.Opens M) (G : GalileiManifold I M r n) :
    GalileiManifold I U r n where
  dim_eq := G.dim_eq
  one_le_dim := G.one_le_dim
  two_le_reg := G.two_le_reg
  clockForm := TauCeti.mpullback I I (Subtype.val : U → M) G.clockForm
  clockForm_smooth := (isSmoothForm_def r _).mpr fun x ↦
    (((isSmoothForm_def r _).mp G.clockForm_smooth).contMDiffAt).mpullback_form
      (contMDiff_subtype_val.contMDiffAt (x := x)) le_top
  clockForm_ne_zero x h0 := by
    apply G.clockForm_ne_zero x.1
    ext v
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv, ← covectorAt_apply, ← covectorAt_mpullback_subtype_comp_symm U G.clockForm x,
      ContinuousLinearMap.comp_apply, covectorAt_apply, h0]
    rfl
  spaceMetric := pullbackOpenCometric U G.spaceMetric
  spaceMetric_smooth :=
    isContMDiffContravariantTwoTensor_pullbackOpenCometric U G.spaceMetric_smooth
  spaceMetric_symm x α β := by
    simp only [pullbackOpenCometric_apply]; exact G.spaceMetric_symm x.1 _ _
  spaceMetric_nonneg x α := by
    simp only [pullbackOpenCometric_apply]; exact G.spaceMetric_nonneg x.1 _
  spaceMetric_clockForm x α := by
    rw [pullbackOpenCometric_apply, covectorAt_mpullback_subtype_comp_symm]
    exact G.spaceMetric_clockForm x.1 _
  spaceMetric_ker_eq_span_clockForm x α hα := by
    rw [pullbackOpenCometric_apply] at hα
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (G.spaceMetric_ker_eq_span_clockForm x.1 _ hα)
    rw [Submodule.mem_span_singleton]; refine ⟨c, ?_⟩; ext u
    have hu := congrArg (fun L : TangentSpace I x.1 →L[ℝ] ℝ ↦
      L (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x u)) hc
    rw [← covectorAt_mpullback_subtype_comp_symm U G.clockForm x] at hu
    simpa only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using hu

@[simp]
theorem GalileiManifold.pullbackOpen_clockForm [T2Space M] [IsManifold I ∞ M] {r : ℕ∞} {n : ℕ}
    (U : TopologicalSpace.Opens M) (G : GalileiManifold I M r n) :
    (G.pullbackOpen U).clockForm = TauCeti.mpullback I I (Subtype.val : U → M) G.clockForm := by
  rfl

@[simp]
theorem GalileiManifold.pullbackOpen_spaceMetric [T2Space M] [IsManifold I ∞ M] {r : ℕ∞} {n : ℕ}
    (U : TopologicalSpace.Opens M) (G : GalileiManifold I M r n) :
    (G.pullbackOpen U).spaceMetric = pullbackOpenCometric U G.spaceMetric := by
  rfl

@[simp]
theorem GalileiManifold.pullbackOpen_sharp [T2Space M] [IsManifold I ∞ M] {r : ℕ∞} {n : ℕ}
    (U : TopologicalSpace.Opens M) (G : GalileiManifold I M r n)
    (x : U) (α : TangentSpace I x →L[ℝ] ℝ) :
    (G.pullbackOpen U).sharp x α =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm
        (G.sharp x.1
          (α ∘L (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm.toContinuousLinearMap)) :=
  sharpOfTensor_ext fun β ↦ by
    rw [GalileiManifold.apply_sharp, pullbackOpen_spaceMetric, pullbackOpenCometric_apply,
      ← G.apply_sharp]
    rfl

omit [FiniteDimensional ℝ E] in
private lemma mpullback_subtype_eq_zero_iff {k : ℕ} (U : TopologicalSpace.Opens M)
    (Ω : RoughForm I M ℝ k) (x : U) :
    TauCeti.mpullback I I (Subtype.val : U → M) Ω x = 0 ↔ Ω x.1 = 0 := by
  constructor
  · intro h0; ext v
    have hv : (fun i ↦ mfderiv I I (Subtype.val : U → M) x
        ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm (v i))) = v := by
      ext i
      simp only [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]
    rw [← hv, ← TauCeti.mpullback_apply, h0]; rfl
  · intro h0; ext w; rw [TauCeti.mpullback_apply, h0]; rfl

@[simp]
theorem GalileiManifold.isTwistlessTorsional_pullbackOpen_iff [T2Space M] [IsManifold I ∞ M]
    {r : ℕ∞} {n : ℕ} (U : TopologicalSpace.Opens M) (G : GalileiManifold I M r n) :
    (G.pullbackOpen U).IsTwistlessTorsional ↔
      ∀ y ∈ (U : Set M), (G.clockForm.wedge (mextDeriv G.clockForm)) y = 0 := by
  rw [GalileiManifold.isTwistlessTorsional_iff, funext_iff]
  have hpull_wedge (x : U) :
      TauCeti.mpullback I I (Subtype.val : U → M)
          (G.clockForm.wedge (mextDeriv G.clockForm)) x =
        ((G.pullbackOpen U).clockForm.wedge (mextDeriv (G.pullbackOpen U).clockForm)) x := by
    have hτ1 : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (G.clockForm y)) x.1 :=
      (((isSmoothForm_def r _).mp G.clockForm_smooth).contMDiffAt).of_le
        (by exact_mod_cast le_trans (by norm_num : (1 : ℕ∞) ≤ 2) G.two_le_reg)
    rw [pullbackOpen_clockForm, TauCeti.mpullback_wedge]
    have hd := mpullback_mextDeriv_at (contMDiff_subtype_val.contMDiffAt (x := x)) hτ1
    rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply', RoughForm.wedge_def,
      RoughForm.wedgeWith_apply', hd]
  refine ⟨fun h y hy ↦ ?_, fun h x ↦ ?_⟩
  · exact (mpullback_subtype_eq_zero_iff U _ ⟨y, hy⟩).mp ((hpull_wedge ⟨y, hy⟩).trans (h ⟨y, hy⟩))
  · exact (hpull_wedge x).symm.trans ((mpullback_subtype_eq_zero_iff U _ x).mpr (h x.1 x.2))

theorem GalileiManifold.isTwistlessTorsional_pullbackOpen [T2Space M] [IsManifold I ∞ M]
    {r : ℕ∞} {n : ℕ} (U : TopologicalSpace.Opens M) {G : GalileiManifold I M r n}
    (htt : G.IsTwistlessTorsional) :
    (G.pullbackOpen U).IsTwistlessTorsional := by
  rw [isTwistlessTorsional_pullbackOpen_iff]
  intro y _
  exact congrFun ((GalileiManifold.isTwistlessTorsional_iff G).mp htt) y

@[simp]
theorem GalileiManifold.hasAbsoluteTime_pullbackOpen_iff [T2Space M] [IsManifold I ∞ M]
    {r : ℕ∞} {n : ℕ} (U : TopologicalSpace.Opens M) (G : GalileiManifold I M r n) :
    (G.pullbackOpen U).HasAbsoluteTime ↔
      ∀ y ∈ (U : Set M), mextDeriv G.clockForm y = 0 := by
  rw [GalileiManifold.hasAbsoluteTime_iff, funext_iff]
  have hpull_d (x : U) :
      TauCeti.mpullback I I (Subtype.val : U → M) (mextDeriv G.clockForm) x =
        mextDeriv (G.pullbackOpen U).clockForm x := by
    have hτ1 : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (G.clockForm y)) x.1 :=
      (((isSmoothForm_def r _).mp G.clockForm_smooth).contMDiffAt).of_le
        (by exact_mod_cast le_trans (by norm_num : (1 : ℕ∞) ≤ 2) G.two_le_reg)
    rw [pullbackOpen_clockForm]
    exact (mpullback_mextDeriv_at (contMDiff_subtype_val.contMDiffAt (x := x)) hτ1)
  refine ⟨fun h y hy ↦ ?_, fun h x ↦ ?_⟩
  · exact (mpullback_subtype_eq_zero_iff U _ ⟨y, hy⟩).mp ((hpull_d ⟨y, hy⟩).trans (h ⟨y, hy⟩))
  · exact (hpull_d x).symm.trans ((mpullback_subtype_eq_zero_iff U _ x).mpr (h x.1 x.2))

theorem GalileiManifold.hasAbsoluteTime_pullbackOpen [T2Space M] [IsManifold I ∞ M]
    {r : ℕ∞} {n : ℕ} (U : TopologicalSpace.Opens M) {G : GalileiManifold I M r n}
    (hat : G.HasAbsoluteTime) :
    (G.pullbackOpen U).HasAbsoluteTime := by
  rw [hasAbsoluteTime_pullbackOpen_iff]
  intro y _
  exact congrFun ((GalileiManifold.hasAbsoluteTime_iff G).mp hat) y

/-- Restrict a tangent vector field `v` on `M` to an open submanifold `U : TopologicalSpace.Opens M`
via `tangentSpaceOpenEquiv`. -/
def pullbackOpenVectorField (U : TopologicalSpace.Opens M)
    (v : ∀ x : M, TangentSpace I x) (x : U) : TangentSpace I x :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm (v x.1)

omit [FiniteDimensional ℝ E] in
@[simp]
theorem pullbackOpenVectorField_apply (U : TopologicalSpace.Opens M)
    (v : ∀ x : M, TangentSpace I x) (x : U) :
    pullbackOpenVectorField U v x =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm (v x.1) := by
  rfl

private def pushforwardOpenVectorField (U : TopologicalSpace.Opens M)
    (w : ∀ x : U, TangentSpace I x) (y : M) : TangentSpace I y := by
  classical
  exact if hy : y ∈ (U : Set M) then
    TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨y, hy⟩ (w ⟨y, hy⟩) else 0

omit [FiniteDimensional ℝ E] in
private lemma pushforwardOpenVectorField_of_mem {U : TopologicalSpace.Opens M}
    (w : ∀ x : U, TangentSpace I x) {y : M} (hy : y ∈ (U : Set M)) :
    pushforwardOpenVectorField U w y =
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨y, hy⟩ (w ⟨y, hy⟩) := by
  simp [pushforwardOpenVectorField, hy]

omit [FiniteDimensional ℝ E] in
private lemma trivializationAt_open_coord_eq [IsManifold I 1 M] {U : TopologicalSpace.Opens M}
    {x y : U}
    (hyU : y ∈ (trivializationAt E (TangentSpace I : U → Type _) x).baseSet)
    (hyM : (y : M) ∈ (trivializationAt E (TangentSpace I : M → Type _) (x : M)).baseSet)
    (ht : ∀ z : E, TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y
        ((trivializationAt E (TangentSpace I : U → Type _) x).symmL ℝ y z) =
      (trivializationAt E (TangentSpace I : M → Type _) (x : M)).symmL ℝ (y : M) z)
    (w : TangentSpace I (y : M)) :
    (trivializationAt E (TangentSpace I : U → Type _) x
        ⟨y, (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).symm w⟩).2 =
      (trivializationAt E (TangentSpace I : M → Type _) (x : M) ⟨y.1, w⟩).2 := by
  rw [← (trivializationAt E (TangentSpace I : U → Type _) x).continuousLinearMapAt_apply_of_mem
    ℝ hyU,
    ← (trivializationAt E (TangentSpace I : M → Type _) (x : M)).continuousLinearMapAt_apply_of_mem
    ℝ hyM]
  let z :=
    (trivializationAt E (TangentSpace I : M → Type _) (x : M)).continuousLinearMapAt ℝ (y : M) w
  have hw : (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).symm w =
      (trivializationAt E (TangentSpace I : U → Type _) x).symmL ℝ y z := by
    apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, ht]
    exact (Trivialization.symmL_continuousLinearMapAt
      (trivializationAt E (TangentSpace I : M → Type _) (x : M)) hyM w).symm
  rw [hw, Trivialization.continuousLinearMapAt_symmL _ hyU]

omit [FiniteDimensional ℝ E] in
/-- If `v` is a `C^s` vector field on `(U : Set M)`, then `pullbackOpenVectorField U v` is globally
`C^s` on `U`. -/
theorem contMDiff_pullbackOpenVectorField [IsManifold I 1 M] {s : ℕ∞}
    (U : TopologicalSpace.Opens M) {v : ∀ x : M, TangentSpace I x}
    (hv : ContMDiffOn I I.tangent s (fun x ↦ (v x : TangentBundle I M)) (U : Set M)) :
    ContMDiff I I.tangent s
      (fun x : U ↦ (pullbackOpenVectorField U v x : TangentBundle I U)) := by
  intro x
  have hv_at : ContMDiffAt I 𝓘(ℝ, E) s
      (fun z : M ↦ (trivializationAt E (TangentSpace I : M → Type _) x.1 ⟨z, v z⟩).2) x.1 :=
    (contMDiffAt_section_iff (F := E) (s := v) x.1).mp (hv.contMDiffAt (U.isOpen.mem_nhds x.2))
  rw [contMDiffAt_section_iff]
  refine (hv_at.comp x contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [
    (trivializationAt E (TangentSpace I : U → Type _) x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I : U → Type _) x),
    continuousAt_subtype_val.eventually
      ((trivializationAt E (TangentSpace I : M → Type _) (x : M)).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) (x : M))),
    TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) x]
    with y hyU hyM ht
  exact trivializationAt_open_coord_eq hyU hyM ht (v y.1)

omit [FiniteDimensional ℝ E] in
private lemma contMDiffOn_pushforwardOpenVectorField [IsManifold I ∞ M] {s : ℕ∞}
    (U : TopologicalSpace.Opens M) {V : Set U} (hV : IsOpen V)
    {w : ∀ x : U, TangentSpace I x}
    (hw : ContMDiffOn I I.tangent s (fun x : U ↦ (w x : TangentBundle I U)) V) :
    ContMDiffOn I I.tangent s
      (fun y : M ↦ (pushforwardOpenVectorField U w y : TangentBundle I M))
      (Subtype.val '' V) := by
  rintro _ ⟨x, hxV, rfl⟩
  have hw_at : ContMDiffAt I 𝓘(ℝ, E) s
      (fun z : U ↦ (trivializationAt E (TangentSpace I : U → Type _) x ⟨z, w z⟩).2) x :=
    (contMDiffAt_section_iff (F := E) (s := w) x).mp (hw.contMDiffAt (hV.mem_nhds hxV))
  have hret : ContMDiffAt I I s (openRetract U x) x.1 :=
    (contMDiffAt_openRetract U x x.2).of_le le_top
  have hret_x : openRetract U x x.1 = x := openRetract_of_mem x x.2
  have hcomp : ContMDiffAt I 𝓘(ℝ, E) s
      (fun y : M ↦ (trivializationAt E (TangentSpace I : U → Type _) x
        ⟨openRetract U x y, w (openRetract U x y)⟩).2) x.1 :=
    hw_at.comp_of_eq hret hret_x
  have hcont_ret : ContinuousAt (openRetract U x) x.1 := hret.continuousAt
  have hev : (fun y : M ↦ (trivializationAt E (TangentSpace I : M → Type _) x.1
        ⟨y, pushforwardOpenVectorField U w y⟩).2) =ᶠ[𝓝 x.1]
      (fun y : M ↦ (trivializationAt E (TangentSpace I : U → Type _) x
        ⟨openRetract U x y, w (openRetract U x y)⟩).2) := by
    have hnhdsU : ∀ᶠ z : U in 𝓝 (openRetract U x x.1),
        z ∈ (trivializationAt E (TangentSpace I : U → Type _) x).baseSet ∧
        ∀ u : E, TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) z
          ((trivializationAt E (TangentSpace I : U → Type _) x).symmL ℝ z u) =
            (trivializationAt E (TangentSpace I : M → Type _) (x : M)).symmL ℝ (z : M) u := by
      rw [hret_x]
      exact Filter.inter_mem
        ((trivializationAt E (TangentSpace I : U → Type _) x).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt E (TangentSpace I : U → Type _) x))
        (TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) x)
    filter_upwards [U.isOpen.mem_nhds x.2,
      (trivializationAt E (TangentSpace I : M → Type _) x.1).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x.1),
      hcont_ret.eventually hnhdsU] with y hy hyM ⟨hyU, ht⟩
    have hsec_y : openRetract U x y = ⟨y, hy⟩ := openRetract_of_mem x hy
    rw [hsec_y] at hyU ht ⊢
    rw [pushforwardOpenVectorField_of_mem w hy]
    have heq := trivializationAt_open_coord_eq hyU hyM ht
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨y, hy⟩ (w ⟨y, hy⟩))
    rw [ContinuousLinearEquiv.symm_apply_apply] at heq
    exact heq.symm
  exact ((contMDiffAt_section_iff (F := E) (s := pushforwardOpenVectorField U w) x.1).mpr
    (hcomp.congr_of_eventuallyEq hev)).contMDiffWithinAt

/-- If `v` is unit timelike on `(U : Set M)` for `G`, then `pullbackOpenVectorField U v` is
globally unit timelike on `U` for `G.pullbackOpen U`. -/
theorem GalileiManifold.isUnitTimelike_pullbackOpenVectorField [T2Space M] [IsManifold I ∞ M]
    {r : ℕ∞} {n : ℕ} (U : TopologicalSpace.Opens M) {G : GalileiManifold I M r n}
    {v : ∀ x : M, TangentSpace I x} (hv : G.IsUnitTimelikeOn v (U : Set M)) :
    (G.pullbackOpen U).IsUnitTimelike (pullbackOpenVectorField U v) := fun x _ ↦ by
  rw [pullbackOpen_clockForm, ← covectorAt_apply, pullbackOpenVectorField_apply]
  have heq : covectorAt (TauCeti.mpullback I I (Subtype.val : U → M) G.clockForm) x
      ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm (v x.1)) =
      covectorAt G.clockForm x.1 (v x.1) := by
    rw [← covectorAt_mpullback_subtype_comp_symm U G.clockForm x]; rfl
  rw [heq, covectorAt_apply]; exact hv x.1 x.2

private lemma isUnitTimelikeOn_pushforwardOpenVectorField [T2Space M] [IsManifold I ∞ M]
    {r : ℕ∞} {n : ℕ} (U : TopologicalSpace.Opens M) {G : GalileiManifold I M r n}
    {V : Set U} {w : ∀ x : U, TangentSpace I x}
    (hw : (G.pullbackOpen U).IsUnitTimelikeOn w V) :
    G.IsUnitTimelikeOn (pushforwardOpenVectorField U w) (Subtype.val '' V) := by
  rintro _ ⟨x, hxV, rfl⟩
  rw [pushforwardOpenVectorField_of_mem w x.2, ← covectorAt_apply,
    ← covectorAt_mpullback_subtype_comp_symm U G.clockForm x,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, covectorAt_apply]
  exact hw x hxV

/-- Restrict a `BargmannForm` along the open inclusion `Subtype.val : U → M`. -/
def BargmannForm.pullbackOpen [T2Space M] [IsManifold I ∞ M] {r : ℕ∞} {n : ℕ}
    (U : TopologicalSpace.Opens M) {G : GalileiManifold I M (r + 1) n}
    (B : BargmannForm G) :
    BargmannForm (G.pullbackOpen U) where
  one_le_reg := B.one_le_reg
  rep V w :=
    TauCeti.mpullback I I (Subtype.val : U → M)
      (B.rep (Subtype.val '' V) (pushforwardOpenVectorField U w))
  rep_smooth {V w} hV hw hws := by
    have hV_M : IsOpen (Subtype.val '' V) := U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap V hV
    have hrep_sm := B.rep_smooth hV_M (isUnitTimelikeOn_pushforwardOpenVectorField U hw)
      (contMDiffOn_pushforwardOpenVectorField U hV hws)
    intro x hxV
    exact ((hrep_sm.contMDiffAt (hV_M.mem_nhds ⟨x, hxV, rfl⟩)).mpullback_form
      (contMDiff_subtype_val.contMDiffAt (x := x)) le_top).contMDiffWithinAt
  rep_congr_at {V V' w w' x} hV hV' hx hx' hw hw' hws hws' hww' := by
    have hV_M : IsOpen (Subtype.val '' V) := U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap V hV
    have hV'_M : IsOpen (Subtype.val '' V') := U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap V' hV'
    have hrep_eq := B.rep_congr_at hV_M hV'_M ⟨x, hx, rfl⟩ ⟨x, hx', rfl⟩
      (isUnitTimelikeOn_pushforwardOpenVectorField U hw)
      (isUnitTimelikeOn_pushforwardOpenVectorField U hw')
      (contMDiffOn_pushforwardOpenVectorField U hV hws)
      (contMDiffOn_pushforwardOpenVectorField U hV' hws')
      (by rw [pushforwardOpenVectorField_of_mem w x.2, pushforwardOpenVectorField_of_mem w' x.2,
        hww'])
    ext u; rw [TauCeti.mpullback_apply, TauCeti.mpullback_apply, hrep_eq]
  milne_boost_law {V w w' β x} hV hx hw hw' hws hws' hβw hβsharp := by
    have hV_M : IsOpen (Subtype.val '' V) := U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap V hV
    let β_M : RoughForm I M ℝ 1 := TauCeti.mpullbackWithin I I (openRetract U x) (U : Set M) β
    have hβ_cov : covectorAt β_M x.1 = covectorAt β x ∘L
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm.toContinuousLinearMap :=
      covectorAt_mpullbackWithin_openRetract U x β x
    have hβw_M : β_M x.1 ![pushforwardOpenVectorField U w x.1] = 0 := by
      rw [← covectorAt_apply, hβ_cov, pushforwardOpenVectorField_of_mem w x.2,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply, covectorAt_apply, hβw]
    have hβsharp_M : G.sharp x.1 (covectorAt β_M x.1) =
        pushforwardOpenVectorField U w x.1 - pushforwardOpenVectorField U w' x.1 := by
      rw [hβ_cov, pushforwardOpenVectorField_of_mem w x.2,
        pushforwardOpenVectorField_of_mem w' x.2]
      have h1 := congrArg (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x) hβsharp
      rw [GalileiManifold.pullbackOpen_sharp, ContinuousLinearEquiv.apply_symm_apply, map_sub] at h1
      exact h1
    have hlaw := B.milne_boost_law hV_M ⟨x, hx, rfl⟩
      (isUnitTimelikeOn_pushforwardOpenVectorField U hw)
      (isUnitTimelikeOn_pushforwardOpenVectorField U hw')
      (contMDiffOn_pushforwardOpenVectorField U hV hws)
      (contMDiffOn_pushforwardOpenVectorField U hV hws') hβw_M hβsharp_M
    have hmet : G.spaceMetric x.1 (covectorAt β_M x.1) (covectorAt β_M x.1) =
        (G.pullbackOpen U).spaceMetric x (covectorAt β x) (covectorAt β x) := by
      rw [GalileiManifold.pullbackOpen_spaceMetric, pullbackOpenCometric_apply, hβ_cov]
    ext u
    have hu : u = ![u 0] := by ext i; fin_cases i; rfl
    rw [hu]
    simp only [TauCeti.mpullback_apply, hlaw, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, hmet, GalileiManifold.pullbackOpen_clockForm]
    congr 1; congr 1
    have h2 : (fun i : Fin 1 ↦ mfderiv I I (Subtype.val : U → M) x (![u 0] i)) =
        ![TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x (u 0)] := by
      ext i; fin_cases i
      change mfderiv I I (Subtype.val : U → M) x (u 0) =
        TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x (u 0)
      rw [TauCeti.Manifold.mfderiv_subtype_val]; rfl
    rw [h2, ← covectorAt_apply, hβ_cov, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, covectorAt_apply]

/-- If `B.rep (U : Set M) v` vanishes on `U` for a `C^r` unit timelike vector field `v` on `U`,
then `(B.pullbackOpen U).rep univ (pullbackOpenVectorField U v) = 0`. -/
theorem BargmannForm.pullbackOpen_rep_univ_eq_zero [T2Space M] [IsManifold I ∞ M]
    {r : ℕ∞} {n : ℕ} (U : TopologicalSpace.Opens M)
    {G : GalileiManifold I M (r + 1) n} (B : BargmannForm G)
    {v : ∀ x : M, TangentSpace I x} (hv : G.IsUnitTimelikeOn v (U : Set M))
    (hvs : ContMDiffOn I I.tangent r (fun x ↦ (v x : TangentBundle I M)) (U : Set M))
    (hzero : ∀ y ∈ (U : Set M), B.rep (U : Set M) v y = 0) :
    (B.pullbackOpen U).rep univ (pullbackOpenVectorField U v) = 0 := by
  ext x u
  let vU := pullbackOpenVectorField U v
  have hvU_sm : ContMDiffOn I I.tangent r (fun z : U ↦ (vU z : TangentBundle I U)) univ :=
    (contMDiff_pullbackOpenVectorField U hvs).contMDiffOn
  have him : Subtype.val '' (univ : Set U) = (U : Set M) := Subtype.coe_image_univ _
  have hw_M : G.IsUnitTimelikeOn (pushforwardOpenVectorField U vU)
      (Subtype.val '' (univ : Set U)) := by
    rw [him]; intro y hy; rw [pushforwardOpenVectorField_of_mem vU hy]
    dsimp only [vU]; rw [pullbackOpenVectorField_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact hv y hy
  have hrep_eq : B.rep (Subtype.val '' (univ : Set U)) (pushforwardOpenVectorField U vU) x.1 =
      B.rep (U : Set M) v x.1 :=
    B.rep_congr_at (him ▸ U.isOpen) U.isOpen ⟨x, trivial, rfl⟩ x.2 hw_M hv
      (contMDiffOn_pushforwardOpenVectorField U isOpen_univ hvU_sm) hvs
      (by
        rw [pushforwardOpenVectorField_of_mem vU x.2]
        dsimp only [vU]
        rw [pullbackOpenVectorField_apply, ContinuousLinearEquiv.apply_symm_apply])
  change TauCeti.mpullback I I (Subtype.val : U → M)
      (B.rep (Subtype.val '' (univ : Set U)) (pushforwardOpenVectorField U vU)) x u = 0
  rw [TauCeti.mpullback_apply, hrep_eq, hzero x.1 x.2]; rfl

/-- Any `BargmannForm` whose global representative along `v₀` vanishes (`B₀.rep univ v₀ = 0`)
agrees on every open set `V` and every `C^r` unit timelike vector field `w` on `V` with
`zeroBargmannForm G₀ hr v₀ hv₀ hv₀s`. -/
theorem BargmannForm.rep_eq_zeroBargmannForm_of_rep_univ_eq_zero
    [T2Space M] [IsManifold I ∞ M] [IsManifold I 2 M] {r : ℕ∞} {n : ℕ}
    {G₀ : GalileiManifold I M (r + 1) n} (B₀ : BargmannForm G₀) (hr : 1 ≤ r)
    (v₀ : ∀ x : M, TangentSpace I x) (hv₀ : G₀.IsUnitTimelike v₀)
    (hv₀s : ContMDiff I I.tangent r (fun x ↦ (v₀ x : TangentBundle I M)))
    (hzero : B₀.rep univ v₀ = 0)
    {V : Set M} (hV : IsOpen V) {w : ∀ x : M, TangentSpace I x}
    (hw : G₀.IsUnitTimelikeOn w V)
    (hws : ContMDiffOn I I.tangent r (fun x ↦ (w x : TangentBundle I M)) V)
    {x : M} (hx : x ∈ V) :
    B₀.rep V w x = (zeroBargmannForm G₀ hr v₀ hv₀ hv₀s).rep V w x := by
  let Z₀ := zeroBargmannForm G₀ hr v₀ hv₀ hv₀s
  have hv₀_V : G₀.IsUnitTimelikeOn v₀ V := fun y _ ↦ hv₀ y trivial
  have hB₀_v₀ : B₀.rep V v₀ x = 0 := by
    rw [B₀.rep_congr_at hV isOpen_univ hx trivial hv₀_V hv₀ hv₀s.contMDiffOn hv₀s.contMDiffOn rfl,
      hzero]
    rfl
  have hZ₀_v₀ : Z₀.rep V v₀ x = 0 := by
    rw [Z₀.rep_congr_at hV isOpen_univ hx trivial hv₀_V hv₀ hv₀s.contMDiffOn hv₀s.contMDiffOn rfl,
      zeroBargmannForm_rep_self]
    rfl
  let γ₀ := cometricOfSpaceMetric G₀ v₀
  have hγ₀r : IsRiemannianCometricOn γ₀ univ := isRiemannianCometric_cometricOfSpaceMetric G₀ hv₀
  let β : RoughForm I M ℝ 1 := cometricFlat γ₀ (fun y ↦ v₀ y - w y)
  have hspec : ∀ ζ, γ₀ x (covectorAt β x) ζ = ζ (v₀ x - w x) :=
    cometricFlat_spec hγ₀r _ trivial
  have hβv₀ : β x ![v₀ x] = 0 := by
    have hτ := hspec (covectorAt G₀.clockForm x)
    rw [cometricOfSpaceMetric_apply, G₀.spaceMetric_symm, G₀.spaceMetric_clockForm, zero_add,
      map_sub, covectorAt_apply, covectorAt_apply, covectorAt_apply, hv₀ x trivial, hw x hx,
      sub_self, mul_one] at hτ
    exact hτ
  have hβsharp : G₀.sharp x (covectorAt β x) = v₀ x - w x :=
    sharpOfTensor_ext fun ζ ↦ by
      have hζ := hspec ζ
      rw [cometricOfSpaceMetric_apply, covectorAt_apply, hβv₀, zero_mul, add_zero] at hζ
      exact (G₀.apply_sharp x (covectorAt β x) ζ).trans hζ
  rw [B₀.milne_boost_law hV hx hv₀_V hw hv₀s.contMDiffOn hws hβv₀ hβsharp,
    Z₀.milne_boost_law hV hx hv₀_V hw hv₀s.contMDiffOn hws hβv₀ hβsharp, hB₀_v₀, hZ₀_v₀]

end OpenSubmanifoldRestriction

section ParametrizationConverses

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [IsManifold I 2 M]

private theorem finrank_range_sharpOfTensor_spaceMetric
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 2 N]
    {s : ℕ∞} {n : ℕ} (G : GalileiManifold I N s n) (x : N) :
    Module.finrank ℝ (LinearMap.range (sharpOfTensorₗ G.spaceMetric x)) = n := by
  have heq : sharpOfTensorₗ G.spaceMetric x = G.sharpₗ x :=
    LinearMap.ext fun α ↦ sharpOfTensor_ext fun β ↦ by
      rw [sharpOfTensorₗ_apply, apply_sharpOfTensor]; exact (G.apply_sharp x α β).symm
  rw [heq]
  have hker_sharp : LinearMap.ker (G.sharpₗ x) = Submodule.span ℝ {covectorAt G.clockForm x} := by
    apply le_antisymm
    · intro α hα; apply G.spaceMetric_ker_eq_span_clockForm
      rw [← G.apply_sharp x α α, show G.sharp x α = 0 from LinearMap.mem_ker.mp hα, map_zero]
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      exact G.sharp_covectorAt_clockForm x
  have hτne : covectorAt G.clockForm x ≠ 0 := fun h0 ↦
    G.clockForm_ne_zero x ((covectorAt_eq_zero_iff G.clockForm x).mp h0)
  have hsum := LinearMap.finrank_range_add_finrank_ker (G.sharpₗ x)
  rw [hker_sharp, finrank_span_singleton hτne, finrank_cotangentSpace_eq x, G.dim_eq] at hsum; omega

private theorem clockForm_eq_clockFormOfSpaceMetricTimelike
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 2 N]
    {s : ℕ∞} {n : ℕ} (G : GalileiManifold I N s n) {v : ∀ x : N, TangentSpace I x}
    (hv : G.IsUnitTimelike v) :
    G.clockForm = clockFormOfSpaceMetricTimelike G.spaceMetric v := by
  have hγ : IsRiemannianCometricOn (cometricAdd G.spaceMetric (rankOneTensor v)) univ := by
    have heq : cometricAdd G.spaceMetric (rankOneTensor v) = cometricOfSpaceMetric G v := by
      ext x α β; simp
    rw [heq]; exact isRiemannianCometric_cometricOfSpaceMetric G hv
  funext x
  have hprops := covector_of_spaceMetric_timelike_props G.dim_eq G.spaceMetric_symm
    G.spaceMetric_nonneg (finrank_range_sharpOfTensor_spaceMetric G) v hγ x
  have hcov : covectorAt G.clockForm x =
      covectorAt (clockFormOfSpaceMetricTimelike G.spaceMetric v) x :=
    hprops.2.2.2 (covectorAt G.clockForm x)
      (by rw [covectorAt_apply]; exact hv x trivial) (G.spaceMetric_clockForm x)
  rw [← ofCovectorAt_covectorAt G.clockForm x,
    ← ofCovectorAt_covectorAt (clockFormOfSpaceMetricTimelike G.spaceMetric v) x, hcov]

omit [IsManifold I 2 M] in
private abbrev ParamTTNCSigmaProps {W₀ : TopologicalSpace.Opens M} {r' : ℕ∞} {n : ℕ}
    (GW : GalileiManifold I W₀ (r' + 1) n) (vW : ∀ x : W₀, TangentSpace I x) : Prop :=
  let kerW := GW.clockForm.ker
  let γW := cometricOfSpaceMetric GW vW
  IsContMDiffDistribution I (r' + 1) n kerW ∧
  IsInvolutiveDistribution I kerW ∧
  IsRiemannianCometricOn γW univ ∧
  IsContMDiffContravariantTwoTensor I r' γW ∧
  GW.IsTwistlessTorsional ∧
  GW.clockForm.ker = kerW ∧
  (∀ x : W₀, γW x (covectorAt GW.clockForm x) (covectorAt GW.clockForm x) = 1) ∧
  (∀ x : W₀, vW x = sharpOfTensor γW x (covectorAt GW.clockForm x)) ∧
  GW.spaceMetric = cometricSub γW (rankOneTensor vW)

omit [IsManifold I 2 M] in
private lemma param_TTNC_Sigma_converse_props
    {W₀ : TopologicalSpace.Opens M} {r' : ℕ∞} {n : ℕ}
    (GW : GalileiManifold I W₀ (r' + 1) n) (hr'1 : 1 ≤ r') (hGW_tt : GW.IsTwistlessTorsional)
    {vW : ∀ x : W₀, TangentSpace I x} (hvW_unit : GW.IsUnitTimelike vW)
    (hvW_sm : ContMDiff I I.tangent r' (fun x : W₀ ↦ (vW x : TangentBundle I W₀))) :
    ParamTTNCSigmaProps GW vW := by
  have hγW_eq : cometricOfSpaceMetric GW vW = cometricAdd GW.spaceMetric (rankOneTensor vW) := by
    ext x α β; simp
  have hγW_sm : IsContMDiffContravariantTwoTensor I r' (cometricOfSpaceMetric GW vW) := by
    rw [hγW_eq]
    exact isContMDiffOn_cometricAdd
      (IsContMDiffContravariantTwoTensor.of_le le_self_add GW.spaceMetric_smooth)
      (isContMDiffOn_rankOneTensor isOpen_univ hvW_sm.contMDiffOn)
  refine ⟨GW.isContMDiffDistribution_ker (le_trans hr'1 le_self_add) le_rfl,
    GW.isInvolutiveDistribution_ker hGW_tt,
    isRiemannianCometric_cometricOfSpaceMetric GW hvW_unit,
    hγW_sm, hGW_tt, rfl, fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · rw [cometricOfSpaceMetric_apply, GW.spaceMetric_clockForm, zero_add, covectorAt_apply,
      hvW_unit x trivial, mul_one]
  · exact sharpOfTensor_ext fun β ↦ by
      rw [apply_sharpOfTensor, cometricOfSpaceMetric_apply, GW.spaceMetric_clockForm, zero_add,
        covectorAt_apply, hvW_unit x trivial, one_mul]
  · ext x α β
    simp [cometricSub_apply, cometricOfSpaceMetric_apply, rankOneTensor_apply]

/-- **Theorem 2 converse (Type I case)**:
on any boundaryless `C^{r+1}` twistless-torsional Galilei manifold `(M, τ, h)` (`3 ≤ r`,
`r' = r - 2`) with a `C^r` Bargmann form `B` and any `x₀ ∈ M`, there exist an open neighborhood
`W₀ : TopologicalSpace.Opens M` (`x₀ ∈ W₀`), a global `C^{r'+1}` Type I gauge parameter `χ`, and a
`C^{r'}` vector field `vW` on `W₀` such that on `GW := (G.ofLe ...).pullbackOpen W₀` with
`hW := GW.spaceMetric` and `BW := (((B.ofLe ...).typeIGauge χ hχ).pullbackOpen W₀)`:
(i) `hW + vW ⊗ vW` is a Riemannian cometric,
(ii) `IsTwistlessTorsionalSpaceMetric (r' + 1) hW vW` (Eq. 4.2) holds,
(iii) `GW.clockForm = clockFormOfSpaceMetricTimelike hW vW` (Eq. 4.1) and `GW.IsUnitTimelike vW`,
and (iv) `BW.rep univ vW = 0` (so `BW` coincides with `zeroBargmannForm`). -/
theorem thm_param_TTNC_converse_typeI [BoundarylessManifold I M] {r : ℕ∞} {n : ℕ}
    {G : GalileiManifold I M (r + 1) n} (htt : G.IsTwistlessTorsional)
    (B : BargmannForm G) (hr : 3 ≤ r) (x₀ : M) :
    let r' := r - 2
    have hr'1 : 1 ≤ r' := (three_le_reg_arith hr).1
    have hr'r : r' ≤ r := (three_le_reg_arith hr).2.1
    ∃ (W₀ : TopologicalSpace.Opens M) (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) (r' + 1) χ)
      (vW : ∀ x : W₀, TangentSpace I x)
      (hvW_sm : ContMDiff I I.tangent r' (fun x : W₀ ↦ (vW x : TangentBundle I W₀))),
      x₀ ∈ W₀ ∧
      let GW := (G.ofLe (by
        have h1 : (1 : ℕ∞) + 1 ≤ r' + 1 := add_le_add_left hr'1 1
        simpa [one_add_one_eq_two] using h1) (add_le_add_left hr'r 1)).pullbackOpen W₀
      let hW := GW.spaceMetric
      let BW := (((B.ofLe hr'1 hr'r).typeIGauge χ hχ).pullbackOpen W₀)
      IsRiemannianCometricOn (cometricAdd hW (rankOneTensor vW)) univ ∧
      IsTwistlessTorsionalSpaceMetric (I := I) (r' + 1) hW vW ∧
      GW.clockForm = clockFormOfSpaceMetricTimelike hW vW ∧
      ∃ (hvW_unit : GW.IsUnitTimelike vW),
        BW.rep univ vW = 0 ∧
        ∀ (V : Set W₀) (w : ∀ x : W₀, TangentSpace I x),
          IsOpen V → GW.IsUnitTimelikeOn w V →
          ContMDiffOn I I.tangent r' (fun x : W₀ ↦ (w x : TangentBundle I W₀)) V →
          ∀ x ∈ V, BW.rep V w x = (zeroBargmannForm GW hr'1 vW hvW_unit hvW_sm).rep V w x := by
  intro r' hr'1 hr'r
  obtain ⟨W_set, χ, hχ, v, hW_open, hx₀W, hv_unit, hv_sm, hrep0⟩ :=
    thm_Bargmann_gauge_v_0_typeI htt B hr x₀
  let W₀ : TopologicalSpace.Opens M := ⟨W_set, hW_open⟩
  let vW := pullbackOpenVectorField W₀ v
  have hvW_sm : ContMDiff I I.tangent r' (fun x : W₀ ↦ (vW x : TangentBundle I W₀)) :=
    contMDiff_pullbackOpenVectorField W₀ hv_sm
  let G' := G.ofLe (by
    have h1 : (1 : ℕ∞) + 1 ≤ r' + 1 := add_le_add_left hr'1 1
    simpa [one_add_one_eq_two] using h1) (add_le_add_left hr'r 1)
  let GW := G'.pullbackOpen W₀
  have hvW_unit : GW.IsUnitTimelike vW := G'.isUnitTimelike_pullbackOpenVectorField W₀ hv_unit
  have hGW_tt : GW.IsTwistlessTorsional :=
    G'.isTwistlessTorsional_pullbackOpen W₀
      ((GalileiManifold.isTwistlessTorsional_ofLe _ _ _).mpr htt)
  have hγ : IsRiemannianCometricOn (cometricAdd GW.spaceMetric (rankOneTensor vW)) univ := by
    have heq : cometricAdd GW.spaceMetric (rankOneTensor vW) = cometricOfSpaceMetric GW vW := by
      ext x α β; simp
    rw [heq]; exact isRiemannianCometric_cometricOfSpaceMetric GW hvW_unit
  let BW := (((B.ofLe hr'1 hr'r).typeIGauge χ hχ).pullbackOpen W₀)
  have hBW_zero : BW.rep univ vW = 0 :=
    BargmannForm.pullbackOpen_rep_univ_eq_zero W₀ _ hv_unit hv_sm hrep0
  refine ⟨W₀, χ, hχ, vW, hvW_sm, hx₀W, hγ,
    (isTwistlessTorsional_iff_spaceMetric_condition GW hvW_unit).2.mp hGW_tt,
    clockForm_eq_clockFormOfSpaceMetricTimelike GW hvW_unit,
    hvW_unit, hBW_zero, fun V w hV hw hws x hx ↦
      BargmannForm.rep_eq_zeroBargmannForm_of_rep_univ_eq_zero BW hr'1 vW hvW_unit hvW_sm
        hBW_zero hV hw hws hx⟩

/-- **Theorem 2 converse (Type II case)**:
on any boundaryless `C^{r+1}` twistless-torsional Galilei manifold `(M, τ, h)` (`3 ≤ r`,
`r' = r - 2`) with a `C^r` Bargmann form `B` and any `x₀ ∈ M`, there exist an open neighborhood
`W₀ : TopologicalSpace.Opens M` (`x₀ ∈ W₀`), a global `C^{r'+1}` Type II gauge vector field `ζ`,
and a `C^{r'}` vector field `vW` on `W₀` such that on `GW := (G.ofLe ...).pullbackOpen W₀` with
`hW := GW.spaceMetric` and `BW := (((B.ofLe ...).typeIIGauge ζ hζ).pullbackOpen W₀)`:
(i) `hW + vW ⊗ vW` is a Riemannian cometric,
(ii) `IsTwistlessTorsionalSpaceMetric (r' + 1) hW vW` (Eq. 4.2) holds,
(iii) `GW.clockForm = clockFormOfSpaceMetricTimelike hW vW` (Eq. 4.1) and `GW.IsUnitTimelike vW`,
and (iv) `BW.rep univ vW = 0` (so `BW` coincides with `zeroBargmannForm`). -/
theorem thm_param_TTNC_converse_typeII [BoundarylessManifold I M] {r : ℕ∞} {n : ℕ}
    {G : GalileiManifold I M (r + 1) n} (htt : G.IsTwistlessTorsional)
    (B : BargmannForm G) (hr : 3 ≤ r) (x₀ : M) :
    let r' := r - 2
    have hr'1 : 1 ≤ r' := (three_le_reg_arith hr).1
    have hr'r : r' ≤ r := (three_le_reg_arith hr).2.1
    ∃ (W₀ : TopologicalSpace.Opens M) (ζ : ∀ y : M, TangentSpace I y)
      (hζ : ContMDiff I I.tangent (r' + 1) (fun y ↦ (ζ y : TangentBundle I M)))
      (vW : ∀ x : W₀, TangentSpace I x)
      (hvW_sm : ContMDiff I I.tangent r' (fun x : W₀ ↦ (vW x : TangentBundle I W₀))),
      x₀ ∈ W₀ ∧
      let GW := (G.ofLe (by
        have h1 : (1 : ℕ∞) + 1 ≤ r' + 1 := add_le_add_left hr'1 1
        simpa [one_add_one_eq_two] using h1) (add_le_add_left hr'r 1)).pullbackOpen W₀
      let hW := GW.spaceMetric
      let BW := (((B.ofLe hr'1 hr'r).typeIIGauge ζ hζ).pullbackOpen W₀)
      IsRiemannianCometricOn (cometricAdd hW (rankOneTensor vW)) univ ∧
      IsTwistlessTorsionalSpaceMetric (I := I) (r' + 1) hW vW ∧
      GW.clockForm = clockFormOfSpaceMetricTimelike hW vW ∧
      ∃ (hvW_unit : GW.IsUnitTimelike vW),
        BW.rep univ vW = 0 ∧
        ∀ (V : Set W₀) (w : ∀ x : W₀, TangentSpace I x),
          IsOpen V → GW.IsUnitTimelikeOn w V →
          ContMDiffOn I I.tangent r' (fun x : W₀ ↦ (w x : TangentBundle I W₀)) V →
          ∀ x ∈ V, BW.rep V w x = (zeroBargmannForm GW hr'1 vW hvW_unit hvW_sm).rep V w x := by
  intro r' hr'1 hr'r
  obtain ⟨W_set, ζ, hζ, v, hW_open, hx₀W, hv_unit, hv_sm, hrep0⟩ :=
    thm_Bargmann_gauge_v_0_typeII htt B hr x₀
  let W₀ : TopologicalSpace.Opens M := ⟨W_set, hW_open⟩
  let vW := pullbackOpenVectorField W₀ v
  have hvW_sm : ContMDiff I I.tangent r' (fun x : W₀ ↦ (vW x : TangentBundle I W₀)) :=
    contMDiff_pullbackOpenVectorField W₀ hv_sm
  let G' := G.ofLe (by
    have h1 : (1 : ℕ∞) + 1 ≤ r' + 1 := add_le_add_left hr'1 1
    simpa [one_add_one_eq_two] using h1) (add_le_add_left hr'r 1)
  let GW := G'.pullbackOpen W₀
  have hvW_unit : GW.IsUnitTimelike vW := G'.isUnitTimelike_pullbackOpenVectorField W₀ hv_unit
  have hGW_tt : GW.IsTwistlessTorsional :=
    G'.isTwistlessTorsional_pullbackOpen W₀
      ((GalileiManifold.isTwistlessTorsional_ofLe _ _ _).mpr htt)
  have hγ : IsRiemannianCometricOn (cometricAdd GW.spaceMetric (rankOneTensor vW)) univ := by
    have heq : cometricAdd GW.spaceMetric (rankOneTensor vW) = cometricOfSpaceMetric GW vW := by
      ext x α β; simp
    rw [heq]; exact isRiemannianCometric_cometricOfSpaceMetric GW hvW_unit
  let BW := (((B.ofLe hr'1 hr'r).typeIIGauge ζ hζ).pullbackOpen W₀)
  have hBW_zero : BW.rep univ vW = 0 :=
    BargmannForm.pullbackOpen_rep_univ_eq_zero W₀ _ hv_unit hv_sm hrep0
  refine ⟨W₀, ζ, hζ, vW, hvW_sm, hx₀W, hγ,
    (isTwistlessTorsional_iff_spaceMetric_condition GW hvW_unit).2.mp hGW_tt,
    clockForm_eq_clockFormOfSpaceMetricTimelike GW hvW_unit,
    hvW_unit, hBW_zero, fun V w hV hw hws x hx ↦
      BargmannForm.rep_eq_zeroBargmannForm_of_rep_univ_eq_zero BW hr'1 vW hvW_unit hvW_sm
        hBW_zero hV hw hws hx⟩

/-- **Theorem 3 converse (Type I case)**:
on any boundaryless `C^{r+1}` twistless-torsional Galilei manifold `(M, τ, h)` (`3 ≤ r`,
`r' = r - 2`) with a `C^r` Bargmann form `B` and any `x₀ ∈ M`, there exist an open neighborhood
`W₀ : TopologicalSpace.Opens M` (`x₀ ∈ W₀`), a global `C^{r'+1}` Type I gauge parameter `χ`, and a
`C^{r'}` unit timelike vector field `vW` on `W₀` such that setting
`GW := (G.ofLe ...).pullbackOpen W₀`, `ΣW := GW.clockForm.ker`, and
`γW := cometricOfSpaceMetric GW vW`:
(i) `ΣW` is a `C^{r'+1}` involutive distribution of rank `n`,
(ii) `γW` is a `C^{r'}` Riemannian cometric on `W₀`,
(iii) `GW.clockForm` satisfies Eq. (4.3) (`τ ∧ dτ = 0`, `ker τ = ΣW`, `γW(τ, τ) = 1`),
(iv) `vW` and `GW.spaceMetric` are recovered from `(ΣW, γW)` via Eq. (4.4), and
(v) `(((B.ofLe ...).typeIGauge χ hχ).pullbackOpen W₀).rep univ vW = 0`. -/
theorem thm_param_TTNC_Sigma_converse_typeI [BoundarylessManifold I M] {r : ℕ∞} {n : ℕ}
    {G : GalileiManifold I M (r + 1) n} (htt : G.IsTwistlessTorsional)
    (B : BargmannForm G) (hr : 3 ≤ r) (x₀ : M) :
    let r' := r - 2
    have hr'1 : 1 ≤ r' := (three_le_reg_arith hr).1
    have hr'r : r' ≤ r := (three_le_reg_arith hr).2.1
    ∃ (W₀ : TopologicalSpace.Opens M) (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) (r' + 1) χ)
      (vW : ∀ x : W₀, TangentSpace I x),
      x₀ ∈ W₀ ∧
      let GW := (G.ofLe (by
        have h1 : (1 : ℕ∞) + 1 ≤ r' + 1 := add_le_add_left hr'1 1
        simpa [one_add_one_eq_two] using h1) (add_le_add_left hr'r 1)).pullbackOpen W₀
      let kerW := GW.clockForm.ker
      let γW := cometricOfSpaceMetric GW vW
      let BW := (((B.ofLe hr'1 hr'r).typeIGauge χ hχ).pullbackOpen W₀)
      IsContMDiffDistribution I (r' + 1) n kerW ∧
      IsInvolutiveDistribution I kerW ∧
      IsRiemannianCometricOn γW univ ∧
      IsContMDiffContravariantTwoTensor I r' γW ∧
      GW.IsTwistlessTorsional ∧
      GW.clockForm.ker = kerW ∧
      (∀ x : W₀, γW x (covectorAt GW.clockForm x) (covectorAt GW.clockForm x) = 1) ∧
      (∀ x : W₀, vW x = sharpOfTensor γW x (covectorAt GW.clockForm x)) ∧
      GW.spaceMetric = cometricSub γW (rankOneTensor vW) ∧
      BW.rep univ vW = 0 := by
  intro r' hr'1 hr'r
  obtain ⟨W₀, χ, hχ, vW, hvW_sm, hx₀W, _, _, _, hvW_unit, hBW_zero, _⟩ :=
    thm_param_TTNC_converse_typeI htt B hr x₀
  let G' := G.ofLe (by
    have h1 : (1 : ℕ∞) + 1 ≤ r' + 1 := add_le_add_left hr'1 1
    simpa [one_add_one_eq_two] using h1) (add_le_add_left hr'r 1)
  let GW := G'.pullbackOpen W₀
  have hGW_tt : GW.IsTwistlessTorsional :=
    G'.isTwistlessTorsional_pullbackOpen W₀
      ((GalileiManifold.isTwistlessTorsional_ofLe _ _ _).mpr htt)
  have hp := param_TTNC_Sigma_converse_props GW hr'1 hGW_tt hvW_unit hvW_sm
  exact ⟨W₀, χ, hχ, vW, hx₀W, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2, hBW_zero⟩

/-- **Theorem 3 converse (Type II case)**:
on any boundaryless `C^{r+1}` twistless-torsional Galilei manifold `(M, τ, h)` (`3 ≤ r`,
`r' = r - 2`) with a `C^r` Bargmann form `B` and any `x₀ ∈ M`, there exist an open neighborhood
`W₀ : TopologicalSpace.Opens M` (`x₀ ∈ W₀`), a global `C^{r'+1}` Type II gauge vector field `ζ`,
and a `C^{r'}` unit timelike vector field `vW` on `W₀` such that setting
`GW := (G.ofLe ...).pullbackOpen W₀`, `ΣW := GW.clockForm.ker`, and
`γW := cometricOfSpaceMetric GW vW`:
(i) `ΣW` is a `C^{r'+1}` involutive distribution of rank `n`,
(ii) `γW` is a `C^{r'}` Riemannian cometric on `W₀`,
(iii) `GW.clockForm` satisfies Eq. (4.3) (`τ ∧ dτ = 0`, `ker τ = ΣW`, `γW(τ, τ) = 1`),
(iv) `vW` and `GW.spaceMetric` are recovered from `(ΣW, γW)` via Eq. (4.4), and
(v) `(((B.ofLe ...).typeIIGauge ζ hζ).pullbackOpen W₀).rep univ vW = 0`. -/
theorem thm_param_TTNC_Sigma_converse_typeII [BoundarylessManifold I M] {r : ℕ∞} {n : ℕ}
    {G : GalileiManifold I M (r + 1) n} (htt : G.IsTwistlessTorsional)
    (B : BargmannForm G) (hr : 3 ≤ r) (x₀ : M) :
    let r' := r - 2
    have hr'1 : 1 ≤ r' := (three_le_reg_arith hr).1
    have hr'r : r' ≤ r := (three_le_reg_arith hr).2.1
    ∃ (W₀ : TopologicalSpace.Opens M) (ζ : ∀ y : M, TangentSpace I y)
      (hζ : ContMDiff I I.tangent (r' + 1) (fun y ↦ (ζ y : TangentBundle I M)))
      (vW : ∀ x : W₀, TangentSpace I x),
      x₀ ∈ W₀ ∧
      let GW := (G.ofLe (by
        have h1 : (1 : ℕ∞) + 1 ≤ r' + 1 := add_le_add_left hr'1 1
        simpa [one_add_one_eq_two] using h1) (add_le_add_left hr'r 1)).pullbackOpen W₀
      let kerW := GW.clockForm.ker
      let γW := cometricOfSpaceMetric GW vW
      let BW := (((B.ofLe hr'1 hr'r).typeIIGauge ζ hζ).pullbackOpen W₀)
      IsContMDiffDistribution I (r' + 1) n kerW ∧
      IsInvolutiveDistribution I kerW ∧
      IsRiemannianCometricOn γW univ ∧
      IsContMDiffContravariantTwoTensor I r' γW ∧
      GW.IsTwistlessTorsional ∧
      GW.clockForm.ker = kerW ∧
      (∀ x : W₀, γW x (covectorAt GW.clockForm x) (covectorAt GW.clockForm x) = 1) ∧
      (∀ x : W₀, vW x = sharpOfTensor γW x (covectorAt GW.clockForm x)) ∧
      GW.spaceMetric = cometricSub γW (rankOneTensor vW) ∧
      BW.rep univ vW = 0 := by
  intro r' hr'1 hr'r
  obtain ⟨W₀, ζ, hζ, vW, hvW_sm, hx₀W, _, _, _, hvW_unit, hBW_zero, _⟩ :=
    thm_param_TTNC_converse_typeII htt B hr x₀
  let G' := G.ofLe (by
    have h1 : (1 : ℕ∞) + 1 ≤ r' + 1 := add_le_add_left hr'1 1
    simpa [one_add_one_eq_two] using h1) (add_le_add_left hr'r 1)
  let GW := G'.pullbackOpen W₀
  have hGW_tt : GW.IsTwistlessTorsional :=
    G'.isTwistlessTorsional_pullbackOpen W₀
      ((GalileiManifold.isTwistlessTorsional_ofLe _ _ _).mpr htt)
  have hp := param_TTNC_Sigma_converse_props GW hr'1 hGW_tt hvW_unit hvW_sm
  exact ⟨W₀, ζ, hζ, vW, hx₀W, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2, hBW_zero⟩

end ParametrizationConverses

end Papers.arxiv_2402_05105
