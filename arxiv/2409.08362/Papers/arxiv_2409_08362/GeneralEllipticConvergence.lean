module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Grekas, Charalambos G. Makridakis,
   "Deep Ritz-Finite Element methods: Neural Network Methods trained with Finite Elements",
   arXiv:2409.08362 (v4), https://arxiv.org/abs/2409.08362, DOI:
   https://doi.org/10.1016/j.cma.2025.117798. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08362.UnitIntervalConvergence

import PaperLib.Analysis.Variational.DirectMethod
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# General Self-Adjoint Elliptic Stability and Convergence

Formalization of stability, $\liminf$-$\limsup$ variational convergence, and discrete-minimizer
convergence for general self-adjoint elliptic PDEs `-\sum_{i,j} \partial_j(a_{ij} \partial_i u) +
c u = f` trained with finite elements (Section 1.6 `\label{gen_ell}` and Section 2.2 Remark
`\label{gen_ell_conv}`) from `DeepRitz_FE.tex`
(`arXiv:2409.08362v4`), proved under standard Lean axioms.

## Main declarations

- Section 1: `feGeneralEllipticEnergy_lower_bound`,
  `norm_interpW1p_le_of_feGeneralEllipticEnergy_le`,
  `prop_equicoercivity_of_feGeneralEllipticEnergy`, `isStabilityS1_feGeneralElliptic`,
  `isMethodStable_feGeneralElliptic`.
- Section 2: `energyFormH1_self_sub_self`, `energyFormH1_self_ge_of_nonneg`,
  `energyFormH1_le_liminf_of_tendsto_toWeakSpace`,
  `generalEllipticEnergy_le_liminf_of_tendsto_toWeakSpace`.
- Section 3: `HasEllipticQuadratureDiagConsistency`,
  `hasEllipticQuadratureDiagConsistency_energyFormH1LM`, `IsUniformStrangQuadratureConsistent`,
  `IsUniformDiagQuadratureConsistent`,
  `IsUniformStrangQuadratureConsistent.isDiscreteEllipticConsistent`,
  `IsUniformDiagQuadratureConsistent.hasEllipticQuadratureDiagConsistency`.
- Section 4: `feGeneralElliptic_liminf_ineq`,
  `tendsto_feGeneralEllipticEnergy_of_tendsto_interpW1p`,
  `tendsto_feGeneralElliptic_minimizers`, `tendsto_feGeneralElliptic_minimizers_exactForm`.

## Source correspondence

- Section 1.6 (`\label{gen_ell}`, `\eqref{ellipticPDE}`, `\eqref{genEll_quadr_ass}`,
  `\eqref{E_hFE_genEll}`) and Section 2.2 Remark `\label{gen_ell_conv}` (lines 1340–1353) of
  `DeepRitz_FE.tex`.
-/

public section

namespace Papers.arxiv_2409_08362

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace Matrix NNReal Topology

private lemma norm_value_le_norm_w1p {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (u : TauCeti.W1p volume Omega 2) : ‖TauCeti.W1p.value u‖ ≤ ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  linarith [sq_nonneg ‖TauCeti.W1p.gradient u‖]

private lemma exists_norm_le_of_tendsto {E : Type*} [SeminormedAddCommGroup E] {u : ℕ → E} {x : E}
    (h : Filter.Tendsto u Filter.atTop (𝓝 x)) : ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h 1 one_pos
  refine ⟨(∑ k ∈ Finset.range N, ‖u k‖) + ‖x‖ + 1, fun n ↦ ?_⟩
  have hsum : 0 ≤ ∑ k ∈ Finset.range N, ‖u k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  by_cases hn : n < N
  · linarith [Finset.single_le_sum (f := fun k ↦ ‖u k‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_range.mpr hn), norm_nonneg x]
  · have hd : ‖u n - x‖ < 1 := by simpa [dist_eq_norm] using hN n (not_lt.mp hn)
    linarith [norm_sub_norm_le (u n) x]

/-! ### 1. Uniform Equicoercivity and Stability for General Elliptic FE Training -/

section EquicoercivityGeneralElliptic

/-- Explicit quadratic `H^1(\Omega)` lower bound for `feGeneralEllipticDeepRitzEnergy`. -/
theorem feGeneralEllipticEnergy_lower_bound {d numDof : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {S : LagrangeFESpace d numDof}
    {hLip : S.HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    {Bh : TauCeti.W1p volume Omega 2 →ₗ[ℝ] TauCeti.W1p volume Omega 2 →ₗ[ℝ] ℝ}
    {α_coerc : ℝ} (hCoerc : IsDiscreteEllipticCoercive hOmega S hLip Bh α_coerc)
    {C_nodal : ℝ} (hNodal : HasNodalL1ToL2Bound hOmega S hLip C_nodal)
    (hdof : ∀ i, S.dofNode i ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hf : ∀ x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin d))), |f x| ≤ M_f)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    (1 / 2 : ℝ) * α_coerc * ‖S.interpW1p hOmega hLip v‖ ^ 2 -
        C_nodal * M_f * (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal ^ (1 / 2 : ℝ) *
          ‖S.interpW1p hOmega hLip v‖ ≤
      feGeneralEllipticDeepRitzEnergy hOmega S hLip Bh f v := by
  let u := S.interpW1p hOmega hLip v
  obtain ⟨_, hCoercB⟩ := (isDiscreteEllipticCoercive_iff hOmega S hLip Bh α_coerc).mp hCoerc
  obtain ⟨hC_pos, _⟩ := (hasNodalL1ToL2Bound_iff hOmega S hLip C_nodal).mp hNodal
  have hB : α_coerc * ‖u‖ ^ 2 ≤ Bh u u := hCoercB u (S.interpW1p_mem_spaceW1p hOmega hLip v)
  have hKnn : 0 ≤ C_nodal * M_f *
      (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal ^ (1 / 2 : ℝ) :=
    mul_nonneg (mul_nonneg hC_pos.le hM_f) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hInt := ((le_abs_self _).trans (abs_setIntegral_interp_mul_le hOmega hNodal hdof hf v)).trans
    (mul_le_mul_of_nonneg_left (norm_value_le_norm_w1p u) hKnn)
  rw [feGeneralEllipticDeepRitzEnergy_def]; linarith

/-- Pointwise `H^1(\Omega)` bound on `I_{\S_h} v` from `\mathcal{E}_{\S_h}(v) \le C`. -/
theorem norm_interpW1p_le_of_feGeneralEllipticEnergy_le {d numDof : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {S : LagrangeFESpace d numDof}
    {hLip : S.HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    {Bh : TauCeti.W1p volume Omega 2 →ₗ[ℝ] TauCeti.W1p volume Omega 2 →ₗ[ℝ] ℝ}
    {α_coerc : ℝ} (hCoerc : IsDiscreteEllipticCoercive hOmega S hLip Bh α_coerc)
    {C_nodal : ℝ} (hNodal : HasNodalL1ToL2Bound hOmega S hLip C_nodal)
    (hdof : ∀ i, S.dofNode i ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hf : ∀ x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin d))), |f x| ≤ M_f)
    {C : ℝ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hE : feGeneralEllipticDeepRitzEnergy hOmega S hLip Bh f v ≤ C) :
    ‖S.interpW1p hOmega hLip v‖ ≤
      Real.sqrt (4 * max C 0 / α_coerc + (2 * C_nodal * M_f *
        (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal ^ (1 / 2 : ℝ) / α_coerc) ^ 2) := by
  let u := S.interpW1p hOmega hLip v
  let K_f := C_nodal * M_f * (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal ^ (1 / 2 : ℝ)
  obtain ⟨hα, _⟩ := (isDiscreteEllipticCoercive_iff hOmega S hLip Bh α_coerc).mp hCoerc
  have hlow := (feGeneralEllipticEnergy_lower_bound hOmega hCoerc hNodal hdof hM_f hf v).trans
    (hE.trans (le_max_left C 0))
  have hmul : 2 * (α_coerc * ‖u‖) ^ 2 ≤ 4 * K_f * (α_coerc * ‖u‖) + 4 * α_coerc * max C 0 := by
    nlinarith [mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ 4 * α_coerc)]
  have hsq_au : (α_coerc * ‖u‖) ^ 2 ≤ 4 * α_coerc * max C 0 + (2 * K_f) ^ 2 := by
    nlinarith [sq_nonneg (α_coerc * ‖u‖ - 2 * K_f), hmul]
  have hu_sq : ‖u‖ ^ 2 ≤ 4 * max C 0 / α_coerc + (2 * K_f / α_coerc) ^ 2 := by
    have hdiv := div_le_div_of_nonneg_right hsq_au (sq_pos_of_pos hα).le
    have hL : (α_coerc * ‖u‖) ^ 2 / α_coerc ^ 2 = ‖u‖ ^ 2 := by field_simp [hα.ne']
    have hR : (4 * α_coerc * max C 0 + (2 * K_f) ^ 2) / α_coerc ^ 2 =
        4 * max C 0 / α_coerc + (2 * K_f / α_coerc) ^ 2 := by field_simp [hα.ne']
    rwa [hL, hR] at hdiv
  exact Real.le_sqrt_of_sq_le (hu_sq.trans_eq (by dsimp only [K_f]; ring))

/-- Uniform `H^1(\Omega)` equicoercivity of `feGeneralEllipticDeepRitzEnergy`. -/
theorem prop_equicoercivity_of_feGeneralEllipticEnergy {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {numDof : ℕ → ℕ} {S : (ℓ : ℕ) → LagrangeFESpace d (numDof ℓ)}
    {hLip : ∀ ℓ, (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    {Bh : (ℓ : ℕ) → TauCeti.W1p volume Omega 2 →ₗ[ℝ] TauCeti.W1p volume Omega 2 →ₗ[ℝ] ℝ}
    {α_coerc : ℝ} (hCoerc : ∀ ℓ, IsDiscreteEllipticCoercive hOmega (S ℓ) (hLip ℓ) (Bh ℓ) α_coerc)
    {C_nodal : ℝ} (hNodal : ∀ ℓ, HasNodalL1ToL2Bound hOmega (S ℓ) (hLip ℓ) C_nodal)
    (hdof : ∀ ℓ i, (S ℓ).dofNode i ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hf : ∀ x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin d))), |f x| ≤ M_f)
    {v : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ}
    (hE : ∀ ℓ, feGeneralEllipticDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) (Bh ℓ) f (v ℓ) ≤ C) :
    ∃ C₁ > 0, ∀ ℓ, ‖(S ℓ).interpW1p hOmega (hLip ℓ) (v ℓ)‖ ≤ C₁ := by
  let B := Real.sqrt (4 * max C 0 / α_coerc + (2 * C_nodal * M_f *
    (volume (Omega : Set (EuclideanSpace ℝ (Fin d)))).toReal ^ (1 / 2 : ℝ) / α_coerc) ^ 2)
  exact ⟨B + 1, by positivity, fun ℓ ↦ (norm_interpW1p_le_of_feGeneralEllipticEnergy_le hOmega
    (hCoerc ℓ) (hNodal ℓ) (hdof ℓ) hM_f hf (hE ℓ)).trans (by linarith)⟩

/-- `[S1]` stability of `feGeneralEllipticDeepRitzEnergy` in the `H^1(\Omega)` interpolant norm. -/
theorem isStabilityS1_feGeneralElliptic {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {numDof : ℕ → ℕ} (S : (ℓ : ℕ) → LagrangeFESpace d (numDof ℓ))
    (hLip : ∀ ℓ, (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (Bh : (ℓ : ℕ) → TauCeti.W1p volume Omega 2 →ₗ[ℝ] TauCeti.W1p volume Omega 2 →ₗ[ℝ] ℝ)
    {α_coerc : ℝ} (hCoerc : ∀ ℓ, IsDiscreteEllipticCoercive hOmega (S ℓ) (hLip ℓ) (Bh ℓ) α_coerc)
    {C_nodal : ℝ} (hNodal : ∀ ℓ, HasNodalL1ToL2Bound hOmega (S ℓ) (hLip ℓ) C_nodal)
    (hdof : ∀ ℓ i, (S ℓ).dofNode i ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hf : ∀ x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin d))), |f x| ≤ M_f) :
    IsStabilityS1 (fun ℓ v ↦ feGeneralEllipticDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) (Bh ℓ) f v)
      (fun ℓ v ↦ ‖(S ℓ).interpW1p hOmega (hLip ℓ) v‖) :=
  (isStabilityS1_iff _ _).mpr fun _C _u hu ↦
    prop_equicoercivity_of_feGeneralEllipticEnergy hOmega hCoerc hNodal hdof hM_f hf hu

/-- Combined `[S1]` and `[S2]` method stability of `feGeneralEllipticDeepRitzEnergy` into `L^2`. -/
theorem isMethodStable_feGeneralElliptic {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {numDof : ℕ → ℕ} (S : (ℓ : ℕ) → LagrangeFESpace (n + 1) (numDof ℓ))
    (hLip : ∀ ℓ, (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hzero : ∀ ℓ, (S ℓ).VanishesOnFrontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (Bh : (ℓ : ℕ) → TauCeti.W1p volume Omega 2 →ₗ[ℝ] TauCeti.W1p volume Omega 2 →ₗ[ℝ] ℝ)
    {α_coerc : ℝ} (hCoerc : ∀ ℓ, IsDiscreteEllipticCoercive hOmega (S ℓ) (hLip ℓ) (Bh ℓ) α_coerc)
    {C_nodal : ℝ} (hNodal : ∀ ℓ, HasNodalL1ToL2Bound hOmega (S ℓ) (hLip ℓ) C_nodal)
    (hdof : ∀ ℓ i, (S ℓ).dofNode i ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hf : ∀ x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), |f x| ≤ M_f) :
    IsMethodStable (fun ℓ v ↦ feGeneralEllipticDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) (Bh ℓ) f v)
      (fun ℓ v ↦ ‖(S ℓ).interpW1p hOmega (hLip ℓ) v‖)
      (fun ℓ v ↦ TauCeti.W1p.value ((S ℓ).interpW1p hOmega (hLip ℓ) v)) :=
  (isMethodStable_iff _ _ _).mpr
    ⟨isStabilityS1_feGeneralElliptic hOmega S hLip Bh hCoerc hNodal hdof hM_f hf,
      isStabilityS2_feDeepRitz_L2 hOmega S hLip hzero⟩

end EquicoercivityGeneralElliptic

/-! ### 2. Weak Lower Semicontinuity of Symmetric Coercive Bounded Elliptic Forms -/

section WeakLowerSemicontinuity

/-- Quadratic expansion `B(u, u) - B(v, v) = 2 B(v, u - v) + B(u - v, u - v)` for symmetric `B`. -/
theorem energyFormH1_self_sub_self {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x) (c x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (haSymm : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))), (a x).IsSymm)
    (u v : TauCeti.W1p volume Omega 2) :
    TauCeti.PDE.energyFormH1 a 0 c u u - TauCeti.PDE.energyFormH1 a 0 c v v =
      2 * TauCeti.PDE.energyFormH1 a 0 c v (u - v) +
        TauCeti.PDE.energyFormH1 a 0 c (u - v) (u - v) := by
  have huu : TauCeti.PDE.energyFormH1 a 0 c u u =
      TauCeti.PDE.energyFormH1 a 0 c (v + (u - v)) (v + (u - v)) := by rw [add_sub_cancel]
  have hcomm := TauCeti.PDE.energyFormH1_comm_of_isSymm_ae (c := c) haSymm (u - v) v
  rw [huu, TauCeti.PDE.energyFormH1_add_left hcoeff, TauCeti.PDE.energyFormH1_add_right hcoeff,
    TauCeti.PDE.energyFormH1_add_right hcoeff, hcomm]; ring

/-- Subgradient lower bound `B(v, v) + 2 B(v, u - v) \le B(u, u)` on `W^{1,2}_0(\Omega)`. -/
theorem energyFormH1_self_ge_of_nonneg {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x) (c x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (haSymm : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))), (a x).IsSymm)
    (hnonneg : ∀ w ∈ TauCeti.w1p0Submodule volume Omega 2, 0 ≤ TauCeti.PDE.energyFormH1 a 0 c w w)
    {u v : TauCeti.W1p volume Omega 2} (hu : u ∈ TauCeti.w1p0Submodule volume Omega 2)
    (hv : v ∈ TauCeti.w1p0Submodule volume Omega 2) :
    TauCeti.PDE.energyFormH1 a 0 c v v + 2 * TauCeti.PDE.energyFormH1 a 0 c v (u - v) ≤
      TauCeti.PDE.energyFormH1 a 0 c u u := by
  linarith [energyFormH1_self_sub_self hcoeff haSymm u v,
    hnonneg (u - v) ((TauCeti.w1p0Submodule volume Omega 2).toSubmodule.sub_mem hu hv)]

/-- Weak sequential lower semicontinuity of `u \mapsto B(u, u)` on `W^{1,2}_0(\Omega)`. -/
theorem energyFormH1_le_liminf_of_tendsto_toWeakSpace {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x) (c x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (haSymm : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))), (a x).IsSymm)
    (hnonneg : ∀ w ∈ TauCeti.w1p0Submodule volume Omega 2, 0 ≤ TauCeti.PDE.energyFormH1 a 0 c w w)
    {uSeq : ℕ → TauCeti.W1p volume Omega 2}
    (hu0 : ∀ k, uSeq k ∈ TauCeti.w1p0Submodule volume Omega 2)
    {v : TauCeti.W1p volume Omega 2} (hv0 : v ∈ TauCeti.w1p0Submodule volume Omega 2)
    (hWeak : Filter.Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.W1p volume Omega 2) (uSeq k))
      Filter.atTop (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Omega 2) v))) :
    TauCeti.PDE.energyFormH1 a 0 c v v ≤
      Filter.liminf (fun k ↦ TauCeti.PDE.energyFormH1 a 0 c (uSeq k) (uSeq k)) Filter.atTop := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hWeak.isBounded_range_of_toWeakSpace
  let L := TauCeti.PDE.energyFormH1L hcoeff
  obtain ⟨B_op, hB_pos, hB_op⟩ := L.isBoundedBilinearMap.bound
  have hcobdd : IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun k ↦ TauCeti.PDE.energyFormH1 a 0 c (uSeq k) (uSeq k)) := by
    refine IsCoboundedUnder.of_frequently_le (a := B_op * (max M 0) ^ 2) <|
      Filter.Frequently.of_forall fun k ↦ ?_
    have hk : ‖uSeq k‖ ≤ max M 0 := (hM (uSeq k) (mem_range_self k)).trans (le_max_left M 0)
    calc TauCeti.PDE.energyFormH1 a 0 c (uSeq k) (uSeq k)
        = L (uSeq k) (uSeq k) := (TauCeti.PDE.energyFormH1L_apply hcoeff _ _).symm
      _ ≤ ‖L (uSeq k) (uSeq k)‖ := le_abs_self _
      _ ≤ B_op * ‖uSeq k‖ * ‖uSeq k‖ := hB_op (uSeq k) (uSeq k)
      _ ≤ B_op * max M 0 * max M 0 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hk hB_pos.le) hk (norm_nonneg _) (by positivity)
      _ = B_op * (max M 0) ^ 2 := by ring
  have hLin : Filter.Tendsto (fun k ↦ TauCeti.PDE.energyFormH1 a 0 c v (uSeq k - v))
      Filter.atTop (𝓝 0) := by
    have hsub := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hWeak (L v)).sub_const
      (L v v)
    rw [sub_self] at hsub
    exact hsub.congr fun k ↦ by rw [← map_sub, TauCeti.PDE.energyFormH1L_apply]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev : ∀ᶠ k in Filter.atTop,
      TauCeti.PDE.energyFormH1 a 0 c v v - ε ≤
        TauCeti.PDE.energyFormH1 a 0 c (uSeq k) (uSeq k) := by
    refine (hLin.eventually (Metric.ball_mem_nhds 0 (half_pos hε))).mono fun k hk ↦ ?_
    have hlt : |TauCeti.PDE.energyFormH1 a 0 c v (uSeq k - v)| < ε / 2 := by
      simpa [Real.dist_eq] using hk
    linarith [energyFormH1_self_ge_of_nonneg hcoeff haSymm hnonneg (hu0 k) hv0, (abs_lt.mp hlt).1]
  linarith [le_liminf_of_le hcobdd hev]

/-- Weak sequential lower semicontinuity of `generalEllipticEnergy` on `W^{1,2}_0(\Omega)`. -/
theorem generalEllipticEnergy_le_liminf_of_tendsto_toWeakSpace {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x) (c x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (haSymm : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))), (a x).IsSymm)
    (hnonneg : ∀ w ∈ TauCeti.w1p0Submodule volume Omega 2, 0 ≤ TauCeti.PDE.energyFormH1 a 0 c w w)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    {uSeq : ℕ → TauCeti.W1p volume Omega 2}
    (hu0 : ∀ k, uSeq k ∈ TauCeti.w1p0Submodule volume Omega 2)
    {v : TauCeti.W1p volume Omega 2} (hv0 : v ∈ TauCeti.w1p0Submodule volume Omega 2)
    (hWeak : Filter.Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.W1p volume Omega 2) (uSeq k))
      Filter.atTop (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Omega 2) v))) :
    generalEllipticEnergy a c f v ≤
      Filter.liminf (fun k ↦ generalEllipticEnergy a c f (uSeq k)) Filter.atTop := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hWeak.isBounded_range_of_toWeakSpace
  let L := TauCeti.PDE.energyFormH1L hcoeff
  obtain ⟨B_op, hB_pos, hB_op⟩ := L.isBoundedBilinearMap.bound
  have hcobdd : IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun k ↦ generalEllipticEnergy a c f (uSeq k)) := by
    refine IsCoboundedUnder.of_frequently_le
      (a := (1 / 2 : ℝ) * (B_op * (max M 0) ^ 2) + ‖f‖ * max M 0) <|
      Filter.Frequently.of_forall fun k ↦ ?_
    have hk : ‖uSeq k‖ ≤ max M 0 := (hM (uSeq k) (mem_range_self k)).trans (le_max_left M 0)
    have hB : TauCeti.PDE.energyFormH1 a 0 c (uSeq k) (uSeq k) ≤ B_op * (max M 0) ^ 2 := by
      calc TauCeti.PDE.energyFormH1 a 0 c (uSeq k) (uSeq k)
          = L (uSeq k) (uSeq k) := (TauCeti.PDE.energyFormH1L_apply hcoeff _ _).symm
        _ ≤ ‖L (uSeq k) (uSeq k)‖ := le_abs_self _
        _ ≤ B_op * ‖uSeq k‖ * ‖uSeq k‖ := hB_op _ _
        _ ≤ B_op * max M 0 * max M 0 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hk hB_pos.le) hk (norm_nonneg _) (by positivity)
        _ = B_op * (max M 0) ^ 2 := by ring
    have hF : -⟪f, TauCeti.W1p.value (uSeq k)⟫_ℝ ≤ ‖f‖ * max M 0 := by
      have habs : |-⟪f, TauCeti.W1p.value (uSeq k)⟫_ℝ| ≤ ‖f‖ * ‖uSeq k‖ := by
        rw [abs_neg]
        exact (abs_real_inner_le_norm f _).trans
          (mul_le_mul_of_nonneg_left (norm_value_le_norm_w1p _) (norm_nonneg f))
      exact ((le_abs_self _).trans habs).trans (mul_le_mul_of_nonneg_left hk (norm_nonneg f))
    rw [generalEllipticEnergy_def]; linarith
  let fDual : StrongDual ℝ (TauCeti.W1p volume Omega 2) :=
    (innerSL ℝ f).comp (TauCeti.W1p.valueL (mu := volume) (Omega := Omega) (p := 2))
  have hfTend := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hWeak fDual
  have hLin : Filter.Tendsto (fun k ↦ TauCeti.PDE.energyFormH1 a 0 c v (uSeq k - v))
      Filter.atTop (𝓝 0) := by
    have hs := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hWeak (L v)).sub_const
      (L v v)
    rw [sub_self] at hs
    exact hs.congr fun k ↦ by rw [← map_sub, TauCeti.PDE.energyFormH1L_apply]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev1 := hLin.eventually (Metric.ball_mem_nhds 0 (half_pos hε))
  have hev2 := hfTend.eventually (Metric.ball_mem_nhds (fDual v) (half_pos hε))
  have hev : ∀ᶠ k in Filter.atTop,
      generalEllipticEnergy a c f v - ε ≤ generalEllipticEnergy a c f (uSeq k) := by
    refine (hev1.and hev2).mono fun k ⟨hk1, hk2⟩ ↦ ?_
    have h1 : |TauCeti.PDE.energyFormH1 a 0 c v (uSeq k - v)| < ε / 2 := by
      simpa [Real.dist_eq] using hk1
    have h2 : |⟪f, TauCeti.W1p.value (uSeq k)⟫_ℝ - ⟪f, TauCeti.W1p.value v⟫_ℝ| < ε / 2 := by
      simpa [fDual, Real.dist_eq] using hk2
    rw [generalEllipticEnergy_def, generalEllipticEnergy_def]
    linarith [energyFormH1_self_ge_of_nonneg hcoeff haSymm hnonneg (hu0 k) hv0,
      (abs_lt.mp h1).1, (abs_lt.mp h2).2]
  linarith [le_liminf_of_le hcobdd hev]

end WeakLowerSemicontinuity

/-! ### 3. Quadrature Diagonal Consistency Condition (Remark `gen_ell_conv`, L1348) -/

section QuadratureConsistency

/-- Remark `\label{gen_ell_conv}` diagonal quadrature consistency (`L1348`) along `H^1`-bounded
FE interpolants. -/
def HasEllipticQuadratureDiagConsistency {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {numDof : ℕ → ℕ} (S : (ℓ : ℕ) → LagrangeFESpace d (numDof ℓ))
    (hLip : ∀ ℓ, (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (Bh : (ℓ : ℕ) → TauCeti.W1p volume Omega 2 →ₗ[ℝ] TauCeti.W1p volume Omega 2 →ₗ[ℝ] ℝ) :
    Prop :=
  ∀ (g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ),
    (∀ ℓ, ‖(S ℓ).interpW1p hOmega (hLip ℓ) (g ℓ)‖ ≤ M) →
    Filter.Tendsto
      (fun ℓ ↦ |TauCeti.PDE.energyFormH1 a 0 c ((S ℓ).interpW1p hOmega (hLip ℓ) (g ℓ))
          ((S ℓ).interpW1p hOmega (hLip ℓ) (g ℓ)) -
        Bh ℓ ((S ℓ).interpW1p hOmega (hLip ℓ) (g ℓ)) ((S ℓ).interpW1p hOmega (hLip ℓ) (g ℓ))|)
      Filter.atTop (𝓝 0)

/-- Characterization of `HasEllipticQuadratureDiagConsistency`. -/
lemma hasEllipticQuadratureDiagConsistency_iff {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {numDof : ℕ → ℕ} (S : (ℓ : ℕ) → LagrangeFESpace d (numDof ℓ))
    (hLip : ∀ ℓ, (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (Bh : (ℓ : ℕ) → TauCeti.W1p volume Omega 2 →ₗ[ℝ] TauCeti.W1p volume Omega 2 →ₗ[ℝ] ℝ) :
    HasEllipticQuadratureDiagConsistency hOmega S hLip a c Bh ↔
      ∀ (g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ),
        (∀ ℓ, ‖(S ℓ).interpW1p hOmega (hLip ℓ) (g ℓ)‖ ≤ M) →
        Filter.Tendsto
          (fun ℓ ↦ |TauCeti.PDE.energyFormH1 a 0 c ((S ℓ).interpW1p hOmega (hLip ℓ) (g ℓ))
              ((S ℓ).interpW1p hOmega (hLip ℓ) (g ℓ)) -
            Bh ℓ ((S ℓ).interpW1p hOmega (hLip ℓ) (g ℓ))
              ((S ℓ).interpW1p hOmega (hLip ℓ) (g ℓ))|)
          Filter.atTop (𝓝 0) := Iff.rfl

/-- `HasEllipticQuadratureDiagConsistency` is preserved along any strictly monotone subsequence. -/
theorem HasEllipticQuadratureDiagConsistency.comp_strictMono {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))}
    {numDof : ℕ → ℕ} {S : (ℓ : ℕ) → LagrangeFESpace d (numDof ℓ)}
    {hLip : ∀ ℓ, (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {Bh : (ℓ : ℕ) → TauCeti.W1p volume Omega 2 →ₗ[ℝ] TauCeti.W1p volume Omega 2 →ₗ[ℝ] ℝ}
    (hDiag : HasEllipticQuadratureDiagConsistency hOmega S hLip a c Bh)
    {χ : ℕ → ℕ} (hχ : StrictMono χ) :
    HasEllipticQuadratureDiagConsistency hOmega (fun j ↦ S (χ j)) (fun j ↦ hLip (χ j)) a c
      (fun j ↦ Bh (χ j)) := by
  classical
  intro g M hM
  let gExt : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun ℓ ↦
    if h : ∃ j, χ j = ℓ then g h.choose else 0
  have hgExt_bound : ∀ ℓ, ‖(S ℓ).interpW1p hOmega (hLip ℓ) (gExt ℓ)‖ ≤ max M 0 := fun ℓ ↦ by
    by_cases h : ∃ j, χ j = ℓ
    · obtain ⟨j, hj1, hj2⟩ : ∃ j, χ j = ℓ ∧ gExt ℓ = g j :=
        ⟨h.choose, h.choose_spec, by dsimp only [gExt]; split_ifs; rfl⟩
      clear h; subst hj1; rw [hj2]
      exact (hM j).trans (le_max_left M 0)
    · have hz : gExt ℓ = 0 := by dsimp only [gExt]; split_ifs; rfl
      rw [hz, ← (S ℓ).interpW1pLM_apply, map_zero, norm_zero]
      exact le_max_right M 0
  refine ((hDiag gExt (max M 0) hgExt_bound).comp hχ.tendsto_atTop).congr fun j ↦ ?_
  have hgj : gExt (χ j) = g j := by
    dsimp only [gExt]
    split_ifs with h
    · exact congrArg g (hχ.injective h.choose_spec)
    · exact absurd ⟨j, rfl⟩ h
  dsimp only [Function.comp_def]; rw [hgj]

/-- Exact integration (`Bh \ell = energyFormH1LM hcoeff`) satisfies diagonal consistency. -/
theorem hasEllipticQuadratureDiagConsistency_energyFormH1LM {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {numDof : ℕ → ℕ} (S : (ℓ : ℕ) → LagrangeFESpace d (numDof ℓ))
    (hLip : ∀ ℓ, (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x) (c x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))) :
    HasEllipticQuadratureDiagConsistency hOmega S hLip a c (fun _ ↦ energyFormH1LM hcoeff) := by
  intro _ _ _; simp only [energyFormH1LM_apply, sub_self, abs_zero]; exact tendsto_const_nhds

/-- Ciarlet-type uniform Strang operator-norm quadrature consistency on `\S_{h(\ell)}`. -/
def IsUniformStrangQuadratureConsistent {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {numDof : ℕ → ℕ} (S : (ℓ : ℕ) → LagrangeFESpace d (numDof ℓ))
    (hLip : ∀ ℓ, (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (Bh : (ℓ : ℕ) → TauCeti.W1p volume Omega 2 →ₗ[ℝ] TauCeti.W1p volume Omega 2 →ₗ[ℝ] ℝ)
    (η : ℕ → ℝ) : Prop :=
  Filter.Tendsto η Filter.atTop (𝓝 0) ∧
    ∀ ℓ, ∀ u ∈ (S ℓ).spaceW1p hOmega (hLip ℓ), ∀ w ∈ (S ℓ).spaceW1p hOmega (hLip ℓ),
      |TauCeti.PDE.energyFormH1 a 0 c u w - Bh ℓ u w| ≤ η ℓ * ‖u‖ * ‖w‖

/-- Characterization of `IsUniformStrangQuadratureConsistent`. -/
lemma isUniformStrangQuadratureConsistent_iff {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {numDof : ℕ → ℕ} (S : (ℓ : ℕ) → LagrangeFESpace d (numDof ℓ))
    (hLip : ∀ ℓ, (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (Bh : (ℓ : ℕ) → TauCeti.W1p volume Omega 2 →ₗ[ℝ] TauCeti.W1p volume Omega 2 →ₗ[ℝ] ℝ)
    (η : ℕ → ℝ) :
    IsUniformStrangQuadratureConsistent hOmega S hLip a c Bh η ↔
      Filter.Tendsto η Filter.atTop (𝓝 0) ∧
        ∀ ℓ, ∀ u ∈ (S ℓ).spaceW1p hOmega (hLip ℓ), ∀ w ∈ (S ℓ).spaceW1p hOmega (hLip ℓ),
          |TauCeti.PDE.energyFormH1 a 0 c u w - Bh ℓ u w| ≤ η ℓ * ‖u‖ * ‖w‖ := Iff.rfl

/-- Uniform quadratic diagonal quadrature consistency on `\S_{h(\ell)}`. -/
def IsUniformDiagQuadratureConsistent {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {numDof : ℕ → ℕ} (S : (ℓ : ℕ) → LagrangeFESpace d (numDof ℓ))
    (hLip : ∀ ℓ, (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (Bh : (ℓ : ℕ) → TauCeti.W1p volume Omega 2 →ₗ[ℝ] TauCeti.W1p volume Omega 2 →ₗ[ℝ] ℝ)
    (η : ℕ → ℝ) : Prop :=
  Filter.Tendsto η Filter.atTop (𝓝 0) ∧
    ∀ ℓ, ∀ w ∈ (S ℓ).spaceW1p hOmega (hLip ℓ),
      |TauCeti.PDE.energyFormH1 a 0 c w w - Bh ℓ w w| ≤ η ℓ * ‖w‖ ^ 2

/-- Characterization of `IsUniformDiagQuadratureConsistent`. -/
lemma isUniformDiagQuadratureConsistent_iff {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {numDof : ℕ → ℕ} (S : (ℓ : ℕ) → LagrangeFESpace d (numDof ℓ))
    (hLip : ∀ ℓ, (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (Bh : (ℓ : ℕ) → TauCeti.W1p volume Omega 2 →ₗ[ℝ] TauCeti.W1p volume Omega 2 →ₗ[ℝ] ℝ)
    (η : ℕ → ℝ) :
    IsUniformDiagQuadratureConsistent hOmega S hLip a c Bh η ↔
      Filter.Tendsto η Filter.atTop (𝓝 0) ∧
        ∀ ℓ, ∀ w ∈ (S ℓ).spaceW1p hOmega (hLip ℓ),
          |TauCeti.PDE.energyFormH1 a 0 c w w - Bh ℓ w w| ≤ η ℓ * ‖w‖ ^ 2 := Iff.rfl

/-- Uniform Strang bilinear consistency implies uniform diagonal consistency. -/
theorem IsUniformStrangQuadratureConsistent.isUniformDiagQuadratureConsistent {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))}
    {numDof : ℕ → ℕ} {S : (ℓ : ℕ) → LagrangeFESpace d (numDof ℓ)}
    {hLip : ∀ ℓ, (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {Bh : (ℓ : ℕ) → TauCeti.W1p volume Omega 2 →ₗ[ℝ] TauCeti.W1p volume Omega 2 →ₗ[ℝ] ℝ}
    {η : ℕ → ℝ} (hS : IsUniformStrangQuadratureConsistent hOmega S hLip a c Bh η) :
    IsUniformDiagQuadratureConsistent hOmega S hLip a c Bh η :=
  ⟨hS.1, fun ℓ w hw ↦ (hS.2 ℓ w hw w hw).trans_eq (by ring)⟩

/-- Uniform Strang consistency implies `IsDiscreteEllipticConsistent` along `H^1`-bounded `g`. -/
theorem IsUniformStrangQuadratureConsistent.isDiscreteEllipticConsistent {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))}
    {numDof : ℕ → ℕ} {S : (ℓ : ℕ) → LagrangeFESpace d (numDof ℓ)}
    {hLip : ∀ ℓ, (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x) (c x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    {Bh : (ℓ : ℕ) → TauCeti.W1p volume Omega 2 →ₗ[ℝ] TauCeti.W1p volume Omega 2 →ₗ[ℝ] ℝ}
    {η : ℕ → ℝ} (hS : IsUniformStrangQuadratureConsistent hOmega S hLip a c Bh η)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    (hg : ∀ ℓ, ‖(S ℓ).interpW1p hOmega (hLip ℓ) g‖ ≤ M) :
    IsDiscreteEllipticConsistent hOmega S hLip (energyFormH1LM hcoeff) Bh g := by
  rw [isDiscreteEllipticConsistent_iff]
  intro ε hε
  let K : ℝ := max M 0 + 1
  have hK : 0 < K := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hS.1.eventually (Metric.ball_mem_nhds 0 (div_pos hε hK)))
  refine ⟨N, fun ℓ hℓ w hw ↦ ?_⟩
  rw [energyFormH1LM_apply]
  have h1 := hS.2 ℓ ((S ℓ).interpW1p hOmega (hLip ℓ) g)
    ((S ℓ).interpW1p_mem_spaceW1p hOmega (hLip ℓ) g) w hw
  have hMle : ‖(S ℓ).interpW1p hOmega (hLip ℓ) g‖ ≤ K :=
    (hg ℓ).trans ((le_max_left M 0).trans (by dsimp only [K]; linarith))
  have hη : |η ℓ| < ε / K := by simpa [Real.dist_eq] using hN ℓ hℓ
  calc |TauCeti.PDE.energyFormH1 a 0 c ((S ℓ).interpW1p hOmega (hLip ℓ) g) w -
        Bh ℓ ((S ℓ).interpW1p hOmega (hLip ℓ) g) w|
      ≤ |η ℓ| * K * ‖w‖ := h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_abs_self _) hMle (norm_nonneg _) (abs_nonneg _)) (norm_nonneg w))
    _ ≤ (ε / K) * K * ‖w‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη.le hK.le) (norm_nonneg w)
    _ = ε * ‖w‖ := by rw [div_mul_cancel₀ ε hK.ne']

/-- Uniform diagonal consistency implies `HasEllipticQuadratureDiagConsistency` (`L1348–L1352`). -/
theorem IsUniformDiagQuadratureConsistent.hasEllipticQuadratureDiagConsistency {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))}
    {numDof : ℕ → ℕ} {S : (ℓ : ℕ) → LagrangeFESpace d (numDof ℓ)}
    {hLip : ∀ ℓ, (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {Bh : (ℓ : ℕ) → TauCeti.W1p volume Omega 2 →ₗ[ℝ] TauCeti.W1p volume Omega 2 →ₗ[ℝ] ℝ}
    {η : ℕ → ℝ} (hD : IsUniformDiagQuadratureConsistent hOmega S hLip a c Bh η) :
    HasEllipticQuadratureDiagConsistency hOmega S hLip a c Bh := by
  intro g M hM
  have hUpper : Filter.Tendsto (fun ℓ ↦ |η ℓ| * (max M 0) ^ 2) Filter.atTop (𝓝 0) := by
    simpa using (hD.1.abs.mul_const ((max M 0) ^ 2))
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun ℓ ↦ ?_) hUpper
  let u := (S ℓ).interpW1p hOmega (hLip ℓ) (g ℓ)
  have hu : ‖u‖ ^ 2 ≤ (max M 0) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg u) ((hM ℓ).trans (le_max_left M 0)) 2
  exact (hD.2 ℓ u ((S ℓ).interpW1p_mem_spaceW1p hOmega (hLip ℓ) (g ℓ))).trans
    ((mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hu (abs_nonneg _)))

end QuadratureConsistency

/-! ### 4. General Elliptic $\liminf$, Recovery Limit, and Minimizer Convergence -/

section WeakSolBridge

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma energyFormH1_eq_inner_of_isWeakSolutionDirichlet {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {fLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    {u : TauCeti.W1p0 volume Omega 2} (hu : TauCeti.PDE.IsWeakSolutionDirichlet a 0 c fLp u)
    {w : TauCeti.W1p volume Omega 2} (hw : w ∈ TauCeti.w1p0Submodule volume Omega 2) :
    TauCeti.PDE.energyFormH1 a 0 c (u : TauCeti.W1p volume Omega 2) w =
      ⟪fLp, TauCeti.W1p.value w⟫_ℝ :=
  (hu.energyFormH1_eq_dirichletForcing ⟨w, hw⟩).trans
    (TauCeti.PDE.dirichletForcing_apply fLp ⟨w, hw⟩)

end WeakSolBridge

section GeneralEllipticConvergence

private lemma eq_lp_of_tendsto_toWeakSpace_and_value {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {uSeq : ℕ → TauCeti.W1p volume Omega 2} {vTilde : TauCeti.W1p volume Omega 2}
    {hL2 : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    (hWeak : Filter.Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.W1p volume Omega 2) (uSeq k))
      Filter.atTop (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Omega 2) vTilde)))
    (hVal : Filter.Tendsto (fun k ↦ TauCeti.W1p.value (uSeq k)) Filter.atTop (𝓝 hL2)) :
    TauCeti.W1p.value vTilde = hL2 := by
  let diff := TauCeti.W1p.value vTilde - hL2
  let φ : StrongDual ℝ (TauCeti.W1p volume Omega 2) :=
    (innerSL ℝ diff).comp (TauCeti.W1p.valueL (mu := volume) (Omega := Omega) (p := 2))
  have h1 : Filter.Tendsto (fun k ↦ ⟪diff, TauCeti.W1p.value (uSeq k)⟫_ℝ) Filter.atTop
      (𝓝 ⟪diff, TauCeti.W1p.value vTilde⟫_ℝ) := by
    simpa only [φ, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      TauCeti.W1p.valueL_apply] using
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hWeak φ
  have h2 : Filter.Tendsto (fun k ↦ ⟪diff, TauCeti.W1p.value (uSeq k)⟫_ℝ) Filter.atTop
      (𝓝 ⟪diff, hL2⟫_ℝ) := by
    simpa only [Function.comp_def, innerSL_apply_apply] using
      ((innerSL ℝ diff).continuous.tendsto _).comp hVal
  have heq := tendsto_nhds_unique h1 h2
  have hzero : ⟪diff, diff⟫_ℝ = 0 := by
    change ⟪diff, TauCeti.W1p.value vTilde - hL2⟫_ℝ = 0
    rw [inner_sub_right, heq, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

private lemma setIntegral_mul_interp_eq_inner {d numDof : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (S : LagrangeFESpace d numDof)
    (hLip : S.HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {fLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    (hfLp : (fLp : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))] f)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), f x * S.interp g x) =
      ⟪fLp, TauCeti.W1p.value (S.interpW1p hOmega hLip g)⟫_ℝ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [hfLp, S.value_interpW1p_ae hOmega hLip g] with x hfx hvx
  simp [RCLike.inner_apply, hfx, hvx, mul_comm]

private lemma tendsto_feForcing_of_tendsto_value {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {numDof : ℕ → ℕ} {S : (ℓ : ℕ) → LagrangeFESpace d (numDof ℓ)}
    {hLip : ∀ ℓ, (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    {C_nodal : ℝ} (hNodal : ∀ ℓ, HasNodalL1ToL2Bound hOmega (S ℓ) (hLip ℓ) C_nodal)
    (hSupp : ∀ ℓ, NodalSupportFamily (S ℓ) Omega)
    {diamBound : ℕ → ℝ} (hDiam : ∀ ℓ i, Metric.diam ((hSupp ℓ).supp i) ≤ diamBound ℓ)
    (hDiamTend : Filter.Tendsto diamBound Filter.atTop (𝓝 0))
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    {fLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    (hfLp : (fLp : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))] f)
    {vSeq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {v : TauCeti.W1p volume Omega 2}
    (hvL2 : Filter.Tendsto (fun ℓ ↦ TauCeti.W1p.value ((S ℓ).interpW1p hOmega (hLip ℓ) (vSeq ℓ)))
      Filter.atTop (𝓝 (TauCeti.W1p.value v))) :
    Filter.Tendsto
      (fun ℓ ↦ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        (S ℓ).interp (fun y ↦ f y * vSeq ℓ y) x)
      Filter.atTop (𝓝 ⟪fLp, TauCeti.W1p.value v⟫_ℝ) := by
  obtain ⟨M_L2, hM_L2⟩ := exists_norm_le_of_tendsto hvL2
  have hcomm := tendsto_feProduct_sub_interp_mul_zero hOmega hNodal hSupp hDiam hDiamTend hf
    (v := vSeq) (M_L2 := M_L2) hM_L2
  have hinner := (((innerSL ℝ fLp).continuous.tendsto _).comp hvL2).congr fun ℓ ↦
    (setIntegral_mul_interp_eq_inner hOmega (S ℓ) (hLip ℓ) hfLp (vSeq ℓ)).symm
  simpa using hcomm.add hinner

/-- General elliptic $\liminf$ inequality (Remark `\label{gen_ell_conv}`, extending
`\eqref{liminf_Th}`) for `I_{\S_{h(\ell)}} v_\ell \to v` in `L^2(\Omega)`. -/
theorem feGeneralElliptic_liminf_ineq {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {numDof : ℕ → ℕ} {S : (ℓ : ℕ) → LagrangeFESpace d (numDof ℓ)}
    {hLip : ∀ ℓ, (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    (hzero : ∀ ℓ, (S ℓ).VanishesOnFrontier (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x) (c x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (haSymm : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))), (a x).IsSymm)
    (hnonneg : ∀ w ∈ TauCeti.w1p0Submodule volume Omega 2, 0 ≤ TauCeti.PDE.energyFormH1 a 0 c w w)
    {Bh : (ℓ : ℕ) → TauCeti.W1p volume Omega 2 →ₗ[ℝ] TauCeti.W1p volume Omega 2 →ₗ[ℝ] ℝ}
    {α_coerc : ℝ} (hCoerc : ∀ ℓ, IsDiscreteEllipticCoercive hOmega (S ℓ) (hLip ℓ) (Bh ℓ) α_coerc)
    (hDiag : HasEllipticQuadratureDiagConsistency hOmega S hLip a c Bh)
    {C_nodal : ℝ} (hNodal : ∀ ℓ, HasNodalL1ToL2Bound hOmega (S ℓ) (hLip ℓ) C_nodal)
    (hSupp : ∀ ℓ, NodalSupportFamily (S ℓ) Omega)
    {diamBound : ℕ → ℝ} (hDiam : ∀ ℓ i, Metric.diam ((hSupp ℓ).supp i) ≤ diamBound ℓ)
    (hDiamTend : Filter.Tendsto diamBound Filter.atTop (𝓝 0))
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    {fLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    (hfLp : (fLp : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))] f)
    {v : TauCeti.W1p volume Omega 2} (hv0 : v ∈ TauCeti.w1p0Submodule volume Omega 2)
    {vSeq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hvL2 : Filter.Tendsto (fun ℓ ↦ TauCeti.W1p.value ((S ℓ).interpW1p hOmega (hLip ℓ) (vSeq ℓ)))
      Filter.atTop (𝓝 (TauCeti.W1p.value v))) :
    ((generalEllipticEnergy a c fLp v : ℝ) : EReal) ≤
      Filter.liminf (fun ℓ ↦
        ((feGeneralEllipticDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) (Bh ℓ) f (vSeq ℓ) : ℝ) : EReal))
        Filter.atTop := by
  let E_seq : ℕ → ℝ := fun ℓ ↦
    feGeneralEllipticDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) (Bh ℓ) f (vSeq ℓ)
  let L : EReal := Filter.liminf (fun ℓ ↦ ((E_seq ℓ : ℝ) : EReal)) Filter.atTop
  change ((generalEllipticEnergy a c fLp v : ℝ) : EReal) ≤ L
  suffices hmain : ∀ C : ℝ, L < (C : EReal) → generalEllipticEnergy a c fLp v ≤ C by
    cases hL : L with
    | top => exact le_top
    | bot => linarith [hmain (generalEllipticEnergy a c fLp v - 1) (hL ▸ EReal.bot_lt_coe _)]
    | coe s =>
      exact EReal.coe_le_coe_iff.mpr <| le_of_forall_pos_le_add fun ε hε ↦
        hmain (s + ε) (hL ▸ EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right s hε))
  intro C hLC
  have hfreq : ∃ᶠ ℓ in Filter.atTop, E_seq ℓ ≤ C := by
    by_contra hnot
    have hev : ∀ᶠ ℓ in Filter.atTop, (C : EReal) ≤ ((E_seq ℓ : ℝ) : EReal) :=
      (Filter.not_frequently.mp hnot).mono fun _ h ↦ EReal.coe_le_coe_iff.mpr (not_le.mp h).le
    exact not_le.mpr hLC (le_liminf_of_le
      (IsCoboundedUnder.of_frequently_le (a := (⊤ : EReal))
        (Filter.Frequently.of_forall fun _ ↦ le_top)) hev)
  obtain ⟨φ, hφ, hφBound⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨M_f0, hM_f0⟩ := hOmega.isCompact_closure.exists_bound_of_continuousOn hf
  have hf_bound : ∀ x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin d))),
      |f x| ≤ max M_f0 0 := fun x hx ↦
    (Real.norm_eq_abs (f x) ▸ hM_f0 x hx).trans (le_max_left _ _)
  have hdof : ∀ ℓ i, (S ℓ).dofNode i ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin d))) :=
    fun ℓ i ↦ (hSupp ℓ).supp_subset i ((hSupp ℓ).dof_mem i)
  obtain ⟨C₁, _, hC₁⟩ := prop_equicoercivity_of_feGeneralEllipticEnergy hOmega
    (S := fun k ↦ S (φ k)) (hLip := fun k ↦ hLip (φ k)) (Bh := fun k ↦ Bh (φ k))
    (fun k ↦ hCoerc (φ k)) (fun k ↦ hNodal (φ k)) (fun k ↦ hdof (φ k))
    (le_max_right M_f0 0) hf_bound hφBound
  let u_h : ℕ → TauCeti.W1p volume Omega 2 := fun ℓ ↦ (S ℓ).interpW1p hOmega (hLip ℓ) (vSeq ℓ)
  have hbdd_sub : Bornology.IsBounded (Set.range fun k ↦ u_h (φ k)) :=
    isBounded_iff_forall_norm_le.mpr ⟨C₁, by rintro _ ⟨k, rfl⟩; exact hC₁ k⟩
  obtain ⟨vTilde, ψ, hψ, hWeak⟩ :=
    TauCeti.W1p.exists_subseq_tendsto_toWeakSpace (p := 2) (by norm_num) (by norm_num) hbdd_sub
  let χ : ℕ → ℕ := fun j ↦ φ (ψ j)
  have hχ : StrictMono χ := hφ.comp hψ
  have hvEq : vTilde = v := TauCeti.W1p.ext_value
    (eq_lp_of_tendsto_toWeakSpace_and_value hWeak (hvL2.comp hχ.tendsto_atTop))
  rw [hvEq] at hWeak
  have hDiffZero : Filter.Tendsto
      (fun j ↦ TauCeti.PDE.energyFormH1 a 0 c (u_h (χ j)) (u_h (χ j)) -
        Bh (χ j) (u_h (χ j)) (u_h (χ j))) Filter.atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| by
      simpa [Real.norm_eq_abs] using (hDiag.comp_strictMono hχ) (fun j ↦ vSeq (χ j)) C₁
        (fun j ↦ hC₁ (ψ j))
  have hForceSub := (tendsto_feForcing_of_tendsto_value hOmega hNodal hSupp hDiam hDiamTend hf
    hfLp hvL2).comp hχ.tendsto_atTop
  have hForceErr : Filter.Tendsto
      (fun j ↦ (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
          (S (χ j)).interp (fun y ↦ f y * vSeq (χ j) y) x) - ⟪fLp, TauCeti.W1p.value v⟫_ℝ)
      Filter.atTop (𝓝 0) := by
    have hs := hForceSub.sub_const ⟪fLp, TauCeti.W1p.value v⟫_ℝ
    rwa [sub_self] at hs
  have hLinSub : Filter.Tendsto (fun j ↦ TauCeti.PDE.energyFormH1 a 0 c v (u_h (χ j) - v))
      Filter.atTop (𝓝 0) := by
    let Lv := TauCeti.PDE.energyFormH1L hcoeff v
    have hs := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hWeak Lv).sub_const (Lv v)
    rw [sub_self] at hs
    exact hs.congr fun j ↦ by rw [← map_sub, TauCeti.PDE.energyFormH1L_apply]
  have hrhsTend : Filter.Tendsto
      (fun j ↦ C + (1 / 2 : ℝ) * (TauCeti.PDE.energyFormH1 a 0 c (u_h (χ j)) (u_h (χ j)) -
          Bh (χ j) (u_h (χ j)) (u_h (χ j))) +
        ((∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
            (S (χ j)).interp (fun y ↦ f y * vSeq (χ j) y) x) - ⟪fLp, TauCeti.W1p.value v⟫_ℝ) -
        TauCeti.PDE.energyFormH1 a 0 c v (u_h (χ j) - v))
      Filter.atTop (𝓝 C) := by
    simpa using (((tendsto_const_nhds.add (hDiffZero.const_mul (1 / 2 : ℝ))).add hForceErr).sub
      hLinSub)
  refine ge_of_tendsto' hrhsTend fun j ↦ ?_
  have hu0_j := (S (χ j)).interpW1p_mem_w1p0Submodule hOmega (hLip (χ j)) (hzero (χ j)) (vSeq (χ j))
  have hge := energyFormH1_self_ge_of_nonneg hcoeff haSymm hnonneg hu0_j hv0
  have hEj : feGeneralEllipticDeepRitzEnergy hOmega (S (χ j)) (hLip (χ j)) (Bh (χ j)) f
      (vSeq (χ j)) ≤ C := hφBound (ψ j)
  rw [feGeneralEllipticDeepRitzEnergy_def] at hEj
  rw [generalEllipticEnergy_def]; dsimp only [u_h] at hge ⊢; linarith

/-- Recovery sequence energy limit (`\limsup` equality, Remark `\label{gen_ell_conv}`). -/
theorem tendsto_feGeneralEllipticEnergy_of_tendsto_interpW1p {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {numDof : ℕ → ℕ} {S : (ℓ : ℕ) → LagrangeFESpace d (numDof ℓ)}
    {hLip : ∀ ℓ, (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x) (c x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    {Bh : (ℓ : ℕ) → TauCeti.W1p volume Omega 2 →ₗ[ℝ] TauCeti.W1p volume Omega 2 →ₗ[ℝ] ℝ}
    (hDiag : HasEllipticQuadratureDiagConsistency hOmega S hLip a c Bh)
    {C_nodal : ℝ} (hNodal : ∀ ℓ, HasNodalL1ToL2Bound hOmega (S ℓ) (hLip ℓ) C_nodal)
    (hSupp : ∀ ℓ, NodalSupportFamily (S ℓ) Omega)
    {diamBound : ℕ → ℝ} (hDiam : ∀ ℓ i, Metric.diam ((hSupp ℓ).supp i) ≤ diamBound ℓ)
    (hDiamTend : Filter.Tendsto diamBound Filter.atTop (𝓝 0))
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    {fLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    (hfLp : (fLp : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))] f)
    {w : TauCeti.W1p volume Omega 2} {wSeq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hwH1 : Filter.Tendsto (fun ℓ ↦ (S ℓ).interpW1p hOmega (hLip ℓ) (wSeq ℓ))
      Filter.atTop (𝓝 w)) :
    Filter.Tendsto
      (fun ℓ ↦ feGeneralEllipticDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) (Bh ℓ) f (wSeq ℓ))
      Filter.atTop (𝓝 (generalEllipticEnergy a c fLp w)) := by
  let u_h : ℕ → TauCeti.W1p volume Omega 2 := fun ℓ ↦ (S ℓ).interpW1p hOmega (hLip ℓ) (wSeq ℓ)
  obtain ⟨M, hM⟩ := exists_norm_le_of_tendsto hwH1
  let L := TauCeti.PDE.energyFormH1L hcoeff
  have hcont : Continuous (fun z : TauCeti.W1p volume Omega 2 ↦ L z z) :=
    L.isBoundedBilinearMap.continuous.comp (continuous_id.prodMk continuous_id)
  have hBcont : Filter.Tendsto (fun ℓ ↦ TauCeti.PDE.energyFormH1 a 0 c (u_h ℓ) (u_h ℓ))
      Filter.atTop (𝓝 (TauCeti.PDE.energyFormH1 a 0 c w w)) := by
    rw [← TauCeti.PDE.energyFormH1L_apply hcoeff w w]
    exact ((hcont.tendsto w).comp hwH1).congr fun ℓ ↦
      TauCeti.PDE.energyFormH1L_apply hcoeff (u_h ℓ) (u_h ℓ)
  have hDiff : Filter.Tendsto
      (fun ℓ ↦ Bh ℓ (u_h ℓ) (u_h ℓ) - TauCeti.PDE.energyFormH1 a 0 c (u_h ℓ) (u_h ℓ))
      Filter.atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| (hDiag wSeq M hM).congr fun _ ↦ by
      rw [Real.norm_eq_abs, abs_sub_comm]
  have hBhTend : Filter.Tendsto (fun ℓ ↦ Bh ℓ (u_h ℓ) (u_h ℓ))
      Filter.atTop (𝓝 (TauCeti.PDE.energyFormH1 a 0 c w w)) := by simpa using hDiff.add hBcont
  have hwVal : Filter.Tendsto (fun ℓ ↦ TauCeti.W1p.value (u_h ℓ))
      Filter.atTop (𝓝 (TauCeti.W1p.value w)) := by
    rw [← TauCeti.W1p.valueL_apply w]
    exact (((TauCeti.W1p.valueL (mu := volume) (Omega := Omega) (p := 2)).continuous.tendsto
      w).comp hwH1).congr fun ℓ ↦ TauCeti.W1p.valueL_apply (u_h ℓ)
  have hForce := tendsto_feForcing_of_tendsto_value hOmega hNodal hSupp hDiam hDiamTend hf hfLp
    hwVal
  rw [generalEllipticEnergy_def]
  exact ((hBhTend.const_mul (1 / 2 : ℝ)).sub hForce).congr fun ℓ ↦ by
    rw [feGeneralEllipticDeepRitzEnergy_def]

private lemma tendsto_of_subseq_subseq {X : Type*} [TopologicalSpace X] {x : ℕ → X} {a : X}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Filter.Tendsto (fun j ↦ x (φ (ψ j))) Filter.atTop (𝓝 a)) :
    Filter.Tendsto x Filter.atTop (𝓝 a) := by
  by_contra hnot
  rw [Filter.Tendsto, Filter.le_def] at hnot; push Not at hnot
  obtain ⟨U, hU, hnotEv⟩ := hnot
  have hfreq : ∃ᶠ n in Filter.atTop, x n ∉ U :=
    fun hEv ↦ hnotEv (hEv.mono fun _ hn ↦ Classical.not_not.mp hn)
  obtain ⟨φ, hφ, hφOut⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨ψ, _, hTend⟩ := h φ hφ
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (hTend.eventually hU)
  exact hφOut (ψ J) (hJ J le_rfl)

private lemma eventually_lt_of_lt_liminf_ereal {f : ℕ → EReal} {b : EReal}
    (h : b < Filter.liminf f Filter.atTop) : ∀ᶠ n in Filter.atTop, b < f n := by
  rw [Filter.liminf_eq, lt_sSup_iff] at h
  obtain ⟨y, hy, hby⟩ := h
  exact hy.mono fun _ hn ↦ hby.trans_le hn

private lemma eq_of_generalEllipticEnergy_le {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x) (c x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (haSymm : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), (a x).IsSymm)
    {α_B : ℝ} (hα_B : 0 < α_B)
    (hB_coerc : ∀ w ∈ TauCeti.w1p0Submodule volume Omega 2,
      α_B * ‖w‖ ^ 2 ≤ TauCeti.PDE.energyFormH1 a 0 c w w)
    {fLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    {u : TauCeti.W1p0 volume Omega 2} (hu : TauCeti.PDE.IsWeakSolutionDirichlet a 0 c fLp u)
    {v : TauCeti.W1p volume Omega 2} (hv0 : v ∈ TauCeti.w1p0Submodule volume Omega 2)
    (hle : generalEllipticEnergy a c fLp v ≤
      generalEllipticEnergy a c fLp (u : TauCeti.W1p volume Omega 2)) :
    v = (u : TauCeti.W1p volume Omega 2) := by
  let uW : TauCeti.W1p volume Omega 2 := u
  let d : TauCeti.W1p volume Omega 2 := v - uW
  have hd0 : d ∈ TauCeti.w1p0Submodule volume Omega 2 :=
    (TauCeti.w1p0Submodule volume Omega 2).toSubmodule.sub_mem hv0 u.2
  have hexp : generalEllipticEnergy a c fLp (uW + d) =
      generalEllipticEnergy a c fLp uW +
        (TauCeti.PDE.energyFormH1 a 0 c uW d - ⟪fLp, TauCeti.W1p.value d⟫_ℝ) +
        (1 / 2 : ℝ) * TauCeti.PDE.energyFormH1 a 0 c d d :=
    generalEllipticEnergy_add hcoeff haSymm fLp uW d
  have hsum : uW + d = v := add_sub_cancel uW v
  have hweak : TauCeti.PDE.energyFormH1 a 0 c uW d = ⟪fLp, TauCeti.W1p.value d⟫_ℝ :=
    energyFormH1_eq_inner_of_isWeakSolutionDirichlet hu hd0
  have hEv : generalEllipticEnergy a c fLp v =
      generalEllipticEnergy a c fLp uW + (1 / 2 : ℝ) * TauCeti.PDE.energyFormH1 a 0 c d d := by
    have h1 := (congrArg (generalEllipticEnergy a c fLp) hsum).symm.trans hexp
    linarith [h1, hweak]
  have hcoerc := hB_coerc d hd0
  have hmul : (α_B / 2) * ‖d‖ ^ 2 ≤ 0 := by linarith [hle, hEv, hcoerc]
  have hsq0 : ‖d‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hmul (half_pos hα_B)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))))

private lemma extract_subseq_minimizer_generalElliptic_core {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {numDof : ℕ → ℕ} {S : (ℓ : ℕ) → LagrangeFESpace (n + 1) (numDof ℓ)}
    {hLip : ∀ ℓ, (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hzero : ∀ ℓ, (S ℓ).VanishesOnFrontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x) (c x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (haSymm : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), (a x).IsSymm)
    {α_B : ℝ} (hα_B : 0 < α_B)
    (hB_coerc : ∀ w ∈ TauCeti.w1p0Submodule volume Omega 2,
      α_B * ‖w‖ ^ 2 ≤ TauCeti.PDE.energyFormH1 a 0 c w w)
    {Bh : (ℓ : ℕ) → TauCeti.W1p volume Omega 2 →ₗ[ℝ] TauCeti.W1p volume Omega 2 →ₗ[ℝ] ℝ}
    {α_coerc : ℝ} (hCoerc : ∀ ℓ, IsDiscreteEllipticCoercive hOmega (S ℓ) (hLip ℓ) (Bh ℓ) α_coerc)
    (hDiag : HasEllipticQuadratureDiagConsistency hOmega S hLip a c Bh)
    {C_nodal : ℝ} (hNodal : ∀ ℓ, HasNodalL1ToL2Bound hOmega (S ℓ) (hLip ℓ) C_nodal)
    (hSupp : ∀ ℓ, NodalSupportFamily (S ℓ) Omega)
    {diamBound : ℕ → ℝ} (hDiam : ∀ ℓ i, Metric.diam ((hSupp ℓ).supp i) ≤ diamBound ℓ)
    (hDiamTend : Filter.Tendsto diamBound Filter.atTop (𝓝 0))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : ContinuousOn f (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {fLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hfLp : (fLp : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] f)
    {u : TauCeti.W1p0 volume Omega 2} (hu : TauCeti.PDE.IsWeakSolutionDirichlet a 0 c fLp u)
    {uRec uSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hRecTend : Filter.Tendsto
      (fun ℓ ↦ feGeneralEllipticDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) (Bh ℓ) f (uRec ℓ))
      Filter.atTop (𝓝 (generalEllipticEnergy a c fLp (u : TauCeti.W1p volume Omega 2))))
    (hEnergyLeRec : ∀ ℓ,
      feGeneralEllipticDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) (Bh ℓ) f (uSeq ℓ) ≤
        feGeneralEllipticDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) (Bh ℓ) f (uRec ℓ))
    {χ : ℕ → ℕ} (hχ : StrictMono χ)
    {vWeak : TauCeti.W1p volume Omega 2} (hvWeak0 : vWeak ∈ TauCeti.w1p0Submodule volume Omega 2)
    (hL2Val : Filter.Tendsto
      (fun j ↦ TauCeti.W1p.value ((S (χ j)).interpW1p hOmega (hLip (χ j)) (uSeq (χ j))))
      Filter.atTop (𝓝 (TauCeti.W1p.value vWeak))) :
    vWeak = (u : TauCeti.W1p volume Omega 2) := by
  let uW : TauCeti.W1p volume Omega 2 := u
  have hnonneg : ∀ w ∈ TauCeti.w1p0Submodule volume Omega 2,
      0 ≤ TauCeti.PDE.energyFormH1 a 0 c w w :=
    fun w hw ↦ (mul_nonneg hα_B.le (sq_nonneg ‖w‖)).trans (hB_coerc w hw)
  have hLiminf := feGeneralElliptic_liminf_ineq hOmega (fun j ↦ hzero (χ j)) hcoeff haSymm
    hnonneg (fun j ↦ hCoerc (χ j)) (hDiag.comp_strictMono hχ) (fun j ↦ hNodal (χ j))
    (fun j ↦ hSupp (χ j)) (fun j i ↦ hDiam (χ j) i) (hDiamTend.comp hχ.tendsto_atTop) hf hfLp
    hvWeak0 (vSeq := fun j ↦ uSeq (χ j)) hL2Val
  have hE_le : generalEllipticEnergy a c fLp vWeak ≤ generalEllipticEnergy a c fLp uW := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev := ((hRecTend.comp hχ.tendsto_atTop).eventually
      (Iio_mem_nhds (lt_add_of_pos_right _ hε))).mono fun j hj ↦ (hEnergyLeRec (χ j)).trans_lt hj
    have hNotGe : ¬ ((generalEllipticEnergy a c fLp uW + ε : ℝ) :
        EReal) < Filter.liminf (fun j ↦
          ((feGeneralEllipticDeepRitzEnergy hOmega (S (χ j)) (hLip (χ j)) (Bh (χ j)) f
            (uSeq (χ j)) : ℝ) : EReal)) Filter.atTop := fun hgt ↦ by
      obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (hev.and (eventually_lt_of_lt_liminf_ereal hgt))
      exact not_lt.mpr (hJ J le_rfl).1.le (EReal.coe_lt_coe_iff.mp (hJ J le_rfl).2)
    exact EReal.coe_le_coe_iff.mp (hLiminf.trans (not_lt.mp hNotGe))
  exact eq_of_generalEllipticEnergy_le hcoeff haSymm hα_B hB_coerc hu hvWeak0 hE_le

private lemma extract_subseq_weak_and_l2 {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {numDof : ℕ → ℕ} {S : (ℓ : ℕ) → LagrangeFESpace (n + 1) (numDof ℓ)}
    {hLip : ∀ ℓ, (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hzero : ∀ ℓ, (S ℓ).VanishesOnFrontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {uSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {C₁ : ℝ} (hC₁ : ∀ ℓ, ‖(S ℓ).interpW1p hOmega (hLip ℓ) (uSeq ℓ)‖ ≤ C₁)
    (φ : ℕ → ℕ) :
    ∃ (ψ : ℕ → ℕ) (vWeak : TauCeti.W1p volume Omega 2),
      StrictMono ψ ∧ vWeak ∈ TauCeti.w1p0Submodule volume Omega 2 ∧
      Filter.Tendsto (fun j ↦ TauCeti.W1p.value
        ((S (φ (ψ j))).interpW1p hOmega (hLip (φ (ψ j))) (uSeq (φ (ψ j)))))
        Filter.atTop (𝓝 (TauCeti.W1p.value vWeak)) ∧
      Filter.Tendsto (fun j ↦ toWeakSpace ℝ (TauCeti.W1p volume Omega 2)
        ((S (φ (ψ j))).interpW1p hOmega (hLip (φ (ψ j))) (uSeq (φ (ψ j)))))
        Filter.atTop (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Omega 2) vWeak)) := by
  let uHat : ℕ → TauCeti.W1p volume Omega 2 := fun ℓ ↦ (S ℓ).interpW1p hOmega (hLip ℓ) (uSeq ℓ)
  have huHat0 : ∀ ℓ, uHat ℓ ∈ TauCeti.w1p0Submodule volume Omega 2 :=
    fun ℓ ↦ (S ℓ).interpW1p_mem_w1p0Submodule hOmega (hLip ℓ) (hzero ℓ) (uSeq ℓ)
  have hbdd_φ : Bornology.IsBounded (Set.range fun k ↦ uHat (φ k)) :=
    isBounded_iff_forall_norm_le.mpr ⟨C₁, by rintro _ ⟨k, rfl⟩; exact hC₁ (φ k)⟩
  have hWeakEx : ∃ (vWeak : TauCeti.W1p volume Omega 2) (ψ₁ : ℕ → ℕ), StrictMono ψ₁ ∧
      Filter.Tendsto (fun m ↦ toWeakSpace ℝ (TauCeti.W1p volume Omega 2) (uHat (φ (ψ₁ m))))
        Filter.atTop (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Omega 2) vWeak)) :=
    TauCeti.W1p.exists_subseq_tendsto_toWeakSpace (p := 2) (by norm_num) (by norm_num) hbdd_φ
  rcases hWeakEx with ⟨vWeak, ψ₁, hψ₁, hWeak1⟩
  have hwsc : TauCeti.IsWeakSeqClosed
      (TauCeti.w1p0Submodule volume Omega 2 : Set (TauCeti.W1p volume Omega 2)) :=
    (TauCeti.w1p0Submodule volume Omega 2).isClosed.isWeakSeqClosed_of_convex
      (TauCeti.w1p0Submodule volume Omega 2).convex
  have hvWeak0 : vWeak ∈ TauCeti.w1p0Submodule volume Omega 2 :=
    (TauCeti.isWeakSeqClosed_iff.mp hwsc) (fun m ↦ huHat0 (φ (ψ₁ m))) hWeak1
  let u0 (m : ℕ) : TauCeti.W1p0 volume Omega 2 := ⟨uHat (φ (ψ₁ m)), huHat0 (φ (ψ₁ m))⟩
  have hbdd0' : Bornology.IsBounded (Set.range u0) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨C₁, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact hC₁ (φ (ψ₁ m))
  have hComp : IsCompactOperator
      (TauCeti.W1p0.valueL (mu := volume) (Omega := Omega) (p := 2)) :=
    TauCeti.W1p0.isCompactOperator_valueL (by norm_num) hOmega
  have hSubKEx := hComp.image_subset_compact_of_bounded hbdd0'
  rcases hSubKEx with ⟨K, hK, hSubK⟩
  have hL2Ex := hK.tendsto_subseq fun m ↦ hSubK ⟨u0 m, mem_range_self m, rfl⟩
  rcases hL2Ex with ⟨hL2, -, ψ₂, hψ₂, hL2Tend₀⟩
  have hL2Tend : Filter.Tendsto (fun j ↦ TauCeti.W1p.value (uHat (φ (ψ₁ (ψ₂ j)))))
      Filter.atTop (𝓝 hL2) := by
    have heq : (fun j ↦ TauCeti.W1p.value (uHat (φ (ψ₁ (ψ₂ j))))) =
        fun j ↦ TauCeti.W1p0.valueL (u0 (ψ₂ j)) :=
      funext fun j ↦ (TauCeti.W1p0.valueL_apply (u0 (ψ₂ j))).symm
    rwa [heq]
  have hWeakSub := hWeak1.comp hψ₂.tendsto_atTop
  have hValEq := eq_lp_of_tendsto_toWeakSpace_and_value hWeakSub hL2Tend
  rw [← hValEq] at hL2Tend
  exact ⟨fun j ↦ ψ₁ (ψ₂ j), vWeak, hψ₁.comp hψ₂, hvWeak0, hL2Tend, hWeakSub⟩

private lemma extract_subseq_minimizer_generalElliptic {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {numDof : ℕ → ℕ} {S : (ℓ : ℕ) → LagrangeFESpace (n + 1) (numDof ℓ)}
    {hLip : ∀ ℓ, (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hzero : ∀ ℓ, (S ℓ).VanishesOnFrontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x) (c x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (haSymm : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), (a x).IsSymm)
    {α_B : ℝ} (hα_B : 0 < α_B)
    (hB_coerc : ∀ w ∈ TauCeti.w1p0Submodule volume Omega 2,
      α_B * ‖w‖ ^ 2 ≤ TauCeti.PDE.energyFormH1 a 0 c w w)
    {Bh : (ℓ : ℕ) → TauCeti.W1p volume Omega 2 →ₗ[ℝ] TauCeti.W1p volume Omega 2 →ₗ[ℝ] ℝ}
    {α_coerc : ℝ} (hCoerc : ∀ ℓ, IsDiscreteEllipticCoercive hOmega (S ℓ) (hLip ℓ) (Bh ℓ) α_coerc)
    (hDiag : HasEllipticQuadratureDiagConsistency hOmega S hLip a c Bh)
    {C_nodal : ℝ} (hNodal : ∀ ℓ, HasNodalL1ToL2Bound hOmega (S ℓ) (hLip ℓ) C_nodal)
    (hSupp : ∀ ℓ, NodalSupportFamily (S ℓ) Omega)
    {diamBound : ℕ → ℝ} (hDiam : ∀ ℓ i, Metric.diam ((hSupp ℓ).supp i) ≤ diamBound ℓ)
    (hDiamTend : Filter.Tendsto diamBound Filter.atTop (𝓝 0))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : ContinuousOn f (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {fLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hfLp : (fLp : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] f)
    {u : TauCeti.W1p0 volume Omega 2} (hu : TauCeti.PDE.IsWeakSolutionDirichlet a 0 c fLp u)
    {uRec uSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hRecTend : Filter.Tendsto
      (fun ℓ ↦ feGeneralEllipticDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) (Bh ℓ) f (uRec ℓ))
      Filter.atTop (𝓝 (generalEllipticEnergy a c fLp (u : TauCeti.W1p volume Omega 2))))
    (hEnergyLeRec : ∀ ℓ,
      feGeneralEllipticDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) (Bh ℓ) f (uSeq ℓ) ≤
        feGeneralEllipticDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) (Bh ℓ) f (uRec ℓ))
    {C₁ : ℝ} (hC₁ : ∀ ℓ, ‖(S ℓ).interpW1p hOmega (hLip ℓ) (uSeq ℓ)‖ ≤ C₁)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Filter.Tendsto (fun j ↦ TauCeti.W1p.value
        ((S (φ (ψ j))).interpW1p hOmega (hLip (φ (ψ j))) (uSeq (φ (ψ j)))))
        Filter.atTop (𝓝 (TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2))) ∧
      Filter.Tendsto (fun j ↦ toWeakSpace ℝ (TauCeti.W1p volume Omega 2)
        ((S (φ (ψ j))).interpW1p hOmega (hLip (φ (ψ j))) (uSeq (φ (ψ j)))))
        Filter.atTop (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Omega 2)
          (u : TauCeti.W1p volume Omega 2))) := by
  have hW := extract_subseq_weak_and_l2 hOmega hzero hC₁ φ
  rcases hW with ⟨ψ, vWeak, hψ, hvWeak0, hL2Val, hWeakSub⟩
  have hvEq : vWeak = (u : TauCeti.W1p volume Omega 2) :=
    extract_subseq_minimizer_generalElliptic_core hOmega hzero hcoeff haSymm hα_B hB_coerc
      hCoerc hDiag hNodal hSupp hDiam hDiamTend hf hfLp hu hRecTend hEnergyLeRec (hφ.comp hψ)
      hvWeak0 hL2Val
  rw [hvEq] at hL2Val hWeakSub
  exact ⟨ψ, hψ, hL2Val, hWeakSub⟩

/-- Convergence of discrete minimizers for general symmetric elliptic FE-Deep Ritz training
(Section 2.2, Remark `\label{gen_ell_conv}`). -/
theorem tendsto_feGeneralElliptic_minimizers {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {numDof : ℕ → ℕ} {S : (ℓ : ℕ) → LagrangeFESpace (n + 1) (numDof ℓ)}
    {hLip : ∀ ℓ, (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hzero : ∀ ℓ, (S ℓ).VanishesOnFrontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x) (c x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (haSymm : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), (a x).IsSymm)
    {α_B : ℝ} (hα_B : 0 < α_B)
    (hB_coerc : ∀ w ∈ TauCeti.w1p0Submodule volume Omega 2,
      α_B * ‖w‖ ^ 2 ≤ TauCeti.PDE.energyFormH1 a 0 c w w)
    {Bh : (ℓ : ℕ) → TauCeti.W1p volume Omega 2 →ₗ[ℝ] TauCeti.W1p volume Omega 2 →ₗ[ℝ] ℝ}
    {α_coerc : ℝ} (hCoerc : ∀ ℓ, IsDiscreteEllipticCoercive hOmega (S ℓ) (hLip ℓ) (Bh ℓ) α_coerc)
    (hDiag : HasEllipticQuadratureDiagConsistency hOmega S hLip a c Bh)
    {C_nodal : ℝ} (hNodal : ∀ ℓ, HasNodalL1ToL2Bound hOmega (S ℓ) (hLip ℓ) C_nodal)
    (hSupp : ∀ ℓ, NodalSupportFamily (S ℓ) Omega)
    {diamBound : ℕ → ℝ} (hDiam : ∀ ℓ i, Metric.diam ((hSupp ℓ).supp i) ≤ diamBound ℓ)
    (hDiamTend : Filter.Tendsto diamBound Filter.atTop (𝓝 0))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : ContinuousOn f (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {fLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hfLp : (fLp : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] f)
    {u : TauCeti.W1p0 volume Omega 2} (hu : TauCeti.PDE.IsWeakSolutionDirichlet a 0 c fLp u)
    {V_NN : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)) → ℝ)}
    {uRec : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (huRec_mem : ∀ ℓ, uRec ℓ ∈ V_NN ℓ)
    (huRec_H1 : Filter.Tendsto (fun ℓ ↦ (S ℓ).interpW1p hOmega (hLip ℓ) (uRec ℓ))
      Filter.atTop (𝓝 (u : TauCeti.W1p volume Omega 2)))
    {uSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (huMin : ∀ ℓ,
      IsFEGeneralEllipticDeepRitzMinimizer hOmega (S ℓ) (hLip ℓ) (Bh ℓ) f (V_NN ℓ) (uSeq ℓ)) :
    Filter.Tendsto
        (fun ℓ ↦ TauCeti.W1p.value ((S ℓ).interpW1p hOmega (hLip ℓ) (uSeq ℓ)))
        Filter.atTop (𝓝 (TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2))) ∧
      Filter.Tendsto
        (fun ℓ ↦ toWeakSpace ℝ (TauCeti.W1p volume Omega 2)
          ((S ℓ).interpW1p hOmega (hLip ℓ) (uSeq ℓ)))
        Filter.atTop (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Omega 2)
          (u : TauCeti.W1p volume Omega 2))) ∧
      Filter.Tendsto
        (fun ℓ ↦ feGeneralEllipticDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) (Bh ℓ) f (uSeq ℓ))
        Filter.atTop (𝓝 (generalEllipticEnergy a c fLp (u : TauCeti.W1p volume Omega 2))) := by
  have hnonneg : ∀ w ∈ TauCeti.w1p0Submodule volume Omega 2,
      0 ≤ TauCeti.PDE.energyFormH1 a 0 c w w :=
    fun w hw ↦ (mul_nonneg hα_B.le (sq_nonneg ‖w‖)).trans (hB_coerc w hw)
  have hRecTend := tendsto_feGeneralEllipticEnergy_of_tendsto_interpW1p hOmega hcoeff hDiag
    hNodal hSupp hDiam hDiamTend hf hfLp huRec_H1
  have hMRecEx := exists_norm_le_of_tendsto hRecTend
  rcases hMRecEx with ⟨M_rec, hM_rec⟩
  have hEnergyLeRec : ∀ ℓ,
      feGeneralEllipticDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) (Bh ℓ) f (uSeq ℓ) ≤
        feGeneralEllipticDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) (Bh ℓ) f (uRec ℓ) :=
    fun ℓ ↦ ((isFEGeneralEllipticDeepRitzMinimizer_iff hOmega (S ℓ) (hLip ℓ) (Bh ℓ) f
      (V_NN ℓ) (uSeq ℓ)).mp (huMin ℓ)).2 (huRec_mem ℓ)
  have hEnergyBound : ∀ ℓ,
      feGeneralEllipticDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) (Bh ℓ) f (uSeq ℓ) ≤ M_rec :=
    fun ℓ ↦ (hEnergyLeRec ℓ).trans ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hM_rec ℓ))
  have hMF0Ex := hOmega.isCompact_closure.exists_bound_of_continuousOn hf
  rcases hMF0Ex with ⟨M_f0, hM_f0⟩
  have hdof : ∀ ℓ i, (S ℓ).dofNode i ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    fun ℓ i ↦ (hSupp ℓ).supp_subset i ((hSupp ℓ).dof_mem i)
  have hC1Ex := prop_equicoercivity_of_feGeneralEllipticEnergy hOmega hCoerc hNodal hdof
    (le_max_right M_f0 0)
    (fun x hx ↦ (Real.norm_eq_abs (f x) ▸ hM_f0 x hx).trans (le_max_left _ _)) hEnergyBound
  rcases hC1Ex with ⟨C₁, _, hC₁⟩
  have hSub : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Filter.Tendsto (fun j ↦ TauCeti.W1p.value
        ((S (φ (ψ j))).interpW1p hOmega (hLip (φ (ψ j))) (uSeq (φ (ψ j)))))
        Filter.atTop (𝓝 (TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2))) ∧
      Filter.Tendsto (fun j ↦ toWeakSpace ℝ (TauCeti.W1p volume Omega 2)
        ((S (φ (ψ j))).interpW1p hOmega (hLip (φ (ψ j))) (uSeq (φ (ψ j)))))
        Filter.atTop (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Omega 2)
          (u : TauCeti.W1p volume Omega 2))) :=
    fun φ hφ ↦ extract_subseq_minimizer_generalElliptic hOmega hzero hcoeff haSymm hα_B hB_coerc
      hCoerc hDiag hNodal hSupp hDiam hDiamTend hf hfLp hu hRecTend hEnergyLeRec hC₁ φ hφ
  have hFullL2 := tendsto_of_subseq_subseq
      (x := fun ℓ ↦ TauCeti.W1p.value ((S ℓ).interpW1p hOmega (hLip ℓ) (uSeq ℓ)))
      (a := TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2)) fun φ hφ ↦ by
    have hPair := hSub φ hφ
    exact ⟨hPair.choose, hPair.choose_spec.1, hPair.choose_spec.2.1⟩
  have hFullWeak := tendsto_of_subseq_subseq
      (x := fun ℓ ↦ toWeakSpace ℝ (TauCeti.W1p volume Omega 2)
        ((S ℓ).interpW1p hOmega (hLip ℓ) (uSeq ℓ)))
      (a := toWeakSpace ℝ (TauCeti.W1p volume Omega 2) (u : TauCeti.W1p volume Omega 2))
      fun φ hφ ↦ by
    have hPair := hSub φ hφ
    exact ⟨hPair.choose, hPair.choose_spec.1, hPair.choose_spec.2.2⟩
  refine ⟨hFullL2, hFullWeak, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hFullLiminf := feGeneralElliptic_liminf_ineq hOmega hzero hcoeff haSymm hnonneg hCoerc
    hDiag hNodal hSupp hDiam hDiamTend hf hfLp u.2 (vSeq := uSeq) hFullL2
  have hLowEv := (eventually_lt_of_lt_liminf_ereal
    ((EReal.coe_lt_coe_iff.mpr (sub_lt_self _ (half_pos hε))).trans_le hFullLiminf)).mono
      fun _ h ↦ EReal.coe_lt_coe_iff.mp h
  have hUpEv := (hRecTend.eventually (Iio_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))).mono
    fun ℓ h ↦ (hEnergyLeRec ℓ).trans_lt h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hLowEv.and hUpEv)
  refine ⟨N, fun ℓ hℓ ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [(hN ℓ hℓ).1], by linarith [(hN ℓ hℓ).2]⟩

private lemma exists_poincare_coercivity_exactForm {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {lam Lam gamma : ℝ}
    (haEll : TauCeti.PDE.UniformlyEllipticOn
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (haMeas : AEStronglyMeasurable a
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hcMeas : AEStronglyMeasurable c
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hcBound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖c x‖ ≤ gamma)
    (hcNonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), 0 ≤ c x) :
    ∃ α_B : ℝ, 0 < α_B ∧ ∀ w ∈ TauCeti.w1p0Submodule volume Omega 2,
      α_B * ‖w‖ ^ 2 ≤ TauCeti.PDE.energyFormH1 a 0 c w w := by
  obtain ⟨R, _, hball⟩ := hOmega.subset_ball_lt 0 0
  have hbBound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ‖(0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x‖ ≤ 0 :=
    fun _ _ ↦ by rw [Pi.zero_apply, norm_zero]
  have hsmall : (0 : ℝ) * (2 * R) < lam := by rw [zero_mul]; exact haEll.pos
  exact ⟨(lam ^ 2 - 0 ^ 2 * (2 * R) ^ 2) / (2 * lam * ((2 * R) ^ 2 + 1)),
    TauCeti.PDE.energyFormH1_poincare_constant_pos le_rfl (by linarith) hsmall,
    fun _ hw ↦ TauCeti.PDE.UniformlyEllipticOn.mul_norm_sq_le_energyFormH1_self_of_subset_ball
      haEll haMeas aestronglyMeasurable_const hcMeas hbBound hcBound hcNonneg hball hw⟩

private lemma isDiscreteEllipticCoercive_energyFormH1LM {n numDof : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (S : LagrangeFESpace (n + 1) numDof)
    (hLip : S.HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hzero : S.VanishesOnFrontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x) (c x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {α_B : ℝ} (hα_pos : 0 < α_B)
    (hB_coerc : ∀ w ∈ TauCeti.w1p0Submodule volume Omega 2,
      α_B * ‖w‖ ^ 2 ≤ TauCeti.PDE.energyFormH1 a 0 c w w) :
    IsDiscreteEllipticCoercive hOmega S hLip (energyFormH1LM hcoeff) α_B :=
  (isDiscreteEllipticCoercive_iff hOmega S hLip (energyFormH1LM hcoeff) α_B).mpr
    ⟨hα_pos, fun v hv ↦ by
      have hv0 : v ∈ (TauCeti.w1p0Submodule volume Omega 2).toSubmodule := by
        rw [LagrangeFESpace.spaceW1p_def] at hv
        refine Submodule.span_le.mpr ?_ hv
        rintro _ ⟨i, rfl⟩
        exact S.basisW1p_mem_w1p0Submodule hOmega hLip hzero i
      rw [energyFormH1LM_apply]; exact hB_coerc v hv0⟩

/-- Specialized discrete-minimizer convergence for exact integration `Bh \ell = energyFormH1LM`
(Remark `\label{gen_ell_conv}`, lines 1341–1342). -/
theorem tendsto_feGeneralElliptic_minimizers_exactForm {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {numDof : ℕ → ℕ} {S : (ℓ : ℕ) → LagrangeFESpace (n + 1) (numDof ℓ)}
    {hLip : ∀ ℓ, (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hzero : ∀ ℓ, (S ℓ).VanishesOnFrontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {lam Lam gamma : ℝ}
    (haEll : TauCeti.PDE.UniformlyEllipticOn
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (haMeas : AEStronglyMeasurable a
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (haSymm : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), (a x).IsSymm)
    (hcMeas : AEStronglyMeasurable c
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hcBound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖c x‖ ≤ gamma)
    (hcNonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), 0 ≤ c x)
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x) (c x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {C_nodal : ℝ} (hNodal : ∀ ℓ, HasNodalL1ToL2Bound hOmega (S ℓ) (hLip ℓ) C_nodal)
    (hSupp : ∀ ℓ, NodalSupportFamily (S ℓ) Omega)
    {diamBound : ℕ → ℝ} (hDiam : ∀ ℓ i, Metric.diam ((hSupp ℓ).supp i) ≤ diamBound ℓ)
    (hDiamTend : Filter.Tendsto diamBound Filter.atTop (𝓝 0))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : ContinuousOn f (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {fLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hfLp : (fLp : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] f)
    {u : TauCeti.W1p0 volume Omega 2} (hu : TauCeti.PDE.IsWeakSolutionDirichlet a 0 c fLp u)
    {V_NN : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)) → ℝ)}
    {uRec : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (huRec_mem : ∀ ℓ, uRec ℓ ∈ V_NN ℓ)
    (huRec_H1 : Filter.Tendsto (fun ℓ ↦ (S ℓ).interpW1p hOmega (hLip ℓ) (uRec ℓ))
      Filter.atTop (𝓝 (u : TauCeti.W1p volume Omega 2)))
    {uSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (huMin : ∀ ℓ, IsFEGeneralEllipticDeepRitzMinimizer hOmega (S ℓ) (hLip ℓ)
      (energyFormH1LM hcoeff) f (V_NN ℓ) (uSeq ℓ)) :
    Filter.Tendsto
        (fun ℓ ↦ TauCeti.W1p.value ((S ℓ).interpW1p hOmega (hLip ℓ) (uSeq ℓ)))
        Filter.atTop (𝓝 (TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2))) ∧
      Filter.Tendsto
        (fun ℓ ↦ toWeakSpace ℝ (TauCeti.W1p volume Omega 2)
          ((S ℓ).interpW1p hOmega (hLip ℓ) (uSeq ℓ)))
        Filter.atTop (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Omega 2)
          (u : TauCeti.W1p volume Omega 2))) ∧
      Filter.Tendsto
        (fun ℓ ↦ feGeneralEllipticDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) (energyFormH1LM hcoeff) f
          (uSeq ℓ))
        Filter.atTop (𝓝 (generalEllipticEnergy a c fLp (u : TauCeti.W1p volume Omega 2))) := by
  have h1 := @exists_poincare_coercivity_exactForm n Omega hOmega a c lam Lam gamma haEll haMeas
    hcMeas hcBound hcNonneg
  rcases h1 with ⟨α_B, hα_pos, hB_coerc⟩
  let Bh : (ℓ : ℕ) → TauCeti.W1p volume Omega 2 →ₗ[ℝ] TauCeti.W1p volume Omega 2 →ₗ[ℝ] ℝ :=
    fun _ ↦ energyFormH1LM hcoeff
  have hCoerc : ∀ ℓ, IsDiscreteEllipticCoercive hOmega (S ℓ) (hLip ℓ) (Bh ℓ) α_B :=
    fun ℓ ↦ isDiscreteEllipticCoercive_energyFormH1LM hOmega (S ℓ) (hLip ℓ) (hzero ℓ) hcoeff
      hα_pos hB_coerc
  have hDiag : HasEllipticQuadratureDiagConsistency hOmega S hLip a c Bh :=
    hasEllipticQuadratureDiagConsistency_energyFormH1LM hOmega S hLip hcoeff
  exact tendsto_feGeneralElliptic_minimizers hOmega hzero (a := a) (c := c) hcoeff haSymm
    hα_pos hB_coerc (Bh := Bh) hCoerc hDiag hNodal hSupp hDiam hDiamTend hf hfLp hu
    huRec_mem huRec_H1 huMin

end GeneralEllipticConvergence

end Papers.arxiv_2409_08362
