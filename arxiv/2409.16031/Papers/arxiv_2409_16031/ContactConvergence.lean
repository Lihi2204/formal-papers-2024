module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Bartman-Szwarc, Anna Ochal, Mircea
   Sofonea, Domingo A. Tarzia, "A new penalty method for elliptic quasivariational
   inequalities", arXiv:2409.16031v1, https://arxiv.org/abs/2409.16031v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16031.ContactSetup
public import Papers.arxiv_2409_16031.PenaltyMethod

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Contact Problem Convergence and Repaired Theorem 6 (`arxiv-2409.16031`, §4)

Formalization of Theorem 6 (`\label{t5}`, `main.tex:949-1036`) in Bartman-Szwarc–Ochal–Sofonea–
Tarzia (*A new penalty method for elliptic quasivariational inequalities*, `arXiv:2409.16031`):

1. Bridge operators and functionals (`\eqref{b1}`–`\eqref{b4}`): `contactOpA`, `contactPhi`,
   `contactRhs`, coercivity/Lipschitz bounds (`isLipschitzDualOp_contactOpA`,
   `isAdmissibleOperator_contactOpA`), sharp Lipschitz estimate `abs_contactPhi_sub_le`
   (`(eLpNorm F_b 2 σ₃).toReal * d₀`, repairing the `d₀²` factor in `main.tex:1007`), convexity and
   lower semicontinuity `isConvexLsc_contactPhi` under `IsNonnegFrictionBound`, problem equivalences
   `isSolPc_iff_isSolP` and `isSolPcn_iff_isSolQ`, and penalty compatibility
   `isPenaltyCompatK_contactK` via countable dense `ℚ_{≤ 0}` and continuity of `clarkeDirDeriv`.
2. Repaired Theorem 6 (`theorem_6_repaired` and `theorem_6_repaired_without_sm`): under
   `IsNonnegFrictionBound Ω Γ₃ F_b`, `\mathcal{P}^c` has a unique solution `u`, each
   `\mathcal{P}^c_n` has a solution `u_n`, and `u_n → u` both in `ContactSpace` (`H¹`) and in
   `strainNorm` (`V`), even without the smallness hypothesis `(sm)`.

The concrete unit-disk counterexample (`theorem_6_literal_counterexample`) and repaired
non-vacuity witness (`exists_section_4_nonvacuity_witness`) are in `ContactCounterexample.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16031

open Bornology Filter Function MeasureTheory Metric Set TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal

section BridgeHelpers

variable {d : ℕ}

private lemma integrable_inner_of_memLp {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure α} {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ ∧
      ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have hprod : (fun x ↦ ‖f x‖ * ‖g x‖) =ᵐ[μ] fun x ↦ ⟪hf.norm.toLp _ x, hg.norm.toLp _ x⟫_ℝ := by
    filter_upwards [hf.norm.coeFn_toLp, hg.norm.coeFn_toLp] with x hx hy
    rw [hx, hy, Real.inner_apply]
  refine ⟨(L2.integrable_inner (hf.norm.toLp _) (hg.norm.toLp _)).congr hprod.symm |>.mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ (Real.norm_eq_abs _).symm ▸ abs_real_inner_le_norm _ _), ?_⟩
  rw [integral_congr_ae hprod, ← L2.inner_def]
  exact (real_inner_le_norm _ _).trans_eq (by
    rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm _ hf.aestronglyMeasurable,
      eLpNorm_norm _ hg.aestronglyMeasurable])

private lemma abs_integral_inner_le_eLpNorm {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure α} {f g : α → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, ⟪f x, g x⟫_ℝ ∂μ| ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have h := integrable_inner_of_memLp hf hg
  have hnorm := (integral_mono_ae h.1.norm ((integrable_inner_of_memLp hf.norm hg.norm).1.congr
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [Real.inner_apply, mul_comm]))
    (Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm (f x) (g x))).trans h.2
  exact (abs_integral_le_integral_abs.trans_eq
    (integral_congr_ae (Eventually.of_forall fun _ ↦ (Real.norm_eq_abs _).symm))).trans hnorm

private lemma traceVecEval_add_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (ξ η : TraceSpace Ω Γ) :
    traceVecEval (ξ + η) =ᵐ[(euclideanSurfaceMeasure ↑Ω).restrict Γ]
      fun x ↦ traceVecEval ξ x + traceVecEval η x :=
  (ae_all_iff.mpr fun i ↦ (Lp.coeFn_add (ξ i) (η i)).mono fun _ h ↦ h).mono fun _ h ↦ PiLp.ext h

private lemma traceVecEval_smul_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (c : ℝ) (ξ : TraceSpace Ω Γ) :
    traceVecEval (c • ξ) =ᵐ[(euclideanSurfaceMeasure ↑Ω).restrict Γ]
      fun x ↦ c • traceVecEval ξ x :=
  (ae_all_iff.mpr fun i ↦ (Lp.coeFn_smul c (ξ i)).mono fun _ h ↦ h).mono fun _ h ↦ PiLp.ext h

private lemma traceVecEval_sub_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (ξ η : TraceSpace Ω Γ) :
    traceVecEval (ξ - η) =ᵐ[(euclideanSurfaceMeasure ↑Ω).restrict Γ]
      fun x ↦ traceVecEval ξ x - traceVecEval η x :=
  (ae_all_iff.mpr fun i ↦ (Lp.coeFn_sub (ξ i) (η i)).mono fun _ h ↦ h).mono fun _ h ↦ PiLp.ext h

private lemma eLpNorm_strainEval_toReal {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : SobolevH1Vec Ω) :
    (eLpNorm (strainEval u) 2 (volume.restrict ↑Ω)).toReal = ‖sobolevSymmStrainL u‖ := by
  have hu := memLp_strainEval u
  have hsq : (eLpNorm (strainEval u) 2 (volume.restrict ↑Ω)).toReal ^ 2 =
      ‖sobolevSymmStrainL u‖ ^ 2 := by
    calc (eLpNorm (strainEval u) 2 (volume.restrict ↑Ω)).toReal ^ 2
        = ‖hu.toLp (strainEval u)‖ ^ 2 := by rw [Lp.norm_toLp]
      _ = ∫ x in ↑Ω, ‖hu.toLp (strainEval u) x‖ ^ 2 := (Lp.integral_norm_sq_eq_norm_sq _).symm
      _ = ∫ x in ↑Ω, ⟪strainEval u x, strainEval u x⟫_ℝ := integral_congr_ae
          (hu.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx, real_inner_self_eq_norm_sq])
      _ = ‖sobolevSymmStrainL u‖ ^ 2 := by
          rw [integral_inner_strainEval_eq, real_inner_self_eq_norm_sq]
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
    (le_of_sq_le_sq hsq.ge ENNReal.toReal_nonneg)

private lemma eLpNorm_traceVecEval_toReal {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (ξ : TraceSpace Ω Γ) :
    (eLpNorm (traceVecEval ξ) 2 ((euclideanSurfaceMeasure ↑Ω).restrict Γ)).toReal = ‖ξ‖ := by
  have hξ := memLp_traceVecEval ξ
  have hsq : (eLpNorm (traceVecEval ξ) 2 ((euclideanSurfaceMeasure ↑Ω).restrict Γ)).toReal ^ 2 =
      ‖ξ‖ ^ 2 := by
    calc (eLpNorm (traceVecEval ξ) 2 ((euclideanSurfaceMeasure ↑Ω).restrict Γ)).toReal ^ 2
        = ‖hξ.toLp (traceVecEval ξ)‖ ^ 2 := by rw [Lp.norm_toLp]
      _ = ∫ x in Γ, ‖hξ.toLp (traceVecEval ξ) x‖ ^ 2 ∂euclideanSurfaceMeasure ↑Ω :=
          (Lp.integral_norm_sq_eq_norm_sq _).symm
      _ = ∫ x in Γ, ∑ i : Fin d, ‖ξ i x‖ ^ 2 ∂euclideanSurfaceMeasure ↑Ω := integral_congr_ae
          (hξ.coeFn_toLp.mono fun x hx ↦ by
            dsimp only; rw [hx, EuclideanSpace.norm_sq_eq]; rfl)
      _ = ∑ i : Fin d, ∫ x in Γ, ‖ξ i x‖ ^ 2 ∂euclideanSurfaceMeasure ↑Ω :=
          integral_finsetSum Finset.univ fun i _ ↦ (Lp.memLp (ξ i)).norm.integrable_sq
      _ = ‖ξ‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          exact Finset.sum_congr rfl fun i _ ↦ Lp.integral_norm_sq_eq_norm_sq (ξ i)
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
    (le_of_sq_le_sq hsq.ge ENNReal.toReal_nonneg)

private lemma strainNorm_le_norm {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))} (u : ContactSpace hd hΩ Γ₁) : strainNorm u ≤ ‖u‖ := by
  refine le_of_sq_le_sq ((pow_le_pow_left₀ (strainNorm_nonneg u)
    (norm_sobolevSymmStrainL_le_norm_sobolevGradL (u : SobolevH1Vec Ω)) 2).trans ?_)
    (norm_nonneg u)
  rw [← Submodule.norm_coe u, norm_sobolevH1Vec_sq_eq]
  linarith [sq_nonneg ‖sobolevH1VecValueL (u : SobolevH1Vec Ω)‖]

private lemma memLp_elasticOp_entry {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Lℱ mℱ : ℝ}
    {ℱ : EuclideanSpace ℝ (Fin d) → SymmTensor d → SymmTensor d}
    (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ) (u : SobolevH1Vec Ω) (i j : Fin d) :
    MemLp (fun x ↦ (ℱ x (strainEval u x) :
      PiLp 2 (fun _ : Fin d ↦ EuclideanSpace ℝ (Fin d))) i j) 2 (volume.restrict ↑Ω) :=
  let hmem := memLp_elasticOp_strainEval hℱ u
  hmem.mono (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ EuclideanSpace ℝ (Fin d)) i).comp
      continuous_subtype_val)).comp_aestronglyMeasurable hmem.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      exact ((PiLp.norm_apply_le ((ℱ x (strainEval u x) :
        PiLp 2 (fun _ : Fin d ↦ EuclideanSpace ℝ (Fin d))) i) j).trans
        (PiLp.norm_apply_le _ i)).trans_eq (Submodule.norm_coe _))

private def elasticTensorLp {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Lℱ mℱ : ℝ}
    {ℱ : EuclideanSpace ℝ (Fin d) → SymmTensor d → SymmTensor d}
    (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ) (u : SobolevH1Vec Ω) :
    PiLp 2 (fun _ : Fin d ↦ PiLp 2 (fun _ : Fin d ↦
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ (memLp_elasticOp_entry hℱ u i j).toLp _

private lemma inner_elasticTensorLp_eq {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Lℱ mℱ : ℝ}
    {ℱ : EuclideanSpace ℝ (Fin d) → SymmTensor d → SymmTensor d}
    (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ) (u v : SobolevH1Vec Ω) :
    ⟪elasticTensorLp hℱ u, sobolevSymmStrainL v⟫_ℝ =
      ∫ x in ↑Ω, ⟪ℱ x (strainEval u x), strainEval v x⟫_ℝ := by
  have hint : ∀ i j : Fin d, Integrable (fun x ↦
      ⟪(ℱ x (strainEval u x) : PiLp 2 (fun _ : Fin d ↦ EuclideanSpace ℝ (Fin d))) i j,
        (strainEval v x : PiLp 2 (fun _ : Fin d ↦ EuclideanSpace ℝ (Fin d))) i j⟫_ℝ)
      (volume.restrict ↑Ω) := fun i j ↦
    (L2.integrable_inner ((memLp_elasticOp_entry hℱ u i j).toLp _)
      (sobolevSymmStrainL v i j)).congr ((memLp_elasticOp_entry hℱ u i j).coeFn_toLp.mono
        fun _ hx ↦ by dsimp only; rw [hx, strainEval_apply])
  have hrow : ∀ i : Fin d, ⟪elasticTensorLp hℱ u i, sobolevSymmStrainL v i⟫_ℝ =
      ∫ x in ↑Ω, ∑ j : Fin d,
        ⟪(ℱ x (strainEval u x) : PiLp 2 (fun _ : Fin d ↦ EuclideanSpace ℝ (Fin d))) i j,
          (strainEval v x : PiLp 2 (fun _ : Fin d ↦ EuclideanSpace ℝ (Fin d))) i j⟫_ℝ := fun i ↦ by
    rw [PiLp.inner_apply, integral_finsetSum Finset.univ fun j _ ↦ hint i j]
    exact Finset.sum_congr rfl fun j _ ↦ (L2.inner_def _ _).trans <| integral_congr_ae <|
      (memLp_elasticOp_entry hℱ u i j).coeFn_toLp.mono fun _ hx ↦ by
        dsimp only [elasticTensorLp, WithLp.ofLp_toLp]; rw [hx, strainEval_apply]
  rw [PiLp.inner_apply]; simp_rw [hrow]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    hint i j]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    simp only [Submodule.coe_inner, PiLp.inner_apply])

private lemma memLp_vec_coord {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → EuclideanSpace ℝ (Fin d)} (hf : MemLp f 2 μ) (i : Fin d) :
    MemLp (fun x ↦ f x i) 2 μ :=
  hf.mono ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact PiLp.norm_apply_le (f x) i)

private def vecFieldLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → EuclideanSpace ℝ (Fin d)} (hf : MemLp f 2 μ) : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 μ) :=
  WithLp.toLp 2 fun i ↦ (memLp_vec_coord hf i).toLp _

private lemma inner_vecFieldLp_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → EuclideanSpace ℝ (Fin d)} (hf : MemLp f 2 μ)
    (ξ : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 μ)) :
    ⟪vecFieldLp hf, ξ⟫_ℝ = ∫ x, ⟪f x, WithLp.toLp 2 (fun i ↦ ξ i x)⟫_ℝ ∂μ := by
  have hint : ∀ i : Fin d, Integrable (fun x ↦ ⟪f x i, ξ i x⟫_ℝ) μ := fun i ↦
    (L2.integrable_inner ((memLp_vec_coord hf i).toLp _) (ξ i)).congr
      ((memLp_vec_coord hf i).coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx])
  have hterm : ∀ i : Fin d, ⟪vecFieldLp hf i, ξ i⟫_ℝ = ∫ x, ⟪f x i, ξ i x⟫_ℝ ∂μ := fun i ↦
    (L2.inner_def _ _).trans <| integral_congr_ae <| (memLp_vec_coord hf i).coeFn_toLp.mono
      fun _ hx ↦ by dsimp only [vecFieldLp, WithLp.ofLp_toLp]; rw [hx]
  rw [PiLp.inner_apply]; simp_rw [hterm, ← integral_finsetSum Finset.univ fun i _ ↦ hint i]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp only [PiLp.inner_apply])

end BridgeHelpers

section ContactBridge

variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)
local notation "σ∂" => euclideanSurfaceMeasure

/-! ### 1. Bridge Operators, Functionals, and Problem Equivalences (`\eqref{b1}`–`\eqref{e2c}`) -/

section OpA

/-- Elasticity operator `A : V → V^*` (`\eqref{b1}`, `main.tex:966`):
`⟨Au, v⟩ = ∫_Ω ℱ(x, ε(u)(x)) · ε(v)(x) dx`. -/
def contactOpA (hd : 0 < d) {Ω : Opens Euc} (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc))
    (Γ₁ : Set Euc) {Lℱ mℱ : ℝ} {ℱ : Euc → SymmTensor d → SymmTensor d}
    (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ) (u : ContactSpace hd hΩ Γ₁) :
    StrongDual ℝ (ContactSpace hd hΩ Γ₁) :=
  ((innerSL ℝ (elasticTensorLp hℱ (u : SobolevH1Vec Ω))).comp sobolevSymmStrainL).comp
    (mixedDirichletSubmodule hd hΩ Γ₁).subtypeL

@[simp, grind =] theorem contactOpA_apply (hd : 0 < d) {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) (Γ₁ : Set Euc) {Lℱ mℱ : ℝ}
    {ℱ : Euc → SymmTensor d → SymmTensor d} (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ)
    (u v : ContactSpace hd hΩ Γ₁) :
    contactOpA hd hΩ Γ₁ hℱ u v =
      ∫ x in ↑Ω, ⟪ℱ x (strainEval (u : SobolevH1Vec Ω) x),
        strainEval (v : SobolevH1Vec Ω) x⟫_ℝ :=
  inner_elasticTensorLp_eq hℱ (u : SobolevH1Vec Ω) (v : SobolevH1Vec Ω)

private lemma abs_integral_elasticDiff_le {Ω : Opens Euc} {Lℱ mℱ : ℝ}
    {ℱ : Euc → SymmTensor d → SymmTensor d} (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ)
    (u₁ u₂ v : SobolevH1Vec Ω) :
    |∫ x in ↑Ω, ⟪ℱ x (strainEval u₁ x) - ℱ x (strainEval u₂ x), strainEval v x⟫_ℝ| ≤
      Lℱ * ‖sobolevSymmStrainL (u₁ - u₂)‖ * ‖sobolevSymmStrainL v‖ := by
  obtain ⟨hLℱ, _, hℱLip, _, _, _⟩ := isAdmissibleElasticityOp_iff.1 hℱ
  have hf_mem := (memLp_elasticOp_strainEval hℱ u₁).sub (memLp_elasticOp_strainEval hℱ u₂)
  have hcs := (abs_integral_inner_le_eLpNorm hf_mem (memLp_strainEval v)).trans_eq
    (congrArg _ (eLpNorm_strainEval_toReal v))
  have hdiff_mem : MemLp (fun x ↦ Lℱ * ‖strainEval (u₁ - u₂) x‖) 2 (volume.restrict ↑Ω) :=
    (memLp_strainEval (u₁ - u₂)).norm.const_mul Lℱ
  have hmono := eLpNorm_mono_ae hf_mem.aestronglyMeasurable (p := 2) (μ := volume.restrict ↑Ω)
    (g := fun x ↦ Lℱ * ‖strainEval (u₁ - u₂) x‖) <| by
    filter_upwards [hℱLip, strainEval_sub_ae u₁ u₂] with x hxLip hxSub
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hLℱ.le (norm_nonneg _)), hxSub]; exact hxLip _ _
  have hsm := congrArg ENNReal.toReal (eLpNorm_const_smul Lℱ
    (fun x ↦ ‖strainEval (u₁ - u₂) x‖) (p := 2) (μ := volume.restrict ↑Ω))
  rw [show (Lℱ • fun x ↦ ‖strainEval (u₁ - u₂) x‖) = fun x ↦ Lℱ * ‖strainEval (u₁ - u₂) x‖
      from rfl, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_nonneg hLℱ.le, eLpNorm_norm _ (memLp_strainEval _).aestronglyMeasurable,
    eLpNorm_strainEval_toReal] at hsm
  exact hcs.trans (mul_le_mul_of_nonneg_right
    ((ENNReal.toReal_mono hdiff_mem.eLpNorm_lt_top.ne hmono).trans_eq hsm) (norm_nonneg _))

/-- `contactOpA` is `Lℱ`-Lipschitz continuous (`\eqref{A1}`, `main.tex:1003`). -/
theorem isLipschitzDualOp_contactOpA (hd : 0 < d) {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) (Γ₁ : Set Euc) {Lℱ mℱ : ℝ}
    {ℱ : Euc → SymmTensor d → SymmTensor d} (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ) :
    IsLipschitzDualOp (X := ContactSpace hd hΩ Γ₁) Lℱ (contactOpA hd hΩ Γ₁ hℱ) := by
  obtain ⟨hLℱ, _, _, _, _, _⟩ := isAdmissibleElasticityOp_iff.1 hℱ
  refine isLipschitzDualOp_iff.2 ⟨hLℱ, fun u₁ u₂ ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hLℱ.le (norm_nonneg _)) fun v ↦ ?_⟩
  have hdiff : contactOpA hd hΩ Γ₁ hℱ u₁ v - contactOpA hd hΩ Γ₁ hℱ u₂ v =
      ∫ x in ↑Ω, ⟪ℱ x (strainEval (u₁ : SobolevH1Vec Ω) x) -
          ℱ x (strainEval (u₂ : SobolevH1Vec Ω) x), strainEval (v : SobolevH1Vec Ω) x⟫_ℝ :=
    ((congrArg₂ (· - ·) (contactOpA_apply hd hΩ Γ₁ hℱ u₁ v)
        (contactOpA_apply hd hΩ Γ₁ hℱ u₂ v)).trans (integral_sub (integrable_elasticPairing hℱ _ _)
        (integrable_elasticPairing hℱ _ _)).symm).trans
      (integral_congr_ae (Eventually.of_forall fun _ ↦ (inner_sub_left _ _ _).symm))
  have hle := abs_integral_elasticDiff_le hℱ (u₁ : SobolevH1Vec Ω) (u₂ : SobolevH1Vec Ω)
    (v : SobolevH1Vec Ω)
  rw [show (u₁ : SobolevH1Vec Ω) - (u₂ : SobolevH1Vec Ω) =
    ((u₁ - u₂ : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) from rfl] at hle
  exact ((congrArg norm hdiff).trans (Real.norm_eq_abs _)).le.trans (hle.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (strainNorm_le_norm (u₁ - u₂)) hLℱ.le)
      (strainNorm_le_norm v) (strainNorm_nonneg v) (mul_nonneg hLℱ.le (norm_nonneg _))))

private lemma integral_elasticDiff_ge {Ω : Opens Euc} {Lℱ mℱ : ℝ}
    {ℱ : Euc → SymmTensor d → SymmTensor d} (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ)
    (u₁ u₂ : SobolevH1Vec Ω) :
    mℱ * ‖sobolevSymmStrainL (u₁ - u₂)‖ ^ 2 ≤
      ∫ x in ↑Ω, ⟪ℱ x (strainEval u₁ x) - ℱ x (strainEval u₂ x),
        strainEval u₁ x - strainEval u₂ x⟫_ℝ := by
  obtain ⟨_, _, _, hℱMon, _, _⟩ := isAdmissibleElasticityOp_iff.1 hℱ
  have hstrain_sq : ∫ x in ↑Ω, ‖strainEval u₁ x - strainEval u₂ x‖ ^ 2 =
      ‖sobolevSymmStrainL (u₁ - u₂)‖ ^ 2 :=
    (integral_congr_ae (by filter_upwards [strainEval_sub_ae u₁ u₂] with x hx
                           rw [hx, real_inner_self_eq_norm_sq])).trans
      ((integral_inner_strainEval_eq _ _).trans (real_inner_self_eq_norm_sq _))
  have hmono := integral_mono_ae (((memLp_strainEval u₁).sub
      (memLp_strainEval u₂)).norm.integrable_sq.const_mul mℱ)
    (((integrable_elasticPairing hℱ u₁ (u₁ - u₂)).sub
      (integrable_elasticPairing hℱ u₂ (u₁ - u₂))).congr (by
        filter_upwards [strainEval_sub_ae u₁ u₂] with x hx; rw [Pi.sub_apply, hx, inner_sub_left]))
    (hℱMon.mono fun _ hx ↦ hx _ _)
  exact (congrArg (mℱ * ·) hstrain_sq).symm.trans_le ((integral_const_mul mℱ _).symm.trans_le hmono)

/-- `contactOpA` is `(mℱ * CK)`-strongly monotone with respect to the `ContactSpace` norm when
`CK * ‖v‖^2 ≤ strainNorm v^2`. -/
theorem isStronglyMonotoneDualOp_contactOpA (hd : 0 < d) {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) (Γ₁ : Set Euc) {Lℱ mℱ CK : ℝ}
    {ℱ : Euc → SymmTensor d → SymmTensor d} (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ)
    (hkorn : ∀ v : ContactSpace hd hΩ Γ₁, CK * ‖v‖ ^ 2 ≤ strainNorm v ^ 2) :
    Variational.IsStronglyMonotoneDualOp (Y := ContactSpace hd hΩ Γ₁) (mℱ * CK)
      (contactOpA hd hΩ Γ₁ hℱ) := by
  obtain ⟨_, hmℱ, _, _, _, _⟩ := isAdmissibleElasticityOp_iff.1 hℱ
  refine Variational.isStronglyMonotoneDualOp_iff.2 fun u₁ u₂ ↦ ?_
  have hsub_lhs : (fun x ↦
      ⟪ℱ x (strainEval (u₁ : SobolevH1Vec Ω) x),
          strainEval ((u₁ - u₂ : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x⟫_ℝ -
      ⟪ℱ x (strainEval (u₂ : SobolevH1Vec Ω) x),
          strainEval ((u₁ - u₂ : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x⟫_ℝ) =ᵐ[
      volume.restrict ↑Ω] fun x ↦
      ⟪ℱ x (strainEval (u₁ : SobolevH1Vec Ω) x) - ℱ x (strainEval (u₂ : SobolevH1Vec Ω) x),
        strainEval (u₁ : SobolevH1Vec Ω) x - strainEval (u₂ : SobolevH1Vec Ω) x⟫_ℝ := by
    filter_upwards [strainEval_sub_ae (u₁ : SobolevH1Vec Ω) (u₂ : SobolevH1Vec Ω)] with x hx
    change ⟪ℱ x _, strainEval ((u₁ : SobolevH1Vec Ω) - (u₂ : SobolevH1Vec Ω)) x⟫_ℝ -
      ⟪ℱ x _, strainEval ((u₁ : SobolevH1Vec Ω) - (u₂ : SobolevH1Vec Ω)) x⟫_ℝ = _
    rw [hx, inner_sub_left]
  have hdiff : (contactOpA hd hΩ Γ₁ hℱ u₁ - contactOpA hd hΩ Γ₁ hℱ u₂) (u₁ - u₂) =
      ∫ x in ↑Ω, ⟪ℱ x (strainEval (u₁ : SobolevH1Vec Ω) x) -
          ℱ x (strainEval (u₂ : SobolevH1Vec Ω) x),
        strainEval (u₁ : SobolevH1Vec Ω) x - strainEval (u₂ : SobolevH1Vec Ω) x⟫_ℝ :=
    ((congrArg₂ (· - ·) (contactOpA_apply hd hΩ Γ₁ hℱ u₁ (u₁ - u₂))
        (contactOpA_apply hd hΩ Γ₁ hℱ u₂ (u₁ - u₂))).trans
      (integral_sub (integrable_elasticPairing hℱ _ _)
        (integrable_elasticPairing hℱ _ _)).symm).trans (integral_congr_ae hsub_lhs)
  have hmono := integral_elasticDiff_ge hℱ (u₁ : SobolevH1Vec Ω) (u₂ : SobolevH1Vec Ω)
  rw [show (u₁ : SobolevH1Vec Ω) - (u₂ : SobolevH1Vec Ω) =
    ((u₁ - u₂ : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) from rfl] at hmono
  calc (mℱ * CK) * ‖u₁ - u₂‖ ^ 2 = mℱ * (CK * ‖u₁ - u₂‖ ^ 2) := by ring
    _ ≤ mℱ * strainNorm (u₁ - u₂) ^ 2 := mul_le_mul_of_nonneg_left (hkorn (u₁ - u₂)) hmℱ.le
    _ ≤ _ := hmono.trans_eq hdiff.symm

/-- `contactOpA` satisfies `(A)` (`IsAdmissibleOperator (mℱ * CK)`). -/
theorem isAdmissibleOperator_contactOpA (hd : 0 < d) {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) (Γ₁ : Set Euc) {Lℱ mℱ CK : ℝ}
    {ℱ : Euc → SymmTensor d → SymmTensor d} (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ)
    (hCK : 0 < CK) (hkorn : ∀ v : ContactSpace hd hΩ Γ₁, CK * ‖v‖ ^ 2 ≤ strainNorm v ^ 2) :
    IsAdmissibleOperator (X := ContactSpace hd hΩ Γ₁) (mℱ * CK) (contactOpA hd hΩ Γ₁ hℱ) :=
  let hmA : 0 < mℱ * CK := mul_pos (isAdmissibleElasticityOp_iff.1 hℱ).2.1 hCK
  isAdmissibleOperator_iff.2 ⟨stronglyMonotone_and_lipschitz_isPseudomonotone hmA
    (isStronglyMonotoneDualOp_contactOpA hd hΩ Γ₁ hℱ hkorn)
    (isLipschitzDualOp_contactOpA hd hΩ Γ₁ hℱ), hmA,
    isStronglyMonotoneDualOp_contactOpA hd hΩ Γ₁ hℱ hkorn⟩

end OpA

section PhiAndRhs

/-- Friction functional `φ : V → ℝ` (`\eqref{b2}`, `main.tex:968`):
`φ(v) = ∫_{Γ₃} F_b(x) ‖v_τ(x)‖ da`. -/
def contactPhi (hd : 0 < d) {Ω : Opens Euc} (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc))
    (Γ₁ Γ₃ : Set Euc) (ν : Euc → Euc) (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν)
    (hν_meas : Measurable ν) (F_b : Euc → ℝ) (v : ContactSpace hd hΩ Γ₁) : ℝ :=
  ∫ x in Γ₃, F_b x *
    ‖traceVecEval (tangentialCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ v)) x‖ ∂σ∂ ↑Ω

theorem contactPhi_def (hd : 0 < d) {Ω : Opens Euc} (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc))
    (Γ₁ Γ₃ : Set Euc) (ν : Euc → Euc) (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν)
    (hν_meas : Measurable ν) (F_b : Euc → ℝ) (v : ContactSpace hd hΩ Γ₁) :
    contactPhi hd hΩ Γ₁ Γ₃ ν hν hν_meas F_b v =
      ∫ x in Γ₃, F_b x *
        ‖traceVecEval (tangentialCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ v)) x‖
        ∂σ∂ ↑Ω := by rfl

@[simp, grind =] theorem contactPhi_apply (hd : 0 < d) {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) (Γ₁ Γ₃ : Set Euc) (ν : Euc → Euc)
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν)
    {F_b : Euc → ℝ} (v : ContactSpace hd hΩ Γ₁) :
    contactPhi hd hΩ Γ₁ Γ₃ ν hν hν_meas F_b v =
      ∫ x in Γ₃, F_b x *
        ‖traceVecEval (tangentialCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ v)) x‖
        ∂σ∂ ↑Ω := by rfl

private lemma integrable_mul_norm_traceVecEval {Ω : Opens Euc} {Γ : Set Euc} {F_b : Euc → ℝ}
    (hFb : MemLp F_b 2 ((σ∂ ↑Ω).restrict Γ)) (ξ : TraceSpace Ω Γ) :
    Integrable (fun x ↦ F_b x * ‖traceVecEval ξ x‖) ((σ∂ ↑Ω).restrict Γ) :=
  (integrable_inner_of_memLp hFb (memLp_traceVecEval ξ).norm).1.congr
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [Real.inner_apply])

private lemma integrable_abs_mul_norm_traceVecEval {Ω : Opens Euc} {Γ : Set Euc}
    {F_b : Euc → ℝ} (hFb : MemLp F_b 2 ((σ∂ ↑Ω).restrict Γ)) (ξ : TraceSpace Ω Γ) :
    Integrable (fun x ↦ |F_b x| * ‖traceVecEval ξ x‖) ((σ∂ ↑Ω).restrict Γ) ∧
      ∫ x in Γ, |F_b x| * ‖traceVecEval ξ x‖ ∂σ∂ ↑Ω ≤
        (eLpNorm F_b 2 ((σ∂ ↑Ω).restrict Γ)).toReal * ‖ξ‖ :=
  let hcs := integrable_inner_of_memLp hFb.norm (memLp_traceVecEval ξ).norm
  ⟨hcs.1.congr (Eventually.of_forall fun _ ↦ by
    dsimp only; rw [Real.inner_apply, Real.norm_eq_abs]),
   (integral_congr_ae (Eventually.of_forall fun x ↦ by
     change |F_b x| * ‖traceVecEval ξ x‖ = ‖‖F_b x‖‖ * ‖‖traceVecEval ξ x‖‖
     simp only [Real.norm_eq_abs, abs_abs,
       abs_of_nonneg (norm_nonneg (traceVecEval ξ x))])).trans_le (hcs.2.trans_eq (by
     rw [eLpNorm_norm _ hFb.aestronglyMeasurable,
       eLpNorm_norm _ (memLp_traceVecEval ξ).aestronglyMeasurable,
       eLpNorm_traceVecEval_toReal]))⟩

private lemma abs_integral_friction_sub_le {Ω : Opens Euc} {Γ₃ : Set Euc} {ν : Euc → Euc}
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν)
    {F_b : Euc → ℝ} (hFb : MemLp F_b 2 ((σ∂ ↑Ω).restrict Γ₃)) (ξ₁ ξ₂ : TraceSpace Ω Γ₃) :
    |(∫ x in Γ₃, F_b x * ‖traceVecEval (tangentialCompL Γ₃ ν hν hν_meas ξ₁) x‖ ∂σ∂ ↑Ω) -
      (∫ x in Γ₃, F_b x * ‖traceVecEval (tangentialCompL Γ₃ ν hν hν_meas ξ₂) x‖ ∂σ∂ ↑Ω)| ≤
      (eLpNorm F_b 2 ((σ∂ ↑Ω).restrict Γ₃)).toReal * ‖ξ₁ - ξ₂‖ := by
  let T := tangentialCompL Γ₃ ν hν hν_meas
  have hcs := integrable_abs_mul_norm_traceVecEval hFb (ξ₁ - ξ₂)
  have hmono := integral_mono_ae ((integrable_mul_norm_traceVecEval hFb (T ξ₁)).sub
      (integrable_mul_norm_traceVecEval hFb (T ξ₂))).norm hcs.1 <| by
    filter_upwards [traceVecEval_sub_ae (T ξ₁) (T ξ₂),
      norm_traceVecEval_tangentialCompL_ae_le Γ₃ hν hν_meas (ξ₁ - ξ₂)] with x hsub htan
    dsimp only [Pi.sub_apply]
    rw [← mul_sub, Real.norm_eq_abs, abs_mul]
    have hrev : |‖traceVecEval (T ξ₁) x‖ - ‖traceVecEval (T ξ₂) x‖| ≤
        ‖traceVecEval (T (ξ₁ - ξ₂)) x‖ := by
      rw [T.map_sub ξ₁ ξ₂, hsub]; exact abs_norm_sub_norm_le _ _
    exact mul_le_mul_of_nonneg_left (hrev.trans htan) (abs_nonneg _)
  have hsub_int := congrArg abs (integral_sub (integrable_mul_norm_traceVecEval hFb (T ξ₁))
    (integrable_mul_norm_traceVecEval hFb (T ξ₂))).symm
  exact hsub_int.trans_le <| (abs_integral_le_integral_abs.trans_eq (integral_congr_ae
    (Eventually.of_forall fun _ ↦ (Real.norm_eq_abs _).symm))).trans (hmono.trans hcs.2)

theorem abs_contactPhi_sub_le_norm_trace (hd : 0 < d) {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) (Γ₁ Γ₃ : Set Euc) (ν : Euc → Euc)
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν) {F_b : Euc → ℝ}
    (hFb : MemLp F_b 2 ((σ∂ ↑Ω).restrict Γ₃)) (u v : ContactSpace hd hΩ Γ₁) :
    |contactPhi hd hΩ Γ₁ Γ₃ ν hν hν_meas F_b u - contactPhi hd hΩ Γ₁ Γ₃ ν hν hν_meas F_b v| ≤
      (eLpNorm F_b 2 ((σ∂ ↑Ω).restrict Γ₃)).toReal * ‖contactTraceL hd hΩ Γ₁ Γ₃ (u - v)‖ :=
  ((congrArg abs (congrArg₂ (· - ·) (contactPhi_apply hd hΩ Γ₁ Γ₃ ν hν hν_meas u)
    (contactPhi_apply hd hΩ Γ₁ Γ₃ ν hν hν_meas v))).trans_le (abs_integral_friction_sub_le
      hν hν_meas hFb (contactTraceL hd hΩ Γ₁ Γ₃ u) (contactTraceL hd hΩ Γ₁ Γ₃ v))).trans_eq
    (congrArg _ (congrArg norm ((contactTraceL hd hΩ Γ₁ Γ₃).map_sub u v).symm))

/-- Sharp Lipschitz estimate for `contactPhi` (`(eLpNorm F_b 2 σ₃).toReal * d₀` with first-power
`d₀`, repairing the `d₀² ‖F_b‖` expression in `main.tex:1007`). -/
theorem abs_contactPhi_sub_le (hd : 0 < d) {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) (Γ₁ Γ₃ : Set Euc) (ν : Euc → Euc)
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν)
    {F_b : Euc → ℝ} (hFb : MemLp F_b 2 ((σ∂ ↑Ω).restrict Γ₃)) {d₀ : ℝ} (hd₀ : 0 ≤ d₀)
    (htr : ∀ w : ContactSpace hd hΩ Γ₁,
      ‖vecFrontierTraceEuclidL hd hΩ (w : SobolevH1Vec Ω)‖ ≤ d₀ * strainNorm w)
    (u v : ContactSpace hd hΩ Γ₁) :
    |contactPhi hd hΩ Γ₁ Γ₃ ν hν hν_meas F_b u - contactPhi hd hΩ Γ₁ Γ₃ ν hν hν_meas F_b v| ≤
      (eLpNorm F_b 2 ((σ∂ ↑Ω).restrict Γ₃)).toReal * d₀ * strainNorm (u - v) ∧
      |contactPhi hd hΩ Γ₁ Γ₃ ν hν hν_meas F_b u - contactPhi hd hΩ Γ₁ Γ₃ ν hν hν_meas F_b v| ≤
        (eLpNorm F_b 2 ((σ∂ ↑Ω).restrict Γ₃)).toReal * d₀ * ‖u - v‖ := by
  have h1 := ((abs_contactPhi_sub_le_norm_trace hd hΩ Γ₁ Γ₃ ν hν hν_meas hFb u v).trans
    (mul_le_mul_of_nonneg_left (norm_contactTraceL_le_strain hd htr (u - v))
      ENNReal.toReal_nonneg)).trans_eq (mul_assoc _ _ _).symm
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_left (strainNorm_le_norm (u - v))
    (mul_nonneg ENNReal.toReal_nonneg hd₀))⟩

/-- `contactPhi` satisfies `(φ1)` (`IsBoundedBallLipschitz`) with sharp constant
`(eLpNorm F_b 2 σ₃).toReal * d₀ + 1`. -/
theorem isBoundedBallLipschitz_contactPhi (hd : 0 < d) {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) (Γ₁ Γ₃ : Set Euc) (ν : Euc → Euc)
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν) {F_b : Euc → ℝ}
    (hFb : MemLp F_b 2 ((σ∂ ↑Ω).restrict Γ₃)) {d₀ : ℝ} (hd₀ : 0 ≤ d₀)
    (htr : ∀ w : ContactSpace hd hΩ Γ₁,
      ‖vecFrontierTraceEuclidL hd hΩ (w : SobolevH1Vec Ω)‖ ≤ d₀ * strainNorm w) :
    IsBoundedBallLipschitz (contactPhi hd hΩ Γ₁ Γ₃ ν hν hν_meas F_b) :=
  isBoundedBallLipschitz_iff.2 fun _ _ ↦
    ⟨(eLpNorm F_b 2 ((σ∂ ↑Ω).restrict Γ₃)).toReal * d₀ + 1, by positivity, fun u v _ _ ↦
      (abs_contactPhi_sub_le hd hΩ Γ₁ Γ₃ ν hν hν_meas hFb hd₀ htr u v).2.trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))⟩

private lemma abs_contactPhi_sub_le_frontier_norm (hd : 0 < d) {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) (Γ₁ Γ₃ : Set Euc) (ν : Euc → Euc)
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν) {F_b : Euc → ℝ}
    (hFb : MemLp F_b 2 ((σ∂ ↑Ω).restrict Γ₃)) (u v : ContactSpace hd hΩ Γ₁) :
    |contactPhi hd hΩ Γ₁ Γ₃ ν hν hν_meas F_b u - contactPhi hd hΩ Γ₁ Γ₃ ν hν hν_meas F_b v| ≤
      ((eLpNorm F_b 2 ((σ∂ ↑Ω).restrict Γ₃)).toReal *
        ‖vecFrontierTraceEuclidL hd hΩ‖ + 1) * ‖u - v‖ :=
  have htr : ‖contactTraceL hd hΩ Γ₁ Γ₃ (u - v)‖ ≤ ‖vecFrontierTraceEuclidL hd hΩ‖ * ‖u - v‖ :=
    (norm_vecPartialBoundaryTraceL_le hd hΩ Γ₃
      ((u - v : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω)).trans
      (((vecFrontierTraceEuclidL hd hΩ).le_opNorm _).trans_eq (congrArg _ (Submodule.norm_coe _)))
  (((abs_contactPhi_sub_le_norm_trace hd hΩ Γ₁ Γ₃ ν hν hν_meas hFb u v).trans
    (mul_le_mul_of_nonneg_left htr ENNReal.toReal_nonneg)).trans_eq (mul_assoc _ _ _).symm).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- Unconditional `(φ1)` property for `contactPhi` without assuming an external trace constant `d₀`.
-/
theorem isBoundedBallLipschitz_contactPhi_of_memLp (hd : 0 < d) {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) (Γ₁ Γ₃ : Set Euc) (ν : Euc → Euc)
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν) {F_b : Euc → ℝ}
    (hFb : MemLp F_b 2 ((σ∂ ↑Ω).restrict Γ₃)) :
    IsBoundedBallLipschitz (contactPhi hd hΩ Γ₁ Γ₃ ν hν hν_meas F_b) :=
  isBoundedBallLipschitz_iff.2 fun _ _ ↦ ⟨_, by positivity,
    fun u v _ _ ↦ abs_contactPhi_sub_le_frontier_norm hd hΩ Γ₁ Γ₃ ν hν hν_meas hFb u v⟩

private lemma integral_friction_convex_le {Ω : Opens Euc} {Γ₃ : Set Euc} {ν : Euc → Euc}
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν)
    {F_b : Euc → ℝ} (hFb : MemLp F_b 2 ((σ∂ ↑Ω).restrict Γ₃))
    (hFb_nn : IsNonnegFrictionBound Ω Γ₃ F_b) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ξ₁ ξ₂ : TraceSpace Ω Γ₃) :
    ∫ x in Γ₃, F_b x * ‖traceVecEval (tangentialCompL Γ₃ ν hν hν_meas (a • ξ₁ + b • ξ₂)) x‖
      ∂σ∂ ↑Ω ≤
      a * (∫ x in Γ₃, F_b x * ‖traceVecEval (tangentialCompL Γ₃ ν hν hν_meas ξ₁) x‖ ∂σ∂ ↑Ω) +
      b * (∫ x in Γ₃, F_b x * ‖traceVecEval (tangentialCompL Γ₃ ν hν hν_meas ξ₂) x‖ ∂σ∂ ↑Ω) := by
  let T := tangentialCompL Γ₃ ν hν hν_meas
  have hmap : T (a • ξ₁ + b • ξ₂) = a • T ξ₁ + b • T ξ₂ :=
    (T.map_add _ _).trans (congrArg₂ (· + ·) (T.map_smul a ξ₁) (T.map_smul b ξ₂))
  have hpt : ∀ᵐ x ∂((σ∂ ↑Ω).restrict Γ₃), F_b x * ‖traceVecEval (T (a • ξ₁ + b • ξ₂)) x‖ ≤
      a * (F_b x * ‖traceVecEval (T ξ₁) x‖) + b * (F_b x * ‖traceVecEval (T ξ₂) x‖) := by
    filter_upwards [isNonnegFrictionBound_iff.1 hFb_nn, traceVecEval_add_ae (a • T ξ₁) (b • T ξ₂),
      traceVecEval_smul_ae a (T ξ₁), traceVecEval_smul_ae b (T ξ₂)] with x hxFb hadd ha_eq hb_eq
    have htri : ‖traceVecEval (T (a • ξ₁ + b • ξ₂)) x‖ ≤
        a * ‖traceVecEval (T ξ₁) x‖ + b * ‖traceVecEval (T ξ₂) x‖ := by
      rw [hmap, hadd, ha_eq, hb_eq]
      exact (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    exact (mul_le_mul_of_nonneg_left htri hxFb).trans_eq (by ring)
  exact (integral_mono_ae (integrable_mul_norm_traceVecEval hFb _)
    (((integrable_mul_norm_traceVecEval hFb (T ξ₁)).const_mul a).add
      ((integrable_mul_norm_traceVecEval hFb (T ξ₂)).const_mul b)) hpt).trans_eq
    ((integral_add ((integrable_mul_norm_traceVecEval hFb (T ξ₁)).const_mul a)
      ((integrable_mul_norm_traceVecEval hFb (T ξ₂)).const_mul b)).trans
      (congrArg₂ (· + ·) (integral_const_mul a _) (integral_const_mul b _)))

/-- `contactPhi` satisfies `(φ)` (`IsConvexLsc`) whenever `IsNonnegFrictionBound Ω Γ₃ F_b`. -/
theorem isConvexLsc_contactPhi (hd : 0 < d) {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) (Γ₁ Γ₃ : Set Euc) (ν : Euc → Euc)
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν) {F_b : Euc → ℝ}
    (hFb : MemLp F_b 2 ((σ∂ ↑Ω).restrict Γ₃)) (hFb_nn : IsNonnegFrictionBound Ω Γ₃ F_b) :
    IsConvexLsc (contactPhi hd hΩ Γ₁ Γ₃ ν hν hν_meas F_b) := by
  have hcont : Continuous (contactPhi hd hΩ Γ₁ Γ₃ ν hν hν_meas F_b) := by
    let K := (eLpNorm F_b 2 ((σ∂ ↑Ω).restrict Γ₃)).toReal * ‖vecFrontierTraceEuclidL hd hΩ‖ + 1
    have hK : 0 < K := by positivity
    refine Metric.continuous_iff.2 fun u ε hε ↦ ⟨ε / K, div_pos hε hK, fun v hv ↦ ?_⟩
    rw [Real.dist_eq]; rw [dist_eq_norm] at hv
    exact (abs_contactPhi_sub_le_frontier_norm hd hΩ Γ₁ Γ₃ ν hν hν_meas hFb v u).trans_lt
      ((mul_lt_mul_of_pos_left hv hK).trans_eq (mul_div_cancel₀ _ hK.ne'))
  refine isConvexLsc_iff.2 ⟨⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩, hcont.lowerSemicontinuous⟩
  have hlin := congrArg (fun ξ ↦ ∫ x in Γ₃, F_b x *
    ‖traceVecEval (tangentialCompL Γ₃ ν hν hν_meas ξ) x‖ ∂σ∂ ↑Ω)
    (((contactTraceL hd hΩ Γ₁ Γ₃).map_add (a • u) (b • v)).trans (congrArg₂ (· + ·)
      ((contactTraceL hd hΩ Γ₁ Γ₃).map_smul a u) ((contactTraceL hd hΩ Γ₁ Γ₃).map_smul b v)))
  exact (((contactPhi_apply hd hΩ Γ₁ Γ₃ ν hν hν_meas (F_b := F_b) (a • u + b • v)).trans
    hlin).trans_le (integral_friction_convex_le hν hν_meas hFb hFb_nn ha hb
      (contactTraceL hd hΩ Γ₁ Γ₃ u) (contactTraceL hd hΩ Γ₁ Γ₃ v))).trans_eq (congrArg₂ (· + ·)
    (congrArg (a * ·) (contactPhi_apply hd hΩ Γ₁ Γ₃ ν hν hν_meas (F_b := F_b) u).symm)
    (congrArg (b * ·) (contactPhi_apply hd hΩ Γ₁ Γ₃ ν hν hν_meas (F_b := F_b) v).symm))

/-- Linear load functional `f ∈ V^*` (`\eqref{b4}`, `main.tex:971-972`):
`⟨f, v⟩ = ∫_Ω f₀ · v dx + ∫_{Γ₂} f₂ · γ_₂ v da`. -/
def contactRhs (hd : 0 < d) {Ω : Opens Euc} (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc))
    (Γ₁ Γ₂ : Set Euc) {f₀ f₂ : Euc → Euc}
    (hf₀ : MemLp f₀ 2 (volume.restrict ↑Ω)) (hf₂ : MemLp f₂ 2 ((σ∂ ↑Ω).restrict Γ₂)) :
    StrongDual ℝ (ContactSpace hd hΩ Γ₁) :=
  ((innerSL ℝ (vecFieldLp hf₀)).comp sobolevH1VecValueL).comp
      (mixedDirichletSubmodule hd hΩ Γ₁).subtypeL +
    (innerSL ℝ (vecFieldLp hf₂)).comp (contactTraceL hd hΩ Γ₁ Γ₂)

@[simp, grind =] theorem contactRhs_apply (hd : 0 < d) {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) (Γ₁ Γ₂ : Set Euc) {f₀ f₂ : Euc → Euc}
    (hf₀ : MemLp f₀ 2 (volume.restrict ↑Ω)) (hf₂ : MemLp f₂ 2 ((σ∂ ↑Ω).restrict Γ₂))
    (v : ContactSpace hd hΩ Γ₁) :
    contactRhs hd hΩ Γ₁ Γ₂ hf₀ hf₂ v =
      (∫ x in ↑Ω, ⟪f₀ x, valueVecEval (v : SobolevH1Vec Ω) x⟫_ℝ) +
        ∫ x in Γ₂, ⟪f₂ x, traceVecEval (contactTraceL hd hΩ Γ₁ Γ₂ v) x⟫_ℝ ∂σ∂ ↑Ω :=
  congrArg₂ (· + ·) (inner_vecFieldLp_eq hf₀ _) (inner_vecFieldLp_eq hf₂ _)

end PhiAndRhs

section EquivalencesAndCompat

private lemma integral_elastic_sub_eq {hd : 0 < d} {Ω : Opens Euc}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)} {Γ₁ : Set Euc}
    {ℱ : Euc → SymmTensor d → SymmTensor d} (u v : ContactSpace hd hΩ Γ₁) :
    (∫ x in ↑Ω, ⟪ℱ x (strainEval (u : SobolevH1Vec Ω) x),
        strainEval ((v - u : ContactSpace hd hΩ Γ₁) : SobolevH1Vec Ω) x⟫_ℝ) =
      ∫ x in ↑Ω, ⟪ℱ x (strainEval (u : SobolevH1Vec Ω) x),
        strainEval (v : SobolevH1Vec Ω) x - strainEval (u : SobolevH1Vec Ω) x⟫_ℝ :=
  integral_congr_ae <| by
    filter_upwards [strainEval_sub_ae (v : SobolevH1Vec Ω) (u : SobolevH1Vec Ω)] with x hx
    change ⟪ℱ x _, strainEval ((v : SobolevH1Vec Ω) - (u : SobolevH1Vec Ω)) x⟫_ℝ = _; rw [hx]

private lemma clarkeDirDeriv_j_int_sub_eq {hd : 0 < d} {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) {Γ₁ Γ₃ : Set Euc} {ν : Euc → Euc}
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν)
    {c₀ν c₁ν dν : ℝ} {jν : Euc → ℝ → ℝ} (hjν : IsAdmissibleNormalPotential Ω Γ₃ c₀ν c₁ν dν jν)
    (u v : ContactSpace hd hΩ Γ₁) :
    TauCeti.clarkeDirDeriv (j_int Ω Γ₃ ν hν hν_meas jν)
        (contactTraceL hd hΩ Γ₁ Γ₃ u)
        (contactTraceL hd hΩ Γ₁ Γ₃ v - contactTraceL hd hΩ Γ₁ Γ₃ u) =
      ∫ x in Γ₃, TauCeti.clarkeDirDeriv (jν x)
        (normalCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ u) x)
        (normalCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ v) x -
          normalCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ u) x) ∂σ∂ ↑Ω := by
  have hsub : (normalCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ (v - u)) : Euc → ℝ) =ᵐ[
      (σ∂ ↑Ω).restrict Γ₃] fun x ↦
      normalCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ v) x -
        normalCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ u) x := by
    rw [congrArg (normalCompL Γ₃ ν hν hν_meas) ((contactTraceL hd hΩ Γ₁ Γ₃).map_sub v u),
      (normalCompL Γ₃ ν hν hν_meas).map_sub _ _]
    exact Lp.coeFn_sub _ _
  exact ((congrArg (TauCeti.clarkeDirDeriv (j_int Ω Γ₃ ν hν hν_meas jν)
      (contactTraceL hd hΩ Γ₁ Γ₃ u)) ((contactTraceL hd hΩ Γ₁ Γ₃).map_sub v u).symm).trans
    (clarkeDirDeriv_j_int_contactTraceL hd hΩ hν hν_meas hjν u (v - u))).trans
    (integral_congr_ae (hsub.mono fun _ hx ↦ by dsimp only at hx ⊢; exact congrArg _ hx))

private lemma contactPhi_sub_eq_integral {hd : 0 < d} {Ω : Opens Euc}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)} {Γ₁ Γ₃ : Set Euc} {ν : Euc → Euc}
    (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν)
    {F_b : Euc → ℝ} (hFb : MemLp F_b 2 ((σ∂ ↑Ω).restrict Γ₃)) (u v : ContactSpace hd hΩ Γ₁) :
    (∫ x in Γ₃, F_b x *
      (‖traceVecEval (tangentialCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ v)) x‖ -
       ‖traceVecEval (tangentialCompL Γ₃ ν hν hν_meas (contactTraceL hd hΩ Γ₁ Γ₃ u)) x‖)
      ∂σ∂ ↑Ω) =
      contactPhi hd hΩ Γ₁ Γ₃ ν hν hν_meas F_b v - contactPhi hd hΩ Γ₁ Γ₃ ν hν hν_meas F_b u :=
  (integral_congr_ae (Eventually.of_forall fun _ ↦ mul_sub _ _ _)).trans
    ((integral_sub (integrable_friction_tangential hd hν hν_meas hFb v)
      (integrable_friction_tangential hd hν hν_meas hFb u)).trans (congrArg₂ (· - ·)
      (contactPhi_apply hd hΩ Γ₁ Γ₃ ν hν hν_meas v).symm
      (contactPhi_apply hd hΩ Γ₁ Γ₃ ν hν hν_meas u).symm))

/-- Equivalence `\eqref{e1c}` (`main.tex:982-987`) between `IsSolPc` and abstract `IsSolP`. -/
theorem isSolPc_iff_isSolP {hd : 0 < d} {Ω : Opens Euc}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)} {Γ₁ Γ₂ Γ₃ : Set Euc}
    {ν : Euc → Euc} {hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν} {hν_meas : Measurable ν}
    {Lℱ mℱ : ℝ} {ℱ : Euc → SymmTensor d → SymmTensor d}
    (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ)
    {F_b : Euc → ℝ} {f₀ f₂ : Euc → Euc} (hFb : MemLp F_b 2 ((σ∂ ↑Ω).restrict Γ₃))
    (hf₀ : MemLp f₀ 2 (volume.restrict ↑Ω)) (hf₂ : MemLp f₂ 2 ((σ∂ ↑Ω).restrict Γ₂))
    {u : ContactSpace hd hΩ Γ₁} :
    IsSolPc hd hΩ Γ₁ Γ₂ Γ₃ ν hν hν_meas ℱ F_b f₀ f₂ u ↔
      IsSolP (contactK hd hΩ Γ₁ Γ₃ ν hν hν_meas) (contactOpA hd hΩ Γ₁ hℱ)
        (contactPhi hd hΩ Γ₁ Γ₃ ν hν hν_meas F_b) (contactRhs hd hΩ Γ₁ Γ₂ hf₀ hf₂) u := by
  refine (isSolPc_iff (hd := hd) (hΩ := hΩ) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (Γ₃ := Γ₃) (hν := hν)
    (hν_meas := hν_meas) (ℱ := ℱ) (F_b := F_b) (f₀ := f₀) (f₂ := f₂) (u := u)).trans
    ((and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ iff_of_eq (congrArg₂ (· ≤ ·)
      (contactRhs_apply hd hΩ Γ₁ Γ₂ hf₀ hf₂ (v - u)).symm ((congrArg₂ (· + ·)
        ((contactOpA_apply hd hΩ Γ₁ hℱ u (v - u)).trans (integral_elastic_sub_eq u v)).symm
        (contactPhi_sub_eq_integral hν hν_meas hFb u v)).trans (add_sub_assoc _ _ _).symm))).trans
    (isSolP_def (contactK hd hΩ Γ₁ Γ₃ ν hν hν_meas) (contactOpA hd hΩ Γ₁ hℱ)
      (contactPhi hd hΩ Γ₁ Γ₃ ν hν hν_meas F_b) (contactRhs hd hΩ Γ₁ Γ₂ hf₀ hf₂) u).symm)

/-- Equivalence `\eqref{e2c}` (`main.tex:988-995`) between `IsSolPcn` and abstract `IsSolQ`. -/
theorem isSolPcn_iff_isSolQ {hd : 0 < d} {Ω : Opens Euc}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)} {Γ₁ Γ₂ Γ₃ : Set Euc}
    {ν : Euc → Euc} {hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν} {hν_meas : Measurable ν}
    {Lℱ mℱ : ℝ} {ℱ : Euc → SymmTensor d → SymmTensor d}
    (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ)
    {F_b : Euc → ℝ} {f₀ f₂ : Euc → Euc} (hFb : MemLp F_b 2 ((σ∂ ↑Ω).restrict Γ₃))
    (hf₀ : MemLp f₀ 2 (volume.restrict ↑Ω)) (hf₂ : MemLp f₂ 2 ((σ∂ ↑Ω).restrict Γ₂))
    {c₀ν c₁ν dν : ℝ} {jν : Euc → ℝ → ℝ} (hjν : IsAdmissibleNormalPotential Ω Γ₃ c₀ν c₁ν dν jν)
    {lam : ℝ} {u : ContactSpace hd hΩ Γ₁} :
    IsSolPcn hd hΩ Γ₁ Γ₂ Γ₃ ν hν hν_meas ℱ F_b f₀ f₂ jν lam u ↔
      IsSolQ (contactOpA hd hΩ Γ₁ hℱ) (contactPhi hd hΩ Γ₁ Γ₃ ν hν hν_meas F_b)
        (j_int Ω Γ₃ ν hν hν_meas jν) (contactTraceL hd hΩ Γ₁ Γ₃) lam
        (contactRhs hd hΩ Γ₁ Γ₂ hf₀ hf₂) u := by
  refine (isSolPcn_iff (hd := hd) (hΩ := hΩ) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (Γ₃ := Γ₃) (hν := hν)
    (hν_meas := hν_meas) (ℱ := ℱ) (F_b := F_b) (f₀ := f₀) (f₂ := f₂) (jν := jν) (lam := lam)
    (u := u)).trans ((forall_congr' fun v ↦ ?_).trans
    (isSolQ_def (contactOpA hd hΩ Γ₁ hℱ) (contactPhi hd hΩ Γ₁ Γ₃ ν hν hν_meas F_b)
      (j_int Ω Γ₃ ν hν hν_meas jν) (contactTraceL hd hΩ Γ₁ Γ₃) lam
      (contactRhs hd hΩ Γ₁ Γ₂ hf₀ hf₂) u).symm)
  exact iff_of_eq (congrArg₂ (· ≤ ·) (contactRhs_apply hd hΩ Γ₁ Γ₂ hf₀ hf₂ (v - u)).symm
    (congrArg₂ (· + ·) ((congrArg₂ (· + ·)
      ((contactOpA_apply hd hΩ Γ₁ hℱ u (v - u)).trans (integral_elastic_sub_eq u v)).symm
      (contactPhi_sub_eq_integral hν hν_meas hFb u v)).trans (add_sub_assoc _ _ _).symm)
      (congrArg (lam⁻¹ * ·) (clarkeDirDeriv_j_int_sub_eq hΩ hν hν_meas hjν u v).symm)))

private lemma clarkeDirDeriv_eq_zero_ae_of_le_const {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) {Γ₃ : Set Euc}
    {c₀ν c₁ν dν : ℝ} {jν : Euc → ℝ → ℝ} (hjν : IsAdmissibleNormalPotential Ω Γ₃ c₀ν c₁ν dν jν)
    (hj1n : IsNormalPotentialNegCone Ω Γ₃ jν) {g_u g_v : Lp ℝ 2 ((σ∂ ↑Ω).restrict Γ₃)} {q : ℝ}
    (hq : q ≤ 0) (hgv : (g_v : Euc → ℝ) =ᵐ[(σ∂ ↑Ω).restrict Γ₃] fun _ ↦ q)
    (hnonneg : 0 ≤ ∫ x in Γ₃, TauCeti.clarkeDirDeriv (jν x) (g_u x) (g_v x - g_u x) ∂σ∂ ↑Ω) :
    ∀ᵐ x ∂((σ∂ ↑Ω).restrict Γ₃), TauCeti.clarkeDirDeriv (jν x) (g_u x) (q - g_u x) = 0 := by
  have hint := (integrable_clarkeDirDeriv_normalPotential hΩ hjν (Lp.memLp g_u)
    (Lp.memLp (g_v - g_u))).congr ((Lp.coeFn_sub g_v g_u).mono fun x hx ↦
      congrArg _ (hx.trans (Pi.sub_apply _ _ x)))
  have hae_eq : (fun x ↦ TauCeti.clarkeDirDeriv (jν x) (g_u x) (g_v x - g_u x)) =ᵐ[
      (σ∂ ↑Ω).restrict Γ₃] fun x ↦ TauCeti.clarkeDirDeriv (jν x) (g_u x) (q - g_u x) :=
    hgv.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx]
  have hnonpos : ∀ᵐ x ∂((σ∂ ↑Ω).restrict Γ₃),
      TauCeti.clarkeDirDeriv (jν x) (g_u x) (g_v x - g_u x) ≤ 0 := by
    filter_upwards [hae_eq, isNormalPotentialNegCone_iff.1 hj1n] with x hxeq hx1
    rw [hxeq]; exact hx1 _ q hq
  have hzero_ae := (integral_eq_zero_iff_of_nonneg_ae (hnonpos.mono fun _ hx ↦ neg_nonneg.2 hx)
    hint.neg).1 ((integral_neg _).trans (by
      rw [le_antisymm (integral_nonpos_of_ae hnonpos) hnonneg, neg_zero]))
  filter_upwards [hae_eq, hzero_ae] with x hxeq hx0
  rw [Pi.zero_apply] at hx0; rw [← hxeq]; linarith

private lemma ae_nonpos_of_rat_clarkeDirDeriv_zero {Ω : Opens Euc} {Γ₃ : Set Euc}
    {c₀ν c₁ν dν : ℝ} {jν : Euc → ℝ → ℝ} (hjν : IsAdmissibleNormalPotential Ω Γ₃ c₀ν c₁ν dν jν)
    (hj2n : IsNormalPotentialPosNeg Ω Γ₃ jν) (g_u : Lp ℝ 2 ((σ∂ ↑Ω).restrict Γ₃))
    (hrat : ∀ q : {q : ℚ // q ≤ 0}, ∀ᵐ x ∂((σ∂ ↑Ω).restrict Γ₃),
      TauCeti.clarkeDirDeriv (jν x) (g_u x) ((q.1 : ℝ) - g_u x) = 0) :
    g_u ≤ᵐ[(σ∂ ↑Ω).restrict Γ₃] 0 := by
  filter_upwards [ae_all_iff.2 hrat, (isAdmissibleNormalPotential_iff.1 hjν).2.2.2.2.2.1,
    isNormalPotentialPosNeg_iff.1 hj2n] with x hxq hxLoc hxPosNeg
  rw [Pi.zero_apply]; refine hxPosNeg _ fun s hs ↦ ?_
  have hs_tend : ∃ qseq : ℕ → {q : ℚ // q ≤ 0}, Tendsto (fun k ↦ (qseq k : ℝ)) atTop (𝓝 s) := by
    rcases eq_or_lt_of_le hs with rfl | hlt
    · exact ⟨fun _ ↦ ⟨0, le_rfl⟩, by simpa only [Rat.cast_zero] using tendsto_const_nhds⟩
    · choose qseq hlo hhi using fun k : ℕ ↦
        exists_rat_btwn (sub_lt_self s (inv_pos.2 (show (0 : ℝ) < (k : ℝ) + 1 by positivity)))
      refine ⟨fun k ↦ ⟨qseq k, Rat.cast_nonpos.1 ((hhi k).le.trans hs)⟩,
        tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
          (fun k ↦ (hlo k).le) (fun k ↦ (hhi k).le)⟩
      simpa only [sub_zero, Function.comp_apply] using tendsto_const_nhds.sub
        (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (1 : ℝ)
          (tendsto_natCast_atTop_atTop (R := ℝ))))
  obtain ⟨qseq, hq_lim⟩ := hs_tend
  have hval_lim := ((TauCeti.continuous_clarkeDirDeriv isOpen_univ hxLoc.locallyLipschitzOn
    (mem_univ (g_u x))).tendsto _).comp (hq_lim.sub_const (g_u x))
  change Tendsto (fun k ↦ TauCeti.clarkeDirDeriv (jν x) (g_u x) ((qseq k : ℝ) - g_u x))
    atTop (𝓝 (TauCeti.clarkeDirDeriv (jν x) (g_u x) (s - g_u x))) at hval_lim
  rw [show (fun k ↦ TauCeti.clarkeDirDeriv (jν x) (g_u x) ((qseq k : ℝ) - g_u x)) =
      fun _ ↦ 0 from funext fun k ↦ hxq (qseq k)] at hval_lim
  exact (tendsto_nhds_unique hval_lim tendsto_const_nhds).symm.le

/-- Compatibility `\eqref{j1}`–`\eqref{j2}` (`main.tex:1012-1030`) for `contactK`, `contactTraceL`,
and `j_int`, proved from `(j1n)`, `(j2n)`, and `(bdd)` using countable dense `ℚ_{≤ 0}`. -/
theorem isPenaltyCompatK_contactK {hd : 0 < d} {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) {Γ₁ Γ₃ : Set Euc}
    {ν : Euc → Euc} (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν)
    {c₀ν c₁ν dν : ℝ} {jν : Euc → ℝ → ℝ} (hjν : IsAdmissibleNormalPotential Ω Γ₃ c₀ν c₁ν dν jν)
    (hj1n : IsNormalPotentialNegCone Ω Γ₃ jν) (hj2n : IsNormalPotentialPosNeg Ω Γ₃ jν)
    (hbdd : HasConstantNormalTrace hd hΩ Γ₁ Γ₃ ν hν hν_meas) :
    IsPenaltyCompatK (contactK hd hΩ Γ₁ Γ₃ ν hν hν_meas) (contactTraceL hd hΩ Γ₁ Γ₃)
      (j_int Ω Γ₃ ν hν hν_meas jν) := by
  refine isPenaltyCompatK_iff.2 ⟨fun u v hv ↦ ?_, fun u hu ↦ ?_⟩
  · refine (clarkeDirDeriv_j_int_sub_eq hΩ hν hν_meas hjν u v).trans_le (integral_nonpos_of_ae ?_)
    filter_upwards [isNormalPotentialNegCone_iff.1 hj1n, mem_contactK_iff.1 hv] with x hx1 hvx
    rw [Pi.zero_apply] at hvx; exact hx1 _ _ hvx
  · refine mem_contactK_iff.2 (ae_nonpos_of_rat_clarkeDirDeriv_zero hjν hj2n _ fun q ↦ ?_)
    obtain ⟨vq, hvq⟩ := hasConstantNormalTrace_iff.1 hbdd (q.1 : ℝ)
    have hvq_K : vq ∈ contactK hd hΩ Γ₁ Γ₃ ν hν hν_meas := by
      rw [mem_contactK_iff]
      filter_upwards [hvq] with x hx; rw [Pi.zero_apply, hx]; exact Rat.cast_nonpos.2 q.2
    exact clarkeDirDeriv_eq_zero_ae_of_le_const hΩ hjν hj1n (Rat.cast_nonpos.2 q.2) hvq
      ((hu vq hvq_K).trans_eq (clarkeDirDeriv_j_int_sub_eq hΩ hν hν_meas hjν u vq))

end EquivalencesAndCompat

end ContactBridge

section Theorem6Repaired

variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)
local notation "σ∂" => euclideanSurfaceMeasure

/-- Unique solvability of Problem `\mathcal{P}^c` under `(IF)`–`(f0)` and
`IsNonnegFrictionBound Ω Γ₃ F_b` (without requiring `(sm)`). -/
theorem existsUnique_isSolPc (hd : 0 < d) {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) (hconn : IsConnected (Ω : Set Euc))
    {Γ₁ Γ₂ Γ₃ : Set Euc} (hpart : IsContactBoundaryPartition Ω Γ₁ Γ₂ Γ₃)
    {ν : Euc → Euc} (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν)
    {Lℱ mℱ : ℝ} {ℱ : Euc → SymmTensor d → SymmTensor d}
    (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ) {F_b : Euc → ℝ} {f₀ f₂ : Euc → Euc}
    (hLoads : IsAdmissibleContactLoads Ω Γ₂ Γ₃ F_b f₀ f₂)
    (hFb_nn : IsNonnegFrictionBound Ω Γ₃ F_b) :
    ∃! u : ContactSpace hd hΩ Γ₁, IsSolPc hd hΩ Γ₁ Γ₂ Γ₃ ν hν hν_meas ℱ F_b f₀ f₂ u := by
  obtain ⟨hΓ₁_m, _, _, _, _, _, _, hσ₁_pos, _⟩ := isContactBoundaryPartition_iff.1 hpart
  obtain ⟨CK, hCK, hkorn⟩ := korn_norm_equivalence hd hΩ hconn hΓ₁_m hpart.subset_frontier_one
    hσ₁_pos
  rcases isAdmissibleContactLoads_iff.1 hLoads with ⟨hFb, hf₀, hf₂⟩
  obtain ⟨u, hu, huniq⟩ := theorem_1_existsUnique_solP (X := ContactSpace hd hΩ Γ₁)
    (surjective_inclusionInDoubleDual_contactSpace hd hΩ Γ₁)
    (isAdmissibleConstraint_contactK hd hΩ Γ₁ Γ₃ ν hν hν_meas)
    (isAdmissibleOperator_contactOpA hd hΩ Γ₁ hℱ hCK fun v ↦ (hkorn v).1)
    (isConvexLsc_contactPhi hd hΩ Γ₁ Γ₃ ν hν hν_meas hFb hFb_nn) (contactRhs hd hΩ Γ₁ Γ₂ hf₀ hf₂)
  exact ⟨u, (isSolPc_iff_isSolP hℱ hFb hf₀ hf₂).2 hu,
    fun v hv ↦ huniq v ((isSolPc_iff_isSolP hℱ hFb hf₀ hf₂).1 hv)⟩

/-- Solvability of each penalty contact problem `\mathcal{P}^c_n` under `(IF)`–`(f0)`,
`IsNonnegFrictionBound Ω Γ₃ F_b`, `(jnu)`, and `0 < lam`. -/
theorem exists_isSolPcn (hd : 0 < d) {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) (hconn : IsConnected (Ω : Set Euc))
    {Γ₁ Γ₂ Γ₃ : Set Euc} (hpart : IsContactBoundaryPartition Ω Γ₁ Γ₂ Γ₃)
    {ν : Euc → Euc} (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν)
    {Lℱ mℱ : ℝ} {ℱ : Euc → SymmTensor d → SymmTensor d}
    (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ) {F_b : Euc → ℝ} {f₀ f₂ : Euc → Euc}
    (hLoads : IsAdmissibleContactLoads Ω Γ₂ Γ₃ F_b f₀ f₂)
    (hFb_nn : IsNonnegFrictionBound Ω Γ₃ F_b) {c₀ν c₁ν dν : ℝ} {jν : Euc → ℝ → ℝ}
    (hjν : IsAdmissibleNormalPotential Ω Γ₃ c₀ν c₁ν dν jν) {lam : ℝ} (hlam : 0 < lam) :
    ∃ u : ContactSpace hd hΩ Γ₁, IsSolPcn hd hΩ Γ₁ Γ₂ Γ₃ ν hν hν_meas ℱ F_b f₀ f₂ jν lam u := by
  obtain ⟨hΓ₁_m, _, _, _, _, _, _, hσ₁_pos, _⟩ := isContactBoundaryPartition_iff.1 hpart
  obtain ⟨CK, hCK, hkorn⟩ := korn_norm_equivalence hd hΩ hconn hΓ₁_m hpart.subset_frontier_one
    hσ₁_pos
  rcases isAdmissibleContactLoads_iff.1 hLoads with ⟨hFb, hf₀, hf₂⟩
  obtain ⟨u, hu⟩ := theorem_2_exists_solQ (X := ContactSpace hd hΩ Γ₁)
    (surjective_inclusionInDoubleDual_contactSpace hd hΩ Γ₁)
    (isAdmissibleOperator_contactOpA hd hΩ Γ₁ hℱ hCK fun v ↦ (hkorn v).1)
    (isConvexLsc_contactPhi hd hΩ Γ₁ Γ₃ ν hν hν_meas hFb hFb_nn)
    (isAdmissiblePenaltyPotential_j_int hΩ hν hν_meas hjν)
    (isCompactOperator_contactTraceL hd hΩ Γ₁ Γ₃) hlam (contactRhs hd hΩ Γ₁ Γ₂ hf₀ hf₂)
  exact ⟨u, (isSolPcn_iff_isSolQ hℱ hFb hf₀ hf₂ hjν).2 hu⟩

private theorem theorem_6_core (hd : 0 < d) {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) (hconn : IsConnected (Ω : Set Euc))
    {Γ₁ Γ₂ Γ₃ : Set Euc} (hpart : IsContactBoundaryPartition Ω Γ₁ Γ₂ Γ₃)
    {ν : Euc → Euc} (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν)
    {Lℱ mℱ : ℝ} {ℱ : Euc → SymmTensor d → SymmTensor d}
    (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ) {F_b : Euc → ℝ} {f₀ f₂ : Euc → Euc}
    (hLoads : IsAdmissibleContactLoads Ω Γ₂ Γ₃ F_b f₀ f₂)
    (hFb_nn : IsNonnegFrictionBound Ω Γ₃ F_b)
    (hφlip : IsBoundedBallLipschitz (contactPhi hd hΩ Γ₁ Γ₃ ν hν hν_meas F_b))
    {c₀ν c₁ν dν : ℝ} {jν : Euc → ℝ → ℝ} (hjν : IsAdmissibleNormalPotential Ω Γ₃ c₀ν c₁ν dν jν)
    (hj1n : IsNormalPotentialNegCone Ω Γ₃ jν) (hj2n : IsNormalPotentialPosNeg Ω Γ₃ jν)
    (hbdd : HasConstantNormalTrace hd hΩ Γ₁ Γ₃ ν hν hν_meas)
    {lam : ℕ → ℝ} (hlam_pos : ∀ n, 0 < lam n) (hlam_lim : Tendsto lam atTop (𝓝 0)) :
    (∃! u : ContactSpace hd hΩ Γ₁, IsSolPc hd hΩ Γ₁ Γ₂ Γ₃ ν hν hν_meas ℱ F_b f₀ f₂ u) ∧
      (∀ n : ℕ, ∃ uₙ : ContactSpace hd hΩ Γ₁,
        IsSolPcn hd hΩ Γ₁ Γ₂ Γ₃ ν hν hν_meas ℱ F_b f₀ f₂ jν (lam n) uₙ) ∧
      ∀ u : ContactSpace hd hΩ Γ₁, IsSolPc hd hΩ Γ₁ Γ₂ Γ₃ ν hν hν_meas ℱ F_b f₀ f₂ u →
        ∀ uSeq : ℕ → ContactSpace hd hΩ Γ₁,
          (∀ n, IsSolPcn hd hΩ Γ₁ Γ₂ Γ₃ ν hν hν_meas ℱ F_b f₀ f₂ jν (lam n) (uSeq n)) →
          Tendsto uSeq atTop (𝓝 u) ∧ Tendsto (fun n ↦ strainNorm (uSeq n - u)) atTop (𝓝 0) := by
  refine ⟨existsUnique_isSolPc hd hΩ hconn hpart hν hν_meas hℱ hLoads hFb_nn,
    fun n ↦ exists_isSolPcn hd hΩ hconn hpart hν hν_meas hℱ hLoads hFb_nn hjν (hlam_pos n),
    fun u hu uSeq huSeq ↦ ?_⟩
  obtain ⟨hΓ₁_m, _, _, _, _, _, _, hσ₁_pos, _⟩ := isContactBoundaryPartition_iff.1 hpart
  obtain ⟨CK, hCK, hkorn⟩ := korn_norm_equivalence hd hΩ hconn hΓ₁_m hpart.subset_frontier_one
    hσ₁_pos
  rcases isAdmissibleContactLoads_iff.1 hLoads with ⟨hFb, hf₀, hf₂⟩
  have hconv : Tendsto uSeq atTop (𝓝 u) :=
    theorem_5_penalty_convergence (surjective_inclusionInDoubleDual_contactSpace hd hΩ Γ₁)
      (isAdmissibleConstraint_contactK hd hΩ Γ₁ Γ₃ ν hν hν_meas)
      (isAdmissibleOperator_contactOpA hd hΩ Γ₁ hℱ hCK fun v ↦ (hkorn v).1)
      (isConvexLsc_contactPhi hd hΩ Γ₁ Γ₃ ν hν hν_meas hFb hFb_nn)
      (isAdmissiblePenaltyPotential_j_int hΩ hν hν_meas hjν)
      (isCompactOperator_contactTraceL hd hΩ Γ₁ Γ₃)
      (isLipschitzDualOp_contactOpA hd hΩ Γ₁ hℱ) hφlip
      (isPenaltyCompatK_contactK hΩ hν hν_meas hjν hj1n hj2n hbdd)
      hlam_pos hlam_lim ((isSolPc_iff_isSolP hℱ hFb hf₀ hf₂).1 hu)
      fun n ↦ isSolQn_iff.2 ((isSolPcn_iff_isSolQ hℱ hFb hf₀ hf₂ hjν).1 (huSeq n))
  exact ⟨hconv, squeeze_zero (fun _ ↦ strainNorm_nonneg _) (fun n ↦ strainNorm_le_norm _)
    (tendsto_iff_norm_sub_tendsto_zero.1 hconv)⟩

/-- **Sharp Repair of Theorem 6 without `(sm)`**: once `IsNonnegFrictionBound Ω Γ₃ F_b`
(`0 ≤ᵐ[σ₃] F_b`) is assumed, unique solvability of `\mathcal{P}^c`, solvability of each
`\mathcal{P}^c_n`, and convergence `u_n → u` in `ContactSpace` and `strainNorm` hold without the
smallness condition `\eqref{sm}`. -/
theorem theorem_6_repaired_without_sm (hd : 0 < d) {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) (hconn : IsConnected (Ω : Set Euc))
    {Γ₁ Γ₂ Γ₃ : Set Euc} (hpart : IsContactBoundaryPartition Ω Γ₁ Γ₂ Γ₃)
    {ν : Euc → Euc} (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν)
    {Lℱ mℱ : ℝ} {ℱ : Euc → SymmTensor d → SymmTensor d}
    (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ) {F_b : Euc → ℝ} {f₀ f₂ : Euc → Euc}
    (hLoads : IsAdmissibleContactLoads Ω Γ₂ Γ₃ F_b f₀ f₂)
    (hFb_nn : IsNonnegFrictionBound Ω Γ₃ F_b) {c₀ν c₁ν dν : ℝ} {jν : Euc → ℝ → ℝ}
    (hjν : IsAdmissibleNormalPotential Ω Γ₃ c₀ν c₁ν dν jν)
    (hj1n : IsNormalPotentialNegCone Ω Γ₃ jν) (hj2n : IsNormalPotentialPosNeg Ω Γ₃ jν)
    (hbdd : HasConstantNormalTrace hd hΩ Γ₁ Γ₃ ν hν hν_meas)
    {lam : ℕ → ℝ} (hlam_pos : ∀ n, 0 < lam n) (hlam_lim : Tendsto lam atTop (𝓝 0)) :
    (∃! u : ContactSpace hd hΩ Γ₁, IsSolPc hd hΩ Γ₁ Γ₂ Γ₃ ν hν hν_meas ℱ F_b f₀ f₂ u) ∧
      (∀ n : ℕ, ∃ uₙ : ContactSpace hd hΩ Γ₁,
        IsSolPcn hd hΩ Γ₁ Γ₂ Γ₃ ν hν hν_meas ℱ F_b f₀ f₂ jν (lam n) uₙ) ∧
      ∀ u : ContactSpace hd hΩ Γ₁, IsSolPc hd hΩ Γ₁ Γ₂ Γ₃ ν hν hν_meas ℱ F_b f₀ f₂ u →
        ∀ uSeq : ℕ → ContactSpace hd hΩ Γ₁,
          (∀ n, IsSolPcn hd hΩ Γ₁ Γ₂ Γ₃ ν hν hν_meas ℱ F_b f₀ f₂ jν (lam n) (uSeq n)) →
          Tendsto uSeq atTop (𝓝 u) ∧ Tendsto (fun n ↦ strainNorm (uSeq n - u)) atTop (𝓝 0) :=
  theorem_6_core hd hΩ hconn hpart hν hν_meas hℱ hLoads hFb_nn
    (isBoundedBallLipschitz_contactPhi_of_memLp hd hΩ Γ₁ Γ₃ ν hν hν_meas
      (isAdmissibleContactLoads_iff.1 hLoads).1)
    hjν hj1n hj2n hbdd hlam_pos hlam_lim

/-- **Repaired Theorem 6 (`\label{t5}`, `main.tex:949-1036`)** with `(sm)` and the missing
nonnegativity hypothesis `IsNonnegFrictionBound Ω Γ₃ F_b` (`0 ≤ᵐ[σ₃] F_b`) restored. -/
theorem theorem_6_repaired (hd : 0 < d) {Ω : Opens Euc}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euc)) (hconn : IsConnected (Ω : Set Euc))
    {Γ₁ Γ₂ Γ₃ : Set Euc} (hpart : IsContactBoundaryPartition Ω Γ₁ Γ₂ Γ₃)
    {ν : Euc → Euc} (hν : IsBoundaryOutwardNormal (Ω : Set Euc) ν) (hν_meas : Measurable ν)
    {Lℱ mℱ d₀ : ℝ} {ℱ : Euc → SymmTensor d → SymmTensor d}
    (hℱ : IsAdmissibleElasticityOp Ω Lℱ mℱ ℱ) {F_b : Euc → ℝ} {f₀ f₂ : Euc → Euc}
    (hLoads : IsAdmissibleContactLoads Ω Γ₂ Γ₃ F_b f₀ f₂)
    (hFb_nn : IsNonnegFrictionBound Ω Γ₃ F_b) (hd₀ : 0 < d₀)
    (htr : ∀ w : ContactSpace hd hΩ Γ₁,
      ‖vecFrontierTraceEuclidL hd hΩ (w : SobolevH1Vec Ω)‖ ≤ d₀ * strainNorm w)
    (hsm : IsSmallFrictionBound Ω Γ₃ F_b d₀ mℱ) {c₀ν c₁ν dν : ℝ} {jν : Euc → ℝ → ℝ}
    (hjν : IsAdmissibleNormalPotential Ω Γ₃ c₀ν c₁ν dν jν)
    (hj1n : IsNormalPotentialNegCone Ω Γ₃ jν) (hj2n : IsNormalPotentialPosNeg Ω Γ₃ jν)
    (hbdd : HasConstantNormalTrace hd hΩ Γ₁ Γ₃ ν hν hν_meas)
    {lam : ℕ → ℝ} (hlam_pos : ∀ n, 0 < lam n) (hlam_lim : Tendsto lam atTop (𝓝 0)) :
    (∃! u : ContactSpace hd hΩ Γ₁, IsSolPc hd hΩ Γ₁ Γ₂ Γ₃ ν hν hν_meas ℱ F_b f₀ f₂ u) ∧
      (∀ n : ℕ, ∃ uₙ : ContactSpace hd hΩ Γ₁,
        IsSolPcn hd hΩ Γ₁ Γ₂ Γ₃ ν hν hν_meas ℱ F_b f₀ f₂ jν (lam n) uₙ) ∧
      ∀ u : ContactSpace hd hΩ Γ₁, IsSolPc hd hΩ Γ₁ Γ₂ Γ₃ ν hν hν_meas ℱ F_b f₀ f₂ u →
        ∀ uSeq : ℕ → ContactSpace hd hΩ Γ₁,
          (∀ n, IsSolPcn hd hΩ Γ₁ Γ₂ Γ₃ ν hν hν_meas ℱ F_b f₀ f₂ jν (lam n) (uSeq n)) →
          Tendsto uSeq atTop (𝓝 u) ∧ Tendsto (fun n ↦ strainNorm (uSeq n - u)) atTop (𝓝 0) := by
  have hFb := (isAdmissibleContactLoads_iff.1 hLoads).1
  have hmℱ : 0 < mℱ := (isAdmissibleElasticityOp_iff.1 hℱ).2.1
  have hsm_le : (eLpNorm F_b 2 ((σ∂ ↑Ω).restrict Γ₃)).toReal * d₀ ≤ mℱ / d₀ := by
    have hlt := isSmallFrictionBound_iff.1 hsm; rw [le_div_iff₀ hd₀]; nlinarith
  have hφlip : IsBoundedBallLipschitz (contactPhi hd hΩ Γ₁ Γ₃ ν hν hν_meas F_b) :=
    isBoundedBallLipschitz_iff.2 fun _ _ ↦ ⟨mℱ / d₀, div_pos hmℱ hd₀, fun u v _ _ ↦
      (abs_contactPhi_sub_le hd hΩ Γ₁ Γ₃ ν hν hν_meas hFb hd₀.le htr u v).2.trans
        (mul_le_mul_of_nonneg_right hsm_le (norm_nonneg _))⟩
  exact theorem_6_core hd hΩ hconn hpart hν hν_meas hℱ hLoads hFb_nn hφlip hjν hj1n hj2n hbdd
    hlam_pos hlam_lim

end Theorem6Repaired

end Papers.arxiv_2409_16031
