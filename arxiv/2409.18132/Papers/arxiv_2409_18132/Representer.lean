module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungcheol Shin, Myungjoo Kang,
   "Decomposition of one-layer neural networks via the infinite sum of reproducing kernel Banach
   spaces", arXiv:2409.18132, https://arxiv.org/abs/2409.18132. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18132.Compatibility
public import Papers.arxiv_2409_18132.IntegralRKBS

import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Optimization Reformulation Scheme and the Integral RKBS Representer Theorem

This module formalizes under standard Lean axioms the feature-space and direct-sum optimization
reformulation scheme together with the sparse representer theorem and five-step discretization chain
for integral reproducing kernel Banach spaces from Seungcheol Shin and Myungjoo Kang, *Decomposition
of one-layer neural networks via the infinite sum of reproducing kernel Banach spaces*
(`arXiv:2409.18132`, §5.3 and §5.4):

1. **Feature-space optimization reformulation**: for any `T : RKBSTriple X Ψ`, norm-regularized
   infima and global minimizers match across `T.toRKBS` and `Ψ` in both extended-real `ℝ≥0∞`
   `L`-risk form and real-valued `sInf` form, with exact fiber-norm attainment when `0 < lam`.
2. **Direct-sum optimization reformulation**: for `1 ≤ p < ∞` and `T : RKBSTriple X (lp Ψ p)`,
   norm-regularized optimization on `lp Ψ p` is equivalent to norm-regularized optimization on
   `lp (fun i ↦ (T.coordTriple i).toRKBS) p` under `directSumApplyCLM p T.coordTriple`.
3. **Integral RKBS representer theorem and five-step discretization chain**: regularized empirical
   risk minimization on `integralRKBS σ` for convex coercive losses admits a sparse finite-width
   solution $f_{\mathrm{opt}}(x) = \sum_{j=1}^K a_j \sigma(x, w_j)$ (`w j` pairwise distinct,
   `a j ≠ 0`, $\lVert f_{\mathrm{opt}} \rVert = \sum_j |a_j|$) matching the finite Dirac `ℓ^1`-sum
   RKBS `diracSumRKBS σ w` across the five-step Banach-space chain, instantiated on active ReLU
   networks on `Set.Icc (-1 : ℝ) 1` with squared loss (`0 < K`).

## Main declarations

- **§5.3 Feature-space reformulation**: `Papers.arxiv_2409_18132.iInf_lRisk_add_smul_norm_rkbs`,
  `Papers.arxiv_2409_18132.iInf_lRisk_add_norm_rkbs`,
  `Papers.arxiv_2409_18132.isMinOn_lRisk_add_smul_norm_rkbs_of_feature`,
  `Papers.arxiv_2409_18132.isMinOn_lRisk_add_norm_rkbs_of_feature`,
  `Papers.arxiv_2409_18132.iInf_condDistrib_lRisk_add_norm_rkbs`,
  `Papers.arxiv_2409_18132.iInf_lRisk_add_smul_norm_rkbs_eq_ofReal_sInf`,
  `Papers.arxiv_2409_18132.sInf_realObj_add_smul_norm_rkbs`,
  `Papers.arxiv_2409_18132.sInf_realObj_add_norm_rkbs`,
  `Papers.arxiv_2409_18132.sInf_realLRisk_add_smul_norm_rkbs`,
  `Papers.arxiv_2409_18132.sInf_realLRisk_add_norm_rkbs`,
  `Papers.arxiv_2409_18132.isMinOn_realObj_add_smul_norm_rkbs_of_feature`,
  `Papers.arxiv_2409_18132.isMinOn_realObj_add_norm_rkbs_of_feature`,
  `Papers.arxiv_2409_18132.norm_applyCLM_eq_of_isMinOn_realObj_add_smul_norm`.
- **§5.3 Direct-sum reformulation**: `Papers.arxiv_2409_18132.RKBSTriple.coordSumRKBSTriple`,
  `Papers.arxiv_2409_18132.iInf_lRisk_add_smul_norm_directSum`,
  `Papers.arxiv_2409_18132.iInf_lRisk_add_norm_directSum`,
  `Papers.arxiv_2409_18132.isMinOn_lRisk_add_smul_norm_directSum_of_feature`,
  `Papers.arxiv_2409_18132.isMinOn_lRisk_add_norm_directSum_of_feature`,
  `Papers.arxiv_2409_18132.iInf_condDistrib_lRisk_add_norm_directSum`,
  `Papers.arxiv_2409_18132.sInf_realObj_add_smul_norm_directSum`,
  `Papers.arxiv_2409_18132.sInf_realObj_add_norm_directSum`,
  `Papers.arxiv_2409_18132.sInf_realLRisk_add_smul_norm_directSum`,
  `Papers.arxiv_2409_18132.sInf_realLRisk_add_norm_directSum`,
  `Papers.arxiv_2409_18132.isMinOn_realObj_add_smul_norm_directSum_of_feature`,
  `Papers.arxiv_2409_18132.isMinOn_realObj_add_norm_directSum_of_feature`.
- **§5.4 Integral RKBS representer theorem and five-step chain**:
  `Papers.arxiv_2409_18132.sampleEmpiricalRisk`, `Papers.arxiv_2409_18132.diracAtomSection`,
  `Papers.arxiv_2409_18132.diracSumRKBSTriple`, `Papers.arxiv_2409_18132.diracSumRKBS`,
  `Papers.arxiv_2409_18132.diracSumRKBS_toSubmodule_le_integralRKBS`,
  `Papers.arxiv_2409_18132.norm_integralRKBS_le_norm_diracSumRKBS`,
  `Papers.arxiv_2409_18132.representer_five_step_chain`,
  `Papers.arxiv_2409_18132.representer_five_step_chain_one`,
  `Papers.arxiv_2409_18132.exists_sparse_representer_integralRKBS`,
  `Papers.arxiv_2409_18132.reluActivationIcc`,
  `Papers.arxiv_2409_18132.exists_active_relu_sparse_representer_Icc`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.18132`):
- §5.3, `\label{prop. reformulation of optimization problem}` (lines 1000–1066):
  `iInf_lRisk_add_norm_rkbs` through `norm_applyCLM_eq_of_isMinOn_realObj_add_smul_norm`.
- §5.3, `\label{prop. reformulate optimization problem of direct sum space}` (lines 1070–1174):
  `RKBSTriple.coordSumRKBSTriple` and `iInf_lRisk_add_norm_directSum` through
  `isMinOn_realObj_add_norm_directSum_of_feature`.
- §5.4, `\label{thm. Representer theorem of integral RKBS}` and five-step optimization chain
  (lines 1175–1220): `sampleEmpiricalRisk`, `diracAtomSection`, `diracSumRKBSTriple`,
  `diracSumRKBS`, `representer_five_step_chain`, `representer_five_step_chain_one`,
  `exists_sparse_representer_integralRKBS`, `exists_active_relu_sparse_representer_Icc`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2409_18132

universe u v w

/-! ### 1. Surjective Fiber-Infimum Optimization Principle -/

section FiberInfimumOptimization

variable {U : Type*} {V : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V]

private theorem norm_apply_le_of_sInf_preimage {Φ : U → V}
    (hinf : ∀ v : V, sInf (norm '' (Φ ⁻¹' {v})) = ‖v‖) (u : U) : ‖Φ u‖ ≤ ‖u‖ := by
  rw [← hinf (Φ u)]
  exact csInf_le ⟨0, by rintro _ ⟨w, -, rfl⟩; exact norm_nonneg w⟩ ⟨u, rfl, rfl⟩

private theorem exists_preimage_norm_lt_of_sInf {Φ : U → V} (hsurj : Function.Surjective Φ)
    (hinf : ∀ v : V, sInf (norm '' (Φ ⁻¹' {v})) = ‖v‖) (v : V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : U, Φ u = v ∧ ‖u‖ < ‖v‖ + δ := by
  obtain ⟨u₀, hu₀⟩ := hsurj v
  have hne : (norm '' (Φ ⁻¹' {v})).Nonempty := ⟨‖u₀‖, u₀, hu₀, rfl⟩
  have hlt : sInf (norm '' (Φ ⁻¹' {v})) < ‖v‖ + δ := by rw [hinf v]; linarith
  obtain ⟨_, ⟨u, hu, rfl⟩, hu_lt⟩ := exists_lt_of_csInf_lt hne hlt
  exact ⟨u, hu, hu_lt⟩

private theorem iInf_ennreal_add_smul_norm_of_sInf_preimage {Φ : U → V}
    (hsurj : Function.Surjective Φ) (hinf : ∀ v : V, sInf (norm '' (Φ ⁻¹' {v})) = ‖v‖)
    (J : V → ℝ≥0∞) {lam : ℝ} (hlam : 0 ≤ lam) :
    (⨅ v : V, J v + ENNReal.ofReal (lam * ‖v‖)) =
      ⨅ u : U, J (Φ u) + ENNReal.ofReal (lam * ‖u‖) := by
  refine le_antisymm (le_iInf fun u ↦ ?_) (le_iInf fun v ↦ ?_)
  · refine (iInf_le (fun v : V ↦ J v + ENNReal.ofReal (lam * ‖v‖)) (Φ u)).trans ?_
    exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (norm_apply_le_of_sInf_preimage hinf u) hlam))
  · rcases eq_or_ne (J v) ⊤ with hjtop | _
    · rw [hjtop, top_add]; exact le_top
    · rcases hlam.eq_or_lt with rfl | hlam_pos
      · obtain ⟨u, rfl⟩ := hsurj v
        simpa using iInf_le (fun u' : U ↦ J (Φ u') + ENNReal.ofReal (0 * ‖u'‖)) u
      · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        obtain ⟨u, rfl, hu_lt⟩ := exists_preimage_norm_lt_of_sInf hsurj hinf v
          (div_pos (NNReal.coe_pos.mpr hε) hlam_pos)
        have hmul : lam * ‖u‖ ≤ lam * ‖Φ u‖ + (ε : ℝ) := by
          have h1 := mul_lt_mul_of_pos_left hu_lt hlam_pos
          rw [mul_add, mul_div_cancel₀ _ hlam_pos.ne'] at h1; exact h1.le
        have hof : ENNReal.ofReal (lam * ‖u‖) ≤
            ENNReal.ofReal (lam * ‖Φ u‖) + (ε : ℝ≥0∞) := by
          calc ENNReal.ofReal (lam * ‖u‖)
              ≤ ENNReal.ofReal (lam * ‖Φ u‖ + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hmul
            _ = ENNReal.ofReal (lam * ‖Φ u‖) + (ε : ℝ≥0∞) := by
                rw [ENNReal.ofReal_add (mul_nonneg hlam_pos.le (norm_nonneg _)) ε.coe_nonneg,
                  ENNReal.ofReal_coe_nnreal]
        refine (iInf_le (fun u' : U ↦ J (Φ u') + ENNReal.ofReal (lam * ‖u'‖)) u).trans ?_
        rw [add_assoc]; exact add_le_add le_rfl hof

private theorem isMinOn_ennreal_add_smul_norm_of_sInf_preimage {Φ : U → V}
    (hsurj : Function.Surjective Φ) (hinf : ∀ v : V, sInf (norm '' (Φ ⁻¹' {v})) = ‖v‖)
    (J : V → ℝ≥0∞) {lam : ℝ} (hlam : 0 ≤ lam) {uStar : U}
    (hmin : IsMinOn (fun u : U ↦ J (Φ u) + ENNReal.ofReal (lam * ‖u‖)) Set.univ uStar) :
    IsMinOn (fun v : V ↦ J v + ENNReal.ofReal (lam * ‖v‖)) Set.univ (Φ uStar) := by
  refine isMinOn_iff.mpr fun v _ ↦ ?_
  have hcontr : J (Φ uStar) + ENNReal.ofReal (lam * ‖Φ uStar‖) ≤
      J (Φ uStar) + ENNReal.ofReal (lam * ‖uStar‖) :=
    add_le_add le_rfl (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (norm_apply_le_of_sInf_preimage hinf uStar) hlam))
  have hle_iInf : J (Φ uStar) + ENNReal.ofReal (lam * ‖uStar‖) ≤
      ⨅ u : U, J (Φ u) + ENNReal.ofReal (lam * ‖u‖) :=
    le_iInf fun u ↦ isMinOn_iff.mp hmin u (mem_univ u)
  rw [← iInf_ennreal_add_smul_norm_of_sInf_preimage hsurj hinf J hlam] at hle_iInf
  exact hcontr.trans (hle_iInf.trans (iInf_le _ v))

private theorem sInf_real_add_smul_norm_of_sInf_preimage {Φ : U → V}
    (hsurj : Function.Surjective Φ) (hinf : ∀ v : V, sInf (norm '' (Φ ⁻¹' {v})) = ‖v‖)
    (J : V → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (hbdd : BddBelow (Set.range J)) :
    sInf (Set.range fun v : V ↦ J v + lam * ‖v‖) =
      sInf (Set.range fun u : U ↦ J (Φ u) + lam * ‖u‖) := by
  obtain ⟨m, hm⟩ := hbdd
  have hbddV : BddBelow (Set.range fun v : V ↦ J v + lam * ‖v‖) := ⟨m, by
    rintro _ ⟨v, rfl⟩; exact (hm ⟨v, rfl⟩).trans
      (le_add_of_nonneg_right (mul_nonneg hlam (norm_nonneg v)))⟩
  have hbddU : BddBelow (Set.range fun u : U ↦ J (Φ u) + lam * ‖u‖) := ⟨m, by
    rintro _ ⟨u, rfl⟩; exact (hm ⟨Φ u, rfl⟩).trans
      (le_add_of_nonneg_right (mul_nonneg hlam (norm_nonneg u)))⟩
  refine le_antisymm (le_csInf ⟨_, 0, rfl⟩ ?_) (le_csInf ⟨_, 0, rfl⟩ ?_)
  · rintro _ ⟨u, rfl⟩
    exact (csInf_le hbddV ⟨Φ u, rfl⟩).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_apply_le_of_sInf_preimage hinf u) hlam))
  · rintro _ ⟨v, rfl⟩
    rcases hlam.eq_or_lt with rfl | hlam_pos
    · obtain ⟨u, rfl⟩ := hsurj v; simpa using csInf_le hbddU ⟨u, rfl⟩
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨u, rfl, hu_lt⟩ :=
        exists_preimage_norm_lt_of_sInf hsurj hinf v (div_pos hε hlam_pos)
      have hmul : lam * ‖u‖ < lam * ‖Φ u‖ + ε := by
        have h1 := mul_lt_mul_of_pos_left hu_lt hlam_pos
        rwa [mul_add, mul_div_cancel₀ _ hlam_pos.ne'] at h1
      exact (csInf_le hbddU ⟨u, rfl⟩).trans_lt (by linarith)

private theorem isMinOn_real_add_smul_norm_of_sInf_preimage {Φ : U → V}
    (hsurj : Function.Surjective Φ) (hinf : ∀ v : V, sInf (norm '' (Φ ⁻¹' {v})) = ‖v‖)
    (J : V → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) {uStar : U}
    (hmin : IsMinOn (fun u : U ↦ J (Φ u) + lam * ‖u‖) Set.univ uStar) :
    IsMinOn (fun v : V ↦ J v + lam * ‖v‖) Set.univ (Φ uStar) ∧
      J (Φ uStar) + lam * ‖Φ uStar‖ = J (Φ uStar) + lam * ‖uStar‖ := by
  have hcontr : J (Φ uStar) + lam * ‖Φ uStar‖ ≤ J (Φ uStar) + lam * ‖uStar‖ :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_apply_le_of_sInf_preimage hinf uStar) hlam)
  have hle_all : ∀ v : V, J (Φ uStar) + lam * ‖uStar‖ ≤ J v + lam * ‖v‖ := fun v ↦ by
    rcases hlam.eq_or_lt with rfl | hlam_pos
    · obtain ⟨u, rfl⟩ := hsurj v; simpa using isMinOn_iff.mp hmin u (mem_univ u)
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨u, rfl, hu_lt⟩ :=
        exists_preimage_norm_lt_of_sInf hsurj hinf v (div_pos hε hlam_pos)
      have hmul : lam * ‖u‖ < lam * ‖Φ u‖ + ε := by
        have h1 := mul_lt_mul_of_pos_left hu_lt hlam_pos
        rwa [mul_add, mul_div_cancel₀ _ hlam_pos.ne'] at h1
      have hmin_u : J (Φ uStar) + lam * ‖uStar‖ ≤ J (Φ u) + lam * ‖u‖ :=
        isMinOn_iff.mp hmin u (mem_univ u)
      linarith
  exact ⟨isMinOn_iff.mpr fun v _ ↦ hcontr.trans (hle_all v), le_antisymm hcontr (hle_all (Φ uStar))⟩

private theorem norm_eq_of_isMinOn_real_add_smul_norm {Φ : U → V}
    (hsurj : Function.Surjective Φ) (hinf : ∀ v : V, sInf (norm '' (Φ ⁻¹' {v})) = ‖v‖)
    (J : V → ℝ) {lam : ℝ} (hlam : 0 < lam) {uStar : U}
    (hmin : IsMinOn (fun u : U ↦ J (Φ u) + lam * ‖u‖) Set.univ uStar) :
    ‖Φ uStar‖ = ‖uStar‖ :=
  mul_left_cancel₀ hlam.ne'
    (add_left_cancel (isMinOn_real_add_smul_norm_of_sInf_preimage hsurj hinf J hlam.le hmin).2)

private theorem eq_sInf_of_isMinOn_univ {α : Type*} {g : α → ℝ} {a₀ : α}
    (hmin : IsMinOn g Set.univ a₀) : g a₀ = sInf (Set.range g) := by
  have hle : ∀ a : α, g a₀ ≤ g a := fun a ↦ isMinOn_iff.mp hmin a (mem_univ a)
  exact le_antisymm (le_csInf ⟨g a₀, a₀, rfl⟩ (by rintro _ ⟨a, rfl⟩; exact hle a))
    (csInf_le ⟨g a₀, by rintro _ ⟨a, rfl⟩; exact hle a⟩ ⟨a₀, rfl⟩)

end FiberInfimumOptimization

/-! ### 2. Feature-Space Optimization Reformulation for General RKBS Triples -/

section FeatureSpaceReformulation

section ExtendedRisk

variable {X : Type u} {Y : Type*} {Ψ : Type v}
  [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ] [CompleteSpace Ψ]

/-- **Scaled `ℝ≥0∞` feature-space optimization reformulation**: for any `T : RKBSTriple X Ψ` and
`0 ≤ lam`, minimizing `f ↦ lRisk L P f + ENNReal.ofReal (lam * ‖f‖)` over `T.toRKBS` matches
minimizing `μ ↦ lRisk L P (T.rkbsMap μ) + ENNReal.ofReal (lam * ‖μ‖)` over `Ψ`. -/
theorem iInf_lRisk_add_smul_norm_rkbs (T : RKBSTriple X Ψ)
    (L : X × Y × ℝ → ℝ) (P : ProbabilityMeasure (X × Y)) {lam : ℝ} (hlam : 0 ≤ lam) :
    (⨅ f : T.toRKBS, lRisk L P (f : X → ℝ) + ENNReal.ofReal (lam * ‖f‖)) =
      ⨅ μ : Ψ, lRisk L P (T.rkbsMap μ) + ENNReal.ofReal (lam * ‖μ‖) :=
  iInf_ennreal_add_smul_norm_of_sInf_preimage T.surjective_applyCLM
    (fun f ↦ (T.norm_eq_sInf_applyCLM f).symm) (fun f : T.toRKBS ↦ lRisk L P (f : X → ℝ)) hlam

/-- **Unscaled `ℝ≥0∞` feature-space optimization reformulation** (`lam = 1`):
$\inf_{f \in \mathcal{B}} \{ \mathcal{R}_{L, P}(f) + \lVert f \rVert_{\mathcal{B}} \} =
\inf_{\mu \in \Psi} \{ \mathcal{R}_{L, P}(A\mu) + \lVert \mu \rVert_{\Psi} \}$. -/
theorem iInf_lRisk_add_norm_rkbs (T : RKBSTriple X Ψ)
    (L : X × Y × ℝ → ℝ) (P : ProbabilityMeasure (X × Y)) :
    (⨅ f : T.toRKBS, lRisk L P (f : X → ℝ) + ENNReal.ofReal ‖f‖) =
      ⨅ μ : Ψ, lRisk L P (T.rkbsMap μ) + ENNReal.ofReal ‖μ‖ := by
  simpa only [one_mul] using iInf_lRisk_add_smul_norm_rkbs T L P zero_le_one

/-- **Scaled `ℝ≥0∞` minimizer transfer from feature space to RKBS** (`0 ≤ lam`). -/
theorem isMinOn_lRisk_add_smul_norm_rkbs_of_feature (T : RKBSTriple X Ψ)
    (L : X × Y × ℝ → ℝ) (P : ProbabilityMeasure (X × Y)) {lam : ℝ} (hlam : 0 ≤ lam) {μStar : Ψ}
    (hmin : IsMinOn (fun μ : Ψ ↦ lRisk L P (T.rkbsMap μ) + ENNReal.ofReal (lam * ‖μ‖))
      Set.univ μStar) :
    IsMinOn (fun f : T.toRKBS ↦ lRisk L P (f : X → ℝ) + ENNReal.ofReal (lam * ‖f‖))
      Set.univ (T.applyCLM μStar) :=
  isMinOn_ennreal_add_smul_norm_of_sInf_preimage T.surjective_applyCLM
    (fun f ↦ (T.norm_eq_sInf_applyCLM f).symm) (fun f : T.toRKBS ↦ lRisk L P (f : X → ℝ)) hlam hmin

/-- **Unscaled `ℝ≥0∞` minimizer transfer from feature space to RKBS** (`lam = 1`). -/
theorem isMinOn_lRisk_add_norm_rkbs_of_feature (T : RKBSTriple X Ψ)
    (L : X × Y × ℝ → ℝ) (P : ProbabilityMeasure (X × Y)) {μStar : Ψ}
    (hmin : IsMinOn (fun μ : Ψ ↦ lRisk L P (T.rkbsMap μ) + ENNReal.ofReal ‖μ‖) Set.univ μStar) :
    IsMinOn (fun f : T.toRKBS ↦ lRisk L P (f : X → ℝ) + ENNReal.ofReal ‖f‖)
      Set.univ (T.applyCLM μStar) := by
  simpa only [one_mul] using
    isMinOn_lRisk_add_smul_norm_rkbs_of_feature T L P zero_le_one
      (by simpa only [one_mul] using hmin)

/-- **Conditional-distribution disintegration form under $\mathcal{B} \subset \mathfrak{L}^0(X)$**:
when every `f : T.toRKBS` is measurable and `Y` is a nonempty standard Borel space, the
disintegrated iterated-integral objective on `T.toRKBS` equals the feature-space infimum on `Ψ`. -/
theorem iInf_condDistrib_lRisk_add_norm_rkbs [StandardBorelSpace Y] [Nonempty Y]
    (T : RKBSTriple X Ψ) {L : X × Y × ℝ → ℝ} (hL : IsLossFunction L)
    (P : ProbabilityMeasure (X × Y)) (hmeas : ∀ f : T.toRKBS, Measurable (f : X → ℝ)) :
    (⨅ f : T.toRKBS,
        (∫⁻ x, ∫⁻ y, ENNReal.ofReal (L (x, y, f x))
          ∂(ProbabilityTheory.condDistrib Prod.snd Prod.fst (P : Measure (X × Y)) x)
          ∂((P : Measure (X × Y)).map Prod.fst)) + ENNReal.ofReal ‖f‖) =
      ⨅ μ : Ψ, lRisk L P (T.rkbsMap μ) + ENNReal.ofReal ‖μ‖ := by
  rw [← iInf_lRisk_add_norm_rkbs T L P]
  exact iInf_congr fun f ↦ by rw [lRisk_eq_lintegral_condDistrib hL P (hmeas f)]

end ExtendedRisk

section RealObjective

variable {X : Type u} {Ψ : Type v}
  [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ] [CompleteSpace Ψ]

/-- **Scaled real `sInf` feature-space optimization reformulation**: for any functional
`R : (X → ℝ) → ℝ` bounded below on `Set.range T.rkbsMap` and `0 ≤ lam`,
`sInf {R f + lam * ‖f‖ | f : T.toRKBS} = sInf {R (T.rkbsMap μ) + lam * ‖μ‖ | μ : Ψ}`. -/
theorem sInf_realObj_add_smul_norm_rkbs (T : RKBSTriple X Ψ) {R : (X → ℝ) → ℝ}
    (hbdd : BddBelow (R '' Set.range T.rkbsMap)) {lam : ℝ} (hlam : 0 ≤ lam) :
    sInf (Set.range fun f : T.toRKBS ↦ R (f : X → ℝ) + lam * ‖f‖) =
      sInf (Set.range fun μ : Ψ ↦ R (T.rkbsMap μ) + lam * ‖μ‖) := by
  obtain ⟨m, hm⟩ := hbdd
  refine sInf_real_add_smul_norm_of_sInf_preimage T.surjective_applyCLM
    (fun f ↦ (T.norm_eq_sInf_applyCLM f).symm) (fun f : T.toRKBS ↦ R (f : X → ℝ)) hlam ⟨m, ?_⟩
  rintro _ ⟨f, rfl⟩
  obtain ⟨μ, rfl⟩ := T.surjective_applyCLM f
  exact hm ⟨T.rkbsMap μ, ⟨μ, rfl⟩, rfl⟩

/-- **Unscaled real `sInf` feature-space optimization reformulation** (`lam = 1`). -/
theorem sInf_realObj_add_norm_rkbs (T : RKBSTriple X Ψ) {R : (X → ℝ) → ℝ}
    (hbdd : BddBelow (R '' Set.range T.rkbsMap)) :
    sInf (Set.range fun f : T.toRKBS ↦ R (f : X → ℝ) + ‖f‖) =
      sInf (Set.range fun μ : Ψ ↦ R (T.rkbsMap μ) + ‖μ‖) := by
  simpa only [one_mul] using sInf_realObj_add_smul_norm_rkbs T hbdd zero_le_one

/-- **Real minimizer transfer from feature space to RKBS** (`0 ≤ lam`). -/
theorem isMinOn_realObj_add_smul_norm_rkbs_of_feature (T : RKBSTriple X Ψ)
    (R : (X → ℝ) → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) {μStar : Ψ}
    (hmin : IsMinOn (fun μ : Ψ ↦ R (T.rkbsMap μ) + lam * ‖μ‖) Set.univ μStar) :
    IsMinOn (fun f : T.toRKBS ↦ R (f : X → ℝ) + lam * ‖f‖) Set.univ (T.applyCLM μStar) :=
  (isMinOn_real_add_smul_norm_of_sInf_preimage T.surjective_applyCLM
    (fun f ↦ (T.norm_eq_sInf_applyCLM f).symm) (fun f : T.toRKBS ↦ R (f : X → ℝ)) hlam hmin).1

/-- **Unscaled real minimizer transfer from feature space to RKBS** (`lam = 1`). -/
theorem isMinOn_realObj_add_norm_rkbs_of_feature (T : RKBSTriple X Ψ)
    (R : (X → ℝ) → ℝ) {μStar : Ψ}
    (hmin : IsMinOn (fun μ : Ψ ↦ R (T.rkbsMap μ) + ‖μ‖) Set.univ μStar) :
    IsMinOn (fun f : T.toRKBS ↦ R (f : X → ℝ) + ‖f‖) Set.univ (T.applyCLM μStar) := by
  simpa only [one_mul] using
    isMinOn_realObj_add_smul_norm_rkbs_of_feature T R zero_le_one
      (by simpa only [one_mul] using hmin)

/-- **Exact fiber-norm attainment at feature-space minimizers**: when `0 < lam` and `μStar`
minimizes `μ ↦ R (T.rkbsMap μ) + lam * ‖μ‖` over `Ψ`, `‖T.applyCLM μStar‖ = ‖μStar‖`. -/
theorem norm_applyCLM_eq_of_isMinOn_realObj_add_smul_norm (T : RKBSTriple X Ψ)
    (R : (X → ℝ) → ℝ) {lam : ℝ} (hlam : 0 < lam) {μStar : Ψ}
    (hmin : IsMinOn (fun μ : Ψ ↦ R (T.rkbsMap μ) + lam * ‖μ‖) Set.univ μStar) :
    ‖T.applyCLM μStar‖ = ‖μStar‖ :=
  norm_eq_of_isMinOn_real_add_smul_norm T.surjective_applyCLM
    (fun f ↦ (T.norm_eq_sInf_applyCLM f).symm) (fun f : T.toRKBS ↦ R (f : X → ℝ)) hlam hmin

end RealObjective

section RealLRisk

variable {X : Type u} {Y : Type*} {Ψ : Type v}
  [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ] [CompleteSpace Ψ]

omit [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ] [CompleteSpace Ψ] in
private theorem iInf_lRisk_eq_ofReal_sInf_gen {α : Type*} [Nonempty α]
    {L : X × Y × ℝ → ℝ} (hL : ∀ z, 0 ≤ L z) (P : ProbabilityMeasure (X × Y))
    {φ : α → X → ℝ} (hint : ∀ a, Integrable (fun z : X × Y ↦ L (z.1, z.2, φ a z.1))
      (P : Measure (X × Y)))
    {nrm : α → ℝ} (hnrm : ∀ a, 0 ≤ nrm a) {lam : ℝ} (hlam : 0 ≤ lam) :
    (⨅ a : α, lRisk L P (φ a) + ENNReal.ofReal (lam * nrm a)) =
      ENNReal.ofReal (sInf (Set.range fun a : α ↦ realLRisk L P (φ a) + lam * nrm a)) := by
  let r : α → ℝ := fun a ↦ realLRisk L P (φ a) + lam * nrm a
  have hr : ∀ a, 0 ≤ r a := fun a ↦
    add_nonneg (realLRisk_nonneg hL P _) (mul_nonneg hlam (hnrm a))
  have hterm : (fun a : α ↦ lRisk L P (φ a) + ENNReal.ofReal (lam * nrm a)) =
      fun a : α ↦ ENNReal.ofReal (r a) := by
    ext a
    have heq : realLRisk L P (φ a) = (lRisk L P (φ a)).toReal := by
      rw [realLRisk_def, lRisk_def]
      exact integral_eq_lintegral_of_nonneg_ae (.of_forall fun z ↦ hL _)
        (hint a).aestronglyMeasurable
    have hen : (fun z : X × Y ↦ ‖L (z.1, z.2, φ a z.1)‖ₑ) =
        fun z : X × Y ↦ ENNReal.ofReal (L (z.1, z.2, φ a z.1)) :=
      funext fun z ↦ Real.eNorm_eq_ofReal (hL _)
    have hlt : lRisk L P (φ a) < ⊤ := by
      simpa only [HasFiniteIntegral, hen, ← lRisk_def] using (hint a).hasFiniteIntegral
    have hfin : lRisk L P (φ a) = ENNReal.ofReal (realLRisk L P (φ a)) := by
      rw [heq, ENNReal.ofReal_toReal hlt.ne]
    dsimp only [r]
    rw [hfin, ENNReal.ofReal_add (realLRisk_nonneg hL P _) (mul_nonneg hlam (hnrm a))]
  rw [hterm]
  have hbdd : BddBelow (Set.range r) := ⟨0, by rintro _ ⟨a, rfl⟩; exact hr a⟩
  have hne : (Set.range r).Nonempty := Set.range_nonempty r
  refine le_antisymm ?_ (le_iInf fun a ↦ ENNReal.ofReal_le_ofReal (csInf_le hbdd ⟨a, rfl⟩))
  set s := sInf (Set.range r)
  have hs0 : 0 ≤ s := le_csInf hne (by rintro _ ⟨a, rfl⟩; exact hr a)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨_, ⟨a, rfl⟩, ha_lt⟩ :=
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right s (NNReal.coe_pos.mpr hε))
  calc (⨅ b : α, ENNReal.ofReal (r b))
      ≤ ENNReal.ofReal (r a) := iInf_le _ a
    _ ≤ ENNReal.ofReal (s + (ε : ℝ)) := ENNReal.ofReal_le_ofReal ha_lt.le
    _ = ENNReal.ofReal s + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add hs0 ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- **Scaled `realLRisk` feature-space optimization reformulation** (`0 ≤ lam`, under `P`-integrable
pointwise loss on `T.toRKBS`). -/
theorem sInf_realLRisk_add_smul_norm_rkbs (T : RKBSTriple X Ψ)
    {L : X × Y × ℝ → ℝ} (hL : ∀ z, 0 ≤ L z) (P : ProbabilityMeasure (X × Y))
    (hint : ∀ f : T.toRKBS, Integrable (fun z : X × Y ↦ L (z.1, z.2, f z.1))
      (P : Measure (X × Y)))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    sInf (Set.range fun f : T.toRKBS ↦ realLRisk L P (f : X → ℝ) + lam * ‖f‖) =
      sInf (Set.range fun μ : Ψ ↦ realLRisk L P (T.rkbsMap μ) + lam * ‖μ‖) := by
  have hlhs := iInf_lRisk_eq_ofReal_sInf_gen hL P hint (fun f : T.toRKBS ↦ norm_nonneg f) hlam
  have hrhs := iInf_lRisk_eq_ofReal_sInf_gen hL P (φ := T.rkbsMap)
    (fun μ ↦ by simpa only [T.coe_applyCLM] using hint (T.applyCLM μ)) norm_nonneg hlam
  have hs₁ : 0 ≤ sInf (Set.range fun f : T.toRKBS ↦ realLRisk L P (f : X → ℝ) + lam * ‖f‖) :=
    le_csInf (Set.range_nonempty _) (by
      rintro _ ⟨f, rfl⟩
      exact add_nonneg (realLRisk_nonneg hL P _) (mul_nonneg hlam (norm_nonneg f)))
  have hs₂ : 0 ≤ sInf (Set.range fun μ : Ψ ↦ realLRisk L P (T.rkbsMap μ) + lam * ‖μ‖) :=
    le_csInf (Set.range_nonempty _) (by
      rintro _ ⟨μ, rfl⟩
      exact add_nonneg (realLRisk_nonneg hL P _) (mul_nonneg hlam (norm_nonneg μ)))
  have hof := hlhs.symm.trans ((iInf_lRisk_add_smul_norm_rkbs T L P hlam).trans hrhs)
  rw [← ENNReal.toReal_ofReal hs₁, hof, ENNReal.toReal_ofReal hs₂]

/-- **Unscaled `realLRisk` feature-space optimization reformulation** (`lam = 1`, under
`P`-integrable pointwise loss on `T.toRKBS`). -/
theorem sInf_realLRisk_add_norm_rkbs (T : RKBSTriple X Ψ)
    {L : X × Y × ℝ → ℝ} (hL : ∀ z, 0 ≤ L z) (P : ProbabilityMeasure (X × Y))
    (hint : ∀ f : T.toRKBS, Integrable (fun z : X × Y ↦ L (z.1, z.2, f z.1))
      (P : Measure (X × Y))) :
    sInf (Set.range fun f : T.toRKBS ↦ realLRisk L P (f : X → ℝ) + ‖f‖) =
      sInf (Set.range fun μ : Ψ ↦ realLRisk L P (T.rkbsMap μ) + ‖μ‖) := by
  simpa only [one_mul] using sInf_realLRisk_add_smul_norm_rkbs T hL P hint zero_le_one

/-- **Bridge from extended `⨅` to real `sInf` under $\mathcal{B} \subset \mathfrak{L}^0(X)$ and
finite risk**: when every `f : T.toRKBS` is measurable with `lRisk L P f ≠ ⊤` and `0 ≤ lam`, both
`ℝ≥0∞` infima equal `ENNReal.ofReal` of the common real `realLRisk` `sInf`. -/
theorem iInf_lRisk_add_smul_norm_rkbs_eq_ofReal_sInf (T : RKBSTriple X Ψ)
    {L : X × Y × ℝ → ℝ} (hL : IsLossFunction L) (P : ProbabilityMeasure (X × Y))
    (hmeas : ∀ f : T.toRKBS, Measurable (f : X → ℝ))
    (hfin : ∀ f : T.toRKBS, lRisk L P (f : X → ℝ) ≠ ⊤) {lam : ℝ} (hlam : 0 ≤ lam) :
    (⨅ f : T.toRKBS, lRisk L P (f : X → ℝ) + ENNReal.ofReal (lam * ‖f‖)) =
      ENNReal.ofReal
        (sInf (Set.range fun μ : Ψ ↦ realLRisk L P (T.rkbsMap μ) + lam * ‖μ‖)) := by
  have hint : ∀ f : T.toRKBS, Integrable (fun z : X × Y ↦ L (z.1, z.2, f z.1))
      (P : Measure (X × Y)) := fun f ↦
    (integrable_loss_iff_lRisk_ne_top hL P (hmeas f)).mpr (hfin f)
  exact (iInf_lRisk_eq_ofReal_sInf_gen hL.nonneg P hint (fun f ↦ norm_nonneg f) hlam).trans
    (congrArg ENNReal.ofReal (sInf_realLRisk_add_smul_norm_rkbs T hL.nonneg P hint hlam))

end RealLRisk

end FeatureSpaceReformulation

/-! ### 3. Direct-Sum Optimization Reformulation -/

section DirectSumReformulation

variable {X : Type u} {ι : Type v} {Ψ : ι → Type w}
  [∀ i, NormedAddCommGroup (Ψ i)] [∀ i, NormedSpace ℝ (Ψ i)] [∀ i, CompleteSpace (Ψ i)]

/-- Sum RKBS triple $(\bigoplus_{i \in I}^p \mathcal{B}_i, \mathbf{s}, \mathcal{S})$ associated
with the coordinate RKBS triples `T.coordTriple` of `T : RKBSTriple X (lp Ψ p)` (`1 ≤ p < ∞`). -/
abbrev RKBSTriple.coordSumRKBSTriple {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : RKBSTriple X (lp Ψ p))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) :
    RKBSTriple X (lp (fun i ↦ (T.coordTriple i).toRKBS) p) :=
  sumRKBSTriple (fun i ↦ (T.coordTriple i).toRKBS) p q hp (T.memℓp_coordTriple_evalCLM q hp)

private theorem coordSumRKBSTriple_rkbsMap_directSumApplyCLM (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (T : RKBSTriple X (lp Ψ p)) (μ : lp Ψ p) :
    T.rkbsMap μ = (T.coordSumRKBSTriple q hp).rkbsMap (directSumApplyCLM p T.coordTriple μ) := by
  simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe] using
    LinearMap.congr_fun (T.coordTriple_rkbsMap_eq_comp q hp) μ

section ExtendedRisk

variable {Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Scaled `ℝ≥0∞` direct-sum optimization reformulation** (`1 ≤ p < ∞`): for any
`T : RKBSTriple X (lp Ψ p)` and `0 ≤ lam`, minimizing `lRisk L P (T.rkbsMap μ) +
ENNReal.ofReal (lam * ‖μ‖)` over `lp Ψ p` equals minimizing `lRisk L P (S g) +
ENNReal.ofReal (lam * ‖g‖)` over `lp (fun i ↦ (T.coordTriple i).toRKBS) p`. -/
theorem iInf_lRisk_add_smul_norm_directSum (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (T : RKBSTriple X (lp Ψ p)) (L : X × Y × ℝ → ℝ) (P : ProbabilityMeasure (X × Y))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (⨅ μ : lp Ψ p, lRisk L P (T.rkbsMap μ) + ENNReal.ofReal (lam * ‖μ‖)) =
      ⨅ g : lp (fun i ↦ (T.coordTriple i).toRKBS) p,
        lRisk L P ((T.coordSumRKBSTriple q hp).rkbsMap g) + ENNReal.ofReal (lam * ‖g‖) := by
  simp_rw [coordSumRKBSTriple_rkbsMap_directSumApplyCLM p q hp T]
  exact (iInf_ennreal_add_smul_norm_of_sInf_preimage
    (surjective_directSumApplyCLM p T.coordTriple)
    (sInf_norm_preimage_directSumApplyCLM p T.coordTriple)
    (fun g ↦ lRisk L P ((T.coordSumRKBSTriple q hp).rkbsMap g)) hlam).symm

/-- **Unscaled `ℝ≥0∞` direct-sum optimization reformulation** (`lam = 1`, `1 ≤ p < ∞`). -/
theorem iInf_lRisk_add_norm_directSum (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (T : RKBSTriple X (lp Ψ p)) (L : X × Y × ℝ → ℝ) (P : ProbabilityMeasure (X × Y)) :
    (⨅ μ : lp Ψ p, lRisk L P (T.rkbsMap μ) + ENNReal.ofReal ‖μ‖) =
      ⨅ g : lp (fun i ↦ (T.coordTriple i).toRKBS) p,
        lRisk L P ((T.coordSumRKBSTriple q hp).rkbsMap g) + ENNReal.ofReal ‖g‖ := by
  simpa only [one_mul] using iInf_lRisk_add_smul_norm_directSum p q hp T L P zero_le_one

/-- **Scaled `ℝ≥0∞` minimizer transfer from `lp Ψ p` to `lp (fun i ↦ (T.coordTriple i).toRKBS) p`**
(`1 ≤ p < ∞`, `0 ≤ lam`). -/
theorem isMinOn_lRisk_add_smul_norm_directSum_of_feature (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (T : RKBSTriple X (lp Ψ p)) (L : X × Y × ℝ → ℝ) (P : ProbabilityMeasure (X × Y))
    {lam : ℝ} (hlam : 0 ≤ lam) {μStar : lp Ψ p}
    (hmin : IsMinOn (fun μ : lp Ψ p ↦ lRisk L P (T.rkbsMap μ) + ENNReal.ofReal (lam * ‖μ‖))
      Set.univ μStar) :
    IsMinOn (fun g : lp (fun i ↦ (T.coordTriple i).toRKBS) p ↦
      lRisk L P ((T.coordSumRKBSTriple q hp).rkbsMap g) + ENNReal.ofReal (lam * ‖g‖))
      Set.univ (directSumApplyCLM p T.coordTriple μStar) := by
  refine isMinOn_ennreal_add_smul_norm_of_sInf_preimage
    (surjective_directSumApplyCLM p T.coordTriple)
    (sInf_norm_preimage_directSumApplyCLM p T.coordTriple)
    (fun g ↦ lRisk L P ((T.coordSumRKBSTriple q hp).rkbsMap g)) hlam
    (isMinOn_iff.mpr fun μ hμ ↦ ?_)
  simpa only [← coordSumRKBSTriple_rkbsMap_directSumApplyCLM p q hp T] using
    isMinOn_iff.mp hmin μ hμ

/-- **Unscaled `ℝ≥0∞` minimizer transfer on `lp` direct sums** (`lam = 1`, `1 ≤ p < ∞`). -/
theorem isMinOn_lRisk_add_norm_directSum_of_feature (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (T : RKBSTriple X (lp Ψ p)) (L : X × Y × ℝ → ℝ) (P : ProbabilityMeasure (X × Y))
    {μStar : lp Ψ p}
    (hmin : IsMinOn (fun μ : lp Ψ p ↦ lRisk L P (T.rkbsMap μ) + ENNReal.ofReal ‖μ‖)
      Set.univ μStar) :
    IsMinOn (fun g : lp (fun i ↦ (T.coordTriple i).toRKBS) p ↦
      lRisk L P ((T.coordSumRKBSTriple q hp).rkbsMap g) + ENNReal.ofReal ‖g‖)
      Set.univ (directSumApplyCLM p T.coordTriple μStar) := by
  simpa only [one_mul] using
    isMinOn_lRisk_add_smul_norm_directSum_of_feature p q hp T L P zero_le_one
      (by simpa only [one_mul] using hmin)

/-- **Conditional-distribution disintegration form for direct sums under
$\mathcal{B} \subset \mathfrak{L}^0(X)$** (`1 ≤ p < ∞`). -/
theorem iInf_condDistrib_lRisk_add_norm_directSum [StandardBorelSpace Y] [Nonempty Y]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (T : RKBSTriple X (lp Ψ p)) {L : X × Y × ℝ → ℝ} (hL : IsLossFunction L)
    (P : ProbabilityMeasure (X × Y)) (hmeas : ∀ f : T.toRKBS, Measurable (f : X → ℝ)) :
    (⨅ μ : lp Ψ p, lRisk L P (T.rkbsMap μ) + ENNReal.ofReal ‖μ‖) =
      ⨅ g : lp (fun i ↦ (T.coordTriple i).toRKBS) p,
        (∫⁻ x, ∫⁻ y, ENNReal.ofReal (L (x, y, (T.coordSumRKBSTriple q hp).rkbsMap g x))
          ∂(ProbabilityTheory.condDistrib Prod.snd Prod.fst (P : Measure (X × Y)) x)
          ∂((P : Measure (X × Y)).map Prod.fst)) + ENNReal.ofReal ‖g‖ := by
  rw [iInf_lRisk_add_norm_directSum p q hp T L P]
  refine iInf_congr fun g ↦ ?_
  obtain ⟨μ, rfl⟩ := surjective_directSumApplyCLM p T.coordTriple g
  have hg_meas : Measurable
      ((T.coordSumRKBSTriple q hp).rkbsMap (directSumApplyCLM p T.coordTriple μ)) := by
    rw [← coordSumRKBSTriple_rkbsMap_directSumApplyCLM p q hp T μ]
    exact hmeas (T.applyCLM μ)
  rw [lRisk_eq_lintegral_condDistrib hL P hg_meas]

end ExtendedRisk

section RealObjective

/-- **Scaled real `sInf` direct-sum optimization reformulation** (`1 ≤ p < ∞`, `0 ≤ lam`). -/
theorem sInf_realObj_add_smul_norm_directSum (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (T : RKBSTriple X (lp Ψ p)) {R : (X → ℝ) → ℝ}
    (hbdd : BddBelow (R '' Set.range T.rkbsMap)) {lam : ℝ} (hlam : 0 ≤ lam) :
    sInf (Set.range fun μ : lp Ψ p ↦ R (T.rkbsMap μ) + lam * ‖μ‖) =
      sInf (Set.range fun g : lp (fun i ↦ (T.coordTriple i).toRKBS) p ↦
        R ((T.coordSumRKBSTriple q hp).rkbsMap g) + lam * ‖g‖) := by
  obtain ⟨m, hm⟩ := hbdd
  have hbdd' : BddBelow (Set.range fun g : lp (fun i ↦ (T.coordTriple i).toRKBS) p ↦
      R ((T.coordSumRKBSTriple q hp).rkbsMap g)) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨g, rfl⟩
    obtain ⟨μ, rfl⟩ := surjective_directSumApplyCLM p T.coordTriple g
    change m ≤ R ((T.coordSumRKBSTriple q hp).rkbsMap (directSumApplyCLM p T.coordTriple μ))
    rw [← coordSumRKBSTriple_rkbsMap_directSumApplyCLM p q hp T μ]
    exact hm ⟨T.rkbsMap μ, ⟨μ, rfl⟩, rfl⟩
  simp_rw [coordSumRKBSTriple_rkbsMap_directSumApplyCLM p q hp T]
  exact (sInf_real_add_smul_norm_of_sInf_preimage
    (surjective_directSumApplyCLM p T.coordTriple)
    (sInf_norm_preimage_directSumApplyCLM p T.coordTriple)
    (fun g ↦ R ((T.coordSumRKBSTriple q hp).rkbsMap g)) hlam hbdd').symm

/-- **Unscaled real `sInf` direct-sum optimization reformulation** (`lam = 1`, `1 ≤ p < ∞`). -/
theorem sInf_realObj_add_norm_directSum (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (T : RKBSTriple X (lp Ψ p)) {R : (X → ℝ) → ℝ}
    (hbdd : BddBelow (R '' Set.range T.rkbsMap)) :
    sInf (Set.range fun μ : lp Ψ p ↦ R (T.rkbsMap μ) + ‖μ‖) =
      sInf (Set.range fun g : lp (fun i ↦ (T.coordTriple i).toRKBS) p ↦
        R ((T.coordSumRKBSTriple q hp).rkbsMap g) + ‖g‖) := by
  simpa only [one_mul] using sInf_realObj_add_smul_norm_directSum p q hp T hbdd zero_le_one

private theorem sInf_realLRisk_congr_rkbs {Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B₁ B₂ : RKBS X} (hB : B₁ = B₂) (L : X × Y × ℝ → ℝ) (P : ProbabilityMeasure (X × Y))
    (lam : ℝ) :
    sInf (Set.range fun f : B₁ ↦ realLRisk L P (f : X → ℝ) + lam * ‖f‖) =
      sInf (Set.range fun f : B₂ ↦ realLRisk L P (f : X → ℝ) + lam * ‖f‖) := by
  subst hB; rfl

/-- **Scaled `realLRisk` direct-sum optimization reformulation** (`1 ≤ p < ∞`, `0 ≤ lam`, under
`P`-integrable pointwise loss on `T.toRKBS`). -/
theorem sInf_realLRisk_add_smul_norm_directSum {Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (T : RKBSTriple X (lp Ψ p)) {L : X × Y × ℝ → ℝ} (hL : ∀ z, 0 ≤ L z)
    (P : ProbabilityMeasure (X × Y))
    (hint : ∀ f : T.toRKBS, Integrable (fun z : X × Y ↦ L (z.1, z.2, f z.1))
      (P : Measure (X × Y)))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    sInf (Set.range fun μ : lp Ψ p ↦ realLRisk L P (T.rkbsMap μ) + lam * ‖μ‖) =
      sInf (Set.range fun g : lp (fun i ↦ (T.coordTriple i).toRKBS) p ↦
        realLRisk L P ((T.coordSumRKBSTriple q hp).rkbsMap g) + lam * ‖g‖) := by
  have heq : T.toRKBS = (T.coordSumRKBSTriple q hp).toRKBS :=
    T.toRKBS_eq_sumRKBS_coordTriple q hp
  have hint_sum : ∀ f : (T.coordSumRKBSTriple q hp).toRKBS,
      Integrable (fun z : X × Y ↦ L (z.1, z.2, f z.1)) (P : Measure (X × Y)) := fun f ↦ by
    have hcoe : (f : X → ℝ) = ((T.toRKBS.isoOfEq heq).symm f : X → ℝ) := by
      rw [RKBS.isoOfEq_symm, RKBS.coe_isoOfEq]
    have hf_eq : (fun z : X × Y ↦ L (z.1, z.2, f z.1)) =
        fun z : X × Y ↦ L (z.1, z.2, ((T.toRKBS.isoOfEq heq).symm f) z.1) :=
      funext fun z ↦ congrArg (fun t ↦ L (z.1, z.2, t)) (congrFun hcoe z.1)
    rw [hf_eq]
    exact hint ((T.toRKBS.isoOfEq heq).symm f)
  rw [← sInf_realLRisk_add_smul_norm_rkbs T hL P hint hlam,
    ← sInf_realLRisk_add_smul_norm_rkbs (T.coordSumRKBSTriple q hp) hL P hint_sum hlam]
  exact sInf_realLRisk_congr_rkbs heq L P lam

/-- **Unscaled `realLRisk` direct-sum optimization reformulation** (`lam = 1`, `1 ≤ p < ∞`, under
`P`-integrable pointwise loss on `T.toRKBS`). -/
theorem sInf_realLRisk_add_norm_directSum {Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (T : RKBSTriple X (lp Ψ p)) {L : X × Y × ℝ → ℝ} (hL : ∀ z, 0 ≤ L z)
    (P : ProbabilityMeasure (X × Y))
    (hint : ∀ f : T.toRKBS, Integrable (fun z : X × Y ↦ L (z.1, z.2, f z.1))
      (P : Measure (X × Y))) :
    sInf (Set.range fun μ : lp Ψ p ↦ realLRisk L P (T.rkbsMap μ) + ‖μ‖) =
      sInf (Set.range fun g : lp (fun i ↦ (T.coordTriple i).toRKBS) p ↦
        realLRisk L P ((T.coordSumRKBSTriple q hp).rkbsMap g) + ‖g‖) := by
  simpa only [one_mul] using
    sInf_realLRisk_add_smul_norm_directSum p q hp T hL P hint zero_le_one

/-- **Scaled real minimizer transfer on `lp` direct sums** (`1 ≤ p < ∞`, `0 ≤ lam`). -/
theorem isMinOn_realObj_add_smul_norm_directSum_of_feature (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (T : RKBSTriple X (lp Ψ p)) (R : (X → ℝ) → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) {μStar : lp Ψ p}
    (hmin : IsMinOn (fun μ : lp Ψ p ↦ R (T.rkbsMap μ) + lam * ‖μ‖) Set.univ μStar) :
    IsMinOn (fun g : lp (fun i ↦ (T.coordTriple i).toRKBS) p ↦
      R ((T.coordSumRKBSTriple q hp).rkbsMap g) + lam * ‖g‖)
      Set.univ (directSumApplyCLM p T.coordTriple μStar) := by
  refine (isMinOn_real_add_smul_norm_of_sInf_preimage
    (surjective_directSumApplyCLM p T.coordTriple)
    (sInf_norm_preimage_directSumApplyCLM p T.coordTriple)
    (fun g ↦ R ((T.coordSumRKBSTriple q hp).rkbsMap g)) hlam
    (isMinOn_iff.mpr fun μ hμ ↦ ?_)).1
  simpa only [← coordSumRKBSTriple_rkbsMap_directSumApplyCLM p q hp T] using
    isMinOn_iff.mp hmin μ hμ

/-- **Unscaled real minimizer transfer on `lp` direct sums** (`lam = 1`, `1 ≤ p < ∞`). -/
theorem isMinOn_realObj_add_norm_directSum_of_feature (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (T : RKBSTriple X (lp Ψ p)) (R : (X → ℝ) → ℝ) {μStar : lp Ψ p}
    (hmin : IsMinOn (fun μ : lp Ψ p ↦ R (T.rkbsMap μ) + ‖μ‖) Set.univ μStar) :
    IsMinOn (fun g : lp (fun i ↦ (T.coordTriple i).toRKBS) p ↦
      R ((T.coordSumRKBSTriple q hp).rkbsMap g) + ‖g‖)
      Set.univ (directSumApplyCLM p T.coordTriple μStar) := by
  simpa only [one_mul] using
    isMinOn_realObj_add_smul_norm_directSum_of_feature p q hp T R zero_le_one
      (by simpa only [one_mul] using hmin)

end RealObjective

end DirectSumReformulation

/-! ### 4. Empirical Sample Risk, Dirac Sum RKBS, Representer Theorem, and Five-Step Chain -/

section SampleEmpiricalRisk

/-- Empirical sample risk $\mathcal{R}_{L, D}(f) = \frac{1}{n} \sum_{i=1}^n L(y_i, f(x_i))$ for a
loss `L : Y × ℝ → ℝ` and sample `d : Fin n → X × Y`. -/
def sampleEmpiricalRisk {X Y : Type*} {n : ℕ} (L : Y × ℝ → ℝ) (d : Fin n → X × Y)
    (f : X → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, L ((d i).2, f (d i).1)

theorem sampleEmpiricalRisk_def {X Y : Type*} {n : ℕ} (L : Y × ℝ → ℝ) (d : Fin n → X × Y)
    (f : X → ℝ) :
    sampleEmpiricalRisk L d f = (n : ℝ)⁻¹ * ∑ i : Fin n, L ((d i).2, f (d i).1) := by rfl

@[simp, grind =]
theorem sampleEmpiricalRisk_apply {X Y : Type*} {n : ℕ} (L : Y × ℝ → ℝ) (d : Fin n → X × Y)
    (f : X → ℝ) :
    sampleEmpiricalRisk L d f = (n : ℝ)⁻¹ * ∑ i : Fin n, L ((d i).2, f (d i).1) := by rfl

theorem sampleEmpiricalRisk_nonneg {X Y : Type*} {n : ℕ} {L : Y × ℝ → ℝ}
    (hL : ∀ y t, 0 ≤ L (y, t)) (d : Fin n → X × Y) (f : X → ℝ) :
    0 ≤ sampleEmpiricalRisk L d f :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ hL (d i).2 (f (d i).1))

/-- Exact agreement between `sampleEmpiricalRisk L d f` and `empiricalLRisk` on `X × Y × ℝ`. -/
theorem empiricalLRisk_prod_snd_eq_sampleEmpiricalRisk {X Y : Type*} {n : ℕ}
    (L : Y × ℝ → ℝ) (d : Fin n → X × Y) (f : X → ℝ) :
    empiricalLRisk (fun z : X × Y × ℝ ↦ L (z.2.1, z.2.2)) d f = sampleEmpiricalRisk L d f := by
  rw [empiricalLRisk_def, sampleEmpiricalRisk_def]

/-- Agreement between `lRisk` under `empiricalMeasure d` and `ENNReal.ofReal (sampleEmpiricalRisk)`
whenever `L` is measurable and nonnegative and `f` is measurable. -/
theorem lRisk_empiricalMeasure_eq_ofReal_sampleEmpiricalRisk {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ} [NeZero n] {L : Y × ℝ → ℝ}
    (hmeasL : Measurable L) (hnn : ∀ y t, 0 ≤ L (y, t)) (d : Fin n → X × Y)
    {f : X → ℝ} (hf : Measurable f) :
    lRisk (fun z : X × Y × ℝ ↦ L (z.2.1, z.2.2)) (empiricalMeasure d) f =
      ENNReal.ofReal (sampleEmpiricalRisk L d f) := by
  have hloss : IsLossFunction (fun z : X × Y × ℝ ↦ L (z.2.1, z.2.2)) :=
    isLossFunction_iff.mpr ⟨hmeasL.comp measurable_snd, fun z ↦ hnn z.2.1 z.2.2⟩
  rw [lRisk_empiricalMeasure hloss d hf, empiricalLRisk_prod_snd_eq_sampleEmpiricalRisk]

/-- Agreement between `realLRisk` under `empiricalMeasure d` and `sampleEmpiricalRisk` whenever `L`
is measurable and nonnegative and `f` is measurable. -/
theorem realLRisk_empiricalMeasure_eq_sampleEmpiricalRisk {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ} [NeZero n] {L : Y × ℝ → ℝ}
    (hmeasL : Measurable L) (hnn : ∀ y t, 0 ≤ L (y, t)) (d : Fin n → X × Y)
    {f : X → ℝ} (hf : Measurable f) :
    realLRisk (fun z : X × Y × ℝ ↦ L (z.2.1, z.2.2)) (empiricalMeasure d) f =
      sampleEmpiricalRisk L d f := by
  have hloss : IsLossFunction (fun z : X × Y × ℝ ↦ L (z.2.1, z.2.2)) :=
    isLossFunction_iff.mpr ⟨hmeasL.comp measurable_snd, fun z ↦ hnn z.2.1 z.2.2⟩
  rw [realLRisk_empiricalMeasure hloss d hf, empiricalLRisk_prod_snd_eq_sampleEmpiricalRisk]

/-- Feature-space evaluation of `sampleEmpiricalRisk` on `(integralRKBSTriple σ).rkbsMap μ` plus
`lam * ‖μ‖` coincides identically with `measureEmpiricalObjective`. -/
theorem sampleEmpiricalRisk_integralRKBSTriple_add_norm_eq {X Ω Y : Type*}
    [MetricSpace X] [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {n : ℕ} (σ : C(X × Ω, ℝ)) (L : Y × ℝ → ℝ) (d : Fin n → X × Y) (lam : ℝ)
    (μ : RadonSignedMeasure Ω) :
    sampleEmpiricalRisk L d ((integralRKBSTriple σ).rkbsMap μ) + lam * ‖μ‖ =
      measureEmpiricalObjective (fun i ↦ σ.curry (d i).1) L (fun i ↦ (d i).2) lam μ := by
  rw [sampleEmpiricalRisk_def, measureEmpiricalObjective_def]; rfl

private theorem exists_lower_bound_of_convexOn_coercive {g : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ g) (hcoerc : Tendsto g (cocompact ℝ) atTop) :
    ∃ m : ℝ, ∀ t : ℝ, m ≤ g t := by
  have hcont : Continuous g := hconv.locallyLipschitz.continuous
  obtain ⟨K, hK_comp, hK_sub⟩ := mem_cocompact.mp ((tendsto_atTop.mp hcoerc) (g 0))
  obtain ⟨t₀, -, ht₀_min⟩ :=
    (hK_comp.insert 0).exists_isMinOn (Set.insert_nonempty 0 K) hcont.continuousOn
  refine ⟨g t₀, fun t ↦ ?_⟩
  by_cases ht : t ∈ insert (0 : ℝ) K
  · exact ht₀_min ht
  · exact (ht₀_min (Set.mem_insert 0 K)).trans
      (hK_sub fun hmem ↦ ht (Set.mem_insert_of_mem 0 hmem))

/-- Global lower boundedness of `sampleEmpiricalRisk L d` whenever `t ↦ L (y, t)` is convex and
coercive on `ℝ` for every `y : Y`. -/
theorem exists_forall_le_sampleEmpiricalRisk {X Y : Type*} {n : ℕ}
    {L : Y × ℝ → ℝ} (hconv : ∀ y : Y, ConvexOn ℝ Set.univ (fun t ↦ L (y, t)))
    (hcoerc : ∀ y : Y, Tendsto (fun t ↦ L (y, t)) (cocompact ℝ) atTop) (d : Fin n → X × Y) :
    ∃ m : ℝ, ∀ f : X → ℝ, m ≤ sampleEmpiricalRisk L d f := by
  choose m hm using fun i : Fin n ↦
    exists_lower_bound_of_convexOn_coercive (hconv (d i).2) (hcoerc (d i).2)
  exact ⟨(n : ℝ)⁻¹ * ∑ i : Fin n, m i, fun f ↦
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hm i (f (d i).1))
      (inv_nonneg.mpr (Nat.cast_nonneg n))⟩

end SampleEmpiricalRisk

section DiracSumAndRepresenter

variable {X Ω : Type*} [MetricSpace X]
  [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

/-- Uniform `ℓ^∞` evaluation bound `(ev_x^i)_{i : ι} ∈ ℓ^∞` for any indexed family of `1`-norm
RKBSs `i ↦ pNormRKBSOne σ (π i)` over any index type `ι`. -/
theorem memℓp_pNormRKBSOne_evalCLM {ι : Type*} (σ : C(X × Ω, ℝ))
    (π : ι → ProbabilityMeasure Ω) (x : X) :
    Memℓp (fun i : ι ↦ (pNormRKBSOne σ (π i)).evalCLM x) ∞ := by
  refine memℓp_infty ⟨‖σ.curry x‖, ?_⟩
  rintro _ ⟨i, rfl⟩
  refine ((pNormRKBSTripleOne σ (π i)).norm_evalCLM_le x).trans ?_
  rw [pNormRKBSTripleOne_def, pNormRKBSTriple_featureMap, pNormFeatureMap_def,
    LinearIsometryEquiv.norm_map, continuousToLp_def]
  calc ‖ContinuousMap.toLp ∞ (π i : Measure Ω) ℝ (σ.curry x)‖
      ≤ ‖(ContinuousMap.toLp ∞ (π i : Measure Ω) ℝ :
          C(Ω, ℝ) →L[ℝ] Lp ℝ ∞ (π i : Measure Ω))‖ * ‖σ.curry x‖ :=
        (ContinuousMap.toLp ∞ (π i : Measure Ω) ℝ).le_opNorm (σ.curry x)
    _ ≤ (measureUnivNNReal (π i : Measure Ω) ^ (∞ : ℝ≥0∞).toReal⁻¹ : ℝ≥0) * ‖σ.curry x‖ :=
        mul_le_mul_of_nonneg_right (ContinuousMap.toLp_norm_le (π i : Measure Ω)) (norm_nonneg _)
    _ = ‖σ.curry x‖ := by simp

/-- Finite-index `ℓ^∞` evaluation bound for `j ↦ pNormRKBSOne σ (MeasureTheory.diracProba (w j))`.
-/
theorem memℓp_dirac_pNormRKBSOne_evalCLM {K : ℕ} (σ : C(X × Ω, ℝ)) (w : Fin K → Ω) (x : X) :
    Memℓp (fun j : Fin K ↦ (pNormRKBSOne σ (MeasureTheory.diracProba (w j))).evalCLM x) ∞ :=
  Memℓp.all _

/-- Canonical atom section $x \mapsto \sigma(x, w_0)$ in $\mathcal{L}_\sigma^1(\delta_{w_0})$. -/
def diracAtomSection (σ : C(X × Ω, ℝ)) (w₀ : Ω) :
    pNormRKBSOne σ (MeasureTheory.diracProba w₀) :=
  (pNormRKBSTripleOne σ (MeasureTheory.diracProba w₀)).applyCLM
    (continuousToLp (ν := (MeasureTheory.diracProba w₀ : Measure Ω)) (q := 1) 1)

theorem diracAtomSection_def (σ : C(X × Ω, ℝ)) (w₀ : Ω) :
    diracAtomSection σ w₀ =
      (pNormRKBSTripleOne σ (MeasureTheory.diracProba w₀)).applyCLM
        (continuousToLp (ν := (MeasureTheory.diracProba w₀ : Measure Ω)) (q := 1) 1) := by rfl

@[simp, grind =]
theorem diracAtomSection_apply (σ : C(X × Ω, ℝ)) (w₀ : Ω) (x : X) :
    diracAtomSection σ w₀ x = σ (x, w₀) := by
  change (pNormRKBSTripleOne σ (MeasureTheory.diracProba w₀)).featureMap x
    (continuousToLp (ν := (MeasureTheory.diracProba w₀ : Measure Ω)) (q := 1) 1) = σ (x, w₀)
  rw [pNormRKBSTripleOne_def, pNormRKBSTriple_featureMap, pNormFeatureMap_apply]
  have hae : (fun w ↦ σ (x, w) *
      (continuousToLp (ν := (MeasureTheory.diracProba w₀ : Measure Ω)) (q := 1) 1 : Ω → ℝ) w)
      =ᵐ[(MeasureTheory.diracProba w₀ : Measure Ω)] fun w ↦ σ (x, w) := by
    filter_upwards
      [coeFn_continuousToLp (ν := (MeasureTheory.diracProba w₀ : Measure Ω)) (q := 1) 1]
      with w hw
    rw [hw, ContinuousMap.one_apply, mul_one]
  rw [integral_congr_ae hae]
  exact integral_dirac (fun w ↦ σ (x, w)) w₀

@[simp]
theorem coe_diracAtomSection (σ : C(X × Ω, ℝ)) (w₀ : Ω) :
    (diracAtomSection σ w₀ : X → ℝ) = fun x ↦ σ (x, w₀) :=
  funext (diracAtomSection_apply σ w₀)

/-- RKBS triple for the finite Dirac `ℓ^1`-sum $\sum_{j \in [K]} \mathcal{L}_\sigma^1(\delta_{w_j})$
associated with centers `w : Fin K → Ω`. -/
def diracSumRKBSTriple {K : ℕ} (σ : C(X × Ω, ℝ)) (w : Fin K → Ω) :
    RKBSTriple X (lp (fun j : Fin K ↦ pNormRKBSOne σ (MeasureTheory.diracProba (w j))) 1) :=
  sumRKBSTripleOne (fun j : Fin K ↦ pNormRKBSOne σ (MeasureTheory.diracProba (w j)))
    (memℓp_dirac_pNormRKBSOne_evalCLM σ w)

theorem diracSumRKBSTriple_def {K : ℕ} (σ : C(X × Ω, ℝ)) (w : Fin K → Ω) :
    diracSumRKBSTriple σ w =
      sumRKBSTripleOne (fun j : Fin K ↦ pNormRKBSOne σ (MeasureTheory.diracProba (w j)))
        (memℓp_dirac_pNormRKBSOne_evalCLM σ w) := by rfl

/-- Finite Dirac `ℓ^1`-sum RKBS $\sum_{j \in [K]} \mathcal{L}_\sigma^1(\delta_{w_j})$ associated
with `σ : C(X × Ω, ℝ)` and centers `w : Fin K → Ω`. -/
def diracSumRKBS {K : ℕ} (σ : C(X × Ω, ℝ)) (w : Fin K → Ω) : RKBS X :=
  sumRKBSOne (fun j : Fin K ↦ pNormRKBSOne σ (MeasureTheory.diracProba (w j)))
    (memℓp_dirac_pNormRKBSOne_evalCLM σ w)

theorem diracSumRKBS_def {K : ℕ} (σ : C(X × Ω, ℝ)) (w : Fin K → Ω) :
    diracSumRKBS σ w =
      sumRKBSOne (fun j : Fin K ↦ pNormRKBSOne σ (MeasureTheory.diracProba (w j)))
        (memℓp_dirac_pNormRKBSOne_evalCLM σ w) := by rfl

@[grind =]
theorem diracSumRKBSTriple_rkbsMap_apply {K : ℕ} (σ : C(X × Ω, ℝ)) (w : Fin K → Ω)
    (h : lp (fun j : Fin K ↦ pNormRKBSOne σ (MeasureTheory.diracProba (w j))) 1) (x : X) :
    (diracSumRKBSTriple σ w).rkbsMap h x = ∑ j : Fin K, h j x := by
  change (sumRKBSTriple (fun j : Fin K ↦ pNormRKBSOne σ (MeasureTheory.diracProba (w j))) 1 ∞
    ENNReal.one_ne_top (memℓp_dirac_pNormRKBSOne_evalCLM σ w)).rkbsMap h x = _
  rw [sumRKBSTriple_rkbsMap_apply, tsum_fintype]

private theorem iotaLp_diracProba_smul_one (w₀ : Ω) (a : ℝ) :
    RadonSignedMeasure.iotaLp (MeasureTheory.diracProba w₀ : Measure Ω)
      (a • continuousToLp (ν := (MeasureTheory.diracProba w₀ : Measure Ω)) (q := 1) 1) =
      a • RadonSignedMeasure.dirac w₀ := by
  apply (signedRieszMarkovEquiv (K := Ω)).symm.injective
  ext g
  rw [map_smul, map_smul, map_smul, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    signedRieszMarkovEquiv_symm_iotaLp, signedRieszMarkovEquiv_symm_dirac]
  congr 1
  have hae : (fun w ↦ g w *
      (continuousToLp (ν := (MeasureTheory.diracProba w₀ : Measure Ω)) (q := 1) 1 : Ω → ℝ) w)
      =ᵐ[(MeasureTheory.diracProba w₀ : Measure Ω)] g := by
    filter_upwards
      [coeFn_continuousToLp (ν := (MeasureTheory.diracProba w₀ : Measure Ω)) (q := 1) 1]
      with w hw
    rw [hw, ContinuousMap.one_apply, mul_one]
  rw [integral_congr_ae hae]
  exact integral_dirac g w₀

private theorem norm_lp_one_fintype {α : Type*} [Fintype α] {E : α → Type*}
    [∀ a, NormedAddCommGroup (E a)] (u : lp E 1) : ‖u‖ = ∑ a : α, ‖u a‖ := by
  have hsum : HasSum (fun a : α ↦ ‖u a‖) ‖u‖ := by
    simpa using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) u
  exact hsum.unique (hasSum_fintype _)

private theorem coeFn_sum_lp {α β : Type*} {E : β → Type*} {p : ℝ≥0∞}
    [∀ b, NormedAddCommGroup (E b)] (s : Finset α) (f : α → lp E p) (b : β) :
    (∑ a ∈ s, f a) b = ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert hat]

private theorem norm_sum_single_emb_lp_one {K : ℕ} {ι : Type*} [DecidableEq ι]
    (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)] (emb : Fin K ↪ ι)
    (u : lp (fun j : Fin K ↦ E (emb j)) 1) :
    ‖∑ j : Fin K, lp.single (E := E) 1 (emb j) (u j)‖ = ‖u‖ := by
  set v : lp E 1 := ∑ j : Fin K, lp.single (E := E) 1 (emb j) (u j)
  have hv_in : ∀ j : Fin K, v (emb j) = u j := fun j ↦ by
    rw [coeFn_sum_lp, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; rw [lp.single_apply, Pi.single_eq_of_ne (emb.injective.ne hkj).symm]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hv_out : ∀ i ∉ Finset.univ.map emb, ‖v i‖ = 0 := fun i hi ↦ by
    have hvi : v i = 0 := by
      rw [coeFn_sum_lp]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : i ≠ emb j := fun heq ↦ hi (heq ▸ Finset.mem_map_of_mem emb (Finset.mem_univ j))
      rw [lp.single_apply, Pi.single_eq_of_ne hne]
    rw [hvi, norm_zero]
  have hsum_v : HasSum (fun i : ι ↦ ‖v i‖) ‖v‖ := by
    simpa using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) v
  rw [hsum_v.unique (hasSum_sum_of_ne_finset_zero hv_out), Finset.sum_map, norm_lp_one_fintype u]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hv_in j]

private theorem pullbackIso_radonL1DirectSumSetEquiv_eq (σ : C(X × Ω, ℝ))
    (F : Set (ProbabilityMeasure Ω)) (hF : MeasureTheory.IsMaximalMutuallySingularProbFamily F) :
    (integralRKBSTriple σ).pullbackIso (MeasureTheory.radonL1DirectSumSetEquiv F hF) =
      directSumTripleOfFamily 1 ∞ ENNReal.one_ne_top
        (fun i : F ↦ pNormRKBSTripleOne σ i.1) (memℓp_pNormRKBSOne_evalCLM σ Subtype.val) := by
  ext x g
  have hlhs : ((integralRKBSTriple σ).pullbackIso
      (MeasureTheory.radonL1DirectSumSetEquiv F hF)).featureMap x g =
      ∑' i : F, ∫ w, σ (x, w) * (g i : Ω → ℝ) w ∂(i.1 : Measure Ω) := by
    rw [RKBSTriple.pullbackIso_featureMap_apply, integralRKBSTriple_featureMap,
      integralFeatureMap_apply, MeasureTheory.radonL1DirectSumSetEquiv_def,
      MeasureTheory.signedRieszMarkovEquiv_symm_radonL1DirectSumEquiv_apply]
    rfl
  have hrhs : (directSumTripleOfFamily 1 ∞ ENNReal.one_ne_top
      (fun i : F ↦ pNormRKBSTripleOne σ i.1)
      (memℓp_pNormRKBSOne_evalCLM σ Subtype.val)).featureMap x g =
      ∑' i : F, ∫ w, σ (x, w) * (g i : Ω → ℝ) w ∂(i.1 : Measure Ω) :=
    (directSumTripleOfFamily_featureMap_apply 1 ∞ ENNReal.one_ne_top
      (fun i : F ↦ pNormRKBSTripleOne σ i.1)
      (memℓp_pNormRKBSOne_evalCLM σ Subtype.val) x g).trans
      (tsum_congr fun i ↦ by
        rw [pNormRKBSTripleOne_def, pNormRKBSTriple_featureMap, pNormFeatureMap_apply])
  exact hlhs.trans hrhs.symm

/-- Every finite Dirac `ℓ^1`-sum RKBS `diracSumRKBS σ w` embeds as a linear subspace into
`integralRKBS σ`. -/
theorem diracSumRKBS_toSubmodule_le_integralRKBS {K : ℕ} (σ : C(X × Ω, ℝ)) (w : Fin K → Ω) :
    (diracSumRKBS σ w).toSubmodule ≤ (integralRKBS σ).toSubmodule := by
  intro f hf
  obtain ⟨h, rfl⟩ := (diracSumRKBSTriple σ w).mem_toRKBS_toSubmodule_iff f |>.mp hf
  choose u hu using fun j : Fin K ↦
    (pNormRKBSTripleOne σ (MeasureTheory.diracProba (w j))).mem_toRKBS_toSubmodule_iff _ |>.mp
      (h j).mem_toSubmodule
  rw [mem_integralRKBS_toSubmodule_iff]
  refine ⟨∑ j : Fin K,
    RadonSignedMeasure.iotaLp (MeasureTheory.diracProba (w j) : Measure Ω) (u j), fun x ↦ ?_⟩
  rw [diracSumRKBSTriple_rkbsMap_apply, map_sum, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : h j x = ∫ ω, σ (x, ω) * (u j : Ω → ℝ) ω
      ∂(MeasureTheory.diracProba (w j) : Measure Ω) :=
    (congrFun (hu j) x).symm.trans
      (by rw [pNormRKBSTripleOne_def, pNormRKBSTriple_rkbsMap_apply])
  exact hj.trans
    (signedRieszMarkovEquiv_symm_iotaLp
      (MeasureTheory.diracProba (w j) : Measure Ω) (u j) (σ.curry x)).symm

/-- Contractive norm inequality $\lVert f \rVert_{\mathcal{F}_\sigma(\mathcal{X}, \Omega)} \le
\lVert f \rVert_{\sum_{j \in [K]} \mathcal{L}_\sigma^1(\delta_{w_j})}$ for every
`f : diracSumRKBS σ w`. -/
theorem norm_integralRKBS_le_norm_diracSumRKBS {K : ℕ} (σ : C(X × Ω, ℝ)) (w : Fin K → Ω)
    (f : diracSumRKBS σ w) :
    ‖(⟨(f : X → ℝ), diracSumRKBS_toSubmodule_le_integralRKBS σ w f.mem_toSubmodule⟩ :
        integralRKBS σ)‖ ≤ ‖f‖ := by
  rcases Nat.eq_zero_or_pos K with rfl | hK_pos
  · have hf0 : f = 0 := by
      obtain ⟨h, rfl⟩ := (diracSumRKBSTriple σ w).surjective_applyCLM f
      apply RKBS.coe_ext; intro x
      change (diracSumRKBSTriple σ w).rkbsMap h x = 0
      rw [diracSumRKBSTriple_rkbsMap_apply]; simp
    subst hf0
    have h0 : (⟨((0 : diracSumRKBS σ w) : X → ℝ),
        diracSumRKBS_toSubmodule_le_integralRKBS σ w (0 : diracSumRKBS σ w).mem_toSubmodule⟩ :
          integralRKBS σ) = 0 := RKBS.coe_ext fun _ ↦ rfl
    rw [h0, norm_zero, norm_zero]
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨h, hh_eq, hh_lt⟩ :=
      (diracSumRKBSTriple σ w).exists_rkbsMap_eq_and_norm_lt f (half_pos hε)
    have hδ : 0 < (ε / 2) / (K : ℝ) := div_pos (half_pos hε) (Nat.cast_pos.mpr hK_pos)
    choose u hu_eq hu_lt using fun j : Fin K ↦
      (pNormRKBSTripleOne σ (MeasureTheory.diracProba (w j))).exists_rkbsMap_eq_and_norm_lt
        (h j) hδ
    let μ : RadonSignedMeasure Ω :=
      ∑ j : Fin K, RadonSignedMeasure.iotaLp (MeasureTheory.diracProba (w j) : Measure Ω) (u j)
    have hμ_app : (integralRKBSTriple σ).applyCLM μ =
        (⟨(f : X → ℝ), diracSumRKBS_toSubmodule_le_integralRKBS σ w f.mem_toSubmodule⟩ :
          integralRKBS σ) := by
      apply RKBS.coe_ext; intro x
      change signedRieszMarkovEquiv.symm μ (σ.curry x) = f x
      have hfx : f x = ∑ j : Fin K, h j x :=
        (congrFun hh_eq x).symm.trans (diracSumRKBSTriple_rkbsMap_apply σ w h x)
      rw [hfx, map_sum, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : ∫ ω, σ (x, ω) * (u j : Ω → ℝ) ω
          ∂(MeasureTheory.diracProba (w j) : Measure Ω) = h j x :=
        (by rw [pNormRKBSTripleOne_def, pNormRKBSTriple_rkbsMap_apply] :
          (pNormRKBSTripleOne σ (MeasureTheory.diracProba (w j))).rkbsMap (u j) x = _).symm.trans
          (congrFun (hu_eq j) x)
      exact (signedRieszMarkovEquiv_symm_iotaLp
        (MeasureTheory.diracProba (w j) : Measure Ω) (u j) (σ.curry x)).trans hj
    have hsum_u : ∑ j : Fin K, ‖u j‖ < ‖h‖ + ε / 2 := by
      have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
      have hlt_sum : ∑ j : Fin K, ‖u j‖ < ∑ j : Fin K, (‖h j‖ + (ε / 2) / (K : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hK_pos⟩, Finset.mem_univ _⟩ fun j _ ↦ hu_lt j
      rwa [Finset.sum_add_distrib, ← norm_lp_one_fintype h, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hK_ne] at hlt_sum
    calc ‖(⟨(f : X → ℝ), diracSumRKBS_toSubmodule_le_integralRKBS σ w f.mem_toSubmodule⟩ :
            integralRKBS σ)‖
        = ‖(integralRKBSTriple σ).applyCLM μ‖ := congrArg norm hμ_app.symm
      _ ≤ ‖μ‖ := (integralRKBSTriple σ).norm_applyCLM_apply_le μ
      _ ≤ ∑ j : Fin K,
            ‖RadonSignedMeasure.iotaLp (MeasureTheory.diracProba (w j) : Measure Ω) (u j)‖ :=
          norm_sum_le Finset.univ _
      _ = ∑ j : Fin K, ‖u j‖ := Finset.sum_congr rfl fun j _ ↦ LinearIsometry.norm_map _ _
      _ < ‖h‖ + ε / 2 := hsum_u
      _ < (‖f‖ + ε / 2) + ε / 2 := add_lt_add_of_lt_of_le hh_lt le_rfl
      _ = ‖f‖ + ε := by ring

section CompactInputRepresenter

/-- **Five-step optimization reformulation and sparse minimizer transfer chain**: for compact metric
spaces `X` and `Ω` (`Ω` Borel measurable), `σ : C(X × Ω, ℝ)`, sample `d : Fin n → X × Y`,
loss `L : Y × ℝ → ℝ` convex and coercive in its second entry, and `lam > 0`, there exist a sparse
width `K : ℕ`, pairwise distinct centers `w : Fin K → Ω`, and nonzero weights `a : Fin K → ℝ` such
that for every maximal mutually singular probability family `F` on `Ω` extending
`{diracProba (w j) | j}`, all five regularized empirical optimization problems (over
`RadonSignedMeasure Ω`, `⨁_{i ∈ F}^1 L^1(i)`, `⨁_{i ∈ F}^1 L_σ^1(i)`,
`⨁_{j ∈ [K]}^1 L_σ^1(δ_{w_j})`, and `diracSumRKBS σ w`) share the exact same global infimum and
transfer the sparse minimizer explicitly across all five spaces with common norm `∑ j, |a j|`. -/
theorem representer_five_step_chain {Y : Type*} {n : ℕ}
    (σ : C(X × Ω, ℝ)) (d : Fin n → X × Y) (L : Y × ℝ → ℝ)
    (hconv : ∀ y : Y, ConvexOn ℝ Set.univ (fun t ↦ L (y, t)))
    (hcoerc : ∀ y : Y, Tendsto (fun t ↦ L (y, t)) (cocompact ℝ) atTop)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ (K : ℕ) (w : Fin K → Ω) (a : Fin K → ℝ),
      Pairwise (fun j₁ j₂ ↦ w j₁ ≠ w j₂) ∧
      MeasureTheory.IsMutuallySingularProbFamily
        (Set.range fun j : Fin K ↦ MeasureTheory.diracProba (w j)) ∧
      (∀ j : Fin K, a j ≠ 0) ∧
      ∀ (F : Set (ProbabilityMeasure Ω))
        (hsub : Set.range (fun j : Fin K ↦ MeasureTheory.diracProba (w j)) ⊆ F)
        (hF : MeasureTheory.IsMaximalMutuallySingularProbFamily F),
        let Θ := MeasureTheory.radonL1DirectSumSetEquiv F hF
        let S_F := sumRKBSTripleOne (fun i : F ↦ pNormRKBSOne σ i.1)
          (memℓp_pNormRKBSOne_evalCLM σ Subtype.val)
        let μStar : RadonSignedMeasure Ω := ∑ j : Fin K, a j • RadonSignedMeasure.dirac (w j)
        let gStar : lp (fun i : F ↦ Lp ℝ 1 (i.1 : Measure Ω)) 1 := Θ.symm μStar
        let hStarF : lp (fun i : F ↦ pNormRKBSOne σ i.1) 1 :=
          directSumApplyCLM 1 (fun i : F ↦ pNormRKBSTripleOne σ i.1) gStar
        let hStarK : lp (fun j : Fin K ↦ pNormRKBSOne σ (MeasureTheory.diracProba (w j))) 1 :=
          ⟨fun j ↦ a j • diracAtomSection σ (w j), Memℓp.all _⟩
        let fStar : diracSumRKBS σ w := (diracSumRKBSTriple σ w).applyCLM hStarK
        let I₁ := sInf (Set.range fun μ : RadonSignedMeasure Ω ↦
          sampleEmpiricalRisk L d ((integralRKBSTriple σ).rkbsMap μ) + lam * ‖μ‖)
        let I₂ := sInf (Set.range fun g : lp (fun i : F ↦ Lp ℝ 1 (i.1 : Measure Ω)) 1 ↦
          sampleEmpiricalRisk L d ((integralRKBSTriple σ).rkbsMap (Θ g)) + lam * ‖g‖)
        let I₃ := sInf (Set.range fun h : lp (fun i : F ↦ pNormRKBSOne σ i.1) 1 ↦
          sampleEmpiricalRisk L d (S_F.rkbsMap h) + lam * ‖h‖)
        let I₄ := sInf (Set.range
          fun h : lp (fun j : Fin K ↦ pNormRKBSOne σ (MeasureTheory.diracProba (w j))) 1 ↦
            sampleEmpiricalRisk L d ((diracSumRKBSTriple σ w).rkbsMap h) + lam * ‖h‖)
        let I₅ := sInf (Set.range fun f : diracSumRKBS σ w ↦
          sampleEmpiricalRisk L d (f : X → ℝ) + lam * ‖f‖)
        I₁ = I₂ ∧ I₂ = I₃ ∧ I₃ = I₄ ∧ I₄ = I₅ ∧
        IsMinOn (fun μ : RadonSignedMeasure Ω ↦
          sampleEmpiricalRisk L d ((integralRKBSTriple σ).rkbsMap μ) + lam * ‖μ‖) Set.univ μStar ∧
        IsMinOn (fun g : lp (fun i : F ↦ Lp ℝ 1 (i.1 : Measure Ω)) 1 ↦
          sampleEmpiricalRisk L d ((integralRKBSTriple σ).rkbsMap (Θ g)) + lam * ‖g‖)
          Set.univ gStar ∧
        IsMinOn (fun h : lp (fun i : F ↦ pNormRKBSOne σ i.1) 1 ↦
          sampleEmpiricalRisk L d (S_F.rkbsMap h) + lam * ‖h‖) Set.univ hStarF ∧
        IsMinOn (fun h : lp (fun j : Fin K ↦ pNormRKBSOne σ (MeasureTheory.diracProba (w j))) 1 ↦
          sampleEmpiricalRisk L d ((diracSumRKBSTriple σ w).rkbsMap h) + lam * ‖h‖)
          Set.univ hStarK ∧
        IsMinOn (fun f : diracSumRKBS σ w ↦
          sampleEmpiricalRisk L d (f : X → ℝ) + lam * ‖f‖) Set.univ fStar ∧
        (∀ j : Fin K, gStar ⟨MeasureTheory.diracProba (w j), hsub ⟨j, rfl⟩⟩ =
          a j • continuousToLp (ν := (MeasureTheory.diracProba (w j) : Measure Ω)) (q := 1) 1) ∧
        (∀ i : F, i.1 ∉ Set.range (fun j : Fin K ↦ MeasureTheory.diracProba (w j)) →
          gStar i = 0) ∧
        (∀ j : Fin K, hStarF ⟨MeasureTheory.diracProba (w j), hsub ⟨j, rfl⟩⟩ =
          a j • diracAtomSection σ (w j)) ∧
        (∀ i : F, i.1 ∉ Set.range (fun j : Fin K ↦ MeasureTheory.diracProba (w j)) →
          hStarF i = 0) ∧
        (fStar : X → ℝ) = (fun x ↦ ∑ j : Fin K, a j * σ (x, w j)) ∧
        ‖μStar‖ = ∑ j : Fin K, |a j| ∧
        ‖gStar‖ = ∑ j : Fin K, |a j| ∧
        ‖hStarF‖ = ∑ j : Fin K, |a j| ∧
        ‖hStarK‖ = ∑ j : Fin K, |a j| ∧
        ‖fStar‖ = ∑ j : Fin K, |a j| := by
  obtain ⟨K, w, a, hw_pair, hw_sing, ha_ne, hμ_norm, hμ_min_raw⟩ :=
    exists_sparse_dirac_minimizer_radonSignedMeasure
      (fun i ↦ σ.curry (d i).1) L hconv hcoerc (fun i ↦ (d i).2) hlam
  have hrange_sing : MeasureTheory.IsMutuallySingularProbFamily
      (Set.range fun j : Fin K ↦ MeasureTheory.diracProba (w j)) :=
    (MeasureTheory.isMutuallySingularIndexed_iff_injective_and_range.mp hw_sing).2
  refine ⟨K, w, a, hw_pair, hrange_sing, ha_ne, fun F hsub hF ↦ ?_⟩
  classical
  intro Θ S_F μStar gStar hStarF hStarK fStar I₁ I₂ I₃ I₄ I₅
  obtain ⟨mLow, hmLow⟩ := exists_forall_le_sampleEmpiricalRisk hconv hcoerc d
  have hmin₁ : IsMinOn (fun μ : RadonSignedMeasure Ω ↦
      sampleEmpiricalRisk L d ((integralRKBSTriple σ).rkbsMap μ) + lam * ‖μ‖) Set.univ μStar :=
    isMinOn_iff.mpr fun μ _ ↦ by
      simpa only [sampleEmpiricalRisk_integralRKBSTriple_add_norm_eq] using hμ_min_raw μ
  have hI₁₂ : I₁ = I₂ :=
    sInf_add_smul_norm_comp_linearIsometryEquiv Θ
      (fun μ : RadonSignedMeasure Ω ↦ sampleEmpiricalRisk L d ((integralRKBSTriple σ).rkbsMap μ))
      lam
  have hmin₂ : IsMinOn (fun g : lp (fun i : F ↦ Lp ℝ 1 (i.1 : Measure Ω)) 1 ↦
      sampleEmpiricalRisk L d ((integralRKBSTriple σ).rkbsMap (Θ g)) + lam * ‖g‖)
      Set.univ gStar := by
    rw [isMinOn_add_smul_norm_comp_linearIsometryEquiv_iff Θ
      (fun μ : RadonSignedMeasure Ω ↦ sampleEmpiricalRisk L d ((integralRKBSTriple σ).rkbsMap μ))
      lam gStar, Θ.apply_symm_apply]
    exact hmin₁
  let emb : Fin K ↪ F :=
    ⟨fun j ↦ ⟨MeasureTheory.diracProba (w j), hsub ⟨j, rfl⟩⟩, fun j₁ j₂ heq ↦
      hw_sing.injective (congrArg Subtype.val heq)⟩
  have hgStar_sum : gStar = ∑ j : Fin K,
      lp.single (E := fun i : F ↦ Lp ℝ 1 (i.1 : Measure Ω)) 1 (emb j)
        (a j • continuousToLp (ν := (MeasureTheory.diracProba (w j) : Measure Ω)) (q := 1) 1) := by
    apply Θ.injective
    rw [Θ.apply_symm_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [Θ]
    rw [MeasureTheory.radonL1DirectSumSetEquiv_def, MeasureTheory.radonL1DirectSumEquiv_single]
    exact (iotaLp_diracProba_smul_one (w j) (a j)).symm
  have hgStar_in : ∀ j : Fin K, gStar (emb j) =
      a j • continuousToLp (ν := (MeasureTheory.diracProba (w j) : Measure Ω)) (q := 1) 1 := by
    intro j
    rw [hgStar_sum, coeFn_sum_lp, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; rw [lp.single_apply, Pi.single_eq_of_ne (emb.injective.ne hkj).symm]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hgStar_out : ∀ i : F, i.1 ∉ Set.range (fun j : Fin K ↦ MeasureTheory.diracProba (w j)) →
      gStar i = 0 := fun i hi ↦ by
    rw [hgStar_sum, coeFn_sum_lp]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : i ≠ emb j := fun heq ↦ hi ⟨j, (congrArg Subtype.val heq).symm⟩
    rw [lp.single_apply, Pi.single_eq_of_ne hne]
  have hhStarF_sum : hStarF =
      ∑ j : Fin K, lp.single (E := fun i : F ↦ pNormRKBSOne σ i.1) 1 (emb j) (hStarK j) := by
    change directSumApplyCLM 1 (fun i : F ↦ pNormRKBSTripleOne σ i.1) gStar = _
    rw [hgStar_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [directSumApplyCLM_single]
    congr 1
    exact map_smul (pNormRKBSTripleOne σ (MeasureTheory.diracProba (w j))).applyCLM (a j) _
  have hhStarF_in : ∀ j : Fin K, hStarF (emb j) = a j • diracAtomSection σ (w j) := fun j ↦ by
    rw [directSumApplyCLM_apply, hgStar_in j, map_smul]; rfl
  have hhStarF_out : ∀ i : F, i.1 ∉ Set.range (fun j : Fin K ↦ MeasureTheory.diracProba (w j)) →
      hStarF i = 0 := fun i hi ↦ by
    rw [directSumApplyCLM_apply, hgStar_out i hi, map_zero]; rfl
  have hpull_rkbs : ∀ g : lp (fun i : F ↦ Lp ℝ 1 (i.1 : Measure Ω)) 1,
      (integralRKBSTriple σ).rkbsMap (Θ g) =
        S_F.rkbsMap (directSumApplyCLM 1 (fun i : F ↦ pNormRKBSTripleOne σ i.1) g) := fun g ↦ by
    rw [← RKBSTriple.pullbackIso_rkbsMap_apply_eq, pullbackIso_radonL1DirectSumSetEquiv_eq σ F hF]
    exact LinearMap.congr_fun
      (directSumTripleOfFamily_rkbsMap_eq_comp 1 ∞ ENNReal.one_ne_top
        (fun i : F ↦ pNormRKBSTripleOne σ i.1) (memℓp_pNormRKBSOne_evalCLM σ Subtype.val)) g
  have hI₂₃ : I₂ = I₃ := by
    dsimp only [I₂, I₃]
    simp_rw [hpull_rkbs]
    exact (sInf_real_add_smul_norm_of_sInf_preimage
      (surjective_directSumApplyCLM 1 (fun i : F ↦ pNormRKBSTripleOne σ i.1))
      (sInf_norm_preimage_directSumApplyCLM 1 (fun i : F ↦ pNormRKBSTripleOne σ i.1))
      (fun h ↦ sampleEmpiricalRisk L d (S_F.rkbsMap h)) hlam.le
      ⟨mLow, by rintro _ ⟨h, rfl⟩; exact hmLow _⟩).symm
  have hmin₃ : IsMinOn (fun h : lp (fun i : F ↦ pNormRKBSOne σ i.1) 1 ↦
      sampleEmpiricalRisk L d (S_F.rkbsMap h) + lam * ‖h‖) Set.univ hStarF := by
    refine (isMinOn_real_add_smul_norm_of_sInf_preimage
      (surjective_directSumApplyCLM 1 (fun i : F ↦ pNormRKBSTripleOne σ i.1))
      (sInf_norm_preimage_directSumApplyCLM 1 (fun i : F ↦ pNormRKBSTripleOne σ i.1))
      (fun h ↦ sampleEmpiricalRisk L d (S_F.rkbsMap h)) hlam.le
      (isMinOn_iff.mpr fun g hg ↦ ?_)).1
    simpa only [← hpull_rkbs] using isMinOn_iff.mp hmin₂ g hg
  have hext_rkbs : ∀ u : lp (fun j : Fin K ↦ pNormRKBSOne σ (MeasureTheory.diracProba (w j))) 1,
      S_F.rkbsMap (∑ j : Fin K, lp.single (E := fun i : F ↦ pNormRKBSOne σ i.1) 1 (emb j) (u j)) =
        (diracSumRKBSTriple σ w).rkbsMap u := fun u ↦ by
    rw [map_sum]
    ext x
    rw [Finset.sum_apply, diracSumRKBSTriple_rkbsMap_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact congrFun (sumRKBSTriple_rkbsMap_single (fun i : F ↦ pNormRKBSOne σ i.1) 1 ∞
      ENNReal.one_ne_top (memℓp_pNormRKBSOne_evalCLM σ Subtype.val) (emb j) (u j)) x
  have hmin₄ : IsMinOn
      (fun h : lp (fun j : Fin K ↦ pNormRKBSOne σ (MeasureTheory.diracProba (w j))) 1 ↦
        sampleEmpiricalRisk L d ((diracSumRKBSTriple σ w).rkbsMap h) + lam * ‖h‖)
      Set.univ hStarK := by
    refine isMinOn_iff.mpr fun u _ ↦ ?_
    let uF : lp (fun i : F ↦ pNormRKBSOne σ i.1) 1 :=
      ∑ j : Fin K, lp.single (E := fun i : F ↦ pNormRKBSOne σ i.1) 1 (emb j) (u j)
    have h1 : sampleEmpiricalRisk L d ((diracSumRKBSTriple σ w).rkbsMap hStarK) + lam * ‖hStarK‖ =
        sampleEmpiricalRisk L d (S_F.rkbsMap hStarF) + lam * ‖hStarF‖ := by
      rw [hhStarF_sum, hext_rkbs hStarK,
        norm_sum_single_emb_lp_one (fun i : F ↦ pNormRKBSOne σ i.1) emb hStarK]
    have h2 : sampleEmpiricalRisk L d (S_F.rkbsMap uF) + lam * ‖uF‖ =
        sampleEmpiricalRisk L d ((diracSumRKBSTriple σ w).rkbsMap u) + lam * ‖u‖ := by
      dsimp only [uF]
      rw [hext_rkbs u, norm_sum_single_emb_lp_one (fun i : F ↦ pNormRKBSOne σ i.1) emb u]
    exact (h1.trans_le (isMinOn_iff.mp hmin₃ uF (mem_univ uF))).trans_eq h2
  have hI₃₄ : I₃ = I₄ := by
    dsimp only [I₃, I₄]
    rw [← eq_sInf_of_isMinOn_univ hmin₃, ← eq_sInf_of_isMinOn_univ hmin₄, hhStarF_sum,
      hext_rkbs hStarK, norm_sum_single_emb_lp_one (fun i : F ↦ pNormRKBSOne σ i.1) emb hStarK]
  have hI₄₅ : I₄ = I₅ :=
    (sInf_realObj_add_smul_norm_rkbs (diracSumRKBSTriple σ w)
      ⟨mLow, by rintro _ ⟨f, -, rfl⟩; exact hmLow f⟩ hlam.le).symm
  have hmin₅ : IsMinOn (fun f : diracSumRKBS σ w ↦
      sampleEmpiricalRisk L d (f : X → ℝ) + lam * ‖f‖) Set.univ fStar :=
    isMinOn_realObj_add_smul_norm_rkbs_of_feature (diracSumRKBSTriple σ w)
      (sampleEmpiricalRisk L d) hlam.le hmin₄
  have hfStar_coe : (fStar : X → ℝ) = fun x ↦ ∑ j : Fin K, a j * σ (x, w j) := by
    ext x
    change (diracSumRKBSTriple σ w).rkbsMap hStarK x = _
    rw [diracSumRKBSTriple_rkbsMap_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (a j • diracAtomSection σ (w j)) x = a j * σ (x, w j)
    rw [RKBS.smul_apply, diracAtomSection_apply]
  have hfOpt_eq : (integralRKBSTriple σ).applyCLM μStar =
      (⟨(fStar : X → ℝ), diracSumRKBS_toSubmodule_le_integralRKBS σ w fStar.mem_toSubmodule⟩ :
        integralRKBS σ) := by
    apply RKBS.coe_ext; intro x
    change signedRieszMarkovEquiv.symm μStar (σ.curry x) = fStar x
    rw [congrFun hfStar_coe x, map_sum, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_apply, smul_eq_mul, signedRieszMarkovEquiv_symm_dirac,
      ContinuousMap.curry_apply]
  have hnorm_fOpt : ‖(integralRKBSTriple σ).applyCLM μStar‖ = ‖μStar‖ :=
    norm_applyCLM_eq_of_isMinOn_realObj_add_smul_norm (integralRKBSTriple σ)
      (sampleEmpiricalRisk L d) hlam hmin₁
  have hnorm_gStar : ‖gStar‖ = ‖μStar‖ := Θ.symm.norm_map μStar
  have hnorm_hF_le : ‖hStarF‖ ≤ ‖gStar‖ :=
    norm_directSumApplyCLM_apply_le 1 (fun i : F ↦ pNormRKBSTripleOne σ i.1) gStar
  have hnorm_hF_eq_hK : ‖hStarF‖ = ‖hStarK‖ := by
    rw [hhStarF_sum, norm_sum_single_emb_lp_one (fun i : F ↦ pNormRKBSOne σ i.1) emb hStarK]
  have hnorm_fStar_le : ‖fStar‖ ≤ ‖hStarK‖ :=
    (diracSumRKBSTriple σ w).norm_applyCLM_apply_le hStarK
  have hnorm_fOpt_le_fStar : ‖(integralRKBSTriple σ).applyCLM μStar‖ ≤ ‖fStar‖ := by
    rw [hfOpt_eq]; exact norm_integralRKBS_le_norm_diracSumRKBS σ w fStar
  exact ⟨hI₁₂, hI₂₃, hI₃₄, hI₄₅, hmin₁, hmin₂, hmin₃, hmin₄, hmin₅,
    hgStar_in, hgStar_out, hhStarF_in, hhStarF_out, hfStar_coe,
    hμ_norm, by linarith, by linarith, by linarith, by linarith⟩

/-- **Unscaled (`lam = 1`) five-step optimization chain** with an existentially supplied maximal
mutually singular probability family `F` extending `{diracProba (w j) | j}`. -/
theorem representer_five_step_chain_one {Y : Type*} {n : ℕ}
    (σ : C(X × Ω, ℝ)) (d : Fin n → X × Y) (L : Y × ℝ → ℝ)
    (hconv : ∀ y : Y, ConvexOn ℝ Set.univ (fun t ↦ L (y, t)))
    (hcoerc : ∀ y : Y, Tendsto (fun t ↦ L (y, t)) (cocompact ℝ) atTop) :
    ∃ (K : ℕ) (w : Fin K → Ω) (a : Fin K → ℝ) (F : Set (ProbabilityMeasure Ω))
      (_ : Set.range (fun j : Fin K ↦ MeasureTheory.diracProba (w j)) ⊆ F)
      (hF : MeasureTheory.IsMaximalMutuallySingularProbFamily F),
      Pairwise (fun j₁ j₂ ↦ w j₁ ≠ w j₂) ∧
      (∀ j : Fin K, a j ≠ 0) ∧
      let Θ := MeasureTheory.radonL1DirectSumSetEquiv F hF
      let S_F := sumRKBSTripleOne (fun i : F ↦ pNormRKBSOne σ i.1)
        (memℓp_pNormRKBSOne_evalCLM σ Subtype.val)
      sInf (Set.range fun μ : RadonSignedMeasure Ω ↦
          sampleEmpiricalRisk L d ((integralRKBSTriple σ).rkbsMap μ) + ‖μ‖) =
        sInf (Set.range fun g : lp (fun i : F ↦ Lp ℝ 1 (i.1 : Measure Ω)) 1 ↦
          sampleEmpiricalRisk L d ((integralRKBSTriple σ).rkbsMap (Θ g)) + ‖g‖) ∧
      sInf (Set.range fun g : lp (fun i : F ↦ Lp ℝ 1 (i.1 : Measure Ω)) 1 ↦
          sampleEmpiricalRisk L d ((integralRKBSTriple σ).rkbsMap (Θ g)) + ‖g‖) =
        sInf (Set.range fun h : lp (fun i : F ↦ pNormRKBSOne σ i.1) 1 ↦
          sampleEmpiricalRisk L d (S_F.rkbsMap h) + ‖h‖) ∧
      sInf (Set.range fun h : lp (fun i : F ↦ pNormRKBSOne σ i.1) 1 ↦
          sampleEmpiricalRisk L d (S_F.rkbsMap h) + ‖h‖) =
        sInf (Set.range
          fun h : lp (fun j : Fin K ↦ pNormRKBSOne σ (MeasureTheory.diracProba (w j))) 1 ↦
            sampleEmpiricalRisk L d ((diracSumRKBSTriple σ w).rkbsMap h) + ‖h‖) ∧
      sInf (Set.range
          fun h : lp (fun j : Fin K ↦ pNormRKBSOne σ (MeasureTheory.diracProba (w j))) 1 ↦
            sampleEmpiricalRisk L d ((diracSumRKBSTriple σ w).rkbsMap h) + ‖h‖) =
        sInf (Set.range fun f : diracSumRKBS σ w ↦
          sampleEmpiricalRisk L d (f : X → ℝ) + ‖f‖) := by
  obtain ⟨K, w, a, hw_pair, hrange_sing, ha_ne, hchain⟩ :=
    representer_five_step_chain σ d L hconv hcoerc zero_lt_one
  obtain ⟨F, hsub, hF⟩ :=
    MeasureTheory.exists_isMaximalMutuallySingularProbFamily_superset hrange_sing
  rcases hchain F hsub hF with ⟨h12, h23, h34, h45, -⟩
  refine ⟨K, w, a, F, hsub, hF, hw_pair, ha_ne, ?_⟩
  simpa only [one_mul] using And.intro h12 (And.intro h23 (And.intro h34 h45))

/-- **Representer Theorem for the Integral RKBS**: for compact metric spaces `X` and `Ω` (`Ω` Borel
measurable), continuous activation `σ : C(X × Ω, ℝ)`, sample `d : Fin n → X × Y`, loss
`L : Y × ℝ → ℝ` convex and coercive in its second entry, and regularization parameter `lam > 0`,
there exist a width `K : ℕ`, pairwise distinct centers `w : Fin K → Ω`, nonzero weights
`a : Fin K → ℝ`, an optimal predictor `fOpt : integralRKBS σ`, and an optimal discretized predictor
`fStar : diracSumRKBS σ w` attaining equal global minimum objectives on `integralRKBS σ` and
`diracSumRKBS σ w` with $f_{\mathrm{opt}}(x) = \sum_{j=1}^K a_j \sigma(x, w_j)$ and
$\lVert f^* \rVert = \lVert f_{\mathrm{opt}} \rVert = \sum_{j=1}^K |a_j|$. -/
theorem exists_sparse_representer_integralRKBS {Y : Type*} {n : ℕ}
    (σ : C(X × Ω, ℝ)) (d : Fin n → X × Y) (L : Y × ℝ → ℝ)
    (hconv : ∀ y : Y, ConvexOn ℝ Set.univ (fun t ↦ L (y, t)))
    (hcoerc : ∀ y : Y, Tendsto (fun t ↦ L (y, t)) (cocompact ℝ) atTop)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ (K : ℕ) (w : Fin K → Ω) (a : Fin K → ℝ)
      (fOpt : integralRKBS σ) (fStar : diracSumRKBS σ w),
      Pairwise (fun j₁ j₂ ↦ w j₁ ≠ w j₂) ∧
      (∀ j : Fin K, a j ≠ 0) ∧
      (∀ x : X, fOpt x = ∑ j : Fin K, a j * σ (x, w j)) ∧
      (fStar : X → ℝ) = (fOpt : X → ℝ) ∧
      ‖fStar‖ = ‖fOpt‖ ∧
      ‖fOpt‖ = ∑ j : Fin K, |a j| ∧
      sampleEmpiricalRisk L d (fOpt : X → ℝ) + lam * ‖fOpt‖ =
        sInf (Set.range fun f : integralRKBS σ ↦
          sampleEmpiricalRisk L d (f : X → ℝ) + lam * ‖f‖) ∧
      (∀ f : integralRKBS σ,
        sampleEmpiricalRisk L d (fOpt : X → ℝ) + lam * ‖fOpt‖ ≤
          sampleEmpiricalRisk L d (f : X → ℝ) + lam * ‖f‖) ∧
      sampleEmpiricalRisk L d (fStar : X → ℝ) + lam * ‖fStar‖ =
        sInf (Set.range fun f : diracSumRKBS σ w ↦
          sampleEmpiricalRisk L d (f : X → ℝ) + lam * ‖f‖) ∧
      (∀ f : diracSumRKBS σ w,
        sampleEmpiricalRisk L d (fStar : X → ℝ) + lam * ‖fStar‖ ≤
          sampleEmpiricalRisk L d (f : X → ℝ) + lam * ‖f‖) ∧
      sInf (Set.range fun f : integralRKBS σ ↦
          sampleEmpiricalRisk L d (f : X → ℝ) + lam * ‖f‖) =
        sInf (Set.range fun f : diracSumRKBS σ w ↦
          sampleEmpiricalRisk L d (f : X → ℝ) + lam * ‖f‖) := by
  obtain ⟨K, w, a, hw_pair, hrange_sing, ha_ne, hchain⟩ :=
    representer_five_step_chain σ d L hconv hcoerc hlam
  obtain ⟨F, hsub, hF⟩ :=
    MeasureTheory.exists_isMaximalMutuallySingularProbFamily_superset hrange_sing
  rcases hchain F hsub hF with
    ⟨hI₁₂, hI₂₃, hI₃₄, hI₄₅, hmin₁, -, -, -, hmin₅, -, -, -, -, hfStar_coe,
      hμ_norm, -, -, -, hfStar_norm⟩
  let μStar : RadonSignedMeasure Ω := ∑ j : Fin K, a j • RadonSignedMeasure.dirac (w j)
  let hStarK : lp (fun j : Fin K ↦ pNormRKBSOne σ (MeasureTheory.diracProba (w j))) 1 :=
    ⟨fun j ↦ a j • diracAtomSection σ (w j), Memℓp.all _⟩
  let fOpt : integralRKBS σ := (integralRKBSTriple σ).applyCLM μStar
  let fStar : diracSumRKBS σ w := (diracSumRKBSTriple σ w).applyCLM hStarK
  have hfOpt_eval : ∀ x : X, fOpt x = ∑ j : Fin K, a j * σ (x, w j) := fun x ↦ by
    change signedRieszMarkovEquiv.symm μStar (σ.curry x) = _
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_apply, smul_eq_mul, signedRieszMarkovEquiv_symm_dirac,
      ContinuousMap.curry_apply]
  have hfOpt_min : IsMinOn (fun f : integralRKBS σ ↦
      sampleEmpiricalRisk L d (f : X → ℝ) + lam * ‖f‖) Set.univ fOpt :=
    isMinOn_realObj_add_smul_norm_rkbs_of_feature (integralRKBSTriple σ)
      (sampleEmpiricalRisk L d) hlam.le hmin₁
  have hfOpt_norm : ‖fOpt‖ = ∑ j : Fin K, |a j| :=
    (norm_applyCLM_eq_of_isMinOn_realObj_add_smul_norm (integralRKBSTriple σ)
      (sampleEmpiricalRisk L d) hlam hmin₁).trans hμ_norm
  obtain ⟨mLow, hmLow⟩ := exists_forall_le_sampleEmpiricalRisk hconv hcoerc d
  have hI₀₁ : sInf (Set.range fun f : integralRKBS σ ↦
        sampleEmpiricalRisk L d (f : X → ℝ) + lam * ‖f‖) =
      sInf (Set.range fun μ : RadonSignedMeasure Ω ↦
        sampleEmpiricalRisk L d ((integralRKBSTriple σ).rkbsMap μ) + lam * ‖μ‖) :=
    sInf_realObj_add_smul_norm_rkbs (integralRKBSTriple σ)
      ⟨mLow, by rintro _ ⟨g, -, rfl⟩; exact hmLow g⟩ hlam.le
  exact ⟨K, w, a, fOpt, fStar, hw_pair, ha_ne, hfOpt_eval,
    hfStar_coe.trans (funext hfOpt_eval).symm, hfStar_norm.trans hfOpt_norm.symm, hfOpt_norm,
    eq_sInf_of_isMinOn_univ hfOpt_min, fun f ↦ isMinOn_iff.mp hfOpt_min f (mem_univ f),
    eq_sInf_of_isMinOn_univ hmin₅, fun f ↦ isMinOn_iff.mp hmin₅ f (mem_univ f),
    hI₀₁.trans (hI₁₂.trans (hI₂₃.trans (hI₃₄.trans hI₄₅)))⟩

end CompactInputRepresenter

end DiracSumAndRepresenter

/-! ### 5. Concrete Non-Degenerate ReLU One-Layer Network Benchmark on `Set.Icc (-1 : ℝ) 1` -/

section ReLUBenchmark

/-- Continuous 1D ReLU ridge activation $\sigma(x, (\theta, b)) = \max(0, \theta x - b)$ on
$X = [-1, 1]$ with weight-bias parameter space $\Omega = [-1, 1] \times [-1, 1]$. -/
def reluActivationIcc :
    C(Set.Icc (-1 : ℝ) 1 × (Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1), ℝ) :=
  ⟨fun p ↦ max 0 ((p.2.1 : ℝ) * (p.1 : ℝ) - (p.2.2 : ℝ)),
    continuous_const.max <|
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).mul
        (continuous_subtype_val.comp continuous_fst)).sub
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))⟩

theorem reluActivationIcc_def :
    (reluActivationIcc :
      Set.Icc (-1 : ℝ) 1 × (Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) → ℝ) =
      fun p ↦ max 0 ((p.2.1 : ℝ) * (p.1 : ℝ) - (p.2.2 : ℝ)) := by rfl

@[simp, grind =]
theorem reluActivationIcc_apply (x : Set.Icc (-1 : ℝ) 1)
    (w : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) :
    reluActivationIcc (x, w) = max 0 ((w.1 : ℝ) * (x : ℝ) - (w.2 : ℝ)) := by rfl

/-- **Non-degenerate ReLU one-layer network representer witness on `Set.Icc (-1 : ℝ) 1`**:
for squared error loss `L (y, t) = (t - y) ^ 2`, the two-point sample `((-1, 0), (1, 4))`, and
regularization `lam = 1`, `exists_sparse_representer_integralRKBS` produces an optimal finite-width
ReLU network $f_{\mathrm{opt}}(x) = \sum_{j=1}^K a_j \max(0, \theta_j x - b_j)$ with strictly
positive width `0 < K` (`fOpt ≠ 0`), exact norm $\sum_{j=1}^K |a_j|$, and equal full and
discretized optimal objectives. -/
theorem exists_active_relu_sparse_representer_Icc :
    have : CompactSpace (Set.Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
    let xNeg : Set.Icc (-1 : ℝ) 1 := ⟨-1, by norm_num⟩
    let xPos : Set.Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
    let d : Fin 2 → Set.Icc (-1 : ℝ) 1 × ℝ := ![⟨xNeg, 0⟩, ⟨xPos, 4⟩]
    let sqLoss : ℝ × ℝ → ℝ := fun p ↦ (p.2 - p.1) ^ 2
    ∃ (K : ℕ) (w : Fin K → Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) (a : Fin K → ℝ)
      (fOpt : integralRKBS reluActivationIcc)
      (fStar : diracSumRKBS reluActivationIcc w),
      0 < K ∧
      (fOpt : Set.Icc (-1 : ℝ) 1 → ℝ) ≠ 0 ∧
      Pairwise (fun j₁ j₂ ↦ w j₁ ≠ w j₂) ∧
      (∀ j : Fin K, a j ≠ 0) ∧
      (∀ x : Set.Icc (-1 : ℝ) 1,
        fOpt x = ∑ j : Fin K, a j * max 0 (((w j).1 : ℝ) * (x : ℝ) - ((w j).2 : ℝ))) ∧
      (fStar : Set.Icc (-1 : ℝ) 1 → ℝ) = (fOpt : Set.Icc (-1 : ℝ) 1 → ℝ) ∧
      ‖fStar‖ = ‖fOpt‖ ∧
      ‖fOpt‖ = ∑ j : Fin K, |a j| ∧
      sInf (Set.range fun f : integralRKBS reluActivationIcc ↦
          sampleEmpiricalRisk sqLoss d (f : Set.Icc (-1 : ℝ) 1 → ℝ) + ‖f‖) =
        sInf (Set.range fun f : diracSumRKBS reluActivationIcc w ↦
          sampleEmpiricalRisk sqLoss d (f : Set.Icc (-1 : ℝ) 1 → ℝ) + ‖f‖) := by
  intro hcomp xNeg xPos d sqLoss
  have : CompactSpace (Set.Icc (-1 : ℝ) 1) := hcomp
  obtain ⟨K, w, a, fOpt, fStar, hw_pair, ha_ne, hfOpt_eval, hcoe_eq, hnorm_eq, hfOpt_norm,
      -, hfOpt_min, -, -, hI_eq⟩ :=
    exists_sparse_representer_integralRKBS reluActivationIcc d sqLoss
      (fun y ↦ convexOn_sq_sub y) (fun y ↦ tendsto_sq_sub_cocompact y) zero_lt_one
  let w₁ : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 := (⟨1, by norm_num⟩, ⟨0, by norm_num⟩)
  let μ₁ : RadonSignedMeasure (Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) :=
    (2 : ℝ) • RadonSignedMeasure.dirac w₁
  let f₁ : integralRKBS reluActivationIcc := (integralRKBSTriple reluActivationIcc).applyCLM μ₁
  have hf₁_neg : f₁ xNeg = 0 := by
    change signedRieszMarkovEquiv.symm μ₁ (reluActivationIcc.curry xNeg) = 0
    rw [map_smul, smul_apply, smul_eq_mul, signedRieszMarkovEquiv_symm_dirac,
      ContinuousMap.curry_apply, reluActivationIcc_apply]
    change 2 * max (0 : ℝ) (1 * (-1) - 0) = 0
    norm_num
  have hf₁_pos : f₁ xPos = 2 := by
    change signedRieszMarkovEquiv.symm μ₁ (reluActivationIcc.curry xPos) = 2
    rw [map_smul, smul_apply, smul_eq_mul, signedRieszMarkovEquiv_symm_dirac,
      ContinuousMap.curry_apply, reluActivationIcc_apply]
    change 2 * max (0 : ℝ) (1 * 1 - 0) = 2
    norm_num
  have hf₁_norm : ‖f₁‖ ≤ 2 := by
    calc ‖f₁‖ ≤ ‖μ₁‖ := (integralRKBSTriple reluActivationIcc).norm_applyCLM_apply_le μ₁
      _ = 2 := by rw [norm_smul, Real.norm_eq_abs, RadonSignedMeasure.norm_dirac]; norm_num
  have hobj_f₁ : sampleEmpiricalRisk sqLoss d (f₁ : Set.Icc (-1 : ℝ) 1 → ℝ) + 1 * ‖f₁‖ ≤ 4 := by
    rw [sampleEmpiricalRisk_def, Fin.sum_univ_two]
    have h0 : d 0 = (xNeg, 0) := rfl
    have h1 : d 1 = (xPos, 4) := rfl
    rw [h0, h1, hf₁_neg, hf₁_pos]; dsimp only [sqLoss]; linarith
  have hobj_zero : sampleEmpiricalRisk sqLoss d ((0 : integralRKBS reluActivationIcc) :
      Set.Icc (-1 : ℝ) 1 → ℝ) + 1 * ‖(0 : integralRKBS reluActivationIcc)‖ = 8 := by
    rw [sampleEmpiricalRisk_def, Fin.sum_univ_two, RKBS.zero_apply, RKBS.zero_apply, norm_zero]
    have h0 : d 0 = (xNeg, 0) := rfl
    have h1 : d 1 = (xPos, 4) := rfl
    rw [h0, h1]; dsimp only [sqLoss]; norm_num
  have hfOpt_ne_zero : (fOpt : Set.Icc (-1 : ℝ) 1 → ℝ) ≠ 0 := fun h0 ↦ by
    have hfOpt0 : fOpt = 0 := RKBS.coe_injective _ h0
    have hle := (hfOpt_min f₁).trans hobj_f₁
    rw [hfOpt0, hobj_zero] at hle; linarith
  have hK_pos : 0 < K := by
    by_contra hK0
    rcases Nat.eq_zero_of_not_pos hK0 with rfl
    exact hfOpt_ne_zero (funext fun x ↦ by rw [hfOpt_eval x]; simp)
  exact ⟨K, w, a, fOpt, fStar, hK_pos, hfOpt_ne_zero, hw_pair, ha_ne,
    fun x ↦ by simpa only [reluActivationIcc_apply] using hfOpt_eval x,
    hcoe_eq, hnorm_eq, hfOpt_norm, by simpa only [one_mul] using hI_eq⟩

end ReLUBenchmark

end Papers.arxiv_2409_18132

end
