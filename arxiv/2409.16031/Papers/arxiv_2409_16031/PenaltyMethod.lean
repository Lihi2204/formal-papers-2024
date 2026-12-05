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

public import Papers.arxiv_2409_16031.ConvergenceAndExistence
public import Papers.arxiv_2409_16031.Defs

import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Penalty Method for Elliptic Quasivariational Inequalities (`arxiv-2409.16031`, Section 3)

Formalization of Section 3 (`\label{s4}`, `main.tex:571-718`) of Bartman-Szwarc–Ochal–Sofonea–
Tarzia (*A new penalty method for elliptic quasivariational inequalities*, `arXiv:2409.16031`):

1. `IsSolQn`: unconstrained penalty problem `\mathcal{Q}_n` (`\label{2n}`).
2. `exists_solQn`: solvability of each `\mathcal{Q}_n` via `theorem_2_exists_solQ`.
3. `theorem_5_penalty_convergence`: convergence of any sequence of solutions of `\mathcal{Q}_n` to
   the unique solution of `\mathcal{P}` as `λ_n → 0` (Theorem 5 `\label{tp}`), following the four
   steps of `main.tex:611-718`.
4. `exists_section_3_nonvacuity_witness`: joint non-vacuity witness on `ℝ` inhabiting all
   hypotheses and conclusions of Section 3.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16031

open Bornology Filter Function Metric Set Topology
open scoped NNReal Topology

section PenaltyProblems

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Problem `\mathcal{Q}_n` (`\label{2n}`, `main.tex:580-582`) with penalty parameter `lam n`:
`IsSolQn A φ j γ lam f n u` holds when `u` solves Problem `\mathcal{Q}` with parameter `lam n`.
-/
def IsSolQn (A : X → StrongDual ℝ X) (φ : X → ℝ) (j : Y → ℝ) (γ : X →L[ℝ] Y)
    (lam : ℕ → ℝ) (f : StrongDual ℝ X) (n : ℕ) (u : X) : Prop :=
  IsSolQ A φ j γ (lam n) f u

theorem isSolQn_def (A : X → StrongDual ℝ X) (φ : X → ℝ) (j : Y → ℝ) (γ : X →L[ℝ] Y)
    (lam : ℕ → ℝ) (f : StrongDual ℝ X) (n : ℕ) (u : X) :
    IsSolQn A φ j γ lam f n u ↔ IsSolQ A φ j γ (lam n) f u := Iff.rfl

@[simp, grind =] theorem isSolQn_iff {A : X → StrongDual ℝ X} {φ : X → ℝ} {j : Y → ℝ}
    {γ : X →L[ℝ] Y} {lam : ℕ → ℝ} {f : StrongDual ℝ X} {n : ℕ} {u : X} :
    IsSolQn A φ j γ lam f n u ↔ IsSolQ A φ j γ (lam n) f u := Iff.rfl

/-- Solvability of each unconstrained penalty problem `\mathcal{Q}_n` (`main.tex:586`) under
`(A)`–`(f)`, `(j)`, `(γ)`, and `∀ n, 0 < lam n`. -/
theorem exists_solQn
    (hX : Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {mA : ℝ} {A : X → StrongDual ℝ X} (hA : IsAdmissibleOperator mA A)
    {φ : X → ℝ} (hφ : IsConvexLsc φ)
    {c₀ c₁ d₁ : ℝ} {j : Y → ℝ} (hj : IsAdmissiblePenaltyPotential c₀ c₁ d₁ j)
    {γ : X →L[ℝ] Y} (hγ : IsCompactOperator γ)
    {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n) (f : StrongDual ℝ X) (n : ℕ) :
    ∃ u : X, IsSolQn A φ j γ lam f n u := by
  simp_rw [isSolQn_iff]
  exact theorem_2_exists_solQ hX hA hφ hj hγ (hlam n) f

/-- **Theorem 5** (`\label{tp}`, `main.tex:605-718`): assume `(K)`–`(f)`, `(j)`, `(γ)`, `(A1)`,
`(φ1)`, `(j1)`–`(j2)`, `∀ n, 0 < lam n`, and `lam n → 0`. If `u` solves Problem `\mathcal{P}` and
`uSeq n` solves Problem `\mathcal{Q}_n` for every `n`, then `uSeq n → u` strongly in `X`. -/
theorem theorem_5_penalty_convergence
    (hX : Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {K : Set X} (hK : IsAdmissibleConstraint K)
    {mA : ℝ} {A : X → StrongDual ℝ X} (hA : IsAdmissibleOperator mA A)
    {φ : X → ℝ} (hφ : IsConvexLsc φ)
    {c₀ c₁ d₁ : ℝ} {j : Y → ℝ} (hj : IsAdmissiblePenaltyPotential c₀ c₁ d₁ j)
    {γ : X →L[ℝ] Y} (hγ : IsCompactOperator γ)
    {MA : ℝ} (hAlip : IsLipschitzDualOp MA A)
    (hφlip : IsBoundedBallLipschitz φ)
    (hcompat : IsPenaltyCompatK K γ j)
    {lam : ℕ → ℝ} (hlam_pos : ∀ n, 0 < lam n) (hlam_lim : Tendsto lam atTop (𝓝 0))
    {f : StrongDual ℝ X} {u : X} (hu : IsSolP K A φ f u)
    {uSeq : ℕ → X} (huSeq : ∀ n, IsSolQn A φ j γ lam f n (uSeq n)) :
    Tendsto uSeq atTop (𝓝 u) := by
  have hcompat' := isPenaltyCompatK_iff.1 hcompat
  -- Step i: `(j1)` shows `uSeq` satisfies `(c2)(b)` with `ε_n = 0`.
  have happrox : ApproxVICondition K A φ f uSeq (fun _ ↦ 0) := by
    refine approxVICondition_iff.2 ⟨fun _ ↦ le_rfl, tendsto_const_nhds, fun n v hv ↦ ?_⟩
    have hqn := (isSolQ_iff.1 (isSolQn_iff.1 (huSeq n))) v
    have hj1 := hcompat'.1 (uSeq n) v hv
    have hlam_inv_nonneg : 0 ≤ (lam n)⁻¹ := inv_nonneg.2 (hlam_pos n).le
    have hpen_nonpos : (lam n)⁻¹ * TauCeti.clarkeDirDeriv j (γ (uSeq n)) (γ v - γ (uSeq n)) ≤
        0 := mul_nonpos_of_nonneg_of_nonpos hlam_inv_nonneg hj1
    linarith
  have huSeq_bdd : IsBounded (Set.range uSeq) := lemma_4_bounded_of_approxVI hK hA hφ happrox
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.1 huSeq_bdd
  set R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right _ _
  have huSeq_le_R : ∀ n, ‖uSeq n‖ ≤ R := fun n ↦
    (hR₀ (uSeq n) (mem_range_self n)).trans (le_max_left _ _)
  have hA' := isAdmissibleOperator_iff.1 hA
  have hφ' := isConvexLsc_iff.1 hφ
  have hj' := isAdmissiblePenaltyPotential_iff.1 hj
  have hAlip' := isLipschitzDualOp_iff.1 hAlip
  have hφlip' := isBoundedBallLipschitz_iff.1 hφlip
  -- Step ii & iii: every weakly convergent subsequence of `uSeq` converges strongly to `u`.
  have hsubseq_conv : ∀ {φs : ℕ → ℕ}, StrictMono φs → ∀ {uTilde : X},
      Tendsto (fun k ↦ toWeakSpace ℝ X (uSeq (φs k))) atTop (𝓝 (toWeakSpace ℝ X uTilde)) →
      Tendsto (fun k ↦ uSeq (φs k)) atTop (𝓝 u) := by
    intro φs hφs uTilde hw_weak
    let w : ℕ → X := fun k ↦ uSeq (φs k)
    have hw_ball : ∀ k, w k ∈ closedBall (0 : X) R := fun k ↦
      mem_closedBall_zero_iff.2 (huSeq_le_R (φs k))
    have huTilde_ball : uTilde ∈ closedBall (0 : X) R :=
      TauCeti.isWeakSeqClosed_iff.1
        (isClosed_closedBall.isWeakSeqClosed_of_convex (convex_closedBall (0 : X) R))
        hw_ball hw_weak
    have huTilde_norm : ‖uTilde‖ ≤ R := mem_closedBall_zero_iff.1 huTilde_ball
    have hj_nonneg : ∀ v ∈ K, 0 ≤ TauCeti.clarkeDirDeriv j (γ uTilde) (γ v - γ uTilde) := by
      intro v _
      by_contra! hlt
      set η : ℝ := -TauCeti.clarkeDirDeriv j (γ uTilde) (γ v - γ uTilde) / 2
      have hη_pos : 0 < η := by dsimp [η]; linarith
      have hlt_neg : TauCeti.clarkeDirDeriv j (γ uTilde) (γ v - γ uTilde) < -η := by
        dsimp [η]; linarith
      have hγ_cont :
          ContinuousOn (fun z : WeakSpace ℝ X ↦ γ ((toWeakSpace ℝ X).symm z))
            (toWeakSpace ℝ X '' closedBall (0 : X) R) :=
        continuousOn_weakSpace_closedBall_of_isCompactOperator hγ R
      have hpair_cont :
          ContinuousOn (fun z : WeakSpace ℝ X ↦
            (γ ((toWeakSpace ℝ X).symm z), γ v - γ ((toWeakSpace ℝ X).symm z)))
            (toWeakSpace ℝ X '' closedBall (0 : X) R) :=
        hγ_cont.prodMk (continuousOn_const.sub hγ_cont)
      have hw_within :
          Tendsto (fun k ↦ toWeakSpace ℝ X (w k)) atTop
            (𝓝[toWeakSpace ℝ X '' closedBall (0 : X) R] (toWeakSpace ℝ X uTilde)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hw_weak
          (Eventually.of_forall fun k ↦ mem_image_of_mem _ (hw_ball k))
      have hpair_lim :
          Tendsto (fun k ↦ (γ (w k), γ v - γ (w k))) atTop
            (𝓝 (γ uTilde, γ v - γ uTilde)) := by
        have hc := (hpair_cont _ (mem_image_of_mem _ huTilde_ball)).tendsto.comp hw_within
        simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using hc
      have hev_upper :
          ∀ᶠ k in atTop, TauCeti.clarkeDirDeriv j (γ (w k)) (γ v - γ (w k)) < -η :=
        hpair_lim.eventually
          (TauCeti.eventually_clarkeDirDeriv_lt isOpen_univ hj'.2.2.2.1.locallyLipschitzOn
            (mem_univ _) hlt_neg)
      set D : ℝ := max R ‖v‖ + 1
      have hD_pos : 0 < D := by positivity
      obtain ⟨LD, hLD_pos, hLD⟩ := hφlip' D hD_pos
      have hv_le_D : ‖v‖ ≤ D := (le_max_right R ‖v‖).trans (by linarith)
      have hw_le_D : ∀ k, ‖w k‖ ≤ D := fun k ↦
        (huSeq_le_R (φs k)).trans ((le_max_left R ‖v‖).trans (by linarith))
      set H : ℝ := MA * R + ‖A 0‖ + LD + ‖f‖
      have hH_nonneg : 0 ≤ H := by
        dsimp [H]; nlinarith [hAlip'.1, hR_nonneg, norm_nonneg (A 0), hLD_pos, norm_nonneg f]
      have hj_lower :
          ∀ k, -lam (φs k) * (H * (‖v‖ + R)) ≤
            TauCeti.clarkeDirDeriv j (γ (w k)) (γ v - γ (w k)) := fun k ↦ by
        have hqn := (isSolQ_iff.1 (isSolQn_iff.1 (huSeq (φs k)))) v
        have hAw_bd : ‖A (w k)‖ ≤ MA * R + ‖A 0‖ := by
          have h1 : ‖A (w k) - A 0‖ ≤ MA * ‖w k - 0‖ := hAlip'.2 (w k) 0
          rw [sub_zero] at h1
          have h2 : ‖A (w k)‖ ≤ ‖A (w k) - A 0‖ + ‖A 0‖ := by
            simpa [sub_add_cancel] using norm_add_le (A (w k) - A 0) (A 0)
          nlinarith [hAlip'.1, huSeq_le_R (φs k)]
        have hAw_eval : (A (w k)) (v - w k) ≤ (MA * R + ‖A 0‖) * ‖v - w k‖ :=
          ((le_abs_self _).trans (by
            simpa only [Real.norm_eq_abs] using (A (w k)).le_opNorm (v - w k))).trans
            (mul_le_mul_of_nonneg_right hAw_bd (norm_nonneg _))
        have hφ_bd : φ v - φ (w k) ≤ LD * ‖v - w k‖ :=
          (le_abs_self _).trans (hLD v (w k) hv_le_D (hw_le_D k))
        have hf_bd : -f (v - w k) ≤ ‖f‖ * ‖v - w k‖ := by
          rw [← map_neg]
          exact (le_abs_self _).trans (by
            simpa only [Real.norm_eq_abs, norm_neg] using f.le_opNorm (-(v - w k)))
        have hvw_bd : ‖v - w k‖ ≤ ‖v‖ + R :=
          (norm_sub_le v (w k)).trans (add_le_add le_rfl (huSeq_le_R (φs k)))
        have hmul_bd : H * ‖v - w k‖ ≤ H * (‖v‖ + R) :=
          mul_le_mul_of_nonneg_left hvw_bd hH_nonneg
        have hlam_k : 0 < lam (φs k) := hlam_pos (φs k)
        have hscaled :
            (lam (φs k))⁻¹ * (-TauCeti.clarkeDirDeriv j (γ (w k)) (γ v - γ (w k))) ≤
              H * (‖v‖ + R) := by
          dsimp [H] at hmul_bd ⊢
          linarith
        have hmul_lam := mul_le_mul_of_nonneg_left hscaled hlam_k.le
        rw [← mul_assoc, mul_inv_cancel₀ hlam_k.ne', one_mul] at hmul_lam
        linarith
      have hlam_zero :
          Tendsto (fun k ↦ lam (φs k) * (H * (‖v‖ + R))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, zero_mul] using
          (hlam_lim.comp hφs.tendsto_atTop).mul (tendsto_const_nhds (x := H * (‖v‖ + R)))
      have hev_lam : ∀ᶠ k in atTop, lam (φs k) * (H * (‖v‖ + R)) < η :=
        hlam_zero.eventually (gt_mem_nhds hη_pos)
      obtain ⟨k, hk_upper, hk_lam⟩ := (hev_upper.and hev_lam).exists
      have hk_low := hj_lower k
      linarith
    have huTilde_K : uTilde ∈ K := hcompat'.2 uTilde hj_nonneg
    -- Strong convergence `w k → uTilde` via strong monotonicity of `A` and weak lsc of `φ`.
    have hw_strong : Tendsto w atTop (𝓝 uTilde) := by
      have hmA_pos : 0 < mA := hA'.2.1
      have hsm : ∀ a b : X, mA * ‖a - b‖ ^ 2 ≤ (A a - A b) (a - b) :=
        Variational.isStronglyMonotoneDualOp_iff.1 hA'.2.2
      have hψ_conv : Convex ℝ {p : X × ℝ | ((φ p.1 : ℝ) : EReal) ≤ p.2} := by
        rintro ⟨x₁, r₁⟩ hp₁ ⟨x₂, r₂⟩ hp₂ a b ha hb hab
        simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
          EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
        have hcv := hφ'.1.2 (mem_univ x₁) (mem_univ x₂) ha hb hab
        simp only [smul_eq_mul] at hcv
        nlinarith
      have hψ_lsc : LowerSemicontinuous (fun y : X ↦ (φ y : EReal)) :=
        continuous_coe_real_ereal.comp_lowerSemicontinuous hφ'.2 EReal.coe_strictMono.monotone
      have hψ_wlsc :
          LowerSemicontinuous (fun z : WeakSpace ℝ X ↦ (φ ((toWeakSpace ℝ X).symm z) : EReal)) :=
        (TauCeti.lowerSemicontinuous_iff_weakSpace_of_convex_epigraph hψ_conv).1 hψ_lsc
      have hsq_lim : Tendsto (fun k ↦ mA * ‖w k - uTilde‖ ^ 2) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro δ hδ
        have hAu_lim : Tendsto (fun k ↦ (A uTilde) (uTilde - w k)) atTop (𝓝 0) := by
          have heval :=
            TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hw_weak (A uTilde)
          simpa only [map_sub, sub_self] using (heval.const_sub ((A uTilde) uTilde))
        have hf_lim : Tendsto (fun k ↦ f (w k - uTilde)) atTop (𝓝 0) := by
          have heval := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hw_weak f
          simpa only [map_sub, sub_self] using heval.sub_const (f uTilde)
        have hlin_lim :
            Tendsto (fun k ↦ (A uTilde) (uTilde - w k) + f (w k - uTilde)) atTop (𝓝 0) := by
          simpa only [add_zero] using hAu_lim.add hf_lim
        have hev_lin :
            ∀ᶠ k in atTop, (A uTilde) (uTilde - w k) + f (w k - uTilde) < δ / 2 :=
          hlin_lim.eventually (gt_mem_nhds (half_pos hδ))
        have hU_open : IsOpen
            ((fun z : WeakSpace ℝ X ↦ (φ ((toWeakSpace ℝ X).symm z) : EReal)) ⁻¹'
              Ioi ((φ uTilde - δ / 2 : ℝ) : EReal)) :=
          hψ_wlsc.isOpen_preimage ((φ uTilde - δ / 2 : ℝ) : EReal)
        have hU_mem : toWeakSpace ℝ X uTilde ∈
            (fun z : WeakSpace ℝ X ↦ (φ ((toWeakSpace ℝ X).symm z) : EReal)) ⁻¹'
              Ioi ((φ uTilde - δ / 2 : ℝ) : EReal) := by
          simp only [mem_preimage, LinearEquiv.symm_apply_apply, mem_Ioi, EReal.coe_lt_coe_iff]
          linarith
        have hev_φ : ∀ᶠ k in atTop, φ uTilde - φ (w k) < δ / 2 := by
          filter_upwards [hw_weak.eventually (hU_open.mem_nhds hU_mem)] with k hk
          simp only [LinearEquiv.symm_apply_apply, mem_Ioi, EReal.coe_lt_coe_iff] at hk
          linarith
        obtain ⟨N, hN⟩ := eventually_atTop.1 (hev_lin.and hev_φ)
        refine ⟨N, fun k hk ↦ ?_⟩
        obtain ⟨hlin_k, hφ_k⟩ := hN k hk
        have happrox_k : -f (w k - uTilde) ≤ -(A (w k)) (w k - uTilde) + φ uTilde - φ (w k) := by
          have h0 := (approxVICondition_iff.1 happrox).2.2 (φs k) uTilde huTilde_K
          rw [show uTilde - uSeq (φs k) = -(w k - uTilde) from (neg_sub (w k) uTilde).symm,
            map_neg, map_neg, zero_mul, add_zero] at h0
          exact h0
        have hsm_k := hsm (w k) uTilde
        simp only [sub_apply] at hsm_k
        have hAu_neg : (A uTilde) (uTilde - w k) = -(A uTilde) (w k - uTilde) := by
          rw [← map_neg]; congr 1; abel
        have hquad : mA * ‖w k - uTilde‖ ^ 2 < δ := by linarith
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
        exact hquad
      have hnorm_sq_lim : Tendsto (fun k ↦ ‖w k - uTilde‖ ^ 2) atTop (𝓝 0) := by
        simpa only [← mul_assoc, inv_mul_cancel₀ hmA_pos.ne', one_mul, mul_zero] using
          hsq_lim.const_mul mA⁻¹
      have hnorm_lim : Tendsto (fun k ↦ ‖w k - uTilde‖) atTop (𝓝 0) := by
        simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
          (Real.continuous_sqrt.tendsto 0).comp hnorm_sq_lim
      exact tendsto_iff_norm_sub_tendsto_zero.2 hnorm_lim
    have hd_sub : Tendsto (fun k ↦ Metric.infDist (w k) K) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
        (fun k ↦ Metric.infDist_le_dist_of_mem huTilde_K)
        (tendsto_iff_dist_tendsto_zero.1 hw_strong)
    have happrox_sub : ApproxVICondition K A φ f w (fun _ ↦ 0) := by
      refine approxVICondition_iff.2 ⟨fun _ ↦ le_rfl, tendsto_const_nhds, fun k v hv ↦ ?_⟩
      exact (approxVICondition_iff.1 happrox).2.2 (φs k) v hv
    exact (theorem_3_convergence_criterion hK hA hφ hAlip hφlip hu w).2
      ⟨hd_sub, fun _ ↦ 0, happrox_sub⟩
  -- Step iv: contradiction via weak compactness in reflexive `X`.
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨δ₀, hδ₀, hfreq⟩ := hnot
  obtain ⟨σ, hσ, hσ_ge⟩ := extraction_of_frequently_atTop (frequently_atTop.2 hfreq)
  have hsub_bdd : IsBounded (Set.range (uSeq ∘ σ)) :=
    huSeq_bdd.subset (by rintro _ ⟨k, rfl⟩; exact mem_range_self (σ k))
  have hsub_cpt : IsCompact (closure (toWeakSpace ℝ X '' Set.range (uSeq ∘ σ))) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hX hsub_bdd
  obtain ⟨uTilde, τ, hτ, hlim⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hsub_cpt (fun k ↦ mem_range_self k)
  have hconv_u : Tendsto (fun k ↦ uSeq ((σ ∘ τ) k)) atTop (𝓝 u) :=
    hsubseq_conv (hσ.comp hτ) hlim
  have hev_lt : ∀ᶠ k in atTop, dist (uSeq (σ (τ k))) u < δ₀ :=
    (tendsto_iff_dist_tendsto_zero.1 hconv_u).eventually (gt_mem_nhds hδ₀)
  obtain ⟨k, hk⟩ := hev_lt.exists
  exact not_lt_of_ge (hσ_ge (τ k)) hk

end PenaltyProblems

section NonVacuityWitness

/-- Joint non-vacuity witness on the nontrivial real Hilbert space `ℝ` inhabiting all hypotheses
and conclusions of Section 3 (`exists_solQn` and `theorem_5_penalty_convergence`), using the
unilateral penalty `j(y) = max (-y) 0` and constraint `K = [0, ∞)` with solution `u = 1 ≠ 0`. -/
theorem exists_section_3_nonvacuity_witness :
    ∃ (K : Set ℝ) (mA MA : ℝ) (A : ℝ → StrongDual ℝ ℝ) (φ : ℝ → ℝ)
      (f : StrongDual ℝ ℝ) (c₀ c₁ d₁ : ℝ) (j : ℝ → ℝ) (γ : ℝ →L[ℝ] ℝ)
      (lam : ℕ → ℝ) (u : ℝ),
      Surjective (NormedSpace.inclusionInDoubleDual ℝ ℝ) ∧
      IsAdmissibleConstraint K ∧
      IsAdmissibleOperator mA A ∧
      IsConvexLsc φ ∧
      IsAdmissiblePenaltyPotential c₀ c₁ d₁ j ∧
      IsCompactOperator γ ∧
      IsLipschitzDualOp MA A ∧
      IsBoundedBallLipschitz φ ∧
      IsPenaltyCompatK K γ j ∧
      (∀ n, 0 < lam n) ∧ Tendsto lam atTop (𝓝 0) ∧
      u ≠ 0 ∧ IsSolP K A φ f u ∧
      ∃ uSeq : ℕ → ℝ, (∀ n, IsSolQn A φ j γ lam f n (uSeq n)) ∧ Tendsto uSeq atTop (𝓝 u) := by
  let K : Set ℝ := Set.Ici (0 : ℝ)
  let A : ℝ → StrongDual ℝ ℝ := fun x ↦ x • ContinuousLinearMap.id ℝ ℝ
  let φ : ℝ → ℝ := abs
  let f : StrongDual ℝ ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let j : ℝ → ℝ := fun y ↦ max (-y) 0
  let γ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let lam : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ ℝ) :=
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
  have hK : IsAdmissibleConstraint K :=
    isAdmissibleConstraint_iff.2 ⟨⟨0, mem_Ici.2 le_rfl⟩, isClosed_Ici, convex_Ici 0⟩
  have hsm : Variational.IsStronglyMonotoneDualOp (1 : ℝ) A :=
    Variational.isStronglyMonotoneDualOp_iff.2 fun x y ↦ by
      simp only [A, sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        Real.norm_eq_abs, sq_abs, one_mul]
      nlinarith
  have hAlip : IsLipschitzDualOp (1 : ℝ) A :=
    isLipschitzDualOp_iff.2 ⟨zero_lt_one, fun x y ↦ by
      rw [← sub_smul, norm_smul, one_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le⟩
  have hA : IsAdmissibleOperator (1 : ℝ) A :=
    isAdmissibleOperator_iff.2
      ⟨stronglyMonotone_and_lipschitz_isPseudomonotone zero_lt_one hsm hAlip, zero_lt_one, hsm⟩
  have hφ : IsConvexLsc φ :=
    isConvexLsc_iff.2 ⟨convexOn_univ_norm, continuous_abs.lowerSemicontinuous⟩
  have hφlip : IsBoundedBallLipschitz φ :=
    isBoundedBallLipschitz_iff.2 fun D _ ↦ ⟨1, zero_lt_one, fun x y _ _ ↦ by
      simpa only [φ, one_mul, Real.norm_eq_abs] using abs_abs_sub_abs_le_abs_sub x y⟩
  have hlip1_j : LipschitzWith 1 j := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    dsimp [j]
    rcases le_or_gt (-a) 0 with ha | ha <;> rcases le_or_gt (-b) 0 with hb | hb
    · simp only [max_eq_right ha, max_eq_right hb, sub_self, abs_zero, abs_nonneg]
    · simp only [max_eq_right ha, max_eq_left hb.le]
      rw [abs_le]; constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
    · simp only [max_eq_left ha.le, max_eq_right hb]
      rw [abs_le]; constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
    · simp only [max_eq_left ha.le, max_eq_left hb.le]
      rw [show -a - -b = -(a - b) by ring, abs_neg]
  have hj : IsAdmissiblePenaltyPotential 1 0 1 j := by
    refine isAdmissiblePenaltyPotential_iff.2
      ⟨zero_le_one, le_rfl, zero_le_one, hlip1_j.locallyLipschitz, fun v ξ hξ ↦ ?_, fun v ↦ ?_⟩
    · simpa only [zero_mul, add_zero, NNReal.coe_one] using
        TauCeti.norm_le_of_mem_clarkeSubdiff_of_lipschitzOnWith (x := v) (U := Set.univ)
          univ_mem hlip1_j.lipschitzOnWith hξ
    · have h1 := (le_abs_self _).trans (TauCeti.abs_clarkeDirDeriv_le_of_lipschitzOnWith
        (x := v) (U := Set.univ) univ_mem hlip1_j.lipschitzOnWith (-v))
      simp only [NNReal.coe_one, one_mul, norm_neg] at h1
      linarith
  have hcompat : IsPenaltyCompatK K γ j := by
    refine isPenaltyCompatK_iff.2 ⟨fun u v hv ↦ ?_, fun u hu ↦ ?_⟩
    · rcases le_or_gt u v with huv | huv
      · have hle : ∀ᶠ p : ℝ × ℝ in 𝓝 u ×ˢ 𝓝[>] (0 : ℝ),
            (j (p.1 + p.2 • (v - u)) - j p.1) / p.2 ≤ 0 := by
          filter_upwards [prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))]
            with p hp
          have hp2 : 0 < p.2 := hp.2
          have hsub : j (p.1 + p.2 • (v - u)) ≤ j p.1 := by
            dsimp [j]
            exact max_le_max (by nlinarith) le_rfl
          exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hsub) hp2.le
        have hcob := TauCeti.isCoboundedUnder_le_clarkeDirDeriv isOpen_univ
          hlip1_j.locallyLipschitz.locallyLipschitzOn (mem_univ u) (v - u)
        exact Filter.limsup_le_of_le hcob hle
      · have hu_pos : 0 < u := lt_of_le_of_lt hv huv
        have hstrict : HasStrictFDerivAt j (0 : ℝ →L[ℝ] ℝ) u :=
          (hasStrictFDerivAt_const (0 : ℝ) u).congr_of_eventuallyEq
            (Filter.Eventually.mono (Ioi_mem_nhds hu_pos) fun x (hx : 0 < x) ↦ by
              dsimp [j]; exact (max_eq_right (neg_nonpos.2 hx.le)).symm)
        simpa only [γ, ContinuousLinearMap.id_apply, zero_apply] using
          (TauCeti.clarkeDirDeriv_eq_of_hasStrictFDerivAt hstrict (v - u)).le
    · by_contra hu_neg
      rw [mem_Ici, not_le] at hu_neg
      have hstrict : HasStrictFDerivAt j (-ContinuousLinearMap.id ℝ ℝ) u :=
        (hasStrictFDerivAt_id u).neg.congr_of_eventuallyEq
          (Filter.Eventually.mono (Iio_mem_nhds hu_neg) fun x (hx : x < 0) ↦ by
            dsimp [j]; exact (max_eq_left (neg_nonneg.2 hx.le)).symm)
      have h0 := hu 0 (mem_Ici.2 le_rfl)
      have heq := TauCeti.clarkeDirDeriv_eq_of_hasStrictFDerivAt hstrict (0 - u)
      simp only [γ, ContinuousLinearMap.id_apply, neg_apply, zero_sub,
        neg_neg] at h0 heq
      linarith
  have hγ : IsCompactOperator γ := isCompactOperator_id
  have hlam_pos : ∀ n, 0 < lam n := fun n ↦ by dsimp [lam]; positivity
  have hlam_lim : Tendsto lam atTop (𝓝 0) := by
    simpa only [lam, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hu : IsSolP K A φ f 1 := by
    refine isSolP_iff.2 ⟨show (0 : ℝ) ≤ 1 from zero_le_one, fun v (hv : (0 : ℝ) ≤ v) ↦ ?_⟩
    simp only [f, A, φ, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, one_mul,
      abs_of_nonneg hv, abs_one]
    linarith
  choose uSeq huSeq using fun n ↦ exists_solQn hrefl hA hφ hj hγ hlam_pos f n
  exact ⟨K, 1, 1, A, φ, f, 1, 0, 1, j, γ, lam, 1,
    hrefl, hK, hA, hφ, hj, hγ, hAlip, hφlip, hcompat, hlam_pos, hlam_lim, one_ne_zero, hu,
    uSeq, huSeq,
    theorem_5_penalty_convergence hrefl hK hA hφ hj hγ hAlip hφlip hcompat hlam_pos hlam_lim hu
      huSeq⟩

end NonVacuityWitness

end Papers.arxiv_2409_16031
